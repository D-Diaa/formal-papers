module

public import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
public import PaperLib.Geometry.SpherePacking.DelsarteBound
public import PaperLib.Geometry.SpherePacking.FourDimOptimality
public import PaperLib.Geometry.SpherePacking.KissingNumber

import PaperLib.Geometry.Packing.DelsarteGegenbauerCohnElk.DelsarteKissingBound
import PaperLib.Geometry.Packing.SpherePackingBounds.BlichfeldtCohnElkiesDelsarte
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Blichfeldt, Minkowski-Gilbert-Varshamov, Classical Lattices, Construction A, and Delsarte Bounds

This module proves classical upper and lower bounds for Euclidean sphere packing, spherical codes,
kissing numbers, and binary Construction A lattices under standard Lean axioms:
1. **Blichfeldt Overlap & Packing Upper Bound** (`blichfeldt_overlap_exists_fin`,
   `blichfeldt_densityOverlap_packingUpperBound`): lattice-point overlap principle, finite-region
   `IsSpherePacking` overlap bound, and `latticePackingDensity d ≤ ((d + 2) / 2) * 2 ^ (-d / 2)`.
2. **Minkowski-Gilbert-Varshamov Lower Bound** (`exists_maximal_saturated_spherePacking`,
   `minkowskiGilbert_spherePacking_expLowerBound`): Zorn existence of maximal `2r`-saturated sphere
   packings, `2 ^ (-d)` volume doubling bound, and ball-contained packings tending to `2 ^ (-d)`.
3. **Exact `D₄`, `E₈`, Leech (`Λ₂₄`), and Binary Construction A Lattices** (`e8EuclideanLattice`,
   `constructionALattice`, `extendedHamming8Code`, `leechE8_kissingLattice_densityCompute`): exact
   covolumes, minimal norms, center/packing densities (`1/8`, `1/16`, `1`; `π²/16`, `π⁴/384`,
   `π¹²/12!`), contact/kissing numbers (`24`, `240`, `196560`), and extended Hamming `[8, 4, 4]`.
4. **Rankin Bounds, Delsarte LP PSD Bound, and Unconditional `τ₈ = 240`** (`rankin_first_bound`,
   `rankin_orthoplex_bound`, `delsarte_lp_sphericalCode_featureMap_bound`,
   `delsarte_lp_sphericalCode_gegenbauer_bound`, `odlyzkoSloanePoly8`,
   `kissingNumber_eight_eq_240`).
-/
open MeasureTheory Set Filter
open scoped ENNReal Pointwise RealInnerProductSpace Polynomial Topology
public section
namespace PaperLib.Geometry.RearrangePackingLaman
/-! ### Section 1: Blichfeldt's Principle of Overlapping Translates & Upper Bound -/

/-- **Blichfeldt's Lattice-Point Overlap Principle**: if `G` has fundamental domain `F` for a
`G`-invariant measure `μ` and `(k : ℝ≥0∞) * μ F < μ Ω`, then `Ω` contains `k + 1` distinct points
whose pairwise differences lie in `G`. -/
theorem blichfeldt_overlap_exists_fin {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {G : AddSubgroup E} [Countable G] [MeasurableConstVAdd G E] {F Ω : Set E} {μ : Measure E}
    [VAddInvariantMeasure G E μ] (hF : IsAddFundamentalDomain G F μ) (hΩm : MeasurableSet Ω)
    (k : ℕ) (hvol : (k : ℝ≥0∞) * μ F < μ Ω) :
    ∃ x : Fin (k + 1) → E, Function.Injective x ∧ (∀ i, x i ∈ Ω) ∧ ∀ i j, x i - x j ∈ G := by
  have hex : ∃ b ∈ F, ((k : ℕ∞) : ℝ≥0∞) < ((Ω ∩ ((· + b) '' (G : Set E))).encard : ℝ≥0∞) := by
    by_contra hno; push Not at hno
    have hle : ∫⁻ b in F, ((Ω ∩ ((· + b) '' (G : Set E))).encard : ℝ≥0∞) ∂μ ≤
        ∫⁻ _ in F, ((k : ℕ∞) : ℝ≥0∞) ∂μ :=
      lintegral_mono_ae ((ae_restrict_iff'₀ hF.nullMeasurableSet).mpr
        (Filter.Eventually.of_forall hno))
    rw [hF.lintegral_encard_inter_add hΩm, setLIntegral_const] at hle
    exact hvol.not_ge (by simpa using hle)
  rcases hex with ⟨b, _, hb⟩
  have hlt : (k : ℕ∞) < (Ω ∩ ((· + b) '' (G : Set E))).encard := by exact_mod_cast hb
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (Ω ∩ ((· + b) '' (G : Set E))).encard := by
    simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hle
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  let s : Finset E := hTfin.toFinset
  have hscard : s.card = k + 1 := ENat.natCast_inj.mp (by
    rw [← Set.encard_coe_eq_coe_finsetCard s, hTfin.coe_toFinset, hTcard])
  let e : Fin (k + 1) ≃ s := (s.equivFin.trans (finCongr hscard)).symm
  refine ⟨fun i ↦ (e i : E), fun i j hij ↦ e.injective (Subtype.ext hij),
    fun i ↦ (hTsub (hTfin.mem_toFinset.mp (e i).2)).1, fun i j ↦ ?_⟩
  rcases (hTsub (hTfin.mem_toFinset.mp (e i).2)).2 with ⟨gi, hgi, hxi⟩
  rcases (hTsub (hTfin.mem_toFinset.mp (e j).2)).2 with ⟨gj, hgj, hxj⟩
  rw [show (e i : E) - (e j : E) = gi - gj by
    rw [← hxi, ← hxj]; exact add_sub_add_right_eq_sub _ _ _]
  exact G.sub_mem hgi hgj

private lemma blichfeldt_bound_algebra (d : ℕ) :
    ((d : ℝ) + 2) * (2 : ℝ) ^ (-(((d : ℝ) + 2) / 2)) =
      ((d : ℝ) + 2) / 2 * (2 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [show -(((d : ℝ) + 2) / 2) = -(d : ℝ) / 2 + (-1 : ℝ) by ring,
    Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring

/-- **Blichfeldt's Finite-Region Sphere Packing Density Upper Bound** in `ℝ^d`. -/
theorem blichfeldt_packing_density_upperBound {d : ℕ} {r : ℝ}
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS : EuclideanGeometry.IsSpherePacking r (S : Set (EuclideanSpace ℝ (Fin d))))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    (hΩpos : 0 < volume.real Ω) (hΩfin : volume Ω < ⊤)
    (hsub : ∀ x ∈ S, Metric.ball x (Real.sqrt 2 * r) ⊆ Ω) :
    (S.card : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) /
        volume.real Ω ≤ ((d : ℝ) + 2) / 2 * (2 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [← blichfeldt_bound_algebra d]
  exact DiscreteGeometry.PackingHalesJewett.blichfeldt_overlap_density_le hS.pos S
    (DiscreteGeometry.PackingHalesJewett.isMetricPacking_of_isSpherePacking (Set.subset_univ _) hS)
    hΩm hΩpos hΩfin hsub

/-- **Blichfeldt's Lattice Packing Density Upper Bound** in `ℝ^d`. -/
theorem blichfeldt_latticePackingDensity_upperBound (d : ℕ) :
    EuclideanGeometry.latticePackingDensity d ≤
      ((d : ℝ) + 2) / 2 * (2 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [← blichfeldt_bound_algebra d]
  exact DiscreteGeometry.PackingHalesJewett.latticePackingDensity_le_blichfeldt d

/-- **Blichfeldt Overlap & Sphere Packing Density Upper Bound**: unifies Blichfeldt's lattice
overlap principle, finite-region `IsSpherePacking` overlap density bound, and the Euclidean
lattice packing density bound `((d + 2) / 2) * 2 ^ (-d / 2)`. -/
theorem blichfeldt_densityOverlap_packingUpperBound (d : ℕ) :
    EuclideanGeometry.latticePackingDensity d ≤
        ((d : ℝ) + 2) / 2 * (2 : ℝ) ^ (-(d : ℝ) / 2) ∧
      (∀ {r : ℝ} (S : Finset (EuclideanSpace ℝ (Fin d))),
        EuclideanGeometry.IsSpherePacking r (S : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet Ω →
        0 < volume.real Ω → volume Ω < ⊤ →
        (∀ x ∈ S, Metric.ball x (Real.sqrt 2 * r) ⊆ Ω) →
        (S.card : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) /
            volume.real Ω ≤ ((d : ℝ) + 2) / 2 * (2 : ℝ) ^ (-(d : ℝ) / 2)) ∧
      (∀ (G : AddSubgroup (EuclideanSpace ℝ (Fin d))) [Countable G]
        {F Ω : Set (EuclideanSpace ℝ (Fin d))},
        IsAddFundamentalDomain G F volume → MeasurableSet Ω →
        ∀ k : ℕ, (k : ℝ≥0∞) * volume F < volume Ω →
        ∃ x : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
          Function.Injective x ∧ (∀ i, x i ∈ Ω) ∧ ∀ i j, x i - x j ∈ G) :=
  ⟨blichfeldt_latticePackingDensity_upperBound d,
    fun {_} S hS {_} hΩm hΩpos hΩfin hsub ↦
      blichfeldt_packing_density_upperBound S hS hΩm hΩpos hΩfin hsub,
    fun _ _ {_} {_} hF hΩm k hvol ↦ blichfeldt_overlap_exists_fin hF hΩm k hvol⟩

/-! ### Section 2: Minkowski-Gilbert-Varshamov Volume Doubling Lower Bound -/

/-- **Zorn Existence of Maximal Saturated Sphere Packings** in any subset `A` of a pseudometric
space. -/
theorem exists_maximal_saturated_spherePacking {X : Type*} [PseudoMetricSpace X]
    (A : Set X) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set X, S ⊆ A ∧ EuclideanGeometry.IsSpherePacking r S ∧
      (∀ T : Set X, T ⊆ A → EuclideanGeometry.IsSpherePacking r T → S ⊆ T → T = S) ∧
      A ⊆ ⋃ x ∈ S, Metric.closedBall x (2 * r) := by
  let P : Set (Set X) := {S | S ⊆ A ∧ EuclideanGeometry.IsSpherePacking r S}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1, hr, fun x hx y hy hxy ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
    exact (hch.total hs₁ hs₂).elim (fun h ↦ (hc hs₂).2.dist_le (h hxs₁) hys₂ hxy)
      (fun h ↦ (hc hs₁).2.dist_le hxs₁ (h hys₂) hxy)
  obtain ⟨S, _, hSmax⟩ := zorn_subset_nonempty P hchain ∅
    ⟨Set.empty_subset A, EuclideanGeometry.isSpherePacking_empty_iff.mpr hr⟩
  have hSP : S ∈ P := hSmax.prop
  refine ⟨S, hSP.1, hSP.2, fun T hTA hT hST ↦ (hSmax.eq_of_subset ⟨hTA, hT⟩ hST).symm,
    fun a ha ↦ ?_⟩
  by_cases haS : a ∈ S
  · exact Set.mem_biUnion haS (Metric.mem_closedBall_self (by positivity))
  · by_contra hnot
    have hdist : ∀ x ∈ S, 2 * r ≤ dist a x := fun x hx ↦
      le_of_lt (not_le.mp fun hle ↦ hnot (Set.mem_biUnion hx (Metric.mem_closedBall.mpr hle)))
    have hins : insert a S ∈ P := ⟨Set.insert_subset ha hSP.1, hr, fun x hx y hy hxy ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hxS <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact hdist y hyS
      · rw [dist_comm]; exact hdist x hxS
      · exact hSP.2.dist_le hxS hyS hxy⟩
    exact haS ((hSmax.eq_of_subset hins (Set.subset_insert a S)).symm ▸ Set.mem_insert a S)

/-- **Global Saturated Sphere Packing in `ℝ^d`**: `⋃ x ∈ S, closedBall x (2 * r) = Set.univ`. -/
theorem exists_univ_saturated_spherePacking (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      EuclideanGeometry.IsSpherePacking r S ∧ (⋃ x ∈ S, Metric.closedBall x (2 * r)) = Set.univ :=
  let ⟨S, _, hS, _, hcov⟩ := exists_maximal_saturated_spherePacking (Set.univ : Set _) hr
  ⟨S, hS, Set.eq_univ_of_univ_subset hcov⟩

/-- **Minkowski-Gilbert-Varshamov Volume Doubling Bound** for any `2r`-saturated packing `S ⊆ A`. -/
theorem saturated_packing_volume_doubling_lowerBound {d : ℕ} {r : ℝ}
    {A S : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    (hSA : S ⊆ A) (hS : EuclideanGeometry.IsSpherePacking r S)
    (hsat : A ⊆ ⋃ x ∈ S, Metric.closedBall x (2 * r)) :
    S.Finite ∧
      (2 : ℝ)⁻¹ ^ d * volume.real A ≤
        (S.ncard : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hr : 0 < r := hS.pos
  have hSmp := DiscreteGeometry.PackingHalesJewett.isMetricPacking_of_isSpherePacking hSA hS
  have hSfin : S.Finite := Set.encard_ne_top_iff.mp (lt_of_le_of_lt
    hSmp.encard_le_metricPackingNumber
    (DiscreteGeometry.PackingHalesJewett.metricPackingNumber_lt_top_of_totallyBounded hr
      (hA.isCompact_closure.totallyBounded.subset subset_closure))).ne
  refine ⟨hSfin, ?_⟩; let C : Finset (EuclideanSpace ℝ (Fin d)) := hSfin.toFinset
  have hCcard : C.card = S.ncard := by rw [← Set.ncard_coe_finset C, hSfin.coe_toFinset]
  have hcb_eq : ∀ x : EuclideanSpace ℝ (Fin d), volume (Metric.closedBall x (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
        fun x ↦ by
    rw [Measure.addHaar_closedBall_center volume x (2 * r),
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
      Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
      finrank_euclideanSpace_fin, mul_pow,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d), mul_assoc]
  have hvol_le : volume A ≤ (C.card : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) := by
    have h1 : volume A ≤ ∑ x ∈ C, volume (Metric.closedBall x (2 * r)) :=
      (measure_mono hsat).trans ((by simp [C] : volume (⋃ x ∈ S, Metric.closedBall x (2 * r)) =
        volume (⋃ x ∈ C, Metric.closedBall x (2 * r))) ▸ measure_biUnion_finset_le C _)
    simpa [hcb_eq] using h1
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C.card)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)] at hreal
  change volume.real A ≤ (C.card : ℝ) * ((2 : ℝ) ^ d *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) at hreal
  rw [hCcard] at hreal
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]; linarith

/-- **Asymptotic Ball-Contained Minkowski Packing Density** converging to `2 ^ (-d)` as `R → ∞`. -/
theorem exists_ball_contained_packing_tendsto_two_pow_neg (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ R : ℝ, r < R →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        EuclideanGeometry.IsSpherePacking r (S : Set (EuclideanSpace ℝ (Fin d))) ∧
        (∀ x ∈ S, Metric.ball x r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
        (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d ≤
          (S.card : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) /
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) ∧
    Tendsto (fun R : ℝ ↦ (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d) atTop (𝓝 ((2 : ℝ)⁻¹ ^ d)) := by
  refine ⟨fun R hRr ↦ ?_, ?_⟩
  · obtain ⟨C, hCpack, hCsub, hCvol⟩ :=
      DiscreteGeometry.PackingHalesJewett.exists_ball_contained_packing_minkowski_density hr hRr
    have hvolR_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume 0 (hr.trans hRr)).ne' measure_ball_lt_top.ne
    refine ⟨C, hCpack.isSpherePacking hr, hCsub, ?_⟩
    rw [le_div_iff₀ hvolR_pos, show (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d = ((R - r) / (2 * R)) ^ d by
      rw [← mul_pow]; congr 1; ring]
    exact hCvol
  · have hdiv : Tendsto (fun R : ℝ ↦ (R - r) / R) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun R : ℝ ↦ 1 - r / R) atTop (𝓝 (1 - 0 : ℝ)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h0
      refine h0.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; field_simp [hR.ne'])
    simpa [one_pow, mul_one] using tendsto_const_nhds.mul (hdiv.pow d)

/-- **Minkowski-Gilbert-Varshamov Exponential Sphere Packing Lower Bound**. -/
theorem minkowskiGilbert_spherePacking_expLowerBound (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)),
      EuclideanGeometry.IsSpherePacking r S ∧ (⋃ x ∈ S, Metric.closedBall x (2 * r)) = Set.univ) ∧
    (∀ A : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded A →
      ∃ S : Set (EuclideanSpace ℝ (Fin d)), S ⊆ A ∧ S.Finite ∧
        EuclideanGeometry.IsSpherePacking r S ∧ (A ⊆ ⋃ x ∈ S, Metric.closedBall x (2 * r)) ∧
        (2 : ℝ)⁻¹ ^ d * volume.real A ≤
          (S.ncard : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) ∧
    (∀ R : ℝ, r < R →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        EuclideanGeometry.IsSpherePacking r (S : Set (EuclideanSpace ℝ (Fin d))) ∧
        (∀ x ∈ S, Metric.ball x r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
        (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d ≤
          (S.card : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) /
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) ∧
    Tendsto (fun R : ℝ ↦ (2 : ℝ)⁻¹ ^ d * ((R - r) / R) ^ d) atTop (𝓝 ((2 : ℝ)⁻¹ ^ d)) := by
  refine ⟨exists_univ_saturated_spherePacking d hr, fun A hA ↦ ?_,
    (exists_ball_contained_packing_tendsto_two_pow_neg d hr).1,
    (exists_ball_contained_packing_tendsto_two_pow_neg d hr).2⟩
  obtain ⟨S, hSA, hS, _, hsat⟩ := exists_maximal_saturated_spherePacking A hr
  obtain ⟨hSfin, hvol⟩ := saturated_packing_volume_doubling_lowerBound hA hSA hS hsat
  exact ⟨S, hSA, hSfin, hS, hsat, hvol⟩

/-! ### Section 3: Exact `D₄`, `E₈`, Leech (`Λ₂₄`), and Binary Construction A Lattices -/
/-- The eight-dimensional Euclidean root lattice `E₈`. -/
def e8EuclideanLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) where
  carrier := {x | ∃ (b : Fin 8 → ℤ) (m : ℤ),
    (∀ i, x.ofLp i = (b i : ℝ) + (m : ℝ) / 2) ∧ Even (∑ i, b i)}
  add_mem' := by
    rintro x y ⟨bx, mx, hx, hex⟩ ⟨by_, my, hy, hey⟩
    exact ⟨bx + by_, mx + my, fun i ↦ by
      simp only [PiLp.add_apply, hx i, hy i, Pi.add_apply, Int.cast_add]; ring,
      by simpa [Finset.sum_add_distrib] using hex.add hey⟩
  zero_mem' := ⟨0, 0, fun _ ↦ by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨bx, mx, hx, hex⟩
    exact ⟨c • bx, c * mx, fun i ↦ by
      simp only [PiLp.smul_apply, zsmul_eq_mul, hx i, Pi.smul_apply]; push_cast; ring, by
      rw [show (∑ i : Fin 8, (c • bx) i) = c * ∑ i : Fin 8, bx i by simp [Finset.mul_sum]]
      exact Even.mul_left hex c⟩

/-- Unfolding identity for `e8EuclideanLattice`. -/
theorem e8EuclideanLattice_def : e8EuclideanLattice =
    ({ carrier := e8EuclideanLattice.carrier, add_mem' := e8EuclideanLattice.add_mem',
       zero_mem' := e8EuclideanLattice.zero_mem', smul_mem' := e8EuclideanLattice.smul_mem' } :
      Submodule ℤ (EuclideanSpace ℝ (Fin 8))) := rfl

/-- Two-coset membership characterization of `e8EuclideanLattice`. -/
@[grind =]
theorem mem_e8EuclideanLattice_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ e8EuclideanLattice ↔
      (∃ z : Fin 8 → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ Even (∑ i, z i)) ∨
      (∃ z : Fin 8 → ℤ, (∀ i, x.ofLp i = (z i : ℝ) + 1 / 2) ∧ Even (∑ i, z i)) := by
  refine ⟨fun ⟨b, m, hx, t, ht⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨z, hz, he⟩ ↦ ⟨z, 0, fun i ↦ by
    simp [hz i], he⟩) (fun ⟨z, hz, he⟩ ↦ ⟨z, 1, fun i ↦ by simpa using hz i, he⟩)⟩
  have hsum : ∀ k : ℤ, Even (∑ i : Fin 8, (b i + k)) := fun k ↦
    ⟨t + 4 * k, by simp [Finset.sum_add_distrib, ht]; ring⟩
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    [exact Or.inl ⟨fun i ↦ b i + k, fun i ↦ by rw [hx i]; push_cast; ring, hsum k⟩;
     exact Or.inr ⟨fun i ↦ b i + k, fun i ↦ by rw [hx i]; push_cast; ring, hsum k⟩]

private noncomputable def e8Mat : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun j i : Fin 8 ↦
    if j.val = 0 then (if i.val = 0 then 2 else 0)
    else if j.val < 7 then (if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0)
    else 1 / 2

private noncomputable def e8GenVec (j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (e8Mat j)

private lemma e8Mat_transpose_upperTriangular : e8Mat.transpose.BlockTriangular id := by
  intro i j hij; have hi := i.isLt; have hj := j.isLt; have hlt : j.val < i.val := hij; clear hij
  simp only [Matrix.transpose_apply, e8Mat, Matrix.of_apply]; split_ifs <;> first | rfl | omega

private lemma det_e8Mat : e8Mat.det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular e8Mat_transpose_upperTriangular,
    Fin.prod_univ_eight]
  simp only [Matrix.transpose_apply, e8Mat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma e8GenVec_mem (j : Fin 8) : e8GenVec j ∈ e8EuclideanLattice := by
  by_cases h0 : j = 0
  · subst h0; refine mem_e8EuclideanLattice_iff.mpr (Or.inl ⟨fun i ↦ if i = 0 then 2 else 0,
      fun i ↦ by simp [e8GenVec, e8Mat], ⟨1, by decide⟩⟩)
  · by_cases h7 : j.val < 7
    · refine mem_e8EuclideanLattice_iff.mpr (Or.inl ⟨fun i ↦
        if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0, fun i ↦ by
        simp [e8GenVec, e8Mat, h0, h7], ⟨0, ?_⟩⟩)
      fin_cases j <;> first | decide | (exfalso; simp at h0 h7)
    · exact mem_e8EuclideanLattice_iff.mpr (Or.inr ⟨0, fun i ↦ by
        simp [e8GenVec, e8Mat, h0, h7], ⟨0, by decide⟩⟩)

private lemma linearIndependent_e8GenVec : LinearIndependent ℝ e8GenVec := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hrow : ∀ k : Fin 8, (∑ j : Fin 8, c j * e8Mat j k) = 0 := fun k ↦ by
    simpa [e8GenVec, PiLp.zero_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp k) hc
  have h7 := hrow 7; have h6 := hrow 6; have h5 := hrow 5; have h4 := hrow 4
  have h3 := hrow 3; have h2 := hrow 2; have h1 := hrow 1; have h0 := hrow 0
  simp only [Fin.sum_univ_eight, e8Mat, Matrix.of_apply] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7; intro j; fin_cases j <;> dsimp <;> linarith

private lemma sum_zsmul_basisFun_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    (∑ j : Fin n, z j • EuclideanSpace.basisFun (Fin n) ℝ j).ofLp i = (z i : ℝ) := by
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]

/-- `e8EuclideanLattice` is a discrete subgroup of `EuclideanSpace ℝ (Fin 8)`. -/
instance instDiscreteTopologyE8EuclideanLattice : DiscreteTopology e8EuclideanLattice := by
  let L0 := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 8) ℝ))
  have : DiscreteTopology L0 :=
    (ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin 8) ℝ)).isIntegral
      |>.discreteTopology
  let f : e8EuclideanLattice → L0 := fun x ↦ ⟨(2 : ℝ) • (x : EuclideanSpace ℝ (Fin 8)), by
    rcases x.2 with ⟨b, m, hx, _⟩
    rw [show (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 8)) =
        ∑ i : Fin 8, (2 * b i + m) • EuclideanSpace.basisFun (Fin 8) ℝ i by
      ext i; rw [PiLp.smul_apply, smul_eq_mul, hx i, sum_zsmul_basisFun_apply]; push_cast; ring]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  refine DiscreteTopology.of_continuous_injective (f := f) (by dsimp only [f]; fun_prop)
    fun x y hxy ↦ ?_
  apply Subtype.ext; ext i
  have hi := congrArg (fun v : L0 ↦ (v : EuclideanSpace ℝ (Fin 8)).ofLp i) hxy
  simp only [f, PiLp.smul_apply, smul_eq_mul] at hi; linarith

/-- `e8EuclideanLattice` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin 8)`. -/
instance instIsZLatticeE8EuclideanLattice : IsZLattice ℝ e8EuclideanLattice where
  span_top := by
    rw [eq_top_iff, ← linearIndependent_e8GenVec.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ e8GenVec_mem j

private noncomputable def e8Basis : Module.Basis (Fin 8) ℤ e8EuclideanLattice :=
  Module.Basis.mk (v := fun j ↦ ⟨e8GenVec j, e8GenVec_mem j⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : ∑ j : Fin 8, (c j : ℝ) • e8GenVec j = 0 := by
        simpa [Int.cast_smul_eq_zsmul] using congrArg Subtype.val hc
      exact fun j ↦ Int.cast_injective (α := ℝ) (by
        simpa using Fintype.linearIndependent_iff.mp linearIndependent_e8GenVec
          (fun i ↦ (c i : ℝ)) hc' j))
    (by
      rintro ⟨x, ⟨b, m, hbx, ⟨k, hk⟩⟩⟩ _
      have hsum : b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = k + k := by
        simpa [Fin.sum_univ_eight, add_assoc] using hk
      let c : Fin 8 → ℤ := ![k - 4 * b 7,
        b 1 + b 2 + b 3 + b 4 + b 5 + b 6 - 6 * b 7, b 2 + b 3 + b 4 + b 5 + b 6 - 5 * b 7,
        b 3 + b 4 + b 5 + b 6 - 4 * b 7, b 4 + b 5 + b 6 - 3 * b 7, b 5 + b 6 - 2 * b 7,
        b 6 - b 7, m + 2 * b 7]
      have hval : ∑ j : Fin 8, c j • e8GenVec j = x := by
        ext i; have hsumR : (b 0 : ℝ) + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = k + k := by
          exact_mod_cast hsum
        rw [hbx i]; fin_cases i <;> simp only [Fin.sum_univ_eight, PiLp.add_apply, PiLp.smul_apply,
          zsmul_eq_mul, e8GenVec, e8Mat, Matrix.of_apply, c, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> norm_num <;> linarith
      rw [← (Subtype.ext (by simpa using hval) :
        ∑ j : Fin 8, c j • (⟨e8GenVec j, e8GenVec_mem j⟩ : e8EuclideanLattice) =
          ⟨x, ⟨b, m, hbx, ⟨k, hk⟩⟩⟩)]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- **Covolume of `E₈`**: `e8EuclideanLattice` is unimodular (`covolume = 1`). -/
@[simp, grind =]
theorem covolume_e8EuclideanLattice : ZLattice.covolume e8EuclideanLattice = 1 := by
  have hG : (Matrix.gram ℝ fun j ↦ (e8Basis j : EuclideanSpace ℝ (Fin 8))) =
      e8Mat * e8Mat.transpose := by
    ext i j; simp only [Matrix.gram_apply, e8Basis, Module.Basis.coe_mk, e8GenVec, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsq : ZLattice.covolume e8EuclideanLattice ^ 2 = 1 ^ 2 := by
    rw [ZLattice.covolume_sq_eq_det_gram e8EuclideanLattice e8Basis, hG,
      Matrix.det_mul, Matrix.det_transpose, det_e8Mat]; norm_num
  exact (sq_eq_sq₀ (ZLattice.covolume_pos e8EuclideanLattice volume).le zero_le_one).mp hsq

private lemma int_one_le_sq_of_ne_zero {t : ℤ} (ht : t ≠ 0) : (1 : ℤ) ≤ t ^ 2 := by
  rcases (show t ≤ -1 ∨ 1 ≤ t by omega) with h | h <;> nlinarith

private lemma even_sum_sq_sub_sum {n : ℕ} (z : Fin n → ℤ) :
    Even ((∑ i : Fin n, z i ^ 2) - ∑ i : Fin n, z i) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.even_sum _ fun i _ ↦ ?_
  rcases Int.even_or_odd (z i) with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    [exact ⟨2 * t ^ 2 - t, by rw [ht]; ring⟩; exact ⟨2 * t ^ 2 + t, by rw [ht]; ring⟩]

private lemma nontrivial_euclidean_fin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h⟩⟩

/-- **Minimal Norm of `E₈`**: `ZLattice.minNorm e8EuclideanLattice = Real.sqrt 2`. -/
@[simp, grind =]
theorem minNorm_e8EuclideanLattice : ZLattice.minNorm e8EuclideanLattice = Real.sqrt 2 := by
  have := nontrivial_euclidean_fin (n := 8) (by decide)
  refine le_antisymm ?_ ((ZLattice.le_minNorm_iff e8EuclideanLattice).mpr fun x hx hx0 ↦ ?_)
  · have h1_ne : e8GenVec 1 ≠ 0 := fun h ↦ by
      simpa [e8GenVec, e8Mat] using congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp 1) h
    have h1_sq : ‖e8GenVec 1‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, Real.sq_sqrt zero_le_two]
      simp [e8GenVec, e8Mat]; norm_num
    exact ((sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h1_sq) ▸
      ZLattice.minNorm_le_norm (e8GenVec_mem 1) h1_ne
  · suffices hsq : 2 ≤ ‖x‖ ^ 2 by rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hsq
    rw [EuclideanSpace.norm_sq_eq]
    rcases mem_e8EuclideanLattice_iff.mp hx with ⟨z, hz, he⟩ | ⟨z, hz, _⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin 8, z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (by ext i; simp [hz i, hall i])
      have hpos : (0 : ℤ) < ∑ j : Fin 8, z j ^ 2 :=
        Finset.sum_pos' (fun j _ ↦ sq_nonneg (z j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
      rcases (by simpa using (even_sum_sq_sub_sum z).add he : Even (∑ j : Fin 8, z j ^ 2)) with
        ⟨t, ht⟩
      simp only [Real.norm_eq_abs, sq_abs, hz]
      exact_mod_cast (show (2 : ℤ) ≤ ∑ j : Fin 8, z j ^ 2 by omega)
    · exact (by norm_num : (2 : ℝ) = ∑ _i : Fin 8, (1 / 4 : ℝ)).trans_le (Finset.sum_le_sum
        fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, hz i]
          have hoddR : (1 : ℝ) ≤ (2 * (z i : ℝ) + 1) ^ 2 := by
            exact_mod_cast int_one_le_sq_of_ne_zero (t := 2 * z i + 1) (by omega)
          linarith [show ((z i : ℝ) + 1 / 2) ^ 2 = (2 * (z i : ℝ) + 1) ^ 2 / 4 by ring])

/-- `e8EuclideanLattice` forms a sphere packing of radius `√2 / 2`. -/
theorem isSpherePacking_e8EuclideanLattice :
    EuclideanGeometry.IsSpherePacking (Real.sqrt 2 / 2)
      (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) := by
  have := nontrivial_euclidean_fin (n := 8) (by decide)
  simpa [minNorm_e8EuclideanLattice] using
    ZLattice.isSpherePacking_minNorm_div_two e8EuclideanLattice

/-- **Volume of the 8-Dimensional Unit Ball**: `volume.real (ball 0 1) = π⁴ / 24`. -/
theorem volume_real_unitBall_eight :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) 1) = Real.pi ^ 4 / 24 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 2 * 4 := by simp
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim 0 1,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 by simp, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]; norm_num [Nat.factorial]

/-- **Exact Center Density (`1 / 16`) and Packing Density (`π⁴ / 384`) of `E₈`**. -/
theorem canonicalPackingDensity_e8EuclideanLattice :
    (ZLattice.minNorm e8EuclideanLattice / 2) ^ 8 / ZLattice.covolume e8EuclideanLattice = 1 / 16 ∧
      ZLattice.canonicalPackingDensity e8EuclideanLattice = Real.pi ^ 4 / 384 := by
  have hcenter : (ZLattice.minNorm e8EuclideanLattice / 2) ^ 8 /
      ZLattice.covolume e8EuclideanLattice = 1 / 16 := by
    rw [minNorm_e8EuclideanLattice, covolume_e8EuclideanLattice, div_one]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [show (Real.sqrt 2 / 2) ^ 8 = ((Real.sqrt 2 / 2) ^ 2) ^ 4 by ring, hsq]; norm_num
  refine ⟨hcenter, ?_⟩
  rw [ZLattice.canonicalPackingDensity_eq_mul_volume_unitBall (by decide) e8EuclideanLattice,
    mul_div_right_comm, hcenter, volume_real_unitBall_eight]; ring

/-! #### Minimal Vectors (`D₄`: 24, `E₈`: 240, `Λ₂₄`: 196560) & Binary Construction A -/

private noncomputable def pairSignVec {n : ℕ}
    (p : {q : Fin n × Fin n // q.1 < q.2} × Bool × Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦
    (if k = p.1.1.1 then (if p.2.1 then (1 : ℝ) else -1) else 0) +
    (if k = p.1.1.2 then (if p.2.2 then (1 : ℝ) else -1) else 0)

private lemma pairSignVec_injective {n : ℕ} : Function.Injective (@pairSignVec n) := by
  intro p q hpq
  have hcoord : ∀ k, (pairSignVec p).ofLp k = (pairSignVec q).ofLp k :=
    fun k ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) hpq
  have hsupp : ∀ (r : {q : Fin n × Fin n // q.1 < q.2} × Bool × Bool) (k : Fin n),
      (pairSignVec r).ofLp k ≠ 0 ↔ k = r.1.1.1 ∨ k = r.1.1.2 := fun r k ↦ by
    dsimp [pairSignVec]; by_cases h1 : k = r.1.1.1
    · subst h1; simp [r.1.2.ne]; cases r.2.1 <;> norm_num
    · by_cases h2 : k = r.1.1.2
      · subst h2; simp [r.1.2.ne.symm]; cases r.2.2 <;> norm_num
      · simp [h1, h2]
  have h1 := (hsupp q p.1.1.1).mp (hcoord p.1.1.1 ▸ (hsupp p p.1.1.1).mpr (Or.inl rfl))
  have h2 := (hsupp q p.1.1.2).mp (hcoord p.1.1.2 ▸ (hsupp p p.1.1.2).mpr (Or.inr rfl))
  have hp1 : p.1.1.1 = q.1.1.1 := h1.elim id fun h1 ↦ h2.elim
    (fun h2 ↦ absurd (lt_trans p.1.2 (h2 ▸ q.1.2)) (by rw [h1]; exact lt_irrefl _))
    (fun h2 ↦ absurd (h1.trans h2.symm) p.1.2.ne)
  have hp2 : p.1.1.2 = q.1.1.2 := h2.elim (fun h ↦ absurd (hp1 ▸ h ▸ p.1.2) (lt_irrefl _)) id
  have hs1 : p.2.1 = q.2.1 := by
    have hc := hcoord p.1.1.1; dsimp [pairSignVec] at hc; rw [← hp1, ← hp2] at hc
    simp only [ite_true, p.1.2.ne, ite_false, add_zero] at hc
    cases hpb : p.2.1 <;> cases hqb : q.2.1 <;> simp_all <;> norm_num at hc
  have hs2 : p.2.2 = q.2.2 := by
    have hc := hcoord p.1.1.2; dsimp [pairSignVec] at hc; rw [← hp1, ← hp2] at hc
    simp only [p.1.2.ne.symm, ite_false, ite_true, zero_add] at hc
    cases hpb : p.2.2 <;> cases hqb : q.2.2 <;> simp_all <;> norm_num at hc
  rcases p with ⟨⟨⟨_, _⟩, _⟩, _, _⟩; rcases q with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
  dsimp at hp1 hp2 hs1 hs2; subst hp1; subst hp2; subst hs1; subst hs2; rfl

private lemma int_sum_sq_eq_two_iff {n : ℕ} (z : Fin n → ℤ) :
    (∑ i : Fin n, z i ^ 2) = 2 ↔
      ∃ p : {q : Fin n × Fin n // q.1 < q.2} × Bool × Bool,
        ∀ k : Fin n, (z k : ℝ) = (pairSignVec p).ofLp k := by
  constructor
  · intro hsum
    have hvals : ∀ i : Fin n, z i = 0 ∨ z i = 1 ∨ z i = -1 := fun i ↦ by
      have hi : z i ^ 2 ≤ 2 := by
        have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i); omega
      have h2 : -1 ≤ z i ∧ z i ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ 0
    have hScard : S.card = 2 := by
      have h1 : (S.card : ℤ) = 2 := by
        rw [← hsum, show ∑ i ∈ Finset.univ, z i ^ 2 = ∑ i ∈ S, z i ^ 2 from
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
              not_not] at hi; simp [hi]).symm]
        have heq : ∑ i ∈ S, z i ^ 2 = ∑ _i ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun i hi ↦ by
          have hne := (Finset.mem_filter.mp hi).2; rcases hvals i with h0 | h1 | h1 <;> simp_all
        simp [heq]
      omega
    rcases Finset.card_eq_two.mp hScard with ⟨a, b, hab, hSab⟩
    obtain ⟨i, j, hij, hSij⟩ : ∃ i j : Fin n, i < j ∧ S = {i, j} :=
      (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨a, b, h, hSab⟩)
        (fun h ↦ ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩)
    have hiS : i ∈ S := by rw [hSij]; exact Finset.mem_insert_self i {j}
    have hjS : j ∈ S := by rw [hSij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hi_ne : z i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hj_ne : z j ≠ 0 := (Finset.mem_filter.mp hjS).2
    refine ⟨⟨⟨(i, j), hij⟩, decide (z i = 1), decide (z j = 1)⟩, fun k ↦ ?_⟩
    dsimp [pairSignVec]; by_cases hki : k = i
    · subst hki; simp only [ite_true, hij.ne, ite_false, add_zero]
      rcases hvals k with h0 | h1 | h1 <;> simp_all
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ite_false, ite_true, zero_add]
        rcases hvals k with h0 | h1 | h1 <;> simp_all
      · have hk0 : z k = 0 := by
          by_contra hne; have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
          rw [hSij, Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hki hkj
        simp [hk0, hki, hkj]
  · rintro ⟨p, hp⟩; have hne := p.1.2.ne
    have hsumR : (∑ k : Fin n, ((z k : ℝ) ^ 2)) = 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hp k],
        show ∑ k : Fin n, ((pairSignVec p).ofLp k) ^ 2 =
          ∑ k ∈ ({p.1.1.1, p.1.1.2} : Finset (Fin n)), ((pairSignVec p).ofLp k) ^ 2 from
        (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [pairSignVec, hk.1, hk.2]).symm, Finset.sum_pair hne]
      dsimp [pairSignVec]; simp only [ite_true, hne, hne.symm, ite_false, add_zero, zero_add]
      cases p.2.1 <;> cases p.2.2 <;> norm_num
    exact_mod_cast hsumR

private lemma pairSignVec_iff_int_even_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ((∃ z : Fin n → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ Even (∑ i, z i)) ∧ ‖x‖ ^ 2 = 2) ↔
      x ∈ Set.range (@pairSignVec n) := by
  constructor
  · rintro ⟨⟨z, hz, _⟩, hnorm⟩
    rw [EuclideanSpace.norm_sq_eq] at hnorm; simp only [Real.norm_eq_abs, sq_abs, hz] at hnorm
    obtain ⟨p, hp⟩ := (int_sum_sq_eq_two_iff z).mp (by exact_mod_cast hnorm)
    exact ⟨p, by ext k; exact (hp k).symm.trans (hz k).symm⟩
  · rintro ⟨p, rfl⟩
    let z : Fin n → ℤ := fun k ↦
      (if k = p.1.1.1 then (if p.2.1 then 1 else -1) else 0) +
      (if k = p.1.1.2 then (if p.2.2 then 1 else -1) else 0)
    have hz : ∀ k, (pairSignVec p).ofLp k = (z k : ℝ) := fun k ↦ by
      dsimp [z, pairSignVec]; push_cast; split_ifs <;> simp
    have hsum : (∑ i : Fin n, z i ^ 2) = 2 := (int_sum_sq_eq_two_iff z).mpr ⟨p, fun k ↦ (hz k).symm⟩
    have hev : Even (∑ i : Fin n, z i) := by
      have h2 : Even (∑ i : Fin n, z i ^ 2) := ⟨1, by omega⟩
      simpa using h2.sub (even_sum_sq_sub_sum z)
    refine ⟨⟨z, hz, hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, hz]; exact_mod_cast hsum

private lemma half_int_sum_sq_eq_two_iff (z : Fin 8 → ℤ) :
    (∑ i : Fin 8, ((z i : ℝ) + 1 / 2) ^ 2) = 2 ↔ ∀ i : Fin 8, z i = 0 ∨ z i = -1 := by
  constructor
  · intro hsum i
    have hge : ∀ j : Fin 8, (1 / 4 : ℝ) ≤ ((z j : ℝ) + 1 / 2) ^ 2 := fun j ↦ by
      have hoddR : (1 : ℝ) ≤ (2 * (z j : ℝ) + 1) ^ 2 := by
        exact_mod_cast int_one_le_sq_of_ne_zero (t := 2 * z j + 1) (by omega)
      linarith [show ((z j : ℝ) + 1 / 2) ^ 2 = (2 * (z j : ℝ) + 1) ^ 2 / 4 by ring]
    have hle : ((z i : ℝ) + 1 / 2) ^ 2 ≤ 1 / 4 := by
      have hrest := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ ↦ hge j
      have hcard : ∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ) = 7 / 4 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]; norm_num
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 8 ↦ ((z j : ℝ) + 1 / 2) ^ 2)
        (Finset.mem_univ i)
      linarith
    have hsqZ : (2 * z i + 1) ^ 2 ≤ 1 := by
      exact_mod_cast (show (2 * (z i : ℝ) + 1) ^ 2 ≤ 1 by linarith)
    have hbound : -1 ≤ 2 * z i + 1 ∧ 2 * z i + 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
  · intro h
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦
      (h i).elim (fun hi ↦ by simp [hi]; norm_num) (fun hi ↦ by simp [hi]; norm_num)]
    norm_num

private noncomputable def halfRootVec (s : Fin 7 → Bool) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    if h : i.val < 7 then (if s ⟨i.val, h⟩ then -(1 / 2 : ℝ) else 1 / 2)
    else if Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card
      then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private lemma halfRootVec_injective : Function.Injective halfRootVec := by
  intro s t hst; funext j
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp ⟨j.val, by omega⟩) hst
  simp only [halfRootVec, j.isLt, dite_true] at hc
  cases hs : s j <;> cases ht : t j <;> simp_all <;> norm_num at hc

private lemma sum_neg_one_filter (s : Fin 7 → Bool) :
    (∑ j : Fin 7, if s j = true then (-1 : ℤ) else 0) =
      -((Finset.univ.filter fun j : Fin 7 ↦ s j = true).card : ℤ) := by
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp

private lemma ncard_le_kissingNumber_of_isKissingConfiguration {d : ℕ} {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hK : EuclideanGeometry.IsKissingConfiguration r 0 S) :
    S.ncard ≤ EuclideanGeometry.kissingNumber d := by
  have hr : 0 < r := hK.isSpherePacking.pos
  have hK1 : EuclideanGeometry.IsKissingConfiguration 1 0 ((r⁻¹ : ℝ) • S) := by
    have hsc := hK.isSpherePacking.image_smul (inv_pos.mpr hr); rw [inv_mul_cancel₀ hr.ne'] at hsc
    refine ⟨hsc, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      show ‖y‖ = 2 * r by simpa [dist_zero_left] using hK.dist_eq hy]; field_simp [hr.ne']
  have hsc := EuclideanGeometry.isKissingConfiguration_one_zero_iff_isSphericalCode_half.mp hK1
  rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half]
  have hle := hsc.ncard_le_sphericalCodeMaxCard (by norm_num : (1 / 2 : ℝ) < 1)
  have hcard : ((2⁻¹ : ℝ) • ((r⁻¹ : ℝ) • S)).ncard = S.ncard := by
    change ((fun x ↦ (2⁻¹ : ℝ) • x) '' ((fun x ↦ (r⁻¹ : ℝ) • x) '' S)).ncard = S.ncard
    rw [Set.ncard_image_of_injective _ (smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)),
      Set.ncard_image_of_injective _ (smul_right_injective _ (inv_ne_zero hr.ne'))]
  rwa [hcard] at hle

/-- **Exact Kissing Number (`24`) and Center Density (`1 / 8`) of `D₄`**. -/
theorem d4Lattice_centerDensity_and_kissing :
    (ZLattice.minNorm PaperLib.ZLattice.d4Lattice / 2) ^ 4 /
        ZLattice.covolume PaperLib.ZLattice.d4Lattice = 1 / 8 ∧
      EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
        (PaperLib.ZLattice.d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) 0 = 24 ∧
      24 ≤ EuclideanGeometry.kissingNumber 4 := by
  have hcenter : (ZLattice.minNorm PaperLib.ZLattice.d4Lattice / 2) ^ 4 /
      ZLattice.covolume PaperLib.ZLattice.d4Lattice = 1 / 8 := by
    rw [PaperLib.ZLattice.minNorm_d4Lattice, PaperLib.ZLattice.covolume_d4Lattice,
      show (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2 / 2) ^ 2) ^ 2 by ring, div_pow,
      Real.sq_sqrt zero_le_two]; norm_num
  have hset : EuclideanGeometry.contactNeighbors (Real.sqrt 2 / 2)
      (PaperLib.ZLattice.d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) 0 =
        Set.range (@pairSignVec 4) := by
    rw [← PaperLib.ZLattice.minNorm_d4Lattice, ZLattice.contactNeighbors_minNorm_div_two_zero,
      PaperLib.ZLattice.minNorm_d4Lattice, Real.sq_sqrt zero_le_two]
    ext x; simpa [ZLattice.mem_shell, PaperLib.ZLattice.mem_d4Lattice_iff] using
      pairSignVec_iff_int_even_norm_sq x
  have hdeg : EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
      (PaperLib.ZLattice.d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) 0 = 24 := by
    rw [EuclideanGeometry.contactDegree_def, hset,
      Set.ncard_range_of_injective pairSignVec_injective,
      show Nat.card ({q : Fin 4 × Fin 4 // q.1 < q.2} × Bool × Bool) =
        (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2).card * (2 * 2) by
        simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype]]; decide
  have := nontrivial_euclidean_fin (n := 4) (by decide)
  have hkiss : EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2 / 2) 0
      (EuclideanGeometry.contactNeighbors (Real.sqrt 2 / 2)
        (PaperLib.ZLattice.d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) 0) := by
    simpa [PaperLib.ZLattice.minNorm_d4Lattice] using
      ZLattice.isKissingConfiguration_contactNeighbors_minNorm_div_two_zero
        PaperLib.ZLattice.d4Lattice
  exact ⟨hcenter, hdeg, hdeg ▸ ncard_le_kissingNumber_of_isKissingConfiguration hkiss⟩

/-- **Exact Contact Degree (`240`) of `E₈` and Kissing Lower Bound `240 ≤ τ₈`**. -/
theorem contactDegree_e8EuclideanLattice_and_le_kissing :
    EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
        (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0 = 240 ∧
      EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2 / 2) 0
        (EuclideanGeometry.contactNeighbors (Real.sqrt 2 / 2)
          (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0) ∧
      240 ≤ EuclideanGeometry.kissingNumber 8 := by
  have := nontrivial_euclidean_fin (n := 8) (by decide)
  have hset : EuclideanGeometry.contactNeighbors (Real.sqrt 2 / 2)
      (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0 =
      Set.range (@pairSignVec 8) ∪ Set.range halfRootVec := by
    rw [← minNorm_e8EuclideanLattice, ZLattice.contactNeighbors_minNorm_div_two_zero,
      minNorm_e8EuclideanLattice, Real.sq_sqrt zero_le_two]
    ext x; simp only [ZLattice.mem_shell, mem_e8EuclideanLattice_iff, Set.mem_union]; constructor
    · rintro ⟨hint | ⟨z, hz, he⟩, hnorm⟩
      · exact Or.inl ((pairSignVec_iff_int_even_norm_sq x).mp ⟨hint, hnorm⟩)
      · right; rw [EuclideanSpace.norm_sq_eq] at hnorm
        have hbin := (half_int_sum_sq_eq_two_iff z).mp
          (by simpa only [Real.norm_eq_abs, sq_abs, hz] using hnorm)
        let s : Fin 7 → Bool := fun j ↦ decide (z ⟨j.val, by omega⟩ = -1)
        refine ⟨s, ?_⟩; ext i; rw [hz i]; by_cases hi : i.val < 7
        · simp only [halfRootVec, hi, dite_true, s]
          rcases hbin i with h0 | h1 <;> [simp [h0]; (simp [h1]; norm_num)]
        · have hi7 : i = 7 := Fin.ext (by omega); subst hi7
          simp only [halfRootVec, show ¬ ((7 : Fin 8).val < 7) by decide, dite_false]
          have hsplit : ∑ k : Fin 8, z k =
              -((Finset.univ.filter fun j : Fin 7 ↦ s j = true).card : ℤ) + z 7 := by
            rw [show ∑ k : Fin 8, z k = (∑ j : Fin 7, z ⟨j.val, by omega⟩) + z 7 by
              simp [Fin.sum_univ_succ, add_assoc], ← sum_neg_one_filter s]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦
              (hbin ⟨j.val, by omega⟩).elim (fun h0 ↦ by simp [s, h0]) (fun h1 ↦ by simp [s, h1])
          rw [hsplit] at he; rcases hbin 7 with h0 | h1
          · rw [h0, add_zero] at he
            have hev_nat : Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card :=
              let ⟨t, ht⟩ := he; ⟨(-t).toNat, by omega⟩
            simp [hev_nat, h0]
          · rw [h1] at he
            have hodd_nat : ¬ Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card := by
              rintro ⟨t, ht⟩; rcases he with ⟨u, hu⟩; omega
            simp [hodd_nat, h1]; norm_num
    · rintro (hp | ⟨s, rfl⟩)
      · obtain ⟨hint, hnorm⟩ :=
        (pairSignVec_iff_int_even_norm_sq x).mpr hp; exact ⟨Or.inl hint, hnorm⟩
      · let z : Fin 8 → ℤ := fun i ↦
          if h : i.val < 7 then (if s ⟨i.val, h⟩ then -1 else 0)
          else if Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card then 0 else -1
        have hz : ∀ i, (halfRootVec s).ofLp i = (z i : ℝ) + 1 / 2 := fun i ↦ by
          simp only [halfRootVec, z]; split_ifs <;> norm_num
        have hev : Even (∑ i : Fin 8, z i) := by
          have hsplit : ∑ i : Fin 8, z i =
              -((Finset.univ.filter fun j : Fin 7 ↦ s j = true).card : ℤ) + z 7 := by
            rw [show ∑ i : Fin 8, z i = (∑ j : Fin 7, z ⟨j.val, by omega⟩) + z 7 by
              simp [Fin.sum_univ_succ, add_assoc], ← sum_neg_one_filter s]
            simp only [z, Fin.isLt, dite_true]
          rw [hsplit]; simp only [z, show ¬ ((7 : Fin 8).val < 7) by decide, dite_false]
          by_cases he : Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card
          · rcases he with ⟨t, ht⟩
            simp only [show Even (Finset.univ.filter fun j : Fin 7 ↦ s j = true).card from ⟨t, ht⟩,
              ite_true]; exact ⟨-t, by omega⟩
          · simp only [he, ite_false]; rcases Nat.not_even_iff_odd.mp he with ⟨t, ht⟩
            exact ⟨-(t + 1), by omega⟩
        refine ⟨Or.inr ⟨z, hz, hev⟩, ?_⟩
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, hz]
        exact (half_int_sum_sq_eq_two_iff z).mpr (fun i ↦ by simp only [z]; split_ifs <;> simp)
  have hdisj : Disjoint (Set.range (@pairSignVec 8)) (Set.range halfRootVec) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨s, hs⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp 0) hs
    dsimp [pairSignVec, halfRootVec] at hc; split_ifs at hc <;> norm_num at hc
  have hdeg : EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
      (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0 = 240 := by
    rw [EuclideanGeometry.contactDegree_def, hset,
      Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
      Set.ncard_range_of_injective pairSignVec_injective,
      Set.ncard_range_of_injective halfRootVec_injective,
      show Nat.card ({q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool) =
        (Finset.univ.filter fun q : Fin 8 × Fin 8 ↦ q.1 < q.2).card * (2 * 2) by
        simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype],
      show Nat.card (Fin 7 → Bool) = 2 ^ 7 by simp [Nat.card_eq_fintype_card]]; decide
  have hkiss : EuclideanGeometry.IsKissingConfiguration (Real.sqrt 2 / 2) 0
      (EuclideanGeometry.contactNeighbors (Real.sqrt 2 / 2)
        (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0) := by
    simpa [minNorm_e8EuclideanLattice] using
      ZLattice.isKissingConfiguration_contactNeighbors_minNorm_div_two_zero e8EuclideanLattice
  exact ⟨hdeg, hkiss, hdeg ▸ ncard_le_kissingNumber_of_isKissingConfiguration hkiss⟩

/-- **Exact Leech Lattice (`Λ₂₄`) Center Density (`1`), Packing Density (`π¹² / 12!`), and
Kissing Lower Bound `196560 ≤ τ₂₄`**. -/
theorem leechLattice_centerDensity_and_kissing :
    (ZLattice.minNorm TauCeti.euclideanLeechLattice / 2) ^ 24 /
        ZLattice.covolume TauCeti.euclideanLeechLattice = 1 ∧
      ZLattice.canonicalPackingDensity TauCeti.euclideanLeechLattice =
        Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ∧
      196560 ≤ EuclideanGeometry.kissingNumber 24 := by
  refine ⟨?_, TauCeti.canonicalPackingDensity_euclideanLeechLattice, ?_⟩
  · rw [TauCeti.minNorm_euclideanLeechLattice, TauCeti.covolume_euclideanLeechLattice]; norm_num
  · exact TauCeti.contactDegree_euclideanLeechLattice_zero ▸
      ncard_le_kissingNumber_of_isKissingConfiguration
        TauCeti.isKissingConfiguration_contactNeighbors_euclideanLeechLattice

/-- **Binary Construction A Lattice**: `{z ∈ ℤⁿ | (z mod 2) ∈ C}` in `ℝ^n`. -/
def constructionALattice {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∃ z : Fin n → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ (fun i ↦ (z i : ZMod 2)) ∈ C}
  add_mem' := by
    rintro x y ⟨zx, hzx, hcx⟩ ⟨zy, hzy, hcy⟩
    exact ⟨zx + zy, fun i ↦ by simp [hzx i, hzy i], by
      simpa [Pi.add_def, Int.cast_add] using C.add_mem hcx hcy⟩
  zero_mem' := ⟨0, fun _ ↦ by simp, by simpa [Pi.zero_def] using C.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨zx, hzx, hcx⟩
    exact ⟨c • zx, fun i ↦ by simp [hzx i], by
      simpa [Pi.smul_def, smul_eq_mul, Int.cast_mul] using C.smul_mem (c : ZMod 2) hcx⟩

/-- Unfolding identity for `constructionALattice`. -/
theorem constructionALattice_def {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    constructionALattice C =
      ({ carrier := (constructionALattice C).carrier, add_mem' := (constructionALattice C).add_mem',
         zero_mem' := (constructionALattice C).zero_mem',
         smul_mem' := (constructionALattice C).smul_mem' } :
        Submodule ℤ (EuclideanSpace ℝ (Fin n))) := rfl

/-- Membership characterization for `constructionALattice`. -/
@[grind =]
theorem mem_constructionALattice_iff {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice C ↔
      ∃ z : Fin n → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ (fun i ↦ (z i : ZMod 2)) ∈ C := Iff.rfl

private lemma constructionALattice_le_intGrid {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    constructionALattice C ≤ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  rintro x ⟨z, hz, _⟩
  rw [show x = ∑ i : Fin n, z i • EuclideanSpace.basisFun (Fin n) ℝ i by
    ext i; rw [hz i, sum_zsmul_basisFun_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma two_smul_basisFun_mem_constructionA {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    (2 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ i ∈ constructionALattice C := by
  refine ⟨fun j ↦ if j = i then 2 else 0, fun j ↦ by simp [EuclideanSpace.basisFun_apply, eq_comm],
    ?_⟩
  have h0 : (fun j : Fin n ↦ ((if j = i then (2 : ℤ) else 0 : ℤ) : ZMod 2)) = 0 := by
    ext j; split_ifs; · exact (by decide : ((2 : ℤ) : ZMod 2) = 0)
    · simp
  rw [h0]; exact C.zero_mem

/-- Every binary Construction A lattice is discrete in `EuclideanSpace ℝ (Fin n)`. -/
instance instDiscreteTopologyConstructionALattice {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    DiscreteTopology (constructionALattice C) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) :=
    (ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)).isIntegral
      |>.discreteTopology
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion (constructionALattice_le_intGrid C))
    (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective (constructionALattice_le_intGrid C))

/-- Every binary Construction A lattice is a full-rank `ℤ`-lattice in `ℝ^n`. -/
instance instIsZLatticeConstructionALattice {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsZLattice ℝ (constructionALattice C) where
  span_top := by
    rw [eq_top_iff]; intro x _
    rw [show x = ∑ i : Fin n,
        (x.ofLp i / 2) • ((2 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ i) by
      ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply, smul_smul]]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (two_smul_basisFun_mem_constructionA C i))

/-- **Covolume of Binary Construction A**: `covolume = 2 ^ (n - finrank C)`. -/
theorem covolume_constructionALattice {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ZLattice.covolume (constructionALattice C) = (2 : ℝ) ^ (n - Module.finrank (ZMod 2) C) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L0 : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range b)
  have hUni := ZLattice.isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L0 := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L0 := ⟨hUni.span_eq_top⟩
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' (constructionALattice C) L0
    (constructionALattice_le_intGrid C)
  rw [hUni.covolume_eq_one, div_one] at hdiv
  let ψ : (Fin n → ℤ) ≃+ L0.toAddSubgroup :=
    { toFun := fun z ↦ ⟨∑ i : Fin n, z i • b i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      invFun := fun v i ↦ Int.floor ((v : EuclideanSpace ℝ (Fin n)).ofLp i)
      left_inv := fun z ↦ by ext i; dsimp; rw [sum_zsmul_basisFun_apply]; exact Int.floor_intCast _
      right_inv := fun v ↦ by
        obtain ⟨z, hz⟩ : ∃ z : Fin n → ℤ, ∀ i, (v : EuclideanSpace ℝ (Fin n)).ofLp i = (z i : ℝ) :=
          Submodule.span_induction (p := fun y _ ↦ ∃ z : Fin n → ℤ, ∀ i, y.ofLp i = (z i : ℝ))
            (by rintro _ ⟨j, rfl⟩; exact ⟨fun i ↦ if i = j then 1 else 0, fun i ↦ by
              simp [b, EuclideanSpace.basisFun_apply, eq_comm]⟩)
            ⟨0, fun _ ↦ by simp⟩
            (by rintro _ _ _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩; exact ⟨zx + zy, fun i ↦ by simp [hzx i, hzy i]⟩)
            (by rintro c _ _ ⟨zx, hzx⟩; exact ⟨c • zx, fun i ↦ by simp [hzx i]⟩) v.2
        apply Subtype.ext; ext i; dsimp; rw [sum_zsmul_basisFun_apply, hz i, Int.floor_intCast]
      map_add' := fun x y ↦ by apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib] }
  let q : L0.toAddSubgroup →+ ((Fin n → ZMod 2) ⧸ C) :=
    (C.mkQ.toAddMonoidHom.comp (AddMonoidHom.pi fun i : Fin n ↦
      (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) i))).comp
      ψ.symm.toAddMonoidHom
  have hsurj : Function.Surjective q := fun w ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective C w
    refine ⟨ψ (fun i ↦ (c i).val), ?_⟩
    change Submodule.Quotient.mk (fun i ↦ (((ψ.symm (ψ (fun i ↦ ((c i).val : ℤ)))) i : ℤ) : ZMod 2))
      = Submodule.Quotient.mk c
    rw [ψ.symm_apply_apply]; congr 1; ext i; simp
  have hker : q.ker = (constructionALattice C).toAddSubgroup.addSubgroupOf L0.toAddSubgroup := by
    ext v
    change (Submodule.Quotient.mk (fun i ↦ ((ψ.symm v i : ℤ) : ZMod 2)) : (Fin n → ZMod 2) ⧸ C) = 0
      ↔ (v : EuclideanSpace ℝ (Fin n)) ∈ constructionALattice C
    rw [Submodule.Quotient.mk_eq_zero, mem_constructionALattice_iff]
    refine ⟨fun hq ↦ ⟨ψ.symm v, fun i ↦ (congrArg (fun u : L0.toAddSubgroup ↦
      (u : EuclideanSpace ℝ (Fin n)).ofLp i) (ψ.apply_symm_apply v)).symm.trans
      (sum_zsmul_basisFun_apply _ i), hq⟩, fun ⟨z, hz, hzc⟩ ↦ ?_⟩
    have hzv : ψ.symm v = z := ψ.injective (by
      rw [ψ.apply_symm_apply]; apply Subtype.ext; ext i
      dsimp [ψ]; rw [hz i, sum_zsmul_basisFun_apply])
    simpa [hzv] using hzc
  have hrel : (constructionALattice C).toAddSubgroup.relIndex L0.toAddSubgroup =
      2 ^ (n - Module.finrank (ZMod 2) C) := by
    rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hsurj).toEquiv,
      Module.natCard_eq_pow_finrank (K := ZMod 2)]
    have hadd := Submodule.finrank_quotient_add_finrank C; rw [Module.finrank_fin_fun] at hadd
    simp [show Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ C) =
      n - Module.finrank (ZMod 2) C by omega]
  rw [hdiv, hrel]; push_cast; rfl

/-- **Minimal Norm & Packing Density of Binary Construction A** for minimum weight `≥ 4`. -/
theorem constructionALattice_minNorm_and_density {n : ℕ} (hn : 1 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hmin : ∀ c ∈ C, c ≠ 0 → 4 ≤ (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0).card) :
    ZLattice.minNorm (constructionALattice C) = 2 ∧
      EuclideanGeometry.IsSpherePacking 1
        (constructionALattice C : Set (EuclideanSpace ℝ (Fin n))) ∧
      ZLattice.packingDensity 1 (constructionALattice C) =
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) C : ℤ) - (n : ℤ)) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have := nontrivial_euclidean_fin hn
  have hmin_eq : ZLattice.minNorm (constructionALattice C) = 2 := by
    refine le_antisymm ?_ ((ZLattice.le_minNorm_iff (constructionALattice C)).mpr fun x hx hx0 ↦ ?_)
    · let v : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
      have hv_ne : v ≠ 0 := fun h ↦ by
        simpa [v, EuclideanSpace.basisFun_apply] using
          congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp ⟨0, hn⟩) h
      have hv_norm : ‖v‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two,
          (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩, mul_one]
      exact hv_norm ▸ ZLattice.minNorm_le_norm (two_smul_basisFun_mem_constructionA C ⟨0, hn⟩) hv_ne
    · suffices hsq : 4 ≤ ‖x‖ ^ 2 by nlinarith [norm_nonneg x]
      rcases mem_constructionALattice_iff.mp hx with ⟨z, hz, hzc⟩
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, hz]
      by_cases hc0 : (fun i ↦ (z i : ZMod 2)) = 0
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
          by_contra hall; push Not at hall; exact hx0 (by ext i; simp [hz i, hall i])
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mp (congrFun hc0 i) with ⟨t, ht⟩
        have ht' : z i = 2 * t := by exact_mod_cast ht
        have ht1 := int_one_le_sq_of_ne_zero (t := t) (fun h ↦ hi (by simp [ht', h]))
        have h4le : (4 : ℤ) ≤ z i ^ 2 := by rw [ht']; nlinarith
        exact_mod_cast h4le.trans
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i))
      · have hw := hmin _ hzc hc0
        have hsum_ge : ((Finset.univ.filter fun i : Fin n ↦ (z i : ZMod 2) ≠ 0).card : ℤ) ≤
            ∑ i : Fin n, z i ^ 2 :=
          ((by simp : ((Finset.univ.filter fun i : Fin n ↦ (z i : ZMod 2) ≠ 0).card : ℤ) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (z i : ZMod 2) ≠ 0), (1 : ℤ)).trans_le
            (Finset.sum_le_sum fun i hi ↦ int_one_le_sq_of_ne_zero fun h0 ↦
              (Finset.mem_filter.mp hi).2 (by simp [h0]))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              sq_nonneg _)
        exact_mod_cast (show (4 : ℤ) ≤ ∑ i : Fin n, z i ^ 2 by omega)
  refine ⟨hmin_eq, by simpa [hmin_eq] using
    ZLattice.isSpherePacking_minNorm_div_two (constructionALattice C), ?_⟩
  rw [ZLattice.packingDensity_def, covolume_constructionALattice]
  have hle : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le C
  rw [div_eq_mul_inv, mul_comm, ← zpow_natCast, ← zpow_neg]; congr 2; omega

private def hamming8ParityCheck : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun c := ![c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7,
               c 4 + c 5 + c 6 + c 7, c 2 + c 3 + c 6 + c 7, c 1 + c 3 + c 5 + c 7]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private lemma hamming8_ne_pair : ∀ a b : Fin 8, a ≠ b →
    let f : Fin 8 → ZMod 2 := fun i ↦ if i = a ∨ i = b then 1 else 0
    f 4 + f 5 + f 6 + f 7 = 0 → f 2 + f 3 + f 6 + f 7 = 0 → f 1 + f 3 + f 5 + f 7 = 0 →
    False := by decide

/-- The extended binary Hamming `[8, 4, 4]` code in `Fin 8 → ZMod 2`. -/
def extendedHamming8Code : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  LinearMap.ker hamming8ParityCheck

/-- Unfolding identity for `extendedHamming8Code`. -/
theorem extendedHamming8Code_def : extendedHamming8Code =
    ({ carrier := extendedHamming8Code.carrier, add_mem' := extendedHamming8Code.add_mem',
       zero_mem' := extendedHamming8Code.zero_mem', smul_mem' := extendedHamming8Code.smul_mem' } :
      Submodule (ZMod 2) (Fin 8 → ZMod 2)) := rfl

/-- Membership characterization for `extendedHamming8Code`. -/
@[grind =]
theorem mem_extendedHamming8Code_iff {c : Fin 8 → ZMod 2} :
    c ∈ extendedHamming8Code ↔
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 = 0 ∧
      c 4 + c 5 + c 6 + c 7 = 0 ∧ c 2 + c 3 + c 6 + c 7 = 0 ∧ c 1 + c 3 + c 5 + c 7 = 0 := by
  change hamming8ParityCheck c = 0 ↔ _
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h1, h2, h3⟩ ↦ by
    ext i; fin_cases i <;> simp [hamming8ParityCheck, h0, h1, h2, h3]⟩ <;>
    [have hi := congrFun h 0; have hi := congrFun h 1;
     have hi := congrFun h 2; have hi := congrFun h 3] <;>
    simpa [hamming8ParityCheck] using hi

/-- **Construction A on Extended Hamming `[8, 4, 4]`**: recovers `finrank = 4`, `d_min ≥ 4`,
`covolume = 16`, `minNorm = 2`, center density `1 / 16`, and packing density `π⁴ / 384`. -/
theorem constructionALattice_extendedHamming8Code :
    Module.finrank (ZMod 2) extendedHamming8Code = 4 ∧
      (∀ c ∈ extendedHamming8Code, c ≠ 0 →
        4 ≤ (Finset.univ.filter fun i : Fin 8 ↦ c i ≠ 0).card) ∧
      ZLattice.covolume (constructionALattice extendedHamming8Code) = 16 ∧
      ZLattice.minNorm (constructionALattice extendedHamming8Code) = 2 ∧
      (ZLattice.minNorm (constructionALattice extendedHamming8Code) / 2) ^ 8 /
          ZLattice.covolume (constructionALattice extendedHamming8Code) = 1 / 16 ∧
      ZLattice.canonicalPackingDensity (constructionALattice extendedHamming8Code) =
        Real.pi ^ 4 / 384 := by
  have hsurj : LinearMap.range hamming8ParityCheck = ⊤ := by
    rw [eq_top_iff]; intro y _
    refine ⟨![y 0 + y 1 + y 2 + y 3, y 3, y 2, 0, y 1, 0, 0, 0], ?_⟩
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    ext i; fin_cases i
    · dsimp [hamming8ParityCheck]
      rw [show y 0 + y 1 + y 2 + y 3 + y 3 + y 2 + 0 + y 1 + 0 + 0 + 0 =
        y 0 + (y 1 + y 1) + (y 2 + y 2) + (y 3 + y 3) by ring]; simp [h2]
    all_goals simp [hamming8ParityCheck]
  have hfinrank : Module.finrank (ZMod 2) extendedHamming8Code = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker hamming8ParityCheck
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change Module.finrank (ZMod 2) (LinearMap.ker hamming8ParityCheck) = 4; omega
  have hmin : ∀ c ∈ extendedHamming8Code, c ≠ 0 →
      4 ≤ (Finset.univ.filter fun i : Fin 8 ↦ c i ≠ 0).card := by
    intro c hc hc0; rcases mem_extendedHamming8Code_iff.mp hc with ⟨h0, h1, h2, h3⟩
    have hz2 : ∀ x : ZMod 2, x = if x ≠ 0 then 1 else 0 := by decide
    let S : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ c i ≠ 0
    have h2dvd : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff S.card 2).mp (by
      have htot : ∑ i : Fin 8, c i = 0 := by simpa [Fin.sum_univ_eight, add_assoc] using h0
      rw [← htot, Finset.sum_congr rfl fun i _ ↦ hz2 (c i), Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one])
    have hne0 : S.card ≠ 0 := fun h0' ↦ hc0 (by
      ext i; by_contra hi; have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [Finset.card_eq_zero.mp h0'] at hmem; exact Finset.notMem_empty i hmem)
    have hne2 : S.card ≠ 2 := fun h2' ↦ by
      rcases Finset.card_eq_two.mp h2' with ⟨a, b, hab, hSab⟩
      have hcval : ∀ i : Fin 8, c i = if i = a ∨ i = b then 1 else 0 := fun i ↦ by
        by_cases hmem : i ∈ S
        · have hi1 : c i = 1 := by
            have hne := (Finset.mem_filter.mp hmem).2
            have h := hz2 (c i); simp only [hne, ne_eq, not_false_eq_true, ite_true] at h; exact h
          rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hmem; simp [hi1, hmem]
        · have hi0 : c i = 0 := by
            by_contra hne; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have hnot : ¬ (i = a ∨ i = b) := fun h ↦
            hmem (by rw [hSab, Finset.mem_insert, Finset.mem_singleton]; exact h)
          simp [hi0, hnot]
      rw [hcval 4, hcval 5, hcval 6, hcval 7] at h1; rw [hcval 2, hcval 3, hcval 6, hcval 7] at h2
      rw [hcval 1, hcval 3, hcval 5, hcval 7] at h3; exact hamming8_ne_pair a b hab h1 h2 h3
    change 4 ≤ S.card; omega
  have hcov : ZLattice.covolume (constructionALattice extendedHamming8Code) = 16 := by
    rw [covolume_constructionALattice, hfinrank]; norm_num
  obtain ⟨hmn, _, hpd⟩ :=
    constructionALattice_minNorm_and_density (by decide) extendedHamming8Code hmin
  refine ⟨hfinrank, hmin, hcov, hmn, by rw [hmn, hcov]; norm_num, ?_⟩
  rw [ZLattice.canonicalPackingDensity_def, hmn, show (2 : ℝ) / 2 = 1 by norm_num, hpd, hfinrank,
    volume_real_unitBall_eight]; norm_num; ring

/-! ### Section 4: Rankin Bounds, Delsarte LP PSD Bound, and `τ₈ = 240` Tightness -/

/-- **Rankin's First Bound**: any spherical code with maximal inner product `c < 0` has
cardinality `≤ 1 - c⁻¹`. -/
theorem rankin_first_bound {d : ℕ} {c : ℝ} (hc : c < 0)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : EuclideanGeometry.IsSphericalCode d c C) :
    (C.ncard : ℝ) ≤ 1 - c⁻¹ := by
  have hfin : C.Finite := hC.finite (hc.trans zero_lt_one)
  let s : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  rw [← (show s.card = C.ncard by rw [← Set.ncard_coe_finset s, hfin.coe_toFinset])]
  by_cases hs0 : s.card = 0
  · rw [hs0, Nat.cast_zero]; linarith [inv_lt_zero.mpr hc]
  · have hnpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hnorm : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, ⟪x, y⟫ := by
      rw [show ∑ x ∈ s, ∑ y ∈ s, ⟪x, y⟫ = ‖∑ x ∈ s, x‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun x _ ↦ (inner_sum _ _ _).symm]
      exact sq_nonneg _
    have hle : ∑ x ∈ s, ∑ y ∈ s, ⟪x, y⟫ ≤
        (s.card : ℝ) * (1 + ((s.card : ℝ) - 1) * c) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxC := hfin.mem_toFinset.mp hx
      rw [← Finset.add_sum_erase s (fun y ↦ ⟪x, y⟫) hx, real_inner_self_eq_norm_sq, hC.1 x hxC,
        one_pow]
      have hcard_e : ((s.erase x).card : ℝ) = (s.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.one_le_card.mpr ⟨x, hx⟩),
          Nat.cast_one]
      have herase : ∑ y ∈ s.erase x, ⟪x, y⟫ ≤ ((s.card : ℝ) - 1) * c := by
        rw [← hcard_e, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun y hy ↦
          hC.2 hxC (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hy))
            (Finset.ne_of_mem_erase hy).symm
      linarith
    have h1 : 0 ≤ 1 + ((s.card : ℝ) - 1) * c := nonneg_of_mul_nonneg_right (by linarith) hnpos
    have h3 : (s.card : ℝ) - 1 ≤ 1 / (-c) := (le_div_iff₀ (neg_pos.mpr hc)).mpr (by linarith)
    rw [one_div, inv_neg] at h3; linarith

private lemma orthoplex_bound_aux :
    ∀ (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪x, y⟫ ≤ 0) →
      s.card ≤ 2 * d := by
  intro d; induction d with
  | zero =>
    intro E _ _ _ hdim s hnorm _; have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    by_cases hs : s.Nonempty
    · rcases hs with ⟨x, hx⟩; have h1 := hnorm x hx; rw [Subsingleton.elim x 0, norm_zero] at h1
      norm_num at h1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  | succ d ih =>
    intro E _ _ _ hdim s hnorm hpair; classical
    by_cases hs : s.Nonempty
    · rcases hs with ⟨u, hu⟩; have hu1 : ‖u‖ = 1 := hnorm u hu
      have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu1
      have hWdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = d := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
        rw [finrank_span_singleton hu0, hdim] at hadd; omega
      let t : Finset E := (s.erase u).erase (-u)
      have ht_sub : ∀ x ∈ t, x ∈ s ∧ x ≠ u ∧ x ≠ -u := fun x hx ↦
        let h1 := Finset.mem_erase.mp hx; let h2 := Finset.mem_erase.mp h1.2; ⟨h2.2, h2.1, h1.1⟩
      let proj : E → E := fun x ↦ x - ⟪x, u⟫ • u
      have hproj_mem : ∀ x : E, proj x ∈ (ℝ ∙ u)ᗮ := fun x ↦ by
        rw [Submodule.mem_orthogonal]; intro v hv
        rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
        rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1]
        simp [real_inner_comm]
      have hproj_ne : ∀ x ∈ t, proj x ≠ 0 := fun x hx h0 ↦ by
        rcases ht_sub x hx with ⟨hxs, hxu, hxnu⟩; have hx_eq : x = ⟪x, u⟫ • u := sub_eq_zero.mp h0
        have hnormx : |⟪x, u⟫| = 1 := by
          simpa [norm_smul, hu1, hnorm x hxs] using (congrArg norm hx_eq).symm
        rw [abs_of_nonpos (hpair x hxs u hu hxu)] at hnormx
        rw [show ⟪x, u⟫ = -1 by linarith, neg_one_smul] at hx_eq; exact hxnu hx_eq
      have hproj_inner : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪proj x, proj y⟫ ≤ 0 := fun x hx y hy hxy ↦ by
        rcases ht_sub x hx with ⟨hxs, hxu, _⟩; rcases ht_sub y hy with ⟨hys, hyu, _⟩
        rw [show ⟪proj x, proj y⟫ = ⟪x, y⟫ - ⟪x, u⟫ * ⟪y, u⟫ by
          simp only [proj, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hu1, one_pow, mul_one, conj_trivial]
          rw [real_inner_comm u y]; ring]
        linarith [hpair x hxs y hys hxy,
          mul_nonneg_of_nonpos_of_nonpos (hpair x hxs u hu hxu) (hpair y hys u hu hyu)]
      let q : E → (ℝ ∙ u)ᗮ := fun x ↦ ⟨‖proj x‖⁻¹ • proj x, (ℝ ∙ u)ᗮ.smul_mem _ (hproj_mem x)⟩
      have hq_norm : ∀ x ∈ t, ‖q x‖ = 1 := fun x hx ↦ by
        have hpos := norm_pos_iff.mpr (hproj_ne x hx); change ‖‖proj x‖⁻¹ • proj x‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hq_inner : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪q x, q y⟫ ≤ 0 := fun x hx y hy hxy ↦ by
        change ⟪‖proj x‖⁻¹ • proj x, ‖proj y‖⁻¹ • proj y⟫ ≤ 0
        rw [inner_smul_left, inner_smul_right, conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
            (hproj_inner x hx y hy hxy))
      have hq_inj : Set.InjOn q (t : Set E) := fun x hx y hy hxy ↦ by
        by_contra hne; have hle0 := hq_inner x hx y hy hne
        rw [hxy, real_inner_self_eq_norm_sq, hq_norm y hy] at hle0; norm_num at hle0
      have hqt_card : (t.image q).card ≤ 2 * d := ih (ℝ ∙ u)ᗮ hWdim (t.image q)
        (fun w hw ↦ let ⟨x, hx, hxq⟩ := Finset.mem_image.mp hw; hxq ▸ hq_norm x hx)
        (fun w₁ hw₁ w₂ hw₂ hne ↦ by
          rcases Finset.mem_image.mp hw₁ with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hw₂ with ⟨y, hy, rfl⟩
          exact hq_inner x hx y hy fun h ↦ hne (congrArg q h))
      rw [Finset.card_image_of_injOn hq_inj] at hqt_card
      have hs_card : s.card ≤ t.card + 2 := by
        have h1 : (s.erase u).card ≤ t.card + 1 := by
          by_cases hnu : -u ∈ s.erase u
          · rw [show t = (s.erase u).erase (-u) from rfl, Finset.card_erase_of_mem hnu]; omega
          · rw [show t = (s.erase u).erase (-u) from rfl, Finset.erase_eq_of_notMem hnu]; omega
        rw [Finset.card_erase_of_mem hu] at h1; omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- **Rankin's Orthoplex Bound**: any spherical code in `ℝ^d` with `c = 0` has size `≤ 2 * d`. -/
theorem rankin_orthoplex_bound {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : EuclideanGeometry.IsSphericalCode d 0 C) : C.ncard ≤ 2 * d := by
  have hfin : C.Finite := hC.finite zero_lt_one
  let s : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  rw [← (show s.card = C.ncard by rw [← Set.ncard_coe_finset s, hfin.coe_toFinset])]
  exact orthoplex_bound_aux d (EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin s
    (fun x hx ↦ hC.1 x (hfin.mem_toFinset.mp hx))
    (fun x hx y hy hxy ↦ hC.2 (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) hxy)

private lemma delsarte_lp_core {d : ℕ} {c a₀ : ℝ} {f : ℝ[X]} (ha₀ : 0 < a₀)
    (hf1 : 0 ≤ f.eval 1) (hf_le : ∀ t ∈ Set.Icc (-1 : ℝ) c, f.eval t ≤ 0)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : EuclideanGeometry.IsSphericalCode d c C)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : ∀ x ∈ s, x ∈ C)
    (hlower : a₀ * (s.card : ℝ) ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s, f.eval ⟪x, y⟫) :
    (s.card : ℝ) ≤ f.eval 1 / a₀ := by
  classical
  by_cases hs0 : s.card = 0
  · rw [hs0, Nat.cast_zero]; exact div_nonneg hf1 ha₀.le
  · have hnpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hupper : ∑ x ∈ s, ∑ y ∈ s, f.eval ⟪x, y⟫ ≤ (s.card : ℝ) * f.eval 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [← Finset.add_sum_erase s (fun y ↦ f.eval ⟪x, y⟫) hx, real_inner_self_eq_norm_sq,
        hC.1 x (hs x hx), one_pow]
      have herase : ∑ y ∈ s.erase x, f.eval ⟪x, y⟫ ≤ 0 := Finset.sum_nonpos fun y hy ↦
        hf_le ⟪x, y⟫ ⟨by
          have hcs := abs_real_inner_le_norm x y
          rw [hC.1 x (hs x hx), hC.1 y (hs y (Finset.mem_of_mem_erase hy)), mul_one] at hcs
          linarith [(abs_le.mp hcs).1],
          hC.2 (hs x hx) (hs y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm⟩
      linarith
    rw [le_div_iff₀ ha₀]; nlinarith

/-- **Delsarte's Linear-Programming PSD Polynomial Upper Bound (Feature-Map Form)**. -/
theorem delsarte_lp_sphericalCode_featureMap_bound {d m : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c < 1)
    (f : ℝ[X]) (a₀ : ℝ) (ha₀ : 0 < a₀) (a : Fin m → ℝ) (ha : ∀ k, 0 ≤ a k)
    (M : Fin m → ℕ) (φ : (k : Fin m) → EuclideanSpace ℝ (Fin d) → Fin (M k) → ℝ)
    (hf_eq : ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖y‖ = 1 →
      f.eval ⟪x, y⟫ = a₀ + ∑ k : Fin m, a k * ∑ j : Fin (M k), φ k x j * φ k y j)
    (hf_le : ∀ t ∈ Set.Icc (-1 : ℝ) c, f.eval t ≤ 0)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : EuclideanGeometry.IsSphericalCode d c C) :
    (C.ncard : ℝ) ≤ f.eval 1 / a₀ ∧ f.eval 1 / a₀ = 1 + (f.eval 1 - a₀) / a₀ := by
  refine ⟨?_, by field_simp [ha₀.ne']; ring⟩
  have hfin : C.Finite := hC.finite hc
  let s : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  rw [← (show s.card = C.ncard by rw [← Set.ncard_coe_finset s, hfin.coe_toFinset])]
  have hf1 : 0 ≤ f.eval 1 := by
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hu : ‖u‖ = 1 := by simp [u]
    have h1 := hf_eq u u hu hu; rw [real_inner_self_eq_norm_sq, hu, one_pow] at h1; rw [h1]
    exact add_nonneg ha₀.le (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (ha k) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _))
  refine delsarte_lp_core ha₀ hf1 hf_le hC s (fun x hx ↦ hfin.mem_toFinset.mp hx) ?_
  have hrew : ∀ x ∈ s, ∑ y ∈ s, f.eval ⟪x, y⟫ = (s.card : ℝ) * a₀ +
      ∑ k : Fin m, a k * ∑ j : Fin (M k), φ k x j * ∑ y ∈ s, φ k y j := fun x hx ↦ by
    rw [Finset.sum_congr rfl fun y hy ↦
      hf_eq x y (hC.1 x (hfin.mem_toFinset.mp hx)) (hC.1 y (hfin.mem_toFinset.mp hy)),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact congrArg (a k * ·) (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm)
  have hstep : ∑ x ∈ s, ∑ y ∈ s, f.eval ⟪x, y⟫ =
      a₀ * (s.card : ℝ) ^ 2 + ∑ k : Fin m, a k * ∑ j : Fin (M k), (∑ x ∈ s, φ k x j) ^ 2 := by
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show (s.card : ℝ) * ((s.card : ℝ) * a₀) = a₀ * (s.card : ℝ) ^ 2 by ring]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact congrArg (a k * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, sq])
  have hnn : 0 ≤ ∑ k : Fin m, a k * ∑ j : Fin (M k), (∑ x ∈ s, φ k x j) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  rw [hstep]; linarith

/-- **Delsarte's Linear-Programming Bound (Gegenbauer Form)** for `d ≥ 2`. -/
theorem delsarte_lp_sphericalCode_gegenbauer_bound {d m : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c < 1)
    (f : ℝ[X]) (a : Fin (m + 1) → ℝ) (ha₀ : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf_eq : f = ∑ k : Fin (m + 1),
      Polynomial.C (a k) * EuclideanGeometry.normalizedTraceFreePoly d k.val)
    (hf_le : ∀ t ∈ Set.Icc (-1 : ℝ) c, f.eval t ≤ 0) :
    (EuclideanGeometry.sphericalCodeMaxCard d c : ℝ) ≤ f.eval 1 / a 0 := by
  obtain ⟨C, hCfin, hCcard, hC⟩ :=
    EuclideanGeometry.exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard d hc
  rw [← hCcard]; let s : Finset (EuclideanSpace ℝ (Fin d)) := hCfin.toFinset
  rw [← (show s.card = C.ncard by rw [← Set.ncard_coe_finset s, hCfin.coe_toFinset])]
  have heval : ∀ t : ℝ, f.eval t =
      ∑ k : Fin (m + 1), a k * (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval t :=
    fun t ↦ by rw [hf_eq, ← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
  have hf1 : 0 ≤ f.eval 1 := by
    rw [heval 1]; exact Finset.sum_nonneg fun k _ ↦ by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.normalizedTraceFreePoly_eq_sphericalGegenbauerPoly
        hd, KnotTheory.FaryMilnorVirtualDelsarte.eval_one_sphericalGegenbauerPoly ℝ hd]
      linarith [ha k]
  refine delsarte_lp_core ha₀ hf1 hf_le hC s (fun x hx ↦ hCfin.mem_toFinset.mp hx) ?_
  have hswap : ∑ x ∈ s, ∑ y ∈ s, f.eval ⟪x, y⟫ = ∑ k : Fin (m + 1),
      a k * ∑ x ∈ s, ∑ y ∈ s, (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval ⟪x, y⟫ := by
    simp_rw [heval]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
  have h0term : a 0 * ∑ x ∈ s, ∑ y ∈ s,
      (EuclideanGeometry.normalizedTraceFreePoly d (0 : Fin (m + 1)).val).eval ⟪x, y⟫ =
      a 0 * (s.card : ℝ) ^ 2 := by
    simp [KnotTheory.FaryMilnorVirtualDelsarte.normalizedTraceFreePoly_eq_sphericalGegenbauerPoly
      hd, KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_zero, sq]
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), a k * ∑ x ∈ s, ∑ y ∈ s,
      (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval ⟪x, y⟫ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (by
      simpa using EuclideanGeometry.sum_normalizedTraceFreePoly_nonneg hd
        k.val s (fun _ ↦ 1) id (fun x hx ↦ hC.1 x (hCfin.mem_toFinset.mp hx)))
  linarith

/-- Degree-6 Odlyzko-Sloane polynomial for `d = 8`: `(t + 1) (t + 1/2)² t² (t - 1/2)`. -/
noncomputable def odlyzkoSloanePoly8 : ℝ[X] :=
  (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
    Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 / 2))

/-- Unfolding identity for `odlyzkoSloanePoly8`. -/
theorem odlyzkoSloanePoly8_def : odlyzkoSloanePoly8 =
    (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 / 2)) := by rw [odlyzkoSloanePoly8]

/-- Evaluation formula for `odlyzkoSloanePoly8`. -/
@[simp, grind =]
theorem odlyzkoSloanePoly8_eval (t : ℝ) :
    odlyzkoSloanePoly8.eval t = (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2) := by
  simp [odlyzkoSloanePoly8]

/-- Nonpositivity of `odlyzkoSloanePoly8` on `[-1, 1/2]`. -/
theorem odlyzkoSloanePoly8_eval_nonpos {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 2)) :
    odlyzkoSloanePoly8.eval t ≤ 0 := by
  rw [odlyzkoSloanePoly8_eval]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (sq_nonneg _)) (by linarith [ht.2])

/-- Value of `odlyzkoSloanePoly8` at `t = 1`: `f(1) = 9 / 4`. -/
theorem odlyzkoSloanePoly8_eval_one : odlyzkoSloanePoly8.eval 1 = 9 / 4 := by
  rw [odlyzkoSloanePoly8_eval]; norm_num

/-- Exact Gegenbauer coefficients of `odlyzkoSloanePoly8` in dimension `8`. -/
noncomputable def odlyzkoSloaneCoeffs8 : Fin 7 → ℝ :=
  ![3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128]

/-- Unfolding identity for `odlyzkoSloaneCoeffs8`. -/
theorem odlyzkoSloaneCoeffs8_def : odlyzkoSloaneCoeffs8 =
    ![3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128] := by
  rw [odlyzkoSloaneCoeffs8]

/-- Exact spherical Gegenbauer expansion of `odlyzkoSloanePoly8` in dimension `8`, with positive
coefficients and Delsarte ratio `f(1) / c₀ = 240`. -/
theorem odlyzkoSloanePoly8_gegenbauer_expansion :
    odlyzkoSloanePoly8 = ∑ k : Fin 7, Polynomial.C (odlyzkoSloaneCoeffs8 k) *
        EuclideanGeometry.normalizedTraceFreePoly 8 k.val ∧
      (∀ k : Fin 7, 0 < odlyzkoSloaneCoeffs8 k) ∧
      odlyzkoSloanePoly8.eval 1 / odlyzkoSloaneCoeffs8 0 = 240 := by
  have hexp : odlyzkoSloanePoly8 = ∑ k : Fin 7, Polynomial.C (odlyzkoSloaneCoeffs8 k) *
      EuclideanGeometry.normalizedTraceFreePoly 8 k.val := by
    simp_rw [KnotTheory.FaryMilnorVirtualDelsarte.normalizedTraceFreePoly_eq_sphericalGegenbauerPoly
      (n := 8) (by decide)]
    apply Polynomial.funext; intro t
    have h2 : (KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly ℝ 8 2).eval t =
        (8 * t ^ 2 - 1) / 7 := by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_add_two ℝ 8 0,
        KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_one,
        KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_zero]; simp; ring
    have h3 : (KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly ℝ 8 3).eval t =
        (10 * t ^ 3 - 3 * t) / 7 := by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_add_two ℝ 8 1,
        KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_one]; simp [h2]; ring
    have h4 : (KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly ℝ 8 4).eval t =
        (40 * t ^ 4 - 20 * t ^ 2 + 1) / 21 := by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_add_two ℝ 8 2]
      simp [h2, h3]; ring
    have h5 : (KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly ℝ 8 5).eval t =
        (56 * t ^ 5 - 40 * t ^ 3 + 5 * t) / 21 := by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_add_two ℝ 8 3]
      simp [h3, h4]; ring
    have h6 : (KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly ℝ 8 6).eval t =
        (896 * t ^ 6 - 840 * t ^ 4 + 180 * t ^ 2 - 5) / 231 := by
      rw [KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_add_two ℝ 8 4]
      simp [h4, h5]; ring
    rw [odlyzkoSloanePoly8_eval, ← Polynomial.coe_evalRingHom, map_sum, Fin.sum_univ_seven]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 7).val = 3 from rfl,
      show (4 : Fin 7).val = 4 from rfl, show (5 : Fin 7).val = 5 from rfl,
      show (6 : Fin 7).val = 6 from rfl,
      KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_zero,
      KnotTheory.FaryMilnorVirtualDelsarte.sphericalGegenbauerPoly_one,
      Polynomial.eval_one, Polynomial.eval_X, h2, h3, h4, h5, h6, odlyzkoSloaneCoeffs8,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨hexp, fun k ↦ by fin_cases k <;> simp [odlyzkoSloaneCoeffs8], ?_⟩
  rw [odlyzkoSloanePoly8_eval_one]; simp [odlyzkoSloaneCoeffs8]; norm_num

/-- **Unconditional Exact 8-Dimensional Kissing Number (`τ₈ = 240`)** under standard Lean axioms. -/
theorem kissingNumber_eight_eq_240 : EuclideanGeometry.kissingNumber 8 = 240 := by
  have hge := contactDegree_e8EuclideanLattice_and_le_kissing.2.2
  have hle_real : (EuclideanGeometry.kissingNumber 8 : ℝ) ≤ 240 := by
    rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half]
    have hlp := delsarte_lp_sphericalCode_gegenbauer_bound (d := 8) (m := 6) (by decide)
      (by norm_num : (1 / 2 : ℝ) < 1) odlyzkoSloanePoly8 odlyzkoSloaneCoeffs8
      (odlyzkoSloanePoly8_gegenbauer_expansion.2.1 0)
      (fun k ↦ (odlyzkoSloanePoly8_gegenbauer_expansion.2.1 k).le)
      odlyzkoSloanePoly8_gegenbauer_expansion.1 (fun _ ht ↦ odlyzkoSloanePoly8_eval_nonpos ht)
    rwa [odlyzkoSloanePoly8_gegenbauer_expansion.2.2] at hlp
  have hle : EuclideanGeometry.kissingNumber 8 ≤ 240 := by exact_mod_cast hle_real
  omega

/-- **Unified `D₄`, `E₈`, Leech (`Λ₂₄`), and Construction A Density & Kissing Summary**. -/
theorem leechE8_kissingLattice_densityCompute :
    ((ZLattice.minNorm PaperLib.ZLattice.d4Lattice / 2) ^ 4 /
        ZLattice.covolume PaperLib.ZLattice.d4Lattice = 1 / 8 ∧
      ZLattice.canonicalPackingDensity PaperLib.ZLattice.d4Lattice = Real.pi ^ 2 / 16 ∧
      EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
        (PaperLib.ZLattice.d4Lattice : Set (EuclideanSpace ℝ (Fin 4))) 0 = 24 ∧
      24 ≤ EuclideanGeometry.kissingNumber 4) ∧
    ((ZLattice.minNorm e8EuclideanLattice / 2) ^ 8 / ZLattice.covolume e8EuclideanLattice = 1 / 16 ∧
      ZLattice.canonicalPackingDensity e8EuclideanLattice = Real.pi ^ 4 / 384 ∧
      EuclideanGeometry.contactDegree (Real.sqrt 2 / 2)
        (e8EuclideanLattice : Set (EuclideanSpace ℝ (Fin 8))) 0 = 240 ∧
      EuclideanGeometry.kissingNumber 8 = 240) ∧
    ((ZLattice.minNorm TauCeti.euclideanLeechLattice / 2) ^ 24 /
        ZLattice.covolume TauCeti.euclideanLeechLattice = 1 ∧
      ZLattice.canonicalPackingDensity TauCeti.euclideanLeechLattice =
        Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ∧
      EuclideanGeometry.contactDegree 1
        (TauCeti.euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) 0 = 196560 ∧
      196560 ≤ EuclideanGeometry.kissingNumber 24) ∧
    (ZLattice.covolume (constructionALattice extendedHamming8Code) = 16 ∧
      ZLattice.minNorm (constructionALattice extendedHamming8Code) = 2 ∧
      ZLattice.canonicalPackingDensity (constructionALattice extendedHamming8Code) =
        Real.pi ^ 4 / 384) :=
  ⟨⟨d4Lattice_centerDensity_and_kissing.1, PaperLib.ZLattice.canonicalPackingDensity_d4Lattice,
      d4Lattice_centerDensity_and_kissing.2.1, d4Lattice_centerDensity_and_kissing.2.2⟩,
    ⟨canonicalPackingDensity_e8EuclideanLattice.1, canonicalPackingDensity_e8EuclideanLattice.2,
      contactDegree_e8EuclideanLattice_and_le_kissing.1, kissingNumber_eight_eq_240⟩,
    ⟨leechLattice_centerDensity_and_kissing.1, leechLattice_centerDensity_and_kissing.2.1,
      TauCeti.contactDegree_euclideanLeechLattice_zero, leechLattice_centerDensity_and_kissing.2.2⟩,
    ⟨constructionALattice_extendedHamming8Code.2.2.1,
      constructionALattice_extendedHamming8Code.2.2.2.1,
      constructionALattice_extendedHamming8Code.2.2.2.2.2⟩⟩

end PaperLib.Geometry.RearrangePackingLaman
end
