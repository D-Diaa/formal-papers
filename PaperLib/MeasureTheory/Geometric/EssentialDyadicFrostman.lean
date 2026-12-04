module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.MeasureTheory.Geometric.EssentialDyadicContent
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import PaperLib.MeasureTheory.Covering.HalfBallBesicovitch
import PaperLib.MeasureTheory.Geometric.GaugeHausdorff

/-!
# Multi-Round Dyadic-Capped Branching for Essential Content

This module proves the core multi-round dyadic-capped branching lemma for the `μ`-essential dyadic
Hausdorff content `PaperLib.MeasureTheory.essentialDyadicContent` on a finite-dimensional real
normed space `E`, combining the finite half-ball Besicovitch measure extraction
(`PaperLib.MeasureTheory.exists_finset_pairwiseDisjoint_closedBall_measure_ge`) with the essential
dyadic content infrastructure of `PaperLib.MeasureTheory.Geometric.EssentialDyadicContent`. All
results are proved under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.exists_essentialDyadic_branching`: given a Borel probability measure `μ`
  with lower Hausdorff dimension strictly above `s > 0`, a bi-Lipschitz chart `Ψ : E → ℝ^d`, a
  `μ`-almost-everywhere half-ball `limsup` cover satisfying lower content and upper measure bounds
  on shrunken boundary-null balls, and an open set `U ⊆ Ψ ⁻¹' [0, 1)^d` with positive essential
  dyadic content, constructs a finite family of pairwise disjoint shrunken closed balls inside `U`
  with positive weights obeying the `s`-dimensional Frostman cap on every unit dyadic cube and
  capturing at least a `(2 * (4^d + 1))⁻¹` fraction of the essential dyadic content of `U`.

## References

- É. Daviaud, *A dimensional mass transference principle for Borel probability measures and
  applications*, Advances in Mathematics **474** (2025), 110304, Section 3.
  DOI: `10.1016/j.aim.2025.110304`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995.
  DOI: `10.1017/CBO9780511623813`.
-/

public section

open Filter Metric Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Private Helpers: Dyadic Neighborhoods and Geometric Packing -/

section DyadicNeighborhood

private lemma dyadicUnitContent_iUnion_le {d : ℕ} {ι : Type*} [Countable ι] (s : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin d))) :
    dyadicUnitContent d s (⋃ i, S i) ≤ ∑' i, dyadicUnitContent d s (S i) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  obtain ⟨η, hη_pos, hη_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ι
  have hpick : ∀ i : ι, ∃ 𝒰 : Set (UnitDyadicCube d),
      S i ⊆ ⋃ Q ∈ 𝒰, Q.toSet ∧
      ∑' Q : 𝒰, Q.1.weight s < dyadicUnitContent d s (S i) + η i := fun i ↦ by
    have hfin : dyadicUnitContent d s (S i) ≠ ⊤ :=
      ne_top_of_le_ne_top htop.ne (le_tsum (fun j ↦ dyadicUnitContent d s (S j)) i)
    have hlt : dyadicUnitContent d s (S i) < dyadicUnitContent d s (S i) + η i :=
      ENNReal.lt_add_right hfin (ENNReal.coe_pos.mpr (hη_pos i)).ne'
    nth_rw 1 [dyadicUnitContent_def] at hlt
    simpa only [iInf_lt_iff, exists_prop] using hlt
  choose 𝒰 h𝒰cov h𝒰sum using hpick
  have hcov : (⋃ i, S i) ⊆ ⋃ Q ∈ (⋃ i, 𝒰 i), Q.toSet :=
    iUnion_subset fun i ↦ (h𝒰cov i).trans (biUnion_subset_biUnion_left (subset_iUnion 𝒰 i))
  rw [dyadicUnitContent_def]
  refine (iInf₂_le (⋃ i, 𝒰 i) hcov).trans ?_
  have hsub_tsum : ∀ T : Set (UnitDyadicCube d),
      ∑' Q : T, Q.1.weight s = ∑' Q : UnitDyadicCube d, if Q ∈ T then Q.weight s else 0 :=
    fun T ↦ by
      rw [tsum_subtype (s := T) (f := fun Q ↦ Q.weight s)]
      exact tsum_congr fun Q ↦ by by_cases h : Q ∈ T <;> simp [h]
  have hle_sum : ∑' Q : (⋃ i, 𝒰 i : Set (UnitDyadicCube d)), Q.1.weight s ≤
      ∑' i, ∑' Q : 𝒰 i, Q.1.weight s := by
    simp_rw [hsub_tsum]
    rw [tsum_comm]
    refine tsum_le_tsum fun Q ↦ ?_
    by_cases hQ : Q ∈ ⋃ i, 𝒰 i
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hQ
      rw [ite_eq_left_iff.mpr fun h ↦ (h hQ).elim]
      calc Q.weight s = if Q ∈ 𝒰 i₀ then Q.weight s else 0 :=
            (ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim).symm
        _ ≤ ∑' i, if Q ∈ 𝒰 i then Q.weight s else 0 :=
            le_tsum (fun i ↦ if Q ∈ 𝒰 i then Q.weight s else 0) i₀
    · simp [hQ]
  calc ∑' Q : (⋃ i, 𝒰 i : Set (UnitDyadicCube d)), Q.1.weight s
      ≤ ∑' i, ∑' Q : 𝒰 i, Q.1.weight s := hle_sum
    _ ≤ ∑' i, (dyadicUnitContent d s (S i) + η i) := tsum_le_tsum fun i ↦ (h𝒰sum i).le
    _ = (∑' i, dyadicUnitContent d s (S i)) + ∑' i, (η i : ℝ≥0∞) := tsum_add
    _ ≤ (∑' i, dyadicUnitContent d s (S i)) + ε := add_le_add_right hη_sum.le _

private lemma dyadicUnitContent_union_le {d : ℕ} (s : ℝ)
    (A B : Set (EuclideanSpace ℝ (Fin d))) :
    dyadicUnitContent d s (A ∪ B) ≤ dyadicUnitContent d s A + dyadicUnitContent d s B := by
  have h := dyadicUnitContent_iUnion_le s (fun b : Bool ↦ if b then A else B)
  have hunion : (⋃ b : Bool, if b then A else B) = A ∪ B := by ext x; simp [or_comm]
  rw [hunion, tsum_fintype] at h
  simpa [add_comm] using h

/-- The `4^d`-cube same-level dyadic neighborhood of a unit dyadic cube `P`. -/
private def dyadNbhd {d : ℕ} (P : UnitDyadicCube d) : Finset (UnitDyadicCube d) :=
  (Finset.univ.filter fun c : Fin d → Fin (2 ^ P.level) ↦
    ∀ i : Fin d, (P.coord i : ℤ) - 1 ≤ (c i : ℤ) ∧ (c i : ℤ) ≤ (P.coord i : ℤ) + 2).image
    (fun c ↦ ⟨P.level, c⟩)

private lemma mem_dyadNbhd_iff {d : ℕ} {P Q' : UnitDyadicCube d} :
    Q' ∈ dyadNbhd P ↔ Q'.level = P.level ∧
      ∀ i : Fin d, (P.coord i : ℤ) - 1 ≤ (Q'.coord i : ℤ) ∧
        (Q'.coord i : ℤ) ≤ (P.coord i : ℤ) + 2 := by
  constructor
  · intro h; rcases Finset.mem_image.mp h with ⟨c, hc, rfl⟩
    exact ⟨rfl, (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨hl, hcoord⟩
    cases Q' with
    | mk l c =>
      dsimp only at hl hcoord; subst hl
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcoord⟩, rfl⟩

private lemma card_dyadNbhd_le {d : ℕ} (P : UnitDyadicCube d) : (dyadNbhd P).card ≤ 4 ^ d := by
  set S : Finset (Fin d → Fin (2 ^ P.level)) := Finset.univ.filter fun c ↦
    ∀ i : Fin d, (P.coord i : ℤ) - 1 ≤ (c i : ℤ) ∧ (c i : ℤ) ≤ (P.coord i : ℤ) + 2
  let g : (Fin d → Fin (2 ^ P.level)) → (Fin d → Fin 4) := fun c i ↦
    ⟨((c i : ℤ) + 1 - (P.coord i : ℤ)).toNat % 4, Nat.mod_lt _ (by norm_num)⟩
  have hinj : Set.InjOn g (S : Set (Fin d → Fin (2 ^ P.level))) := by
    intro c₁ hc₁ c₂ hc₂ hgeq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
    funext i
    have hval := congrArg (fun f : Fin d → Fin 4 ↦ (f i : ℕ)) hgeq
    dsimp only [g] at hval
    have hm₁ : ((c₁ i : ℤ) + 1 - (P.coord i : ℤ)).toNat < 4 := by have := h1 i; omega
    have hm₂ : ((c₂ i : ℤ) + 1 - (P.coord i : ℤ)).toNat < 4 := by have := h2 i; omega
    rw [Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hval
    have := h1 i; have := h2 i; exact Fin.ext (by omega)
  calc (dyadNbhd P).card ≤ S.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin d → Fin 4)).card :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4 ^ d := by simp

private lemma dyadicUnitContent_dyadNbhd_le {d : ℕ} (s : ℝ) (P : UnitDyadicCube d) :
    dyadicUnitContent d s (⋃ Q' ∈ dyadNbhd P, Q'.toSet) ≤ (4 : ℝ≥0∞) ^ d * P.weight s := by
  let S : Set (UnitDyadicCube d) := (dyadNbhd P : Set (UnitDyadicCube d))
  have hle : dyadicUnitContent d s (⋃ Q' ∈ dyadNbhd P, Q'.toSet) ≤
      ∑' Q' : S, Q'.1.weight s :=
    iInf₂_le S (fun _ h ↦ h)
  have hsum : (∑' Q' : S, Q'.1.weight s) = ∑ Q' ∈ dyadNbhd P, Q'.weight s := by
    rw [tsum_subtype (s := S) (f := fun Q' : UnitDyadicCube d ↦ Q'.weight s),
      tsum_eq_sum (s := dyadNbhd P) (fun Q' hQ' ↦ Set.indicator_of_notMem hQ' _)]
    exact Finset.sum_congr rfl fun Q' hQ' ↦ Set.indicator_of_mem hQ' _
  refine hle.trans (hsum.trans_le ?_)
  calc ∑ Q' ∈ dyadNbhd P, Q'.weight s
      = ∑ _Q' ∈ dyadNbhd P, P.weight s :=
        Finset.sum_congr rfl fun Q' hQ' ↦
          UnitDyadicCube.weight_eq_of_level_eq s (mem_dyadNbhd_iff.mp hQ').1
    _ = ((dyadNbhd P).card : ℝ≥0∞) * P.weight s := by simp
    _ ≤ (4 : ℝ≥0∞) ^ d * P.weight s :=
        mul_le_mul_left (by exact_mod_cast card_dyadNbhd_le P) _

private lemma mem_closure_toSet_coord {d : ℕ} {P : UnitDyadicCube d}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ closure P.toSet) (i : Fin d) :
    (P.coord i : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)) ≤ p i ∧
      p i ≤ ((P.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun q : EuclideanSpace ℝ (Fin d) ↦ q i) ⁻¹'
      Set.Icc ((P.coord i : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)))
        (((P.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)))
  exact closure_minimal (s := P.toSet) (t := S) (fun _ hq ↦ ⟨(hq i).1, (hq i).2.le⟩)
    (isClosed_Icc.preimage (EuclideanSpace.proj i).continuous) hp

private lemma mem_dyadNbhd_of_dist_le {d : ℕ} {P : UnitDyadicCube d}
    {z p : EuclideanSpace ℝ (Fin d)} (hz : z ∈ halfOpenUnitCube d) (hp : p ∈ closure P.toSet)
    (hdist : dist z p ≤ (2 : ℝ) ^ (-(P.level : ℤ))) :
    z ∈ ⋃ Q' ∈ dyadNbhd P, Q'.toSet := by
  let Q' : UnitDyadicCube d := UnitDyadicCube.ofPoint P.level hz
  refine mem_iUnion₂.mpr ⟨Q', mem_dyadNbhd_iff.mpr ⟨rfl, fun i ↦ ?_⟩,
    UnitDyadicCube.mem_ofPoint P.level hz⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(P.level : ℤ)) := by positivity
  have hpi := mem_closure_toSet_coord hp i
  have hzi : (Q'.coord i : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)) ≤ z i ∧
      z i < ((Q'.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(P.level : ℤ)) :=
    UnitDyadicCube.mem_ofPoint P.level hz i
  have habs : -((2 : ℝ) ^ (-(P.level : ℤ))) ≤ z i - p i ∧
      z i - p i ≤ (2 : ℝ) ^ (-(P.level : ℤ)) := by
    have h1 : ‖(z - p) i‖ ≤ ‖z - p‖ := PiLp.norm_apply_le (z - p) i
    exact abs_le.mp (by simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hdist)
  have hloR : (((P.coord i : ℤ) - 1 : ℤ) : ℝ) < (((Q'.coord i : ℤ) + 1 : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by push_cast; linarith [hpi.1, habs.1, hzi.2]) h2pos.le
  have hhiR : ((Q'.coord i : ℤ) : ℝ) ≤ (((P.coord i : ℤ) + 2 : ℤ) : ℝ) :=
    le_of_mul_le_mul_right (by push_cast; linarith [hpi.2, habs.2, hzi.1]) h2pos
  have hloZ : (P.coord i : ℤ) - 1 < (Q'.coord i : ℤ) + 1 := by exact_mod_cast hloR
  have hhiZ : (Q'.coord i : ℤ) ≤ (P.coord i : ℤ) + 2 := by exact_mod_cast hhiR
  omega

private lemma dist_gt_add_of_disjoint_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall x₁ r₁) (Metric.closedBall x₂ r₂)) :
    r₁ + r₂ < dist x₁ x₂ := by
  by_contra hle; push Not at hle
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let t : ℝ := r₁ / (r₁ + r₂)
  let w : E := (1 - t) • x₁ + t • x₂
  have ht0 : 0 ≤ t := div_nonneg hr₁.le hsum.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hsum).mpr (by linarith))
  have hw1 : w ∈ Metric.closedBall x₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : w - x₁ = t • (x₂ - x₁) := by dsimp only [w]; module
    rw [heq, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
    calc t * dist x₁ x₂ ≤ t * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle ht0
      _ = r₁ := div_mul_cancel₀ r₁ hsum.ne'
  have hw2 : w ∈ Metric.closedBall x₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : w - x₂ = (1 - t) • (x₁ - x₂) := by dsimp only [w]; module
    rw [heq, norm_smul, Real.norm_of_nonneg ht1, ← dist_eq_norm]
    have h1t : 1 - t = r₂ / (r₁ + r₂) := by dsimp only [t]; field_simp [hsum.ne']; ring
    calc (1 - t) * dist x₁ x₂ ≤ (1 - t) * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle ht1
      _ = r₂ := by rw [h1t]; exact div_mul_cancel₀ r₂ hsum.ne'
  exact Set.disjoint_left.mp hdisj hw1 hw2

end DyadicNeighborhood

/-! ### Private Context, States, and Single-Round Greedy Saturation -/

section BranchingEngine

/-- Bundled fixed parameters for the multi-round dyadic-capped branching construction. -/
private structure BranchCtx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ) where
  hd : 0 < d
  μ : Measure E
  hprob : IsProbabilityMeasure μ
  Ψ : E → EuclideanSpace ℝ (Fin d)
  lam : ℝ
  L : ℝ
  hlam : 0 < lam
  hL : 1 ≤ L
  hlo : ∀ u v : E, lam * L⁻¹ * dist u v ≤ dist (Ψ u) (Ψ v)
  hhi : ∀ u v : E, dist (Ψ u) (Ψ v) ≤ lam * L * dist u v
  x : ℕ → E
  r : ℕ → ℝ
  R : ℕ → ℝ
  R' : ℕ → ℝ
  hr_pos : ∀ n, 0 < r n
  hr_tend : Tendsto r atTop (𝓝 0)
  hR_pos : ∀ n, 0 < R n
  hRr : ∀ n, R n ≤ r n
  hR'_lo : ∀ n, R n / 2 < R' n
  hR'_hi : ∀ n, R' n < R n
  hfull : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1
  s : ℝ
  κ₀ : ℝ
  hs : 0 < s
  hs_lt : ENNReal.ofReal s < lowerMeasureHausdorffDim μ
  hκ₀ : 0 < κ₀
  hcont_dyad : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
    ENNReal.ofReal κ₀ * μ (Metric.closedBall (x n) (r n)) ≤
      essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n))
  hμ_le : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
    μ (Metric.closedBall (x n) (r n)) ≤ ENNReal.ofReal ((2 * R n) ^ s)
  hbdry_eq : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
    essentialDyadicContent μ Ψ s (Metric.closedBall (x n) (R' n)) =
      essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n))
  U : Set E
  hU_open : IsOpen U
  hU_sub : U ⊆ Ψ ⁻¹' halfOpenUnitCube d
  hU_pos : 0 < essentialDyadicContent μ Ψ s U
  N₀ : ℕ
  δ : ℝ
  hδ : 0 < δ
  hδ_dyad : lam * L * δ < 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d : ℕ}

private lemma BranchCtx.hL_pos (ctx : BranchCtx E d) : 0 < ctx.L := zero_lt_one.trans_le ctx.hL
private lemma BranchCtx.hR'_pos (ctx : BranchCtx E d) (n : ℕ) : 0 < ctx.R' n :=
  lt_trans (half_pos (ctx.hR_pos n)) (ctx.hR'_lo n)
private lemma BranchCtx.hR'_lt_r (ctx : BranchCtx E d) (n : ℕ) : ctx.R' n < ctx.r n :=
  lt_of_lt_of_le (ctx.hR'_hi n) (ctx.hRr n)
private lemma BranchCtx.continuous_Ψ (ctx : BranchCtx E d) : Continuous ctx.Ψ :=
  (LipschitzWith.of_dist_le_mul (K := ⟨ctx.lam * ctx.L, mul_nonneg ctx.hlam.le ctx.hL_pos.le⟩)
    ctx.hhi).continuous
private lemma BranchCtx.measurable_Ψ (ctx : BranchCtx E d) : Measurable ctx.Ψ :=
  ctx.continuous_Ψ.measurable

private lemma BranchCtx.ediam_preimage_cube_le (ctx : BranchCtx E d) (Q : UnitDyadicCube d) :
    Metric.ediam (ctx.Ψ ⁻¹' Q.toSet) ≤
      ENNReal.ofReal (ctx.lam⁻¹ * ctx.L * Real.sqrt d * (2 : ℝ) ^ (-(Q.level : ℤ))) := by
  refine Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
  have hΨed := (Metric.edist_le_ediam_of_mem (show ctx.Ψ u ∈ Q.toSet from hu)
    (show ctx.Ψ v ∈ Q.toSet from hv)).trans Q.ediam_toSet_le
  rw [edist_dist] at hΨed
  have hΨd := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hΨed
  have hnn : (0 : ℝ) ≤ ctx.lam⁻¹ * ctx.L := by have := ctx.hlam; have := ctx.hL_pos; positivity
  have hstep : dist u v ≤ ctx.lam⁻¹ * ctx.L * dist (ctx.Ψ u) (ctx.Ψ v) := by
    have h1 := mul_le_mul_of_nonneg_left (ctx.hlo u v) hnn
    have hcancel : ctx.lam⁻¹ * ctx.L * (ctx.lam * ctx.L⁻¹ * dist u v) = dist u v := by
      field_simp [ctx.hlam.ne', ctx.hL_pos.ne']
    rwa [hcancel] at h1
  calc dist u v ≤ ctx.lam⁻¹ * ctx.L * dist (ctx.Ψ u) (ctx.Ψ v) := hstep
    _ ≤ ctx.lam⁻¹ * ctx.L * (Real.sqrt d * (2 : ℝ) ^ (-(Q.level : ℤ))) :=
        mul_le_mul_of_nonneg_left hΨd hnn
    _ = ctx.lam⁻¹ * ctx.L * Real.sqrt d * (2 : ℝ) ^ (-(Q.level : ℤ)) := by ring

private noncomputable def BranchCtx.c (ctx : BranchCtx E d) (m : ℕ) : ℝ :=
  (essentialDyadicContent ctx.μ ctx.Ψ ctx.s (Metric.ball (ctx.x m) (ctx.R' m))).toReal
private noncomputable def BranchCtx.side (_ctx : BranchCtx E d) (Q : UnitDyadicCube d) : ℝ :=
  (2 : ℝ) ^ (-(Q.level : ℤ))
private noncomputable def BranchCtx.cap (ctx : BranchCtx E d) (Q : UnitDyadicCube d) : ℝ :=
  (ctx.side Q) ^ ctx.s
private lemma BranchCtx.side_pos (ctx : BranchCtx E d) (Q : UnitDyadicCube d) : 0 < ctx.side Q := by
  dsimp only [BranchCtx.side]; positivity
private lemma BranchCtx.cap_pos (ctx : BranchCtx E d) (Q : UnitDyadicCube d) : 0 < ctx.cap Q :=
  Real.rpow_pos_of_pos (ctx.side_pos Q) ctx.s
private lemma BranchCtx.ofReal_cap (ctx : BranchCtx E d) (Q : UnitDyadicCube d) :
    ENNReal.ofReal (ctx.cap Q) = Q.weight ctx.s := by
  rw [BranchCtx.cap, BranchCtx.side, UnitDyadicCube.weight_def,
    ENNReal.ofReal_rpow_of_pos (by positivity)]

private def BranchCtx.Admissible (ctx : BranchCtx E d) (m : ℕ) : Prop :=
  ctx.N₀ ≤ m ∧ ctx.r m < ctx.δ ∧ Metric.closedBall (ctx.x m) (ctx.r m) ⊆ ctx.U

private lemma BranchCtx.Admissible.ball_R_sub (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) : Metric.ball (ctx.x m) (ctx.R m) ⊆ ctx.Ψ ⁻¹' halfOpenUnitCube d :=
  (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (ctx.hRr m))).trans
    (hm.2.2.trans ctx.hU_sub)

private lemma BranchCtx.Admissible.closedBall_R'_sub_U (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) : Metric.closedBall (ctx.x m) (ctx.R' m) ⊆ ctx.U :=
  (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m).le).trans hm.2.2

private lemma BranchCtx.Admissible.mem_unitCube (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d :=
  ctx.hU_sub (hm.2.2 (Metric.mem_closedBall_self (ctx.hr_pos m).le))

private lemma BranchCtx.Admissible.lam_L_R'_lt_one (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) : ctx.lam * ctx.L * ctx.R' m < 1 :=
  (mul_lt_mul_of_pos_left ((ctx.hR'_lt_r m).trans hm.2.1) (mul_pos ctx.hlam ctx.hL_pos)).trans
    ctx.hδ_dyad

private lemma BranchCtx.Admissible.ofReal_c (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) :
    ENNReal.ofReal (ctx.c m) =
      essentialDyadicContent ctx.μ ctx.Ψ ctx.s (Metric.ball (ctx.x m) (ctx.R' m)) :=
  ENNReal.ofReal_toReal ((essentialDyadicContent_le_one ctx.s
    ((Metric.ball_subset_closedBall.trans hm.closedBall_R'_sub_U).trans ctx.hU_sub)).trans_lt
      ENNReal.one_lt_top).ne

private lemma BranchCtx.Admissible.kappa_mul_measure_le (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) :
    ctx.κ₀ * (ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m))).toReal ≤ ctx.c m := by
  have := ctx.hprob
  have h1 := ctx.hcont_dyad m hm.ball_R_sub
  rw [← hm.ofReal_c, ← ENNReal.ofReal_toReal (measure_ne_top ctx.μ _),
    ← ENNReal.ofReal_mul ctx.hκ₀.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

private lemma BranchCtx.Admissible.measure_le_four_R' (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) :
    (ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m))).toReal ≤ (4 * ctx.R' m) ^ ctx.s := by
  have := ctx.hprob
  have hle : (2 * ctx.R m) ^ ctx.s ≤ (4 * ctx.R' m) ^ ctx.s :=
    Real.rpow_le_rpow (by linarith [ctx.hR_pos m]) (by linarith [ctx.hR'_lo m]) ctx.hs.le
  have h2 := (ctx.hμ_le m hm.ball_R_sub).trans (ENNReal.ofReal_le_ofReal hle)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ctx.μ _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by linarith [ctx.hR'_pos m]) _)).mp h2

private lemma BranchCtx.closedBall_subset_preimage_dyadNbhd (ctx : BranchCtx E d)
    {P : UnitDyadicCube d} {m : ℕ} {ρ : ℝ}
    (hxP : ctx.Ψ (ctx.x m) ∈ P.toSet) (hρ : ctx.lam * ctx.L * ρ ≤ ctx.side P)
    (hsub : Metric.closedBall (ctx.x m) ρ ⊆ ctx.Ψ ⁻¹' halfOpenUnitCube d) :
    Metric.closedBall (ctx.x m) ρ ⊆ ctx.Ψ ⁻¹' (⋃ Q' ∈ dyadNbhd P, Q'.toSet) := fun y hy ↦
  mem_dyadNbhd_of_dist_le (hsub hy) (subset_closure hxP) <|
    (ctx.hhi y (ctx.x m)).trans <| (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy)
      (mul_nonneg ctx.hlam.le ctx.hL_pos.le)).trans hρ

private noncomputable def BranchCtx.activeCubes (ctx : BranchCtx E d) (m : ℕ) :
    Finset (UnitDyadicCube d) := by
  classical
  exact if h : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d then
    ((Finset.range (Nat.ceil ((ctx.lam * ctx.L * ctx.R' m)⁻¹) + 1)).filter fun k : ℕ ↦
      ctx.lam * ctx.L * ctx.R' m ≤ (2 : ℝ) ^ (-(k : ℤ))).image
      (fun k ↦ UnitDyadicCube.ofPoint k h)
  else ∅

private lemma BranchCtx.mem_activeCubes_iff (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d) {Q : UnitDyadicCube d} :
    Q ∈ ctx.activeCubes m ↔
      ctx.Ψ (ctx.x m) ∈ Q.toSet ∧ ctx.lam * ctx.L * ctx.R' m ≤ ctx.side Q := by
  classical
  simp only [BranchCtx.activeCubes, hm, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact ⟨UnitDyadicCube.mem_ofPoint k hm, hk⟩
  · rintro ⟨hmemQ, hside⟩
    refine ⟨Q.level, ⟨?_, hside⟩, UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl
      ⟨ctx.Ψ (ctx.x m), UnitDyadicCube.mem_ofPoint Q.level hm, hmemQ⟩⟩
    have ha_pos : 0 < ctx.lam * ctx.L * ctx.R' m :=
      mul_pos (mul_pos ctx.hlam ctx.hL_pos) (ctx.hR'_pos m)
    have hpow_le : (2 : ℝ) ^ Q.level ≤ (ctx.lam * ctx.L * ctx.R' m)⁻¹ := by
      rw [BranchCtx.side, zpow_neg, zpow_natCast] at hside
      exact (le_inv_comm₀ (by positivity) ha_pos).mpr hside
    have hnat_lt : (Q.level : ℝ) < (2 : ℝ) ^ Q.level := by
      exact_mod_cast Nat.lt_two_pow_self (n := Q.level)
    have hceil_lt : (Q.level : ℝ) < ((Nat.ceil ((ctx.lam * ctx.L * ctx.R' m)⁻¹) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil ((ctx.lam * ctx.L * ctx.R' m)⁻¹)]
    exact_mod_cast hceil_lt

private lemma BranchCtx.root_mem_activeCubes (ctx : BranchCtx E d) {m : ℕ}
    (hm : ctx.Admissible m) : UnitDyadicCube.root d ∈ ctx.activeCubes m := by
  rw [ctx.mem_activeCubes_iff hm.mem_unitCube]
  exact ⟨by simpa using hm.mem_unitCube,
    by simpa [BranchCtx.side, UnitDyadicCube.root] using hm.lam_L_R'_lt_one.le⟩

private noncomputable def BranchCtx.cubeIndices (ctx : BranchCtx E d) (G : Finset ℕ)
    (Q : UnitDyadicCube d) : Finset ℕ := by
  classical
  exact G.filter fun m ↦ ctx.Ψ (ctx.x m) ∈ Q.toSet ∧ ctx.lam * ctx.L * ctx.R' m ≤ ctx.side Q

private lemma BranchCtx.mem_cubeIndices_iff (ctx : BranchCtx E d) {G : Finset ℕ}
    {Q : UnitDyadicCube d} {m : ℕ} :
    m ∈ ctx.cubeIndices G Q ↔
      m ∈ G ∧ ctx.Ψ (ctx.x m) ∈ Q.toSet ∧ ctx.lam * ctx.L * ctx.R' m ≤ ctx.side Q := by
  classical
  simp only [BranchCtx.cubeIndices, Finset.mem_filter]

private lemma BranchCtx.cubeIndices_subset (ctx : BranchCtx E d) (G : Finset ℕ)
    (Q : UnitDyadicCube d) : ctx.cubeIndices G Q ⊆ G := fun _ hm ↦
  (ctx.mem_cubeIndices_iff.mp hm).1

private noncomputable def BranchCtx.cubeSum (ctx : BranchCtx E d) (G : Finset ℕ) (w : ℕ → ℝ)
    (Q : UnitDyadicCube d) : ℝ :=
  ∑ m ∈ ctx.cubeIndices G Q, w m

private noncomputable def BranchCtx.satCubes (ctx : BranchCtx E d) (G : Finset ℕ) (w : ℕ → ℝ) :
    Finset (UnitDyadicCube d) := by
  classical
  exact (G.biUnion ctx.activeCubes).filter fun Q ↦ ctx.cubeSum G w Q = ctx.cap Q

private lemma BranchCtx.mem_satCubes_iff (ctx : BranchCtx E d) {G : Finset ℕ} {w : ℕ → ℝ}
    (hadm : ∀ m ∈ G, ctx.Admissible m) {Q : UnitDyadicCube d} :
    Q ∈ ctx.satCubes G w ↔ ctx.cubeSum G w Q = ctx.cap Q := by
  classical
  simp only [BranchCtx.satCubes, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
  intro heq
  have hsum_pos : 0 < ctx.cubeSum G w Q := heq.symm ▸ ctx.cap_pos Q
  have hne : (ctx.cubeIndices G Q).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [BranchCtx.cubeSum, hemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨m, hm⟩ := hne
  rcases ctx.mem_cubeIndices_iff.mp hm with ⟨hmG, hcond⟩
  exact ⟨m, hmG, (ctx.mem_activeCubes_iff (hadm m hmG).mem_unitCube).mpr hcond⟩

private noncomputable def BranchCtx.closedBad (ctx : BranchCtx E d) (G : Finset ℕ) (w : ℕ → ℝ) :
    Set E :=
  (⋃ Q ∈ ctx.satCubes G w, ctx.Ψ ⁻¹' closure Q.toSet) ∪
    (⋃ m ∈ G, Metric.closedBall (ctx.x m) (ctx.R' m))

private noncomputable def BranchCtx.openRem (ctx : BranchCtx E d) (G : Finset ℕ) (w : ℕ → ℝ) :
    Set E :=
  ctx.U \ ctx.closedBad G w

private lemma BranchCtx.isOpen_openRem (ctx : BranchCtx E d) (G : Finset ℕ) (w : ℕ → ℝ) :
    IsOpen (ctx.openRem G w) :=
  ctx.hU_open.sdiff <| IsClosed.union
    ((ctx.satCubes G w).finite_toSet.isClosed_biUnion fun _ _ ↦
      isClosed_closure.preimage ctx.continuous_Ψ)
    (G.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)

private structure BranchState where
  G : Finset ℕ
  w : ℕ → ℝ

private structure ValidState (ctx : BranchCtx E d) (st : BranchState) : Prop where
  adm : ∀ m ∈ st.G, ctx.Admissible m
  disj : (st.G : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.R' m))
  w_pos : ∀ m ∈ st.G, 0 < st.w m
  w_le : ∀ m ∈ st.G, st.w m ≤ ctx.c m
  cap_le : ∀ Q : UnitDyadicCube d, ctx.cubeSum st.G st.w Q ≤ ctx.cap Q

private lemma ValidState.empty (ctx : BranchCtx E d) : ValidState ctx ⟨∅, fun _ ↦ 0⟩ where
  adm := by simp
  disj := by simp
  w_pos := by simp
  w_le := by simp
  cap_le Q := by
    simp only [BranchCtx.cubeSum, BranchCtx.cubeIndices, Finset.filter_empty, Finset.sum_empty]
    exact (ctx.cap_pos Q).le

private noncomputable def BranchCtx.stepOne (ctx : BranchCtx E d) (st : BranchState) (m : ℕ) :
    BranchState :=
  if h : (ctx.activeCubes m).Nonempty then
    let slack := (ctx.activeCubes m).inf' h (fun Q ↦ ctx.cap Q - ctx.cubeSum st.G st.w Q)
    let wm := min (ctx.c m) slack
    if 0 < wm then ⟨insert m st.G, Function.update st.w m wm⟩ else st
  else st

private lemma BranchCtx.cubeSum_insert (ctx : BranchCtx E d) {G : Finset ℕ} {w : ℕ → ℝ}
    {m : ℕ} {wm : ℝ} (hmG : m ∉ G) (hmem : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d)
    (Q : UnitDyadicCube d) :
    ctx.cubeSum (insert m G) (Function.update w m wm) Q =
      ctx.cubeSum G w Q + if Q ∈ ctx.activeCubes m then wm else 0 := by
  have hsum_G : ∑ k ∈ ctx.cubeIndices G Q, Function.update w m wm k =
      ∑ k ∈ ctx.cubeIndices G Q, w k :=
    Finset.sum_congr rfl fun k hk ↦
      Function.update_of_ne (by rintro rfl; exact hmG (ctx.cubeIndices_subset G Q hk)) wm w
  dsimp only [BranchCtx.cubeSum]
  by_cases hQ : Q ∈ ctx.activeCubes m
  · have hP := (ctx.mem_activeCubes_iff hmem).mp hQ
    have hins : ctx.cubeIndices (insert m G) Q = insert m (ctx.cubeIndices G Q) := by
      ext k; simp only [ctx.mem_cubeIndices_iff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id (⟨·, h2⟩), fun h ↦ by
        rcases h with rfl | ⟨h1, h2⟩; exacts [⟨Or.inl rfl, hP⟩, ⟨Or.inr h1, h2⟩]⟩
    rw [hins, Finset.sum_insert (fun hm' ↦ hmG (ctx.cubeIndices_subset G Q hm')),
      Function.update_self, hsum_G, ite_eq_left_iff.mpr (fun h ↦ (h hQ).elim), add_comm]
  · have hP : ¬ (ctx.Ψ (ctx.x m) ∈ Q.toSet ∧ ctx.lam * ctx.L * ctx.R' m ≤ ctx.side Q) :=
      fun h ↦ hQ ((ctx.mem_activeCubes_iff hmem).mpr h)
    have heq : ctx.cubeIndices (insert m G) Q = ctx.cubeIndices G Q := by
      ext k; simp only [ctx.mem_cubeIndices_iff, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ by rcases h1 with rfl | h1; exacts [(hP h2).elim, ⟨h1, h2⟩],
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    rw [heq, hsum_G, ite_eq_right_iff.mpr (fun h ↦ (hQ h).elim), add_zero]

private lemma BranchCtx.stepOne_spec (ctx : BranchCtx E d) {st : BranchState} {m : ℕ}
    (hv : ValidState ctx st) (hadm : ctx.Admissible m)
    (hdisj : ∀ m' ∈ st.G,
      Disjoint (Metric.closedBall (ctx.x m) (ctx.R' m))
        (Metric.closedBall (ctx.x m') (ctx.R' m'))) :
    let st' := ctx.stepOne st m
    ValidState ctx st' ∧ st.G ⊆ st'.G ∧ (∀ k ∈ st.G, st'.w k = st.w k) ∧
    (∀ k ∈ st'.G, k ∈ st.G ∨ k = m) ∧
    (∀ Q : UnitDyadicCube d, ctx.cubeSum st.G st.w Q ≤ ctx.cubeSum st'.G st'.w Q) ∧
    (ctx.c m = 0 ∨ (m ∈ st'.G ∧ st'.w m = ctx.c m) ∨
      ∃ Q ∈ ctx.activeCubes m, ctx.cubeSum st'.G st'.w Q = ctx.cap Q) := by
  have hmG : m ∉ st.G := fun hm ↦
    Set.disjoint_left.mp (hdisj m hm) (Metric.mem_closedBall_self (ctx.hR'_pos m).le)
      (Metric.mem_closedBall_self (ctx.hR'_pos m).le)
  have hne : (ctx.activeCubes m).Nonempty := ⟨UnitDyadicCube.root d, ctx.root_mem_activeCubes hadm⟩
  set slack := (ctx.activeCubes m).inf' hne (fun Q ↦ ctx.cap Q - ctx.cubeSum st.G st.w Q)
  set wm := min (ctx.c m) slack
  have hslack_nn : 0 ≤ slack := Finset.le_inf' hne _ fun Q _ ↦ sub_nonneg.mpr (hv.cap_le Q)
  have hstep_eq : ctx.stepOne st m =
      if 0 < wm then ⟨insert m st.G, Function.update st.w m wm⟩ else st := by
    dsimp only [BranchCtx.stepOne]; rw [dite_eq_left hne]
  rw [hstep_eq]
  split_ifs with hwm
  · have hcube := ctx.cubeSum_insert (w := st.w) (wm := wm) hmG hadm.mem_unitCube
    have hv' : ValidState ctx ⟨insert m st.G, Function.update st.w m wm⟩ := by
      refine ⟨fun k hk ↦ ?_, fun k₁ hk₁ k₂ hk₂ hne' ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun Q ↦ ?_⟩
      · rcases Finset.mem_insert.mp hk with rfl | hk'; exacts [hadm, hv.adm k hk']
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hk₁) with rfl | hk₁' <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hk₂) with rfl | hk₂'
        · exact (hne' rfl).elim
        · exact hdisj k₂ hk₂'
        · exact (hdisj k₁ hk₁').symm
        · exact hv.disj hk₁' hk₂' hne'
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · simpa using hwm
        · dsimp only
          rw [Function.update_of_ne (by rintro rfl; exact hmG hk')]; exact hv.w_pos k hk'
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · simp only [Function.update_self]; exact min_le_left _ _
        · dsimp only
          rw [Function.update_of_ne (by rintro rfl; exact hmG hk')]; exact hv.w_le k hk'
      · rw [hcube Q]
        by_cases hQ : Q ∈ ctx.activeCubes m
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hQ).elim]
          have hle_Q := Finset.inf'_le (fun Q' ↦ ctx.cap Q' - ctx.cubeSum st.G st.w Q') hQ
          linarith [min_le_right (ctx.c m) slack]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hQ h).elim, add_zero]; exact hv.cap_le Q
    refine ⟨hv', Finset.subset_insert m st.G,
      fun k hk ↦ Function.update_of_ne (by rintro rfl; exact hmG hk) wm st.w,
      fun k hk ↦ (Finset.mem_insert.mp hk).symm,
      fun Q ↦ by rw [hcube Q]; split_ifs <;> linarith, ?_⟩
    by_cases hcm_le : ctx.c m ≤ slack
    · exact Or.inr (Or.inl ⟨Finset.mem_insert_self m st.G, by
        dsimp only; rw [Function.update_self]; exact min_eq_left hcm_le⟩)
    · have hwm_eq : wm = slack := min_eq_right (le_of_not_ge hcm_le)
      obtain ⟨Qs, hQsA, hQseq⟩ :=
        Finset.exists_mem_eq_inf' hne (fun Q ↦ ctx.cap Q - ctx.cubeSum st.G st.w Q)
      refine Or.inr (Or.inr ⟨Qs, hQsA, ?_⟩)
      rw [hcube Qs, ite_eq_left_iff.mpr (fun h ↦ (h hQsA).elim), hwm_eq]
      dsimp only [slack]; linarith [hQseq]
  · refine ⟨hv, Subset.rfl, fun _ _ ↦ rfl, fun _ hk ↦ Or.inl hk, fun _ ↦ le_rfl, ?_⟩
    have hwm0 : wm = 0 := le_antisymm (not_lt.mp hwm) (le_min ENNReal.toReal_nonneg hslack_nn)
    rcases min_cases (ctx.c m) slack with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (by linarith)
    · obtain ⟨Qs, hQsA, hQseq⟩ :=
        Finset.exists_mem_eq_inf' hne (fun Q ↦ ctx.cap Q - ctx.cubeSum st.G st.w Q)
      exact Or.inr (Or.inr ⟨Qs, hQsA, by dsimp only [slack] at h2; linarith [hQseq]⟩)

private noncomputable def BranchCtx.processList (ctx : BranchCtx E d) (st : BranchState) :
    List ℕ → BranchState
  | [] => st
  | m :: rest => ctx.processList (ctx.stepOne st m) rest

private lemma BranchCtx.processList_spec (ctx : BranchCtx E d) (l : List ℕ) (st : BranchState)
    (hv : ValidState ctx st) (hl_adm : ∀ m ∈ l, ctx.Admissible m)
    (hl_disj_st : ∀ m ∈ l, ∀ m' ∈ st.G,
      Disjoint (Metric.closedBall (ctx.x m) (ctx.R' m))
        (Metric.closedBall (ctx.x m') (ctx.R' m')))
    (hl_pw : l.Pairwise fun m₁ m₂ ↦
      Disjoint (Metric.closedBall (ctx.x m₁) (ctx.R' m₁))
        (Metric.closedBall (ctx.x m₂) (ctx.R' m₂))) :
    let st' := ctx.processList st l
    ValidState ctx st' ∧ st.G ⊆ st'.G ∧ (∀ k ∈ st.G, st'.w k = st.w k) ∧
    (∀ k ∈ st'.G, k ∈ st.G ∨ k ∈ l) ∧
    (∀ Q : UnitDyadicCube d, ctx.cubeSum st.G st.w Q ≤ ctx.cubeSum st'.G st'.w Q) ∧
    (∀ m ∈ l, ctx.c m = 0 ∨ (m ∈ st'.G ∧ st'.w m = ctx.c m) ∨
      ∃ Q ∈ ctx.activeCubes m, Q ∈ ctx.satCubes st'.G st'.w) := by
  induction l generalizing st with
  | nil => exact ⟨hv, Subset.rfl, fun _ _ ↦ rfl, fun _ hk ↦ Or.inl hk, fun _ ↦ le_rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨hv1, hsub1, hw1, hmem1, hcube1, hdich1⟩ :=
      ctx.stepOne_spec hv (hl_adm a List.mem_cons_self) (hl_disj_st a List.mem_cons_self)
    have hcons_pw := List.pairwise_cons.mp hl_pw
    have hrest_disj : ∀ m ∈ rest, ∀ m' ∈ (ctx.stepOne st a).G,
        Disjoint (Metric.closedBall (ctx.x m) (ctx.R' m))
          (Metric.closedBall (ctx.x m') (ctx.R' m')) := fun m hm m' hm' ↦ by
      rcases hmem1 m' hm' with hm'st | rfl
      · exact hl_disj_st m (List.mem_cons_of_mem a hm) m' hm'st
      · exact (hcons_pw.1 m hm).symm
    obtain ⟨hv2, hsub2, hw2, hmem2, hcube2, hdich2⟩ :=
      ih (ctx.stepOne st a) hv1 (fun m hm ↦ hl_adm m (List.mem_cons_of_mem a hm))
        hrest_disj hcons_pw.2
    refine ⟨hv2, hsub1.trans hsub2, fun k hk ↦ (hw2 k (hsub1 hk)).trans (hw1 k hk), fun k hk ↦ ?_,
      fun Q ↦ (hcube1 Q).trans (hcube2 Q), fun m hm ↦ ?_⟩
    · rcases hmem2 k hk with hk1 | hkrest
      · rcases hmem1 k hk1 with hkst | rfl
        · exact Or.inl hkst
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem a hkrest)
    · rcases List.mem_cons.mp hm with rfl | hmrest
      · rcases hdich1 with hc0 | ⟨hm1, hwm1⟩ | ⟨Qs, hQsA, hQseq⟩
        · exact Or.inl hc0
        · exact Or.inr (Or.inl ⟨hsub2 hm1, (hw2 m hm1).trans hwm1⟩)
        · exact Or.inr (Or.inr ⟨Qs, hQsA, (ctx.mem_satCubes_iff hv2.adm).mpr
            (le_antisymm (hv2.cap_le Qs) (hQseq ▸ hcube2 Qs))⟩)
      · exact hdich2 m hmrest

/-! ### Multi-Round Sequence, Nullity of `W_∞`, and Content Lower Bound -/

private structure BranchRun (ctx : BranchCtx E d) where
  K : ℕ
  hK : 1 ≤ K
  state : ℕ → BranchState
  J : ℕ → Finset ℕ
  state_zero : state 0 = ⟨∅, fun _ ↦ 0⟩
  state_succ : ∀ j, state (j + 1) = ctx.processList (state j) (J j).toList
  J_sub : ∀ j, ∀ m ∈ J j,
    ctx.N₀ ≤ m ∧ ctx.r m < ctx.δ ∧
      Metric.closedBall (ctx.x m) (ctx.r m) ⊆ ctx.openRem (state j).G (state j).w
  J_disj : ∀ j, ((J j : Set ℕ)).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.r m))
  J_meas : ∀ j, ctx.μ (ctx.openRem (state j).G (state j).w) ≤
    2 * (K : ℝ≥0∞) * ∑ m ∈ J j, ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m))

private lemma BranchCtx.exists_branchRun (ctx : BranchCtx E d) : Nonempty (BranchRun ctx) := by
  have := ctx.hprob
  obtain ⟨K, hK, hextract⟩ := exists_finset_pairwiseDisjoint_closedBall_measure_ge E
  have hlim_meas : MeasurableSet
      (limsup (fun n ↦ Metric.closedBall (ctx.x n) (ctx.r n / 2)) atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hcompl_zero := (prob_compl_eq_zero_iff hlim_meas).mpr ctx.hfull
  have hstep_ex : ∀ st : BranchState, ∃ J : Finset ℕ,
      (∀ m ∈ J, ctx.N₀ ≤ m ∧ ctx.r m < ctx.δ ∧
        Metric.closedBall (ctx.x m) (ctx.r m) ⊆ ctx.openRem st.G st.w) ∧
      (J : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.r m)) ∧
      ctx.μ (ctx.openRem st.G st.w) ≤
        2 * (K : ℝ≥0∞) * ∑ m ∈ J, ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m)) := fun st ↦
    hextract ctx.μ ctx.x ctx.r ctx.hr_pos ctx.hr_tend (ctx.openRem st.G st.w)
      (ctx.isOpen_openRem st.G st.w)
      (measure_mono_null (fun _ hz ↦ hz.2) hcompl_zero) ctx.N₀ ctx.hδ
  let nextJ : BranchState → Finset ℕ := fun st ↦ Classical.choose (hstep_ex st)
  let stSeq : ℕ → BranchState := Nat.rec ⟨∅, fun _ ↦ 0⟩
    (fun _ st ↦ ctx.processList st (nextJ st).toList)
  exact ⟨⟨K, hK, stSeq, fun j ↦ nextJ (stSeq j), rfl, fun _ ↦ rfl,
    fun j ↦ (Classical.choose_spec (hstep_ex (stSeq j))).1,
    fun j ↦ (Classical.choose_spec (hstep_ex (stSeq j))).2.1,
    fun j ↦ (Classical.choose_spec (hstep_ex (stSeq j))).2.2⟩⟩

private lemma BranchRun.adm_of_mem_J {ctx : BranchCtx E d} (run : BranchRun ctx) {j m : ℕ}
    (hm : m ∈ run.J j) : ctx.Admissible m :=
  let h := run.J_sub j m hm
  ⟨h.1, h.2.1, h.2.2.trans sdiff_subset⟩

private lemma BranchRun.step_of_valid {ctx : BranchCtx E d} (run : BranchRun ctx) {j : ℕ}
    (hv : ValidState ctx (run.state j)) :
    ValidState ctx (run.state (j + 1)) ∧
    (run.state j).G ⊆ (run.state (j + 1)).G ∧
    (∀ k ∈ (run.state j).G, (run.state (j + 1)).w k = (run.state j).w k) ∧
    (∀ k ∈ (run.state (j + 1)).G, k ∈ (run.state j).G ∨ k ∈ run.J j) ∧
    (∀ Q : UnitDyadicCube d,
      ctx.cubeSum (run.state j).G (run.state j).w Q ≤
        ctx.cubeSum (run.state (j + 1)).G (run.state (j + 1)).w Q) ∧
    (∀ m ∈ run.J j, ctx.c m = 0 ∨
      (m ∈ (run.state (j + 1)).G ∧ (run.state (j + 1)).w m = ctx.c m) ∨
      ∃ Q ∈ ctx.activeCubes m, Q ∈ ctx.satCubes (run.state (j + 1)).G (run.state (j + 1)).w) := by
  have hspec := ctx.processList_spec (run.J j).toList (run.state j) hv
    (fun m hm ↦ run.adm_of_mem_J (Finset.mem_toList.mp hm))
    (fun m hm m' hm' ↦ Set.disjoint_left.mpr fun y hym hym' ↦
      ((run.J_sub j m (Finset.mem_toList.mp hm)).2.2
        (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m).le hym)).2
        (Or.inr (mem_iUnion₂.mpr ⟨m', hm', hym'⟩)))
    (List.Pairwise.imp_of_mem (fun {m₁ m₂} hm₁ hm₂ hne ↦
      (run.J_disj j (Finset.mem_toList.mp hm₁) (Finset.mem_toList.mp hm₂) hne).mono
        (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m₁).le)
        (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m₂).le)) (run.J j).nodup_toList)
  rw [← run.state_succ] at hspec
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    fun k hk ↦ (hspec.2.2.2.1 k hk).imp id Finset.mem_toList.mp,
    hspec.2.2.2.2.1, fun m hm ↦ hspec.2.2.2.2.2 m (Finset.mem_toList.mpr hm)⟩

private lemma BranchRun.valid {ctx : BranchCtx E d} (run : BranchRun ctx) (j : ℕ) :
    ValidState ctx (run.state j) := by
  induction j with
  | zero => rw [run.state_zero]; exact ValidState.empty ctx
  | succ k ih => exact (run.step_of_valid ih).1

private lemma BranchRun.G_mono {ctx : BranchCtx E d} (run : BranchRun ctx) :
    Monotone (fun j ↦ (run.state j).G) :=
  monotone_nat_of_le_succ fun j ↦ (run.step_of_valid (run.valid j)).2.1

private lemma BranchRun.w_eq_of_le {ctx : BranchCtx E d} (run : BranchRun ctx)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) {m : ℕ} (hm : m ∈ (run.state j₁).G) :
    (run.state j₂).w m = (run.state j₁).w m := by
  induction h with
  | refl => rfl
  | @step k hk ih => exact ((run.step_of_valid (run.valid k)).2.2.1 m (run.G_mono hk hm)).trans ih

private lemma BranchRun.satCubes_mono {ctx : BranchCtx E d} (run : BranchRun ctx) :
    Monotone (fun j ↦ ctx.satCubes (run.state j).G (run.state j).w) :=
  monotone_nat_of_le_succ fun j Q hQ ↦ by
    have hstep := run.step_of_valid (run.valid j)
    have hsat := (ctx.mem_satCubes_iff (run.valid j).adm).mp hQ
    exact (ctx.mem_satCubes_iff hstep.1.adm).mpr
      (le_antisymm (hstep.1.cap_le Q) (hsat ▸ hstep.2.2.2.2.1 Q))

private def BranchRun.T {ctx : BranchCtx E d} (run : BranchRun ctx) (j : ℕ) : ℝ :=
  ∑ m ∈ (run.state j).G, (run.state j).w m

private lemma BranchRun.T_mono {ctx : BranchCtx E d} (run : BranchRun ctx) : Monotone run.T :=
  monotone_nat_of_le_succ fun j ↦ by
    have hstep := run.step_of_valid (run.valid j)
    calc run.T j = ∑ m ∈ (run.state j).G, (run.state (j + 1)).w m :=
          Finset.sum_congr rfl fun m hm ↦ (hstep.2.2.1 m hm).symm
      _ ≤ ∑ m ∈ (run.state (j + 1)).G, (run.state (j + 1)).w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hstep.2.1 (fun m hm _ ↦ (hstep.1.w_pos m hm).le)

private lemma BranchRun.T_bddAbove {ctx : BranchCtx E d} (run : BranchRun ctx) :
    BddAbove (Set.range run.T) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hv := run.valid j
  have hroot : ctx.cubeIndices (run.state j).G (UnitDyadicCube.root d) = (run.state j).G := by
    ext m; rw [ctx.mem_cubeIndices_iff]
    exact ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, (ctx.mem_activeCubes_iff (hv.adm m hm).mem_unitCube).mp
      (ctx.root_mem_activeCubes (hv.adm m hm))⟩⟩
  calc run.T j = ctx.cubeSum (run.state j).G (run.state j).w (UnitDyadicCube.root d) := by
        simp [BranchRun.T, BranchCtx.cubeSum, hroot]
    _ ≤ ctx.cap (UnitDyadicCube.root d) := hv.cap_le _
    _ = 1 := by simp [BranchCtx.cap, BranchCtx.side, UnitDyadicCube.root]

private noncomputable def BranchRun.Tinf {ctx : BranchCtx E d} (run : BranchRun ctx) : ℝ :=
  ⨆ j : ℕ, run.T j

private lemma BranchRun.tendsto_T {ctx : BranchCtx E d} (run : BranchRun ctx) :
    Tendsto run.T atTop (𝓝 run.Tinf) :=
  tendsto_atTop_ciSup run.T_mono run.T_bddAbove

private lemma BranchRun.T_le_Tinf {ctx : BranchCtx E d} (run : BranchRun ctx) (j : ℕ) :
    run.T j ≤ run.Tinf :=
  le_ciSup run.T_bddAbove j

private def BranchRun.Ginf {ctx : BranchCtx E d} (run : BranchRun ctx) : Set ℕ :=
  ⋃ j : ℕ, ((run.state j).G : Set ℕ)

private noncomputable def BranchRun.winf {ctx : BranchCtx E d} (run : BranchRun ctx) (m : ℕ) :
    ℝ := by
  classical
  exact if h : ∃ j : ℕ, m ∈ (run.state j).G then (run.state (Classical.choose h)).w m else 0

private lemma BranchRun.winf_eq {ctx : BranchCtx E d} (run : BranchRun ctx) {j m : ℕ}
    (hm : m ∈ (run.state j).G) : run.winf m = (run.state j).w m := by
  classical
  have hex : ∃ k : ℕ, m ∈ (run.state k).G := ⟨j, hm⟩
  simp only [BranchRun.winf, hex, ↓reduceDIte]
  exact (run.w_eq_of_le (le_max_left _ j) (Classical.choose_spec hex)).symm.trans
    (run.w_eq_of_le (le_max_right _ j) hm)

private noncomputable def BranchRun.Qinf {ctx : BranchCtx E d} (run : BranchRun ctx) :
    Set (UnitDyadicCube d) :=
  ⋃ j : ℕ, (ctx.satCubes (run.state j).G (run.state j).w : Set (UnitDyadicCube d))

private noncomputable def BranchRun.Winf {ctx : BranchCtx E d} (run : BranchRun ctx) : Set E :=
  ⋂ j : ℕ, ctx.openRem (run.state j).G (run.state j).w

private lemma BranchRun.not_mem_G_of_mem_J {ctx : BranchCtx E d} (run : BranchRun ctx)
    {j m : ℕ} (hm : m ∈ run.J j) : m ∉ (run.state j).G := fun hmG ↦
  ((run.J_sub j m hm).2.2 (Metric.mem_closedBall_self (ctx.hr_pos m).le)).2
    (Or.inr (mem_iUnion₂.mpr ⟨m, hmG, Metric.mem_closedBall_self (ctx.hR'_pos m).le⟩))

private lemma BranchRun.exists_Qmax {ctx : BranchCtx E d} (run : BranchRun ctx) :
    ∃ Qmax : Set (UnitDyadicCube d),
      Qmax ⊆ run.Qinf ∧ Qmax.Pairwise (fun P₁ P₂ ↦ Disjoint P₁.toSet P₂.toSet) ∧
      (∀ Q ∈ run.Qinf, ∃ P ∈ Qmax, Q.toSet ⊆ P.toSet) ∧
      ∀ F : Finset Qmax, ∑ P ∈ F, ctx.cap P.1 ≤ run.Tinf := by
  classical
  obtain ⟨Qmax, hsub, hcov, hdisj, hmax, _⟩ :=
    UnitDyadicCube.exists_pairwiseDisjoint_subcover ctx.hd ctx.s run.Qinf
  have hdom : ∀ Q ∈ run.Qinf, ∃ P ∈ Qmax, Q.toSet ⊆ P.toSet := fun Q hQ ↦ by
    obtain ⟨y, hyQ⟩ := Q.toSet_nonempty
    obtain ⟨P, hP, hyP⟩ := mem_iUnion₂.mp (hcov (mem_iUnion₂.mpr ⟨Q, hQ, hyQ⟩))
    rcases UnitDyadicCube.dichotomy Q P with hd | hQP | hPQ
    · exact (Set.disjoint_left.mp hd hyQ hyP).elim
    · exact ⟨P, hP, hQP⟩
    · exact ⟨P, hP, (hmax P hP Q hQ hPQ) ▸ Subset.rfl⟩
  have hfin_bound : ∀ F : Finset Qmax, ∑ P ∈ F, ctx.cap P.1 ≤ run.Tinf := fun F ↦ by
    have hex : ∀ P : Qmax, ∃ j : ℕ, P.1 ∈ ctx.satCubes (run.state j).G (run.state j).w :=
      fun P ↦ by simpa [BranchRun.Qinf] using hsub P.2
    let J : ℕ := F.sup fun P ↦ Nat.find (hex P)
    have hvJ := run.valid J
    let fib : Qmax → Finset ℕ := fun P ↦ ctx.cubeIndices (run.state J).G P.1
    have hfib_disj : (F : Set Qmax).PairwiseDisjoint fib := fun P₁ _ P₂ _ hne ↦
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
        Set.disjoint_left.mp (hdisj P₁.2 P₂.2 (fun h ↦ hne (Subtype.ext h)))
          (ctx.mem_cubeIndices_iff.mp hm₁).2.1 (ctx.mem_cubeIndices_iff.mp hm₂).2.1
    calc ∑ P ∈ F, ctx.cap P.1
        = ∑ P ∈ F, ∑ m ∈ fib P, (run.state J).w m := Finset.sum_congr rfl fun P hPF ↦
            ((ctx.mem_satCubes_iff hvJ.adm).mp
              (run.satCubes_mono (Finset.le_sup hPF) (Nat.find_spec (hex P)))).symm
      _ = ∑ m ∈ F.biUnion fib, (run.state J).w m := (Finset.sum_biUnion hfib_disj).symm
      _ ≤ run.T J := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun _ _ ↦ ctx.cubeIndices_subset _ _)
            (fun m hm _ ↦ (hvJ.w_pos m hm).le)
      _ ≤ run.Tinf := run.T_le_Tinf J
  exact ⟨Qmax, hsub, hdisj, hdom, hfin_bound⟩

private lemma BranchCtx.exists_cube_packing_bound (ctx : BranchCtx E d) :
    ∃ Npack : ℕ, 1 ≤ Npack ∧
      ∀ (P : UnitDyadicCube d) (M : Finset ℕ),
        (M : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.r m)) →
        (∀ m ∈ M, ctx.Ψ (ctx.x m) ∈ P.toSet ∧ ctx.side P < ctx.lam * ctx.L * ctx.r m) →
        M.card ≤ Npack := by
  classical
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ctx.hd)
  have hRpack : 0 < ctx.lam⁻¹ * ctx.L * Real.sqrt d := by
    have := ctx.hlam; have := ctx.hL_pos; positivity
  have hδpack : 0 < 2 * (ctx.lam * ctx.L)⁻¹ := by
    have := ctx.hlam; have := ctx.hL_pos; positivity
  obtain ⟨Npack, hNpack, hbound⟩ := exists_card_le_of_pairwise_dist_ge E hRpack hδpack
  refine ⟨Npack, hNpack, fun P M hdisj hM ↦ ?_⟩
  rcases M.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
  have hsep : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ →
      2 * (ctx.lam * ctx.L)⁻¹ * ctx.side P < dist (ctx.x m₁) (ctx.x m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    have hlt := dist_gt_add_of_disjoint_closedBall (ctx.hr_pos m₁) (ctx.hr_pos m₂)
      (hdisj hm₁ hm₂ hne)
    have hlamL : 0 < ctx.lam * ctx.L := mul_pos ctx.hlam ctx.hL_pos
    have hr₁ : (ctx.lam * ctx.L)⁻¹ * ctx.side P < ctx.r m₁ := by
      have := mul_lt_mul_of_pos_left (hM m₁ hm₁).2 (inv_pos.mpr hlamL)
      rwa [← mul_assoc, inv_mul_cancel₀ hlamL.ne', one_mul] at this
    have hr₂ : (ctx.lam * ctx.L)⁻¹ * ctx.side P < ctx.r m₂ := by
      have := mul_lt_mul_of_pos_left (hM m₂ hm₂).2 (inv_pos.mpr hlamL)
      rwa [← mul_assoc, inv_mul_cancel₀ hlamL.ne', one_mul] at this
    linarith
  have hinj : Set.InjOn ctx.x (M : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    by_contra hne
    have hd := hsep m₁ hm₁ m₂ hm₂ hne
    rw [heq, dist_self] at hd
    linarith [mul_pos hδpack (ctx.side_pos P)]
  rw [← Finset.card_image_of_injOn hinj]
  refine hbound (ctx.x m₀) (ctx.side_pos P) (M.image ctx.x) ?_ ?_
  · intro y hy; rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    have hed := (Metric.edist_le_ediam_of_mem (show ctx.x m ∈ ctx.Ψ ⁻¹' P.toSet from (hM m hm).1)
      (show ctx.x m₀ ∈ ctx.Ψ ⁻¹' P.toSet from (hM m₀ hm₀).1)).trans (ctx.ediam_preimage_cube_le P)
    rw [edist_dist] at hed
    exact Metric.mem_closedBall.mpr
      ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hRpack.le (ctx.side_pos P).le)).mp hed)
  · intro y hy z hz hyz
    rcases Finset.mem_image.mp hy with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨m₂, hm₂, rfl⟩
    exact (hsep m₁ hm₁ m₂ hm₂ (fun h ↦ hyz (congrArg ctx.x h))).le

private lemma BranchCtx.tendsto_tail_nbhd_zero (ctx : BranchCtx E d)
    (Popt : ℕ → Option (UnitDyadicCube d))
    (hsum : Summable (fun i ↦ (Popt i).elim 0 ctx.cap)) :
    Tendsto (fun N ↦ (ctx.μ (⋃ i ≥ N, ⋃ Q' ∈ (Popt i).elim ∅ dyadNbhd,
      ctx.Ψ ⁻¹' Q'.toSet)).toReal) atTop (𝓝 0) := by
  have := ctx.hprob
  let nbhdOpt : ℕ → Finset (UnitDyadicCube d) := fun i ↦ (Popt i).elim ∅ dyadNbhd
  let Slim : Set E := limsup (fun i ↦ ⋃ Q' ∈ nbhdOpt i, ctx.Ψ ⁻¹' Q'.toSet) atTop
  have hH_zero : μH[ctx.s] Slim = 0 := by
    rw [← gaugeHausdorffMeasure_rpow ctx.hs]
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ctx.hd)
    let Cdiam : ℝ := ctx.lam⁻¹ * ctx.L * Real.sqrt d
    have hCdiam : 0 < Cdiam := by have := ctx.hlam; have := ctx.hL_pos; positivity
    refine gaugeHausdorffMeasure_limsup_eq_zero_of_summable
      (isDimensionFunction_rpow ctx.hs).monotoneOn
      (fun _ ht ↦ (isDimensionFunction_rpow ctx.hs).pos ht)
      nbhdOpt (fun _ Q' ↦ ctx.Ψ ⁻¹' Q'.toSet) (fun _ Q' ↦ Cdiam * ctx.side Q')
      (fun _ Q' _ ↦ mul_pos hCdiam (ctx.side_pos Q'))
      (fun _ Q' _ ↦ ctx.ediam_preimage_cube_le Q') ?_
    refine Summable.of_nonneg_of_le
      (fun i ↦ Finset.sum_nonneg fun Q' _ ↦
        Real.rpow_nonneg (mul_pos hCdiam (ctx.side_pos Q')).le _)
      (fun i ↦ ?_) (hsum.mul_left ((4 : ℝ) ^ d * Cdiam ^ ctx.s))
    dsimp only [nbhdOpt]
    cases hP : Popt i with
    | none => simp
    | some P =>
      simp only [Option.elim_some]
      calc ∑ Q' ∈ dyadNbhd P, (Cdiam * ctx.side Q') ^ ctx.s
          = ∑ _Q' ∈ dyadNbhd P, Cdiam ^ ctx.s * ctx.cap P := Finset.sum_congr rfl fun Q' hQ' ↦ by
            rw [Real.mul_rpow hCdiam.le (ctx.side_pos Q').le, BranchCtx.cap,
              BranchCtx.side, BranchCtx.side, (mem_dyadNbhd_iff.mp hQ').1]
        _ = ((dyadNbhd P).card : ℝ) * (Cdiam ^ ctx.s * ctx.cap P) := by simp
        _ ≤ (4 : ℝ) ^ d * (Cdiam ^ ctx.s * ctx.cap P) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_dyadNbhd_le P)
              (mul_nonneg (Real.rpow_nonneg hCdiam.le _) (ctx.cap_pos P).le)
        _ = (4 : ℝ) ^ d * Cdiam ^ ctx.s * ctx.cap P := by ring
  have hSlim_meas : MeasurableSet Slim := by
    rw [show Slim = ⋂ N : ℕ, ⋃ i ≥ N, ⋃ Q' ∈ nbhdOpt i, ctx.Ψ ⁻¹' Q'.toSet from
      Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biUnion (nbhdOpt i) fun Q' _ ↦ ctx.measurable_Ψ Q'.measurableSet_toSet
  have hμSlim_zero : ctx.μ Slim = 0 := by
    by_contra hne
    let sNN : ℝ≥0 := ⟨ctx.s, ctx.hs.le⟩
    have hdim_le : dimH Slim ≤ ENNReal.ofReal ctx.s := by
      have h1 : dimH Slim ≤ (sNN : ℝ≥0∞) :=
        dimH_le_of_hausdorffMeasure_ne_top (by
          change μH[ctx.s] Slim ≠ ⊤
          rw [hH_zero]
          exact ENNReal.zero_ne_top)
      exact h1.trans_eq (ENNReal.ofReal_eq_coe_nnreal ctx.hs.le).symm
    exact ctx.hs_lt.not_ge
      ((lowerMeasureHausdorffDim_le_of_measurableSet_of_pos hSlim_meas
        (pos_iff_ne_zero.mpr hne)).trans hdim_le)
  let tailSet : ℕ → Set E := fun N ↦ ⋃ i ≥ N, ⋃ Q' ∈ nbhdOpt i, ctx.Ψ ⁻¹' Q'.toSet
  have hanti : Antitone tailSet := fun _ _ hN ↦
    iUnion_mono fun _ ↦ iUnion_subset fun hi ↦ subset_iUnion_of_subset (hN.trans hi) Subset.rfl
  have hmeas : ∀ N, NullMeasurableSet (tailSet N) ctx.μ := fun N ↦
    (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biUnion (nbhdOpt i) fun Q' _ ↦
        ctx.measurable_Ψ Q'.measurableSet_toSet).nullMeasurableSet
  have hinter : (⋂ N, tailSet N) = Slim := Filter.limsup_eq_iInf_iSup_of_nat.symm
  have h1 := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top ctx.μ _⟩
  rw [hinter, hμSlim_zero] at h1
  have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  rw [ENNReal.toReal_zero] at h2
  exact h2

private lemma BranchRun.measure_Winf_eq_zero {ctx : BranchCtx E d} (run : BranchRun ctx)
    {Qmax : Set (UnitDyadicCube d)} (hQmax_sub : Qmax ⊆ run.Qinf)
    (hQmax_dom : ∀ Q ∈ run.Qinf, ∃ P ∈ Qmax, Q.toSet ⊆ P.toSet)
    (hQmax_fin : ∀ F : Finset Qmax, ∑ P ∈ F, ctx.cap P.1 ≤ run.Tinf) :
    ctx.μ run.Winf = 0 := by
  classical
  have := ctx.hprob
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Qmax
  let Popt : ℕ → Option (UnitDyadicCube d) := fun i ↦
    if h : ∃ P : Qmax, e P = i then some (Classical.choose h).1 else none
  let nbhdOpt : ℕ → Finset (UnitDyadicCube d) := fun i ↦ (Popt i).elim ∅ dyadNbhd
  let capOpt : ℕ → ℝ := fun i ↦ (Popt i).elim 0 ctx.cap
  have hPopt_e : ∀ P : Qmax, Popt (e P) = some P.1 := fun P ↦ by
    have hex : ∃ Q : Qmax, e Q = e P := ⟨P, rfl⟩
    simp only [Popt, hex, ↓reduceDIte]
    exact congrArg (fun Q : Qmax ↦ some Q.1) (he (Classical.choose_spec hex))
  have hcapOpt_nn : ∀ i, 0 ≤ capOpt i := fun i ↦ by
    dsimp only [capOpt, Popt]; split_ifs; exacts [(ctx.cap_pos _).le, le_rfl]
  have hcapOpt_sum : Summable capOpt := by
    rcases Qmax.eq_empty_or_nonempty with hemp | ⟨P₀, hP₀⟩
    · have hzero : capOpt = 0 := by
        funext i
        have hnone : Popt i = none := by
          dsimp only [Popt]
          exact dite_eq_right fun ⟨⟨_, hP⟩, _⟩ ↦ by rw [hemp] at hP; exact hP
        simp [capOpt, hnone]
      rw [hzero]; exact summable_zero
    · refine summable_of_sum_range_le (c := run.Tinf) hcapOpt_nn fun N ↦ ?_
      let S : Finset ℕ := (Finset.range N).filter fun i ↦ ∃ P : Qmax, e P = i
      let inv : ℕ → Qmax := fun i ↦
        if h : ∃ P : Qmax, e P = i then Classical.choose h else ⟨P₀, hP₀⟩
      have hinv_inj : Set.InjOn inv (S : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        simp only [inv, h1, h2, ↓reduceDIte] at heq
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq]
      calc ∑ i ∈ Finset.range N, capOpt i
          = ∑ i ∈ S, capOpt i := by
            rw [← Finset.sum_filter_of_ne fun i _ hi ↦ by
              by_contra h; exact hi (by
                have hnone : Popt i = none := by dsimp only [Popt]; exact dite_eq_right h
                simp [capOpt, hnone])]
        _ = ∑ i ∈ S, ctx.cap (inv i).1 := Finset.sum_congr rfl fun i hi ↦ by
            have h1 := (Finset.mem_filter.mp hi).2
            simp only [capOpt, Popt, inv, h1, ↓reduceDIte, Option.elim_some]
        _ = ∑ P ∈ S.image inv, ctx.cap P.1 :=
            (Finset.sum_image (f := fun P : Qmax ↦ ctx.cap P.1) hinv_inj).symm
        _ ≤ run.Tinf := hQmax_fin (S.image inv)
  let tailSet : ℕ → Set E := fun N ↦ ⋃ i ≥ N, ⋃ Q' ∈ nbhdOpt i, ctx.Ψ ⁻¹' Q'.toSet
  have htail_tend := ctx.tendsto_tail_nbhd_zero Popt hcapOpt_sum
  obtain ⟨Npack, _, hpack⟩ := ctx.exists_cube_packing_bound
  have hWinf_toReal : (ctx.μ run.Winf).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
    rw [zero_add]
    have hKpos : (0 : ℝ) < (run.K : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one run.hK)
    let ε : ℝ := ε₀ / (6 * (run.K : ℝ))
    have hε : 0 < ε := div_pos hε₀ (by positivity)
    let C3 : ℝ := (Npack : ℝ) * (4 / (ctx.lam * ctx.L)) ^ ctx.s
    have hC3_nn : 0 ≤ C3 := by have := ctx.hlam; have := ctx.hL_pos; positivity
    have htail_cap : Tendsto (fun N ↦ C3 * ((∑' i, capOpt i) - ∑ i ∈ Finset.range N, capOpt i))
        atTop (𝓝 0) := by
      have h0 := tendsto_const_nhds (x := ∑' i, capOpt i) |>.sub hcapOpt_sum.hasSum.tendsto_sum_nat
      rw [sub_self] at h0; simpa using h0.const_mul C3
    obtain ⟨N, hN_meas, hN_cap⟩ := ((htail_tend.eventually (gt_mem_nhds hε)).and
      (htail_cap.eventually (gt_mem_nhds hε))).exists
    have hP_stage : ∀ P : Qmax, ∃ j : ℕ, P.1 ∈ ctx.satCubes (run.state j).G (run.state j).w :=
      fun P ↦ by simpa [BranchRun.Qinf] using hQmax_sub P.2
    let j₁ : ℕ := (Finset.range N).sup fun i ↦
      if h : ∃ P : Qmax, e P = i then Nat.find (hP_stage (Classical.choose h)) else 0
    have hTdiff_tend : Tendsto (fun j ↦ ctx.κ₀⁻¹ * (run.T (j + 1) - run.T j)) atTop (𝓝 0) := by
      have h2 := (run.tendsto_T.comp (tendsto_add_atTop_nat 1)).sub run.tendsto_T
      rw [sub_self] at h2; simpa using h2.const_mul ctx.κ₀⁻¹
    obtain ⟨j₂, hj₂_ge, hj₂_lt⟩ :=
      ((Filter.eventually_ge_atTop j₁).and (hTdiff_tend.eventually (gt_mem_nhds hε))).exists
    let J := run.J j₂
    let f : ℕ → ℝ := fun m ↦ (ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m))).toReal
    let P3 (m i : ℕ) (P : UnitDyadicCube d) : Prop := N ≤ i ∧ Popt i = some P ∧
      ctx.Ψ (ctx.x m) ∈ P.toSet ∧ ctx.lam * ctx.L * ctx.R' m ≤ ctx.side P ∧
      ctx.side P < ctx.lam * ctx.L * ctx.r m
    let J1a := J.filter fun m ↦ ctx.c m = 0
    let J1b := J.filter fun m ↦ m ∈ (run.state (j₂ + 1)).G ∧ (run.state (j₂ + 1)).w m = ctx.c m
    let J2 := J.filter fun m ↦ Metric.closedBall (ctx.x m) (ctx.r m) ⊆ tailSet N
    let J3 := J.filter fun m ↦ ∃ i, ∃ P, P3 m i P
    have hJ_cov : J ⊆ J1a ∪ J1b ∪ J2 ∪ J3 := fun m hmJ ↦ by
      have hadm := run.adm_of_mem_J hmJ
      rcases (run.step_of_valid (run.valid j₂)).2.2.2.2.2 m hmJ with
        hc0 | hfullm | ⟨Qs, hQsA, hQssat⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hmJ, hc0⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hmJ, hfullm⟩)))
      · obtain ⟨P, hPmax, hQsP⟩ := hQmax_dom Qs (mem_iUnion.mpr ⟨j₂ + 1, hQssat⟩)
        set i : ℕ := e ⟨P, hPmax⟩
        have hi_opt : Popt i = some P := hPopt_e ⟨P, hPmax⟩
        have hi_ge : N ≤ i := by
          by_contra hi_lt; push Not at hi_lt
          have hex : ∃ Q : Qmax, e Q = i := ⟨⟨P, hPmax⟩, rfl⟩
          have hj_le : Nat.find (hP_stage ⟨P, hPmax⟩) ≤ j₂ := by
            have hsup := Finset.le_sup (f := fun r ↦
              if h : ∃ Q : Qmax, e Q = r then Nat.find (hP_stage (Classical.choose h)) else 0)
              (Finset.mem_range.mpr hi_lt)
            simp only [hex, ↓reduceDIte, he (Classical.choose_spec hex)] at hsup
            exact hsup.trans hj₂_ge
          have hx_rem := (run.J_sub j₂ m hmJ).2.2 (Metric.mem_closedBall_self (ctx.hr_pos m).le)
          exact hx_rem.2 (Or.inl (mem_iUnion₂.mpr ⟨P,
            run.satCubes_mono hj_le (Nat.find_spec (hP_stage ⟨P, hPmax⟩)),
            subset_closure (hQsP ((ctx.mem_activeCubes_iff hadm.mem_unitCube).mp hQsA).1)⟩))
        have hcondQ := (ctx.mem_activeCubes_iff hadm.mem_unitCube).mp hQsA
        have hxP : ctx.Ψ (ctx.x m) ∈ P.toSet := hQsP hcondQ.1
        have hside_le : ctx.side Qs ≤ ctx.side P := zpow_le_zpow_right₀ (by norm_num)
          (by have := UnitDyadicCube.level_le_of_toSet_subset ctx.hd hQsP; omega)
        by_cases hr_le : ctx.lam * ctx.L * ctx.r m ≤ ctx.side P
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmJ,
            fun y hy ↦ ?_⟩))
          obtain ⟨Q', hQ', hyQ'⟩ := mem_iUnion₂.mp
            (ctx.closedBall_subset_preimage_dyadNbhd hxP hr_le (hadm.2.2.trans ctx.hU_sub) hy)
          exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi_ge,
            mem_iUnion₂.mpr ⟨Q', by simpa [nbhdOpt, hi_opt] using hQ', hyQ'⟩⟩⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmJ, i, P, hi_ge, hi_opt, hxP, hcondQ.2.trans hside_le, lt_of_not_ge hr_le⟩)
    have hsum_1a : ∑ m ∈ J1a, f m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hmJ, hc0⟩
      have hle := (run.adm_of_mem_J hmJ).kappa_mul_measure_le; rw [hc0] at hle
      have hnn : 0 ≤ f m := ENNReal.toReal_nonneg; nlinarith [ctx.hκ₀]
    have hsum_1b : ∑ m ∈ J1b, f m < ε := by
      have hstep := run.step_of_valid (run.valid j₂)
      have hsub_diff : J1b ⊆ (run.state (j₂ + 1)).G \ (run.state j₂).G := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hmJ, hmG1, _⟩
        exact Finset.mem_sdiff.mpr ⟨hmG1, run.not_mem_G_of_mem_J hmJ⟩
      have hTdiff_eq : run.T (j₂ + 1) - run.T j₂ =
          ∑ m ∈ (run.state (j₂ + 1)).G \ (run.state j₂).G, (run.state (j₂ + 1)).w m := by
        have hsplit := Finset.sum_sdiff hstep.2.1 (f := (run.state (j₂ + 1)).w)
        have hTj2 : ∑ m ∈ (run.state j₂).G, (run.state (j₂ + 1)).w m = run.T j₂ :=
          Finset.sum_congr rfl fun m hm ↦ hstep.2.2.1 m hm
        rw [hTj2] at hsplit; dsimp only [BranchRun.T] at hsplit ⊢; linarith
      have hle : ∑ m ∈ J1b, f m ≤ ctx.κ₀⁻¹ * (run.T (j₂ + 1) - run.T j₂) := by
        calc ∑ m ∈ J1b, f m
            ≤ ∑ m ∈ J1b, ctx.κ₀⁻¹ * (run.state (j₂ + 1)).w m := Finset.sum_le_sum fun m hm ↦ by
              rcases Finset.mem_filter.mp hm with ⟨hmJ, _, hweq⟩
              have h1 := (run.adm_of_mem_J hmJ).kappa_mul_measure_le; rw [← hweq] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ctx.hκ₀.le)
              rwa [← mul_assoc, inv_mul_cancel₀ ctx.hκ₀.ne', one_mul] at h2
          _ ≤ ∑ m ∈ (run.state (j₂ + 1)).G \ (run.state j₂).G,
                ctx.κ₀⁻¹ * (run.state (j₂ + 1)).w m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_diff fun m hm _ ↦
                mul_nonneg (inv_nonneg.mpr ctx.hκ₀.le)
                  (hstep.1.w_pos m (Finset.mem_sdiff.mp hm).1).le
          _ = ctx.κ₀⁻¹ * (run.T (j₂ + 1) - run.T j₂) := by rw [← Finset.mul_sum, hTdiff_eq]
      exact hle.trans_lt hj₂_lt
    have hsum_2 : ∑ m ∈ J2, f m < ε := by
      have hmu_le : ∑ m ∈ J2, ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m)) ≤
          ctx.μ (tailSet N) := by
        rw [← measure_biUnion_finset
          ((run.J_disj j₂).subset fun m hm ↦ (Finset.mem_filter.mp hm).1)
          (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)]
        exact measure_mono (Set.iUnion₂_subset fun m hm ↦ (Finset.mem_filter.mp hm).2)
      refine (?_ : ∑ m ∈ J2, f m ≤ (ctx.μ (tailSet N)).toReal).trans_lt hN_meas
      rw [← ENNReal.toReal_sum (fun m _ ↦ measure_ne_top ctx.μ _)]
      exact ENNReal.toReal_mono (measure_ne_top ctx.μ _) hmu_le
    have hsum_3 : ∑ m ∈ J3, f m < ε := by
      let idx3 : ℕ → ℕ := fun m ↦ if h : ∃ i, ∃ P, P3 m i P then Classical.choose h else 0
      set F : Finset ℕ := J3.image idx3
      have hF_disj : Disjoint (Finset.range N) F := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        rcases Finset.mem_image.mp hi2 with ⟨m, hm, rfl⟩
        have hex := (Finset.mem_filter.mp hm).2
        simp only [idx3, hex, ↓reduceDIte] at hi1
        obtain ⟨_, hP3⟩ := Classical.choose_spec hex
        exact not_lt_of_ge hP3.1 (Finset.mem_range.mp hi1)
      have hfiber_le : ∀ i ∈ F, ∑ m ∈ J3.filter (fun m ↦ idx3 m = i), f m ≤ C3 * capOpt i := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨m₀, hm₀, rfl⟩
        have hex₀ := (Finset.mem_filter.mp hm₀).2
        obtain ⟨P, _, hPopt, _, _, _⟩ := Classical.choose_spec hex₀
        have hidx₀ : idx3 m₀ = Classical.choose hex₀ := by simp only [idx3, hex₀, ↓reduceDIte]
        rw [hidx₀]
        set fib := J3.filter (fun m ↦ idx3 m = Classical.choose hex₀)
        have hfib_cond : ∀ m ∈ fib, ctx.Ψ (ctx.x m) ∈ P.toSet ∧
            ctx.lam * ctx.L * ctx.R' m ≤ ctx.side P ∧ ctx.side P < ctx.lam * ctx.L * ctx.r m := by
          intro m hm; rcases Finset.mem_filter.mp hm with ⟨hm3, hmeq⟩
          have hex := (Finset.mem_filter.mp hm3).2
          have hch_eq : Classical.choose hex = Classical.choose hex₀ := by
            simpa only [idx3, hex, ↓reduceDIte] using hmeq
          obtain ⟨P', _, hP'opt, h1, h2, h3⟩ := Classical.choose_spec hex
          rw [hch_eq, hPopt] at hP'opt; cases hP'opt; exact ⟨h1, h2, h3⟩
        have hfib_card : fib.card ≤ Npack := hpack P fib
          ((run.J_disj j₂).subset fun m hm ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
          (fun m hm ↦ ⟨(hfib_cond m hm).1, (hfib_cond m hm).2.2⟩)
        have h4nn : 0 ≤ (4 / (ctx.lam * ctx.L)) ^ ctx.s :=
          Real.rpow_nonneg (div_nonneg (by norm_num) (mul_pos ctx.hlam ctx.hL_pos).le) _
        calc ∑ m ∈ fib, f m
            ≤ ∑ _m ∈ fib, ((4 / (ctx.lam * ctx.L)) ^ ctx.s * ctx.cap P) :=
              Finset.sum_le_sum fun m hm ↦ by
                have hmJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
                have hlamL : 0 < ctx.lam * ctx.L := mul_pos ctx.hlam ctx.hL_pos
                have h4R' : 4 * ctx.R' m ≤ 4 / (ctx.lam * ctx.L) * ctx.side P := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hlamL]; linarith [(hfib_cond m hm).2.1]
                exact ((run.adm_of_mem_J hmJ).measure_le_four_R').trans <|
                  (Real.rpow_le_rpow (by linarith [ctx.hR'_pos m]) h4R' ctx.hs.le).trans_eq
                    (Real.mul_rpow (by positivity) (ctx.side_pos P).le)
          _ = (fib.card : ℝ) * ((4 / (ctx.lam * ctx.L)) ^ ctx.s * ctx.cap P) := by simp
          _ ≤ (Npack : ℝ) * ((4 / (ctx.lam * ctx.L)) ^ ctx.s * ctx.cap P) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card)
                (mul_nonneg h4nn (ctx.cap_pos P).le)
          _ = C3 * capOpt (Classical.choose hex₀) := by
            simp only [capOpt, hPopt, Option.elim_some, C3]; ring
      have hF_sum : ∑ i ∈ F, capOpt i ≤ (∑' i, capOpt i) - ∑ i ∈ Finset.range N, capOpt i := by
        have htot := hcapOpt_sum.sum_le_tsum (Finset.range N ∪ F) (fun i _ ↦ hcapOpt_nn i)
        rw [Finset.sum_union hF_disj] at htot; linarith
      calc ∑ m ∈ J3, f m
          = ∑ i ∈ F, ∑ m ∈ J3.filter (fun m ↦ idx3 m = i), f m :=
            (Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_image_of_mem idx3 hm) _).symm
        _ ≤ ∑ i ∈ F, C3 * capOpt i := Finset.sum_le_sum hfiber_le
        _ = C3 * ∑ i ∈ F, capOpt i := (Finset.mul_sum F capOpt C3).symm
        _ ≤ C3 * ((∑' i, capOpt i) - ∑ i ∈ Finset.range N, capOpt i) :=
            mul_le_mul_of_nonneg_left hF_sum hC3_nn
        _ < ε := hN_cap
    have hsum_J_lt : ∑ m ∈ J, f m < 3 * ε := by
      have hf_nn : ∀ m, 0 ≤ f m := fun _ ↦ ENNReal.toReal_nonneg
      have hule : ∀ A B : Finset ℕ, ∑ m ∈ A ∪ B, f m ≤ ∑ m ∈ A, f m + ∑ m ∈ B, f m := fun A B ↦ by
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
        linarith [Finset.sum_nonneg fun m (_ : m ∈ A ∩ B) ↦ hf_nn m]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hJ_cov fun m _ _ ↦ hf_nn m,
        hule (J1a ∪ J1b ∪ J2) J3, hule (J1a ∪ J1b) J2, hule J1a J1b]
    have hWinf_le : (ctx.μ run.Winf).toReal ≤ 2 * (run.K : ℝ) * ∑ m ∈ J, f m := by
      have h1 := (measure_mono (iInter_subset
        (fun j ↦ ctx.openRem (run.state j).G (run.state j).w) j₂)).trans (run.J_meas j₂)
      have htop : 2 * (run.K : ℝ≥0∞) * ∑ m ∈ J, ctx.μ (Metric.closedBall (ctx.x m) (ctx.r m)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top ctx.μ _)
      have h2 := ENNReal.toReal_mono htop h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ctx.μ _)] at h2
    calc (ctx.μ run.Winf).toReal ≤ 2 * (run.K : ℝ) * ∑ m ∈ J, f m := hWinf_le
      _ ≤ 2 * (run.K : ℝ) * (3 * ε) := mul_le_mul_of_nonneg_left hsum_J_lt.le (by positivity)
      _ = ε₀ := by dsimp only [ε]; field_simp [hKpos.ne']; ring
  exact ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hWinf_toReal ENNReal.toReal_nonneg)).resolve_right (measure_ne_top ctx.μ _)

private lemma BranchRun.tsum_Gfull_le {ctx : BranchCtx E d} (run : BranchRun ctx)
    (Gfull : Set ℕ) (hGsub : Gfull ⊆ run.Ginf) :
    (∑' m : ℕ, Gfull.indicator (fun m ↦ ENNReal.ofReal (run.winf m)) m) ≤
      ENNReal.ofReal run.Tinf := by
  classical
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
  set F' := F.filter (fun m ↦ m ∈ Gfull)
  let idxF : ℕ → ℕ := fun m ↦ if h : ∃ j, m ∈ (run.state j).G then Nat.find h else 0
  let J : ℕ := F'.sup idxF
  have hF'_sub_J : F' ⊆ (run.state J).G := fun m hm ↦ by
    have hex : ∃ j : ℕ, m ∈ (run.state j).G := mem_iUnion.mp (hGsub (Finset.mem_filter.mp hm).2)
    have hj_le : Nat.find hex ≤ J := by
      simpa only [idxF, hex, ↓reduceDIte] using Finset.le_sup (f := idxF) hm
    exact run.G_mono hj_le (Nat.find_spec hex)
  have hvJ := run.valid J
  calc ∑ m ∈ F, Gfull.indicator (fun m ↦ ENNReal.ofReal (run.winf m)) m
      = ∑ m ∈ F', ENNReal.ofReal ((run.state J).w m) := by
        rw [← Finset.sum_filter_of_ne fun m _ hm ↦ by
          by_contra h; exact hm (Set.indicator_of_notMem h _)]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [Set.indicator_of_mem (Finset.mem_filter.mp hm).2, run.winf_eq (hF'_sub_J hm)]
    _ = ENNReal.ofReal (∑ m ∈ F', (run.state J).w m) :=
        (ENNReal.ofReal_sum_of_nonneg fun m hm ↦ (hvJ.w_pos m (hF'_sub_J hm)).le).symm
    _ ≤ ENNReal.ofReal run.Tinf := ENNReal.ofReal_le_ofReal <|
        (Finset.sum_le_sum_of_subset_of_nonneg hF'_sub_J
          fun m hm _ ↦ (hvJ.w_pos m hm).le).trans (run.T_le_Tinf J)

private lemma BranchRun.content_U_le {ctx : BranchCtx E d} (run : BranchRun ctx)
    {Qmax : Set (UnitDyadicCube d)}
    (hQmax_dom : ∀ Q ∈ run.Qinf, ∃ P ∈ Qmax, Q.toSet ⊆ P.toSet)
    (hQmax_fin : ∀ F : Finset Qmax, ∑ P ∈ F, ctx.cap P.1 ≤ run.Tinf)
    (hWinf_zero : ctx.μ run.Winf = 0) :
    (essentialDyadicContent ctx.μ ctx.Ψ ctx.s ctx.U).toReal ≤
      ((4 : ℝ) ^ d + 1) * run.Tinf := by
  classical
  have := ctx.hprob
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let Gfull : Set ℕ := {m ∈ run.Ginf | run.winf m = ctx.c m}
  have hpick : ∀ m : ℕ, ∃ Et : Set E,
      Et ⊆ Metric.closedBall (ctx.x m) (ctx.R' m) ∧
      (m ∈ Gfull → ctx.μ (Metric.closedBall (ctx.x m) (ctx.R' m) \ Et) = 0 ∧
        dyadicUnitContent d ctx.s (ctx.Ψ '' Et) ≤
          ENNReal.ofReal (run.winf m + η * (2 : ℝ)⁻¹ ^ (m + 1))) ∧
      (m ∉ Gfull → Et = ∅) := fun m ↦ by
    by_cases hm : m ∈ Gfull
    · obtain ⟨j, hmj⟩ := mem_iUnion.mp hm.1
      have hadm : ctx.Admissible m := (run.valid j).adm m hmj
      have hw_pos : 0 < run.winf m := (run.winf_eq hmj) ▸ (run.valid j).w_pos m hmj
      have hterm_pos : 0 < η * (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      have hlt : essentialDyadicContent ctx.μ ctx.Ψ ctx.s (Metric.closedBall (ctx.x m) (ctx.R' m)) <
            ENNReal.ofReal (run.winf m + η * (2 : ℝ)⁻¹ ^ (m + 1)) := by
        rw [ctx.hbdry_eq m hadm.ball_R_sub, ← hadm.ofReal_c, ← hm.2]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos hw_pos hterm_pos)).mpr
          (lt_add_of_pos_right _ hterm_pos)
      obtain ⟨Em, hEm_sub, hEm_μ, hEm_lt⟩ := essentialDyadicContent_lt_iff.mp hlt
      rw [dyadicUnitContent_def] at hEm_lt; simp only [iInf_lt_iff, exists_prop] at hEm_lt
      obtain ⟨𝒰, h𝒰cov, h𝒰sum⟩ := hEm_lt
      let Et := Metric.closedBall (ctx.x m) (ctx.R' m) ∩ ctx.Ψ ⁻¹' (⋃ Q ∈ 𝒰, Q.toSet)
      have hEt_meas : MeasurableSet Et :=
        Metric.isClosed_closedBall.measurableSet.inter <| ctx.measurable_Ψ <| by
          have : (⋃ Q ∈ 𝒰, Q.toSet) = ⋃ Q : 𝒰, Q.1.toSet := by ext z; simp
          rw [this]; exact MeasurableSet.iUnion fun Q ↦ Q.1.measurableSet_toSet
      have hEt_μ : ctx.μ Et = ctx.μ (Metric.closedBall (ctx.x m) (ctx.R' m)) :=
        le_antisymm (measure_mono inter_subset_left)
          (hEm_μ ▸ measure_mono fun y hy ↦ ⟨hEm_sub hy, h𝒰cov (mem_image_of_mem ctx.Ψ hy)⟩)
      have hdiff0 : ctx.μ (Metric.closedBall (ctx.x m) (ctx.R' m) \ Et) = 0 := by
        rw [measure_sdiff inter_subset_left hEt_meas.nullMeasurableSet (measure_ne_top ctx.μ _),
          hEt_μ, tsub_self]
      have hEt_cont : dyadicUnitContent d ctx.s (ctx.Ψ '' Et) ≤
          ENNReal.ofReal (run.winf m + η * (2 : ℝ)⁻¹ ^ (m + 1)) := by
        rw [dyadicUnitContent_def]
        exact (iInf₂_le 𝒰 fun _ ⟨_, ⟨_, hy⟩, h⟩ ↦ h ▸ hy).trans h𝒰sum.le
      exact ⟨Et, inter_subset_left, fun _ ↦ ⟨hdiff0, hEt_cont⟩, fun h ↦ (h hm).elim⟩
    · exact ⟨∅, empty_subset _, fun h ↦ (hm h).elim, fun _ ↦ rfl⟩
  choose Et hEt_sub hEt_full hEt_empty using hpick
  let Estar : Set E :=
    (ctx.U ∩ ⋃ P ∈ Qmax, ctx.Ψ ⁻¹' (⋃ Q' ∈ dyadNbhd P, Q'.toSet)) ∪ ⋃ m : ℕ, Et m
  have hEstar_sub : Estar ⊆ ctx.U := Set.union_subset inter_subset_left (iUnion_subset fun m ↦ by
    by_cases hm : m ∈ Gfull
    · obtain ⟨j, hmj⟩ := mem_iUnion.mp hm.1
      exact (hEt_sub m).trans ((run.valid j).adm m hmj).closedBall_R'_sub_U
    · rw [hEt_empty m hm]; exact empty_subset _)
  have hdiff_sub : ctx.U \ Estar ⊆
      run.Winf ∪ ⋃ m ∈ Gfull, (Metric.closedBall (ctx.x m) (ctx.R' m) \ Et m) :=
        fun y ⟨hyU, hyNot⟩ ↦ by
    by_cases hyW : y ∈ run.Winf
    · exact Or.inl hyW
    · simp only [BranchRun.Winf, mem_iInter, not_forall] at hyW
      obtain ⟨j, hyNotWj⟩ := hyW
      have hyBad : y ∈ ctx.closedBad (run.state j).G (run.state j).w := by
        by_contra hnot; exact hyNotWj ⟨hyU, hnot⟩
      rcases hyBad with hyQ | hyG
      · obtain ⟨Q, hQj, hyQcl⟩ := mem_iUnion₂.mp hyQ
        obtain ⟨P, hPmax, hQP⟩ := hQmax_dom Q (mem_iUnion.mpr ⟨j, hQj⟩)
        have hyNbhd := mem_dyadNbhd_of_dist_le (ctx.hU_sub hyU) (closure_mono hQP hyQcl)
          (by rw [dist_self]; exact (ctx.side_pos P).le)
        exact (hyNot (Or.inl ⟨hyU, mem_iUnion₂.mpr ⟨P, hPmax, hyNbhd⟩⟩)).elim
      · obtain ⟨m, hmGj, hymBall⟩ := mem_iUnion₂.mp hyG
        by_cases hmfull : m ∈ Gfull
        · exact Or.inr (mem_iUnion₂.mpr ⟨m, hmfull, hymBall, fun hyEt ↦
            hyNot (Or.inr (mem_iUnion.mpr ⟨m, hyEt⟩))⟩)
        · have hex : ∃ k : ℕ, m ∈ (run.state k).G := ⟨j, hmGj⟩
          set k₀ := Nat.find hex
          have hk₀_pos : 0 < k₀ := by
            by_contra h0; have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
            have hm0 : m ∈ (run.state k₀).G := Nat.find_spec hex
            rw [hk0, run.state_zero] at hm0
            exact Finset.notMem_empty m hm0
          set k := k₀ - 1
          have hm_in_k1 : m ∈ (run.state (k + 1)).G :=
            (Nat.sub_add_cancel hk₀_pos) ▸ (Nat.find_spec hex : m ∈ (run.state k₀).G)
          have hstep := run.step_of_valid (run.valid k)
          have hmJ : m ∈ run.J k :=
            (hstep.2.2.2.1 m hm_in_k1).resolve_left (Nat.find_min hex (by omega))
          have hcm_ne0 : ctx.c m ≠ 0 := by
            linarith [hstep.1.w_pos m hm_in_k1, hstep.1.w_le m hm_in_k1]
          have hw_ne_c : (run.state (k + 1)).w m ≠ ctx.c m := fun heq ↦
            hmfull ⟨mem_iUnion.mpr ⟨k + 1, hm_in_k1⟩, (run.winf_eq hm_in_k1).trans heq⟩
          obtain ⟨Qs, hQsA, hQssat⟩ :=
            ((hstep.2.2.2.2.2 m hmJ).resolve_left hcm_ne0).resolve_left (fun h ↦ hw_ne_c h.2)
          obtain ⟨P, hPmax, hQsP⟩ := hQmax_dom Qs (mem_iUnion.mpr ⟨k + 1, hQssat⟩)
          have hadm := hstep.1.adm m hm_in_k1
          have hcondQ := (ctx.mem_activeCubes_iff hadm.mem_unitCube).mp hQsA
          have hside_le : ctx.side Qs ≤ ctx.side P := zpow_le_zpow_right₀ (by norm_num)
            (by have := UnitDyadicCube.level_le_of_toSet_subset ctx.hd hQsP; omega)
          have hball_sub := ctx.closedBall_subset_preimage_dyadNbhd (hQsP hcondQ.1)
            (hcondQ.2.trans hside_le) (hadm.closedBall_R'_sub_U.trans ctx.hU_sub)
          exact (hyNot (Or.inl ⟨hyU, mem_iUnion₂.mpr ⟨P, hPmax, hball_sub hymBall⟩⟩)).elim
  have hdiff_zero : ctx.μ (ctx.U \ Estar) = 0 := by
    refine measure_mono_null hdiff_sub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_))
    rw [hWinf_zero, zero_add]
    have heq : (⋃ m ∈ Gfull, (Metric.closedBall (ctx.x m) (ctx.R' m) \ Et m)) =
        ⋃ m : ℕ, if m ∈ Gfull then Metric.closedBall (ctx.x m) (ctx.R' m) \ Et m else ∅ := by
      ext z; simp only [mem_iUnion, exists_prop]
      refine exists_congr fun m ↦ ?_; by_cases hm : m ∈ Gfull <;> simp [hm]
    rw [heq]
    have hnull : ctx.μ (⋃ m : ℕ, if m ∈ Gfull then
        Metric.closedBall (ctx.x m) (ctx.R' m) \ Et m else ∅) = 0 :=
      measure_iUnion_null fun m ↦ by
        by_cases hm : m ∈ Gfull
        · simp [hm, (hEt_full m hm).1]
        · simp [hm]
    rw [hnull]
  have hEstar_μ : ctx.μ Estar = ctx.μ ctx.U := by
    refine le_antisymm (measure_mono hEstar_sub) ?_
    calc ctx.μ ctx.U ≤ ctx.μ (Estar ∪ (ctx.U \ Estar)) :=
          measure_mono fun z hz ↦ by by_cases h : z ∈ Estar; exacts [Or.inl h, Or.inr ⟨hz, h⟩]
      _ ≤ ctx.μ Estar + ctx.μ (ctx.U \ Estar) := measure_union_le _ _
      _ = ctx.μ Estar := by rw [hdiff_zero, add_zero]
  have himg_sub : ctx.Ψ '' Estar ⊆
      (⋃ P : Qmax, ⋃ Q' ∈ dyadNbhd P.1, Q'.toSet) ∪ ⋃ m : ℕ, ctx.Ψ '' Et m := by
    rintro _ ⟨y, ⟨_, hyQ⟩ | hyEt, rfl⟩
    · obtain ⟨P, hPmax, hyP⟩ := mem_iUnion₂.mp hyQ; exact Or.inl (mem_iUnion.mpr ⟨⟨P, hPmax⟩, hyP⟩)
    · obtain ⟨m, hym⟩ :=
      mem_iUnion.mp hyEt; exact Or.inr (mem_iUnion.mpr ⟨m, mem_image_of_mem ctx.Ψ hym⟩)
  have hTinf_nn : 0 ≤ run.Tinf := by
    have h0 : run.T 0 = 0 := by simp [BranchRun.T, run.state_zero]
    exact h0 ▸ run.T_le_Tinf 0
  have hterm1 : (∑' P : Qmax, dyadicUnitContent d ctx.s (⋃ Q' ∈ dyadNbhd P.1, Q'.toSet)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * run.Tinf) := by
    have htsum_le : (∑' P : Qmax, ENNReal.ofReal (ctx.cap P.1)) ≤ ENNReal.ofReal run.Tinf := by
      rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun P _ ↦ (ctx.cap_pos P.1).le]
      exact ENNReal.ofReal_le_ofReal (hQmax_fin F)
    calc ∑' P : Qmax, dyadicUnitContent d ctx.s (⋃ Q' ∈ dyadNbhd P.1, Q'.toSet)
        ≤ ∑' P : Qmax, (4 : ℝ≥0∞) ^ d * P.1.weight ctx.s :=
          tsum_le_tsum fun P ↦ dyadicUnitContent_dyadNbhd_le ctx.s P.1
      _ = (4 : ℝ≥0∞) ^ d * ∑' P : Qmax, ENNReal.ofReal (ctx.cap P.1) := by
          rw [ENNReal.tsum_mul_left]; congr 1; exact tsum_congr fun P ↦ (ctx.ofReal_cap P.1).symm
      _ ≤ (4 : ℝ≥0∞) ^ d * ENNReal.ofReal run.Tinf := mul_le_mul_right htsum_le _
      _ = ENNReal.ofReal ((4 : ℝ) ^ d * run.Tinf) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
  have hsum_Gfull := run.tsum_Gfull_le Gfull (fun _ hm ↦ hm.1)
  have hsum_geom : (∑' m : ℕ, ENNReal.ofReal (η * (2 : ℝ)⁻¹ ^ (m + 1))) = ENNReal.ofReal η := by
    have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) := by
      simpa [pow_succ] using summable_geometric_two.mul_right (2 : ℝ)⁻¹
    have hval : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1)) = 1 := by
      have h1 : (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) = fun m : ℕ ↦ (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ m := by
        ext m; rw [pow_succ', one_div]
      rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgeom.mul_left η),
      tsum_mul_left, hval, mul_one]
  have hterm2 : (∑' m : ℕ, dyadicUnitContent d ctx.s (ctx.Ψ '' Et m)) ≤
      ENNReal.ofReal run.Tinf + ENNReal.ofReal η := by
    calc ∑' m : ℕ, dyadicUnitContent d ctx.s (ctx.Ψ '' Et m)
        ≤ ∑' m : ℕ, (Gfull.indicator (fun m ↦ ENNReal.ofReal (run.winf m)) m +
            ENNReal.ofReal (η * (2 : ℝ)⁻¹ ^ (m + 1))) := tsum_le_tsum fun m ↦ by
          by_cases hm : m ∈ Gfull
          · rw [Set.indicator_of_mem hm]
            obtain ⟨j, hmj⟩ := mem_iUnion.mp hm.1
            have hw_nn : 0 ≤ run.winf m := (run.winf_eq hmj) ▸ ((run.valid j).w_pos m hmj).le
            rw [← ENNReal.ofReal_add hw_nn (by positivity)]
            exact (hEt_full m hm).2
          · rw [hEt_empty m hm, image_empty, dyadicUnitContent_empty]; exact zero_le
      _ = (∑' m : ℕ, Gfull.indicator (fun m ↦ ENNReal.ofReal (run.winf m)) m) +
            ∑' m : ℕ, ENNReal.ofReal (η * (2 : ℝ)⁻¹ ^ (m + 1)) := tsum_add
      _ ≤ ENNReal.ofReal run.Tinf + ENNReal.ofReal η := by
          rw [hsum_geom]; exact add_le_add_left hsum_Gfull _
  have hcont_le : essentialDyadicContent ctx.μ ctx.Ψ ctx.s ctx.U ≤
      ENNReal.ofReal (((4 : ℝ) ^ d + 1) * run.Tinf + η) :=
    (essentialDyadicContent_le_of_subset ctx.s hEstar_sub hEstar_μ).trans <|
      (dyadicUnitContent_mono himg_sub).trans <| (dyadicUnitContent_union_le ctx.s _ _).trans <|
        (add_le_add (dyadicUnitContent_iUnion_le ctx.s _)
          (dyadicUnitContent_iUnion_le ctx.s _)).trans <|
          (add_le_add hterm1 hterm2).trans_eq <| by
            rw [← ENNReal.ofReal_add hTinf_nn hη.le,
              ← ENNReal.ofReal_add (by positivity) (by linarith)]
            congr 1; ring
  have hU_ne_top : essentialDyadicContent ctx.μ ctx.Ψ ctx.s ctx.U ≠ ⊤ :=
    ((essentialDyadicContent_le_one ctx.s ctx.hU_sub).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hU_ne_top] at hcont_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcont_le

end BranchingEngine

/-! ### Main Branching Theorem -/

/-- **Essential-content dyadic-capped branching lemma**: given a Borel probability measure `μ` on a
finite-dimensional real normed space `E` with lower Hausdorff dimension strictly above `s > 0`, a
bi-Lipschitz chart `Ψ : E → EuclideanSpace ℝ (Fin d)`, a `μ`-almost-everywhere half-ball `limsup`
cover satisfying lower essential dyadic content and upper measure bounds on boundary-null shrunken
balls, and an open set `U ⊆ Ψ ⁻¹' [0, 1)^d` with positive essential dyadic content, there exist a
nonempty finite index set `J ⊆ ℕ` and positive weights `w : ℕ → ℝ` whose shrunken closed balls lie
in `U`, are pairwise disjoint, satisfy the `s`-dimensional Frostman cap on every unit dyadic cube,
and have total weight at least `(2 * (4 ^ d + 1))⁻¹` times the essential dyadic content of `U`. -/
theorem exists_essentialDyadic_branching
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (hd : 0 < d)
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ]
    {Ψ : E → EuclideanSpace ℝ (Fin d)} {lam L : ℝ} (hlam : 0 < lam) (hL : 1 ≤ L)
    (hlo : ∀ u v : E, lam * L⁻¹ * dist u v ≤ dist (Ψ u) (Ψ v))
    (hhi : ∀ u v : E, dist (Ψ u) (Ψ v) ≤ lam * L * dist u v)
    {x : ℕ → E} {r R R' : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_tend : Filter.Tendsto r Filter.atTop (nhds 0))
    (hR_pos : ∀ n, 0 < R n) (hRr : ∀ n, R n ≤ r n)
    (hR'_lo : ∀ n, R n / 2 < R' n) (hR'_hi : ∀ n, R' n < R n)
    (hfull : μ (Filter.limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) Filter.atTop) = 1)
    {s κ₀ : ℝ} (hs : 0 < s) (hs_lt : ENNReal.ofReal s < MeasureTheory.lowerMeasureHausdorffDim μ)
    (hκ₀ : 0 < κ₀)
    (hcont_dyad : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d →
      ENNReal.ofReal κ₀ * μ (Metric.closedBall (x n) (r n)) ≤
        essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)))
    (hμ_le : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d →
      μ (Metric.closedBall (x n) (r n)) ≤ ENNReal.ofReal ((2 * R n) ^ s))
    (hbdry_eq : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d →
      essentialDyadicContent μ Ψ s (Metric.closedBall (x n) (R' n)) =
        essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)))
    {U : Set E} (hU_open : IsOpen U) (hU_sub : U ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d)
    (hU_pos : 0 < essentialDyadicContent μ Ψ s U)
    (N₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_dyad : lam * L * δ < 1) :
    ∃ (J : Finset ℕ) (w : ℕ → ℝ),
      J.Nonempty ∧
      (∀ m ∈ J, N₀ ≤ m ∧ r m < δ ∧ Metric.closedBall (x m) (r m) ⊆ U) ∧
      (J : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (x m) (R' m)) ∧
      (∀ m ∈ J, 0 < w m ∧
        w m ≤ (essentialDyadicContent μ Ψ s (Metric.ball (x m) (R' m))).toReal) ∧
      (∀ Q : MeasureTheory.UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ J →
        (∀ m ∈ S, Ψ (x m) ∈ Q.toSet ∧ lam * L * R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
        ∑ m ∈ S, w m ≤ ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ s) ∧
      (essentialDyadicContent μ Ψ s U).toReal / (2 * ((4 : ℝ) ^ d + 1)) ≤ ∑ m ∈ J, w m := by
  let ctx : BranchCtx E d :=
    { hd, μ, hprob := inferInstance, Ψ, lam, L, hlam, hL, hlo, hhi, x, r, R, R',
      hr_pos, hr_tend, hR_pos, hRr, hR'_lo, hR'_hi, hfull, s, κ₀, hs, hs_lt, hκ₀,
      hcont_dyad, hμ_le, hbdry_eq, U, hU_open, hU_sub, hU_pos, N₀, δ, hδ, hδ_dyad }
  obtain ⟨run⟩ := ctx.exists_branchRun
  obtain ⟨Qmax, hQmax_sub, _, hQmax_dom, hQmax_fin⟩ := run.exists_Qmax
  have hWinf_zero := run.measure_Winf_eq_zero hQmax_sub hQmax_dom hQmax_fin
  have hcontent_le := run.content_U_le hQmax_dom hQmax_fin hWinf_zero
  have hU_ne_top : essentialDyadicContent μ Ψ s U ≠ ⊤ :=
    ((essentialDyadicContent_le_one s hU_sub).trans_lt ENNReal.one_lt_top).ne
  have hcU_pos : 0 < (essentialDyadicContent μ Ψ s U).toReal :=
    ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ d + 1 := by positivity
  have htarget_lt :
      (essentialDyadicContent μ Ψ s U).toReal / (2 * ((4 : ℝ) ^ d + 1)) < run.Tinf := by
    have h1 : (essentialDyadicContent μ Ψ s U).toReal / ((4 : ℝ) ^ d + 1) ≤ run.Tinf :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have h2 : (essentialDyadicContent μ Ψ s U).toReal / (2 * ((4 : ℝ) ^ d + 1)) <
        (essentialDyadicContent μ Ψ s U).toReal / ((4 : ℝ) ^ d + 1) := by
      rw [div_lt_div_iff₀ (by positivity) hden_pos]; nlinarith
    exact h2.trans_le h1
  obtain ⟨j₀, hj₀⟩ := (run.tendsto_T.eventually (Ioi_mem_nhds htarget_lt)).exists
  have hv := run.valid j₀
  refine ⟨(run.state j₀).G, (run.state j₀).w, ?_, hv.adm, hv.disj,
    fun m hm ↦ ⟨hv.w_pos m hm, hv.w_le m hm⟩, ?_, hj₀.le⟩
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hT0 : run.T j₀ = 0 := by simp [BranchRun.T, hemp]
    have hpos_lhs : 0 < (essentialDyadicContent μ Ψ s U).toReal / (2 * ((4 : ℝ) ^ d + 1)) := by
      positivity
    linarith [hj₀]
  · intro Q S hSJ hS
    have hS_sub : S ⊆ ctx.cubeIndices (run.state j₀).G Q := fun m hm ↦
      ctx.mem_cubeIndices_iff.mpr ⟨hSJ hm, hS m hm⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub
      (fun m hm _ ↦ (hv.w_pos m (ctx.mem_cubeIndices_iff.mp hm).1).le)).trans (hv.cap_le Q)

end PaperLib.MeasureTheory
