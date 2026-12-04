module

public import PaperLib.Topology.Coarse.HigsonCorona
public import PaperLib.Topology.Compactification.EndSpace
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Topology.Compactification.Freudenthal
import PaperLib.Topology.Compactness.Michael
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Metric Extension of Higson Functions, Coarsely Clopen Sets, and Corona Ends

This module develops the Dydak--Weighill metric extension theorem for Higson functions on closed
nets, the calculus and Higson smoothing of coarsely clopen sets, Boolean clopen duality on the
Higson corona of proper metric spaces, and the canonical identification of the connected
components of the Higson corona with `TauCeti.EndComponents X` on proper geodesic metric spaces:

1. **Coarsely clopen subsets (`Metric.IsCoarselyClopen`)**: subsets whose boundaries separate
   arbitrarily far outside bounded sets, forming a Boolean algebra invariant under bounded
   perturbations, witnessed positively (`Set.Ici 0`) and negatively (`2ℤ`) on `ℝ`.
2. **Dydak--Weighill metric extension theorem**: via paracompactness of metric subspaces
   (`paracompactSpace_of_metricSpace`) and `PartitionOfUnity.exists_isSubordinate`, real or
   complex Higson functions on closed `r`-nets `Y ⊆ X` extend to `X`, preserving `[0, 1]` bounds
   (real) and supremum norm (complex).
3. **Higson smoothing and corona clopen duality**: coarsely clopen subsets lift to `[0, 1]`-valued
   Higson functions (`1` vs `0` outside bounded sets); conversely on proper metric spaces every
   clopen subset of `CoarseSpace.higsonCorona X` arises from `CoarseSpace.higsonCoronaClopen`,
   with bounded symmetric difference as kernel, separating connected components of the corona.
4. **Geodesic corona components and Freudenthal ends**: on proper geodesic metric spaces `X`
   (including empty and compact spaces), continuous functions on `FreudenthalEndSpace X` restrict
   to Higson functions on `X`, inducing a quotient map with connected fibers and a homeomorphism
   `ConnectedComponents (CoarseSpace.higsonCorona X) ≃ₜ TauCeti.EndComponents X`.

## Main declarations

- `Metric.IsCoarselyClopen`, `Metric.isCoarselyClopen_Ici_real`,
  `Metric.not_isCoarselyClopen_even_real`
- `CoarseSpace.exists_isHigsonFunction_restrict_eq_of_isClosed_net_real`,
  `CoarseSpace.exists_isHigsonFunction_restrict_eq_of_isClosed_net`,
  `CoarseSpace.exists_isHigsonFunction_restrict_eq_norm_eq_of_isClosed_net`
- `CoarseSpace.exists_higson_one_zero_of_isCoarselyClopen`, `CoarseSpace.higsonCoronaClopen`,
  `CoarseSpace.surjective_higsonCoronaClopen`,
  `CoarseSpace.higsonCoronaClopen_eq_iff_isBounded_symmDiff`,
  `CoarseSpace.connectedComponent_higsonCorona_eq_iff_forall_isCoarselyClopen`
- `CoarseSpace.isCoarselyClopen_componentSet`,
  `CoarseSpace.connectedComponents_higsonCorona_homeomorph_endComponents`,
  `CoarseSpace.natCard_connectedComponents_higsonCorona_real`
-/

public noncomputable section

open Filter Function Set Topology BoundedContinuousFunction
open scoped NNReal Topology BoundedContinuousFunction symmDiff

universe u

/-! ### Coarsely clopen subsets in pseudometric spaces -/

namespace Metric

section CoarselyClopen

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `U ⊆ X` of a pseudometric space is **coarsely clopen** if for every `r : ℝ`, there
exists a bounded set `B ⊆ X` outside which `U \ B` and `Uᶜ \ B` are separated by distance
strictly greater than `r`. -/
def IsCoarselyClopen (U : Set X) : Prop :=
  ∀ r : ℝ, ∃ B : Set X, Bornology.IsBounded B ∧ ∀ x ∈ U \ B, ∀ y ∈ Uᶜ \ B, r < dist x y

theorem isCoarselyClopen_def (U : Set X) :
    IsCoarselyClopen U ↔
      ∀ r : ℝ, ∃ B : Set X, Bornology.IsBounded B ∧ ∀ x ∈ U \ B, ∀ y ∈ Uᶜ \ B, r < dist x y :=
  Iff.rfl

/- `isCoarselyClopen_iff` stays untagged so `IsCoarselyClopen U` is the `simp`-normal head. -/
theorem isCoarselyClopen_iff {U : Set X} :
    IsCoarselyClopen U ↔
      ∀ r : ℝ, ∃ B : Set X, Bornology.IsBounded B ∧ ∀ x ∈ U \ B, ∀ y ∈ Uᶜ \ B, r < dist x y :=
  Iff.rfl

/-- Non-strict distance characterization of `Metric.IsCoarselyClopen`. -/
theorem isCoarselyClopen_iff_le {U : Set X} :
    IsCoarselyClopen U ↔
      ∀ r : ℝ, ∃ B : Set X, Bornology.IsBounded B ∧ ∀ x ∈ U \ B, ∀ y ∈ Uᶜ \ B, r ≤ dist x y := by
  refine ⟨fun h r ↦ let ⟨B, hB, hsep⟩ := h r; ⟨B, hB, fun x hx y hy ↦ (hsep x hx y hy).le⟩,
    fun h r ↦ let ⟨B, hB, hsep⟩ := h (r + 1); ⟨B, hB, fun x hx y hy ↦ ?_⟩⟩
  linarith [hsep x hx y hy]

/-- The complement of a coarsely clopen subset is coarsely clopen. -/
theorem IsCoarselyClopen.compl {U : Set X} (hU : IsCoarselyClopen U) : IsCoarselyClopen Uᶜ :=
  fun r ↦ let ⟨B, hB, hsep⟩ := hU r; ⟨B, hB, fun x hx y hy ↦
    dist_comm y x ▸ hsep y (by rwa [compl_compl] at hy) x hx⟩

@[simp, grind =]
theorem isCoarselyClopen_compl {U : Set X} : IsCoarselyClopen Uᶜ ↔ IsCoarselyClopen U :=
  ⟨fun h ↦ compl_compl U ▸ h.compl, IsCoarselyClopen.compl⟩

/-- The empty subset is coarsely clopen. -/
@[simp, grind .]
theorem isCoarselyClopen_empty : IsCoarselyClopen (∅ : Set X) :=
  fun _ ↦ ⟨∅, Bornology.isBounded_empty, fun _ hx ↦ False.elim hx.1⟩

/-- The full space is coarsely clopen. -/
@[simp, grind .]
theorem isCoarselyClopen_univ : IsCoarselyClopen (Set.univ : Set X) :=
  fun _ ↦ ⟨∅, Bornology.isBounded_empty, fun _ _ _ hy ↦ False.elim (hy.1 (Set.mem_univ _))⟩

/-- The intersection of two coarsely clopen subsets is coarsely clopen. -/
theorem IsCoarselyClopen.inter {U V : Set X} (hU : IsCoarselyClopen U)
    (hV : IsCoarselyClopen V) : IsCoarselyClopen (U ∩ V) := by
  intro r
  obtain ⟨BU, hBU, hsepU⟩ := hU r; obtain ⟨BV, hBV, hsepV⟩ := hV r
  refine ⟨BU ∪ BV, hBU.union hBV, fun x hx y hy ↦ ?_⟩
  rcases not_and_or.mp hy.1 with hyU | hyV
  · exact hsepU x ⟨hx.1.1, fun h ↦ hx.2 (.inl h)⟩ y ⟨hyU, fun h ↦ hy.2 (.inl h)⟩
  · exact hsepV x ⟨hx.1.2, fun h ↦ hx.2 (.inr h)⟩ y ⟨hyV, fun h ↦ hy.2 (.inr h)⟩

/-- The union of two coarsely clopen subsets is coarsely clopen. -/
theorem IsCoarselyClopen.union {U V : Set X} (hU : IsCoarselyClopen U)
    (hV : IsCoarselyClopen V) : IsCoarselyClopen (U ∪ V) :=
  isCoarselyClopen_compl.mp (compl_union U V ▸ hU.compl.inter hV.compl)

/-- The set difference of two coarsely clopen subsets is coarsely clopen. -/
theorem IsCoarselyClopen.sdiff {U V : Set X} (hU : IsCoarselyClopen U)
    (hV : IsCoarselyClopen V) : IsCoarselyClopen (U \ V) :=
  hU.inter hV.compl

/-- The symmetric difference of two coarsely clopen subsets is coarsely clopen. -/
theorem IsCoarselyClopen.symmDiff {U V : Set X} (hU : IsCoarselyClopen U)
    (hV : IsCoarselyClopen V) : IsCoarselyClopen (U ∆ V) :=
  (hU.sdiff hV).union (hV.sdiff hU)

/-- Every bounded subset is coarsely clopen. -/
theorem isCoarselyClopen_of_isBounded {U : Set X} (hU : Bornology.IsBounded U) :
    IsCoarselyClopen U :=
  fun _ ↦ ⟨U, hU, fun _ hx ↦ False.elim (hx.2 hx.1)⟩

/-- Every subset with bounded complement is coarsely clopen. -/
theorem isCoarselyClopen_of_isBounded_compl {U : Set X} (hU : Bornology.IsBounded Uᶜ) :
    IsCoarselyClopen U :=
  isCoarselyClopen_compl.mp (isCoarselyClopen_of_isBounded hU)

/-- Bounded perturbations preserve coarse clopenness. -/
theorem IsCoarselyClopen.of_isBounded_symmDiff {U V : Set X} (hU : IsCoarselyClopen U)
    (hUV : Bornology.IsBounded (U ∆ V)) : IsCoarselyClopen V := by
  intro r; obtain ⟨B, hB, hsep⟩ := hU r
  refine ⟨B ∪ U ∆ V, hB.union hUV, fun x hx y hy ↦ hsep x
    ⟨by_contra fun h ↦ hx.2 (.inr (.inr ⟨hx.1, h⟩)), fun h ↦ hx.2 (.inl h)⟩ y
    ⟨fun h ↦ hy.2 (.inr (.inl ⟨h, hy.1⟩)), fun h ↦ hy.2 (.inl h)⟩⟩

/-- Positive witness: `Set.Ici (0 : ℝ)` is coarsely clopen in `ℝ`. -/
theorem isCoarselyClopen_Ici_real : IsCoarselyClopen (Set.Ici (0 : ℝ)) := fun r ↦ by
  refine ⟨Metric.closedBall (0 : ℝ) (max r 0), Metric.isBounded_closedBall, fun x hx y hy ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx.1; have hy0 : y < 0 := not_le.mp hy.1
  have hx_gt : max r 0 < x := by
    have h := not_le.mp fun h ↦ hx.2 (Metric.mem_closedBall.mpr h)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at h
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hy0.trans_le hx0))]; linarith [le_max_left r 0]

/-- Negative witness: the even integers `{2n | n : ℤ}` are not coarsely clopen in `ℝ`. -/
theorem not_isCoarselyClopen_even_real :
    ¬ IsCoarselyClopen {x : ℝ | ∃ n : ℤ, x = 2 * (n : ℝ)} := by
  intro h; obtain ⟨B, hB, hsep⟩ := h 2
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hB
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 R / 2)
  have hRn : R < 2 * (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2)).mp hn, le_max_right 0 R]
  have hnotB : ∀ z : ℝ, 2 * (n : ℝ) ≤ z → z ∉ B := fun z hz hzB ↦ by
    have hb := Metric.mem_closedBall.mp (hBR hzB)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hb; linarith
  have hdist := hsep (2 * (n : ℝ)) ⟨⟨n, by push_cast; rfl⟩, hnotB _ le_rfl⟩ (2 * (n : ℝ) + 1)
    ⟨fun ⟨k, hk⟩ ↦ by
      have : (2 : ℤ) * (k - n) = 1 := by exact_mod_cast (by linarith : 2 * ((k : ℝ) - n) = 1)
      omega, hnotB _ (by linarith)⟩
  rw [Real.dist_eq, show 2 * (n : ℝ) - (2 * (n : ℝ) + 1) = -1 by ring, abs_neg, abs_one] at hdist
  linarith

end CoarselyClopen

end Metric

/-! ### Dydak--Weighill metric extension theorem for Higson functions -/

namespace CoarseSpace

section DydakWeighill

private lemma exists_net_point_near {X : Type*} [MetricSpace X] {Y : Set X}
    (hY_closed : IsClosed Y) {r : ℝ} (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r) (z : ↥Yᶜ) :
    ∃ y : ↥Y, dist z.1 y.1 < min (2 * Metric.infDist z.1 Y) r := by
  obtain ⟨y₀, hy₀, hy₀_lt⟩ := hY_net z.1
  have hlt : Metric.infDist z.1 Y < min (2 * Metric.infDist z.1 Y) r :=
    lt_min (by linarith [(hY_closed.notMem_iff_infDist_pos ⟨y₀, hy₀⟩).mp z.2])
      ((Metric.infDist_le_dist_of_mem hy₀).trans_lt hy₀_lt)
  obtain ⟨y, hyY, hy_lt⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp hlt
  exact ⟨⟨y, hyY⟩, hy_lt⟩

private lemma convex_sum_sub_sum_abs_le {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ} {ε : ℝ}
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i = 1)
    (hv_nn : ∀ j ∈ J, 0 ≤ v j) (hv_sum : ∑ j ∈ J, v j = 1)
    (hab : ∀ i ∈ I, ∀ j ∈ J, |a i - b j| ≤ ε) :
    |∑ i ∈ I, w i * a i - ∑ j ∈ J, v j * b j| ≤ ε := by
  have h1 : ∑ i ∈ I, w i * a i = ∑ i ∈ I, ∑ j ∈ J, w i * v j * a i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [mul_right_comm (w i) _ (a i), ← Finset.mul_sum, hv_sum, mul_one]
  have h2 : ∑ j ∈ J, v j * b j = ∑ i ∈ I, ∑ j ∈ J, w i * v j * b j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_assoc, ← Finset.sum_mul, hw_sum, one_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hle : ∑ i ∈ I, ∑ j ∈ J, |w i * v j * (a i - b j)| ≤ ∑ i ∈ I, ∑ j ∈ J, w i * v j * ε :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn i hi), abs_of_nonneg (hv_nn j hj)]
      exact mul_le_mul_of_nonneg_left (hab i hi j hj) (mul_nonneg (hw_nn i hi) (hv_nn j hj))
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans <| hle.trans_eq (by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hv_sum, mul_one, hw_sum, one_mul])

private def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ)
    (z : E) : E :=
  if R ≤ 0 then 0 else (R / max R ‖z‖) • z

private lemma radialRetract_apply_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) {z : E} (hz : ‖z‖ ≤ R) :
    radialRetract R z = z := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [radialRetract, norm_le_zero_iff.mp hz]
  · simp [radialRetract, hRpos.not_ge, max_eq_left hz, div_self hRpos.ne']

private lemma norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (z : E) : ‖radialRetract R z‖ ≤ R := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [radialRetract]
  · simp only [radialRetract, hRpos.not_ge, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hmax_pos : 0 < max R ‖z‖ := lt_max_of_lt_left hRpos
    rw [abs_of_nonneg (div_nonneg hR hmax_pos.le), div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
    exact mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) hR

private lemma lipschitzWith_radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) : LipschitzWith 2 (radialRetract (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hR : R ≤ 0
  · simp [radialRetract, hR]
  have hRpos : 0 < R := lt_of_not_ge hR
  simp only [radialRetract, hR, ↓reduceIte, dist_eq_norm]
  set mx := max R ‖x‖; set my := max R ‖y‖
  have hmx : 0 < mx := lt_max_of_lt_left hRpos; have hmy : 0 < my := lt_max_of_lt_left hRpos
  rw [show (R / mx) • x - (R / my) • y = (R / mx) • (x - y) + (R / mx - R / my) • y by
    rw [smul_sub, sub_smul]; abel]
  have h1 : ‖(R / mx) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hRpos.le hmx.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmx).mpr (le_max_left R ‖x‖))
  have h2 : ‖(R / mx - R / my) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show R / mx - R / my = R * (my - mx) / (mx * my) by field_simp [hmx.ne', hmy.ne'],
      abs_div, abs_mul, abs_of_pos hRpos, abs_of_pos (mul_pos hmx hmy)]
    have hmyx : |my - mx| ≤ ‖x - y‖ := by
      have hmax : |max R ‖y‖ - max R ‖x‖| ≤ |‖y‖ - ‖x‖| := by
        rcases le_total R ‖x‖ with hx | hx <;> rcases le_total R ‖y‖ with hy | hy
        · simp [max_eq_right hx, max_eq_right hy]
        · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · simp [max_eq_left hx, max_eq_left hy]
      exact hmax.trans (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
    have hcoef : R * ‖y‖ / (mx * my) ≤ 1 := (div_le_one (mul_pos hmx hmy)).mpr
      (mul_le_mul (le_max_left R ‖x‖) (le_max_right R ‖y‖) (norm_nonneg y) hmx.le)
    rw [show R * |my - mx| / (mx * my) * ‖y‖ = (R * ‖y‖ / (mx * my)) * |my - mx| by ring]
    simpa only [one_mul] using mul_le_mul hcoef hmyx (abs_nonneg _) zero_le_one
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num; ring))

/-- **Dydak--Weighill metric extension theorem (real `[0, 1]`-valued version)**: every real Higson
function `f` taking values in `[0, 1]` on a closed metric `r`-net `Y ⊆ X` extends to a real
Higson function `g` on `X` taking values in `[0, 1]`. -/
theorem exists_isHigsonFunction_restrict_eq_of_isClosed_net_real
    {X : Type u} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y)
    {r : ℝ} (hr : 0 < r) (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r)
    (f : @higsonSubalgebra ↥Y ℝ _ (ofPseudoMetricSpace ↥Y) _)
    (hf01 : ∀ y : ↥Y, (f : ↥Y →ᵇ ℝ) y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : @higsonSubalgebra X ℝ _ (ofPseudoMetricSpace X) _,
      (∀ y : ↥Y, (g : X →ᵇ ℝ) y = (f : ↥Y →ᵇ ℝ) y) ∧
        ∀ x : X, (g : X →ᵇ ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let _ := TopologicalSpace.paracompactSpace_of_metricSpace ↥Yᶜ
  let U : ↥Yᶜ → Set ↥Yᶜ := fun z ↦ Subtype.val ⁻¹' Metric.ball z.1 (Metric.infDist z.1 Y / 3)
  have hU_cov : (Set.univ : Set ↥Yᶜ) ⊆ ⋃ z : ↥Yᶜ, U z := fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by
    obtain ⟨y₀, hy₀, _⟩ := hY_net z.1
    exact Metric.mem_ball_self
      (div_pos ((hY_closed.notMem_iff_infDist_pos ⟨y₀, hy₀⟩).mp z.2) (by norm_num))⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val) hU_cov
  choose yNet hyNet_dist using fun z : ↥Yᶜ ↦ exists_net_point_near hY_closed hY_net z
  let gFun : X → ℝ := fun x ↦
    if hx : x ∈ Y then (f : ↥Y →ᵇ ℝ) ⟨x, hx⟩ else ∑ᶠ z : ↥Yᶜ, ρ z ⟨x, hx⟩ * (f : ↥Y →ᵇ ℝ) (yNet z)
  have hsum_eq (w : ↥Yᶜ) : ∑ᶠ z : ↥Yᶜ, ρ z w * (f : ↥Y →ᵇ ℝ) (yNet z) =
      ∑ z ∈ ρ.finsupport w, ρ z w * (f : ↥Y →ᵇ ℝ) (yNet z) :=
    finsum_eq_sum_of_support_subset _ fun z hz ↦ (ρ.coe_finsupport w) ▸ left_ne_zero_of_mul hz
  have hgFun_01 : ∀ x : X, gFun x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ Y
    · simpa only [gFun, dite_eq_left hx] using hf01 ⟨x, hx⟩
    · simp only [gFun, dite_eq_right hx, hsum_eq ⟨x, hx⟩]
      refine ⟨Finset.sum_nonneg fun z _ ↦ mul_nonneg (ρ.nonneg z _) (hf01 _).1,
        (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hf01 _).2
          (ρ.nonneg z _)).trans_eq (by simp [ρ.sum_finsupport (Set.mem_univ _)])⟩
  have hgFun_cont : Continuous gFun := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    by_cases hx₀ : x₀ ∈ Y
    · rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp
        ((f : ↥Y →ᵇ ℝ).continuous.continuousAt (x := ⟨x₀, hx₀⟩)) (ε / 2) (half_pos hε)
      refine ⟨δ / 5, by positivity, fun {x} hx_dist ↦ ?_⟩
      by_cases hx : x ∈ Y
      · simp only [gFun, dite_eq_left hx, dite_eq_left hx₀]
        exact (hfδ (hx_dist.trans (by linarith))).trans (half_lt_self hε)
      · rw [Real.dist_eq]
        simp only [gFun, dite_eq_right hx, dite_eq_left hx₀, hsum_eq ⟨x, hx⟩]
        rw [← one_mul ((f : ↥Y →ᵇ ℝ) ⟨x₀, hx₀⟩), ← Finset.sum_singleton
          (fun _ : Unit ↦ (1 : ℝ) * (f : ↥Y →ᵇ ℝ) ⟨x₀, hx₀⟩) ()]
        refine (convex_sum_sub_sum_abs_le (w := fun z ↦ ρ z ⟨x, hx⟩) (v := fun _ : Unit ↦ 1)
          (fun z _ ↦ ρ.nonneg z ⟨x, hx⟩) (ρ.sum_finsupport (Set.mem_univ _))
          (fun _ _ ↦ zero_le_one) (by simp) fun z hz _ _ ↦ ?_).trans_lt (half_lt_self hε)
        have hzx : dist x z.1 < Metric.infDist z.1 Y / 3 := Metric.mem_ball.mp
          (hρ_sub z (subset_closure ((ρ.mem_finsupport ⟨x, hx⟩).mp hz)))
        have hinf := Metric.infDist_le_dist_of_mem hx₀ (x := z.1)
        have htri := dist_triangle z.1 x x₀; rw [dist_comm z.1 x] at htri
        have h1 : dist (yNet z).1 z.1 < 2 * Metric.infDist z.1 Y :=
          dist_comm z.1 _ ▸ (lt_min_iff.mp (hyNet_dist z)).1
        have h2 := dist_triangle4 (yNet z).1 z.1 x x₀; rw [dist_comm z.1 x] at h2
        exact (hfδ (show dist (yNet z) ⟨x₀, hx₀⟩ < δ from by
          change dist (yNet z).1 x₀ < δ; linarith)).le
    · let hC : ↥Yᶜ → ℝ := fun w ↦ ∑ᶠ z : ↥Yᶜ, ρ z w • (f : ↥Y →ᵇ ℝ) (yNet z)
      let inv_sub : X → ↥Yᶜ := fun x ↦ if hx : x ∈ Y then ⟨x₀, hx₀⟩ else ⟨x, hx⟩
      have hsub_cont : ContinuousAt inv_sub x₀ :=
        Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr <| by
          filter_upwards [(hY_closed.isOpen_compl).mem_nhds hx₀] with x hx
          simp [inv_sub, dite_eq_right hx])
      have hg_ev : gFun =ᶠ[𝓝 x₀] hC ∘ inv_sub := by
        filter_upwards [(hY_closed.isOpen_compl).mem_nhds hx₀] with x hx
        simp [gFun, inv_sub, dite_eq_right hx, hC, smul_eq_mul]
      exact ((ρ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const).continuousAt.comp
        hsub_cont).congr hg_ev.symm
  let gBdd : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gFun hgFun_cont 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hgFun_01 x).1], (hgFun_01 x).2⟩
  have hg_higson : @IsHigsonFunction X ℝ _ (ofPseudoMetricSpace X) _ gBdd := by
    let _ := ofPseudoMetricSpace X
    rw [isHigsonFunction_iff, hasVanishingVariation_iff_notMem_and]
    intro E hE ε hε; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hER⟩
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · exact ⟨∅, isBounded_ofPseudoMetricSpace_iff.mpr Bornology.isBounded_empty,
        fun x ↦ isEmptyElim x⟩
    have hEY : @IsControlled ↥Y (ofPseudoMetricSpace ↥Y)
        {q : ↥Y × ↥Y | dist q.1 q.2 ≤ R + 4 * r} :=
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨R + 4 * r, by positivity, fun _ hq ↦ hq⟩
    obtain ⟨KY, hKY, hfKY⟩ := (@hasVanishingVariation_iff_notMem_and ↥Y ℝ
      (ofPseudoMetricSpace ↥Y) _ _).mp f.2 hEY (ε / 2) (half_pos hε)
    obtain ⟨y₀, hy₀, _⟩ := hY_net x₀
    obtain ⟨RY, hRY⟩ := (Metric.isBounded_iff_subset_closedBall (⟨y₀, hy₀⟩ : ↥Y)).mp
      (isBounded_ofPseudoMetricSpace_iff.mp hKY)
    let M : ℝ := RY + dist x₀ y₀
    refine ⟨Metric.closedBall x₀ (M + 2 * r),
      isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_closedBall,
      fun x y hxy ⟨hxK, hyK⟩ ↦ ?_⟩
    have hnot_KY : ∀ p u, dist p u.1 < 2 * r → M + 2 * r < dist p x₀ → u ∉ KY :=
      fun p u hpu hp0 huKY ↦ by
        have hu' : dist u.1 y₀ ≤ RY := Metric.mem_closedBall.mp (hRY huKY)
        linarith [dist_triangle p u.1 x₀, dist_triangle_right u.1 x₀ y₀, dist_comm x₀ y₀]
    have hrep : ∀ p : X, M + 2 * r < dist p x₀ →
        ∃ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (u : ι → ↥Y),
          (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i = 1) ∧
          (∀ i ∈ I, dist p (u i).1 < 2 * r ∧ u i ∉ KY) ∧
          gBdd p = ∑ i ∈ I, w i * (f : ↥Y →ᵇ ℝ) (u i) := fun p hp0 ↦ by
      by_cases hpY : p ∈ Y
      · refine ⟨PUnit.{u + 1}, {PUnit.unit}, fun _ ↦ 1, fun _ ↦ ⟨p, hpY⟩,
          fun _ _ ↦ zero_le_one, by simp, fun _ _ ↦ ?_, by simp [gBdd, gFun, hpY]⟩
        exact ⟨by rw [dist_self]; positivity,
          hnot_KY p ⟨p, hpY⟩ (by rw [dist_self]; positivity) hp0⟩
      · refine ⟨↥Yᶜ, ρ.finsupport ⟨p, hpY⟩, fun z ↦ ρ z ⟨p, hpY⟩, yNet,
          fun z _ ↦ ρ.nonneg z ⟨p, hpY⟩, ρ.sum_finsupport (Set.mem_univ _), fun z hz ↦ ?_,
          by simp only [gBdd, coe_ofNormedAddCommGroup, gFun, dite_eq_right hpY,
            hsum_eq ⟨p, hpY⟩]⟩
        have hzp : dist p z.1 < Metric.infDist z.1 Y / 3 := Metric.mem_ball.mp
          (hρ_sub z (subset_closure ((ρ.mem_finsupport ⟨p, hpY⟩).mp hz)))
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := hY_net z.1
        have hinf := (Metric.infDist_le_dist_of_mem hy₁).trans_lt hy₁_lt
        have hpu : dist p (yNet z).1 < 2 * r := (dist_triangle p z.1 (yNet z).1).trans_lt
          (by linarith [(lt_min_iff.mp (hyNet_dist z)).2])
        exact ⟨hpu, hnot_KY p (yNet z) hpu hp0⟩
    obtain ⟨_, I₁, w₁, u₁, hw₁_nn, hw₁_sum, hu₁, hg_x⟩ :=
      hrep x (not_le.mp fun h ↦ hxK (Metric.mem_closedBall.mpr h))
    obtain ⟨_, I₂, w₂, u₂, hw₂_nn, hw₂_sum, hu₂, hg_y⟩ :=
      hrep y (not_le.mp fun h ↦ hyK (Metric.mem_closedBall.mpr h))
    rw [Real.dist_eq, hg_x, hg_y]
    refine (convex_sum_sub_sum_abs_le hw₁_nn hw₁_sum hw₂_nn hw₂_sum fun i hi j hj ↦ ?_).trans_lt
      (half_lt_self hε)
    have h1 : dist (u₁ i).1 x < 2 * r := dist_comm x _ ▸ (hu₁ i hi).1
    have htri := dist_triangle4 (u₁ i).1 x y (u₂ j).1
    have huij : dist (u₁ i) (u₂ j) ≤ R + 4 * r := by
      change dist (u₁ i).1 (u₂ j).1 ≤ R + 4 * r; linarith [hER (x, y) hxy, (hu₂ j hj).1]
    exact (hfKY huij ⟨(hu₁ i hi).2, (hu₂ j hj).2⟩).le
  exact ⟨⟨gBdd, hg_higson⟩, fun y ↦ by change gFun y.1 = _; simp [gFun, y.2], hgFun_01⟩

/-- **Dydak--Weighill metric extension theorem (unbounded real version)**: every real Higson
function `f` on a closed metric `r`-net `Y ⊆ X` extends to a real Higson function `g` on `X`. -/
theorem exists_isHigsonFunction_restrict_eq_of_isClosed_net_real_unbounded
    {X : Type*} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y)
    {r : ℝ} (hr : 0 < r) (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r)
    (f : @higsonSubalgebra ↥Y ℝ _ (ofPseudoMetricSpace ↥Y) _) :
    ∃ g : @higsonSubalgebra X ℝ _ (ofPseudoMetricSpace X) _,
      ∀ y : ↥Y, (g : X →ᵇ ℝ) y = (f : ↥Y →ᵇ ℝ) y := by
  let _ := ofPseudoMetricSpace ↥Y; let _ := ofPseudoMetricSpace X
  let a : ℝ := ‖f‖ + 1; have ha_pos : 0 < a := by positivity
  let f01 : higsonSubalgebra ↥Y ℝ := (1 / (2 * a)) • (f + a • 1)
  have hf01_apply (y : ↥Y) : (f01 : ↥Y →ᵇ ℝ) y = ((f : ↥Y →ᵇ ℝ) y + a) / (2 * a) := by
    change (1 / (2 * a)) * ((f : ↥Y →ᵇ ℝ) y + a * 1) = _; ring
  have hf01_mem : ∀ y : ↥Y, (f01 : ↥Y →ᵇ ℝ) y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    have hy : |(f : ↥Y →ᵇ ℝ) y| ≤ ‖f‖ := (f : ↥Y →ᵇ ℝ).norm_coe_le_norm y
    rw [abs_le] at hy; rw [hf01_apply]
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  obtain ⟨g01, hg01_eq, _⟩ :=
    exists_isHigsonFunction_restrict_eq_of_isClosed_net_real hY_closed hr hY_net f01 hf01_mem
  refine ⟨(2 * a) • g01 - a • 1, fun y ↦ ?_⟩
  change 2 * a * (g01 : X →ᵇ ℝ) y - a * 1 = (f : ↥Y →ᵇ ℝ) y
  have h2a : 2 * a ≠ 0 := by positivity
  rw [hg01_eq y, hf01_apply y]; field_simp [h2a]; ring

/-- **Dydak--Weighill metric extension theorem (complex version)**: every complex Higson function
`f` on a closed metric `r`-net `Y ⊆ X` extends to a complex Higson function `g` on `X`. -/
theorem exists_isHigsonFunction_restrict_eq_of_isClosed_net
    {X : Type*} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y)
    {r : ℝ} (hr : 0 < r) (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r)
    (f : @higsonStarSubalgebra ↥Y _ (ofPseudoMetricSpace ↥Y)) :
    ∃ g : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X),
      ∀ y : ↥Y, (g : X →ᵇ ℂ) y = (f : ↥Y →ᵇ ℂ) y := by
  let _ := ofPseudoMetricSpace ↥Y; let _ := ofPseudoMetricSpace X
  let fre : ↥Y →ᵇ ℝ := Complex.reCLM.compLeftContinuousBounded ↥Y (f : ↥Y →ᵇ ℂ)
  let fim : ↥Y →ᵇ ℝ := Complex.imCLM.compLeftContinuousBounded ↥Y (f : ↥Y →ᵇ ℂ)
  obtain ⟨gre, hgre⟩ := exists_isHigsonFunction_restrict_eq_of_isClosed_net_real_unbounded
    hY_closed hr hY_net ⟨fre,
      LipschitzWith.hasVanishingVariation_comp Complex.reCLM.lipschitzWith f.2⟩
  obtain ⟨gim, hgim⟩ := exists_isHigsonFunction_restrict_eq_of_isClosed_net_real_unbounded
    hY_closed hr hY_net ⟨fim,
      LipschitzWith.hasVanishingVariation_comp Complex.imCLM.lipschitzWith f.2⟩
  refine ⟨⟨Complex.ofRealCLM.compLeftContinuousBounded X (gre : X →ᵇ ℝ),
      LipschitzWith.hasVanishingVariation_comp Complex.isometry_ofReal.lipschitzWith gre.2⟩ +
    Complex.I • ⟨Complex.ofRealCLM.compLeftContinuousBounded X (gim : X →ᵇ ℝ),
      LipschitzWith.hasVanishingVariation_comp Complex.isometry_ofReal.lipschitzWith gim.2⟩,
    fun y ↦ ?_⟩
  change ((gre : X →ᵇ ℝ) y.1 : ℂ) + Complex.I * ((gim : X →ᵇ ℝ) y.1 : ℂ) = (f : ↥Y →ᵇ ℂ) y
  rw [hgre y, hgim y]; apply Complex.ext <;> simp [fre, fim]

/-- **Norm-preserving Dydak--Weighill metric extension theorem (complex version)**: every complex
Higson function `f` on a closed metric `r`-net `Y ⊆ X` extends to `g` on `X` with `‖g‖ = ‖f‖`. -/
theorem exists_isHigsonFunction_restrict_eq_norm_eq_of_isClosed_net
    {X : Type*} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y)
    {r : ℝ} (hr : 0 < r) (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r)
    (f : @higsonStarSubalgebra ↥Y _ (ofPseudoMetricSpace ↥Y)) :
    ∃ g : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X),
      (∀ y : ↥Y, (g : X →ᵇ ℂ) y = (f : ↥Y →ᵇ ℂ) y) ∧ ‖g‖ = ‖f‖ := by
  obtain ⟨g₀, hg₀⟩ := exists_isHigsonFunction_restrict_eq_of_isClosed_net hY_closed hr hY_net f
  let gBdd : X →ᵇ ℂ :=
    (g₀ : X →ᵇ ℂ).comp (radialRetract ‖f‖) (lipschitzWith_radialRetract ‖f‖)
  have hg_eq : ∀ y : ↥Y, gBdd y.1 = (f : ↥Y →ᵇ ℂ) y := fun y ↦ by
    change radialRetract ‖f‖ ((g₀ : X →ᵇ ℂ) y.1) = (f : ↥Y →ᵇ ℂ) y
    rw [hg₀ y, radialRetract_apply_of_norm_le (norm_nonneg f) ((f : ↥Y →ᵇ ℂ).norm_coe_le_norm y)]
  exact ⟨⟨gBdd, @IsHigsonFunction.comp X ℂ ℂ _ (ofPseudoMetricSpace X) _ _ _ _
      (lipschitzWith_radialRetract ‖f‖) _ g₀.2⟩, hg_eq, le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦
      norm_radialRetract_le (norm_nonneg f) ((g₀ : X →ᵇ ℂ) x))
    ((BoundedContinuousFunction.norm_le (norm_nonneg gBdd)).mpr fun y ↦ by
      change ‖(f : ↥Y →ᵇ ℂ) y‖ ≤ ‖gBdd‖; rw [← hg_eq y]; exact gBdd.norm_coe_le_norm y.1)⟩

end DydakWeighill

/-! ### Coarsely clopen smoothing and clopen duality on the Higson corona -/

section CoronaClopenDuality

private lemma infDist_add_infDist_ge_of_sep {X : Type*} [PseudoMetricSpace X]
    {A C : Set X} (hA : A.Nonempty) (hC : C.Nonempty) {c : ℝ}
    (hsep : ∀ a ∈ A, ∀ b ∈ C, c < dist a b) (x : X) :
    c ≤ Metric.infDist x A + Metric.infDist x C := by
  have h1 : ∀ a ∈ A, c - Metric.infDist x C ≤ dist x a := fun a ha ↦ by
    have hinfC : c - dist x a ≤ Metric.infDist x C := (Metric.le_infDist hC).mpr fun b hb ↦ by
      linarith [dist_triangle_left a b x, hsep a ha b hb]
    linarith
  linarith [(Metric.le_infDist hA).mpr h1]

/-- Every coarsely clopen subset `U ⊆ X` of a pseudometric space admits a real `[0, 1]`-valued
Higson function equal to `1` on `U \ B` and `0` on `Uᶜ \ B` for some bounded set `B ⊆ X`. -/
theorem exists_higson_one_zero_real_of_isCoarselyClopen
    {X : Type*} [PseudoMetricSpace X] {U : Set X} (hU : Metric.IsCoarselyClopen U) :
    ∃ (f : @higsonSubalgebra X ℝ _ (ofPseudoMetricSpace X) _) (B : Set X),
      Bornology.IsBounded B ∧
      (∀ x : X, (f : X →ᵇ ℝ) x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U \ B, (f : X →ᵇ ℝ) x = 1) ∧
      (∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℝ) x = 0) := by
  by_cases hU_bdd : Bornology.IsBounded U
  · exact ⟨0, U, hU_bdd, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ hx ↦ (hx.2 hx.1).elim, fun _ _ ↦ rfl⟩
  by_cases hUc_bdd : Bornology.IsBounded Uᶜ
  · exact ⟨1, Uᶜ, hUc_bdd, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun _ _ ↦ rfl, fun _ hx ↦ (hx.2 hx.1).elim⟩
  obtain ⟨B₀, hB₀, hsep₀⟩ := hU 2
  let A : Set X := U \ B₀; let C : Set X := Uᶜ \ B₀
  have hA : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hAe ↦ hU_bdd <| hB₀.subset fun x hxU ↦
    by_contra fun hxB₀ ↦ Set.eq_empty_iff_forall_notMem.mp hAe x ⟨hxU, hxB₀⟩
  have hC : C.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hCe ↦ hUc_bdd <| hB₀.subset
    fun x hxUc ↦ by_contra fun hxB₀ ↦ Set.eq_empty_iff_forall_notMem.mp hCe x ⟨hxUc, hxB₀⟩
  let gFun : X → ℝ := fun x ↦ Metric.infDist x C / (Metric.infDist x A + Metric.infDist x C)
  have hden : ∀ x : X, 2 ≤ Metric.infDist x A + Metric.infDist x C :=
    infDist_add_infDist_ge_of_sep hA hC hsep₀
  have hg_cont : Continuous gFun := (Metric.continuous_infDist_pt C).div
    ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt C))
    fun x ↦ (by linarith [hden x] : Metric.infDist x A + Metric.infDist x C ≠ 0)
  have hg_01 : ∀ x : X, gFun x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨div_nonneg Metric.infDist_nonneg (by linarith [hden x]),
      div_le_one_of_le₀ (le_add_of_nonneg_left Metric.infDist_nonneg) (by linarith [hden x])⟩
  let gBdd : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gFun hg_cont 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hg_01 x).1], (hg_01 x).2⟩
  have hg_A : ∀ x ∈ A, gBdd x = 1 := fun x hx ↦ by
    change Metric.infDist x C / (Metric.infDist x A + Metric.infDist x C) = 1
    have hinfC : 0 < Metric.infDist x C := by linarith [hden x, Metric.infDist_zero_of_mem hx]
    rw [Metric.infDist_zero_of_mem hx, zero_add, div_self hinfC.ne']
  have hg_C : ∀ x ∈ C, gBdd x = 0 := fun x hx ↦ by
    change Metric.infDist x C / (Metric.infDist x A + Metric.infDist x C) = 0
    rw [Metric.infDist_zero_of_mem hx, zero_div]
  have hg_h : @IsHigsonFunction X ℝ _ (ofPseudoMetricSpace X) _ gBdd := by
    let _ := ofPseudoMetricSpace X
    rw [isHigsonFunction_iff, hasVanishingVariation_iff_notMem_and]
    intro E hE ε hε; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hER⟩
    obtain ⟨B₁, hB₁, hsep₁⟩ := hU R
    refine ⟨B₀ ∪ B₁, isBounded_ofPseudoMetricSpace_iff.mpr (hB₀.union hB₁),
      fun x y hxy ⟨hx, hy⟩ ↦ ?_⟩
    have hxy_le : dist x y ≤ R := hER (x, y) hxy
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simpa [hg_A x ⟨hxU, fun h ↦ hx (.inl h)⟩, hg_A y ⟨hyU, fun h ↦ hy (.inl h)⟩] using hε
    · exact absurd (hsep₁ x ⟨hxU, fun h ↦ hx (.inr h)⟩ y ⟨hyU, fun h ↦ hy (.inr h)⟩)
        (not_lt_of_ge hxy_le)
    · exact absurd (hsep₁ y ⟨hyU, fun h ↦ hy (.inr h)⟩ x ⟨hxU, fun h ↦ hx (.inr h)⟩)
        (not_lt_of_ge (dist_comm x y ▸ hxy_le))
    · simpa [hg_C x ⟨hxU, fun h ↦ hx (.inl h)⟩, hg_C y ⟨hyU, fun h ↦ hy (.inl h)⟩] using hε
  exact ⟨⟨gBdd, hg_h⟩, B₀, hB₀, hg_01, hg_A, hg_C⟩

/-- Every coarsely clopen subset `U ⊆ X` of a pseudometric space admits a complex Higson function
taking real values in `[0, 1]`, equal to `1` on `U \ B` and `0` on `Uᶜ \ B` for a bounded
`B ⊆ X`. -/
theorem exists_higson_one_zero_of_isCoarselyClopen
    {X : Type*} [PseudoMetricSpace X] {U : Set X} (hU : Metric.IsCoarselyClopen U) :
    ∃ (f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)) (B : Set X),
      Bornology.IsBounded B ∧
      (∀ x : X, ((f : X →ᵇ ℂ) x).re ∈ Set.Icc (0 : ℝ) 1 ∧ ((f : X →ᵇ ℂ) x).im = 0) ∧
      (∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1) ∧
      (∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0) := by
  obtain ⟨f₀, B, hB, hf01, hf1, hf0⟩ := exists_higson_one_zero_real_of_isCoarselyClopen hU
  let fBdd : X →ᵇ ℂ := Complex.ofRealCLM.compLeftContinuousBounded X (f₀ : X →ᵇ ℝ)
  have hf_h : @IsHigsonFunction X ℂ _ (ofPseudoMetricSpace X) _ fBdd :=
    @LipschitzWith.hasVanishingVariation_comp X ℝ ℂ (ofPseudoMetricSpace X) _ _ _ _
      Complex.isometry_ofReal.lipschitzWith _ f₀.2
  exact ⟨⟨fBdd, hf_h⟩, B, hB, fun x ↦ by simp [fBdd, hf01 x],
    fun x hx ↦ by simp [fBdd, hf1 x hx], fun x hx ↦ by simp [fBdd, hf0 x hx]⟩

/-- On a proper metric space `X`, every clopen subset `W` of `higsonCorona X` arises from a
coarsely clopen subset `U ⊆ X` and a Higson function taking real values in `[0, 1]` equal to `1`
on `U \ B` and `W`, and `0` on `Uᶜ \ B` and `Wᶜ`. -/
theorem exists_isCoarselyClopen_of_isClopen_higsonCorona
    {X : Type*} [MetricSpace X] [ProperSpace X]
    {W : Set ↥(@higsonCorona X _ (ofPseudoMetricSpace X))} (hW : IsClopen W) :
    ∃ (U : Set X) (f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)) (B : Set X),
      Metric.IsCoarselyClopen U ∧ Bornology.IsBounded B ∧
      (∀ x : X, ((f : X →ᵇ ℂ) x).re ∈ Set.Icc (0 : ℝ) 1 ∧ ((f : X →ᵇ ℂ) x).im = 0) ∧
      (∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1) ∧
      (∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0) ∧
      (∀ χ ∈ W, (@higsonExtension X _ (ofPseudoMetricSpace X) f) χ.1 = 1) ∧
      (∀ χ ∉ W, (@higsonExtension X _ (ofPseudoMetricSpace X) f) χ.1 = 0) := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  have hEmb := (isClosed_higsonCorona (X := X)).isClosedEmbedding_subtypeVal
  obtain ⟨g₀, hg₀_zero, hg₀_one, -⟩ := exists_continuous_zero_one_of_isClosed
    (hEmb.isClosedMap _ hW.compl.isClosed) (hEmb.isClosedMap _ hW.isClosed)
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_left)
  let g₁ : C(HigsonCompactification X, ℝ) := ⟨(fun t ↦ min 1 (max 0 (3 * t - 1))) ∘ g₀,
    (continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
      continuous_const))).comp g₀.continuous⟩
  have hg₁_01 (ξ) : g₁ ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let O₁ := g₀ ⁻¹' Set.Ioi ((2 : ℝ) / 3); let O₀ := g₀ ⁻¹' Set.Iio ((1 : ℝ) / 3)
  have hg₁_O₁ : ∀ ξ ∈ O₁, g₁ ξ = 1 := fun ξ (hξ : (2 : ℝ) / 3 < g₀ ξ) ↦ by
    change min 1 (max 0 (3 * g₀ ξ - 1)) = 1
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hg₁_O₀ : ∀ ξ ∈ O₀, g₁ ξ = 0 := fun ξ (hξ : g₀ ξ < (1 : ℝ) / 3) ↦ by
    change min 1 (max 0 (3 * g₀ ξ - 1)) = 0; rw [max_eq_left (by linarith)]; norm_num
  let Z := (O₁ ∪ O₀)ᶜ
  have hZ_sub : Z ⊆ Set.range (higsonUnit (X := X)) := fun ξ hξZ ↦ by_contra fun hξ_corona ↦ by
    have hξC := mem_higsonCorona_iff.mpr hξ_corona
    by_cases hmem : (⟨ξ, hξC⟩ : ↥(higsonCorona X)) ∈ W
    · exact hξZ (.inl <| by change 2 / 3 < g₀ ξ; rw [hg₀_one ⟨⟨ξ, hξC⟩, hmem, rfl⟩]; norm_num)
    · exact hξZ (.inr <| by change g₀ ξ < 1 / 3; rw [hg₀_zero ⟨⟨ξ, hξC⟩, hmem, rfl⟩]; norm_num)
  let B := higsonUnit (X := X) ⁻¹' Z
  have hB_bdd : Bornology.IsBounded B := (by
    rw [isInducing_higsonUnit.isCompact_iff, Set.image_preimage_eq_of_subset hZ_sub]
    exact ((isOpen_Ioi.preimage g₀.continuous).union
      (isOpen_Iio.preimage g₀.continuous)).isClosed_compl.isCompact : IsCompact B).isBounded
  let U := higsonUnit (X := X) ⁻¹' O₁
  let g₁C : C(HigsonCompactification X, ℂ) :=
    ⟨fun ξ ↦ (g₁ ξ : ℂ), Complex.continuous_ofReal.comp g₁.continuous⟩
  let fBdd : X →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ g₁C (higsonUnit x)) (g₁C.continuous.comp continuous_higsonUnit) 1 fun x ↦ by
    change ‖(g₁ (higsonUnit x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg₁_01 _).1]; exact (hg₁_01 _).2
  let f : higsonStarSubalgebra X :=
    ⟨fBdd, isHigsonFunction_iff_exists_continuous_extension.mpr ⟨g₁C, fun _ ↦ rfl⟩⟩
  have hf_ext : higsonExtension f = g₁C :=
    (eq_higsonExtension_of_comp_higsonUnit (f := f) (g := g₁C) fun _ ↦ rfl).symm
  have hf_U : ∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1 := fun x hx ↦ by
    change (g₁ (higsonUnit x) : ℂ) = 1; rw [hg₁_O₁ _ hx.1, Complex.ofReal_one]
  have hf_Uc : ∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0 := fun x hx ↦ by
    change (g₁ (higsonUnit x) : ℂ) = 0
    exact (hg₁_O₀ _ ((by_contra fun h ↦ hx.2 h : higsonUnit x ∈ O₁ ∪ O₀).resolve_left hx.1)) ▸
      Complex.ofReal_zero
  have hU_clopen : Metric.IsCoarselyClopen U := fun r ↦ by
    have hE : @IsControlled X (ofPseudoMetricSpace X) {p : X × X | dist p.1 p.2 ≤ max r 0} :=
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨max r 0, le_max_right _ _, fun _ hp ↦ hp⟩
    obtain ⟨K, hK, hfK⟩ := hasVanishingVariation_iff_notMem_and.mp f.2 hE (1 / 2) (by norm_num)
    refine ⟨B ∪ K, hB_bdd.union (isBounded_ofPseudoMetricSpace_iff.mp hK), fun x hx y hy ↦ ?_⟩
    by_contra hle
    have hdist : dist ((f : X →ᵇ ℂ) x) ((f : X →ᵇ ℂ) y) < 1 / 2 := hfK
      ((not_lt.mp hle).trans (le_max_left r 0)) ⟨fun h ↦ hx.2 (.inr h), fun h ↦ hy.2 (.inr h)⟩
    rw [hf_U x ⟨hx.1, fun h ↦ hx.2 (.inl h)⟩, hf_Uc y ⟨hy.1, fun h ↦ hy.2 (.inl h)⟩] at hdist
    norm_num at hdist
  refine ⟨U, f, B, hU_clopen, hB_bdd, fun x ↦ by
    change (g₁ (higsonUnit x) : ℂ).re ∈ Set.Icc (0 : ℝ) 1 ∧ (g₁ (higsonUnit x) : ℂ).im = 0
    simp [hg₁_01 _], hf_U, hf_Uc, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · rw [hf_ext]; change (g₁ χ.1 : ℂ) = 1
    rw [hg₁_O₁ χ.1 (by change (2 : ℝ) / 3 < g₀ χ.1; rw [hg₀_one ⟨χ, hχ, rfl⟩]; norm_num),
      Complex.ofReal_one]
  · rw [hf_ext]; change (g₁ χ.1 : ℂ) = 0
    rw [hg₁_O₀ χ.1 (by change g₀ χ.1 < (1 : ℝ) / 3; rw [hg₀_zero ⟨χ, hχ, rfl⟩]; norm_num),
      Complex.ofReal_zero]

private lemma vanishesAtCoarseInfinity_sub_of_one_zero {X : Type*} [PseudoMetricSpace X]
    {U B₁ B₂ : Set X} (hB₁ : Bornology.IsBounded B₁) (hB₂ : Bornology.IsBounded B₂)
    {f₁ f₂ : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)}
    (hf₁_1 : ∀ x ∈ U \ B₁, (f₁ : X →ᵇ ℂ) x = 1) (hf₁_0 : ∀ x ∈ Uᶜ \ B₁, (f₁ : X →ᵇ ℂ) x = 0)
    (hf₂_1 : ∀ x ∈ U \ B₂, (f₂ : X →ᵇ ℂ) x = 1) (hf₂_0 : ∀ x ∈ Uᶜ \ B₂, (f₂ : X →ᵇ ℂ) x = 0) :
    f₁ - f₂ ∈ @higsonStarVanishingIdeal X _ (ofPseudoMetricSpace X) := by
  let _ := ofPseudoMetricSpace X
  rw [mem_higsonStarVanishingIdeal_iff, vanishesAtCoarseInfinity_iff_forall_pos]; intro ε hε
  refine ⟨B₁ ∪ B₂, isBounded_ofPseudoMetricSpace_iff.mpr (hB₁.union hB₂), fun x hx ↦ ?_⟩
  change ‖(f₁ : X →ᵇ ℂ) x - (f₂ : X →ᵇ ℂ) x‖ < ε
  by_cases hxU : x ∈ U
  · simpa [hf₁_1 x ⟨hxU, fun h ↦ hx (.inl h)⟩, hf₂_1 x ⟨hxU, fun h ↦ hx (.inr h)⟩] using hε
  · simpa [hf₁_0 x ⟨hxU, fun h ↦ hx (.inl h)⟩, hf₂_0 x ⟨hxU, fun h ↦ hx (.inr h)⟩] using hε

private lemma higsonExtension_eq_zero_or_one_on_corona {X : Type*} [MetricSpace X] [ProperSpace X]
    {U B : Set X} (hB : Bornology.IsBounded B)
    {f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)}
    (hf_1 : ∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1) (hf_0 : ∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0)
    {χ : @HigsonCompactification X _ (ofPseudoMetricSpace X)}
    (hχ : χ ∈ @higsonCorona X _ (ofPseudoMetricSpace X)) :
    @higsonExtension X _ (ofPseudoMetricSpace X) f χ = 0 ∨
      @higsonExtension X _ (ofPseudoMetricSpace X) f χ = 1 := by
  let _ := ofPseudoMetricSpace X
  have hidem : f * f - f ∈ higsonStarVanishingIdeal X := by
    rw [mem_higsonStarVanishingIdeal_iff, vanishesAtCoarseInfinity_iff_forall_pos]; intro ε hε
    refine ⟨B, isBounded_ofPseudoMetricSpace_iff.mpr hB, fun x hx ↦ ?_⟩
    change ‖(f : X →ᵇ ℂ) x * (f : X →ᵇ ℂ) x - (f : X →ᵇ ℂ) x‖ < ε
    by_cases hxU : x ∈ U
    · rw [hf_1 x ⟨hxU, hx⟩]; norm_num; exact hε
    · rw [hf_0 x ⟨hxU, hx⟩]; norm_num; exact hε
  have h0 := @higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal X _
    (ofPseudoMetricSpace X) (isProperCoarseSpace_ofPseudoMetricSpace X) (f * f - f) hidem χ hχ
  rw [higsonExtension_apply, map_sub, map_mul] at h0
  rcases mul_eq_zero.mp (by linear_combination h0 : χ f * (χ f - 1) = 0) with hz | ho
  · exact .inl hz
  · exact .inr (sub_eq_zero.mp ho)

private lemma isClopen_higsonExtension_eq_one {X : Type*} [MetricSpace X] [ProperSpace X]
    {U B : Set X} (hB : Bornology.IsBounded B)
    {f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)}
    (hf_1 : ∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1) (hf_0 : ∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0) :
    IsClopen {χ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X)) |
      @higsonExtension X _ (ofPseudoMetricSpace X) f χ.1 = 1} := by
  let _ := ofPseudoMetricSpace X
  have hcont : Continuous fun χ : ↥(higsonCorona X) ↦ higsonExtension f χ.1 :=
    (higsonExtension f).continuous.comp continuous_subtype_val
  refine ⟨isClosed_singleton.preimage hcont, ?_⟩
  rw [← isClosed_compl_iff, show ({χ : ↥(higsonCorona X) | higsonExtension f χ.1 = 1})ᶜ =
    {χ : ↥(higsonCorona X) | higsonExtension f χ.1 = 0} by
      ext χ; rcases higsonExtension_eq_zero_or_one_on_corona hB hf_1 hf_0 χ.2 with h | h <;>
        · rw [higsonExtension_apply] at h; simp [h]]
  exact isClosed_singleton.preimage hcont

/-- The canonical clopen subset of `higsonCorona X` associated to a coarsely clopen subset
`U ⊆ X` on a proper metric space `X`. -/
def higsonCoronaClopen {X : Type*} [MetricSpace X] [ProperSpace X]
    {U : Set X} (hU : Metric.IsCoarselyClopen U) :
    TopologicalSpace.Clopens ↥(@higsonCorona X _ (ofPseudoMetricSpace X)) :=
  let h := exists_higson_one_zero_of_isCoarselyClopen hU
  ⟨{χ | @higsonExtension X _ (ofPseudoMetricSpace X) (Classical.choose h) χ.1 = 1},
    isClopen_higsonExtension_eq_one (Classical.choose_spec (Classical.choose_spec h)).1
      (Classical.choose_spec (Classical.choose_spec h)).2.2.1
      (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩

/-- Membership in `higsonCoronaClopen hU` is determined by any Higson smoothing `(f, B)` of
`U`. -/
theorem mem_higsonCoronaClopen_iff_of_eqOn {X : Type*} [MetricSpace X] [ProperSpace X]
    {U : Set X} (hU : Metric.IsCoarselyClopen U)
    {f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)} {B : Set X}
    (hB : Bornology.IsBounded B) (hf₁ : ∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1)
    (hf₀ : ∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0)
    {χ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X))} :
    χ ∈ higsonCoronaClopen hU ↔
      @higsonExtension X _ (ofPseudoMetricSpace X) f χ.1 = 1 := by
  let _ := ofPseudoMetricSpace X
  let h := exists_higson_one_zero_of_isCoarselyClopen hU
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hzero := @higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal X _
    (ofPseudoMetricSpace X) (isProperCoarseSpace_ofPseudoMetricSpace X) (Classical.choose h - f)
    (vanishesAtCoarseInfinity_sub_of_one_zero hspec.1 hB hspec.2.2.1 hspec.2.2.2 hf₁ hf₀) χ.1 χ.2
  rw [higsonExtension_apply, map_sub, sub_eq_zero] at hzero
  change higsonExtension (Classical.choose h) χ.1 = 1 ↔ higsonExtension f χ.1 = 1
  rw [higsonExtension_apply, higsonExtension_apply, hzero]

/-- Definitional characterization of `higsonCoronaClopen`. -/
theorem higsonCoronaClopen_def {X : Type*} [MetricSpace X] [ProperSpace X]
    {U : Set X} (hU : Metric.IsCoarselyClopen U) :
    (higsonCoronaClopen hU : Set ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) =
      {χ | ∃ (f : @higsonStarSubalgebra X _ (ofPseudoMetricSpace X)) (B : Set X),
        Bornology.IsBounded B ∧ (∀ x ∈ U \ B, (f : X →ᵇ ℂ) x = 1) ∧
          (∀ x ∈ Uᶜ \ B, (f : X →ᵇ ℂ) x = 0) ∧
          @higsonExtension X _ (ofPseudoMetricSpace X) f χ.1 = 1} := by
  ext χ; refine ⟨fun hχ ↦ ?_, fun ⟨f, B, hB, hf₁, hf₀, hfx⟩ ↦
    (mem_higsonCoronaClopen_iff_of_eqOn hU hB hf₁ hf₀).mpr hfx⟩
  obtain ⟨f, B, hB, -, hf₁, hf₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hU
  exact ⟨f, B, hB, hf₁, hf₀, (mem_higsonCoronaClopen_iff_of_eqOn hU hB hf₁ hf₀).mp hχ⟩

@[simp, grind =]
theorem higsonCoronaClopen_compl {X : Type*} [MetricSpace X] [ProperSpace X]
    {U : Set X} (hU : Metric.IsCoarselyClopen U) :
    higsonCoronaClopen hU.compl = (higsonCoronaClopen hU)ᶜ := by
  let _ := ofPseudoMetricSpace X
  obtain ⟨f, B, hB, -, hf₁, hf₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hU
  ext χ; simp only [SetLike.mem_coe]
  rw [mem_higsonCoronaClopen_iff_of_eqOn hU.compl hB (f := 1 - f)
    (fun x hx ↦ by change 1 - (f : X →ᵇ ℂ) x = 1; rw [hf₀ x hx, sub_zero])
    (fun x hx ↦ by
      change 1 - (f : X →ᵇ ℂ) x = 0; rw [compl_compl] at hx; rw [hf₁ x hx, sub_self])]
  change higsonExtension (1 - f) χ.1 = 1 ↔ χ ∉ higsonCoronaClopen hU
  rw [mem_higsonCoronaClopen_iff_of_eqOn hU hB hf₁ hf₀, higsonExtension_apply, map_sub,
    map_one, higsonExtension_apply]
  rcases higsonExtension_eq_zero_or_one_on_corona hB hf₁ hf₀ χ.2 with h | h <;>
    · change χ.1 f = _ at h; simp [h]

@[simp]
theorem higsonCoronaClopen_empty {X : Type*} [MetricSpace X] [ProperSpace X] :
    higsonCoronaClopen (Metric.isCoarselyClopen_empty (X := X)) = ⊥ := by
  ext χ; simp only [SetLike.mem_coe]
  rw [mem_higsonCoronaClopen_iff_of_eqOn Metric.isCoarselyClopen_empty Bornology.isBounded_empty
    (f := 0) (fun _ hx ↦ False.elim hx.1) (fun _ _ ↦ rfl),
    @higsonExtension_apply X _ (ofPseudoMetricSpace X), map_zero]
  exact ⟨zero_ne_one, False.elim⟩

@[simp]
theorem higsonCoronaClopen_univ {X : Type*} [MetricSpace X] [ProperSpace X] :
    higsonCoronaClopen (Metric.isCoarselyClopen_univ (X := X)) = ⊤ := by
  ext χ; simp only [SetLike.mem_coe]
  rw [mem_higsonCoronaClopen_iff_of_eqOn Metric.isCoarselyClopen_univ Bornology.isBounded_empty
    (f := 1) (fun _ _ ↦ rfl) (fun _ hx ↦ False.elim (hx.1 (Set.mem_univ _))),
    @higsonExtension_apply X _ (ofPseudoMetricSpace X), map_one]
  exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩

@[simp, grind =]
theorem higsonCoronaClopen_inter {X : Type*} [MetricSpace X] [ProperSpace X]
    {U V : Set X} (hU : Metric.IsCoarselyClopen U) (hV : Metric.IsCoarselyClopen V) :
    higsonCoronaClopen (hU.inter hV) = higsonCoronaClopen hU ⊓ higsonCoronaClopen hV := by
  let _ := ofPseudoMetricSpace X
  obtain ⟨fU, BU, hBU, -, hfU₁, hfU₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hU
  obtain ⟨fV, BV, hBV, -, hfV₁, hfV₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hV
  have hf1 : ∀ x ∈ (U ∩ V) \ (BU ∪ BV),
      ((fU * fV : higsonStarSubalgebra X) : X →ᵇ ℂ) x = 1 := fun x hx ↦ by
    change (fU : X →ᵇ ℂ) x * (fV : X →ᵇ ℂ) x = 1
    rw [hfU₁ x ⟨hx.1.1, fun h ↦ hx.2 (.inl h)⟩, hfV₁ x ⟨hx.1.2, fun h ↦ hx.2 (.inr h)⟩, mul_one]
  have hf0 : ∀ x ∈ (U ∩ V)ᶜ \ (BU ∪ BV),
      ((fU * fV : higsonStarSubalgebra X) : X →ᵇ ℂ) x = 0 := fun x hx ↦ by
    change (fU : X →ᵇ ℂ) x * (fV : X →ᵇ ℂ) x = 0
    rcases not_and_or.mp hx.1 with hxU | hxV
    · rw [hfU₀ x ⟨hxU, fun h ↦ hx.2 (.inl h)⟩, zero_mul]
    · rw [hfV₀ x ⟨hxV, fun h ↦ hx.2 (.inr h)⟩, mul_zero]
  ext χ; simp only [SetLike.mem_coe]
  rw [mem_higsonCoronaClopen_iff_of_eqOn (hU.inter hV) (hBU.union hBV) hf1 hf0]
  change higsonExtension (fU * fV) χ.1 = 1 ↔
    χ ∈ higsonCoronaClopen hU ∧ χ ∈ higsonCoronaClopen hV
  rw [mem_higsonCoronaClopen_iff_of_eqOn hU hBU hfU₁ hfU₀,
    mem_higsonCoronaClopen_iff_of_eqOn hV hBV hfV₁ hfV₀,
    higsonExtension_apply, higsonExtension_apply, higsonExtension_apply, map_mul]
  rcases higsonExtension_eq_zero_or_one_on_corona hBU hfU₁ hfU₀ χ.2 with hU' | hU' <;>
    rcases higsonExtension_eq_zero_or_one_on_corona hBV hfV₁ hfV₀ χ.2 with hV' | hV' <;>
    · change χ.1 fU = _ at hU'; change χ.1 fV = _ at hV'; simp [hU', hV']

@[simp, grind =]
theorem higsonCoronaClopen_union {X : Type*} [MetricSpace X] [ProperSpace X]
    {U V : Set X} (hU : Metric.IsCoarselyClopen U) (hV : Metric.IsCoarselyClopen V) :
    higsonCoronaClopen (hU.union hV) = higsonCoronaClopen hU ⊔ higsonCoronaClopen hV := by
  apply compl_injective
  rw [compl_sup, ← higsonCoronaClopen_compl, ← higsonCoronaClopen_compl,
    ← higsonCoronaClopen_compl, ← higsonCoronaClopen_inter hU.compl hV.compl]
  congr 1; exact compl_union U V

/-- **Surjectivity of corona clopen duality**: on a proper metric space `X`, every clopen subset
of `higsonCorona X` equals `higsonCoronaClopen hU` for some coarsely clopen `U ⊆ X`. -/
theorem surjective_higsonCoronaClopen {X : Type*} [MetricSpace X] [ProperSpace X]
    (W : TopologicalSpace.Clopens ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) :
    ∃ (U : Set X) (hU : Metric.IsCoarselyClopen U), higsonCoronaClopen hU = W := by
  obtain ⟨U, _, B, hU, hB, -, hf₁, hf₀, hW₁, hW₀⟩ :=
    exists_isCoarselyClopen_of_isClopen_higsonCorona W.isClopen
  refine ⟨U, hU, ?_⟩; ext χ; simp only [SetLike.mem_coe]
  rw [mem_higsonCoronaClopen_iff_of_eqOn hU hB hf₁ hf₀]
  exact ⟨fun h1 ↦ by_contra fun hnot ↦ one_ne_zero (h1.symm.trans (hW₀ χ hnot)), hW₁ χ⟩

/-- **Kernel characterization of corona clopen duality**: two coarsely clopen sets induce the same
clopen subset of `higsonCorona X` if and only if their symmetric difference is bounded. -/
theorem higsonCoronaClopen_eq_iff_isBounded_symmDiff {X : Type*} [MetricSpace X] [ProperSpace X]
    {U V : Set X} (hU : Metric.IsCoarselyClopen U) (hV : Metric.IsCoarselyClopen V) :
    higsonCoronaClopen hU = higsonCoronaClopen hV ↔ Bornology.IsBounded (U ∆ V) := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  constructor
  · intro heq
    obtain ⟨fU, BU, hBU, -, hfU₁, hfU₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hU
    obtain ⟨fV, BV, hBV, -, hfV₁, hfV₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hV
    have hdiff_zero : Set.EqOn (higsonExtension (fU - fV)) 0 (higsonCorona X) := fun χ hχ ↦ by
      have hχ' : (⟨χ, hχ⟩ : ↥(higsonCorona X)) ∈ higsonCoronaClopen hU ↔
          (⟨χ, hχ⟩ : ↥(higsonCorona X)) ∈ higsonCoronaClopen hV := heq ▸ Iff.rfl
      rw [mem_higsonCoronaClopen_iff_of_eqOn hU hBU hfU₁ hfU₀,
        mem_higsonCoronaClopen_iff_of_eqOn hV hBV hfV₁ hfV₀] at hχ'
      change χ (fU - fV) = 0; rw [map_sub, sub_eq_zero]
      rcases higsonExtension_eq_zero_or_one_on_corona hBU hfU₁ hfU₀ hχ with hU0 | hU1 <;>
        rcases higsonExtension_eq_zero_or_one_on_corona hBV hfV₁ hfV₀ hχ with hV0 | hV1
      · exact hU0.trans hV0.symm
      · exact (zero_ne_one (hU0.symm.trans (hχ'.mpr hV1))).elim
      · exact (zero_ne_one (hV0.symm.trans (hχ'.mp hU1))).elim
      · exact hU1.trans hV1.symm
    obtain ⟨K, hK, hfK⟩ := vanishesAtCoarseInfinity_iff_forall_pos.mp
      (mem_higsonStarVanishingIdeal_iff.mp
        (mem_higsonStarVanishingIdeal_iff_eqOn_higsonCorona_zero.mpr hdiff_zero))
      (1 / 2) (by norm_num)
    refine ((hBU.union hBV).union (isBounded_ofPseudoMetricSpace_iff.mp hK)).subset fun x hx ↦
      by_contra fun hnot ↦ ?_
    have hlt : ‖(fU : X →ᵇ ℂ) x - (fV : X →ᵇ ℂ) x‖ < 1 / 2 := hfK x fun h ↦ hnot (.inr h)
    rcases hx with ⟨hxU, hxV⟩ | ⟨hxV, hxU⟩
    · rw [hfU₁ x ⟨hxU, fun h ↦ hnot (.inl (.inl h))⟩, hfV₀ x ⟨hxV, fun h ↦ hnot (.inl (.inr h))⟩,
        sub_zero, norm_one] at hlt; linarith
    · rw [hfU₀ x ⟨hxU, fun h ↦ hnot (.inl (.inl h))⟩, hfV₁ x ⟨hxV, fun h ↦ hnot (.inl (.inr h))⟩,
        zero_sub, norm_neg, norm_one] at hlt; linarith
  · intro hUV
    obtain ⟨fU, BU, hBU, -, hfU₁, hfU₀⟩ := exists_higson_one_zero_of_isCoarselyClopen hU
    have hfV₁ : ∀ x ∈ V \ (BU ∪ U ∆ V), (fU : X →ᵇ ℂ) x = 1 := fun x hx ↦
      hfU₁ x ⟨by_contra fun hxU ↦ hx.2 (.inr (.inr ⟨hx.1, hxU⟩)), fun h ↦ hx.2 (.inl h)⟩
    have hfV₀ : ∀ x ∈ Vᶜ \ (BU ∪ U ∆ V), (fU : X →ᵇ ℂ) x = 0 := fun x hx ↦
      hfU₀ x ⟨fun hxU ↦ hx.2 (.inr (.inl ⟨hxU, hx.1⟩)), fun h ↦ hx.2 (.inl h)⟩
    ext χ; simp only [SetLike.mem_coe]
    rw [mem_higsonCoronaClopen_iff_of_eqOn hU hBU hfU₁ hfU₀,
      mem_higsonCoronaClopen_iff_of_eqOn hV (hBU.union hUV) hfV₁ hfV₀]

/-- **Clopen separation of connected components**: on a proper metric space `X`, two corona points
lie in the same connected component of `higsonCorona X` if and only if they belong to the same
clopen sets `higsonCoronaClopen hU` for all coarsely clopen `U ⊆ X`. -/
theorem connectedComponent_higsonCorona_eq_iff_forall_isCoarselyClopen
    {X : Type*} [MetricSpace X] [ProperSpace X]
    {χ₁ χ₂ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X))} :
    connectedComponent χ₁ = connectedComponent χ₂ ↔
      ∀ (U : Set X) (hU : Metric.IsCoarselyClopen U),
        (χ₁ ∈ higsonCoronaClopen hU ↔ χ₂ ∈ higsonCoronaClopen hU) := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  have : CompactSpace ↥(higsonCorona X) := isCompact_iff_compactSpace.mp isCompact_higsonCorona
  constructor
  · intro heq U hU; have hc := (higsonCoronaClopen hU).isClopen
    exact ⟨fun h1 ↦ hc.connectedComponent_subset h1 (heq ▸ mem_connectedComponent),
      fun h2 ↦ hc.connectedComponent_subset h2 (heq.symm ▸ mem_connectedComponent)⟩
  · intro hall; refine (connectedComponent_eq_iff_mem.mpr ?_).symm
    rw [connectedComponent_eq_iInter_isClopen χ₁, Set.mem_iInter]
    rintro ⟨s, hs_clopen, hχ₁s⟩
    obtain ⟨U, hU, hUW⟩ := surjective_higsonCoronaClopen ⟨s, hs_clopen⟩
    have hUW' : (higsonCoronaClopen hU : Set _) = s := congrArg SetLike.coe hUW
    exact hUW' ▸ ((hall U hU).mp (show χ₁ ∈ (higsonCoronaClopen hU : Set _) from
      hUW'.symm ▸ hχ₁s) : χ₂ ∈ (higsonCoronaClopen hU : Set _))

end CoronaClopenDuality

/-! ### Connected components of the Higson corona on proper geodesic metric spaces -/

section GeodesicEnds

private lemma locallyPathConnectedSpace_of_isGeodesicSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] : LocallyPathConnectedSpace X := by
  refine LocallyPathConnectedSpace.of_bases (p := fun _ r ↦ 0 < r)
    (s := fun x r ↦ Metric.ball x r) (fun _ ↦ Metric.nhds_basis_ball) fun x r hr ↦
      ⟨x, Metric.mem_ball_self hr, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  refine JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target fun _ ⟨t, ht, htx⟩ ↦ ?_
  rw [← htx, Metric.mem_ball, dist_comm, hγ.dist_source_apply ht]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt (by simpa [dist_comm] using hy)

private lemma geodesic_mem_of_isClopen_compl {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {K U : Set X} (hU : IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U))
    {x₀ : X} {R D : ℝ} (hKR : K ⊆ Metric.closedBall x₀ R)
    {x y : X} (hxU : x ∈ U) (hxB : x ∉ Metric.closedBall x₀ (max R 0 + max D 0))
    (hxy : dist x y ≤ D) : y ∈ U := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hγ_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ K := fun t ht hmemK ↦ by
    have hK_le := Metric.mem_closedBall.mp (hKR hmemK)
    have hx_gt := not_le.mp fun h ↦ hxB (Metric.mem_closedBall.mpr h)
    have hxt : dist x (γ t) ≤ max D 0 :=
      (hγ.dist_source_apply ht).symm ▸ (mul_le_of_le_one_left dist_nonneg ht.2).trans
        (hxy.trans (le_max_left D 0))
    linarith [dist_triangle x (γ t) x₀, le_max_left R 0]
  let γK : Set.Icc (0 : ℝ) 1 → ↥Kᶜ := fun t ↦ ⟨γ t.1, hγ_sub t.1 t.2⟩
  have hconn : IsPreconnected (Set.range γK) := by
    simpa using isPreconnected_univ.image γK
      (hγ.continuousOn.domRestrict.subtype_mk _).continuousOn
  have hsub := (hconn.subset_connectedComponent ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩).trans
    (hU.connectedComponent_subset (by simpa [γK, hγ.source] using hxU))
  simpa [γK, hγ.target] using hsub ⟨⟨1, zero_le_one, le_rfl⟩, rfl⟩

/-- On a geodesic metric space `X`, every end-component set `e.componentSet hK` outside a
compact set `K ⊆ X` is coarsely clopen. -/
theorem isCoarselyClopen_componentSet {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (e : TauCeti.EndComponents X) {K : Set X} (hK : IsCompact K) :
    Metric.IsCoarselyClopen (e.componentSet hK) := fun r ↦ by
  obtain ⟨x₀, _⟩ := e.componentSet_nonempty hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hK.isBounded
  let _ : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isGeodesicSpace
  refine ⟨Metric.closedBall x₀ (max R 0 + max r 0), Metric.isBounded_closedBall,
    fun x hx y hy ↦ by_contra fun hle ↦ hy.1 (geodesic_mem_of_isClopen_compl
      (e.isClopen_preimage_componentSet hK) hKR hx.1 hx.2 (not_lt.mp hle))⟩

private lemma freudenthal_comp_isHigsonFunction {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X]
    (g : C(FreudenthalEndSpace X, ℂ)) :
    @IsHigsonFunction X ℂ _ (ofPseudoMetricSpace X) _
      ((BoundedContinuousFunction.mkOfCompact g).compContinuous
        ⟨FreudenthalEndSpace.inl, FreudenthalEndSpace.continuous_inl⟩) := by
  let _ := ofPseudoMetricSpace X
  rw [isHigsonFunction_iff, hasVanishingVariation_iff_notMem_and]
  intro E hE ε hε; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hER⟩
  have hnb : ∀ e : TauCeti.EndComponents X,
      ∃ (K : Set X) (hK : IsCompact K) (U : Set X),
        IsOpen U ∧ Disjoint U K ∧ IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) ∧
          e.componentSet hK ⊆ U ∧
          FreudenthalEndSpace.basicNhds hK U ⊆ g ⁻¹' Metric.ball (g (.inr e)) (ε / 2) := fun e ↦
    (FreudenthalEndSpace.isOpen_iff.mp (Metric.isOpen_ball.preimage g.continuous)).2 e
      (by simpa using half_pos hε)
  choose K hK U hU_open hU_disj hU_clopen hU_comp hU_sub using hnb
  obtain ⟨s, hs⟩ := FreudenthalEndSpace.isClosed_range_inr.isCompact.elim_finite_subcover
    (fun e ↦ FreudenthalEndSpace.basicNhds (hK e) (U e))
    (fun e ↦ FreudenthalEndSpace.isOpen_basicNhds (hK e) (hU_open e) (hU_disj e) (hU_clopen e))
    fun _ ⟨e, he⟩ ↦
      he ▸ Set.mem_iUnion.mpr ⟨e, FreudenthalEndSpace.inr_mem_basicNhds_iff.mpr (hU_comp e)⟩
  let V : Set (FreudenthalEndSpace X) := ⋃ i ∈ s, FreudenthalEndSpace.basicNhds (hK i) (U i)
  have hV_open : IsOpen V := isOpen_biUnion fun i _ ↦
    FreudenthalEndSpace.isOpen_basicNhds (hK i) (hU_open i) (hU_disj i) (hU_clopen i)
  have hVc_sub : Vᶜ ⊆ Set.range (FreudenthalEndSpace.inl : X → FreudenthalEndSpace X) :=
    fun _ hz ↦ by_contra fun hnot ↦ hz (hs (FreudenthalEndSpace.compl_range_inl.subset hnot))
  have hK₀ : IsCompact ((FreudenthalEndSpace.inl : X → FreudenthalEndSpace X) ⁻¹' Vᶜ) := by
    rw [FreudenthalEndSpace.isOpenEmbedding_inl.isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset hVc_sub]
    exact hV_open.isClosed_compl.isCompact
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨RK, hRK⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp
    (s.isCompact_biUnion fun i _ ↦ hK i).isBounded
  refine ⟨((FreudenthalEndSpace.inl : X → FreudenthalEndSpace X) ⁻¹' Vᶜ) ∪
      Metric.closedBall x₀ (max RK 0 + max R 0),
    isBounded_ofPseudoMetricSpace_iff.mpr (hK₀.isBounded.union Metric.isBounded_closedBall),
    fun x y hxy ⟨hx, _⟩ ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (by_contra fun h ↦ hx (.inl h) :
    (FreudenthalEndSpace.inl x : FreudenthalEndSpace X) ∈ V) with ⟨i, hi, hxi⟩
  have hyU : y ∈ U i := geodesic_mem_of_isClopen_compl (hU_clopen i)
    ((Set.subset_biUnion_of_mem (u := K) hi).trans hRK)
    (FreudenthalEndSpace.inl_mem_basicNhds_iff.mp hxi) (fun h ↦ hx (.inr h)) (hER (x, y) hxy)
  refine (dist_triangle (g (.inl x)) (g (.inr i)) (g (.inl y))).trans_lt ?_
  have hx_ball := Metric.mem_ball.mp (hU_sub i hxi)
  have hy_ball :=
    Metric.mem_ball.mp (hU_sub i (FreudenthalEndSpace.inl_mem_basicNhds_iff.mpr hyU))
  rw [dist_comm (g (.inr i))]; linarith

private def freudenthalPullbackStarAlgHom {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    C(FreudenthalEndSpace X, ℂ) →⋆ₐ[ℂ] @higsonStarSubalgebra X _ (ofPseudoMetricSpace X) :=
  { toFun g := ⟨(BoundedContinuousFunction.mkOfCompact g).compContinuous
      ⟨FreudenthalEndSpace.inl, FreudenthalEndSpace.continuous_inl⟩,
      freudenthal_comp_isHigsonFunction g⟩
    map_one' := by ext; rfl, map_mul' _ _ := by ext; rfl, map_zero' := by ext; rfl
    map_add' _ _ := by ext; rfl, commutes' _ := by ext; rfl, map_star' _ := by ext; rfl }

private def higsonCompactificationToFreudenthal {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    C(@HigsonCompactification X _ (ofPseudoMetricSpace X), FreudenthalEndSpace X) :=
  let _ := ofPseudoMetricSpace X
  ContinuousMap.comp
    ⟨(WeakDual.CharacterSpace.homeoEval (FreudenthalEndSpace X) ℂ).symm,
      (WeakDual.CharacterSpace.homeoEval (FreudenthalEndSpace X) ℂ).symm.continuous⟩
    (WeakDual.CharacterSpace.compContinuousMap (freudenthalPullbackStarAlgHom (X := X)))

private lemma higsonCompactificationToFreudenthal_higsonUnit {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] [Nonempty X] (x : X) :
    higsonCompactificationToFreudenthal (@higsonUnit X _ (ofPseudoMetricSpace X) x) =
      FreudenthalEndSpace.inl x := by
  let _ := ofPseudoMetricSpace X
  rw [higsonCompactificationToFreudenthal, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_eq]
  ext g; exact higsonUnit_apply x (freudenthalPullbackStarAlgHom g)

private lemma comp_higsonUnit_eq_inl {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    ((higsonCompactificationToFreudenthal (X := X) :
        @HigsonCompactification X _ (ofPseudoMetricSpace X) → FreudenthalEndSpace X) ∘
      @higsonUnit X _ (ofPseudoMetricSpace X)) = FreudenthalEndSpace.inl :=
  funext higsonCompactificationToFreudenthal_higsonUnit

private lemma isHausdorffCompactification_freudenthalInl {X : Type*} [TopologicalSpace X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] :
    TopologicalSpace.IsHausdorffCompactification (FreudenthalEndSpace.inl (X := X)) :=
  TopologicalSpace.isHausdorffCompactification_iff.mpr
    ⟨inferInstance, inferInstance, FreudenthalEndSpace.isDenseEmbedding_inl⟩

private def coronaToRemainder {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    C(↥(@higsonCorona X _ (ofPseudoMetricSpace X)),
      TopologicalSpace.compactificationRemainder (FreudenthalEndSpace.inl (X := X))) :=
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  let hι₁ := isHausdorffCompactification_higsonUnit (X := X)
  ⟨hι₁.remainderRestrict isHausdorffCompactification_freudenthalInl
      higsonCompactificationToFreudenthal.continuous (comp_higsonUnit_eq_inl (X := X)),
    hι₁.continuous_remainderRestrict isHausdorffCompactification_freudenthalInl
      higsonCompactificationToFreudenthal.continuous (comp_higsonUnit_eq_inl (X := X))⟩

private def coronaToEndComponents {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    C(↥(@higsonCorona X _ (ofPseudoMetricSpace X)), TauCeti.EndComponents X) :=
  ContinuousMap.comp ⟨FreudenthalEndSpace.endComponentsHomeomorphRemainder.symm,
    FreudenthalEndSpace.endComponentsHomeomorphRemainder.symm.continuous⟩ coronaToRemainder

private lemma surjective_coronaToEndComponents {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X] :
    Function.Surjective (coronaToEndComponents (X := X)) := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  exact FreudenthalEndSpace.endComponentsHomeomorphRemainder.symm.surjective.comp
    ((isHausdorffCompactification_higsonUnit (X := X)).surjective_remainderRestrict
      isHausdorffCompactification_freudenthalInl higsonCompactificationToFreudenthal.continuous
      (comp_higsonUnit_eq_inl (X := X)))

private lemma inr_coronaToEndComponents {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X]
    (χ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) :
    FreudenthalEndSpace.inr (coronaToEndComponents χ) =
      higsonCompactificationToFreudenthal χ.1 := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  let r : ↥(Set.range (FreudenthalEndSpace.inl : X → FreudenthalEndSpace X))ᶜ :=
    coronaToRemainder χ
  change FreudenthalEndSpace.inr (FreudenthalEndSpace.endComponentsHomeomorphRemainder.symm r) = _
  rw [← FreudenthalEndSpace.endComponentsHomeomorphRemainder_apply_coe,
    Homeomorph.apply_symm_apply]
  exact (isHausdorffCompactification_higsonUnit (X := X)).coe_remainderRestrict
    isHausdorffCompactification_freudenthalInl higsonCompactificationToFreudenthal.continuous
    (comp_higsonUnit_eq_inl (X := X)) χ

private lemma coronaToEndComponents_mem_cylinder_iff {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] [Nonempty X]
    (e : TauCeti.EndComponents X) {K : Set X} (hK : IsCompact K)
    (χ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) :
    coronaToEndComponents χ ∈ TauCeti.EndComponents.cylinder hK (e.component hK) ↔
      χ ∈ higsonCoronaClopen (isCoarselyClopen_componentSet e hK) := by
  classical
  let _ := ofPseudoMetricSpace X; obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hK.isBounded
  let R' : ℝ := max R 0; let C₀ := e.componentSet hK
  let Ω := TauCeti.EndComponents.cylinder hK (e.component hK)
  let η : X → ℝ := fun x ↦ min 1 (max 0 (dist x x₀ - (R' + 1)))
  have hη_cont : Continuous η := continuous_const.min (continuous_const.max
    ((continuous_id.dist continuous_const).sub continuous_const))
  have hη_zero : ∀ x ∈ Metric.closedBall x₀ (R' + 1), η x = 0 := fun x hx ↦ by
    simp [η, max_eq_left (sub_nonpos.mpr (Metric.mem_closedBall.mp hx))]
  have hη_one : ∀ x ∉ Metric.closedBall x₀ (R' + 2), η x = 1 := fun x hx ↦ by
    have h1 : 1 ≤ dist x x₀ - (R' + 1) := by
      linarith [not_le.mp fun h ↦ hx (Metric.mem_closedBall.mpr h)]
    simp [η, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  let gFun : FreudenthalEndSpace X → ℂ := fun z ↦ match z with
    | .inl x => if x ∈ C₀ then (η x : ℂ) else 0
    | .inr e' => if e' ∈ Ω then 1 else 0
  have hKc_diff_open : IsOpen (Kᶜ \ C₀) := by
    convert hK.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
      (e.isClopen_preimage_componentSet hK).compl.isOpen using 1
    ext x; simp [C₀, TauCeti.EndComponents.mem_componentSet_iff]
  have hg_cont : Continuous gFun := continuous_iff_continuousAt.mpr fun z ↦ by
    cases z using FreudenthalEndSpace.rec with
    | inl x =>
      rw [← FreudenthalEndSpace.isOpenEmbedding_inl.continuousAt_iff]
      by_cases hx_ball : x ∈ Metric.ball x₀ (R' + 1)
      · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds hx_ball) fun y hy ↦ by
            simp [gFun, hη_zero y (Metric.ball_subset_closedBall hy)])
      · have hxKc : x ∈ Kᶜ := fun hxK ↦ hx_ball <| Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp (hKR hxK)).trans_lt (by linarith [le_max_left R 0]))
        by_cases hxC₀ : x ∈ C₀
        · exact (Complex.continuous_ofReal.comp hη_cont).continuousAt.congr
            (Filter.eventually_of_mem ((e.isOpen_componentSet hK).mem_nhds hxC₀) fun y hy ↦ by
              simp [gFun, show y ∈ C₀ from hy])
        · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem
            (hKc_diff_open.mem_nhds ⟨hxKc, hxC₀⟩) fun y hy ↦ by simp [gFun, hy.2])
    | inr e' =>
      let K' := Metric.closedBall x₀ (R' + 2)
      have hK' : IsCompact K' := isCompact_closedBall x₀ (R' + 2)
      have hKK' : K ⊆ K' := fun x hxK ↦ Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp (hKR hxK)).trans (by linarith [le_max_left R 0]))
      have hV_open := FreudenthalEndSpace.isOpen_basicNhds hK' (e'.isOpen_componentSet hK')
        (e'.disjoint_componentSet hK') (e'.isClopen_preimage_componentSet hK')
      have hanti := e'.componentSet_anti hK hK' hKK'
      have heq_on : ∀ {a b : TauCeti.EndComponents X} {y : X}, y ∈ a.componentSet hK →
          y ∈ b.componentSet hK → a.component hK = b.component hK := fun ha hb ↦
        (TauCeti.EndComponents.mem_componentSet_iff.mp ha).2.symm.trans
          (TauCeti.EndComponents.mem_componentSet_iff.mp hb).2
      refine (continuousAt_const (y := gFun (.inr e'))).congr (Filter.eventually_of_mem
        (hV_open.mem_nhds (FreudenthalEndSpace.inr_mem_basicNhds_iff.mpr subset_rfl))
        fun w hw ↦ ?_)
      cases w using FreudenthalEndSpace.rec with
      | inl x =>
        have hx_comp := FreudenthalEndSpace.inl_mem_basicNhds_iff.mp hw
        by_cases he' : e' ∈ Ω
        · obtain ⟨hxKc, hc⟩ := TauCeti.EndComponents.mem_componentSet_iff.mp (hanti hx_comp)
          have hxC₀ : x ∈ C₀ := TauCeti.EndComponents.mem_componentSet_iff.mpr
            ⟨hxKc, hc.trans (TauCeti.EndComponents.mem_cylinder_iff.mp he')⟩
          simp [gFun, he', hxC₀,
            hη_one x (Set.disjoint_left.mp (e'.disjoint_componentSet hK') hx_comp)]
        · have hx_not : x ∉ C₀ := fun hxC₀ ↦
            he' (TauCeti.EndComponents.mem_cylinder_iff.mpr (heq_on (hanti hx_comp) hxC₀))
          simp [gFun, he', hx_not]
      | inr e'' =>
        obtain ⟨y, hy⟩ := e''.componentSet_nonempty hK'
        have heq_mem : e' ∈ Ω ↔ e'' ∈ Ω := by
          simp only [Ω, TauCeti.EndComponents.mem_cylinder_iff,
            heq_on (e''.componentSet_anti hK hK' hKK' hy)
              (hanti (FreudenthalEndSpace.inr_mem_basicNhds_iff.mp hw hy))]
        simp [gFun, heq_mem]
  let g : C(FreudenthalEndSpace X, ℂ) := ⟨gFun, hg_cont⟩
  let f : higsonStarSubalgebra X := freudenthalPullbackStarAlgHom g
  have hext : higsonExtension f = g.comp higsonCompactificationToFreudenthal :=
    (eq_higsonExtension_of_comp_higsonUnit (f := f)
      (g := g.comp higsonCompactificationToFreudenthal) fun x ↦ by
        change g (higsonCompactificationToFreudenthal (higsonUnit x)) = g (.inl x)
        rw [higsonCompactificationToFreudenthal_higsonUnit]).symm
  rw [mem_higsonCoronaClopen_iff_of_eqOn (isCoarselyClopen_componentSet e hK)
    (B := Metric.closedBall x₀ (R' + 2)) Metric.isBounded_closedBall (f := f)
    (fun x hx ↦ by
      change gFun (.inl x) = 1; simp [gFun, show x ∈ C₀ from hx.1, hη_one x hx.2])
    (fun x hx ↦ by change gFun (.inl x) = 0; simp [gFun, show x ∉ C₀ from hx.1]),
    hext, ContinuousMap.comp_apply, ← inr_coronaToEndComponents χ]
  change (coronaToEndComponents χ ∈ Ω) ↔
    (if coronaToEndComponents χ ∈ Ω then (1 : ℂ) else 0) = 1
  split_ifs with h <;> simp [h]

private lemma isPreconnected_preimage_coronaToEndComponents {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] [Nonempty X] (e : TauCeti.EndComponents X) :
    IsPreconnected ((coronaToEndComponents (X := X)) ⁻¹' {e}) := by
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  have : CompactSpace ↥(higsonCorona X) := isCompact_iff_compactSpace.mp isCompact_higsonCorona
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_singleton.preimage coronaToEndComponents.continuous)]
  by_contra hnot; push Not at hnot
  obtain ⟨F₁, F₂, hF₁, hF₂, hsub, hdisj, hn₁, hn₂⟩ := hnot
  obtain ⟨χ₁, hχ₁e, hχ₁n⟩ := Set.not_subset.mp hn₂
  obtain ⟨χ₂, hχ₂e, hχ₂n⟩ := Set.not_subset.mp hn₁
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hA₁O₁, hA₂O₂, hO_disj⟩ := normal_separation
    ((isClosed_singleton.preimage coronaToEndComponents.continuous).inter hF₁)
    ((isClosed_singleton.preimage coronaToEndComponents.continuous).inter hF₂)
    (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
  have hZ_closed : IsClosed (coronaToEndComponents '' (O₁ ∪ O₂)ᶜ) :=
    ((hO₁_open.union hO₂_open).isClosed_compl.isCompact.image
      coronaToEndComponents.continuous).isClosed
  have he_not : e ∉ coronaToEndComponents '' (O₁ ∪ O₂)ᶜ := fun ⟨_, hχ_out, he_eq⟩ ↦
    (hsub he_eq).elim (fun h ↦ hχ_out (.inl (hA₁O₁ ⟨he_eq, h⟩)))
      (fun h ↦ hχ_out (.inr (hA₂O₂ ⟨he_eq, h⟩)))
  obtain ⟨_, ⟨K, hK, C, rfl⟩, heC, hC_sub⟩ :=
    TauCeti.EndComponents.isTopologicalBasis_cylinders.mem_nhds_iff.mp
      (hZ_closed.isOpen_compl.mem_nhds he_not)
  obtain rfl : C = e.component hK := (TauCeti.EndComponents.mem_cylinder_iff.mp heC).symm
  let Ω := TauCeti.EndComponents.cylinder hK (e.component hK)
  have hqΩ_sub : coronaToEndComponents ⁻¹' Ω ⊆ O₁ ∪ O₂ :=
    fun χ hχ ↦ by_contra fun hnotO ↦ hC_sub hχ ⟨χ, hnotO, rfl⟩
  have hqΩ_clopen : IsClopen (coronaToEndComponents ⁻¹' Ω) :=
    (TauCeti.EndComponents.isClopen_cylinder hK _).preimage coronaToEndComponents.continuous
  have hW_clopen : ∀ {A B : Set ↥(higsonCorona X)}, IsOpen A → IsOpen B → Disjoint A B →
      coronaToEndComponents ⁻¹' Ω ⊆ A ∪ B → IsClopen (coronaToEndComponents ⁻¹' Ω ∩ A) :=
    fun hAo hBo hAB hsubAB ↦ ⟨by
      rw [show coronaToEndComponents ⁻¹' Ω ∩ _ = coronaToEndComponents ⁻¹' Ω ∩ _ᶜ from Set.ext
        fun χ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.disjoint_left.mp hAB h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, (hsubAB h1).resolve_right h2⟩⟩]
      exact hqΩ_clopen.isClosed.inter hBo.isClosed_compl, hqΩ_clopen.isOpen.inter hAo⟩
  obtain ⟨U₁, hU₁, hU₁_eq⟩ :=
    surjective_higsonCoronaClopen ⟨_, hW_clopen hO₁_open hO₂_open hO_disj hqΩ_sub⟩
  obtain ⟨U₂, hU₂, hU₂_eq⟩ := surjective_higsonCoronaClopen
    ⟨_, hW_clopen hO₂_open hO₁_open hO_disj.symm (Set.union_comm O₁ O₂ ▸ hqΩ_sub)⟩
  have hC₀_eq : higsonCoronaClopen (isCoarselyClopen_componentSet e hK) =
      ⟨coronaToEndComponents ⁻¹' Ω, hqΩ_clopen⟩ := TopologicalSpace.Clopens.ext <|
    Set.ext fun χ ↦ (coronaToEndComponents_mem_cylinder_iff e hK χ).symm
  have hU_union : Bornology.IsBounded ((U₁ ∪ U₂) ∆ e.componentSet hK) := by
    rw [← higsonCoronaClopen_eq_iff_isBounded_symmDiff (hU₁.union hU₂)
      (isCoarselyClopen_componentSet e hK), higsonCoronaClopen_union hU₁ hU₂, hU₁_eq, hU₂_eq,
      hC₀_eq]
    ext χ; exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1),
      fun h ↦ (hqΩ_sub h).imp (fun h1 ↦ ⟨h, h1⟩) (fun h2 ↦ ⟨h, h2⟩)⟩
  have hU_inter : Bornology.IsBounded (U₁ ∩ U₂) := by
    rw [show U₁ ∩ U₂ = (U₁ ∩ U₂) ∆ (∅ : Set X) from (symmDiff_bot _).symm,
      ← higsonCoronaClopen_eq_iff_isBounded_symmDiff (hU₁.inter hU₂)
        Metric.isCoarselyClopen_empty,
      higsonCoronaClopen_inter hU₁ hU₂, hU₁_eq, hU₂_eq, higsonCoronaClopen_empty]
    ext χ; exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ Set.disjoint_left.mp hO_disj h1 h2, False.elim⟩
  obtain ⟨B₁, hB₁, hsep₁⟩ := hU₁ 1; obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp
    (((hK.isBounded.union hU_union).union hU_inter).union hB₁)
  let K' := Metric.closedBall x₀ M; have hK' : IsCompact K' := isCompact_closedBall x₀ M
  let C' := e.componentSet hK'
  have hne_of : ∀ {U : Set X} (hU : Metric.IsCoarselyClopen U) {W : Set _} {hW : IsClopen W},
      higsonCoronaClopen hU = ⟨W, hW⟩ →
      ∀ {χ}, χ ∈ W → coronaToEndComponents χ = e → (U ∩ C').Nonempty := by
    intro U hU W hW hUW χ hχW hχe; by_contra hne
    have hC'cl := isCoarselyClopen_componentSet e hK'
    have heq : higsonCoronaClopen (hU.inter hC'cl) = ⊥ := by
      rw [← higsonCoronaClopen_empty (X := X), higsonCoronaClopen_eq_iff_isBounded_symmDiff,
        Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    have hχ_mem : χ ∈ higsonCoronaClopen (hU.inter hC'cl) := by
      rw [higsonCoronaClopen_inter hU hC'cl]
      exact ⟨show χ ∈ (higsonCoronaClopen hU : Set _) from hUW ▸ hχW,
        (coronaToEndComponents_mem_cylinder_iff e hK' χ).mp
          (hχe ▸ TauCeti.EndComponents.mem_cylinder_iff.mpr rfl)⟩
    rw [heq] at hχ_mem; exact hχ_mem
  have hC'₁ : (U₁ ∩ C').Nonempty := hne_of hU₁ hU₁_eq ⟨show coronaToEndComponents χ₁ ∈ Ω from
    hχ₁e ▸ TauCeti.EndComponents.mem_cylinder_iff.mpr rfl,
    hA₁O₁ ⟨hχ₁e, (hsub hχ₁e).resolve_right hχ₁n⟩⟩ hχ₁e
  have hC'₂ : (U₂ ∩ C').Nonempty := hne_of hU₂ hU₂_eq ⟨show coronaToEndComponents χ₂ ∈ Ω from
    hχ₂e ▸ TauCeti.EndComponents.mem_cylinder_iff.mpr rfl,
    hA₂O₂ ⟨hχ₂e, (hsub hχ₂e).resolve_left hχ₂n⟩⟩ hχ₂e
  have hC'_sub : C' ⊆ Metric.thickening (1 / 2) (U₁ ∩ C') ∪
      Metric.thickening (1 / 2) (U₂ ∩ C') := fun x hxC' ↦ by
    have hxU : x ∈ U₁ ∪ U₂ := by_contra fun hnotU ↦
      Set.disjoint_left.mp (e.disjoint_componentSet hK') hxC' (hM (.inl (.inl (.inr (.inr
        ⟨e.componentSet_anti hK hK' (fun _ hx ↦ hM (.inl (.inl (.inl hx)))) hxC', hnotU⟩)))))
    exact hxU.elim (fun h ↦ .inl (Metric.self_subset_thickening (by norm_num) _ ⟨h, hxC'⟩))
      (fun h ↦ .inr (Metric.self_subset_thickening (by norm_num) _ ⟨h, hxC'⟩))
  have hT_disj : Disjoint (Metric.thickening (1 / 2) (U₁ ∩ C'))
      (Metric.thickening (1 / 2) (U₂ ∩ C')) := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rcases Metric.mem_thickening_iff.mp hz1 with ⟨a, ⟨haU₁, haC'⟩, hza⟩
    rcases Metric.mem_thickening_iff.mp hz2 with ⟨b, ⟨hbU₂, hbC'⟩, hzb⟩
    have hdisjK' := Set.disjoint_left.mp (e.disjoint_componentSet hK')
    have h1lt := hsep₁ a ⟨haU₁, fun h ↦ hdisjK' haC' (hM (.inr h))⟩
      b ⟨fun h ↦ hdisjK' hbC' (hM (.inl (.inr ⟨h, hbU₂⟩))), fun h ↦ hdisjK' hbC' (hM (.inr h))⟩
    have htri := dist_triangle a z b; rw [dist_comm a z] at htri; linarith
  rcases (e.isPreconnected_componentSet hK').subset_or_subset Metric.isOpen_thickening
      Metric.isOpen_thickening hT_disj hC'_sub with hL | hR
  · exact Set.disjoint_left.mp hT_disj (hL hC'₂.some_mem.2)
      (Metric.self_subset_thickening (by norm_num) _ hC'₂.some_mem)
  · exact Set.disjoint_left.mp hT_disj
      (Metric.self_subset_thickening (by norm_num) _ hC'₁.some_mem) (hR hC'₁.some_mem.2)

private lemma isEmpty_connectedComponents_of_isEmpty {X : Type*} [MetricSpace X] [ProperSpace X]
    [IsEmpty X] :
    IsEmpty (ConnectedComponents ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) :=
  have : CompactSpace X := Subsingleton.compactSpace
  ⟨fun c ↦ Quotient.inductionOn c fun χ ↦ Set.eq_empty_iff_forall_notMem.mp
    (@higsonCorona_eq_empty_of_compactSpace X _ _ _ (ofPseudoMetricSpace X)
      (isProperCoarseSpace_ofPseudoMetricSpace X)) χ.1 χ.2⟩

private def endComponentsHomeomorphConnectedComponentsOfNonempty {X : Type*} [MetricSpace X] :
    TauCeti.EndComponents X ≃ₜ ConnectedComponents (TauCeti.EndComponents X) :=
  have hinj : Function.Injective (ConnectedComponents.mk :
      TauCeti.EndComponents X → ConnectedComponents (TauCeti.EndComponents X)) := fun _ _ h ↦ by
    rwa [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
      connectedComponent_eq_singleton, Set.singleton_eq_singleton_iff] at h
  let eqv := Equiv.ofBijective ConnectedComponents.mk ⟨hinj, ConnectedComponents.surjective_coe⟩
  { toEquiv := eqv, continuous_toFun := ConnectedComponents.continuous_coe
    continuous_invFun := continuous_def.mpr fun s hs ↦ by
      rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
      convert hs using 1; ext e; change eqv.symm (eqv e) ∈ s ↔ e ∈ s; rw [eqv.symm_apply_apply] }

private def connectedComponentsHomeomorphEndComponentsOfNonempty {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace X] [Nonempty X] :
    ConnectedComponents ↥(@higsonCorona X _ (ofPseudoMetricSpace X)) ≃ₜ
      TauCeti.EndComponents X :=
  let _ := ofPseudoMetricSpace X; let _ := isProperCoarseSpace_ofPseudoMetricSpace X
  have : CompactSpace ↥(higsonCorona X) := isCompact_iff_compactSpace.mp isCompact_higsonCorona
  have hcoind : Topology.IsCoinducing (coronaToEndComponents (X := X)) :=
    (coronaToEndComponents.continuous.isClosedMap.isQuotientMap
      coronaToEndComponents.continuous surjective_coronaToEndComponents).isCoinducing
  have hfib : ∀ e : TauCeti.EndComponents X,
      _root_.IsConnected ((coronaToEndComponents (X := X)) ⁻¹' {e}) := fun e ↦
    let ⟨χ, hχ⟩ := surjective_coronaToEndComponents e
    ⟨⟨χ, hχ⟩, isPreconnected_preimage_coronaToEndComponents e⟩
  (hcoind.connectedComponentsHomeomorph hfib).trans
    endComponentsHomeomorphConnectedComponentsOfNonempty.symm

/-- **Corona connected components equal Freudenthal ends**: for any proper geodesic metric space
`X`, the connected components of the Higson corona `CoarseSpace.higsonCorona X` are canonically
homeomorphic to `TauCeti.EndComponents X`. -/
@[nolint defsWithUnderscore]
def connectedComponents_higsonCorona_homeomorph_endComponents {X : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] :
    ConnectedComponents ↥(@higsonCorona X _ (ofPseudoMetricSpace X)) ≃ₜ
      TauCeti.EndComponents X :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun hNe ↦
      let _ : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isGeodesicSpace
      let _ : PathConnectedSpace X := @TauCeti.IsLengthSpace.pathConnectedSpace X _ _ hNe
      @connectedComponentsHomeomorphEndComponentsOfNonempty X _ _ _ _ _ hNe)
    (fun hNotNe ↦
      have : IsEmpty X := not_nonempty_iff.mp hNotNe
      have : IsEmpty (ConnectedComponents ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) :=
        isEmpty_connectedComponents_of_isEmpty
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology })

/-- Inverse homeomorphism identifying `TauCeti.EndComponents X` with the connected components
of `CoarseSpace.higsonCorona X` on proper geodesic metric spaces. -/
@[nolint defsWithUnderscore]
def endComponents_homeomorph_connectedComponents_higsonCorona {X : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] :
    TauCeti.EndComponents X ≃ₜ
      ConnectedComponents ↥(@higsonCorona X _ (ofPseudoMetricSpace X)) :=
  connectedComponents_higsonCorona_homeomorph_endComponents.symm

/-- Definitional characterization of
`endComponents_homeomorph_connectedComponents_higsonCorona`. -/
theorem endComponents_homeomorph_connectedComponents_higsonCorona_def {X : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] :
    (endComponents_homeomorph_connectedComponents_higsonCorona (X := X)) =
      connectedComponents_higsonCorona_homeomorph_endComponents.symm := by rfl

/-- Cylinder-to-clopen characterization of the canonical identification between connected
components of `higsonCorona X` and `TauCeti.EndComponents X`. -/
theorem connectedComponents_higsonCorona_homeomorph_endComponents_mk_eq_iff {X : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    (χ : ↥(@higsonCorona X _ (ofPseudoMetricSpace X))) (e : TauCeti.EndComponents X) :
    connectedComponents_higsonCorona_homeomorph_endComponents (ConnectedComponents.mk χ) = e ↔
      ∀ (K : Set X) (hK : IsCompact K),
        χ ∈ higsonCoronaClopen (isCoarselyClopen_componentSet e hK) := by
  by_cases hNe : Nonempty X
  · let _ : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isGeodesicSpace
    let _ : PathConnectedSpace X := @TauCeti.IsLengthSpace.pathConnectedSpace X _ _ hNe
    rw [connectedComponents_higsonCorona_homeomorph_endComponents, dite_eq_left hNe]
    have hval : (@connectedComponentsHomeomorphEndComponentsOfNonempty X _ _ _ _ _ hNe)
        (ConnectedComponents.mk χ) = coronaToEndComponents χ :=
      endComponentsHomeomorphConnectedComponentsOfNonempty.symm_apply_apply _
    rw [hval]
    refine ⟨?_, fun h ↦ TauCeti.EndComponents.ext_component fun K hK ↦ ?_⟩
    · rintro rfl K hK
      exact (coronaToEndComponents_mem_cylinder_iff (coronaToEndComponents χ) hK χ).mp
        (TauCeti.EndComponents.mem_cylinder_iff.mpr rfl)
    · rw [← TauCeti.EndComponents.mem_cylinder_iff, coronaToEndComponents_mem_cylinder_iff e hK χ]
      exact h K hK
  · have : IsEmpty X := not_nonempty_iff.mp hNe
    exact (isEmpty_connectedComponents_of_isEmpty.false (ConnectedComponents.mk χ)).elim

/-- Positive witness: the space of connected components of the Higson corona of `ℝ` has
cardinality `2`. -/
theorem natCard_connectedComponents_higsonCorona_real :
    Nat.card (ConnectedComponents ↥(@higsonCorona ℝ _ (ofPseudoMetricSpace ℝ))) = 2 :=
  (Nat.card_congr connectedComponents_higsonCorona_homeomorph_endComponents.toEquiv).trans
    TauCeti.natCard_endComponents_real

/-- Negative witness: `ConnectedComponents (higsonCorona (Set.Icc (0 : ℝ) 1))` is empty. -/
theorem isEmpty_connectedComponents_higsonCorona_unitInterval :
    IsEmpty (ConnectedComponents
      ↥(@higsonCorona (Set.Icc (0 : ℝ) 1) _ (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)))) :=
  ⟨fun c ↦ Quotient.inductionOn c fun χ ↦
    Set.eq_empty_iff_forall_notMem.mp higsonCorona_unitInterval_eq_empty χ.1 χ.2⟩

/-- Empty-space witness: `ConnectedComponents (higsonCorona Empty)` is empty. -/
theorem isEmpty_connectedComponents_higsonCorona_empty :
    IsEmpty (ConnectedComponents ↥(@higsonCorona Empty _ (ofPseudoMetricSpace Empty))) :=
  isEmpty_connectedComponents_of_isEmpty

end GeodesicEnds

end CoarseSpace
