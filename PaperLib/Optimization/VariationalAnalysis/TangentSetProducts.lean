/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InnerTangentCone
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Tangent-Set Little-$o$, Distance, and Product Bridges

This module connects PaperLib's canonical first- and second-order tangent sets
(`VariationalAnalysis.innerTangentCone`, `posTangentConeAt`,
`VariationalAnalysis.innerSecondOrderTangentSet`, `VariationalAnalysis.secondOrderTangentSet`) to
`Asymptotics.IsLittleO` and `Metric.infDist` formulations, and establishes Cartesian, zero-singleton
factor, continuous linear equivalence, and `WithLp 2` Hilbert product rules:

1. **Little-$o$ and distance equivalences**:
   `VariationalAnalysis.mem_innerTangentCone_iff_isLittleO`,
   `VariationalAnalysis.mem_innerSecondOrderTangentSet_iff_isLittleO`,
   `VariationalAnalysis.mem_secondOrderTangentSet_iff_exists_seq_infDist`.
2. **Cartesian products and continuous linear equivalences**:
   `VariationalAnalysis.infDist_prod_eq_max`,
   `VariationalAnalysis.mem_innerTangentCone_prod_iff`,
   `VariationalAnalysis.mem_innerSecondOrderTangentSet_prod_iff`,
   `VariationalAnalysis.innerTangentCone_preimage_continuousLinearEquiv`,
   `VariationalAnalysis.innerSecondOrderTangentSet_preimage_continuousLinearEquiv`,
   `VariationalAnalysis.posTangentConeAt_prod_eq_of_innerTangentCone_eq`.
3. **Zero-singleton factors and `WithLp 2` product rules**:
   `VariationalAnalysis.innerTangentCone_singleton_zero`,
   `VariationalAnalysis.innerSecondOrderTangentSet_singleton_zero`,
   `VariationalAnalysis.mem_innerSecondOrderTangentSet_singleton_zero_iff`,
   `VariationalAnalysis.posTangentConeAt_singleton_zero`,
   `VariationalAnalysis.innerTangentCone_singleton_zero_prod`,
   `VariationalAnalysis.innerSecondOrderTangentSet_singleton_zero_prod`,
   `VariationalAnalysis.posTangentConeAt_singleton_zero_prod`,
   `VariationalAnalysis.mem_innerTangentCone_prodLp_iff`,
   `VariationalAnalysis.mem_innerSecondOrderTangentSet_prodLp_iff`,
   `VariationalAnalysis.mem_posTangentConeAt_prodLp_iff_of_innerTangentCone_eq`.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### 1. Little-o, Distance, and Cartesian Product Bridges -/

section TangentBridges

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private lemma mem_closure_of_nonempty_isLittleO {f : ℝ → E} {φ : ℝ → ℝ}
    {S : Set E} {x : E} (hS : S.Nonempty) (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hφ : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (ho : (fun t : ℝ ↦ Metric.infDist (f t) S) =o[𝓝[>] (0 : ℝ)] φ) :
    x ∈ closure S := by
  refine (Metric.mem_closure_iff_infDist_zero hS).mpr ?_
  exact tendsto_nhds_unique ((Metric.continuous_infDist_pt S).tendsto x |>.comp hf)
    (ho.tendsto_zero_of_tendsto hφ)

/-- Little-$o$ characterization of `VariationalAnalysis.innerTangentCone`:
`h ∈ innerTangentCone S x` iff `S.Nonempty` and `Metric.infDist (x + t • h) S =o[𝓝[>] 0] t`. -/
theorem mem_innerTangentCone_iff_isLittleO {S : Set E} {x h : E} :
    h ∈ innerTangentCone S x ↔
      S.Nonempty ∧
        (fun t : ℝ ↦ Metric.infDist (x + t • h) S) =o[𝓝[>] (0 : ℝ)] fun t ↦ t := by
  constructor
  · intro hh
    refine ⟨closure_nonempty_iff.mp ⟨x, hh.1⟩, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
    filter_upwards [hh.2.eventually (Iio_mem_nhds hc), self_mem_nhdsWithin] with t hlt (ht : 0 < t)
    rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg ht.le]
    exact ((div_lt_iff₀ ht).mp hlt).le
  · rintro ⟨hS, ho⟩
    have hf : Tendsto (fun t : ℝ ↦ x + t • h) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (ht0.smul_const h)
    have hφ : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact ⟨mem_closure_of_nonempty_isLittleO hS hf hφ ho, ho.tendsto_div_nhds_zero⟩

/-- Little-$o$ characterization of `VariationalAnalysis.innerSecondOrderTangentSet`:
`w ∈ innerSecondOrderTangentSet S x h` iff `S.Nonempty` and
`Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S =o[𝓝[>] 0] (t ^ 2)`. -/
theorem mem_innerSecondOrderTangentSet_iff_isLittleO {S : Set E} {x h w : E} :
    w ∈ innerSecondOrderTangentSet S x h ↔
      S.Nonempty ∧
        (fun t : ℝ ↦ Metric.infDist (x + t • h + (t ^ 2 / 2) • w) S) =o[𝓝[>] (0 : ℝ)]
          fun t ↦ t ^ 2 := by
  constructor
  · intro hw
    refine ⟨closure_nonempty_iff.mp ⟨x, hw.1⟩, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
    filter_upwards [hw.2.eventually (Iio_mem_nhds hc), self_mem_nhdsWithin] with t hlt (ht : 0 < t)
    rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg (sq_nonneg t)]
    exact ((div_lt_iff₀ (sq_pos_of_pos ht)).mp hlt).le
  · rintro ⟨hS, ho⟩
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hφ : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ht0.pow 2
    have hf : Tendsto (fun t : ℝ ↦ x + t • h + (t ^ 2 / 2) • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa using (tendsto_const_nhds.add (ht0.smul_const h)).add ((hφ.div_const 2).smul_const w)
    exact ⟨mem_closure_of_nonempty_isLittleO hS hf hφ ho, ho.tendsto_div_nhds_zero⟩

/-- Sequential `Metric.infDist` characterization of `VariationalAnalysis.secondOrderTangentSet`:
`v ∈ secondOrderTangentSet S x u` iff `S.Nonempty` and there exist `t k > 0` with `t k → 0`
such that `Metric.infDist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) S / (t k) ^ 2 → 0`. -/
theorem mem_secondOrderTangentSet_iff_exists_seq_infDist {S : Set E} {x u v : E} :
    v ∈ secondOrderTangentSet S x u ↔
      S.Nonempty ∧ ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun k ↦
          Metric.infDist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) S / (t k) ^ 2)
          atTop (𝓝 0) := by
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    refine ⟨⟨_, hmem 0⟩, t, ht_pos, ht0, ?_⟩
    have hw_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖v - w k‖) atTop (𝓝 (0 : ℝ)) := by
      have hsub : Tendsto (fun k ↦ ‖v - w k‖) atTop (𝓝 (0 : ℝ)) := by
        simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hw
      simpa using hsub.const_mul (1 / 2 : ℝ)
    refine squeeze_zero (fun k ↦ div_nonneg Metric.infDist_nonneg (sq_nonneg (t k)))
      (fun k ↦ ?_) hw_lim
    have htk : t k ≠ 0 := (ht_pos k).ne'
    calc
      Metric.infDist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) S / (t k) ^ 2
        ≤ dist (x + t k • u + (1 / 2 * (t k) ^ 2) • v)
            (x + t k • u + (1 / 2 * (t k) ^ 2) • w k) / (t k) ^ 2 :=
          div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem (hmem k)) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * ‖v - w k‖ := by
          rw [dist_eq_norm, show x + t k • u + (1 / 2 * (t k) ^ 2) • v -
                (x + t k • u + (1 / 2 * (t k) ^ 2) • w k) =
              (1 / 2 * (t k) ^ 2) • (v - w k) by module,
            norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp [htk]
  · rintro ⟨hS, t, ht_pos, ht0, hlim⟩
    choose y hyS hy using fun k ↦ (Metric.infDist_lt_iff hS).mp
      (lt_add_of_pos_right (Metric.infDist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) S)
        (div_pos (sq_pos_of_pos (ht_pos k)) (Nat.cast_add_one_pos k)))
    let w : ℕ → E := fun k ↦ (2 / (t k) ^ 2) • (y k - x - t k • u)
    refine ⟨t, w, ht_pos, ht0, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
        simpa [one_div] using
          (hlim.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ))),
      fun k ↦ ?_⟩
    · have htk : t k ≠ 0 := (ht_pos k).ne'
      have hsub : w k - v =
          (2 / (t k) ^ 2) • (y k - (x + t k • u + (1 / 2 * (t k) ^ 2) • v)) := by
        dsimp only [w]
        have hmul : (2 / (t k) ^ 2) * (1 / 2 * (t k) ^ 2) = 1 := by field_simp [htk]
        simp only [smul_sub, smul_add, smul_smul, hmul, one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, ← dist_eq_norm]
      calc
        2 / (t k) ^ 2 * dist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) (y k)
          ≤ 2 / (t k) ^ 2 *
              (Metric.infDist (x + t k • u + (1 / 2 * (t k) ^ 2) • v) S +
                (t k) ^ 2 / ((k : ℝ) + 1)) := by
            gcongr; exact (hy k).le
        _ = 2 * (Metric.infDist (x + t k • u + (2⁻¹ * (t k) ^ 2) • v) S / (t k) ^ 2 +
              ((k : ℝ) + 1)⁻¹) := by
            simp only [one_div]; field_simp [htk]
    · have htk : t k ≠ 0 := (ht_pos k).ne'
      have hpt : x + t k • u + (1 / 2 * (t k) ^ 2) • w k = y k := by
        dsimp only [w]
        rw [smul_smul, show (1 / 2 * (t k) ^ 2) * (2 / (t k) ^ 2) = 1 by field_simp [htk],
          one_smul]
        abel
      rw [hpt]
      exact hyS k

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Distance to a nonempty Cartesian product in `E × F` equals the maximum of factor distances. -/
theorem infDist_prod_eq_max {A : Set E} {B : Set F} (hA : A.Nonempty) (hB : B.Nonempty)
    (x : E) (y : F) :
    Metric.infDist (x, y) (A ×ˢ B) = max (Metric.infDist x A) (Metric.infDist y B) := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    ((Metric.le_infDist (hA.prod hB)).mpr fun p hp ↦ ?_)
  · obtain ⟨a, ha, hda⟩ :=
      (Metric.infDist_lt_iff hA).mp (lt_add_of_pos_right (Metric.infDist x A) hε)
    obtain ⟨b, hb, hdb⟩ :=
      (Metric.infDist_lt_iff hB).mp (lt_add_of_pos_right (Metric.infDist y B) hε)
    calc
      Metric.infDist (x, y) (A ×ˢ B) ≤ dist (x, y) (a, b) := Metric.infDist_le_dist_of_mem ⟨ha, hb⟩
      _ = max (dist x a) (dist y b) := Prod.dist_eq
      _ < max (Metric.infDist x A) (Metric.infDist y B) + ε := max_lt
          (by linarith [le_max_left (Metric.infDist x A) (Metric.infDist y B)])
          (by linarith [le_max_right (Metric.infDist x A) (Metric.infDist y B)])
  · rw [Prod.dist_eq]
    exact max_le (le_max_of_le_left (Metric.infDist_le_dist_of_mem hp.1))
      (le_max_of_le_right (Metric.infDist_le_dist_of_mem hp.2))

private lemma isLittleO_max_iff {α : Type*} {l : Filter α} {f g : α → ℝ} {φ : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (fun x ↦ max (f x) (g x)) =o[l] φ ↔ f =o[l] φ ∧ g =o[l] φ := by
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  refine ⟨fun h ↦ ⟨fun c hc ↦ (h hc).mono fun x hx ↦ ?_, fun c hc ↦ (h hc).mono fun x hx ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ ?_⟩
  · rw [Real.norm_of_nonneg (hf x)]
    rw [Real.norm_of_nonneg (le_max_of_le_left (hf x))] at hx
    exact (le_max_left _ _).trans hx
  · rw [Real.norm_of_nonneg (hg x)]
    rw [Real.norm_of_nonneg (le_max_of_le_left (hf x))] at hx
    exact (le_max_right _ _).trans hx
  · filter_upwards [h₁ hc, h₂ hc] with x hx₁ hx₂
    rw [Real.norm_of_nonneg (hf x)] at hx₁
    rw [Real.norm_of_nonneg (hg x)] at hx₂
    rw [Real.norm_of_nonneg (le_max_of_le_left (hf x))]
    exact max_le hx₁ hx₂

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma prod_tangent_iff_aux {A : Set E} {B : Set F} {p : ℝ → E} {q : ℝ → F} {φ : ℝ → ℝ}
    (heq : A.Nonempty → B.Nonempty →
      (fun t ↦ Metric.infDist (p t, q t) (A ×ˢ B)) =
        fun t ↦ max (Metric.infDist (p t) A) (Metric.infDist (q t) B)) :
    ((A ×ˢ B).Nonempty ∧ (fun t ↦ Metric.infDist (p t, q t) (A ×ˢ B)) =o[𝓝[>] (0 : ℝ)] φ) ↔
      (A.Nonempty ∧ (fun t ↦ Metric.infDist (p t) A) =o[𝓝[>] (0 : ℝ)] φ) ∧
      (B.Nonempty ∧ (fun t ↦ Metric.infDist (q t) B) =o[𝓝[>] (0 : ℝ)] φ) := by
  constructor
  · rintro ⟨hAB, ho⟩
    have hA : A.Nonempty := ⟨hAB.some.1, hAB.some_mem.1⟩
    have hB : B.Nonempty := ⟨hAB.some.2, hAB.some_mem.2⟩
    rw [heq hA hB, isLittleO_max_iff (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_nonneg)] at ho
    exact ⟨⟨hA, ho.1⟩, ⟨hB, ho.2⟩⟩
  · rintro ⟨⟨hA, ho₁⟩, ⟨hB, ho₂⟩⟩
    refine ⟨hA.prod hB, ?_⟩
    rw [heq hA hB, isLittleO_max_iff (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_nonneg)]
    exact ⟨ho₁, ho₂⟩

/-- Binary product rule for `VariationalAnalysis.innerTangentCone`. -/
theorem mem_innerTangentCone_prod_iff {A : Set E} {B : Set F} {x : E} {y : F}
    {h₁ : E} {h₂ : F} :
    (h₁, h₂) ∈ innerTangentCone (A ×ˢ B) (x, y) ↔
      h₁ ∈ innerTangentCone A x ∧ h₂ ∈ innerTangentCone B y := by
  rw [mem_innerTangentCone_iff_isLittleO, mem_innerTangentCone_iff_isLittleO,
    mem_innerTangentCone_iff_isLittleO]
  exact prod_tangent_iff_aux fun hA hB ↦
    funext fun t ↦ infDist_prod_eq_max hA hB (x + t • h₁) (y + t • h₂)

/-- Binary product rule for `VariationalAnalysis.innerSecondOrderTangentSet`. -/
theorem mem_innerSecondOrderTangentSet_prod_iff {A : Set E} {B : Set F} {x h₁ : E} {y h₂ : F}
    {w₁ : E} {w₂ : F} :
    (w₁, w₂) ∈ innerSecondOrderTangentSet (A ×ˢ B) (x, y) (h₁, h₂) ↔
      w₁ ∈ innerSecondOrderTangentSet A x h₁ ∧ w₂ ∈ innerSecondOrderTangentSet B y h₂ := by
  rw [mem_innerSecondOrderTangentSet_iff_isLittleO, mem_innerSecondOrderTangentSet_iff_isLittleO,
    mem_innerSecondOrderTangentSet_iff_isLittleO]
  exact prod_tangent_iff_aux fun hA hB ↦ funext fun _ ↦ infDist_prod_eq_max hA hB _ _

/-- Continuous linear equivalences preserve `VariationalAnalysis.innerTangentCone` under preimage.
-/
theorem innerTangentCone_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F) (S : Set F) (x : E) :
    innerTangentCone (e ⁻¹' S) x = e ⁻¹' innerTangentCone S (e x) := by
  refine Subset.antisymm (fun h hh ↦ ?_) (fun h hh ↦ ?_)
  · have h1 : e h ∈ innerTangentCone ((e : E →L[ℝ] F) '' (e ⁻¹' S)) (e x) :=
      image_innerTangentCone_subset (e : E →L[ℝ] F) (e ⁻¹' S) x (mem_image_of_mem _ hh)
    exact innerTangentCone_mono (image_preimage_subset e S) (e x) h1
  · have h1 : e.symm (e h) ∈ innerTangentCone ((e.symm : F →L[ℝ] E) '' S) (e.symm (e x)) :=
      image_innerTangentCone_subset (e.symm : F →L[ℝ] E) S (e x) (mem_image_of_mem _ hh)
    have himg : (e.symm : F →L[ℝ] E) '' S = e ⁻¹' S :=
      congr_fun (Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply) S
    simpa only [ContinuousLinearEquiv.symm_apply_apply, himg] using h1

/-- Continuous linear equivalences preserve `VariationalAnalysis.innerSecondOrderTangentSet` under
preimage. -/
theorem innerSecondOrderTangentSet_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F)
    (S : Set F) (x h : E) :
    innerSecondOrderTangentSet (e ⁻¹' S) x h =
      e ⁻¹' innerSecondOrderTangentSet S (e x) (e h) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have h1 : e w ∈ innerSecondOrderTangentSet ((e : E →L[ℝ] F) '' (e ⁻¹' S)) (e x) (e h) :=
      image_innerSecondOrderTangentSet_subset (e : E →L[ℝ] F) (e ⁻¹' S) x h
        (mem_image_of_mem _ hw)
    exact innerSecondOrderTangentSet_mono (image_preimage_subset e S) (e x) (e h) h1
  · have h1 : e.symm (e w) ∈
        innerSecondOrderTangentSet ((e.symm : F →L[ℝ] E) '' S) (e.symm (e x)) (e.symm (e h)) :=
      image_innerSecondOrderTangentSet_subset (e.symm : F →L[ℝ] E) S (e x) (e h)
        (mem_image_of_mem _ hw)
    have himg : (e.symm : F →L[ℝ] E) '' S = e ⁻¹' S :=
      congr_fun (Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply) S
    simpa only [ContinuousLinearEquiv.symm_apply_apply, himg] using h1

/-- Product equality for `posTangentConeAt` when the left factor is derivable
(`innerTangentCone A x = posTangentConeAt A x`). -/
theorem posTangentConeAt_prod_eq_of_innerTangentCone_eq {A : Set E} {B : Set F} {x : E} {y : F}
    (hA : innerTangentCone A x = posTangentConeAt A x) :
    posTangentConeAt (A ×ˢ B) (x, y) = posTangentConeAt A x ×ˢ posTangentConeAt B y := by
  refine Subset.antisymm (posTangentConeAt_prod_subset A B x y) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have hu_in : u ∈ innerTangentCone A x := hA ▸ hu
  have hA_ne : A.Nonempty := closure_nonempty_iff.mp ⟨x, hu_in.1⟩
  obtain ⟨t, w₂, ht_pos, ht0, hw₂, hmem₂⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hv
  have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩
  have hratio : Tendsto (fun k ↦ Metric.infDist (x + t k • u) A / t k) atTop (𝓝 0) :=
    hu_in.2.comp ht_nhds
  choose z₁ hz₁A hz₁d using fun k ↦ (Metric.infDist_lt_iff hA_ne).mp
    (lt_add_of_pos_right (Metric.infDist (x + t k • u) A)
      (div_pos (ht_pos k) (Nat.cast_add_one_pos k)))
  let w₁ : ℕ → E := fun k ↦ (t k)⁻¹ • (z₁ k - x)
  have hw₁ : Tendsto w₁ atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hratio.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have hsub : w₁ k - u = (t k)⁻¹ • (z₁ k - (x + t k • u)) := by
      dsimp only [w₁]
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le),
      inv_mul_eq_div, norm_sub_rev, ← dist_eq_norm]
    have htk : t k ≠ 0 := (ht_pos k).ne'
    calc
      dist (x + t k • u) (z₁ k) / t k
        ≤ (Metric.infDist (x + t k • u) A + t k / ((k : ℝ) + 1)) / t k :=
          div_le_div_of_nonneg_right (hz₁d k).le (ht_pos k).le
      _ = Metric.infDist (x + t k • u) A / t k + ((k : ℝ) + 1)⁻¹ := by
          rw [← one_div]; field_simp [htk]
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨t, fun k ↦ (w₁ k, w₂ k), ht_pos, ht0, hw₁.prodMk_nhds hw₂, fun k ↦ ⟨?_, hmem₂ k⟩⟩
  change x + t k • w₁ k ∈ A
  dsimp only [w₁]
  rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  exact hz₁A k

end TangentBridges

/-! ### 2. Zero-Singleton Factors and `WithLp 2` Product Rules -/

section NormedAndProdLpBridges

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp]
theorem innerTangentCone_singleton_zero : innerTangentCone ({(0 : E)} : Set E) 0 = {0} := by
  ext h
  rw [mem_innerTangentCone_iff_isLittleO, mem_singleton_iff]
  constructor
  · rintro ⟨-, ho⟩
    by_contra hh0
    obtain ⟨t, ht1, ht2⟩ := ((Asymptotics.isLittleO_iff.mp ho (half_pos (norm_pos_iff.mpr hh0))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    change 0 < t at ht2
    rw [zero_add, Metric.infDist_singleton, dist_zero_right, norm_smul,
      Real.norm_of_nonneg ht2.le, Real.norm_of_nonneg (mul_nonneg ht2.le (norm_nonneg h))] at ht1
    nlinarith [norm_pos_iff.mpr hh0]
  · rintro rfl
    exact ⟨singleton_nonempty 0, by simp⟩

@[simp]
theorem innerSecondOrderTangentSet_singleton_zero :
    innerSecondOrderTangentSet ({(0 : E)} : Set E) 0 0 = {0} := by
  ext w
  rw [mem_innerSecondOrderTangentSet_iff_isLittleO, mem_singleton_iff]
  constructor
  · rintro ⟨-, ho⟩
    by_contra hw0
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨t, ht1, ht2⟩ := ((Asymptotics.isLittleO_iff.mp ho (show 0 < ‖w‖ / 4 by positivity)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    change 0 < t at ht2
    rw [smul_zero, add_zero, zero_add, Metric.infDist_singleton, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (sq_nonneg t)] at ht1
    nlinarith [sq_pos_of_pos ht2]
  · rintro rfl
    exact ⟨singleton_nonempty 0, by simp⟩

/-- Membership characterization for `innerSecondOrderTangentSet` of `{0}` in arbitrary direction
`h`. -/
theorem mem_innerSecondOrderTangentSet_singleton_zero_iff {h w : E} :
    w ∈ innerSecondOrderTangentSet ({(0 : E)} : Set E) 0 h ↔ h = 0 ∧ w = 0 := by
  constructor
  · intro hw
    have hh0 : h = 0 := by
      have hh := mem_innerTangentCone_of_mem_innerSecondOrderTangentSet hw
      rwa [innerTangentCone_singleton_zero, mem_singleton_iff] at hh
    refine ⟨hh0, ?_⟩
    rw [hh0, innerSecondOrderTangentSet_singleton_zero, mem_singleton_iff] at hw
    exact hw
  · rintro ⟨rfl, rfl⟩
    simp

/-- The Bouligand tangent cone `posTangentConeAt {(0 : E)} 0` equals `{0}` in any normed space. -/
theorem posTangentConeAt_singleton_zero : posTangentConeAt ({(0 : E)} : Set E) 0 = {0} := by
  ext h
  rw [mem_posTangentConeAt_iff_exists_seq_pos, mem_singleton_iff]
  constructor
  · rintro ⟨t, w, ht_pos, -, hw, hmem⟩
    have hw0 : ∀ k, w k = 0 := fun k ↦ by
      have hk := hmem k
      rw [mem_singleton_iff, zero_add, smul_eq_zero] at hk
      exact hk.resolve_left (ht_pos k).ne'
    exact tendsto_nhds_unique hw (tendsto_const_nhds.congr fun k ↦ (hw0 k).symm)
  · rintro rfl
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun _ ↦ by simp⟩

/-- Product rule for `VariationalAnalysis.innerTangentCone` with `{0}` on the first factor. -/
theorem innerTangentCone_singleton_zero_prod [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set F) (x : F) :
    innerTangentCone ({(0 : E)} ×ˢ S) ((0 : E), x) = {(0 : E)} ×ˢ innerTangentCone S x := by
  ext ⟨h₁, h₂⟩
  rw [mem_innerTangentCone_prod_iff, mem_prod, innerTangentCone_singleton_zero]

/-- Product rule for `VariationalAnalysis.innerSecondOrderTangentSet` with `{0}` on the first
factor. -/
theorem innerSecondOrderTangentSet_singleton_zero_prod [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set F) (x h : F) :
    innerSecondOrderTangentSet ({(0 : E)} ×ˢ S) ((0 : E), x) ((0 : E), h) =
      {(0 : E)} ×ˢ innerSecondOrderTangentSet S x h := by
  ext ⟨w₁, w₂⟩
  rw [mem_innerSecondOrderTangentSet_prod_iff, mem_prod, innerSecondOrderTangentSet_singleton_zero]

/-- Product rule for `posTangentConeAt` with `{0}` on the first factor. -/
theorem posTangentConeAt_singleton_zero_prod [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set F) (x : F) :
    posTangentConeAt ({(0 : E)} ×ˢ S) ((0 : E), x) = {(0 : E)} ×ˢ posTangentConeAt S x := by
  rw [posTangentConeAt_prod_eq_of_innerTangentCone_eq
    (innerTangentCone_singleton_zero.trans posTangentConeAt_singleton_zero.symm),
    posTangentConeAt_singleton_zero]

end NormedAndProdLpBridges

section ProdLpBridges

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Binary product rule for `VariationalAnalysis.innerTangentCone` in `WithLp 2 (E × F)`. -/
theorem mem_innerTangentCone_prodLp_iff {S₁ : Set E} {S₂ : Set F} {x v : WithLp 2 (E × F)} :
    v ∈ innerTangentCone (WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)) x ↔
      v.fst ∈ innerTangentCone S₁ x.fst ∧ v.snd ∈ innerTangentCone S₂ x.snd := by
  change v ∈ innerTangentCone ((WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (S₁ ×ˢ S₂)) x ↔ _
  rw [innerTangentCone_preimage_continuousLinearEquiv, mem_preimage,
    WithLp.prodContinuousLinearEquiv_apply, mem_innerTangentCone_prod_iff]
  rfl

/-- Binary product rule for `VariationalAnalysis.innerSecondOrderTangentSet` in
`WithLp 2 (E × F)`. -/
theorem mem_innerSecondOrderTangentSet_prodLp_iff {S₁ : Set E} {S₂ : Set F}
    {x h w : WithLp 2 (E × F)} :
    w ∈ innerSecondOrderTangentSet (WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)) x h ↔
      w.fst ∈ innerSecondOrderTangentSet S₁ x.fst h.fst ∧
        w.snd ∈ innerSecondOrderTangentSet S₂ x.snd h.snd := by
  change w ∈ innerSecondOrderTangentSet
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (S₁ ×ˢ S₂)) x h ↔ _
  rw [innerSecondOrderTangentSet_preimage_continuousLinearEquiv, mem_preimage,
    WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply,
    mem_innerSecondOrderTangentSet_prod_iff]
  rfl

/-- Binary product rule for `posTangentConeAt` in `WithLp 2 (E × F)` when the left factor is
derivable (`innerTangentCone S₁ x.fst = posTangentConeAt S₁ x.fst`). -/
theorem mem_posTangentConeAt_prodLp_iff_of_innerTangentCone_eq {S₁ : Set E} {S₂ : Set F}
    {x v : WithLp 2 (E × F)} (h₁ : innerTangentCone S₁ x.fst = posTangentConeAt S₁ x.fst) :
    v ∈ posTangentConeAt (WithLp.ofLp ⁻¹' (S₁ ×ˢ S₂)) x ↔
      v.fst ∈ posTangentConeAt S₁ x.fst ∧ v.snd ∈ posTangentConeAt S₂ x.snd := by
  change v ∈ posTangentConeAt ((WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (S₁ ×ˢ S₂)) x ↔ _
  rw [posTangentConeAt_preimage_continuousLinearEquiv, mem_preimage,
    WithLp.prodContinuousLinearEquiv_apply, WithLp.prodContinuousLinearEquiv_apply,
    show x.ofLp = (x.fst, x.snd) from rfl, posTangentConeAt_prod_eq_of_innerTangentCone_eq h₁,
    mem_prod]
  rfl

end ProdLpBridges

end VariationalAnalysis
