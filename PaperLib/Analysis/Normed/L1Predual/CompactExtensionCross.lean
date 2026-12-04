module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.CompactExtensionCore1

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cross-Universe Compact Operator Extension from Almost Ball Intersection Properties

This module establishes the cross-universe codimension-one, finite-dimensional, and compact
operator extension theorems for real normed and Banach spaces satisfying the almost `(n, 2)`-ball
intersection property for every `n : ℕ`. All results are proved strictly under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.L1Predual.exists_codimOne_extension_cross`: codimension-one
  `(1 + ε)`-extension from a finite-dimensional subspace `Y ≤ Z` in an arbitrary universe `w`
  into a space `X : Type u` with the almost `(n, 2)`-ball intersection property for all `n`.
* `PaperLib.Analysis.L1Predual.hasFiniteDimExtensionInto_cross`: finite-dimensional
  `(1 + ε)`-extension from any subspace `Y ≤ Z` of a finite-dimensional space `Z : Type w` into
  `X : Type u`.
* `PaperLib.Analysis.L1Predual.exists_finiteRank_factorization_cross`: finite-rank `ℓ_∞^m`
  factorization and `(1 + δ)^2`-norm approximation `‖S - (R.comp G).comp S‖ ≤ η` of compact
  operators `S : Y →L[ℝ] X` across arbitrary universes `v` and `u`.
* `PaperLib.Analysis.L1Predual.exists_telescoping_step_cross`: single telescoping compact
  extension step along a linear isometry `ι : Y →ₗᵢ[ℝ] Z` between normed spaces in universe `v`.
* `hasCompactOperatorExtension_of_forall_hasAlmostBallIntersectionProperty`:
  any real Banach space `X : Type u` satisfying `HasAlmostBallIntersectionProperty X n` for every
  `n : ℕ` satisfies `PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension.{u, v} X` in
  every domain universe `v`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorems 2.1 and 6.1, doi:10.1090/memo/0048.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Springer-Verlag, Berlin, 1974,
  Section 21, doi:10.1007/978-3-642-65762-7.
-/

public section

namespace PaperLib.Analysis.L1Predual

open Metric Set Filter
open scoped ENNReal Topology
open PaperLib.Analysis.Normed.L1Predual.CompactExtension

universe u v w

section CrossUniverseFiniteDimExtension

/-- Cross-universe codimension-one `(1 + ε)`-extension of a continuous linear operator from a
finite-dimensional subspace `Y ≤ Z` (`Z : Type w`) into a real normed space `X : Type u` satisfying
the almost `(n, 2)`-ball intersection property for every `n : ℕ`. -/
lemma exists_codimOne_extension_cross {Z : Type w} {X : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n)
    (Y : Submodule ℝ Z) [FiniteDimensional ℝ Y]
    {z₀ : Z} (hz₀ : z₀ ∉ Y) (T : Y →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : ↥(Y ⊔ Submodule.span ℝ {z₀}) →L[ℝ] X,
      (∀ y : Y, T' ⟨y, Submodule.mem_sup_left y.2⟩ = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖ := by
  classical
  by_cases hT0 : T = 0
  · refine ⟨0, fun y ↦ by simp [hT0], ?_⟩
    simp [hT0]
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hYclosed : IsClosed (Y : Set Z) := Y.isClosed_of_finiteDimensional
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hYclosed.isOpen_compl z₀ hz₀
  have hd_le : ∀ y : Y, d ≤ ‖(y : Z) - z₀‖ := by
    intro y
    have hnot : (y : Z) ∉ Metric.ball z₀ d := fun h ↦ hball h y.2
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot
    exact hnot
  set δ : ℝ := (ε / 2) * ‖T‖ * d
  have hδ : 0 < δ := by positivity
  set η : ℝ := (ε / 4) * d
  have hη : 0 < η := by positivity
  set R : ℝ := ((2 + ε) * ‖T‖ * ‖z₀‖ + δ) / (ε * ‖T‖)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : Y) R).totallyBounded η hη
  let F : Finset Y := insert (0 : Y) ht_fin.toFinset
  have h0F : (0 : Y) ∈ F := Finset.mem_insert_self (0 : Y) _
  have hF_cov : ∀ y : Y, ‖y‖ ≤ R → ∃ u ∈ F, ‖y - u‖ < η := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : Y) R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (ht_cov hy')
    refine ⟨u, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hu), ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hyu
  let e : Fin F.card ≃ F := F.equivFin.symm
  let u : Fin F.card → Y := fun i ↦ (e i).1
  obtain ⟨x₀, hx₀⟩ :=
    (hasAlmostBallIntersectionProperty_iff_norm.mp (hX F.card))
      (fun i ↦ T (u i)) (fun i ↦ ‖T‖ * ‖(u i : Z) - z₀‖)
      (fun i ↦ by positivity)
      (fun i j ↦ by
        calc ‖T (u i) - T (u j)‖ = ‖T (u i - u j)‖ := by rw [← map_sub]
          _ ≤ ‖T‖ * ‖u i - u j‖ := T.le_opNorm _
          _ = ‖T‖ * ‖((u i : Z) - z₀) + (z₀ - (u j : Z))‖ := by
            congr 1
            change ‖(u i : Z) - (u j : Z)‖ = _
            congr 1; abel
          _ ≤ ‖T‖ * (‖(u i : Z) - z₀‖ + ‖z₀ - (u j : Z)‖) := by
            gcongr; exact norm_add_le _ _
          _ = ‖T‖ * ‖(u i : Z) - z₀‖ + ‖T‖ * ‖(u j : Z) - z₀‖ := by
            rw [norm_sub_rev z₀ (u j : Z)]; ring)
      δ hδ
  have hx₀_mem : ∀ v ∈ F, ‖x₀ - T v‖ ≤ ‖T‖ * ‖(v : Z) - z₀‖ + δ := by
    intro v hv
    simpa [u] using hx₀ (e.symm ⟨v, hv⟩)
  have hx₀_all : ∀ y : Y, ‖x₀ - T y‖ ≤ (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ := by
    intro y
    by_cases hyR : ‖y‖ ≤ R
    · obtain ⟨v, hvF, hyv⟩ := hF_cov y hyR
      have h1 : ‖x₀ - T v‖ ≤ ‖T‖ * ‖(v : Z) - z₀‖ + δ := hx₀_mem v hvF
      have h2 : ‖(v : Z) - z₀‖ ≤ ‖(y : Z) - z₀‖ + ‖y - v‖ := by
        calc ‖(v : Z) - z₀‖ = ‖((y : Z) - z₀) - ((y : Z) - (v : Z))‖ := by congr 1; abel
          _ ≤ ‖(y : Z) - z₀‖ + ‖(y : Z) - (v : Z)‖ := norm_sub_le _ _
          _ = ‖(y : Z) - z₀‖ + ‖y - v‖ := rfl
      have h3 : ‖T v - T y‖ ≤ ‖T‖ * ‖y - v‖ := by
        calc ‖T v - T y‖ = ‖T (v - y)‖ := by rw [← map_sub]
          _ ≤ ‖T‖ * ‖v - y‖ := T.le_opNorm _
          _ = ‖T‖ * ‖y - v‖ := by rw [norm_sub_rev]
      have h4 : ‖x₀ - T y‖ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := by
        calc ‖x₀ - T y‖ = ‖(x₀ - T v) + (T v - T y)‖ := by congr 1; abel
          _ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := norm_add_le _ _
      calc ‖x₀ - T y‖ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := h4
        _ ≤ (‖T‖ * ‖(v : Z) - z₀‖ + δ) + ‖T‖ * ‖y - v‖ := add_le_add h1 h3
        _ ≤ (‖T‖ * (‖(y : Z) - z₀‖ + ‖y - v‖) + δ) + ‖T‖ * ‖y - v‖ := by gcongr
        _ = ‖T‖ * ‖(y : Z) - z₀‖ + 2 * ‖T‖ * ‖y - v‖ + δ := by ring
        _ ≤ ‖T‖ * ‖(y : Z) - z₀‖ + 2 * ‖T‖ * η + δ := by gcongr
        _ = ‖T‖ * ‖(y : Z) - z₀‖ + ε * ‖T‖ * d := by simp only [η, δ]; ring
        _ ≤ ‖T‖ * ‖(y : Z) - z₀‖ + ε * ‖T‖ * ‖(y : Z) - z₀‖ := by gcongr; exact hd_le y
        _ = (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ := by ring
    · push Not at hyR
      have hx₀_norm : ‖x₀‖ ≤ ‖T‖ * ‖z₀‖ + δ := by
        have h0 := hx₀_mem 0 h0F
        simpa using h0
      have hsub : ‖x₀ - T y‖ ≤ ‖x₀‖ + ‖T‖ * ‖y‖ := by
        calc ‖x₀ - T y‖ ≤ ‖x₀‖ + ‖T y‖ := norm_sub_le _ _
          _ ≤ ‖x₀‖ + ‖T‖ * ‖y‖ := by gcongr; exact T.le_opNorm y
      have htri : ‖y‖ - ‖z₀‖ ≤ ‖(y : Z) - z₀‖ := norm_sub_norm_le (y : Z) z₀
      have hεT : 0 < ε * ‖T‖ := mul_pos hε hTpos
      have hyR' : (2 + ε) * ‖T‖ * ‖z₀‖ + δ < ε * ‖T‖ * ‖y‖ := by
        have h := (div_lt_iff₀ hεT).mp hyR
        linarith
      have h1εT : 0 ≤ (1 + ε) * ‖T‖ := by positivity
      have htri' : (1 + ε) * ‖T‖ * (‖y‖ - ‖z₀‖) ≤ (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ :=
        mul_le_mul_of_nonneg_left htri h1εT
      linarith
  have hdecomp : ∀ w : ↥(Y ⊔ Submodule.span ℝ {z₀}),
      ∃! p : Y × ℝ, (p.1 : Z) + p.2 • z₀ = (w : Z) := by
    intro w
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp w.2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨(⟨y, hy⟩, a), hyz, ?_⟩
    rintro ⟨y', a'⟩ h'
    have h1 : (y' : Z) + a' • z₀ = y + a • z₀ := h'.trans hyz.symm
    have hdiff : (a' - a) • z₀ = y - (y' : Z) := by
      calc (a' - a) • z₀ = a' • z₀ - a • z₀ := sub_smul a' a z₀
        _ = ((y' : Z) + a' • z₀) - (y' : Z) - a • z₀ := by abel
        _ = (y + a • z₀) - (y' : Z) - a • z₀ := by rw [h1]
        _ = y - (y' : Z) := by abel
    have ha : a' = a := by
      by_contra hne
      have hne' : a' - a ≠ 0 := sub_ne_zero.mpr hne
      have hzY : z₀ ∈ Y := by
        have hmem : (a' - a) • z₀ ∈ Y := by
          rw [hdiff]
          exact Y.sub_mem hy y'.2
        have := Y.smul_mem (a' - a)⁻¹ hmem
        rwa [inv_smul_smul₀ hne'] at this
      exact hz₀ hzY
    subst ha
    have hy_eq : (y' : Z) = y := add_right_cancel h1
    exact Prod.ext (Subtype.ext hy_eq) rfl
  let decomp : ↥(Y ⊔ Submodule.span ℝ {z₀}) → Y × ℝ := fun w ↦ (hdecomp w).choose
  have hdecomp_spec : ∀ w, ((decomp w).1 : Z) + (decomp w).2 • z₀ = (w : Z) :=
    fun w ↦ (hdecomp w).choose_spec.1
  have hdecomp_eq : ∀ (w : ↥(Y ⊔ Submodule.span ℝ {z₀})) (y : Y) (a : ℝ),
      (y : Z) + a • z₀ = (w : Z) → decomp w = (y, a) :=
    fun w y a h ↦ ((hdecomp w).choose_spec.2 (y, a) h).symm
  let T'ₗ : ↥(Y ⊔ Submodule.span ℝ {z₀}) →ₗ[ℝ] X :=
    { toFun := fun w ↦ T (decomp w).1 + (decomp w).2 • x₀
      map_add' := fun w₁ w₂ ↦ by
        have hsum : decomp (w₁ + w₂) = ((decomp w₁).1 + (decomp w₂).1, (decomp w₁).2
            + (decomp w₂).2) := by
          apply hdecomp_eq
          push_cast
          rw [add_smul, ← hdecomp_spec w₁, ← hdecomp_spec w₂]
          abel
        rw [hsum, map_add, add_smul]
        abel
      map_smul' := fun c w ↦ by
        have hsmul : decomp (c • w) = (c • (decomp w).1, c * (decomp w).2) := by
          apply hdecomp_eq
          push_cast
          rw [mul_smul, ← smul_add, hdecomp_spec w]
        rw [hsmul, RingHom.id_apply, map_smul, smul_add, mul_smul] }
  have hbound : ∀ w : ↥(Y ⊔ Submodule.span ℝ {z₀}), ‖T'ₗ w‖ ≤ (1 + ε) * ‖T‖ * ‖w‖ := by
    intro w
    set p := decomp w
    have hpw : (p.1 : Z) + p.2 • z₀ = (w : Z) := hdecomp_spec w
    change ‖T p.1 + p.2 • x₀‖ ≤ (1 + ε) * ‖T‖ * ‖w‖
    by_cases hp2 : p.2 = 0
    · have hpw' : (p.1 : Z) = (w : Z) := by simpa [hp2] using hpw
      have hnorm : ‖p.1‖ = ‖w‖ := by
        change ‖(p.1 : Z)‖ = ‖(w : Z)‖
        rw [hpw']
      calc ‖T p.1 + p.2 • x₀‖ = ‖T p.1‖ := by simp [hp2]
        _ ≤ ‖T‖ * ‖p.1‖ := T.le_opNorm p.1
        _ ≤ (1 + ε) * ‖T‖ * ‖p.1‖ := by
          have : 0 ≤ ε * ‖T‖ * ‖p.1‖ := by positivity
          linarith
        _ = (1 + ε) * ‖T‖ * ‖w‖ := by rw [hnorm]
    · set y' : Y := (-p.2⁻¹) • p.1
      have hval : p.2 • (x₀ - T y') = T p.1 + p.2 • x₀ := by
        calc p.2 • (x₀ - T y')
            = p.2 • x₀ - p.2 • ((-p.2⁻¹) • T p.1) := by rw [smul_sub, map_smul]
          _ = p.2 • x₀ - (p.2 * -p.2⁻¹) • T p.1 := by rw [smul_smul]
          _ = p.2 • x₀ - (-1 : ℝ) • T p.1 := by rw [mul_neg, mul_inv_cancel₀ hp2]
          _ = T p.1 + p.2 • x₀ := by rw [neg_smul, one_smul, sub_neg_eq_add, add_comm]
      have hvec : p.2 • ((y' : Z) - z₀) = -(w : Z) := by
        calc p.2 • ((y' : Z) - z₀)
            = p.2 • ((-p.2⁻¹) • (p.1 : Z)) - p.2 • z₀ := by rw [smul_sub]; rfl
          _ = (p.2 * -p.2⁻¹) • (p.1 : Z) - p.2 • z₀ := by rw [smul_smul]
          _ = (-1 : ℝ) • (p.1 : Z) - p.2 • z₀ := by rw [mul_neg, mul_inv_cancel₀ hp2]
          _ = -((p.1 : Z) + p.2 • z₀) := by rw [neg_smul, one_smul]; abel
          _ = -(w : Z) := by rw [hpw]
      calc ‖T p.1 + p.2 • x₀‖ = ‖p.2 • (x₀ - T y')‖ := by rw [← hval]
        _ = ‖p.2‖ * ‖x₀ - T y'‖ := norm_smul _ _
        _ ≤ ‖p.2‖ * ((1 + ε) * ‖T‖ * ‖(y' : Z) - z₀‖) :=
          mul_le_mul_of_nonneg_left (hx₀_all y') (norm_nonneg _)
        _ = (1 + ε) * ‖T‖ * (‖p.2‖ * ‖(y' : Z) - z₀‖) := by ring
        _ = (1 + ε) * ‖T‖ * ‖p.2 • ((y' : Z) - z₀)‖ := by rw [norm_smul]
        _ = (1 + ε) * ‖T‖ * ‖-(w : Z)‖ := by rw [hvec]
        _ = (1 + ε) * ‖T‖ * ‖w‖ := by rw [norm_neg]; rfl
  refine ⟨T'ₗ.mkContinuous ((1 + ε) * ‖T‖) hbound, ?_, ?_⟩
  · intro y
    have hdec : decomp ⟨y, Submodule.mem_sup_left y.2⟩ = (y, 0) :=
      hdecomp_eq ⟨y, Submodule.mem_sup_left y.2⟩ y 0 (by simp)
    simp [LinearMap.mkContinuous_apply, T'ₗ, hdec]
  · exact LinearMap.mkContinuous_norm_le _ (by positivity) hbound

/-- Cross-universe `(1 + ε)`-extension from an arbitrary subspace `Y ≤ Z` of a finite-dimensional
real normed space `Z : Type w` into a real normed space `X : Type u` satisfying the almost
`(n, 2)`-ball intersection property for every `n : ℕ`. -/
theorem hasFiniteDimExtensionInto_cross {Z : Type w} {X : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n)
    (Y : Submodule ℝ Z) (T : Y →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : Z →L[ℝ] X, (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖ := by
  suffices ∀ (k : ℕ) (Y : Submodule ℝ Z), Module.finrank ℝ Z - Module.finrank ℝ Y = k →
      ∀ (T : Y →L[ℝ] X) (ε : ℝ), 0 < ε →
        ∃ T' : Z →L[ℝ] X, (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖ from
    this (Module.finrank ℝ Z - Module.finrank ℝ Y) Y rfl T ε hε
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Y hk T ε hε
    by_cases hY : Y = ⊤
    · let e : Z →L[ℝ] Y :=
        { toFun := fun z ↦ ⟨z, hY ▸ Submodule.mem_top⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_induced_rng.2 continuous_id }
      refine ⟨T.comp e, fun y ↦ rfl, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      have h1 : ‖(T.comp e) z‖ ≤ ‖T‖ * ‖z‖ := by
        simpa [e] using T.le_opNorm (e z)
      have h2 : 0 ≤ ε * ‖T‖ * ‖z‖ := by positivity
      linarith
    · have hex : ∃ z₀ : Z, z₀ ∉ Y := by
        by_contra h
        push Not at h
        exact hY (Submodule.eq_top_iff'.2 h)
      obtain ⟨z₀, hz₀⟩ := hex
      set Y₁ : Submodule ℝ Z := Y ⊔ Submodule.span ℝ {z₀}
      have hlt : Y < Y₁ := lt_of_le_of_ne le_sup_left fun heq ↦
        hz₀ (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₀))
      have hfr_lt : Module.finrank ℝ Y < Module.finrank ℝ Y₁ :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hfr_le : Module.finrank ℝ Y₁ ≤ Module.finrank ℝ Z :=
        Submodule.finrank_le Y₁
      let δ : ℝ := min 1 (ε / 3)
      have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / 3 := min_le_right _ _
      obtain ⟨T₁, hT₁_ext, hT₁_norm⟩ :=
        exists_codimOne_extension_cross hX Y hz₀ T hδ
      obtain ⟨T', hT'_ext, hT'_norm⟩ :=
        ih (Module.finrank ℝ Z - Module.finrank ℝ Y₁) (by omega) Y₁ rfl T₁ δ hδ
      refine ⟨T', fun y ↦ ?_, ?_⟩
      · simpa using (hT'_ext ⟨y, Submodule.mem_sup_left y.2⟩).trans (hT₁_ext y)
      · calc ‖T'‖ ≤ (1 + δ) * ‖T₁‖ := hT'_norm
          _ ≤ (1 + δ) * ((1 + δ) * ‖T‖) := by gcongr
          _ = (1 + δ) * (1 + δ) * ‖T‖ := by ring
          _ ≤ (1 + ε) * ‖T‖ := by
            gcongr
            nlinarith

end CrossUniverseFiniteDimExtension

section CrossUniverseFactorization

/-- Cross-universe finite-rank `ℓ_∞^m` factorization and approximation of a compact operator
`S : Y →L[ℝ] X` (`Y : Type v`, `X : Type u`) assuming `X` has the almost `(n, 2)`-ball
intersection property for every `n : ℕ`. -/
theorem exists_finiteRank_factorization_cross {Y : Type v} {X : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n)
    (S : Y →L[ℝ] X) (hS : IsCompactOperator S)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (m : ℕ) (G : X →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ))
      (R : PiLp ⊤ (fun _ : Fin m ↦ ℝ) →L[ℝ] X),
      ‖G‖ ≤ 1 ∧ ‖R‖ ≤ (1 + δ) ^ 2 ∧ ‖S - (R.comp G).comp S‖ ≤ η := by
  classical
  have htb : TotallyBounded (S '' closedBall (0 : Y) 1) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hdenom_pos : 0 < 1 + (1 + δ) ^ 2 := by positivity
  set ε₀ : ℝ := η / (1 + (1 + δ) ^ 2)
  have hε₀ : 0 < ε₀ := div_pos hη hdenom_pos
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb ε₀ hε₀
  let E : Submodule ℝ X := Submodule.span ℝ t
  have hE_fin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ ht_fin
  have hE_proper : ProperSpace (StrongDual ℝ E) := FiniteDimensional.proper ℝ (StrongDual ℝ E)
  have hball_compact : IsCompact (closedBall (0 : StrongDual ℝ E) 1) :=
    isCompact_closedBall (0 : StrongDual ℝ E) 1
  set δ₀ : ℝ := δ / (2 * (1 + δ))
  have hδ₀_pos : 0 < δ₀ := div_pos hδ (by positivity)
  have hδ₀_lt_one : δ₀ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h1mδ₀_pos : 0 < 1 - δ₀ := sub_pos.mpr hδ₀_lt_one
  have hinv_le : (1 - δ₀)⁻¹ ≤ 1 + δ := by
    rw [inv_le_iff_one_le_mul₀ h1mδ₀_pos]
    have hmul : (1 - δ₀) * (1 + δ) = 1 + δ / 2 := by
      simp only [δ₀]
      field_simp [h1δ_pos.ne']
      ring
    linarith
  obtain ⟨s_net, hs_sub, hs_fin, hs_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hball_compact.totallyBounded δ₀ hδ₀_pos
  let s_fin : Finset (StrongDual ℝ E) := insert (0 : StrongDual ℝ E) hs_fin.toFinset
  have hs_fin_norm : ∀ f ∈ s_fin, ‖f‖ ≤ 1 := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf_im
    · simp
    · exact mem_closedBall_zero_iff.mp (hs_sub (hs_fin.mem_toFinset.mp hf_im))
  have hs_fin_cov : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 →
      ∃ f ∈ s_fin, ‖g - f‖ < δ₀ := by
    intro g hg
    have hg_ball : g ∈ closedBall (0 : StrongDual ℝ E) 1 := mem_closedBall_zero_iff.mpr hg
    obtain ⟨f, hf_mem, hgf⟩ := mem_iUnion₂.mp (hs_cov hg_ball)
    refine ⟨f, Finset.mem_insert_of_mem (hs_fin.mem_toFinset.mpr hf_mem), ?_⟩
    simpa [mem_ball, dist_eq_norm] using hgf
  let m : ℕ := s_fin.card
  let e_fin : Fin m ≃ s_fin := s_fin.equivFin.symm
  let g_fin : Fin m → StrongDual ℝ E := fun k ↦ (e_fin k).1
  have hg_fin_norm : ∀ k : Fin m, ‖g_fin k‖ ≤ 1 := fun k ↦ hs_fin_norm _ (e_fin k).2
  choose G_fin hG_ext hG_norm using fun k : Fin m ↦ exists_extension_norm_eq E (g_fin k)
  let eLp : PiLp ⊤ (fun _ : Fin m ↦ ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin m ↦ ℝ)
  let G : X →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ) :=
    eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi G_fin)
  have hG_apply : ∀ (x : X) (k : Fin m), G x k = G_fin k x := fun _ _ ↦ rfl
  have hG_norm : ‖G‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun k ↦ ?_) (norm_nonneg x)
    calc ‖(G x).ofLp k‖ = ‖G_fin k x‖ := rfl
      _ ≤ ‖G_fin k‖ * ‖x‖ := (G_fin k).le_opNorm x
      _ = ‖g_fin k‖ * ‖x‖ := by rw [hG_norm k]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hg_fin_norm k) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hG_lower : ∀ e : E, (1 - δ₀) * ‖(e : X)‖ ≤ ‖G e‖ := by
    intro e
    by_cases he : e = 0
    · simp [he]
    have he_norm_pos : 0 < ‖(e : X)‖ := by
      have : (e : X) ≠ 0 := fun h ↦ he (Subtype.ext h)
      exact norm_pos_iff.mpr this
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector ℝ e (by
      change ‖(e : X)‖ ≠ 0
      exact he_norm_pos.ne')
    obtain ⟨f, hf_mem, hgf⟩ := hs_fin_cov g hg_norm.le
    let k : Fin m := e_fin.symm ⟨f, hf_mem⟩
    have hgk_eq : g_fin k = f := by dsimp [g_fin, k]; rw [Equiv.apply_symm_apply]
    have hGk_e : G e k = f e := by
      rw [hG_apply, hG_ext k e, hgk_eq]
    have hfe : (1 - δ₀) * ‖(e : X)‖ ≤ f e := by
      have hdiff : g e - f e = (g - f) e := rfl
      have hle : |g e - f e| ≤ ‖g - f‖ * ‖e‖ := by
        rw [hdiff, ← Real.norm_eq_abs]
        exact (g - f).le_opNorm e
      have hlt : ‖g - f‖ * ‖e‖ ≤ δ₀ * ‖e‖ :=
        mul_le_mul_of_nonneg_right hgf.le (norm_nonneg e)
      have hge_eq : g e = ‖(e : X)‖ := hg_eq
      have habs := (abs_le.mp (hle.trans hlt)).2
      rw [hge_eq] at habs
      have he_eq : ‖e‖ = ‖(e : X)‖ := rfl
      rw [he_eq] at habs
      linarith
    have hGk_le : ‖f e‖ ≤ ‖G e‖ := by
      rw [← hGk_e]
      exact PiLp.norm_apply_le (G e) k
    have hfe_abs : f e ≤ ‖f e‖ := Real.le_norm_self _
    exact hfe.trans (hfe_abs.trans hGk_le)
  let GE_lin : E →ₗ[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ) := G.toLinearMap.comp E.subtype
  have hGE_inj : Function.Injective GE_lin := by
    rw [injective_iff_map_eq_zero]
    intro e he
    by_contra he0
    have he_pos : 0 < ‖(e : X)‖ := norm_pos_iff.mpr (fun h ↦ he0 (Subtype.ext h))
    have h0 : ‖G e‖ = 0 := by
      change ‖GE_lin e‖ = 0
      rw [he, norm_zero]
    have hle := hG_lower e
    rw [h0] at hle
    have hpos : 0 < (1 - δ₀) * ‖(e : X)‖ := mul_pos h1mδ₀_pos he_pos
    linarith
  let F : Submodule ℝ (PiLp ⊤ (fun _ : Fin m ↦ ℝ)) := LinearMap.range GE_lin
  let eF : E ≃ₗ[ℝ] F := LinearEquiv.ofInjective GE_lin hGE_inj
  let R₀_lin : F →ₗ[ℝ] X := E.subtype.comp eF.symm.toLinearMap
  have hR₀_bound : ∀ y : F, ‖R₀_lin y‖ ≤ (1 - δ₀)⁻¹ * ‖y‖ := by
    intro y
    set e : E := eF.symm y
    have hy_eq : (y : PiLp ⊤ (fun _ : Fin m ↦ ℝ)) = G e := by
      have h_app : eF e = y := eF.apply_symm_apply y
      have h_val : (eF e : PiLp ⊤ (fun _ : Fin m ↦ ℝ)) = (y : PiLp ⊤ (fun _ : Fin m ↦ ℝ)) :=
        congrArg Subtype.val h_app
      exact h_val.symm
    have he_le := hG_lower e
    have hnorm_y : ‖y‖ = ‖G e‖ := by
      change ‖(y : PiLp ⊤ (fun _ : Fin m ↦ ℝ))‖ = ‖G e‖
      rw [hy_eq]
    change ‖(e : X)‖ ≤ (1 - δ₀)⁻¹ * ‖y‖
    rw [hnorm_y]
    exact (le_inv_mul_iff₀ h1mδ₀_pos).mpr he_le
  let R₀ : F →L[ℝ] X := R₀_lin.mkContinuous (1 - δ₀)⁻¹ hR₀_bound
  have hR₀_norm : ‖R₀‖ ≤ (1 - δ₀)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr h1mδ₀_pos.le) hR₀_bound
  obtain ⟨R, hR_ext, hR_norm⟩ := hasFiniteDimExtensionInto_cross hX F R₀ hδ
  have hR_bound : ‖R‖ ≤ (1 + δ) ^ 2 := by
    calc ‖R‖ ≤ (1 + δ) * ‖R₀‖ := hR_norm
      _ ≤ (1 + δ) * (1 - δ₀)⁻¹ := by gcongr
      _ ≤ (1 + δ) * (1 + δ) := by gcongr
      _ = (1 + δ) ^ 2 := by ring
  have hRG_fix : ∀ x ∈ E, R (G x) = x := by
    intro x hx
    let e : E := ⟨x, hx⟩
    let y : F := ⟨G e, ⟨e, rfl⟩⟩
    have hy_eq : R y = R₀ y := hR_ext y
    have hR₀y : R₀ y = x := by
      change (eF.symm y : X) = x
      have hy_eF : y = eF e := rfl
      rw [hy_eF, eF.symm_apply_apply]
    exact hy_eq.trans hR₀y
  refine ⟨m, G, R, hG_norm, hR_bound, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu
    simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set u₀ : Y := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
  have hu₀_mem : u₀ ∈ closedBall (0 : Y) 1 := by
    simp [mem_closedBall, hu₀_norm]
  have hSu₀_mem : S u₀ ∈ ⋃ y ∈ t, ball y ε₀ := ht_cov ⟨u₀, hu₀_mem, rfl⟩
  simp only [mem_iUnion, mem_ball, dist_eq_norm] at hSu₀_mem
  obtain ⟨y, hyt, hy_dist⟩ := hSu₀_mem
  have hyE : y ∈ E := Submodule.subset_span hyt
  have hRGy : R (G y) = y := hRG_fix y hyE
  have hP_norm : ‖R.comp G‖ ≤ (1 + δ) ^ 2 := by
    calc ‖R.comp G‖ ≤ ‖R‖ * ‖G‖ := ContinuousLinearMap.opNorm_comp_le R G
      _ ≤ (1 + δ) ^ 2 * 1 := by gcongr
      _ = (1 + δ) ^ 2 := mul_one _
  have h_eq : (S - (R.comp G).comp S) u₀ = (S u₀ - y) - (R.comp G) (S u₀ - y) := by
    simp [map_sub, hRGy]
  have h_bound_u₀ : ‖(S - (R.comp G).comp S) u₀‖ ≤ η := by
    calc ‖(S - (R.comp G).comp S) u₀‖
        = ‖(S u₀ - y) - (R.comp G) (S u₀ - y)‖ := by rw [h_eq]
      _ ≤ ‖S u₀ - y‖ + ‖(R.comp G) (S u₀ - y)‖ := norm_sub_le _ _
      _ ≤ ‖S u₀ - y‖ + ‖R.comp G‖ * ‖S u₀ - y‖ := by
          gcongr
          exact (R.comp G).le_opNorm _
      _ = (1 + ‖R.comp G‖) * ‖S u₀ - y‖ := by ring
      _ ≤ (1 + (1 + δ) ^ 2) * ε₀ := by
          have h1 : 1 + ‖R.comp G‖ ≤ 1 + (1 + δ) ^ 2 := by linarith
          exact mul_le_mul h1 hy_dist.le (norm_nonneg _) hdenom_pos.le
      _ = η := by
          simp only [ε₀]
          field_simp [hdenom_pos.ne']
  have hu_eq : (S - (R.comp G).comp S) u = ‖u‖ • (S - (R.comp G).comp S) u₀ := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  rw [hu_eq, norm_smul, Real.norm_of_nonneg hu_pos.le]
  calc ‖u‖ * ‖(S - (R.comp G).comp S) u₀‖ ≤ ‖u‖ * η :=
        mul_le_mul_of_nonneg_left h_bound_u₀ hu_pos.le
    _ = η * ‖u‖ := mul_comm _ _

end CrossUniverseFactorization

section CrossUniverseCompactExtension

private lemma exists_extension_along_isometry_piLp_top {Y Z : Type v}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : Y →ₗᵢ[ℝ] Z) (m : ℕ) (T : Y →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ)) :
    ∃ H : Z →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ),
      H.comp ι.toContinuousLinearMap = T ∧ ‖H‖ ≤ ‖T‖ := by
  let p : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] p := ι.equivRange
  let Tp : p →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ) :=
    T.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hTp_norm : ‖Tp‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w ↦ ?_
    calc ‖Tp w‖ = ‖T (e.symm w)‖ := rfl
      _ ≤ ‖T‖ * ‖e.symm w‖ := T.le_opNorm _
      _ = ‖T‖ * ‖w‖ := by rw [e.symm.norm_map]
  obtain ⟨H, hH_ext, hH_norm⟩ := exists_extension_into_piLp_top p m Tp
  refine ⟨H, ?_, hH_norm.trans hTp_norm⟩
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hy_mem : ι y ∈ p := LinearMap.mem_range_self ι.toLinearMap y
  have hHy : H (⟨ι y, hy_mem⟩ : p) = Tp ⟨ι y, hy_mem⟩ := hH_ext ⟨ι y, hy_mem⟩
  have hey : e.symm ⟨ι y, hy_mem⟩ = y := e.symm_apply_apply y
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  change H (⟨ι y, hy_mem⟩ : p) = T y
  rw [hHy]
  dsimp only [Tp]
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hey]

/-- Single telescoping compact extension step across universes: given a linear isometry
`ι : Y →ₗᵢ[ℝ] Z` (`Y Z : Type v`), a compact operator `S : Y →L[ℝ] X` (`X : Type u`) with `X`
satisfying `HasAlmostBallIntersectionProperty X n` for all `n`, and `η, δ > 0`, there exists a
compact operator `U : Z →L[ℝ] X` with `‖U‖ ≤ (1 + δ) ^ 2 * ‖S‖` and
`‖S - U.comp ι.toContinuousLinearMap‖ ≤ η`. -/
lemma exists_telescoping_step_cross {Y Z : Type v} {X : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n)
    (ι : Y →ₗᵢ[ℝ] Z) (S : Y →L[ℝ] X) (hS : IsCompactOperator S)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ U : Z →L[ℝ] X, IsCompactOperator U ∧ ‖U‖ ≤ (1 + δ) ^ 2 * ‖S‖ ∧
      ‖S - U.comp ι.toContinuousLinearMap‖ ≤ η := by
  obtain ⟨m, G, R, hG_norm, hR_norm, happrox⟩ :=
    exists_finiteRank_factorization_cross hX S hS hη hδ
  obtain ⟨H, hH_ext, hH_norm⟩ :=
    exists_extension_along_isometry_piLp_top ι m (G.comp S)
  let U : Z →L[ℝ] X := R.comp H
  have _ : ProperSpace (PiLp ⊤ (fun _ : Fin m ↦ ℝ)) := FiniteDimensional.proper ℝ _
  have hR_comp : IsCompactOperator R := isCompactOperator_of_locallyCompactSpace_rng R
  have hU_comp : IsCompactOperator U := hR_comp.comp_clm H
  have hGS_norm : ‖G.comp S‖ ≤ ‖S‖ := by
    calc ‖G.comp S‖ ≤ ‖G‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le G S
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hG_norm (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  have hU_norm : ‖U‖ ≤ (1 + δ) ^ 2 * ‖S‖ := by
    calc ‖U‖ ≤ ‖R‖ * ‖H‖ := ContinuousLinearMap.opNorm_comp_le R H
      _ ≤ (1 + δ) ^ 2 * ‖G.comp S‖ := mul_le_mul hR_norm hH_norm (norm_nonneg H) (by positivity)
      _ ≤ (1 + δ) ^ 2 * ‖S‖ := mul_le_mul_of_nonneg_left hGS_norm (by positivity)
  have hU_ext : U.comp ι.toContinuousLinearMap = (R.comp G).comp S := by
    ext y
    have hy := congrArg (fun f : Y →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ) ↦ f y) hH_ext
    change R (H (ι y)) = R (G (S y))
    simpa [ContinuousLinearMap.comp_apply] using congrArg R hy
  refine ⟨U, hU_comp, hU_norm, ?_⟩
  rw [hU_ext]
  exact happrox

/-- Any real Banach space `X : Type u` satisfying the almost `(n, 2)`-ball intersection property
for every `n : ℕ` satisfies
`PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension.{u, v} X` across every domain
universe `v`. -/
theorem hasCompactOperatorExtension_of_forall_hasAlmostBallIntersectionProperty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n) :
    PaperLib.Analysis.Normed.L1Predual.HasCompactOperatorExtension.{u, v} X := by
  intro Y Z _ _ _ _ _ _ ι T hT ε hε
  by_cases hT0 : T = 0
  · refine ⟨0, isCompactOperator_zero, ?_, ?_⟩
    · ext y
      simp [hT0]
    · simp [hT0]
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  set c : ℝ := min ε 1
  have hc0 : 0 < c := lt_min hε zero_lt_one
  have hcε : c ≤ ε := min_le_left ε 1
  have hc1 : c ≤ 1 := min_le_right ε 1
  set δ : ℝ := c / 8
  set r : ℝ := c / 4
  have hδ : 0 < δ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hstep : ∀ (n : ℕ) (S : { f : Y →L[ℝ] X // IsCompactOperator f }),
      ∃ U : Z →L[ℝ] X, IsCompactOperator U ∧ ‖U‖ ≤ (1 + δ) ^ 2 * ‖S.1‖ ∧
        ‖S.1 - U.comp ι.toContinuousLinearMap‖ ≤ r ^ (n + 1) * ‖T‖ := fun n S ↦
    exists_telescoping_step_cross hX ι S.1 S.2 (by positivity) hδ
  choose U_of hU_of_comp hU_of_norm hU_of_approx using hstep
  let S : ℕ → { f : Y →L[ℝ] X // IsCompactOperator f } :=
    Nat.rec ⟨T, hT⟩ fun n Sn ↦
      ⟨Sn.1 - (U_of n Sn).comp ι.toContinuousLinearMap,
        Sn.2.sub ((hU_of_comp n Sn).comp_clm ι.toContinuousLinearMap)⟩
  let U : ℕ → Z →L[ℝ] X := fun n ↦ U_of n (S n)
  have hS0 : (S 0).1 = T := rfl
  have hS_succ : ∀ n, (S (n + 1)).1 = (S n).1 - (U n).comp ι.toContinuousLinearMap := fun _ ↦ rfl
  have hU_comp : ∀ n, IsCompactOperator (U n) := fun n ↦ hU_of_comp n (S n)
  have hU_norm : ∀ n, ‖U n‖ ≤ (1 + δ) ^ 2 * ‖(S n).1‖ := fun n ↦ hU_of_norm n (S n)
  have hS_norm : ∀ n, ‖(S n).1‖ ≤ r ^ n * ‖T‖ := by
    intro n
    cases n with
    | zero => simp [hS0]
    | succ k =>
      rw [hS_succ]
      exact hU_of_approx k (S k)
  have hU_bound : ∀ n, ‖U n‖ ≤ (1 + δ) ^ 2 * ‖T‖ * r ^ n := by
    intro n
    calc ‖U n‖ ≤ (1 + δ) ^ 2 * ‖(S n).1‖ := hU_norm n
      _ ≤ (1 + δ) ^ 2 * (r ^ n * ‖T‖) := by gcongr; exact hS_norm n
      _ = (1 + δ) ^ 2 * ‖T‖ * r ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ (1 + δ) ^ 2 * ‖T‖ * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hU_summable_norm : Summable (fun n ↦ ‖U n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hU_bound hgeom
  have hU_summable : Summable U := hU_summable_norm.of_norm
  let T_hat : Z →L[ℝ] X := ∑' n, U n
  have hT_hat_hasSum : HasSum U T_hat := hU_summable.hasSum
  have hT_hat_tendsto : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, U n) atTop (𝓝 T_hat) :=
    hT_hat_hasSum.tendsto_sum_nat
  have hsum_comp : ∀ N, IsCompactOperator ⇑(∑ n ∈ Finset.range N, U n) := by
    intro N
    induction N with
    | zero => simp [isCompactOperator_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (hU_comp N)
  have hT_hat_comp : IsCompactOperator T_hat :=
    isClosed_setOfPred_isCompactOperator.mem_of_tendsto hT_hat_tendsto
      (Eventually.of_forall hsum_comp)
  have htele : ∀ N, T - (∑ n ∈ Finset.range N, U n).comp ι.toContinuousLinearMap = (S N).1 := by
    intro N
    induction N with
    | zero => simp [hS0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.add_comp, ← sub_sub, ih, hS_succ]
  have hT_hat_ext : T_hat.comp ι.toContinuousLinearMap = T := by
    ext y
    have h1 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, U n) (ι y)) atTop (𝓝 (T_hat (ι y))) :=
      ((ContinuousLinearMap.apply ℝ X (ι y)).continuous.tendsto T_hat).comp hT_hat_tendsto
    have h2 : Tendsto (fun N ↦ ‖T y - (∑ n ∈ Finset.range N, U n) (ι y)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun N ↦ r ^ N * ‖T‖ * ‖y‖)
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · have htele_y : T y - (∑ n ∈ Finset.range N, U n) (ι y) = (S N).1 y := by
          have := congrArg (fun f : Y →L[ℝ] X ↦ f y) (htele N)
          simpa using this
        rw [htele_y]
        calc ‖(S N).1 y‖ ≤ ‖(S N).1‖ * ‖y‖ := (S N).1.le_opNorm y
          _ ≤ (r ^ N * ‖T‖) * ‖y‖ := by gcongr; exact hS_norm N
      · have hpow : Tendsto (fun N ↦ r ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        simpa using (hpow.mul_const ‖T‖).mul_const ‖y‖
    have h3 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, U n) (ι y)) atTop (𝓝 (T y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using h2
    exact tendsto_nhds_unique h1 h3
  have hT_hat_norm : ‖T_hat‖ ≤ (1 + ε) * ‖T‖ := by
    have hle1 : ‖T_hat‖ ≤ ∑' n, ‖U n‖ := norm_tsum_le_tsum_norm hU_summable_norm
    have hle2 : ∑' n, ‖U n‖ ≤ ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n :=
      hU_summable_norm.tsum_le_tsum hU_bound hgeom
    have hsum_val : ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n = (1 + δ) ^ 2 * ‖T‖ * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hfac : (1 + δ) ^ 2 * (1 - r)⁻¹ ≤ 1 + c := by
      have h1r : 0 < 1 - r := by linarith
      rw [mul_inv_le_iff₀ h1r]
      dsimp only [δ, r]
      nlinarith
    calc ‖T_hat‖ ≤ ∑' n, ‖U n‖ := hle1
      _ ≤ ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n := hle2
      _ = (1 + δ) ^ 2 * ‖T‖ * (1 - r)⁻¹ := hsum_val
      _ = ((1 + δ) ^ 2 * (1 - r)⁻¹) * ‖T‖ := by ring
      _ ≤ (1 + c) * ‖T‖ := by gcongr
      _ ≤ (1 + ε) * ‖T‖ := by gcongr
  exact ⟨T_hat, hT_hat_comp, hT_hat_ext, hT_hat_norm⟩

end CrossUniverseCompactExtension

end PaperLib.Analysis.L1Predual
