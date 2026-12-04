/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanIwasawaSplit
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Archimedean Unimodularity, Unipotent Scaling, and Modular Orthant Measure

Proves unimodularity of $\mathrm{GL}_m(\mathbb{k})$ and $U_m(\mathbb{k})$ over
$\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, computes the exact Borel modular scaling factor of
Haar measure on $U_m(\mathbb{k})$ under conjugation by positive diagonal matrices, and constructs
the modular-weighted simple-root orthant measure `archOrthantModMeasure F m`.

## Main declarations

- `conjUpperByDiag`, `conjUpperByDiag_coe`, `haar_upper_unimodular_and_scale`,
  `archOrthantModMeasure`, `archOrthantModMeasure_map_val`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField
open MeasureTheory hiding RightCosetQuotient
open _root_.NumberField.InfinitePlace _root_.NumberField.mixedEmbedding Set TopologicalSpace
open Topology TauCeti
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

private noncomputable local instance instFintypeIsRealAUH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

private noncomputable local instance instFintypeIsComplexAUH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

private noncomputable local instance instSecondCountableComplexAUH : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

section UnimodularAndOrthantMeasure

lemma isOpenPosMeasure_map_homeo {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] (h : X ≃ₜ Y) :
    (μ.map h).IsOpenPosMeasure :=
  ⟨fun U hU ⟨y, hy⟩ ↦ by
    rw [Measure.map_apply h.continuous.measurable hU.measurableSet]
    exact ((hU.preimage h.continuous).measure_pos μ
      ⟨h.symm y, by simpa using hy⟩).ne'⟩

lemma sigmaFinite_map_homeo {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [SigmaFinite μ] (h : X ≃ₜ Y) :
    SigmaFinite (μ.map h) := by
  let B : ℕ → Set X := spanningSets μ
  have hB_m : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets μ
  have hB_lt : ∀ n, μ (B n) < ⊤ := measure_spanningSets_lt_top μ
  have hB_cov : ⋃ n, B n = Set.univ := iUnion_spanningSets μ
  refine ⟨⟨⟨fun n ↦ h.symm ⁻¹' B n, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hm : MeasurableSet (h.symm ⁻¹' B n) :=
      (hB_m n).preimage h.symm.continuous.measurable
    rw [Measure.map_apply h.continuous.measurable hm]
    have hpre : h ⁻¹' (h.symm ⁻¹' B n) = B n := by
      ext x
      simp
    rw [hpre]
    exact hB_lt n
  · rw [← Set.preimage_iUnion, hB_cov, Set.preimage_univ]

private lemma posOrthant_eq_univ_pi_aux (d : ℕ) :
    posOrthant d = Set.univ.pi fun _ : Fin d ↦ Set.Ioi (0 : ℝ) :=
  Set.ext fun _ ↦ by simp [posOrthant_def]

lemma isMulRightInvariant_haar_gl_rclike (𝕜 : Type*) [RCLike 𝕜]
    [SecondCountableTopology 𝕜] [BorelSpace 𝕜] (m : ℕ)
    (μ : Measure (GL (Fin m) 𝕜)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have _ := locallyCompactSpace_gl_rclike 𝕜 m
  have _ := secondCountable_gl_rclike 𝕜 m
  have _ := borelSpace_gl_rclike 𝕜 m
  let G := GL (Fin m) 𝕜
  let rmul (g : G) : G ≃ₜ G := Homeomorph.mulRight g
  have hleft_rmul : ∀ g : G, (μ.map (rmul g)).IsMulLeftInvariant := fun g ↦
    ⟨fun h ↦ by
      rw [Measure.map_map (continuous_const_mul h).measurable (rmul g).continuous.measurable,
        show ((h * ·) ∘ rmul g) = (rmul g ∘ (h * ·)) from funext fun x ↦ (mul_assoc h x g).symm,
        ← Measure.map_map (rmul g).continuous.measurable (continuous_const_mul h).measurable,
        map_mul_left_eq_self]⟩
  have hfin_rmul : ∀ g : G, IsFiniteMeasureOnCompacts (μ.map (rmul g)) := fun g ↦
    isFiniteMeasureOnCompacts_map_homeo μ (rmul g)
  let Δ (g : G) : ℝ≥0 :=
    have _ := hleft_rmul g
    have _ := hfin_rmul g
    Measure.haarScalarFactor (μ.map (rmul g)) μ
  have hΔ_eq : ∀ g : G, μ.map (rmul g) = Δ g • μ := fun g ↦ by
    have _ := hleft_rmul g
    have _ := hfin_rmul g
    exact Measure.isMulLeftInvariant_eq_smul (μ.map (rmul g)) μ
  let K₀ : PositiveCompacts G := Classical.arbitrary _
  have hK₀_pos : μ K₀ ≠ 0 :=
    ((isOpen_interior.measure_pos μ K₀.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne'
  have hK₀_lt : μ K₀ ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have hcancel : ∀ a b : ℝ≥0, (a : ℝ≥0∞) • μ = (b : ℝ≥0∞) • μ → a = b := fun a b hab ↦ by
    have hev := congrArg (fun ν : Measure G ↦ ν K₀) hab
    simp only [_root_.smul_apply, smul_eq_mul] at hev
    exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hK₀_pos hK₀_lt).mp hev)
  have hΔ_one : Δ 1 = 1 := hcancel _ _ <| by
    rw [← ENNReal.smul_def, ← hΔ_eq 1, ENNReal.coe_one, one_smul]
    have hid : (rmul 1 : G → G) = id := funext fun x ↦ mul_one x
    rw [hid, Measure.map_id]
  have hΔ_mul : ∀ g₁ g₂ : G, Δ (g₁ * g₂) = Δ g₁ * Δ g₂ := fun g₁ g₂ ↦ hcancel _ _ <| by
    have hcomp : (rmul (g₁ * g₂) : G → G) = rmul g₂ ∘ rmul g₁ :=
      funext fun x ↦ (mul_assoc x g₁ g₂).symm
    have hmap : μ.map (rmul (g₁ * g₂)) = (μ.map (rmul g₁)).map (rmul g₂) := by
      rw [hcomp, ← Measure.map_map (rmul g₂).continuous.measurable (rmul g₁).continuous.measurable]
    rw [← ENNReal.smul_def, ← hΔ_eq (g₁ * g₂), hmap, hΔ_eq g₁,
      Measure.map_smul _ (rmul g₂).continuous.measurable.aemeasurable, hΔ_eq g₂,
      smul_smul, mul_comm (Δ g₁) (Δ g₂), ENNReal.smul_def]
  have hΔ_pos : ∀ g : G, Δ g ≠ 0 := fun g hg ↦ by
    have h1 := hΔ_mul g g⁻¹
    rw [mul_inv_cancel, hΔ_one, hg, zero_mul] at h1
    exact one_ne_zero h1
  let θ_hom : G ≃* G :=
    { toFun g := (transposeGL g)⁻¹
      invFun g := (transposeGL g)⁻¹
      left_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ rfl
      right_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ rfl
      map_mul' g₁ g₂ := by
        have ht : transposeGL (g₁ * g₂) = transposeGL g₂ * transposeGL g₁ :=
          Units.ext (Matrix.transpose_mul g₁.val g₂.val)
        rw [ht, _root_.mul_inv_rev] }
  let θ : G ≃ₜ G :=
    { toEquiv := θ_hom.toEquiv
      continuous_toFun := continuous_inv.comp <| Units.continuous_iff.mpr
        ⟨continuous_matrix fun i j ↦ Units.continuous_val.matrix_elem j i,
         continuous_matrix fun i j ↦ (Units.continuous_val.comp continuous_inv).matrix_elem j i⟩
      continuous_invFun := continuous_inv.comp <| Units.continuous_iff.mpr
        ⟨continuous_matrix fun i j ↦ Units.continuous_val.matrix_elem j i,
         continuous_matrix fun i j ↦ (Units.continuous_val.comp continuous_inv).matrix_elem j i⟩ }
  have hθ_inv : ∀ x : G, θ_hom (θ_hom x) = x := θ_hom.left_inv
  have hθ_left : (μ.map θ).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (continuous_const_mul g).measurable θ.continuous.measurable,
      show ((g * ·) ∘ θ) = (θ ∘ (θ g * ·)) from funext fun x ↦ by
        change g * θ_hom x = θ_hom (θ_hom g * x)
        rw [map_mul, hθ_inv],
      ← Measure.map_map θ.continuous.measurable (continuous_const_mul (θ g)).measurable,
      map_mul_left_eq_self]⟩
  have hθ_fin : IsFiniteMeasureOnCompacts (μ.map θ) :=
    isFiniteMeasureOnCompacts_map_homeo μ θ
  let cθ : ℝ≥0 := Measure.haarScalarFactor (μ.map θ) μ
  have hcθ_eq : μ.map θ = cθ • μ := Measure.isMulLeftInvariant_eq_smul (μ.map θ) μ
  have hcθ_pos : cθ ≠ 0 := fun hc0 ↦ by
    have h2 := congrArg (fun ν : Measure G ↦ ν K₀) hcθ_eq
    rw [Measure.map_apply θ.continuous.measurable K₀.isCompact.isClosed.measurableSet, hc0,
      zero_smul] at h2
    simp only [FunLike.coe_zero, Pi.zero_apply] at h2
    obtain ⟨x₀, hx₀⟩ := K₀.interior_nonempty
    have hopen : IsOpen (θ ⁻¹' interior (K₀ : Set G)) := isOpen_interior.preimage θ.continuous
    have hpos : 0 < μ (θ ⁻¹' interior (K₀ : Set G)) :=
      hopen.measure_pos μ ⟨θ.symm x₀, by simp [hx₀]⟩
    have hle : μ (θ ⁻¹' interior (K₀ : Set G)) ≤ μ (θ ⁻¹' (K₀ : Set G)) :=
      measure_mono (Set.preimage_mono interior_subset)
    exact hpos.ne' (le_antisymm (h2 ▸ hle) _root_.zero_le)
  have hΔ_θ : ∀ g : G, Δ (θ g) = Δ g := fun g ↦ by
    have hlhs : (μ.map θ).map (rmul (θ g)) = (cθ * Δ (θ g)) • μ := by
      rw [hcθ_eq, Measure.map_smul _ (rmul (θ g)).continuous.measurable.aemeasurable,
        hΔ_eq (θ g), smul_smul]
    have hrhs : (μ.map θ).map (rmul (θ g)) = (Δ g * cθ) • μ := by
      have hm1 : (μ.map θ).map (rmul (θ g)) = μ.map (rmul (θ g) ∘ θ) :=
        Measure.map_map (rmul (θ g)).continuous.measurable θ.continuous.measurable
      have hm2 : (μ.map (rmul g)).map θ = μ.map (θ ∘ rmul g) :=
        Measure.map_map θ.continuous.measurable (rmul g).continuous.measurable
      have hfn : (rmul (θ g) ∘ θ) = (θ ∘ rmul g) := funext fun x ↦ (θ_hom.map_mul x g).symm
      rw [hm1, hfn, ← hm2, hΔ_eq g, Measure.map_smul _ θ.continuous.measurable.aemeasurable,
        hcθ_eq, smul_smul]
    exact mul_left_cancel₀ hcθ_pos (hcancel _ _ (by
      rw [← ENNReal.smul_def, ← ENNReal.smul_def, ← hlhs, hrhs, mul_comm]))
  have hΔ_diag : ∀ d : Fin m → 𝕜ˣ, Δ (AutomorphicForm.diagonalGL d) = 1 := fun d ↦ by
    let dg := AutomorphicForm.diagonalGL d
    have hθd : θ dg = dg⁻¹ :=
      Units.ext <| Matrix.ext fun i j ↦ by
        change ((transposeGL dg)⁻¹).val i j = (dg⁻¹).val i j
        have ht : transposeGL dg = dg :=
          Units.ext <| Matrix.ext fun a b ↦ by
            change dg.val b a = dg.val a b
            rw [coe_diagonalGL]
            by_cases hab : a = b
            · subst hab; rfl
            · rw [Matrix.diagonal_apply_ne _ (Ne.symm hab), Matrix.diagonal_apply_ne _ hab]
        rw [ht]
    have h1 := hΔ_θ dg
    rw [hθd] at h1
    have h2 := hΔ_mul dg dg⁻¹
    rw [mul_inv_cancel, hΔ_one, h1] at h2
    have hsq : Δ dg * Δ dg = 1 := by simpa using h2.symm
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hgt' : 1 < Δ dg := not_le.mp hgt
      have hlt : (1 : ℝ≥0) * 1 < Δ dg * Δ dg :=
        mul_lt_mul'' hgt' hgt' zero_le_one zero_le_one
      simp [hsq] at hlt
    · by_contra hlt
      have hlt' : Δ dg < 1 := not_le.mp hlt
      have hgt : Δ dg * Δ dg < (1 : ℝ≥0) * 1 :=
        mul_lt_mul'' hlt' hlt' _root_.zero_le _root_.zero_le
      simp [hsq] at hgt
  have hΔ_transv : ∀ {i j : Fin m} (hij : i ≠ j) (c : 𝕜), Δ (transvectionGL hij c) = 1 :=
    fun {i j} hij c ↦ by
      classical
      let u2 : 𝕜ˣ := Units.mk0 (2 : 𝕜) two_ne_zero
      let f_d : Fin m → 𝕜ˣ := Function.update 1 i u2
      let d : G := AutomorphicForm.diagonalGL f_d
      have hconj : d * transvectionGL hij c * d⁻¹ =
          transvectionGL hij c * transvectionGL hij c := by
        apply Units.ext
        change (d.val * Matrix.transvection i j c) * (d⁻¹).val =
          Matrix.transvection i j c * Matrix.transvection i j c
        rw [Matrix.transvection_mul_transvection_same i j hij, ← two_mul]
        ext a b
        have hd_val : d.val = Matrix.diagonal fun l ↦ (f_d l : 𝕜) := coe_diagonalGL f_d
        have hdi_val : (d⁻¹).val = Matrix.diagonal fun l ↦ (((f_d l)⁻¹ : 𝕜ˣ) : 𝕜) := by
          dsimp only [d]
          rw [SiegelDecay.diagonalGL_inv, coe_diagonalGL]
        rw [hd_val, hdi_val, Matrix.transvection, Matrix.transvection,
          Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Matrix.add_apply, Matrix.single_apply]
        by_cases hi : i = a
        · subst hi
          by_cases hj : j = b
          · subst hj
            simp only [Matrix.one_apply_ne hij, zero_add, and_self, ↓reduceIte, f_d,
              Function.update_self, Function.update_of_ne hij.symm, Pi.one_apply, inv_one,
              Units.val_one, mul_one, u2, Units.val_mk0]
          · simp only [hj, and_false, ↓reduceIte, add_zero, f_d, Function.update_self]
            by_cases hab : i = b
            · subst hab
              simp only [Matrix.one_apply_eq, Function.update_self, mul_one]
              exact Units.mul_inv u2
            · simp [Matrix.one_apply_ne hab]
        · simp only [hi, false_and, ↓reduceIte, add_zero, f_d,
            Function.update_of_ne (Ne.symm hi), Pi.one_apply, Units.val_one, one_mul]
          by_cases hab : a = b
          · subst hab
            simp [Function.update_of_ne (Ne.symm hi)]
          · simp [Matrix.one_apply_ne hab]
      have hd_inv : Δ d⁻¹ = 1 := by
        have h := hΔ_mul d d⁻¹
        rw [mul_inv_cancel, hΔ_one, hΔ_diag, one_mul] at h
        exact h.symm
      have hm := congrArg Δ hconj
      rw [hΔ_mul, hΔ_mul, hΔ_mul, hΔ_diag, hd_inv, one_mul, mul_one] at hm
      have hm' : Δ (transvectionGL hij c) * 1 =
          Δ (transvectionGL hij c) * Δ (transvectionGL hij c) := by simpa using hm
      exact (mul_left_cancel₀ (hΔ_pos _) hm').symm
  let kerΔ : Subgroup G :=
    { carrier := {g | Δ g = 1}
      one_mem' := hΔ_one
      mul_mem' {a b} ha hb := by change Δ (a * b) = 1; rw [hΔ_mul, ha, hb, one_mul]
      inv_mem' {a} ha := by
        have h := hΔ_mul a a⁻¹
        rw [mul_inv_cancel, hΔ_one, ha, one_mul] at h
        exact h.symm }
  have hle : elementaryTransvectionDiagSubgroup m 𝕜 ≤ kerΔ := by
    refine (Subgroup.closure_le kerΔ).mpr ?_
    rintro g (⟨d, rfl⟩ | ⟨i, j, hij, c, rfl⟩)
    · exact hΔ_diag d
    · exact hΔ_transv hij c
  have htop : kerΔ = ⊤ := top_unique (elementaryTransvectionDiagSubgroup_eq_top m 𝕜 ▸ hle)
  refine ⟨fun g ↦ ?_⟩
  have hmem : g ∈ kerΔ := htop ▸ Subgroup.mem_top g
  have hg1 : Δ g = 1 := hmem
  change μ.map (rmul g) = μ
  rw [hΔ_eq g, hg1, one_smul]

private abbrev upperStrictIdx (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

private def strictUpperNilMat {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (x : upperStrictIdx m → 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ if h : i < j then x ⟨(i, j), h⟩ else 0

private lemma strictUpperNilMat_pow_zero_of_ge {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (x : upperStrictIdx m → 𝕜) :
    ∀ (k : ℕ) (i j : Fin m), j.1 < i.1 + k → (strictUpperNilMat x ^ k) i j = 0
  | 0, i, j, h => by
      have hne : i ≠ j := fun heq ↦ by subst heq; omega
      rw [pow_zero, Matrix.one_apply_ne hne]
  | 1, i, j, h => by
      rw [pow_one]
      dsimp only [strictUpperNilMat, Matrix.of_apply]
      have hnl : ¬ i < j := by rw [Fin.lt_def]; omega
      simp [hnl]
  | k + 1, i, j, h => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlj : l < j
      · have hil : l.1 < i.1 + k := by
          have : l.1 < j.1 := hlj
          omega
        rw [strictUpperNilMat_pow_zero_of_ge x k i l hil, zero_mul]
      · dsimp only [strictUpperNilMat, Matrix.of_apply]
        simp [hlj]

/-- Coordinate homeomorphism between `upperUnitriangularGroup (Fin m) 𝕜` and upper entries. -/
def upperCoordHomeo (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    upperUnitriangularGroup (Fin m) 𝕜 ≃ₜ ({p : Fin m × Fin m // p.1 < p.2} → 𝕜) where
  toFun u p := (u : GL (Fin m) 𝕜).val p.1.1 p.1.2
  invFun x := by
    let N := strictUpperNilMat x
    have hNm0 : N ^ m = 0 := Matrix.ext fun i j ↦
      strictUpperNilMat_pow_zero_of_ge x m i j (by have := j.isLt; omega)
    have hNm : (-N) ^ m = 0 := by rw [neg_pow, hNm0, mul_zero]
    let invM : Matrix (Fin m) (Fin m) 𝕜 := ∑ k ∈ Finset.range m, (-N) ^ k
    have hmul_r : (1 + N) * invM = 1 := by
      have htel : ∀ d : ℕ, (1 - (-N)) * (∑ k ∈ Finset.range d, (-N) ^ k) = 1 - (-N) ^ d := by
        intro d
        induction d with
        | zero => simp
        | succ r ihr =>
            rw [Finset.sum_range_succ, mul_add, ihr, sub_mul, one_mul, ← pow_succ']
            abel
      simpa [sub_neg_eq_add, invM, hNm] using htel m
    have hmul_l : invM * (1 + N) = 1 := by
      have hcomm : Commute (1 + N) invM :=
        (Commute.one_left _).add_left (Commute.sum_right _ _ _ fun k _ ↦
          (Commute.neg_right (Commute.refl N)).pow_right k)
      exact hcomm.symm.eq.trans hmul_r
    refine ⟨⟨1 + N, invM, hmul_r, hmul_l⟩, ?_⟩
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · have hnl : ¬ i < j := not_lt_of_gt hji
      change (1 : Matrix (Fin m) (Fin m) 𝕜) i j + N i j = 0
      rw [Matrix.one_apply_ne (show i ≠ j from hji.ne')]
      simp [N, strictUpperNilMat, hnl]
    · simp [N, strictUpperNilMat]
  left_inv u := by
    have hu := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
    rw [Matrix.isUpperUnitriangular_def] at hu
    apply Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
    change (1 + strictUpperNilMat (fun p ↦ (u : GL (Fin m) 𝕜).val p.1.1 p.1.2)) i j =
      (u : GL (Fin m) 𝕜).val i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [strictUpperNilMat, hij, Matrix.one_apply_ne hij.ne]
    · change (1 : Matrix (Fin m) (Fin m) 𝕜) i i + _ = _; rw [hu.2 i]; simp [strictUpperNilMat]
    · have hnl : ¬ i < j := not_lt_of_gt hji
      simp [strictUpperNilMat, hnl, Matrix.one_apply_ne hji.ne', hu.1 hji]
  right_inv x := funext fun p ↦ by
    change (1 + strictUpperNilMat x) p.1.1 p.1.2 = x p
    simp [strictUpperNilMat, p.2, Matrix.one_apply_ne p.2.ne]
  continuous_toFun := continuous_pi fun p ↦
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem p.1.1 p.1.2
  continuous_invFun := by
    have hN_cont : Continuous (strictUpperNilMat (𝕜 := 𝕜) (m := m)) :=
      continuous_matrix fun i j ↦ by
        dsimp only [strictUpperNilMat, Matrix.of_apply]
        split_ifs with h
        · exact continuous_apply (⟨(i, j), h⟩ : upperStrictIdx m)
        · exact continuous_const
    refine Continuous.subtype_mk
      ((Units.continuous_iff (X := upperStrictIdx m → 𝕜)
        (M := Matrix (Fin m) (Fin m) 𝕜)).mpr ⟨?_, ?_⟩) _
    · exact continuous_const.add hN_cont
    · exact continuous_finsetSum (Finset.range m)
        (f := fun k x ↦ (-strictUpperNilMat x) ^ k) fun k _ ↦ hN_cont.neg.pow k

/-- Conjugation of an upper-unitriangular matrix $u \in U_m(\mathbb{k})$ by a positive real
diagonal matrix $\mathrm{diag}(d_0, \dots, d_{m - 1})$. -/
@[expose] def conjUpperByDiag {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (u : upperUnitriangularGroup (Fin m) 𝕜) : upperUnitriangularGroup (Fin m) 𝕜 :=
  let a : GL (Fin m) 𝕜 := Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜)
    (AutomorphicForm.diagonalGL fun i ↦ Units.mk0 (d i) (hd i).ne')
  ⟨a * (u : GL (Fin m) 𝕜) * a⁻¹, by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    have hu := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
    rw [Matrix.isUpperUnitriangular_def] at hu
    have ha_val : a.val = Matrix.diagonal fun i ↦ (d i : 𝕜) := by
      ext i j
      dsimp only [a]
      rw [Matrix.GeneralLinearGroup.val_map_apply, coe_diagonalGL, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hai_val : (a⁻¹).val = Matrix.diagonal fun i ↦ ((d i)⁻¹ : 𝕜) := by
      ext i j
      dsimp only [a]
      rw [← map_inv, Matrix.GeneralLinearGroup.val_map_apply, SiegelDecay.diagonalGL_inv,
        coe_diagonalGL, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · change (a.val * (u : GL (Fin m) 𝕜).val * (a⁻¹).val) i j = 0
      rw [ha_val, hai_val, Matrix.mul_diagonal, Matrix.diagonal_mul, hu.1 hji, mul_zero, zero_mul]
    · change (a.val * (u : GL (Fin m) 𝕜).val * (a⁻¹).val) i i = 1
      rw [ha_val, hai_val, Matrix.mul_diagonal, Matrix.diagonal_mul, hu.2 i, mul_one]
      exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hd i).ne')⟩

/-- Coercion of `conjUpperByDiag d hd u` to `GL (Fin m) 𝕜`. -/
@[simp] theorem conjUpperByDiag_coe {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (u : upperUnitriangularGroup (Fin m) 𝕜) :
    (conjUpperByDiag d hd u : GL (Fin m) 𝕜) =
      Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜)
          (AutomorphicForm.diagonalGL fun i ↦ Units.mk0 (d i) (hd i).ne') *
        (u : GL (Fin m) 𝕜) *
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜)
          (AutomorphicForm.diagonalGL fun i ↦ Units.mk0 (d i) (hd i).ne'))⁻¹ := by
  rfl

private lemma strictUpperNilMat_add {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (x y : upperStrictIdx m → 𝕜) :
    strictUpperNilMat (x + y) = strictUpperNilMat x + strictUpperNilMat y :=
  Matrix.ext fun i j ↦ by
    dsimp only [strictUpperNilMat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero 0).symm

private lemma strictUpperNilMat_smul {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (r : ℝ) (x : upperStrictIdx m → 𝕜) :
    strictUpperNilMat (r • x) = r • strictUpperNilMat x :=
  Matrix.ext fun i j ↦ by
    dsimp only [strictUpperNilMat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
    split_ifs
    · rfl
    · exact (smul_zero r).symm

/-- Unimodularity and exact diagonal conjugation scaling of Haar measure on
`upperUnitriangularGroup (Fin m) 𝕜` for $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem haar_upper_unimodular_and_scale (𝕜 : Type*) [RCLike 𝕜]
    [SecondCountableTopology 𝕜] [BorelSpace 𝕜] (m : ℕ) :
    ∃ μU : Measure (upperUnitriangularGroup (Fin m) 𝕜),
      μU.IsHaarMeasure ∧ μU.IsMulRightInvariant ∧
      ∀ (d : Fin m → ℝ) (hd : ∀ i, 0 < d i),
        μU.map (conjUpperByDiag d hd) =
          ENNReal.ofReal ((∏ p : {p : Fin m × Fin m // p.1 < p.2},
            ((d p.1.1 / d p.1.2) ^ (Module.finrank ℝ 𝕜)))⁻¹) • μU := by
  have _ := secondCountable_gl_rclike 𝕜 m
  have _ := borelSpace_gl_rclike 𝕜 m
  let V := upperStrictIdx m → 𝕜
  have _ : Countable (upperStrictIdx m) := Finite.to_countable
  have _ : ProperSpace 𝕜 := @FiniteDimensional.proper_rclike 𝕜 𝕜 _ _ _ inferInstance
  let μ0 : Measure 𝕜 := Measure.addHaar
  let μV : Measure V := Measure.pi fun _ ↦ μ0
  have _ : μV.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : upperStrictIdx m ↦ μ0
  let H := upperCoordHomeo 𝕜 m
  let μU : Measure (upperUnitriangularGroup (Fin m) 𝕜) := μV.map H.symm
  have hlin_det_one : ∀ (T : upperUnitriangularGroup (Fin m) 𝕜 → (V →ₗ[ℝ] V)),
      Continuous (fun u ↦ LinearMap.det (T u)) →
      T 1 = LinearMap.id →
      (∀ (ε : ℝ), 0 < ε → ∀ (u : upperUnitriangularGroup (Fin m) 𝕜),
        ∃ (S : V ≃ₗ[ℝ] V) (u_ε : upperUnitriangularGroup (Fin m) 𝕜),
          (∀ p : upperStrictIdx m, H u_ε p = (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) • H u p) ∧
          T u_ε = S.toLinearMap.comp ((T u).comp S.symm.toLinearMap)) →
      ∀ u, LinearMap.det (T u) = 1 := by
    intro T hT_cont hT1 hscale u
    have hconst : ∀ n : ℕ, LinearMap.det (T u) =
        LinearMap.det (T (H.symm fun p ↦ (((n : ℝ) + 2)⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • H u p)) :=
      fun n ↦ by
        have hpos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        obtain ⟨S, u_ε, hu_ε, hconj⟩ := hscale _ hpos u
        have heq_u : u_ε = H.symm fun p ↦ (((n : ℝ) + 2)⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • H u p :=
          H.injective <| (funext hu_ε).trans (H.apply_symm_apply _).symm
        rw [← heq_u, hconj, LinearMap.det_comp, LinearMap.det_comp,
          show LinearMap.det S.toLinearMap * (LinearMap.det (T u) *
            LinearMap.det S.symm.toLinearMap) =
            LinearMap.det (T u) * (LinearMap.det S.toLinearMap *
              LinearMap.det S.symm.toLinearMap) by ring,
          ← LinearMap.det_comp, S.comp_symm, LinearMap.det_id, mul_one]
    have htend_arg : Tendsto (fun n : ℕ ↦
        H.symm fun p : upperStrictIdx m ↦ (((n : ℝ) + 2)⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • H u p)
        atTop (𝓝 1) := by
      have h1 : (1 : upperUnitriangularGroup (Fin m) 𝕜) = H.symm 0 :=
        H.injective <| (funext fun p ↦ Matrix.one_apply_ne p.2.ne).trans (H.apply_symm_apply 0).symm
      rw [h1]
      refine H.symm.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun p ↦ ?_)
      have hexp_pos : 1 ≤ p.1.2.1 - p.1.1.1 := by have := p.2; rw [Fin.lt_def] at this; omega
      have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ ^ (p.1.2.1 - p.1.1.1)) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 0 ^ (p.1.2.1 - p.1.1.1) by rw [zero_pow (by omega)]]
        exact (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).pow _
      simpa using ht0.smul_const (H u p)
    have htend_det := hT_cont.continuousAt.tendsto.comp htend_arg
    rw [Function.comp_def] at htend_det
    simp_rw [← hconst] at htend_det
    rw [hT1, LinearMap.det_id] at htend_det
    exact tendsto_nhds_unique tendsto_const_nhds htend_det
  let TL (u₀ : upperUnitriangularGroup (Fin m) 𝕜) : V →ₗ[ℝ] V :=
    { toFun x p := ((u₀ : GL (Fin m) 𝕜).val * strictUpperNilMat x) p.1.1 p.1.2
      map_add' x y := funext fun p ↦ by
        rw [strictUpperNilMat_add, mul_add, Matrix.add_apply, Pi.add_apply]
      map_smul' r x := funext fun p ↦ by
        rw [RingHom.id_apply, strictUpperNilMat_smul, Matrix.mul_smul, Matrix.smul_apply,
          Pi.smul_apply] }
  let TR (u₀ : upperUnitriangularGroup (Fin m) 𝕜) : V →ₗ[ℝ] V :=
    { toFun x p := (strictUpperNilMat x * (u₀ : GL (Fin m) 𝕜).val) p.1.1 p.1.2
      map_add' x y := funext fun p ↦ by
        rw [strictUpperNilMat_add, add_mul, Matrix.add_apply, Pi.add_apply]
      map_smul' r x := funext fun p ↦ by
        rw [RingHom.id_apply, strictUpperNilMat_smul, Matrix.smul_mul, Matrix.smul_apply,
          Pi.smul_apply] }
  have hscale_common : ∀ (ε : ℝ), 0 < ε → ∀ (u₀ : upperUnitriangularGroup (Fin m) 𝕜),
      ∃ (S : V ≃ₗ[ℝ] V) (u_ε : upperUnitriangularGroup (Fin m) 𝕜),
        (∀ p : upperStrictIdx m, H u_ε p = (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) • H u₀ p) ∧
        TL u_ε = S.toLinearMap.comp ((TL u₀).comp S.symm.toLinearMap) ∧
        TR u_ε = S.toLinearMap.comp ((TR u₀).comp S.symm.toLinearMap) := by
    intro ε hε u₀
    let S : V ≃ₗ[ℝ] V :=
      { toFun x p := (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) • x p
        map_add' x y := funext fun p ↦ smul_add _ _ _
        map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _
        invFun x p := (ε⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • x p
        left_inv x := funext fun p ↦ by
          dsimp only
          rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_smul]
        right_inv x := funext fun p ↦ by
          dsimp only
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_smul] }
    let u_ε := H.symm (S (H u₀))
    have hu_ε_H : H u_ε = S (H u₀) := H.apply_symm_apply _
    have hd_rel : ∀ {i j l : Fin m}, i.1 ≤ l.1 → l.1 ≤ j.1 →
        (ε ^ (j.1 - i.1) : ℝ) = (ε ^ (l.1 - i.1) : ℝ) * (ε ^ (j.1 - l.1) : ℝ) :=
      fun {i j l} hil hlj ↦ by rw [← pow_add, show l.1 - i.1 + (j.1 - l.1) = j.1 - i.1 by omega]
    refine ⟨S, u_ε, fun p ↦ congrFun hu_ε_H p,
      LinearMap.ext fun x ↦ funext fun p ↦ ?_,
      LinearMap.ext fun x ↦ funext fun p ↦ ?_⟩
    · change ((u_ε : GL (Fin m) 𝕜).val * strictUpperNilMat x) p.1.1 p.1.2 =
        (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
          ((u₀ : GL (Fin m) 𝕜).val * strictUpperNilMat (S.symm x)) p.1.1 p.1.2
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hu0 := TauCeti.UpperUnitriangularGroup.mem_iff.mp u₀.2
      rw [Matrix.isUpperUnitriangular_def] at hu0
      have huε := TauCeti.UpperUnitriangularGroup.mem_iff.mp u_ε.2
      rw [Matrix.isUpperUnitriangular_def] at huε
      by_cases hlp : l < p.1.2
      · rcases lt_trichotomy p.1.1 l with hpl | hpl | hlp'
        · have hp1 : (u_ε : GL (Fin m) 𝕜).val p.1.1 l =
              (ε ^ (l.1 - p.1.1.1) : ℝ) • (u₀ : GL (Fin m) 𝕜).val p.1.1 l :=
            congrFun hu_ε_H ⟨(p.1.1, l), hpl⟩
          rw [hp1]
          simp only [strictUpperNilMat, Matrix.of_apply, hlp, ↓reduceDIte]
          change (((ε ^ (l.1 - p.1.1.1) : ℝ) • (u₀ : GL (Fin m) 𝕜).val p.1.1 l) *
              x ⟨(l, p.1.2), hlp⟩) =
            (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
              ((u₀ : GL (Fin m) 𝕜).val p.1.1 l *
                ((ε⁻¹ ^ (p.1.2.1 - l.1) : ℝ) • x ⟨(l, p.1.2), hlp⟩))
          rw [hd_rel (le_of_lt hpl) (le_of_lt hlp), Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, smul_smul, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hε.ne', one_pow, mul_one]
        · subst hpl
          rw [hu0.2 p.1.1, huε.2 p.1.1, one_mul, one_mul]
          simp only [strictUpperNilMat, Matrix.of_apply, hlp, ↓reduceDIte]
          change x ⟨(p.1.1, p.1.2), hlp⟩ =
            (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
              ((ε⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • x ⟨(p.1.1, p.1.2), hlp⟩)
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_smul]
        · rw [hu0.1 hlp', huε.1 hlp', zero_mul, zero_mul, smul_zero]
      · simp [strictUpperNilMat, hlp]
    · change (strictUpperNilMat x * (u_ε : GL (Fin m) 𝕜).val) p.1.1 p.1.2 =
        (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
          (strictUpperNilMat (S.symm x) * (u₀ : GL (Fin m) 𝕜).val) p.1.1 p.1.2
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hu0 := TauCeti.UpperUnitriangularGroup.mem_iff.mp u₀.2
      rw [Matrix.isUpperUnitriangular_def] at hu0
      have huε := TauCeti.UpperUnitriangularGroup.mem_iff.mp u_ε.2
      rw [Matrix.isUpperUnitriangular_def] at huε
      by_cases hpl : p.1.1 < l
      · rcases lt_trichotomy l p.1.2 with hlp | hlp | hpl'
        · have hp1 : (u_ε : GL (Fin m) 𝕜).val l p.1.2 =
              (ε ^ (p.1.2.1 - l.1) : ℝ) • (u₀ : GL (Fin m) 𝕜).val l p.1.2 :=
            congrFun hu_ε_H ⟨(l, p.1.2), hlp⟩
          rw [hp1]
          simp only [strictUpperNilMat, Matrix.of_apply, hpl, ↓reduceDIte]
          change (x ⟨(p.1.1, l), hpl⟩ *
              ((ε ^ (p.1.2.1 - l.1) : ℝ) • (u₀ : GL (Fin m) 𝕜).val l p.1.2)) =
            (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
              (((ε⁻¹ ^ (l.1 - p.1.1.1) : ℝ) • x ⟨(p.1.1, l), hpl⟩) *
                (u₀ : GL (Fin m) 𝕜).val l p.1.2)
          rw [hd_rel (le_of_lt hpl) (le_of_lt hlp), mul_comm (ε ^ _) (ε ^ _),
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hε.ne', one_pow, mul_one]
        · subst hlp
          rw [hu0.2 p.1.2, huε.2 p.1.2, mul_one, mul_one]
          simp only [strictUpperNilMat, Matrix.of_apply, hpl, ↓reduceDIte]
          change x ⟨(p.1.1, p.1.2), hpl⟩ =
            (ε ^ (p.1.2.1 - p.1.1.1) : ℝ) •
              ((ε⁻¹ ^ (p.1.2.1 - p.1.1.1) : ℝ) • x ⟨(p.1.1, p.1.2), hpl⟩)
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_smul]
        · rw [hu0.1 hpl', huε.1 hpl', mul_zero, mul_zero, smul_zero]
      · simp [strictUpperNilMat, hpl]
  have hcont_det : ∀ (T : upperUnitriangularGroup (Fin m) 𝕜 → (V →ₗ[ℝ] V)),
      (∀ x : V, Continuous (fun u ↦ T u x)) →
      Continuous (fun u ↦ LinearMap.det (T u)) := fun T hTx ↦ by
    let b := Module.finBasis ℝ V
    let M_fn (u : upperUnitriangularGroup (Fin m) 𝕜) :
        Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      LinearMap.toMatrix b b (T u)
    have hM_cont : Continuous M_fn := continuous_matrix fun i j ↦ by
      let coord_i : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
      exact ((LinearMap.continuous_of_finiteDimensional coord_i).comp (hTx (b j))).congr fun u ↦ by
        dsimp only [coord_i, M_fn, Function.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearEquiv.coe_coe]
        rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_apply]
    have hdet_eq : (fun u ↦ LinearMap.det (T u)) = fun u ↦ (M_fn u).det :=
      funext fun u ↦ (LinearMap.det_toMatrix b (T u)).symm
    rw [hdet_eq]
    exact Continuous.matrix_det hM_cont
  have hTL_det : ∀ u, LinearMap.det (TL u) = 1 :=
    hlin_det_one TL
      (hcont_det TL fun _ ↦ continuous_pi fun p ↦
        ((Units.continuous_val.comp continuous_subtype_val).mul continuous_const).matrix_elem
          p.1.1 p.1.2)
      (LinearMap.ext fun x ↦ funext fun p ↦ by
        change ((1 : Matrix (Fin m) (Fin m) 𝕜) * strictUpperNilMat x) p.1.1 p.1.2 = x p
        simp [strictUpperNilMat, p.2])
      fun ε hε u ↦ by
        obtain ⟨S, u_ε, h1, h2, _⟩ := hscale_common ε hε u
        exact ⟨S, u_ε, h1, h2⟩
  have hTR_det : ∀ u, LinearMap.det (TR u) = 1 :=
    hlin_det_one TR
      (hcont_det TR fun _ ↦ continuous_pi fun p ↦
        (continuous_const.mul (Units.continuous_val.comp continuous_subtype_val)).matrix_elem
          p.1.1 p.1.2)
      (LinearMap.ext fun x ↦ funext fun p ↦ by
        change (strictUpperNilMat x * (1 : Matrix (Fin m) (Fin m) 𝕜)) p.1.1 p.1.2 = x p
        simp [strictUpperNilMat, p.2])
      fun ε hε u ↦ by
        obtain ⟨S, u_ε, h1, _, h3⟩ := hscale_common ε hε u
        exact ⟨S, u_ε, h1, h3⟩
  have hleft_U : μU.IsMulLeftInvariant := ⟨fun u₀ ↦ by
    dsimp only [μU]
    rw [Measure.map_map (continuous_const_mul u₀).measurable H.symm.continuous.measurable]
    have hcomp : ((u₀ * ·) ∘ H.symm) = H.symm ∘ ((H u₀ + ·) ∘ TL u₀) := funext fun x ↦ by
      apply H.injective
      rw [Function.comp_apply, Function.comp_apply, H.apply_symm_apply]
      funext p
      change ((u₀ : GL (Fin m) 𝕜).val * (1 + strictUpperNilMat x)) p.1.1 p.1.2 =
        H u₀ p + TL u₀ x p
      rw [mul_add, mul_one, Matrix.add_apply]
      rfl
    rw [hcomp, ← Measure.map_map H.symm.continuous.measurable
      ((continuous_const_add (H u₀)).measurable.comp
        (LinearMap.continuous_of_finiteDimensional _).measurable),
      ← Measure.map_map (continuous_const_add (H u₀)).measurable
        (LinearMap.continuous_of_finiteDimensional (TL u₀)).measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar μV (by rw [hTL_det u₀]; exact one_ne_zero),
      hTL_det u₀, inv_one, abs_one, ENNReal.ofReal_one, one_smul, map_add_left_eq_self]⟩
  have hright_U : μU.IsMulRightInvariant := ⟨fun u₀ ↦ by
    dsimp only [μU]
    rw [Measure.map_map (continuous_mul_const u₀).measurable H.symm.continuous.measurable]
    have hcomp : ((· * u₀) ∘ H.symm) = H.symm ∘ ((H u₀ + ·) ∘ TR u₀) := funext fun x ↦ by
      apply H.injective
      rw [Function.comp_apply, Function.comp_apply, H.apply_symm_apply]
      funext p
      change ((1 + strictUpperNilMat x) * (u₀ : GL (Fin m) 𝕜).val) p.1.1 p.1.2 =
        H u₀ p + TR u₀ x p
      rw [add_mul, one_mul, Matrix.add_apply]
      rfl
    rw [hcomp, ← Measure.map_map H.symm.continuous.measurable
      ((continuous_const_add (H u₀)).measurable.comp
        (LinearMap.continuous_of_finiteDimensional _).measurable),
      ← Measure.map_map (continuous_const_add (H u₀)).measurable
        (LinearMap.continuous_of_finiteDimensional (TR u₀)).measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar μV (by rw [hTR_det u₀]; exact one_ne_zero),
      hTR_det u₀, inv_one, abs_one, ENNReal.ofReal_one, one_smul, map_add_left_eq_self]⟩
  have _ : SecondCountableTopology (upperUnitriangularGroup (Fin m) 𝕜) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (upperUnitriangularGroup (Fin m) 𝕜) := Subtype.borelSpace _
  have hfin_U : IsFiniteMeasureOnCompacts μU :=
    isFiniteMeasureOnCompacts_map_homeo μV H.symm
  have hpos_U : μU.IsOpenPosMeasure := isOpenPosMeasure_map_homeo μV H.symm
  have hhaar_U : μU.IsHaarMeasure := ⟨⟩
  refine ⟨μU, hhaar_U, hright_U, fun d hd ↦ ?_⟩
  let a : GL (Fin m) 𝕜 := Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜)
    (AutomorphicForm.diagonalGL fun i ↦ Units.mk0 (d i) (hd i).ne')
  let scaleV : V →ₗ[ℝ] V :=
    LinearMap.pi fun p : upperStrictIdx m ↦
      ((d p.1.1 / d p.1.2) • (LinearMap.id : 𝕜 →ₗ[ℝ] 𝕜)).comp (LinearMap.proj p)
  have hdet_scale : LinearMap.det scaleV =
      ∏ p : upperStrictIdx m, (d p.1.1 / d p.1.2) ^ Module.finrank ℝ 𝕜 := by
    classical
    dsimp only [scaleV]
    rw [LinearMap.det_pi]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdet_pos : 0 < LinearMap.det scaleV := by
    rw [hdet_scale]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (div_pos (hd _) (hd _)) _
  have hconj_cont : Continuous (conjUpperByDiag (𝕜 := 𝕜) d hd) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hm_conj : μU.map (conjUpperByDiag d hd) = μV.map (conjUpperByDiag d hd ∘ H.symm) :=
    Measure.map_map hconj_cont.measurable H.symm.continuous.measurable
  rw [hm_conj]
  have hcomp : (conjUpperByDiag (𝕜 := 𝕜) d hd ∘ H.symm) = H.symm ∘ scaleV := funext fun x ↦ by
    apply H.injective
    rw [Function.comp_apply, Function.comp_apply, H.apply_symm_apply]
    funext p
    change (a.val * (1 + strictUpperNilMat x) * (a⁻¹).val) p.1.1 p.1.2 =
      (d p.1.1 / d p.1.2) • x p
    have ha_val : a.val = Matrix.diagonal fun i ↦ (d i : 𝕜) := by
      ext i j
      dsimp only [a]
      rw [Matrix.GeneralLinearGroup.val_map_apply, coe_diagonalGL, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hai_val : (a⁻¹).val = Matrix.diagonal fun i ↦ ((d i)⁻¹ : 𝕜) := by
      ext i j
      dsimp only [a]
      rw [← map_inv, Matrix.GeneralLinearGroup.val_map_apply, SiegelDecay.diagonalGL_inv,
        coe_diagonalGL, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [ha_val, hai_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.one_apply_ne p.2.ne, zero_add, strictUpperNilMat,
      Matrix.of_apply, p.2, ↓reduceDIte, div_eq_mul_inv]
    rw [Algebra.smul_def, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_mul, RCLike.ofReal_inv]
    change (d p.1.1 : 𝕜) * x p * (d p.1.2 : 𝕜)⁻¹ = _
    ring
  rw [hcomp, ← Measure.map_map H.symm.continuous.measurable
    (LinearMap.continuous_of_finiteDimensional scaleV).measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar μV hdet_pos.ne',
    abs_of_pos (inv_pos.mpr hdet_pos), hdet_scale,
    Measure.map_smul _ H.symm.continuous.measurable.aemeasurable]

private lemma map_exp_volume_eq :
    Measure.map Real.exp (volume : Measure ℝ) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal y⁻¹) := by
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  have huniv : Real.exp ⁻¹' s = Real.log '' (s ∩ Set.Ioi 0) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hu ↦ ⟨Real.exp u, ⟨hu, Real.exp_pos u⟩, Real.log_exp u⟩,
      fun ⟨y, ⟨hys, hy0⟩, hly⟩ ↦ hly ▸ (Real.exp_log hy0).symm ▸ hys⟩
  have hmeas_inter : MeasurableSet (s ∩ Set.Ioi (0 : ℝ)) := hs.inter measurableSet_Ioi
  have hinj : Set.InjOn Real.log (s ∩ Set.Ioi 0) :=
    Real.log_injOn_pos.mono Set.inter_subset_right
  have hderiv : ∀ y ∈ s ∩ Set.Ioi (0 : ℝ),
      HasDerivWithinAt Real.log y⁻¹ (s ∩ Set.Ioi 0) y := fun y hy ↦
    (Real.hasDerivAt_log hy.2.ne').hasDerivWithinAt
  have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hmeas_inter hderiv hinj
    (fun _ ↦ 1)
  rw [setLIntegral_one] at h1
  rw [huniv, h1]
  refine setLIntegral_congr_fun hmeas_inter fun y hy ↦ ?_
  rw [mul_one, abs_of_pos (inv_pos.mpr hy.2)]

private lemma lintegral_fin_prod_eq_prod :
    ∀ {r : ℕ} (ν : Fin r → Measure ℝ) [∀ i, SigmaFinite (ν i)]
      (f : Fin r → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ y : Fin r → ℝ, ∏ i : Fin r, f i (y i) ∂Measure.pi ν) =
        ∏ i : Fin r, ∫⁻ t : ℝ, f i t ∂ν i
  | 0, ν, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      exact Measure.pi_univ ν
  | d + 1, ν, _, f, hf => by
      have mp := (measurePreserving_piFinSuccAbove ν 0).symm
      rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have hcomp_eq : ∀ p : ℝ × (Fin d → ℝ),
          (∏ i : Fin (d + 1),
            f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm p i)) =
          f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := fun p ↦ by
        rw [Fin.prod_univ_succAbove _ 0, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
        rfl
      simp_rw [hcomp_eq, Fin.zero_succAbove]
      have hmeas2 : Measurable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, f j.succ (x j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
        lintegral_fin_prod_eq_prod (fun j ↦ ν j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
        Fin.prod_univ_succ]

/-- Weighted simple-root orthant measure
$\prod_{\mathrm{idx}} y_{\mathrm{idx}}^{-\mathrm{archModExp}(\mathrm{idx}) - 1} \, dy$ on
`posOrthant (archOrthantDim F m)`. -/
@[expose] def archOrthantModMeasure (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Measure (posOrthant (archOrthantDim F m)) :=
  Measure.comap Subtype.val <|
    (volume.restrict (posOrthant (archOrthantDim F m))).withDensity fun y ↦
      ENNReal.ofReal (∏ idx : Fin (archOrthantDim F m),
        (y idx) ^ (-(archModExp F m idx : ℝ) - 1))


/-- Pushforward of `archOrthantModMeasure F m` to `Fin (archOrthantDim F m) → ℝ` along
`Subtype.val`. -/
@[simp, grind =]
theorem archOrthantModMeasure_map_val (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    (archOrthantModMeasure F m).map Subtype.val =
      (volume.restrict (posOrthant (archOrthantDim F m))).withDensity fun y ↦
        ENNReal.ofReal (∏ idx : Fin (archOrthantDim F m),
          (y idx) ^ (-(archModExp F m idx : ℝ) - 1)) := by
  let r := archOrthantDim F m
  have hopen_orth : MeasurableSet (posOrthant r) := by
    rw [posOrthant_eq_univ_pi_aux]
    exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).measurableSet
  dsimp only [archOrthantModMeasure]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hA ↦ (MeasurableEmbedding.subtype_coe hopen_orth).measurableSet_image.mpr hA) _
      (hs.preimage measurable_subtype_coe),
    Subtype.image_preimage_coe, Set.inter_comm (posOrthant r),
    withDensity_apply _ (hs.inter hopen_orth),
    withDensity_apply _ hs, Measure.restrict_restrict (hs.inter hopen_orth),
    Measure.restrict_restrict hs, Set.inter_assoc, Set.inter_self]

lemma orthantLog_map_weighted_volume (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    ((volume : Measure (Fin (archOrthantDim F m) → ℝ)).withDensity fun u ↦
        ENNReal.ofReal (Real.exp (- ∑ idx : Fin (archOrthantDim F m),
          (archModExp F m idx : ℝ) * u idx))).map (orthantLogHomeo (archOrthantDim F m)) =
      archOrthantModMeasure F m := by
  let r := archOrthantDim F m
  let H := orthantLogHomeo r
  have hsf_1d : SigmaFinite (Measure.map Real.exp (volume : Measure ℝ)) := by
    rw [map_exp_volume_eq]
    infer_instance
  have hmap_exp_pi : Measure.map (fun u : Fin r → ℝ ↦ fun idx ↦ Real.exp (u idx)) volume =
      (volume.restrict (posOrthant r)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ idx : Fin r, (y idx)⁻¹)) := by
    rw [volume_pi, Measure.pi_map_pi fun _ ↦ Real.continuous_exp.aemeasurable]
    simp_rw [map_exp_volume_eq]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), posOrthant_eq_univ_pi_aux,
      Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
    have hind_eq : ∀ y : Fin r → ℝ,
        ((Set.univ.pi s ∩ Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)).indicator
          (fun z : Fin r → ℝ ↦ ENNReal.ofReal (∏ idx : Fin r, (z idx)⁻¹)) y) =
          ∏ idx : Fin r, ((s idx ∩ Set.Ioi 0).indicator
            (fun t : ℝ ↦ ENNReal.ofReal t⁻¹)) (y idx) :=
      fun y ↦ by
        by_cases hy : y ∈ Set.univ.pi s ∩ Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy,
            ENNReal.ofReal_prod_of_nonneg fun idx _ ↦ inv_nonneg.mpr (hy.2 idx trivial).le]
          refine Finset.prod_congr rfl fun idx _ ↦ ?_
          have hmem : y idx ∈ s idx ∩ Set.Ioi 0 := ⟨hy.1 idx trivial, hy.2 idx trivial⟩
          exact (Set.indicator_of_mem hmem (fun t : ℝ ↦ ENNReal.ofReal t⁻¹)).symm
        · rw [Set.indicator_of_notMem hy]
          have hex : ∃ i₀ : Fin r, y i₀ ∉ s i₀ ∩ Set.Ioi 0 := by
            by_contra h
            exact hy ⟨fun idx _ ↦ (not_not.mp ((not_exists.mp h) idx)).1,
              fun idx _ ↦ (not_not.mp ((not_exists.mp h) idx)).2⟩
          obtain ⟨i₀, hi₀⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem hi₀ (fun t : ℝ ↦ ENNReal.ofReal t⁻¹))).symm
    rw [← lintegral_indicator (MeasurableSet.inter (MeasurableSet.univ_pi hs)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi))]
    simp_rw [hind_eq]
    rw [lintegral_fin_prod_eq_prod (fun _ ↦ volume)
      (fun idx t ↦ (s idx ∩ Set.Ioi 0).indicator (fun z : ℝ ↦ ENNReal.ofReal z⁻¹) t) fun idx ↦
      (ENNReal.measurable_ofReal.comp measurable_inv).indicator
        ((hs idx).inter measurableSet_Ioi)]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    rw [withDensity_apply _ (hs idx), Measure.restrict_restrict (hs idx),
      lintegral_indicator ((hs idx).inter measurableSet_Ioi)]
  have hopen_orth : MeasurableSet (posOrthant r) := by
    rw [posOrthant_eq_univ_pi_aux]
    exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).measurableSet
  ext S hS
  obtain ⟨T, hT, rfl⟩ := hS
  have hpre_meas : MeasurableSet (H ⁻¹' (Subtype.val ⁻¹' T)) :=
    (hT.preimage measurable_subtype_coe).preimage H.continuous.measurable
  dsimp only [archOrthantModMeasure]
  rw [Measure.map_apply H.continuous.measurable (hT.preimage measurable_subtype_coe),
    withDensity_apply _ hpre_meas,
    Measure.comap_apply _ Subtype.val_injective
      (fun _ hA ↦ (MeasurableEmbedding.subtype_coe hopen_orth).measurableSet_image.mpr hA) _
      (hT.preimage measurable_subtype_coe),
    Subtype.image_preimage_coe, Set.inter_comm (posOrthant r),
    withDensity_apply _ (hT.inter hopen_orth)]
  have hpre_eq : H ⁻¹' (Subtype.val ⁻¹' T) =
      (fun u : Fin r → ℝ ↦ fun idx ↦ Real.exp (u idx)) ⁻¹' (T ∩ posOrthant r) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, H, orthantLogHomeo_apply]
    exact ⟨fun h ↦ ⟨h, fun idx ↦ Real.exp_pos (u idx)⟩, fun h ↦ h.1⟩
  rw [hpre_eq, ← lintegral_indicator (hpre_eq ▸ hpre_meas)]
  have hlint : (∫⁻ u : Fin r → ℝ,
      ((fun v : Fin r → ℝ ↦ fun idx ↦ Real.exp (v idx)) ⁻¹' (T ∩ posOrthant r)).indicator
        (fun u ↦ ENNReal.ofReal (Real.exp (- ∑ idx : Fin r, (archModExp F m idx : ℝ) * u idx))) u
      ∂volume) =
      ∫⁻ u : Fin r → ℝ,
        (T ∩ posOrthant r).indicator
          (fun z : Fin r → ℝ ↦
            ENNReal.ofReal (∏ idx : Fin r, (z idx) ^ (-(archModExp F m idx : ℝ))))
          (fun idx ↦ Real.exp (u idx)) ∂volume := by
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : (fun idx ↦ Real.exp (u idx)) ∈ T ∩ posOrthant r
    · have hu' : u ∈ (fun v : Fin r → ℝ ↦ fun idx ↦ Real.exp (v idx)) ⁻¹'
          (T ∩ posOrthant r) := hu
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
      congr 1
      rw [neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf
    · have hu' : u ∉ (fun v : Fin r → ℝ ↦ fun idx ↦ Real.exp (v idx)) ⁻¹'
          (T ∩ posOrthant r) := hu
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  have hm_pow : Measurable (fun y : Fin r → ℝ ↦
      (T ∩ posOrthant r).indicator
        (fun z : Fin r → ℝ ↦
          ENNReal.ofReal (∏ idx : Fin r, (z idx) ^ (-(archModExp F m idx : ℝ)))) y) :=
    (ENNReal.measurable_ofReal.comp <| Finset.measurable_prod _ fun idx _ ↦
      (measurable_pi_apply idx).pow_const _).indicator (hT.inter hopen_orth)
  have hm_exp : Measurable (fun u : Fin r → ℝ ↦ fun idx ↦ Real.exp (u idx)) :=
    measurable_pi_iff.mpr fun idx ↦
      Real.continuous_exp.measurable.comp (measurable_pi_apply idx)
  have hm_inv : Measurable (fun y : Fin r → ℝ ↦
      ENNReal.ofReal (∏ idx : Fin r, (y idx)⁻¹)) :=
    ENNReal.measurable_ofReal.comp <| Finset.measurable_prod _ fun idx _ ↦
      (measurable_pi_apply idx).inv
  have hinter_eq : (T ∩ posOrthant r) ∩ posOrthant r = T ∩ posOrthant r :=
    Set.inter_eq_left.mpr Set.inter_subset_right
  rw [hlint, ← lintegral_map hm_pow hm_exp, hmap_exp_pi,
    lintegral_withDensity_eq_lintegral_mul _ hm_inv hm_pow,
    Measure.restrict_restrict (hT.inter hopen_orth), hinter_eq,
    ← lintegral_indicator hopen_orth, ← lintegral_indicator (hT.inter hopen_orth)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ T ∩ posOrthant r
  · rw [Set.indicator_of_mem hy.2, Set.indicator_of_mem hy, Pi.mul_apply,
      Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun idx _ ↦
        inv_nonneg.mpr (hy.2 idx).le), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    rw [← Real.rpow_neg_one (y idx), ← Real.rpow_add (hy.2 idx)]
    ring_nf
  · rw [Set.indicator_of_notMem hy]
    by_cases hy2 : y ∈ posOrthant r
    · rw [Set.indicator_of_mem hy2, Pi.mul_apply, Set.indicator_of_notMem hy, mul_zero]
    · rw [Set.indicator_of_notMem hy2]

lemma modExp_double_sum_eq (F : Type*) [Field F] [NumberField F] (m : ℕ)
    [Fintype {w : InfinitePlace F // w.IsReal}] [Fintype {w : InfinitePlace F // w.IsComplex}]
    (u : Fin (archOrthantDim F m) → ℝ) :
    (∑ w : {w : InfinitePlace F // w.IsReal},
        ∑ p : {p : Fin m × Fin m // p.1 < p.2},
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
            u (archOrthantIdx F m w.1 j))) +
      (∑ w : {w : InfinitePlace F // w.IsComplex},
        2 * ∑ p : {p : Fin m × Fin m // p.1 < p.2},
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
            u (archOrthantIdx F m w.1 j))) =
      ∑ idx : Fin (archOrthantDim F m), (archModExp F m idx : ℝ) * u idx := by
  classical
  have hsingle_w : ∀ w : InfinitePlace F,
      (∑ p : upperStrictIdx m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
          u (archOrthantIdx F m w j)) =
        ∑ j : Fin m, (((j.1 + 1) * (m - 1 - j.1) : ℕ) : ℝ) * u (archOrthantIdx F m w j) :=
    fun w ↦ by
      have hswap : ∀ p : upperStrictIdx m,
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
            u (archOrthantIdx F m w j)) =
            ∑ j : Fin m, if p.1.1 ≤ j ∧ j < p.1.2 then u (archOrthantIdx F m w j) else 0 :=
        fun _ ↦ by rw [Finset.sum_filter]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      let S_j := Finset.univ.filter (fun p : upperStrictIdx m ↦ p.1.1 ≤ j ∧ j < p.1.2)
      let e_card : S_j ≃ Fin (j.1 + 1) × Fin (m - 1 - j.1) :=
        { toFun q :=
            have ha := (Finset.mem_filter.mp q.2).2.1
            have hb := (Finset.mem_filter.mp q.2).2.2
            (⟨q.1.1.1.1, Nat.lt_succ_of_le ha⟩,
             ⟨q.1.1.2.1 - (j.1 + 1), by
               have : j.1 < q.1.1.2.1 := hb
               have := q.1.1.2.isLt
               omega⟩)
          invFun r :=
            have hr2 := r.2.isLt
            have hb_lt : j.1 + 1 + r.2.1 < m := by omega
            have ha_lt_b : r.1.1 < j.1 + 1 + r.2.1 := by have := r.1.isLt; omega
            ⟨⟨(⟨r.1.1, by omega⟩, ⟨j.1 + 1 + r.2.1, hb_lt⟩), ha_lt_b⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨Nat.le_of_lt_succ r.1.isLt, by change j.1 < j.1 + 1 + r.2.1; omega⟩⟩⟩
          left_inv q := by
            have hb : j.1 < q.1.1.2.1 := (Finset.mem_filter.mp q.2).2.2
            dsimp only
            apply Subtype.ext
            apply Subtype.ext
            refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
            dsimp only
            omega
          right_inv r := by
            dsimp only
            refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
            dsimp only
            omega }
      have hcard := Fintype.card_congr e_card
      rw [Fintype.card_coe] at hcard
      simpa [S_j, Fintype.card_prod] using hcard
  simp_rw [hsingle_w, Finset.mul_sum]
  rw [← (archOrthantSplitEquiv F m).sum_comp, Fintype.sum_prod_type]
  have hsplit_places : ∀ f : InfinitePlace F → ℝ,
      (∑ w : InfinitePlace F, f w) =
        (∑ w : {w : InfinitePlace F // w.IsReal}, f w.1) +
          (∑ w : {w : InfinitePlace F // w.IsComplex}, f w.1) := fun f ↦ by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : InfinitePlace F ↦ w.IsReal)]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter fun w : InfinitePlace F ↦ w.IsReal)
        (fun _ ↦ by simp) f
    · refine Finset.sum_subtype (Finset.univ.filter fun w : InfinitePlace F ↦ ¬ w.IsReal)
        (fun w ↦ ?_) f
      simp [NumberField.InfinitePlace.not_isReal_iff_isComplex]
  rw [hsplit_places]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [archModExp_def, archOrthantIdx_def, Equiv.symm_apply_apply,
      InfinitePlace.mult]; simp only [w.2, ↓reduceIte]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hnr : ¬ w.1.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2
    rw [archModExp_def, archOrthantIdx_def, Equiv.symm_apply_apply,
      InfinitePlace.mult]; simp only [hnr, ↓reduceIte]
    push_cast
    ring


end UnimodularAndOrthantMeasure

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
