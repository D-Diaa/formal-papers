module

public import PaperLib.MeasureTheory.Group.UnitaryHaar

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder

/-!
# Quotient Disintegration of Unitary Haar Measure over the Complex Unit Sphere

This module constructs the stabilizer embedding `U(d - 1) →* U(d)` fixing the zeroth standard
basis vector `northPole d`, a measurable Householder-plus-phase unitary sphere section
`sphereSection d : S_ℂ^{d-1} → U(d)`, and proves the quotient disintegration of `haarProbMeasure d`
across `uniformSphereMeasure` on `S_ℂ^{d-1}` and `haarProbMeasure (d - 1)`, together with the
uniform single-column/conjugated-row marginals and the two-column conditioning law.

## Main declarations

* `Matrix.UnitaryGroup.stabilizerEmb`, `Matrix.UnitaryGroup.mem_range_stabilizerEmb_iff`:
  stabilizer subgroup embedding $U(d - 1) \hookrightarrow U(d)$ fixing `northPole d`.
* `Matrix.UnitaryGroup.embedSuccSphere`: isometric embedding of $S_{\mathbb{C}}^{d-2}$ into
  coordinates $1, \dots, d - 1$ of $S_{\mathbb{C}}^{d-1}$.
* `Matrix.UnitaryGroup.sphereSection`, `Matrix.UnitaryGroup.actSphere_sphereSection_northPole`,
  `Matrix.UnitaryGroup.measurable_sphereSection`: measurable section sending `northPole d` to `η`.
* `Matrix.UnitaryGroup.map_sphereSection_mul_stabilizerEmb`,
  `Matrix.UnitaryGroup.lintegral_haarProbMeasure_eq_sphere_stabilizer`,
  `Matrix.UnitaryGroup.integral_haarProbMeasure_eq_sphere_stabilizer`: quotient disintegration of
  `haarProbMeasure d`.
* `Matrix.UnitaryGroup.map_colVec_haarProbMeasure`,
  `Matrix.UnitaryGroup.map_conjRowVec_haarProbMeasure`,
  `Matrix.UnitaryGroup.map_col_pair_haarProbMeasure`,
  `Matrix.UnitaryGroup.integral_col_pair_haarProbMeasure`: single-column, conjugated-row, and
  two-column conditioning laws under `haarProbMeasure d`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace ComplexOrder Matrix

namespace Matrix.UnitaryGroup

section StabilizerAndSection

private def reindexMulEquiv {m n : ℕ} (e : Fin m ≃ Fin n) :
    Matrix.unitaryGroup (Fin m) ℂ ≃* Matrix.unitaryGroup (Fin n) ℂ where
  toFun U := ⟨Matrix.reindex e e (U : Matrix (Fin m) (Fin m) ℂ),
    Matrix.submatrix_equiv_mem_unitary.2 U.2⟩
  invFun V := ⟨Matrix.reindex e.symm e.symm (V : Matrix (Fin n) (Fin n) ℂ),
    Matrix.submatrix_equiv_mem_unitary.2 V.2⟩
  left_inv U := Subtype.ext <| by ext i j; simp
  right_inv V := Subtype.ext <| by ext i j; simp
  map_mul' U₁ U₂ := Subtype.ext <| by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Block-diagonal stabilizer embedding `U(d - 1) →* U(d)` fixing `northPole d` (placing `1` at
entry `(0, 0)` and `h` in the `(1..d-1) × (1..d-1)` block). -/
def stabilizerEmb (d : ℕ) [NeZero d] :
    Matrix.unitaryGroup (Fin (d - 1)) ℂ →* Matrix.unitaryGroup (Fin d) ℂ :=
  (reindexMulEquiv (finCongr (Nat.sub_add_cancel NeZero.one_le))).toMonoidHom.comp
    ((Matrix.UnitaryGroup.prodBlockSucc ℂ (d - 1)).comp (MonoidHom.inr _ _))

/-- Entry `(0, 0)` of `stabilizerEmb d h` is `1`. -/
@[simp]
theorem stabilizerEmb_apply_zero_zero {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) :
    (stabilizerEmb d h : Matrix (Fin d) (Fin d) ℂ) 0 0 = 1 := by
  rw [stabilizerEmb]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MonoidHom.inr_apply, reindexMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have h0 : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm (0 : Fin d) = 0 := Fin.ext rfl
  rw [h0, Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero]; rfl

/-- Entries `(0, j)` with `j ≠ 0` of `stabilizerEmb d h` vanish. -/
@[simp]
theorem stabilizerEmb_apply_zero_of_ne_zero {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) {j : Fin d} (hj : j ≠ 0) :
    (stabilizerEmb d h : Matrix (Fin d) (Fin d) ℂ) 0 j = 0 := by
  rw [stabilizerEmb]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MonoidHom.inr_apply, reindexMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv ↦ hj (Fin.ext hv))
  let j' : Fin (d - 1) := ⟨j.val - 1, by omega⟩
  have h0 : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm (0 : Fin d) = 0 := Fin.ext rfl
  have hj' : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm j = j'.succ :=
    Fin.ext (by simp [j']; omega)
  rw [h0, hj', Matrix.UnitaryGroup.prodBlockSucc_apply_zero_succ]

/-- Entries `(i, 0)` with `i ≠ 0` of `stabilizerEmb d h` vanish. -/
@[simp]
theorem stabilizerEmb_apply_of_ne_zero_zero {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) {i : Fin d} (hi : i ≠ 0) :
    (stabilizerEmb d h : Matrix (Fin d) (Fin d) ℂ) i 0 = 0 := by
  rw [stabilizerEmb]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MonoidHom.inr_apply, reindexMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
  let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
  have h0 : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm (0 : Fin d) = 0 := Fin.ext rfl
  have hi' : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm i = i'.succ :=
    Fin.ext (by simp [i']; omega)
  rw [hi', h0, Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero]

/-- Lower-right `(d - 1) × (d - 1)` block entries of `stabilizerEmb d h`. -/
@[simp]
theorem stabilizerEmb_apply_succ_succ {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) (i j : Fin (d - 1)) :
    (stabilizerEmb d h : Matrix (Fin d) (Fin d) ℂ)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      (h : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) i j := by
  rw [stabilizerEmb]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MonoidHom.inr_apply, reindexMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm ⟨i.val + 1, by omega⟩ = i.succ :=
    Fin.ext rfl
  have hj : (finCongr (Nat.sub_add_cancel NeZero.one_le)).symm ⟨j.val + 1, by omega⟩ = j.succ :=
    Fin.ext rfl
  rw [hi, hj, Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ]

/-- `stabilizerEmb d` is injective. -/
theorem stabilizerEmb_injective (d : ℕ) [NeZero d] :
    Function.Injective (stabilizerEmb d) := by
  intro h₁ h₂ heq
  ext i j
  simpa using congrFun (congrFun (congrArg Subtype.val heq) ⟨i.val + 1, by omega⟩)
    ⟨j.val + 1, by omega⟩

/-- `stabilizerEmb d` is continuous. -/
@[continuity, fun_prop]
theorem continuous_stabilizerEmb (d : ℕ) [NeZero d] :
    Continuous (stabilizerEmb d) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; simp [continuous_const]
  · subst hi; simp [hj, continuous_const]
  · subst hj; simp [hi, continuous_const]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv ↦ hj (Fin.ext hv))
    let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
    let j' : Fin (d - 1) := ⟨j.val - 1, by omega⟩
    have hi' : (⟨i'.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp [i']; omega)
    have hj' : (⟨j'.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by simp [j']; omega)
    have hfun : (fun a : Matrix.unitaryGroup (Fin (d - 1)) ℂ ↦
        (Subtype.val ∘ stabilizerEmb d) a i j) =
        fun h : Matrix.unitaryGroup (Fin (d - 1)) ℂ ↦ h.1 i' j' := funext fun h ↦ by
      have h1 := stabilizerEmb_apply_succ_succ h i' j'; rwa [hi', hj'] at h1
    rw [hfun]
    exact continuous_subtype_val.matrix_elem i' j'

/-- `stabilizerEmb d` is measurable. -/
@[fun_prop]
theorem measurable_stabilizerEmb (d : ℕ) [NeZero d] : Measurable (stabilizerEmb d) :=
  (continuous_stabilizerEmb d).measurable

/-- Every matrix in the image of `stabilizerEmb d` fixes `northPole d`. -/
@[simp]
theorem actSphere_stabilizerEmb_northPole {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) :
    actSphere (stabilizerEmb d h) (northPole d) = northPole d := by
  ext i
  rw [coe_actSphere_apply, Finset.sum_eq_single (0 : Fin d)]
  · by_cases hi : i = 0 <;> simp [hi]
  · intro b _ hb; simp [hb]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- **Stabilizer characterization**: `g ∈ U(d)` lies in the range of `stabilizerEmb d` if and
only if `actSphere g (northPole d) = northPole d`. -/
theorem mem_range_stabilizerEmb_iff {d : ℕ} [NeZero d]
    {g : Matrix.unitaryGroup (Fin d) ℂ} :
    g ∈ (stabilizerEmb d).range ↔ actSphere g (northPole d) = northPole d := by
  refine ⟨by rintro ⟨h, rfl⟩; exact actSphere_stabilizerEmb_northPole h, fun hg ↦ ?_⟩
  let e := finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))
  let g' : Matrix.unitaryGroup (Fin ((d - 1) + 1)) ℂ := (reindexMulEquiv e).symm g
  have hcol : ∀ i : Fin d, (g : Matrix (Fin d) (Fin d) ℂ) i 0 =
      ((northPole d : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) i := fun i ↦ by
    simpa [coe_actSphere_apply, coe_northPole] using
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hg)) i
  have he0 : e 0 = 0 := Fin.ext rfl
  have hzero : ∀ i : Fin (d - 1),
      (g' : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℂ) i.succ 0 = 0 := fun i ↦ by
    change (g : Matrix (Fin d) (Fin d) ℂ) (e i.succ) (e 0) = 0
    have hes : e i.succ ≠ 0 := fun h ↦ by simpa [e] using congrArg Fin.val h
    rw [he0, hcol (e i.succ), northPole_apply_of_ne_zero d hes]
  obtain ⟨⟨c, B⟩, hcB⟩ := Matrix.UnitaryGroup.mem_range_prodBlockSucc_iff.mpr hzero
  have hc : c = 1 := Subtype.ext <| by
    have h00 := congrFun (congrFun (congrArg Subtype.val hcB) 0) 0
    rw [Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero] at h00
    have hg0 : (g' : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) ℂ) 0 0 = 1 := by
      change (g : Matrix (Fin d) (Fin d) ℂ) (e 0) (e 0) = 1
      rw [he0, hcol 0, northPole_apply_zero]
    exact h00.trans hg0
  subst hc
  refine ⟨B, (reindexMulEquiv e).symm.injective ?_⟩
  change Matrix.UnitaryGroup.prodBlockSucc ℂ (d - 1) (1, B) = g'
  exact hcB

/-- Isometric embedding of the `(d - 1)`-dimensional complex unit sphere into coordinates
`1, ..., d - 1` of the `d`-dimensional complex unit sphere. -/
def embedSuccSphere (d : ℕ) [NeZero d]
    (ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  let e := (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))).symm
  ⟨WithLp.toLp 2 (fun i : Fin d ↦
      Fin.cons (α := fun _ : Fin ((d - 1) + 1) ↦ ℂ) (0 : ℂ)
        (fun j : Fin (d - 1) ↦ (ν : EuclideanSpace ℂ (Fin (d - 1))) j) (e i)), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hν := mem_sphere_zero_iff_norm.mp ν.2
    rw [EuclideanSpace.norm_eq] at hν
    have hsq := congrArg (· ^ 2) hν
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    have hsum : ∑ i : Fin d, ‖Fin.cons (α := fun _ : Fin ((d - 1) + 1) ↦ ℂ) (0 : ℂ)
        (fun j : Fin (d - 1) ↦ (ν : EuclideanSpace ℂ (Fin (d - 1))) j) (e i)‖ ^ 2 = 1 := by
      rw [Equiv.sum_comp e (fun k ↦ ‖Fin.cons (α := fun _ : Fin ((d - 1) + 1) ↦ ℂ) (0 : ℂ)
        (fun j : Fin (d - 1) ↦ (ν : EuclideanSpace ℂ (Fin (d - 1))) j) k‖ ^ 2),
        Fin.sum_univ_succ]
      simpa using hsq
    simp [hsum]⟩

/-- Zeroth coordinate of `embedSuccSphere d ν` vanishes. -/
@[simp]
theorem embedSuccSphere_apply_zero (d : ℕ) [NeZero d]
    (ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1) :
    ((embedSuccSphere d ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) 0 = 0 := by
  have h0 : (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))).symm (0 : Fin d) = 0 :=
    Fin.ext rfl
  change Fin.cons (α := fun _ : Fin ((d - 1) + 1) ↦ ℂ) (0 : ℂ) _ ((finCongr _).symm 0) = 0
  rw [h0, Fin.cons_zero]

/-- Shifted coordinates of `embedSuccSphere d ν` match `ν`. -/
@[simp]
theorem embedSuccSphere_apply_succ (d : ℕ) [NeZero d]
    (ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1) (j : Fin (d - 1)) :
    ((embedSuccSphere d ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) ⟨j.val + 1, by omega⟩ =
      (ν : EuclideanSpace ℂ (Fin (d - 1))) j := by
  have hj : (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))).symm
      ⟨j.val + 1, by omega⟩ = j.succ := Fin.ext rfl
  have hred : ((embedSuccSphere d ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) ⟨j.val + 1, by omega⟩ =
      Fin.cons (α := fun _ : Fin ((d - 1) + 1) ↦ ℂ) (0 : ℂ)
        (fun k : Fin (d - 1) ↦ (ν : EuclideanSpace ℂ (Fin (d - 1))) k)
        ((finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))).symm
          ⟨j.val + 1, by omega⟩) := rfl
  rw [hred, hj, Fin.cons_succ]

/-- `embedSuccSphere d` is continuous. -/
@[continuity, fun_prop]
theorem continuous_embedSuccSphere (d : ℕ) [NeZero d] : Continuous (embedSuccSphere d) := by
  refine continuous_induced_rng.2 ?_
  have hcoord : Continuous (fun (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1)
      (i : Fin d) ↦ ((embedSuccSphere d x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) i) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi; simpa [embedSuccSphere_apply_zero] using continuous_const
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
      let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
      have hi' : (⟨i'.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp [i']; omega)
      have hfun : (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 ↦
          ((embedSuccSphere d x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
            EuclideanSpace ℂ (Fin d)) i) = fun x ↦ x.1.ofLp i' := funext fun x ↦ by
        conv_lhs => rw [← hi', embedSuccSphere_apply_succ]
      rw [hfun]; fun_prop
  have htoLp := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℂ)).comp hcoord
  convert htoLp using 1
  funext x
  exact (WithLp.toLp_ofLp 2 _).symm

/-- `stabilizerEmb d h` acts on `embedSuccSphere d ν` via `actSphere h ν`. -/
@[simp]
theorem actSphere_stabilizerEmb_embedSuccSphere {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ)
    (ν : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1) :
    actSphere (stabilizerEmb d h) (embedSuccSphere d ν) = embedSuccSphere d (actSphere h ν) := by
  ext i
  rw [coe_actSphere_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [embedSuccSphere_apply_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj]
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
    let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
    have hi' : (⟨i'.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp [i']; omega)
    rw [← hi', embedSuccSphere_apply_succ, coe_actSphere_apply]
    let e := finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he0 : e 0 = 0 := Fin.ext rfl
    have he_succ (j : Fin (d - 1)) : e j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
    simp only [he0, embedSuccSphere_apply_zero, mul_zero, zero_add, he_succ,
      embedSuccSphere_apply_succ, stabilizerEmb_apply_succ_succ]

private def extractStabilizer (d : ℕ)
    (g : Matrix.unitaryGroup (Fin d) ℂ) : Matrix.unitaryGroup (Fin (d - 1)) ℂ := by
  classical
  let B : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ :=
    Matrix.of fun i j ↦ (g : Matrix (Fin d) (Fin d) ℂ)
      ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  exact if hB : B ∈ Matrix.unitaryGroup (Fin (d - 1)) ℂ then ⟨B, hB⟩ else 1

private lemma extractStabilizer_stabilizerEmb {d : ℕ} [NeZero d]
    (h : Matrix.unitaryGroup (Fin (d - 1)) ℂ) :
    extractStabilizer d (stabilizerEmb d h) = h := by
  classical
  rw [extractStabilizer]
  have hB : Matrix.of (fun i j : Fin (d - 1) ↦
      (stabilizerEmb d h : Matrix (Fin d) (Fin d) ℂ)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
      (h : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) := by ext i j; simp
  change (if hB' : _ ∈ Matrix.unitaryGroup (Fin (d - 1)) ℂ then ⟨_, hB'⟩ else 1) = h
  split_ifs with hB'
  · exact Subtype.ext hB
  · exact absurd (by rw [hB]; exact h.2) hB'

private lemma measurable_extractStabilizer (d : ℕ) :
    Measurable (extractStabilizer d) := by
  classical
  let Bfn : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ :=
    fun g ↦ Matrix.of fun i j ↦
      (g : Matrix (Fin d) (Fin d) ℂ) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  have hBcont : Continuous Bfn := continuous_matrix fun i j ↦ continuous_subtype_val.matrix_elem _ _
  have hs : MeasurableSet (Bfn ⁻¹' (Matrix.unitaryGroup (Fin (d - 1)) ℂ :
      Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ))) :=
    isClosed_unitary.measurableSet.preimage hBcont.measurable
  have hite : Measurable fun g ↦
      if g ∈ Bfn ⁻¹' (Matrix.unitaryGroup (Fin (d - 1)) ℂ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ))
      then Bfn g else (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) :=
    Measurable.ite hs hBcont.measurable measurable_const
  have heq : (fun g ↦ (extractStabilizer d g : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ)) =
      fun g ↦ if g ∈ Bfn ⁻¹' (Matrix.unitaryGroup (Fin (d - 1)) ℂ :
          Set (Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ))
        then Bfn g else 1 := funext fun g ↦ by
    rw [extractStabilizer]; simp only [Set.mem_preimage, SetLike.mem_coe]; split_ifs <;> rfl
  exact (heq ▸ hite).subtype_mk

private def sectionPhase (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℂ :=
  let α := (η : EuclideanSpace ℂ (Fin d)) 0
  if α = 0 then 1 else α / ‖α‖

private lemma norm_sectionPhase (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ‖sectionPhase d η‖ = 1 := by
  rw [sectionPhase]; dsimp only; split_ifs with hα
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hα)]

private lemma sectionPhase_mem_unitary (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : sectionPhase d η ∈ unitary ℂ :=
  Unitary.mem_iff_star_mul_self.mpr <| by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_sectionPhase, one_pow, Complex.ofReal_one]

private lemma star_sectionPhase_mul_apply_zero (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    star (sectionPhase d η) * (η : EuclideanSpace ℂ (Fin d)) 0 =
      (‖(η : EuclideanSpace ℂ (Fin d)) 0‖ : ℂ) := by
  rw [sectionPhase]; dsimp only; split_ifs with hα
  · simp [hα]
  · simp only [map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq]
    norm_cast; rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hα)]

private lemma measurable_sectionPhase (d : ℕ) [NeZero d] : Measurable (sectionPhase d) := by
  have hα : Measurable fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (η : EuclideanSpace ℂ (Fin d)) 0 := by fun_prop
  exact Measurable.ite ((measurableSet_singleton 0).preimage hα) measurable_const
    (hα.div (Complex.continuous_ofReal.measurable.comp hα.norm))

private def sectionDiag (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal (Function.update (1 : Fin d → ℂ) 0 (sectionPhase d η)),
    Matrix.diagonal_update_one_mem_unitary_iff.mpr (sectionPhase_mem_unitary d η)⟩

private lemma measurable_sectionDiag (d : ℕ) [NeZero d] : Measurable (sectionDiag d) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi; simpa [sectionDiag] using measurable_sectionPhase d
    · simp only [Matrix.diagonal_apply_eq, Function.update_of_ne hi, Pi.one_apply]
      exact measurable_const
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact measurable_const

private def sectionDiff (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : Fin d → ℂ :=
  (η : EuclideanSpace ℂ (Fin d)).ofLp -
    (sectionPhase d η • (northPole d : EuclideanSpace ℂ (Fin d)).ofLp)

private lemma measurable_sectionDiff (d : ℕ) [NeZero d] : Measurable (sectionDiff d) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (η : EuclideanSpace ℂ (Fin d)) i := by fun_prop
  exact h1.sub ((measurable_sectionPhase d).mul measurable_const)

private lemma sectionDiff_sqNorm_eq (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (∑ i : Fin d, ‖sectionDiff d η i‖ ^ 2) = 2 * (1 - ‖(η : EuclideanSpace ℂ (Fin d)) 0‖) := by
  have hnorm : ∑ i : Fin d, ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp η.2
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congrArg (· ^ 2) h
    simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq
  have h0 : ‖sectionDiff d η 0‖ ^ 2 =
      ‖(η : EuclideanSpace ℂ (Fin d)) 0‖ ^ 2 - 2 * ‖(η : EuclideanSpace ℂ (Fin d)) 0‖ + 1 := by
    have hdiff0 : sectionDiff d η 0 = (η : EuclideanSpace ℂ (Fin d)) 0 - sectionPhase d η := by
      simp [sectionDiff]
    rw [hdiff0, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_sectionPhase, one_pow]
    have hre : ((η : EuclideanSpace ℂ (Fin d)) 0 * star (sectionPhase d η)).re =
        ‖(η : EuclideanSpace ℂ (Fin d)) 0‖ := by
      simpa [mul_comm, Complex.star_def] using
        congrArg Complex.re (star_sectionPhase_mul_apply_zero d η)
    rw [Complex.star_def] at hre; linarith [hre]
  have hrest : ∀ i : Fin d, i ≠ 0 →
      ‖sectionDiff d η i‖ ^ 2 = ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2 := fun i hi ↦ by
    simp [sectionDiff, hi]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi)]
  have hrest_sum : ∑ i ∈ Finset.univ.erase (0 : Fin d),
      ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2 = 1 - ‖(η : EuclideanSpace ℂ (Fin d)) 0‖ ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2) (Finset.mem_univ 0)
    linarith
  rw [h0, hrest_sum]; ring

private lemma star_sectionDiff_dotProduct_eu (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    star (sectionDiff d η) ⬝ᵥ
        (sectionPhase d η • (northPole d : EuclideanSpace ℂ (Fin d)).ofLp) =
      ((‖(η : EuclideanSpace ℂ (Fin d)) 0‖ - 1 : ℝ) : ℂ) := by
  rw [dotProduct, Finset.sum_eq_single (0 : Fin d)]
  · have hdiff0 : sectionDiff d η 0 = (η : EuclideanSpace ℂ (Fin d)) 0 - sectionPhase d η := by
      simp [sectionDiff]
    have hnp0 : (northPole d : EuclideanSpace ℂ (Fin d)).ofLp 0 = 1 := northPole_apply_zero d
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, hnp0, mul_one, hdiff0, star_sub, sub_mul]
    have hu : star (sectionPhase d η) * sectionPhase d η = 1 :=
      Unitary.coe_star_mul_self ⟨sectionPhase d η, sectionPhase_mem_unitary d η⟩
    have hstar : star ((η : EuclideanSpace ℂ (Fin d)) 0) * sectionPhase d η =
        (‖(η : EuclideanSpace ℂ (Fin d)) 0‖ : ℂ) := by
      simpa [star_mul, star_star, mul_comm] using
        congrArg star (star_sectionPhase_mul_apply_zero d η)
    rw [hstar, hu]; simp
  · intro b _ hb; simp [hb]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private def sectionHouseholder (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (hv : sectionDiff d η ≠ 0) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  let v := sectionDiff d η
  let s : ℝ := ∑ i : Fin d, ‖v i‖ ^ 2
  have hvv : star v ⬝ᵥ v = algebraMap ℝ ℂ s := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]; rfl
  have hs_pos : 0 < s := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by by_contra! h; exact hv (funext h)
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  ⟨1 - (2 / s) • Matrix.vecMulVec v (star v),
    Matrix.one_sub_smul_vecMulVec_mem_unitary hvv (by field_simp [hs_pos.ne'])⟩

/-- Measurable unitary section `sphereSection d : S_ℂ^{d-1} → U(d)` mapping `northPole d` to `η`,
constructed as a diagonal phase gate followed by a complex Householder reflection. -/
def sphereSection (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  if hv : sectionDiff d η = 0 then sectionDiag d η
  else sectionHouseholder d η hv * sectionDiag d η

/-- `sphereSection d η` sends `northPole d` to `η`. -/
@[simp]
theorem actSphere_sphereSection_northPole (d : ℕ) [NeZero d]
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere (sphereSection d η) (northPole d) = η := by
  apply Subtype.ext; apply WithLp.ofLp_injective 2
  have hD : ((sectionDiag d η : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      (northPole d : EuclideanSpace ℂ (Fin d)).ofLp =
      sectionPhase d η • (northPole d : EuclideanSpace ℂ (Fin d)).ofLp := by
    ext i; by_cases hi : i = 0 <;> simp [sectionDiag, hi, Matrix.mulVec, dotProduct]
  rw [coe_actSphere, toLinearIsometryEquiv_apply, sphereSection]; dsimp only
  split_ifs with hv
  · change ((sectionDiag d η : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (northPole d : EuclideanSpace ℂ (Fin d)).ofLp = (η : EuclideanSpace ℂ (Fin d)).ofLp
    rw [hD]; ext i; exact (sub_eq_zero.mp (congrFun hv i)).symm
  · have hmul : ((sectionHouseholder d η hv * sectionDiag d η :
          Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (northPole d : EuclideanSpace ℂ (Fin d)).ofLp =
        (1 - (2 / ∑ j : Fin d, ‖sectionDiff d η j‖ ^ 2 : ℝ) •
          Matrix.vecMulVec (sectionDiff d η) (star (sectionDiff d η))) *ᵥ
        (sectionPhase d η • (northPole d : EuclideanSpace ℂ (Fin d)).ofLp) := by
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hD, sectionHouseholder]
    change ((sectionHouseholder d η hv * sectionDiag d η : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) *ᵥ (northPole d : EuclideanSpace ℂ (Fin d)).ofLp =
      (η : EuclideanSpace ℂ (Fin d)).ofLp
    rw [hmul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    have hdot := star_sectionDiff_dotProduct_eu d η
    have hs := sectionDiff_sqNorm_eq d η
    have hne : ∑ j : Fin d, ‖sectionDiff d η j‖ ^ 2 ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin d, sectionDiff d η i ≠ 0 := by
        by_contra! hall; exact hv (funext hall)
      exact (Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖sectionDiff d η j‖)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩).ne'
    have hs_ne : (1 - ‖(η : EuclideanSpace ℂ (Fin d)) 0‖ : ℝ) ≠ 0 := fun h0 ↦
      hne (by rw [hs, h0, mul_zero])
    have hcoef : (2 / ∑ j : Fin d, ‖sectionDiff d η j‖ ^ 2 : ℝ) •
        (((‖(η : EuclideanSpace ℂ (Fin d)) 0‖ - 1 : ℝ) : ℂ) • sectionDiff d η) =
        -sectionDiff d η := by
      rw [hs]
      have hcalcR : (2 / (2 * (1 - ‖(η : EuclideanSpace ℂ (Fin d)) 0‖)) : ℝ) *
          (‖(η : EuclideanSpace ℂ (Fin d)) 0‖ - 1) = -1 := by field_simp [hs_ne]; ring
      have hcalc : ((2 / (2 * (1 - ‖(η : EuclideanSpace ℂ (Fin d)) 0‖)) : ℝ) : ℂ) *
          ((‖(η : EuclideanSpace ℂ (Fin d)) 0‖ - 1 : ℝ) : ℂ) = -1 := by
        rw [← Complex.ofReal_mul, hcalcR, Complex.ofReal_neg, Complex.ofReal_one]
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, hcalc,
        neg_one_mul]
    rw [hdot, hcoef, sub_neg_eq_add]; simp [sectionDiff]

/-- `sphereSection d` is measurable. -/
@[fun_prop]
theorem measurable_sphereSection (d : ℕ) [NeZero d] : Measurable (sphereSection d) := by
  classical
  let Rfn : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → Matrix (Fin d) (Fin d) ℂ :=
    fun η ↦ (1 - (2 / ∑ i : Fin d, ‖sectionDiff d η i‖ ^ 2 : ℝ) •
      Matrix.vecMulVec (sectionDiff d η) (star (sectionDiff d η))) *
      (sectionDiag d η : Matrix (Fin d) (Fin d) ℂ)
  have hDiff := measurable_sectionDiff d
  have hDiag : Measurable fun η ↦ (sectionDiag d η : Matrix (Fin d) (Fin d) ℂ) :=
    continuous_subtype_val.measurable.comp (measurable_sectionDiag d)
  have hs : Measurable fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∑ i : Fin d, ‖sectionDiff d η i‖ ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hDiff).norm.pow_const 2
  have hR : Measurable Rfn := by
    refine Measurable.mul (measurable_const.sub (measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun j ↦ ?_)) hDiag
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.div hs)).mul
      (((measurable_pi_apply i).comp hDiff).mul
        (continuous_star.measurable.comp ((measurable_pi_apply j).comp hDiff)))
  have hite : Measurable fun η ↦
      if η ∈ {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 | sectionDiff d η = 0}
      then (sectionDiag d η : Matrix (Fin d) (Fin d) ℂ) else Rfn η :=
    Measurable.ite ((measurableSet_singleton 0).preimage hDiff) hDiag hR
  have heq : (fun η ↦ (sphereSection d η : Matrix (Fin d) (Fin d) ℂ)) =
      fun η ↦ if η ∈ {η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 | sectionDiff d η = 0}
        then (sectionDiag d η : Matrix (Fin d) (Fin d) ℂ) else Rfn η := funext fun η ↦ by
    rw [sphereSection]; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp [Rfn, sectionHouseholder]
  exact (heq ▸ hite).subtype_mk

end StabilizerAndSection

section Disintegration

private def sphereSectionMulStabilizer (d : ℕ) [NeZero d] :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × Matrix.unitaryGroup (Fin (d - 1)) ℂ →
      Matrix.unitaryGroup (Fin d) ℂ :=
  fun p ↦ sphereSection d p.1 * stabilizerEmb d p.2

private lemma measurable_sphereSectionMulStabilizer (d : ℕ) [NeZero d] :
    Measurable (sphereSectionMulStabilizer d) :=
  ((measurable_sphereSection d).comp measurable_fst).mul
    ((measurable_stabilizerEmb d).comp measurable_snd)

/-- **Quotient measure identity**: for `d ≥ 1`, the product of `uniformSphereMeasure` on
$S_{\mathbb{C}}^{d-1}$ and `haarProbMeasure (d - 1)` on $U(d - 1)$ pushes forward under
`(η, h) ↦ sphereSection d η * stabilizerEmb d h` to `haarProbMeasure d`. -/
theorem map_sphereSection_mul_stabilizerEmb (d : ℕ) [NeZero d] :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).prod
        (haarProbMeasure (d - 1))).map
      (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
          Matrix.unitaryGroup (Fin (d - 1)) ℂ ↦
        sphereSection d p.1 * stabilizerEmb d p.2) =
      haarProbMeasure d := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))
  let μ' := haarProbMeasure (d - 1)
  have hΦ : Measurable (sphereSectionMulStabilizer d) := measurable_sphereSectionMulStabilizer d
  let ν : Measure (Matrix.unitaryGroup (Fin d) ℂ) := (σ.prod μ').map (sphereSectionMulStabilizer d)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    let k : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 →
        Matrix.unitaryGroup (Fin (d - 1)) ℂ := fun η ↦
      extractStabilizer d ((sphereSection d (actSphere g η))⁻¹ * (g * sphereSection d η))
    have hk_meas : Measurable k := (measurable_extractStabilizer d).comp <|
      ((measurable_sphereSection d).comp (continuous_actSphere_right g).measurable).inv.mul
        (measurable_const.mul (measurable_sphereSection d))
    have hk_eq : ∀ η,
        stabilizerEmb d (k η) =
          (sphereSection d (actSphere g η))⁻¹ * (g * sphereSection d η) := fun η ↦ by
      obtain ⟨u, hu⟩ := mem_range_stabilizerEmb_iff.mpr
        (by rw [actSphere_mul, actSphere_mul, actSphere_sphereSection_northPole, actSphere_eq_iff,
          inv_inv, actSphere_sphereSection_northPole] :
          actSphere ((sphereSection d (actSphere g η))⁻¹ * (g * sphereSection d η))
            (northPole d) = northPole d)
      dsimp [k]; rw [← hu, extractStabilizer_stabilizerEmb]
    let T : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
          Matrix.unitaryGroup (Fin (d - 1)) ℂ →
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
          Matrix.unitaryGroup (Fin (d - 1)) ℂ :=
      fun p ↦ (actSphere g p.1, k p.1 * p.2)
    have hT_mp : MeasurePreserving T (σ.prod μ') (σ.prod μ') :=
      (measurePreserving_actSphere g).skew_product (g := fun η h ↦ k η * h)
        ((hk_meas.comp measurable_fst).mul measurable_snd)
        (Filter.Eventually.of_forall fun η ↦ map_mul_left_eq_self μ' (k η))
    have hcomm : (g * ·) ∘ (sphereSectionMulStabilizer d) =
        (sphereSectionMulStabilizer d) ∘ T := funext fun p ↦ by
      dsimp [sphereSectionMulStabilizer, T]
      rw [map_mul, hk_eq p.1, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left]
    change ν.map (g * ·) = ν; dsimp [ν]
    rw [Measure.map_map (measurable_const_mul g) hΦ, hcomm,
      ← Measure.map_map hΦ hT_mp.measurable, hT_mp.map_eq]⟩
  exact eq_haarProbMeasure_of_isMulLeftInvariant d ν

private lemma map_sphereSectionMulStabilizer (d : ℕ) [NeZero d] :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).prod
        (haarProbMeasure (d - 1))).map (sphereSectionMulStabilizer d) =
      haarProbMeasure d :=
  map_sphereSection_mul_stabilizerEmb d

/-- Stabilizer invariance of Lebesgue integrals over `U(d - 1)` for coset representatives with
the same image of `northPole d`. -/
theorem lintegral_stabilizer_eq_of_actSphere_eq {d : ℕ} [NeZero d]
    {g₁ g₂ : Matrix.unitaryGroup (Fin d) ℂ}
    (hg : actSphere g₁ (northPole d) = actSphere g₂ (northPole d))
    (f : Matrix.unitaryGroup (Fin d) ℂ → ℝ≥0∞) :
    ∫⁻ h, f (g₁ * stabilizerEmb d h) ∂haarProbMeasure (d - 1) =
      ∫⁻ h, f (g₂ * stabilizerEmb d h) ∂haarProbMeasure (d - 1) := by
  obtain ⟨u, hu⟩ := mem_range_stabilizerEmb_iff.mpr
    (by rw [actSphere_mul, hg, actSphere_inv_actSphere] :
      actSphere (g₂⁻¹ * g₁) (northPole d) = northPole d)
  have hgu : g₁ = g₂ * stabilizerEmb d u := by rw [hu, mul_inv_cancel_left]
  simp_rw [hgu, mul_assoc, ← map_mul]
  exact lintegral_mul_left_eq_self (fun h ↦ f (g₂ * stabilizerEmb d h)) u

/-- Stabilizer invariance of Bochner integrals over `U(d - 1)` for coset representatives with
the same image of `northPole d`. -/
theorem integral_stabilizer_eq_of_actSphere_eq {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : Matrix.unitaryGroup (Fin d) ℂ}
    (hg : actSphere g₁ (northPole d) = actSphere g₂ (northPole d))
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ h, f (g₁ * stabilizerEmb d h) ∂haarProbMeasure (d - 1) =
      ∫ h, f (g₂ * stabilizerEmb d h) ∂haarProbMeasure (d - 1) := by
  obtain ⟨u, hu⟩ := mem_range_stabilizerEmb_iff.mpr
    (by rw [actSphere_mul, hg, actSphere_inv_actSphere] :
      actSphere (g₂⁻¹ * g₁) (northPole d) = northPole d)
  have hgu : g₁ = g₂ * stabilizerEmb d u := by rw [hu, mul_inv_cancel_left]
  simp_rw [hgu, mul_assoc, ← map_mul]
  exact integral_mul_left_eq_self (fun h ↦ f (g₂ * stabilizerEmb d h)) u

/-- **Sphere quotient integration formula (Lebesgue integral)**: for `d ≥ 1` and any
a.e.-measurable function `f : U(d) → ℝ≥0∞`, `haarProbMeasure d` disintegrates over
`uniformSphereMeasure` and `haarProbMeasure (d - 1)` via `sphereSection`. -/
theorem lintegral_haarProbMeasure_eq_sphere_stabilizer {d : ℕ} [NeZero d]
    {f : Matrix.unitaryGroup (Fin d) ℂ → ℝ≥0∞} (hf : AEMeasurable f (haarProbMeasure d)) :
    ∫⁻ g, f g ∂haarProbMeasure d =
      ∫⁻ η, ∫⁻ h, f (sphereSection d η * stabilizerEmb d h) ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have hΦ : Measurable (sphereSectionMulStabilizer d) := measurable_sphereSectionMulStabilizer d
  have hf_map : AEMeasurable f (((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℂ (Fin d))).prod (haarProbMeasure (d - 1))).map
        (sphereSectionMulStabilizer d)) := by
    rwa [map_sphereSectionMulStabilizer d]
  rw [← map_sphereSectionMulStabilizer d, lintegral_map' hf_map hΦ.aemeasurable]
  exact lintegral_prod (f ∘ sphereSectionMulStabilizer d) (hf_map.comp_measurable hΦ)

/-- **Sphere quotient integration formula (Bochner integral)**: for `d ≥ 1` and any
Haar-integrable function `f : U(d) → E`, `haarProbMeasure d` disintegrates over
`uniformSphereMeasure` and `haarProbMeasure (d - 1)`. -/
theorem integral_haarProbMeasure_eq_sphere_stabilizer {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.unitaryGroup (Fin d) ℂ → E} (hf : Integrable f (haarProbMeasure d)) :
    ∫ g, f g ∂haarProbMeasure d =
      ∫ η, ∫ h, f (sphereSection d η * stabilizerEmb d h) ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have hΦ : Measurable (sphereSectionMulStabilizer d) := measurable_sphereSectionMulStabilizer d
  have hf_map : Integrable f (((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℂ (Fin d))).prod (haarProbMeasure (d - 1))).map
        (sphereSectionMulStabilizer d)) := by
    rwa [map_sphereSectionMulStabilizer d]
  rw [← map_sphereSectionMulStabilizer d,
    integral_map hΦ.aemeasurable hf_map.aestronglyMeasurable]
  exact integral_prod (f ∘ sphereSectionMulStabilizer d)
    ((integrable_map_measure hf_map.aestronglyMeasurable hΦ.aemeasurable).mp hf_map)

/-- **Sphere quotient integration formula for arbitrary coset representatives (Bochner)**. -/
theorem integral_haarProbMeasure_eq_sphere_stabilizer_of_actSphere_eq {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g_rep : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → Matrix.unitaryGroup (Fin d) ℂ)
    (hg_rep : ∀ η, actSphere (g_rep η) (northPole d) = η)
    {f : Matrix.unitaryGroup (Fin d) ℂ → E} (hf : Integrable f (haarProbMeasure d)) :
    ∫ g, f g ∂haarProbMeasure d =
      ∫ η, ∫ h, f (g_rep η * stabilizerEmb d h) ∂haarProbMeasure (d - 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  rw [integral_haarProbMeasure_eq_sphere_stabilizer hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
    integral_stabilizer_eq_of_actSphere_eq (by rw [actSphere_sphereSection_northPole, hg_rep η]) f)

/-- **Single-column law**: for `d ≥ 1` and any `j : Fin d`, the `j`-th column of a Haar-distributed
unitary matrix has law `uniformSphereMeasure (EuclideanSpace ℂ (Fin d))`. -/
@[simp]
theorem map_colVec_haarProbMeasure (d : ℕ) [NeZero d] (j : Fin d) :
    (haarProbMeasure d).map (fun U ↦ colVec U j) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have h0 : (haarProbMeasure d).map (fun U ↦ colVec U 0) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
    have hΦ : Measurable (sphereSectionMulStabilizer d) := measurable_sphereSectionMulStabilizer d
    rw [← map_sphereSectionMulStabilizer d,
      Measure.map_map (continuous_colVec 0).measurable hΦ]
    have hcomp : (fun U ↦ colVec U 0) ∘ sphereSectionMulStabilizer d = Prod.fst := funext fun p ↦ by
      dsimp [sphereSectionMulStabilizer]; rw [colVec_zero, actSphere_mul,
        actSphere_stabilizerEmb_northPole, actSphere_sphereSection_northPole]
    rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]
  have hr := congrArg (Measure.map (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ colVec U j))
    (map_mul_right_permutationUnitary_haarProbMeasure d (Equiv.swap 0 j))
  rw [Measure.map_map (continuous_colVec j).measurable
    (continuous_mul_const (Matrix.permutationUnitary (Equiv.swap 0 j))).measurable] at hr
  have hfun : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ colVec U j) ∘
      (· * Matrix.permutationUnitary (Equiv.swap 0 j)) =
      fun U ↦ colVec U 0 := funext fun U ↦ by simp [colVec_mul_permutationUnitary]
  rw [hfun, h0] at hr; exact hr.symm

/-- **Conjugated row law**: for `d ≥ 1` and any `i : Fin d`, the conjugated `i`-th row
`colVec (star U) i` has law `uniformSphereMeasure (EuclideanSpace ℂ (Fin d))`. -/
@[simp]
theorem map_conjRowVec_haarProbMeasure (d : ℕ) [NeZero d] (i : Fin d) :
    (haarProbMeasure d).map (fun U ↦ colVec (star U) i) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have hcomp : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ colVec (star U) i) =
      (fun U ↦ colVec U i) ∘ (fun U ↦ star U) := rfl
  rw [hcomp, ← Measure.map_map (continuous_colVec i).measurable continuous_star.measurable,
    map_conjTranspose_haarProbMeasure, map_colVec_haarProbMeasure]

/-- **Two-column joint law**: for `d ≥ 2` and `j ≠ k`, the joint law of `(colVec P j, colVec P k)`
under `haarProbMeasure d` equals the pushforward of
`uniformSphereMeasure (d) × uniformSphereMeasure (d - 1)` under
`(η, ν) ↦ (η, actSphere (sphereSection d η) (embedSuccSphere d ν))`. -/
theorem map_col_pair_haarProbMeasure (d : ℕ) [NeZero d] [NeZero (d - 1)]
    {j k : Fin d} (hjk : j ≠ k) :
    (haarProbMeasure d).map (fun P ↦ (colVec P j, colVec P k)) =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1))))).map
        (fun p ↦ (p.1, actSphere (sphereSection d p.1) (embedSuccSphere d p.2))) := by
  let k₁ : Fin d := ⟨1, by have := NeZero.pos (d - 1); omega⟩
  have h01 : (haarProbMeasure d).map (fun P ↦ (colVec P 0, colVec P k₁)) =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1))))).map
        (fun p ↦ (p.1, actSphere (sphereSection d p.1) (embedSuccSphere d p.2))) := by
    let Φ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
        Matrix.unitaryGroup (Fin (d - 1)) ℂ → Matrix.unitaryGroup (Fin d) ℂ :=
      fun p ↦ sphereSection d p.1 * stabilizerEmb d p.2
    have hΦ : Measurable Φ :=
      ((measurable_sphereSection d).comp measurable_fst).mul
        ((measurable_stabilizerEmb d).comp measurable_snd)
    rw [← map_sphereSection_mul_stabilizerEmb d, Measure.map_map
      ((continuous_colVec 0).measurable.prodMk (continuous_colVec k₁).measurable) hΦ]
    have hcomp : (fun P ↦ (colVec P 0, colVec P k₁)) ∘ Φ =
        (fun q : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 ↦
          (q.1, actSphere (sphereSection d q.1) (embedSuccSphere d q.2))) ∘
        Prod.map id (fun h ↦ colVec h 0) := funext fun p ↦ by
      dsimp [Φ]; congr 1
      · rw [colVec_zero, actSphere_mul, actSphere_stabilizerEmb_northPole,
          actSphere_sphereSection_northPole]
      · have hk₁ : (⟨EuclideanSpace.single k₁ (1 : ℂ), by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) =
            embedSuccSphere d (northPole (d - 1)) := by
          ext i; by_cases hi : i = 0
          · subst hi; simp [k₁]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
            let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
            have hi' : (⟨i'.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp [i']; omega)
            conv_rhs => rw [← hi', embedSuccSphere_apply_succ]
            by_cases hi1 : i.val = 1
            · have hi1' : i' = 0 := Fin.ext (by simp [i']; omega)
              have hik₁ : i = k₁ := Fin.ext hi1
              simp [hi1', hik₁]
            · have hne0 : i' ≠ 0 := fun h0 ↦
                hi1 (by have := congrArg Fin.val h0; simp [i'] at this; omega)
              have hnek : i ≠ k₁ := fun hk ↦
                hi1 (by have := congrArg Fin.val hk; simp [k₁] at this; omega)
              simp [hne0, hnek]
        rw [colVec_def, hk₁, actSphere_mul, actSphere_stabilizerEmb_embedSuccSphere, colVec_zero]
    have hmap_fst : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 ↦
        (p.1, actSphere (sphereSection d p.1) (embedSuccSphere d p.2)) :=
      measurable_fst.prodMk <| continuous_actSphere.measurable.comp <|
        ((measurable_sphereSection d).comp measurable_fst).prodMk
          ((continuous_embedSuccSphere d).measurable.comp measurable_snd)
    have hprod_map : Measurable (Prod.map (id : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → _)
        (fun h : Matrix.unitaryGroup (Fin (d - 1)) ℂ ↦ colVec h 0)) :=
      measurable_id.prodMap (continuous_colVec 0).measurable
    rw [hcomp, ← Measure.map_map hmap_fst hprod_map,
      ← Measure.map_prod_map _ _ measurable_id (continuous_colVec 0).measurable,
      Measure.map_id, map_colVec_haarProbMeasure (d - 1) 0]
  let τ : Equiv.Perm (Fin d) := Equiv.swap 0 j
  let σ : Equiv.Perm (Fin d) := (Equiv.swap k₁ (τ.symm k)).trans τ
  have hσ0 : σ 0 = j := by
    have h0k₁ : (0 : Fin d) ≠ k₁ := fun h0 ↦ by have := congrArg Fin.val h0; simp [k₁] at this
    have h0τ : (0 : Fin d) ≠ τ.symm k := fun h0 ↦ hjk <| by
      have hk0 : τ 0 = k := by rw [h0]; simp
      simpa [τ] using hk0
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h0k₁ h0τ]; simp [τ]
  have hσ1 : σ k₁ = k := by simp [σ]
  have hr := congrArg (Measure.map (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
      (colVec P 0, colVec P k₁))) (map_mul_right_permutationUnitary_haarProbMeasure d σ)
  rw [Measure.map_map ((continuous_colVec 0).measurable.prodMk (continuous_colVec k₁).measurable)
    (continuous_mul_const (Matrix.permutationUnitary σ)).measurable] at hr
  have hfun : (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ (colVec P 0, colVec P k₁)) ∘
      (· * Matrix.permutationUnitary σ) = fun P ↦ (colVec P j, colVec P k) := funext fun P ↦ by
    simp only [Function.comp_apply, colVec_mul_permutationUnitary, hσ0, hσ1]
  rw [hfun] at hr; exact hr.trans h01

/-- **Two-column Bochner conditioning**: for `d ≥ 2`, `j ≠ k`, and any integrable `f`,
integrating `f (colVec P j, colVec P k)` over `haarProbMeasure d` equals the nested integral
over `η ~ uniformSphereMeasure (d)` and `ν ~ uniformSphereMeasure (d - 1)`. -/
theorem integral_col_pair_haarProbMeasure {d : ℕ} [NeZero d] [NeZero (d - 1)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : Fin d} (hjk : j ≠ k)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → E}
    (hf_meas : AEStronglyMeasurable f
      ((haarProbMeasure d).map (fun P ↦ (colVec P j, colVec P k))))
    (hf : Integrable (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ f (colVec P j, colVec P k))
      (haarProbMeasure d)) :
    ∫ P, f (colVec P j, colVec P k) ∂haarProbMeasure d =
      ∫ η, ∫ ν, f (η, actSphere (sphereSection d η) (embedSuccSphere d ν))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    fun p ↦ (p.1, actSphere (sphereSection d p.1) (embedSuccSphere d p.2))
  have hg : Measurable g := measurable_fst.prodMk <| continuous_actSphere.measurable.comp <|
    ((measurable_sphereSection d).comp measurable_fst).prodMk
      ((continuous_embedSuccSphere d).measurable.comp measurable_snd)
  have hpair : Measurable fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ (colVec P j, colVec P k) :=
    (continuous_colVec j).measurable.prodMk (continuous_colVec k).measurable
  have hf_int : Integrable f ((haarProbMeasure d).map (fun P ↦ (colVec P j, colVec P k))) :=
    (integrable_map_measure hf_meas hpair.aemeasurable).mpr hf
  rw [← integral_map hpair.aemeasurable hf_meas]
  rw [map_col_pair_haarProbMeasure d hjk] at hf_int ⊢
  rw [integral_map hg.aemeasurable hf_int.aestronglyMeasurable]
  exact integral_prod (f ∘ g)
    ((integrable_map_measure hf_int.aestronglyMeasurable hg.aemeasurable).mp hf_int)

end Disintegration

end Matrix.UnitaryGroup
