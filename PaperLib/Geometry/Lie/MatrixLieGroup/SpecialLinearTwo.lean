module

public import PaperLib.LinearAlgebra.Projectivization.RealLineTopology
public import PaperLib.Topology.LocallyCompactGroupLie.SolvableRadical

import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
import PaperLib.Geometry.Lie.MatrixLieGroup.Flow
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Lie Structure, Maximal Compact Subgroups, and Radical of `SL(2, ℝ)`

This module establishes the Lie-group invariants of `SL(2, ℝ)` and its maximal compact subgroup
`SO(2)` (`Matrix.SpecialLinearGroup.so2Subgroup`) under standard Lean axioms:

* the topological group isomorphism `Matrix.SpecialLinearGroup.so2Subgroup ≃ₜ* Circle`,
  maximal compactness of `so2Subgroup`, and `TopologicalGroup.lieDim so2Subgroup = 1`;
* the finite-dimensional smooth real Lie group structure, connectedness, and smooth dimension
  `TopologicalGroup.lieDim SL(2, ℝ) = 3` (via Cartan's embedded manifold structure on
  `PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ` and the `TauCeti.slFinTwoBasis` basis of
  $\mathfrak{sl}_2(\mathbb{R})$);
* the exact maximal-compact dimension `TopologicalGroup.maxCompactDim SL(2, ℝ) = 1` (by
  conjugacy of all maximal compact subgroups of `SL(2, ℝ)` to `so2Subgroup`);
* triviality of the connected solvable radical `TopologicalGroup.lieRadical SL(2, ℝ) = ⊥` (via
  simplicity and non-solvability of `PSL(2, ℝ)` together with finiteness of the center of
  `SL(2, ℝ)`).

## Main declarations

* `PaperLib.Matrix.SpecialLinearGroup.so2SubgroupContinuousMulEquivCircle`,
  `PaperLib.Matrix.SpecialLinearGroup.so2SubgroupContinuousMulEquivCircle_apply_coe`,
  `PaperLib.Matrix.SpecialLinearGroup.so2SubgroupContinuousMulEquivCircle_symm_apply_coe`,
  `PaperLib.Matrix.SpecialLinearGroup.isMaximalCompact_so2Subgroup`,
  `PaperLib.Matrix.SpecialLinearGroup.lieDim_so2Subgroup`.
* `PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_sl2_real`,
  `PaperLib.TopologicalGroup.connectedSpace_sl2_real`,
  `PaperLib.TopologicalGroup.lieDim_sl2_real`,
  `PaperLib.TopologicalGroup.maxCompactDim_sl2_real`,
  `PaperLib.TopologicalGroup.lieRadical_sl2_real`.
-/

public section

open Filter Set Topology
open scoped MatrixGroups Pointwise

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

private lemma so2Subgroup_entry_rels {k : SL(2, ℝ)} (hk : k ∈ so2Subgroup) :
    k 1 1 = k 0 0 ∧ k 0 1 = -k 1 0 ∧ k 0 0 ^ 2 + k 1 0 ^ 2 = 1 := by
  obtain ⟨θ, rfl⟩ := exists_rotation_eq_of_mem_so2Subgroup hk
  refine ⟨by simp, by simp, ?_⟩
  simp only [coe_rotation, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero,
    _root_.Matrix.cons_val_one, _root_.Matrix.cons_val', _root_.Matrix.empty_val', neg_sq]
  exact Real.cos_sq_add_sin_sq θ

private lemma matrix_of_circle_mem_so2Subgroup (z : Circle) :
    (⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
      rw [_root_.Matrix.det_fin_two_of]
      have hnorm : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        simpa [Complex.normSq_apply] using Circle.normSq_coe z
      linarith⟩ : SL(2, ℝ)) ∈ so2Subgroup := by
  refine mem_so2Subgroup_iff.mpr ?_
  rw [TauCeti.mem_unitarySubgroup_GL_iff]
  dsimp only [toGL]
  have hnorm : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Circle.normSq_coe z
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [coe_inv, MonoidHom.coe_mk, OneHom.coe_mk,
    adjugate_fin_two_of, neg_neg, Fin.zero_eta, Fin.isValue, _root_.Matrix.mul_apply, of_apply,
    cons_val', cons_val_fin_one, cons_val_zero, transpose_apply, Fin.sum_univ_two, cons_val_one,
    mul_neg, neg_mul, one_apply_eq, one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
    Fin.mk_one]
  · exact hnorm
  · ring
  · ring
  · linear_combination hnorm

/-- Canonical topological group isomorphism `SO(2) ≃ₜ* Circle`, identifying a rotation matrix
`k ∈ so2Subgroup` with the unit complex number `k₀₀ + i k₁₀ ∈ Circle`. -/
noncomputable def so2SubgroupContinuousMulEquivCircle : so2Subgroup ≃ₜ* Circle where
  toFun k := ⟨((k : SL(2, ℝ)) 0 0 : ℂ) + ((k : SL(2, ℝ)) 1 0 : ℂ) * Complex.I, by
    refine mem_sphere_zero_iff_norm.mpr ?_
    have h := (so2Subgroup_entry_rels k.2).2.2
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    rw [h, Real.sqrt_one]⟩
  invFun z := ⟨⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    rw [_root_.Matrix.det_fin_two_of]
    have hnorm : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using Circle.normSq_coe z
    linarith⟩, matrix_of_circle_mem_so2Subgroup z⟩
  left_inv k := by
    obtain ⟨h11, h01, _⟩ := so2Subgroup_entry_rels k.2
    refine Subtype.ext (_root_.Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp [h11, h01]
  right_inv z := by
    apply Circle.ext
    simp
  map_mul' a b := by
    obtain ⟨ha11, ha01, _⟩ := so2Subgroup_entry_rels a.2
    obtain ⟨hb11, hb01, _⟩ := so2Subgroup_entry_rels b.2
    apply Circle.ext
    refine Eq.trans ?_ (Circle.coe_mul _ _).symm
    simp only [Subgroup.coe_mul, _root_.Matrix.SpecialLinearGroup.coe_mul,
      _root_.Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha11, ha01]
    apply Complex.ext
    · simp; ring
    · simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoe : Continuous fun k : so2Subgroup ↦
        ((k : SL(2, ℝ)) : _root_.Matrix (Fin 2) (Fin 2) ℝ) :=
      continuous_induced_dom.comp continuous_subtype_val
    have h00 : Continuous fun k : so2Subgroup ↦ ((k : SL(2, ℝ)) 0 0 : ℂ) :=
      Complex.continuous_ofReal.comp (hcoe.matrix_elem 0 0)
    have h10 : Continuous fun k : so2Subgroup ↦ ((k : SL(2, ℝ)) 1 0 : ℂ) :=
      Complex.continuous_ofReal.comp (hcoe.matrix_elem 1 0)
    exact h00.add (h10.mul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
    have hre : Continuous fun z : Circle ↦ (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Circle ↦ (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact hre
    · exact him.neg
    · exact him
    · exact hre

@[simp, grind =]
theorem so2SubgroupContinuousMulEquivCircle_apply_coe (k : so2Subgroup) :
    (so2SubgroupContinuousMulEquivCircle k : ℂ) =
      ((k : SL(2, ℝ)) 0 0 : ℂ) + ((k : SL(2, ℝ)) 1 0 : ℂ) * Complex.I := by
  unfold so2SubgroupContinuousMulEquivCircle
  rfl

@[simp, grind =]
theorem so2SubgroupContinuousMulEquivCircle_symm_apply_coe (z : Circle) :
    ((so2SubgroupContinuousMulEquivCircle.symm z : SL(2, ℝ)) :
        _root_.Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  unfold so2SubgroupContinuousMulEquivCircle
  rfl

/-- `Matrix.SpecialLinearGroup.so2Subgroup` is a maximal compact subgroup of `SL(2, ℝ)`. -/
theorem isMaximalCompact_so2Subgroup : so2Subgroup.IsMaximalCompact := by
  rw [Subgroup.isMaximalCompact_iff, so2Subgroup_def]
  have hmax := maximal_isCompact_comap_unitarySubgroup (𝕜 := ℝ) (ι := Fin 2)
  exact ⟨hmax.1, fun K' hK' hle ↦ le_antisymm hle (hmax.2 hK' hle)⟩

/-- The intrinsic smooth dimension of `so2Subgroup` equals `1`. -/
theorem lieDim_so2Subgroup : _root_.TopologicalGroup.lieDim so2Subgroup = 1 := by
  rw [_root_.TopologicalGroup.lieDim_congr so2SubgroupContinuousMulEquivCircle,
    _root_.TopologicalGroup.lieDim_circle]

end PaperLib.Matrix.SpecialLinearGroup

namespace PaperLib.TopologicalGroup

open _root_.TopologicalGroup

private def sl2RealContinuousMulEquivSubgroup :
    SL(2, ℝ) ≃ₜ* PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ where
  toFun A := ⟨_root_.Matrix.SpecialLinearGroup.toGL A,
    PaperLib.Matrix.mem_specialLinearMatrixSubgroup_iff.mpr A.2⟩
  invFun g := ⟨(g.1 : _root_.Matrix (Fin 2) (Fin 2) ℝ),
    PaperLib.Matrix.mem_specialLinearMatrixSubgroup_iff.mp g.2⟩
  left_inv A := Subtype.ext (_root_.Matrix.SpecialLinearGroup.coe_GL_coe_matrix A)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' A B := Subtype.ext (map_mul _root_.Matrix.SpecialLinearGroup.toGL A B)
  continuous_toFun := _root_.Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

section SL2LieHelpers

open scoped Matrix.Norms.Operator Manifold ContDiff
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lieDim_specialLinearMatrixSubgroup_aux :
    IsFiniteDimRealLieGroup (PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ) ∧
      lieDim (PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ) = 3 := by
  let G := PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ
  let cs := PaperLib.Matrix.matrixGroupChartedSpace G
  let hLie : LieGroup 𝓘(ℝ, PaperLib.Matrix.matrixLieModel G) ∞ G :=
    PaperLib.Matrix.matrixGroupLieGroup G
  let _ := cs
  have _ : LieGroup 𝓘(ℝ, PaperLib.Matrix.matrixLieModel G) ∞ G := hLie
  have _ : T2Space G := inferInstance
  let eUnits :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := _root_.Matrix (Fin 2) (Fin 2) ℝ)).toLinearEquiv
  have hmem : ∀ d : LeftInvariantDerivation
        𝓘(ℝ, _root_.Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ),
      d ∈ (TauCeti.Lie.lieSubalgebraOfSubgroup
          (I := 𝓘(ℝ, _root_.Matrix (Fin 2) (Fin 2) ℝ)) G).toSubmodule ↔
        eUnits d ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
    intro d
    let X : _root_.Matrix (Fin 2) (Fin 2) ℝ := eUnits d
    have hd : d =
        (TauCeti.Lie.unitsLieAlgebraLieEquiv
          (R := _root_.Matrix (Fin 2) (Fin 2) ℝ)).symm X :=
      ((TauCeti.Lie.unitsLieAlgebraLieEquiv
        (R := _root_.Matrix (Fin 2) (Fin 2) ℝ)).symm_apply_apply d).symm
    rw [LieSubalgebra.mem_toSubmodule, hd,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        (PaperLib.Matrix.IsMatrixLieGroup.isClosed (G := G)) X]
    rw [← hd]
    simp only [G, PaperLib.Matrix.mem_specialLinearMatrixSubgroup_iff, TauCeti.expUnit_coe]
    exact _root_.Matrix.forall_det_exp_smul_eq_one_iff_mem_sl X
  let eModel : PaperLib.Matrix.matrixLieModel G ≃ₗ[ℝ] LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    { toFun := fun d ↦ ⟨eUnits d.1, (hmem d.1).mp d.2⟩
      invFun := fun X ↦ ⟨eUnits.symm X.1, (hmem (eUnits.symm X.1)).mpr (by simp)⟩
      left_inv := fun d ↦ Subtype.ext (eUnits.symm_apply_apply d.1)
      right_inv := fun X ↦ Subtype.ext (eUnits.apply_symm_apply X.1)
      map_add' := fun a b ↦ Subtype.ext (eUnits.map_add a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (eUnits.map_smul c a.1) }
  have _ : FiniteDimensional ℝ (PaperLib.Matrix.matrixLieModel G) :=
    eModel.symm.finiteDimensional
  refine ⟨isFiniteDimRealLieGroup_of_lieGroup (E := PaperLib.Matrix.matrixLieModel G) (G := G),
    ?_⟩
  rw [lieDim_of_lieGroup (E := PaperLib.Matrix.matrixLieModel G) (G := G), eModel.finrank_eq,
    Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℝ), Fintype.card_fin]

end SL2LieHelpers

private lemma lieDim_specialLinearMatrixSubgroup_fin_two :
    IsFiniteDimRealLieGroup (PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ) ∧
      lieDim (PaperLib.Matrix.specialLinearMatrixSubgroup (Fin 2) ℝ) = 3 :=
  lieDim_specialLinearMatrixSubgroup_aux

/-- `SL(2, ℝ)` is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_sl2_real : IsFiniteDimRealLieGroup SL(2, ℝ) :=
  lieDim_specialLinearMatrixSubgroup_fin_two.1.of_continuousMulEquiv
    sl2RealContinuousMulEquivSubgroup

/-- `SL(2, ℝ)` is a connected topological space. -/
theorem connectedSpace_sl2_real : ConnectedSpace SL(2, ℝ) :=
  connectedSpace_iff_univ.mpr _root_.Matrix.SpecialLinearGroup.isPathConnected_sl2_real.isConnected

/-- The intrinsic smooth dimension of `SL(2, ℝ)` equals `3`. -/
theorem lieDim_sl2_real : lieDim SL(2, ℝ) = 3 := by
  rw [lieDim_congr sl2RealContinuousMulEquivSubgroup,
    lieDim_specialLinearMatrixSubgroup_fin_two.2]

private def conjContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private def subgroupOfConjContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K H : Subgroup G} {g : G} (hKH : K = MulAut.conj g • H) :
    K ≃ₜ* H where
  toFun x := ⟨(MulAut.conj g)⁻¹ x.1, by
    have hx : x.1 ∈ MulAut.conj g • H := hKH ▸ x.2
    obtain ⟨h, hh, hhx⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [← hhx, MulAut.smul_def]
    change (MulAut.conj g).symm (MulAut.conj g h) ∈ H
    rwa [MulEquiv.symm_apply_apply]⟩
  invFun h := ⟨MulAut.conj g h.1, hKH ▸
    (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨h.1, h.2, rfl⟩⟩
  left_inv x := Subtype.ext (MulEquiv.apply_symm_apply (MulAut.conj g) x.1)
  right_inv h := Subtype.ext (MulEquiv.symm_apply_apply (MulAut.conj g) h.1)
  map_mul' a b := Subtype.ext (map_mul (MulAut.conj g)⁻¹ a.1 b.1)
  continuous_toFun :=
    (((conjContinuousMulEquiv g).symm.continuous).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((conjContinuousMulEquiv g).continuous).comp continuous_subtype_val).subtype_mk _

/-- The maximal-compact smooth dimension of `SL(2, ℝ)` equals `1`. -/
theorem maxCompactDim_sl2_real : maxCompactDim SL(2, ℝ) = 1 := by
  rw [maxCompactDim_def]
  have hset : { d : ℕ | ∃ K : Subgroup SL(2, ℝ), K.IsMaximalCompact ∧ d = lieDim K } = {1} := by
    ext d
    constructor
    · rintro ⟨K, hK, rfl⟩
      have hmax : Maximal (fun H : Subgroup SL(2, ℝ) ↦ IsCompact (H : Set SL(2, ℝ))) K :=
        ⟨hK.isCompact, fun K' hK' hle ↦ (hK.eq_of_le hK' hle).symm.le⟩
      obtain ⟨g, hg⟩ := _root_.Matrix.SpecialLinearGroup.maximal_isCompact_iff.mp hmax
      have hg' : K = MulAut.conj g • _root_.Matrix.SpecialLinearGroup.so2Subgroup := by
        simpa [_root_.Matrix.SpecialLinearGroup.so2Subgroup_def] using hg
      rw [Set.mem_singleton_iff, lieDim_congr (subgroupOfConjContinuousMulEquiv hg'),
        PaperLib.Matrix.SpecialLinearGroup.lieDim_so2Subgroup]
    · intro hd
      rw [Set.mem_singleton_iff] at hd
      exact ⟨_root_.Matrix.SpecialLinearGroup.so2Subgroup,
        PaperLib.Matrix.SpecialLinearGroup.isMaximalCompact_so2Subgroup,
        hd.trans PaperLib.Matrix.SpecialLinearGroup.lieDim_so2Subgroup.symm⟩
  rw [hset, csSup_singleton]

/-- The connected solvable Lie radical of `SL(2, ℝ)` is trivial. -/
theorem lieRadical_sl2_real : lieRadical SL(2, ℝ) = ⊥ := by
  let R : Subgroup SL(2, ℝ) := lieRadical SL(2, ℝ)
  have _ : R.Normal := lieRadical_normal SL(2, ℝ)
  have _ : ConnectedSpace R := connectedSpace_lieRadical isFiniteDimRealLieGroup_sl2_real
  have _ : Group.IsSolvable R := isSolvable_lieRadical isFiniteDimRealLieGroup_sl2_real
  have hcomm : commutator SL(2, ℝ) = ⊤ :=
    _root_.Matrix.SpecialLinearGroup.commutator_eq_top (ι := Fin 2) (F := ℝ) (a := 2)
      two_ne_zero (by norm_num)
  have hsimple : IsSimpleGroup PSL(2, ℝ) :=
    _root_.Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top hcomm
  let π : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have _ : (R.map π).Normal := Subgroup.Normal.map ‹_› π (QuotientGroup.mk'_surjective _)
  rcases hsimple.eq_bot_or_eq_top_of_normal (R.map π) with hbot | htop
  · have hle : R ≤ Subgroup.center SL(2, ℝ) := fun x hx ↦ by
      have hmem : π x ∈ R.map π := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      rw [← QuotientGroup.ker_mk' (Subgroup.center SL(2, ℝ)), MonoidHom.mem_ker]
      exact hmem
    have _ : Finite (Subgroup.center SL(2, ℝ)) := _root_.Matrix.SpecialLinearGroup.finite_center
    have _ : Finite R := Finite.of_injective
      (fun x : R ↦ (⟨x.1, hle x.2⟩ : Subgroup.center SL(2, ℝ)))
      fun a b hab ↦
        Subtype.ext (congrArg (fun y : Subgroup.center SL(2, ℝ) ↦ (y : SL(2, ℝ))) hab)
    have _ : T2Space SL(2, ℝ) := isFiniteDimRealLieGroup_sl2_real.t2Space
    have _ : T2Space R := inferInstance
    have _ : DiscreteTopology R := inferInstance
    have _ : Subsingleton R := subsingleton_of_preconnected_totallyDisconnected
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : R) 1),
      fun hx ↦ hx ▸ R.one_mem⟩
  · exfalso
    let f : R →* PSL(2, ℝ) := π.comp R.subtype
    have hf : Function.Surjective f := fun y ↦ by
      have hy : y ∈ R.map π := htop.symm ▸ Subgroup.mem_top y
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hsolv_psl : Group.IsSolvable PSL(2, ℝ) := Group.isSolvable_of_surjective hf
    have hcomm_psl : commutator PSL(2, ℝ) = ⊤ :=
      SL2Simple.PSL_commutator_eq_top ⟨2, two_ne_zero, by norm_num⟩
    have hder : ∀ k : ℕ, Subgroup.derivedSeries PSL(2, ℝ) k = ⊤ := fun k ↦ by
      induction k with
      | zero => exact Subgroup.derivedSeries_zero _
      | succ k ih =>
          rw [Subgroup.derivedSeries_succ, ih]
          exact hcomm_psl
    obtain ⟨k, hk⟩ := hsolv_psl
    have hbt : (⊥ : Subgroup PSL(2, ℝ)) = ⊤ := hk.symm.trans (hder k)
    exact bot_ne_top hbt

end PaperLib.TopologicalGroup
