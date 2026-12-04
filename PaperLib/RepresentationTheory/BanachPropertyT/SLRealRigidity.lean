module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.DiscreteLattice
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
public import PaperLib.RepresentationTheory.BanachPropertyT.FixedPoint
public import PaperLib.RepresentationTheory.BanachPropertyT.Lattice
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Rigidity of `SL(n, ℝ)`: Borel--Harish-Chandra, Cartan SVD, `SL_2(ℝ)` Mautner, and Generation

This module provides (under standard Lean axioms) Lie-theoretic and metric rigidity infrastructure
for real special
linear groups `Matrix.SpecialLinearGroup (Fin n) ℝ` and their arithmetic lattices:

1. **Borel--Harish-Chandra lattice bridge**: `isLattice_of_isMeasureLattice`,
   `exists_isLattice_specialLinearIntSubgroup`, and `range_map_intCast_eq_specialLinearIntSubgroup`.
2. **Cartan / SVD decomposition**: `isCompact_specialOrthogonal_slReal` and
   `exists_cartan_svd_slReal` factoring every `g : SL (Fin n) ℝ` as `k * a * l` with `k, l`
   special orthogonal and `a` positive antitone diagonal of determinant `1`.
3. **Bader--Gelander `SL_2(ℝ)` Metric Mautner, bounded elementary generation, and root
   propagation**: `sl2_mautner_conjugation_eq`, `sl2_metricMautner_of_transvection_fixed`,
   `isBoundedlyGeneratedBy_elementarySubgroupSLReal`, and
   `slReal_fix_of_transvection_fixed`.

Unconditional `SL(n, ℝ)` metric Mautner and reflexive Howe--Moore are proved in
`PaperLib.RepresentationTheory.BanachPropertyT.RealHoweMoore`.

## Main declarations

- `BanachPropertyT.isLattice_of_isMeasureLattice`
- `BanachPropertyT.exists_isLattice_specialLinearIntSubgroup`
- `BanachPropertyT.range_map_intCast_eq_specialLinearIntSubgroup`
- `BanachPropertyT.isCompact_specialOrthogonal_slReal`
- `BanachPropertyT.exists_cartan_svd_slReal`
- `BanachPropertyT.elementarySubgroupSLReal`
- `BanachPropertyT.elementarySubgroupSLReal_def`
- `BanachPropertyT.mem_elementarySubgroupSLReal_iff`
- `BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroupSLReal`
- `BanachPropertyT.sl2_mautner_conjugation_eq`
- `BanachPropertyT.sl2_metricMautner_of_transvection_fixed`
- `BanachPropertyT.slReal_fix_of_transvection_fixed`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups

namespace BanachPropertyT

universe u

/-! ### 1. Borel--Harish-Chandra Bridge to `Subgroup.IsLattice` -/

section BorelHarishChandraBridge

/-- Every finite-covolume measure lattice `Γ.IsMeasureLattice μ` satisfies `Γ.IsLattice μ`. -/
theorem isLattice_of_isMeasureLattice {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {Γ : Subgroup G} {μ : Measure G} (h : Γ.IsMeasureLattice μ) :
    Γ.IsLattice μ :=
  h.isLattice

/-- For every `n ≥ 1`, `SL(n, ℝ)` admits a regular left Haar measure for which
`Dynamics.specialLinearIntSubgroup n` is a lattice (`Subgroup.IsLattice`). -/
theorem exists_isLattice_specialLinearIntSubgroup (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧ (Dynamics.specialLinearIntSubgroup n).IsLattice μ := by
  obtain ⟨-, μSL, hHaar, hReg, hLat⟩ := Dynamics.borelHarishChandra_pglIntLattice_proof hn
  exact ⟨μSL, hHaar, hReg, isLattice_of_isMeasureLattice hLat⟩

/-- The image of `SL(n, ℤ) →* SL(n, ℝ)` under integer-to-real entrywise coercion equals
`Dynamics.specialLinearIntSubgroup n`. -/
theorem range_map_intCast_eq_specialLinearIntSubgroup (n : ℕ) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℤ →*
        Matrix.SpecialLinearGroup (Fin n) ℝ).range =
      Dynamics.specialLinearIntSubgroup n := by
  ext g
  exact (Dynamics.mem_specialLinearIntSubgroup_iff g).symm

end BorelHarishChandraBridge

/-! ### 2. Cartan / SVD Decomposition of `SL(n, ℝ)` -/

section CartanSVD

/-- The set `{k : SL(n, ℝ) | k.1ᵀ * k.1 = 1}` of special orthogonal matrices is compact. -/
theorem isCompact_specialOrthogonal_slReal (n : ℕ) :
    IsCompact {k : Matrix.SpecialLinearGroup (Fin n) ℝ | k.1ᵀ * k.1 = 1} := by
  have hcomp_su : IsCompact (Matrix.specialUnitaryGroup (Fin n) ℝ :
      Set (Matrix (Fin n) (Fin n) ℝ)) :=
    TauCeti.Matrix.isCompact_specialUnitaryGroup
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : Matrix.SpecialLinearGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val
  have hsub : (Matrix.specialUnitaryGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      Set.range (Subtype.val : Matrix.SpecialLinearGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    rintro A hA
    exact ⟨⟨A, (Matrix.mem_specialUnitaryGroup_iff.mp hA).2⟩, rfl⟩
  have hpre : IsCompact (Subtype.val ⁻¹' (Matrix.specialUnitaryGroup (Fin n) ℝ :
      Set (Matrix (Fin n) (Fin n) ℝ))) :=
    (hemb.isCompact_preimage_iff hsub).mpr hcomp_su
  have heq : {k : Matrix.SpecialLinearGroup (Fin n) ℝ | k.1ᵀ * k.1 = 1} =
      Subtype.val ⁻¹' (Matrix.specialUnitaryGroup (Fin n) ℝ :
        Set (Matrix (Fin n) (Fin n) ℝ)) := by
    ext k
    change k.1ᵀ * k.1 = 1 ↔ k.1 ∈ Matrix.specialUnitaryGroup (Fin n) ℝ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      k.2, and_true]
  rw [heq]
  exact hpre

private lemma singularValues_pos_of_sl {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (i : Fin n) :
    0 < (Matrix.toEuclideanLin g.1).singularValues i := by
  let A := Matrix.toEuclideanLin g.1
  have hunit : IsUnit g.1 := by
    simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
      (Matrix.SpecialLinearGroup.toGL g).isUnit
  have hA_unit : IsUnit A := hunit.map (Matrix.toLpLinAlgEquiv (R := ℝ) (n := Fin n) 2)
  have hinj : Function.Injective A :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot A).mp hA_unit)
  exact A.injective_iff_forall_lt_finrank_singularValues_pos.mp hinj i (by simp)

/-- **Cartan / SVD decomposition of `SL(n, ℝ)`**: every `g : SL(n, ℝ)` factors as
`g = k * a * l` where `k, l : SL(n, ℝ)` are special orthogonal (`k.1ᵀ * k.1 = 1`, `l.1ᵀ * l.1 = 1`)
and `a` is diagonal with positive antitone entries `λ : Fin n → ℝ` of product `1`. -/
theorem exists_cartan_svd_slReal {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∃ (k a l : Matrix.SpecialLinearGroup (Fin n) ℝ) (lam : Fin n → ℝ),
      k.1ᵀ * k.1 = 1 ∧ l.1ᵀ * l.1 = 1 ∧
      (∀ i, 0 < lam i) ∧ Antitone lam ∧ (∏ i, lam i = 1) ∧
      a.1 = Matrix.diagonal lam ∧ g = k * a * l := by
  let lam : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin g.1).singularValues i
  have hpos : ∀ i, 0 < lam i := singularValues_pos_of_sl g
  have hanti : Antitone lam := fun _ _ hij ↦ (Matrix.toEuclideanLin g.1).singularValues_antitone hij
  obtain ⟨U₀, V₀, hUV₀⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary g.1
  have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ ↦ hpos i
  have hdet_diag : (Matrix.diagonal lam).det = 1 := by
    have hdet_g : g.1.det = (U₀ : Matrix (Fin n) (Fin n) ℝ).det *
        (Matrix.diagonal lam).det * (V₀ : Matrix (Fin n) (Fin n) ℝ).det := by
      conv_lhs => rw [hUV₀, Matrix.det_mul, Matrix.det_mul]
      rfl
    have hU₀_det : (U₀ : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
      have h := Matrix.det_of_mem_unitary U₀.2
      rw [Unitary.mem_iff, star_trivial] at h
      simpa [sq] using h.1
    have hV₀_det : (V₀ : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
      have h := Matrix.det_of_mem_unitary V₀.2
      rw [Unitary.mem_iff, star_trivial] at h
      simpa [sq] using h.1
    have hsq : (Matrix.diagonal lam).det ^ 2 = 1 := by
      have h1 : (g.1.det) ^ 2 = 1 := by rw [g.2]; norm_num
      rw [hdet_g, mul_pow, mul_pow, hU₀_det, hV₀_det, one_mul, mul_one] at h1
      exact h1
    rw [Matrix.det_diagonal] at hsq ⊢
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · exfalso; linarith
  have hsing :
      (Matrix.toEuclideanLin g.1).singularValues =
        (Matrix.toEuclideanLin (Matrix.diagonal lam)).singularValues := by
    have hg' : g.1 = (U₀ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam * V₀ := hUV₀
    conv_lhs => rw [hg']
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  obtain ⟨U, V, hUV⟩ :=
    (Matrix.exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq
      g.1 (Matrix.diagonal lam)).mpr ⟨hsing, by rw [g.2, hdet_diag]⟩
  let U_sl : Matrix.SpecialLinearGroup (Fin n) ℝ :=
    ⟨U, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2⟩
  let V_sl : Matrix.SpecialLinearGroup (Fin n) ℝ :=
    ⟨V, (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2⟩
  let a : Matrix.SpecialLinearGroup (Fin n) ℝ := ⟨Matrix.diagonal lam, hdet_diag⟩
  refine ⟨U_sl⁻¹, a, V_sl⁻¹, lam, ?_, ?_, hpos, hanti,
    by simpa [Matrix.det_diagonal] using hdet_diag, rfl, ?_⟩
  · have hU_unit : (U : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.unitaryGroup (Fin n) ℝ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup U.2
    have hU_left : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hU_unit
    have hU_right : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hU_unit
    have hinv_eq : U_sl⁻¹ = ⟨(U : Matrix (Fin n) (Fin n) ℝ)ᵀ, by
        rw [Matrix.det_transpose]; exact (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2⟩ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext hU_left)
    have hinv : (U_sl⁻¹).1 = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := congrArg Subtype.val hinv_eq
    rw [hinv, Matrix.transpose_transpose]
    exact hU_right
  · have hV_unit : (V : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.unitaryGroup (Fin n) ℝ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup V.2
    have hV_left : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hV_unit
    have hV_right : (V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hV_unit
    have hinv_eq : V_sl⁻¹ = ⟨(V : Matrix (Fin n) (Fin n) ℝ)ᵀ, by
        rw [Matrix.det_transpose]; exact (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2⟩ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext hV_left)
    have hinv : (V_sl⁻¹).1 = (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := congrArg Subtype.val hinv_eq
    rw [hinv, Matrix.transpose_transpose]
    exact hV_right
  · apply Subtype.ext
    have ha_eq : (a : Matrix (Fin n) (Fin n) ℝ) =
        (U_sl : Matrix (Fin n) (Fin n) ℝ) * g.1 * V_sl := hUV
    calc g.1 = (U_sl⁻¹ * U_sl : Matrix.SpecialLinearGroup (Fin n) ℝ).1 * g.1 *
            (V_sl * V_sl⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 := by simp
      _ = (U_sl⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 *
            ((U_sl : Matrix (Fin n) (Fin n) ℝ) * g.1 * V_sl) *
            (V_sl⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 := by
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = (U_sl⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 * a.1 *
            (V_sl⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 := by rw [ha_eq]

end CartanSVD

/-! ### 3. `SL_2(ℝ)` Metric Mautner, Bounded Elementary Generation, and Root Propagation -/

section MetricMautnerAndGeneration

/-- The root subgroup of elementary transvections `e_{ij}(ℝ)` for `i ≠ j` in `SL(n, ℝ)`. -/
def elementarySubgroupSLReal {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
  (Matrix.SpecialLinearGroup.transvectionHom hij).range

theorem elementarySubgroupSLReal_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    elementarySubgroupSLReal hij = (Matrix.SpecialLinearGroup.transvectionHom hij).range := by rfl

@[simp, grind =]
theorem mem_elementarySubgroupSLReal_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    g ∈ elementarySubgroupSLReal hij ↔
      ∃ t : ℝ, Matrix.SpecialLinearGroup.transvection hij t = g := by
  change g ∈ (Matrix.SpecialLinearGroup.transvectionHom hij).range ↔ _
  simp [MonoidHom.mem_range, Matrix.SpecialLinearGroup.transvectionHom_apply,
    Multiplicative.exists]

private lemma continuous_transvection_sl {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Continuous (Matrix.SpecialLinearGroup.transvection hij :
      ℝ → Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun a ↦ continuous_pi_iff.mpr fun b ↦ ?_)
  change Continuous fun c : ℝ ↦
    ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j c) a b
  by_cases hab : a = i ∧ b = j
  · rw [hab.1, hab.2]
    simp only [Matrix.add_apply, Matrix.single_apply_same]
    fun_prop
  · have hzero : (fun c : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j c) a b) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) a b := funext fun c ↦ by
      simp only [Matrix.add_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hab ⟨h.1.symm, h.2.symm⟩)
      · exact add_zero _
    rw [hzero]; exact continuous_const

/-- Exact `SL_2(ℝ)` commutator/conjugation identity: for `t > 0`, `x > 0`, and `λ = 1 + t * x`,
`e_{01}(-x/λ) * e_{10}(t) * e_{01}(x) = diag(λ⁻¹, λ) * e_{10}(t/λ)`. -/
theorem sl2_mautner_conjugation_eq {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    let lam : ℝ := 1 + t * x
    have hlam : lam ≠ 0 := by positivity
    Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-x / lam) *
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t *
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x =
      Matrix.SpecialLinearGroup.diag2 lam⁻¹ (inv_ne_zero hlam) *
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (t / lam) := by
  intro lam hlam
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.diag2_coe',
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hlam] <;> ring

private lemma sl2_fix_diag_pos_of_transvection_fixed {X : Type*} [MetricSpace X]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* (X ≃ᵢ X))
    (hρ : ∀ x : X, Continuous fun g ↦ ρ g x) {w : X}
    (hU : ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection zero_ne_one x) w = w)
    {d : ℝ} (hd : 0 < d) :
    ρ (Matrix.SpecialLinearGroup.diag2 d hd.ne') w = w := by
  have hge : ∀ c : ℝ, (hc : 1 < c) →
      ρ (Matrix.SpecialLinearGroup.diag2 c (zero_lt_one.trans hc).ne') w = w := by
    intro c hc
    have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
    have hstep : ∀ t : ℝ, 0 < t →
        dist (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) w) w ≤
          dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w +
            dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c)) w) w := by
      intro t ht
      let x : ℝ := (c - 1) / t
      have hx : 0 < x := div_pos (sub_pos.mpr hc) ht
      have hlam_eq : 1 + t * x = c := by
        dsimp only [x]; field_simp [ht.ne']; ring
      have hid := sl2_mautner_conjugation_eq ht hx
      simp only [hlam_eq] at hid
      have hdiag_inv : Matrix.SpecialLinearGroup.diag2 c⁻¹ (inv_ne_zero hc0) =
          (Matrix.SpecialLinearGroup.diag2 c hc0)⁻¹ := by
        rw [Matrix.SpecialLinearGroup.diag2_inv]
      have hid' :
          Matrix.SpecialLinearGroup.diag2 c hc0 *
              (Matrix.SpecialLinearGroup.transvection zero_ne_one (-x / c) *
                Matrix.SpecialLinearGroup.transvection one_ne_zero t *
                Matrix.SpecialLinearGroup.transvection zero_ne_one x) =
            Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c) := by
        rw [hid, hdiag_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      let g_lhs : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
        Matrix.SpecialLinearGroup.transvection zero_ne_one (-x / c) *
          Matrix.SpecialLinearGroup.transvection one_ne_zero t *
          Matrix.SpecialLinearGroup.transvection zero_ne_one x
      have hact_lhs : ρ g_lhs w =
          ρ (Matrix.SpecialLinearGroup.transvection zero_ne_one (-x / c))
            (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) := by
        dsimp only [g_lhs]
        rw [mul_assoc, map_mul, IsometryEquiv.coe_mul, Function.comp_apply,
          map_mul, IsometryEquiv.coe_mul, Function.comp_apply, hU x]
      have hact_eq : ρ (Matrix.SpecialLinearGroup.diag2 c hc0) (ρ g_lhs w) =
          ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c)) w := by
        rw [← Function.comp_apply (f := ρ (Matrix.SpecialLinearGroup.diag2 c hc0))
          (g := ρ g_lhs), ← IsometryEquiv.coe_mul, ← map_mul, hid']
      have hdist_lhs : dist (ρ g_lhs w) w =
          dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w := by
        rw [hact_lhs]
        conv_lhs => arg 2; rw [← hU (-x / c)]
        exact (ρ (Matrix.SpecialLinearGroup.transvection zero_ne_one (-x / c))).dist_eq _ _
      calc dist (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) w) w
          ≤ dist (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) w)
              (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) (ρ g_lhs w)) +
            dist (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) (ρ g_lhs w)) w :=
              dist_triangle _ _ _
        _ = dist w (ρ g_lhs w) +
            dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c)) w) w := by
              rw [(ρ (Matrix.SpecialLinearGroup.diag2 c hc0)).dist_eq, hact_eq]
        _ = dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w +
            dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c)) w) w := by
              rw [dist_comm w (ρ g_lhs w), hdist_lhs]
    have hcont : Continuous fun t : ℝ ↦
        dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w :=
      ((hρ w).comp (continuous_transvection_sl one_ne_zero)).dist continuous_const
    have htend0 : Tendsto (fun n : ℕ ↦
        dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (1 / ((n : ℝ) + 1))) w) w)
        atTop (𝓝 0) := by
      have h0 : dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero 0) w) w = 0 := by
        simp
      rw [← h0]
      exact (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have htendc : Tendsto (fun n : ℕ ↦
        dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero
          ((1 / ((n : ℝ) + 1)) / c)) w) w)
        atTop (𝓝 0) := by
      have h0 : dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero 0) w) w = 0 := by
        simp
      rw [← h0]
      exact (hcont.tendsto 0).comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const c)
    have hzero : dist (ρ (Matrix.SpecialLinearGroup.diag2 c hc0) w) w = 0 := by
      refine le_antisymm ?_ dist_nonneg
      have hsum_tend : Tendsto (fun n : ℕ ↦
          dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (1 / ((n : ℝ) + 1))) w) w +
            dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero
              ((1 / ((n : ℝ) + 1)) / c)) w) w) atTop (𝓝 0) := by
        simpa only [add_zero] using htend0.add htendc
      exact ge_of_tendsto hsum_tend (Eventually.of_forall fun n : ℕ ↦
        hstep (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity)))
    exact dist_eq_zero.mp hzero
  rcases lt_trichotomy d 1 with hd_lt | rfl | hd_gt
  · have h1d : 1 < d⁻¹ := (one_lt_inv₀ hd).mpr hd_lt
    have hfix_inv : ρ (Matrix.SpecialLinearGroup.diag2 d⁻¹ (inv_ne_zero hd.ne')) w = w :=
      hge d⁻¹ h1d
    have hinv : Matrix.SpecialLinearGroup.diag2 d hd.ne' =
        (Matrix.SpecialLinearGroup.diag2 d⁻¹ (inv_ne_zero hd.ne'))⁻¹ := by
      rw [Matrix.SpecialLinearGroup.diag2_inv]
      exact Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.diag2_coe'])
    rw [hinv, map_inv]
    change (ρ (Matrix.SpecialLinearGroup.diag2 d⁻¹ (inv_ne_zero hd.ne'))).symm w = w
    exact (ρ (Matrix.SpecialLinearGroup.diag2 d⁻¹ (inv_ne_zero hd.ne'))).symm_apply_eq.mpr
      hfix_inv.symm
  · rw [Matrix.SpecialLinearGroup.diag2_def]
    have h1 : Matrix.SpecialLinearGroup.diag2n (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℝ)
        one_ne_zero = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.diag2n_coe]
    rw [h1, map_one]; rfl
  · exact hge d hd_gt

private lemma sl2_fix_lower_of_transvection_fixed {X : Type*} [MetricSpace X]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* (X ≃ᵢ X))
    (hρ : ∀ x : X, Continuous fun g ↦ ρ g x) {w : X}
    (hU : ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection zero_ne_one x) w = w)
    (t : ℝ) :
    ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w = w := by
  have hdiag : ∀ c : ℝ, (hc : 0 < c) →
      ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne') w = w :=
    fun c hc ↦ sl2_fix_diag_pos_of_transvection_fixed ρ hρ hU hc
  have hstep : ∀ n : ℕ,
      dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w =
        dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero
          (t / ((2 : ℝ) ^ n) ^ 2)) w) w := by
    intro n
    let c : ℝ := (2 : ℝ) ^ n
    have hc : 0 < c := by positivity
    have hconj :
        Matrix.SpecialLinearGroup.diag2 c hc.ne' *
            Matrix.SpecialLinearGroup.transvection one_ne_zero t *
            (Matrix.SpecialLinearGroup.diag2 c hc.ne')⁻¹ =
          Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c ^ 2) := by
      rw [Matrix.SpecialLinearGroup.diag2_inv]
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2_coe,
        Matrix.SpecialLinearGroup.transvection_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      field_simp [hc.ne']
    have hact :
        ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / c ^ 2)) w =
          ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')
            (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) := by
      rw [← hconj]
      calc ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne' *
              Matrix.SpecialLinearGroup.transvection one_ne_zero t *
              (Matrix.SpecialLinearGroup.diag2 c hc.ne')⁻¹) w
          = ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')
              (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t)
                (ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')⁻¹ w)) := by
              simp [map_mul]
        _ = ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')
              (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) := by
              rw [map_inv]
              change ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')
                (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t)
                  ((ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')).symm w)) = _
              rw [(ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')).symm_apply_eq.mpr
                (hdiag c hc).symm]
    rw [hact]
    conv_rhs => arg 2; rw [← hdiag c hc]
    exact ((ρ (Matrix.SpecialLinearGroup.diag2 c hc.ne')).dist_eq _ _).symm
  have hcont : Continuous fun s : ℝ ↦
      dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero s) w) w :=
    ((hρ w).comp (continuous_transvection_sl one_ne_zero)).dist continuous_const
  have htend : Tendsto (fun n : ℕ ↦
      dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero (t / ((2 : ℝ) ^ n) ^ 2)) w) w)
      atTop (𝓝 0) := by
    have h0 : dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero 0) w) w = 0 := by simp
    rw [← h0]
    refine (hcont.tendsto 0).comp ?_
    have hpow : Tendsto (fun n : ℕ ↦ t * ((1 / 4 : ℝ) ^ n)) atTop (𝓝 (t * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul t
    rw [mul_zero] at hpow
    refine hpow.congr fun n ↦ ?_
    have h14 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [div_eq_mul_inv t, h14, inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  have hconst : Tendsto (fun _ : ℕ ↦
      dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w)
      atTop (𝓝 (dist (ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w) w)) :=
    tendsto_const_nhds
  exact dist_eq_zero.mp (tendsto_nhds_unique (hconst.congr fun n ↦ hstep n) htend)

/-- **Bader--Gelander `SL_2(ℝ)` Metric Mautner**: if a continuous isometric action of `SL_2(ℝ)`
on a metric space `X` fixes `w` under all upper transvections `e_{01}(x)`, then it fixes `w`
under all of `SL_2(ℝ)`. -/
theorem sl2_metricMautner_of_transvection_fixed {X : Type*} [MetricSpace X]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* (X ≃ᵢ X))
    (hρ : ∀ x : X, Continuous fun g ↦ ρ g x) {w : X}
    (hU : ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection zero_ne_one x) w = w)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ρ g w = w := by
  have hL : ∀ t : ℝ, ρ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) w = w :=
    sl2_fix_lower_of_transvection_fixed ρ hρ hU
  refine Matrix.SL2.transvection_induction (fun x ↦ ρ x w = w) (fun i j hij c ↦ ?_)
    (fun A B hA hB ↦ by simp [map_mul, hA, hB]) g
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hU c
  · exact hL c
  · exact False.elim (hij rfl)

private lemma sl_embed_fin2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.SpecialLinearGroup (Fin n) ℝ,
      Continuous φ ∧
      (∀ c (hc : c ≠ 0),
        φ (Matrix.SpecialLinearGroup.diag2 c hc) = Matrix.SpecialLinearGroup.diag2n hij c hc) ∧
      ∀ t : ℝ,
        φ (Matrix.SpecialLinearGroup.transvection zero_ne_one t) =
          Matrix.SpecialLinearGroup.transvection hij t ∧
        φ (Matrix.SpecialLinearGroup.transvection one_ne_zero t) =
          Matrix.SpecialLinearGroup.transvection hij.symm t := by
  let toMat : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin n) (Fin n) ℝ := fun A ↦
    1 + Matrix.single i i (A 0 0 - 1) + Matrix.single i j (A 0 1) +
      Matrix.single j i (A 1 0) + Matrix.single j j (A 1 1 - 1)
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, toMat (A * B) = toMat A * toMat B := by
    intro A B
    dsimp only [toMat]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
    have h00 : (A * B) 0 0 - 1 = (A 0 0 - 1) + (B 0 0 - 1) +
        ((A 0 0 - 1) * (B 0 0 - 1) + A 0 1 * B 1 0) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h01 : (A * B) 0 1 = B 0 1 + A 0 1 +
        ((A 0 0 - 1) * B 0 1 + A 0 1 * (B 1 1 - 1)) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h10 : (A * B) 1 0 = A 1 0 + B 1 0 +
        (A 1 0 * (B 0 0 - 1) + (A 1 1 - 1) * B 1 0) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h11 : (A * B) 1 1 - 1 = (A 1 1 - 1) + (B 1 1 - 1) +
        (A 1 0 * B 0 1 + (A 1 1 - 1) * (B 1 1 - 1)) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [h00, h01, h10, h11]
    simp only [Matrix.single_add]
    abel
  have hone : toMat 1 = 1 := by simp [toMat]
  have hdet : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, (toMat A.1).det = 1 := by
    intro A
    refine Matrix.SL2.transvection_induction
      (fun X : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (toMat X.1).det = 1) ?_
      (fun X Y hX hY ↦ by
        rw [Matrix.SpecialLinearGroup.coe_mul, hmul, Matrix.det_mul, hX, hY, mul_one]) A
    intro p q hpq c
    have htr : toMat (Matrix.SpecialLinearGroup.transvection hpq c).1 =
        if p = 0 then Matrix.transvection i j c else Matrix.transvection j i c := by
      fin_cases p <;> fin_cases q
      · exact False.elim (hpq rfl)
      · simp [toMat, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection]
      · simp [toMat, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection]
      · exact False.elim (hpq rfl)
    rw [htr]
    split_ifs
    · exact Matrix.det_transvection_of_ne i j hij c
    · exact Matrix.det_transvection_of_ne j i hij.symm c
  let φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.SpecialLinearGroup (Fin n) ℝ :=
    { toFun := fun A ↦ ⟨toMat A.1, hdet A⟩
      map_one' := Subtype.ext hone
      map_mul' := fun A B ↦ Subtype.ext (hmul A.1 B.1) }
  refine ⟨φ, ?_, ?_, ?_⟩
  · refine continuous_induced_rng.mpr ?_
    change Continuous fun A : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ toMat A.1
    dsimp only [toMat]
    have hc : ∀ p q : Fin 2, Continuous fun A : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ A.1 p q :=
      fun p q ↦ (continuous_apply_apply p q).comp continuous_subtype_val
    have hsmul : ∀ (a b : Fin n) (f : Matrix.SpecialLinearGroup (Fin 2) ℝ → ℝ),
        Continuous f → Continuous fun A ↦ Matrix.single a b (f A) := fun a b f hf ↦ by
      refine continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun s ↦ ?_
      by_cases h1 : a = r <;> by_cases h2 : b = s
      · simpa [Matrix.single_apply, h1, h2] using hf
      all_goals simpa [Matrix.single_apply, h1, h2] using continuous_const
    exact (((continuous_const.add (hsmul i i _ ((hc 0 0).sub continuous_const))).add
      (hsmul i j _ (hc 0 1))).add (hsmul j i _ (hc 1 0))).add
      (hsmul j j _ ((hc 1 1).sub continuous_const))
  · intro c hc
    apply Subtype.ext; ext a b
    have hd_eq : (Matrix.SpecialLinearGroup.diag2 c hc).1 =
        Matrix.diagonal (fun r : Fin 2 ↦ if r = 0 then c else c⁻¹) := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.SpecialLinearGroup.diag2_def, Matrix.SpecialLinearGroup.diag2n_coe]
    change toMat (Matrix.SpecialLinearGroup.diag2 c hc).1 a b =
      (Matrix.SpecialLinearGroup.diag2n hij c hc).1 a b
    rw [hd_eq]
    simp only [toMat, Matrix.SpecialLinearGroup.diag2n_coe, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i <;> by_cases haj : a = j
      · exact False.elim (hij (hai.symm.trans haj))
      · subst hai; simp [hij.symm]
      · subst haj; simp [hai, hij]
      · simp [hai, haj, Ne.symm hai, Ne.symm haj]
    · by_cases ha : i = a ∧ i = b
      · exact False.elim (hab (ha.1.symm.trans ha.2))
      · by_cases hb : j = a ∧ j = b
        · exact False.elim (hab (hb.1.symm.trans hb.2))
        · simp [hab, ha, hb]
  · intro t
    constructor
    · apply Subtype.ext
      change toMat (Matrix.SpecialLinearGroup.transvection zero_ne_one t).1 =
        (Matrix.SpecialLinearGroup.transvection hij t).1
      simp [toMat, Matrix.SpecialLinearGroup.transvection_coe]
    · apply Subtype.ext
      change toMat (Matrix.SpecialLinearGroup.transvection one_ne_zero t).1 =
        (Matrix.SpecialLinearGroup.transvection hij.symm t).1
      simp [toMat, Matrix.SpecialLinearGroup.transvection_coe]

private lemma diag2n_inv {n : ℕ} {i₀ j₀ : Fin n} (hi₀j₀ : i₀ ≠ j₀) {c : ℝ} (hc : c ≠ 0) :
    (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc)⁻¹ =
      Matrix.SpecialLinearGroup.diag2n hi₀j₀ c⁻¹ (inv_ne_zero hc) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.diag2n_coe, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.diagonal_mul_diagonal]
  ext a b
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]

private lemma diag2n_conj_transvection_left {n : ℕ} {i₀ j₀ k : Fin n} (hi₀j₀ : i₀ ≠ j₀)
    (hik : i₀ ≠ k) (hkj : k ≠ j₀) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc *
        Matrix.SpecialLinearGroup.transvection hik t *
        (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc)⁻¹ =
      Matrix.SpecialLinearGroup.transvection hik (c * t) := by
  rw [diag2n_inv hi₀j₀ hc]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
  let d : Fin n → ℝ := fun r ↦ if r = i₀ then c else if r = j₀ then c⁻¹ else 1
  let d' : Fin n → ℝ := fun r ↦ if r = i₀ then c⁻¹ else if r = j₀ then c⁻¹⁻¹ else 1
  have h1 : Matrix.diagonal d * Matrix.diagonal d' = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      by_cases ha0 : a = i₀ <;> by_cases ha1 : a = j₀ <;>
        simp [d, d', ha0, ha1, hi₀j₀.symm, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
    · rfl
  have h2 : Matrix.diagonal d * Matrix.single i₀ k t * Matrix.diagonal d' =
      Matrix.single i₀ k (c * t) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    by_cases ha : i₀ = a <;> by_cases hb : k = b
    · subst ha hb
      simp [d, d', hik.symm, hkj]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  change Matrix.diagonal d * Matrix.diagonal d' +
      Matrix.diagonal d * Matrix.single i₀ k t * Matrix.diagonal d' =
    1 + Matrix.single i₀ k (c * t)
  rw [h1, h2]

/-- Every elementary transvection `e_{kl}(t)` fixes `w` once one root subgroup `e_{ij}(ℝ)` fixes `w`
in a continuous isometric action of `SL(n, ℝ)`. -/
private lemma slReal_transvection_fixed_of_one_fixed {n : ℕ}
    {X : Type*} [MetricSpace X] (ρ : Matrix.SpecialLinearGroup (Fin n) ℝ →* (X ≃ᵢ X))
    (hρ : ∀ x : X, Continuous fun g ↦ ρ g x) {w : X} {i₀ j₀ : Fin n} (hi₀j₀ : i₀ ≠ j₀)
    (hfix : ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hi₀j₀ x) w = w) :
    ∀ (i j : Fin n) (hij : i ≠ j) (x : ℝ),
      ρ (Matrix.SpecialLinearGroup.transvection hij x) w = w := by
  obtain ⟨φ, hφ_cont, hφ_diag, hφ_tr⟩ := sl_embed_fin2 hi₀j₀
  have hdiag_fix : ∀ c : ℝ, (hc : 0 < c) →
      ρ (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc.ne') w = w := by
    intro c hc
    rw [← hφ_diag c hc.ne']
    exact sl2_metricMautner_of_transvection_fixed (ρ.comp φ) (fun z ↦ (hρ z).comp hφ_cont)
      (fun t ↦ by simpa [(hφ_tr t).1] using hfix t)
      (Matrix.SpecialLinearGroup.diag2 c hc.ne')
  have hsymm : ∀ (p q : Fin n) (hpq : p ≠ q),
      (∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hpq x) w = w) →
      ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hpq.symm x) w = w := by
    intro p q hpq hp x
    obtain ⟨ψ, hψ_cont, -, hψ_tr⟩ := sl_embed_fin2 hpq
    have hcomp := sl2_metricMautner_of_transvection_fixed (ρ.comp ψ)
      (fun z ↦ (hρ z).comp hψ_cont) (fun t ↦ by simpa [(hψ_tr t).1] using hp t)
      (Matrix.SpecialLinearGroup.transvection one_ne_zero x)
    simpa [(hψ_tr x).2] using hcomp
  have hchain : ∀ (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      (∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hab x) w = w) →
      (∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hbc x) w = w) →
      ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hac x) w = w := by
    intro a b c hab hbc hac ha hb x
    have hcomm := Matrix.SpecialLinearGroup.commutatorElement_transvection hab hbc hac x 1
    rw [mul_one] at hcomm
    rw [← hcomm, commutatorElement_def]
    simp only [map_mul, map_inv, IsometryEquiv.coe_mul, Function.comp_apply]
    have ha_inv : (ρ (Matrix.SpecialLinearGroup.transvection hab x))⁻¹ w = w := by
      change (ρ _).symm w = w; exact (ρ _).symm_apply_eq.mpr (ha x).symm
    have hb_inv : (ρ (Matrix.SpecialLinearGroup.transvection hbc 1))⁻¹ w = w := by
      change (ρ _).symm w = w; exact (ρ _).symm_apply_eq.mpr (hb 1).symm
    rw [hb_inv, ha_inv, hb 1, ha x]
  have hrow : ∀ (k : Fin n) (hik : i₀ ≠ k) (x : ℝ),
      ρ (Matrix.SpecialLinearGroup.transvection hik x) w = w := by
    intro k hik x
    by_cases hk : k = j₀
    · subst hk; exact hfix x
    · have hstep : ∀ m : ℕ,
          dist (ρ (Matrix.SpecialLinearGroup.transvection hik x) w) w =
            dist (ρ (Matrix.SpecialLinearGroup.transvection hik ((1 / 2 : ℝ) ^ m * x)) w) w := by
        intro m
        let c : ℝ := (1 / 2 : ℝ) ^ m
        have hc : 0 < c := by positivity
        have hconj := diag2n_conj_transvection_left hi₀j₀ hik hk hc.ne' x
        have hact :
            ρ (Matrix.SpecialLinearGroup.transvection hik (c * x)) w =
              ρ (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc.ne')
                (ρ (Matrix.SpecialLinearGroup.transvection hik x) w) := by
          rw [← hconj]
          have hinv_fix : (ρ (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc.ne'))⁻¹ w = w := by
            change (ρ _).symm w = w
            exact (ρ _).symm_apply_eq.mpr (hdiag_fix c hc).symm
          simp only [map_mul, map_inv, IsometryEquiv.coe_mul, Function.comp_apply, hinv_fix]
        rw [hact]
        conv_rhs => arg 2; rw [← hdiag_fix c hc]
        exact ((ρ (Matrix.SpecialLinearGroup.diag2n hi₀j₀ c hc.ne')).dist_eq _ _).symm
      have hcont : Continuous fun s : ℝ ↦
          dist (ρ (Matrix.SpecialLinearGroup.transvection hik s) w) w :=
        ((hρ w).comp (continuous_transvection_sl hik)).dist continuous_const
      have htend : Tendsto (fun m : ℕ ↦
          dist (ρ (Matrix.SpecialLinearGroup.transvection hik ((1 / 2 : ℝ) ^ m * x)) w) w)
          atTop (𝓝 0) := by
        have h0 : dist (ρ (Matrix.SpecialLinearGroup.transvection hik 0) w) w = 0 := by simp
        rw [← h0]
        refine (hcont.tendsto 0).comp ?_
        simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const x
      have hconst : Tendsto (fun _ : ℕ ↦
          dist (ρ (Matrix.SpecialLinearGroup.transvection hik x) w) w)
          atTop (𝓝 (dist (ρ (Matrix.SpecialLinearGroup.transvection hik x) w) w)) :=
        tendsto_const_nhds
      exact dist_eq_zero.mp (tendsto_nhds_unique (hconst.congr fun m ↦ hstep m) htend)
  have hcol : ∀ (k : Fin n) (hki : k ≠ i₀) (x : ℝ),
      ρ (Matrix.SpecialLinearGroup.transvection hki x) w = w :=
    fun k hki x ↦ hsymm i₀ k hki.symm (hrow k hki.symm) x
  intro i j hij x
  by_cases hi : i = i₀
  · subst hi; exact hrow j hij x
  · by_cases hj : j = i₀
    · subst hj; exact hcol i hij x
    · exact hchain i i₀ j hi (Ne.symm hj) hij (hcol i hi) (hrow j (Ne.symm hj)) x

private lemma exists_bound_list_transvec_diagonal :
    ∀ r : ℕ, ∃ N : ℕ, ∀ M : Matrix (Fin r) (Fin r) ℝ,
      ∃ (L L' : List (Matrix.TransvectionStruct (Fin r) ℝ)) (D : Fin r → ℝ),
        L.length ≤ N ∧ L'.length ≤ N ∧
        (L.map Matrix.TransvectionStruct.toMatrix).prod * M *
          (L'.map Matrix.TransvectionStruct.toMatrix).prod = Matrix.diagonal D := by
  intro r
  induction r with
  | zero =>
    refine ⟨0, fun M ↦ ⟨[], [], fun _ ↦ 1, by simp, by simp, ?_⟩⟩
    ext i; exact i.elim0
  | succ r ih =>
    obtain ⟨N_r, hN_r⟩ := ih
    refine ⟨N_r + (r + 1), fun M ↦ ?_⟩
    let e : Fin (r + 1) ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let M₁ : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ := Matrix.reindexAlgEquiv ℝ _ e M
    have htwo : ∃ (L₁ L₁' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) ℝ)),
        L₁.length ≤ r + 1 ∧ L₁'.length ≤ r + 1 ∧
        Matrix.IsTwoBlockDiagonal ((L₁.map Matrix.TransvectionStruct.toMatrix).prod * M₁ *
          (L₁'.map Matrix.TransvectionStruct.toMatrix).prod) := by
      have hne : ∀ (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ),
          N (Sum.inr ()) (Sum.inr ()) ≠ 0 →
          ∃ (L L' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) ℝ)),
            L.length = r ∧ L'.length = r ∧
            Matrix.IsTwoBlockDiagonal ((L.map Matrix.TransvectionStruct.toMatrix).prod * N *
              (L'.map Matrix.TransvectionStruct.toMatrix).prod) := by
        intro N hN
        let L : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) ℝ) := List.ofFn fun i : Fin r ↦
          ⟨Sum.inl i, Sum.inr (), by simp,
            -N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())⟩
        let L' : List (Matrix.TransvectionStruct (Fin r ⊕ Unit) ℝ) := List.ofFn fun i : Fin r ↦
          ⟨Sum.inr (), Sum.inl i, by simp,
            -N (Sum.inr ()) (Sum.inl i) / N (Sum.inr ()) (Sum.inr ())⟩
        refine ⟨L, L', by simp [L], by simp [L'], ?_⟩
        have A : L.map Matrix.TransvectionStruct.toMatrix = Matrix.Pivot.listTransvecCol N := by
          simp [L, Matrix.Pivot.listTransvecCol, Function.comp_def]
        have B : L'.map Matrix.TransvectionStruct.toMatrix = Matrix.Pivot.listTransvecRow N := by
          simp [L', Matrix.Pivot.listTransvecRow, Function.comp_def]
        rw [A, B]
        exact Matrix.Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow N hN
      by_cases H : Matrix.IsTwoBlockDiagonal M₁
      · exact ⟨[], [], by simp, by simp, by simpa using H⟩
      by_cases hM : M₁ (Sum.inr ()) (Sum.inr ()) = 0
      · simp only [not_and_or, Matrix.IsTwoBlockDiagonal, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, ← Matrix.ext_iff] at H
        have hnz : ∃ i : Fin r, M₁ (Sum.inl i) (Sum.inr ()) ≠ 0 ∨
            M₁ (Sum.inr ()) (Sum.inl i) ≠ 0 := by
          rcases H with H | H
          · contrapose! H; rintro i ⟨⟩; exact (H i).1
          · contrapose! H; rintro ⟨⟩ j; exact (H j).2
        rcases hnz with ⟨i, hi | hi⟩
        · let N' := Matrix.transvection (Sum.inr ()) (Sum.inl i) (1 : ℝ) * M₁
          have hN' : N' (Sum.inr ()) (Sum.inr ()) ≠ 0 := by simpa [N', hM]
          obtain ⟨L, L', hL, hL', hdiag⟩ := hne N' hN'
          refine ⟨L ++ [⟨Sum.inr (), Sum.inl i, by simp, 1⟩], L', by simp [hL], by omega, ?_⟩
          rw [Matrix.mul_assoc] at hdiag
          simpa [N', Matrix.mul_assoc] using hdiag
        · let N' := M₁ * Matrix.transvection (Sum.inl i) (Sum.inr ()) (1 : ℝ)
          have hN' : N' (Sum.inr ()) (Sum.inr ()) ≠ 0 := by simpa [N', hM]
          obtain ⟨L, L', hL, hL', hdiag⟩ := hne N' hN'
          refine ⟨L, ⟨Sum.inl i, Sum.inr (), by simp, 1⟩ :: L', by omega, by simp [hL'], ?_⟩
          simpa [N', Matrix.mul_assoc] using hdiag
      · obtain ⟨L, L', hL, hL', hdiag⟩ := hne M₁ hM
        exact ⟨L, L', by omega, by omega, hdiag⟩
    obtain ⟨L₁, L₁', hL₁, hL₁', hdiag⟩ := htwo
    let M' := (L₁.map Matrix.TransvectionStruct.toMatrix).prod * M₁ *
      (L₁'.map Matrix.TransvectionStruct.toMatrix).prod
    obtain ⟨L₀, L₀', D₀, hL₀, hL₀', h₀⟩ := hN_r (Matrix.toBlocks₁₁ M')
    let c : ℝ := M' (Sum.inr ()) (Sum.inr ())
    let L_sum := L₀.map (Matrix.TransvectionStruct.sumInl Unit) ++ L₁
    let L_sum' := L₁' ++ L₀'.map (Matrix.TransvectionStruct.sumInl Unit)
    have hprod_sum : (L_sum.map Matrix.TransvectionStruct.toMatrix).prod * M₁ *
        (L_sum'.map Matrix.TransvectionStruct.toMatrix).prod =
        Matrix.diagonal (Sum.elim D₀ fun _ ↦ c) := by
      have hM'_eq : M' =
          Matrix.fromBlocks (Matrix.toBlocks₁₁ M') 0 0 (Matrix.diagonal fun _ ↦ c) := by
        rw [← Matrix.fromBlocks_toBlocks M', hdiag.1, hdiag.2]; rfl
      have hs : (L₀.map (Matrix.TransvectionStruct.toMatrix ∘
            Matrix.TransvectionStruct.sumInl Unit)).prod * M' *
          (L₀'.map (Matrix.TransvectionStruct.toMatrix ∘
            Matrix.TransvectionStruct.sumInl Unit)).prod =
          Matrix.diagonal (Sum.elim D₀ fun _ ↦ c) := by
        rw [hM'_eq]; simp [h₀]
      simpa [L_sum, L_sum', M', Matrix.mul_assoc] using hs
    refine ⟨L_sum.map (Matrix.TransvectionStruct.reindexEquiv e.symm),
      L_sum'.map (Matrix.TransvectionStruct.reindexEquiv e.symm),
      Sum.elim D₀ (fun _ ↦ c) ∘ e, by simp [L_sum]; omega, by simp [L_sum']; omega, ?_⟩
    have hM_re : M = Matrix.reindexAlgEquiv ℝ _ e.symm M₁ := by simp [M₁]
    rw [hM_re]
    simp_rw [List.map_map, Matrix.TransvectionStruct.toMatrix_reindexEquiv_prod, ← map_mul,
      hprod_sum]
    simp

private lemma exists_bound_list_transvec_slReal (n : ℕ) :
    ∃ K : ℕ, ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃ T : List (Matrix.TransvectionStruct (Fin n) ℝ),
        T.length ≤ K ∧ g = (T.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod := by
  obtain ⟨N, hN⟩ := exists_bound_list_transvec_diagonal n
  refine ⟨2 * N + 6 * n, fun g ↦ ?_⟩
  obtain ⟨L, L', D, hL, hL', hM⟩ := hN g.1
  let L_inv := L.reverse.map Matrix.TransvectionStruct.inv
  let L_inv' := L'.reverse.map Matrix.TransvectionStruct.inv
  have hg_mat : g.1 = (L_inv.map Matrix.TransvectionStruct.toMatrix).prod * Matrix.diagonal D *
      (L_inv'.map Matrix.TransvectionStruct.toMatrix).prod := by
    have h1 : (L_inv.map Matrix.TransvectionStruct.toMatrix).prod *
        (L.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
      simpa [L_inv, Function.comp_def] using
        Matrix.TransvectionStruct.reverse_inv_prod_mul_prod L (R := ℝ)
    have h2 : (L'.map Matrix.TransvectionStruct.toMatrix).prod *
        (L_inv'.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
      simpa [L_inv', Function.comp_def] using
        Matrix.TransvectionStruct.prod_mul_reverse_inv_prod L' (R := ℝ)
    calc g.1 = 1 * g.1 * 1 := by simp
      _ = ((L_inv.map Matrix.TransvectionStruct.toMatrix).prod *
            (L.map Matrix.TransvectionStruct.toMatrix).prod) * g.1 *
            ((L'.map Matrix.TransvectionStruct.toMatrix).prod *
            (L_inv'.map Matrix.TransvectionStruct.toMatrix).prod) := by rw [h1, h2]
      _ = (L_inv.map Matrix.TransvectionStruct.toMatrix).prod *
            ((L.map Matrix.TransvectionStruct.toMatrix).prod * g.1 *
            (L'.map Matrix.TransvectionStruct.toMatrix).prod) *
            (L_inv'.map Matrix.TransvectionStruct.toMatrix).prod := by simp [Matrix.mul_assoc]
      _ = (L_inv.map Matrix.TransvectionStruct.toMatrix).prod * Matrix.diagonal D *
            (L_inv'.map Matrix.TransvectionStruct.toMatrix).prod := by rw [hM]
  have hD_det : (Matrix.diagonal D).det = 1 := by simpa [hg_mat] using g.2
  let diagSL : Matrix.SpecialLinearGroup (Fin n) ℝ := ⟨Matrix.diagonal D, hD_det⟩
  have hD_prod : ∃ T_D : List (Matrix.TransvectionStruct (Fin n) ℝ),
      T_D.length ≤ 6 * n ∧
      diagSL = (T_D.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨[], by simp, Subtype.ext ?_⟩
      ext i; exact i.elim0
    · let i₀ : Fin n := ⟨0, hn_pos⟩
      let idxList : List (Fin n) := (List.finRange n).filter (· ≠ i₀)
      have hnodup : idxList.Nodup := (List.nodup_finRange n).filter _
      have htoFinset : idxList.toFinset = Finset.univ.filter (· ≠ i₀) := by
        ext i; simp [idxList]
      have hD_ne : ∀ i : Fin n, D i ≠ 0 := by
        intro i hi
        have h0 : ∏ j : Fin n, D j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [Matrix.det_diagonal] at hD_det
        linarith
      let f : Fin n → Matrix.SpecialLinearGroup (Fin n) ℝ := fun i ↦
        if hi : i ≠ i₀ then Matrix.SpecialLinearGroup.diag2n hi (D i) (hD_ne i) else 1
      have hcomm : ∀ i j, Commute (f i) (f j) := fun i j ↦ by
        apply Subtype.ext
        change (f i).1 * (f j).1 = (f j).1 * (f i).1
        dsimp only [f]
        split_ifs <;> simp [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_mul_diagonal,
          mul_comm]
      have hdiag_eq : diagSL = (idxList.map f).prod := by
        let gfn : Fin n → Fin n → ℝ := fun i k ↦
          if k = i then D i else if k = i₀ then (D i)⁻¹ else 1
        have hlist_diag : ∀ (l : List (Fin n)), l.Nodup →
            ((l.map f).prod : Matrix (Fin n) (Fin n) ℝ) =
              Matrix.diagonal (fun k ↦ ∏ i ∈ l.toFinset, if i = i₀ then 1 else gfn i k) := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a l ihl =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, ihl hnd.2]
            have hfa_mat : (f a).1 =
                Matrix.diagonal (fun k ↦ if a = i₀ then 1 else gfn a k) := by
              by_cases ha : a = i₀
              · simp [f, ha]
              · simp [f, ha, Matrix.SpecialLinearGroup.diag2n_coe, gfn]
            rw [hfa_mat, Matrix.diagonal_mul_diagonal]
            congr 1; funext k
            rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1)]
        apply Subtype.ext
        rw [hlist_diag idxList hnodup, htoFinset]
        change Matrix.diagonal D =
          Matrix.diagonal (fun k ↦ ∏ i ∈ Finset.univ.filter (· ≠ i₀),
            if i = i₀ then 1 else gfn i k)
        ext a b
        rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
        split_ifs with hab
        · subst hab
          by_cases ha0 : a = i₀
          · subst ha0
            have hprod_all : D i₀ * ∏ i ∈ Finset.univ.filter (· ≠ i₀), D i = 1 := by
              rw [Matrix.det_diagonal] at hD_det
              rw [← hD_det, mul_comm]
              have hfilter : Finset.univ.filter (· ≠ i₀) = Finset.univ.erase i₀ := by
                ext x; simp [Finset.mem_erase]
              rw [hfilter, Finset.prod_erase_mul Finset.univ D (Finset.mem_univ i₀)]
            have hinv_eq : (∏ i ∈ Finset.univ.filter (· ≠ i₀), (D i)⁻¹) =
                (∏ i ∈ Finset.univ.filter (· ≠ i₀), D i)⁻¹ := by
              rw [Finset.prod_inv_distrib]
            have hres : (∏ i ∈ Finset.univ.filter (· ≠ i₀), if i = i₀ then 1 else gfn i i₀) =
                D i₀ := by
              have hcongr : ∏ i ∈ Finset.univ.filter (· ≠ i₀),
                    (if i = i₀ then (1 : ℝ) else gfn i i₀) =
                  ∏ i ∈ Finset.univ.filter (· ≠ i₀), (D i)⁻¹ := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hi' : i ≠ i₀ := (Finset.mem_filter.mp hi).2
                simp [hi', hi'.symm, gfn]
              rw [hcongr, hinv_eq]
              exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hprod_all)
            exact hres.symm
          · have hres : (∏ i ∈ Finset.univ.filter (· ≠ i₀), if i = i₀ then 1 else gfn i a) =
                D a := by
              rw [Finset.prod_eq_single a]
              · simp [ha0, gfn]
              · intro i hi hia
                have hi' : i ≠ i₀ := (Finset.mem_filter.mp hi).2
                simp [hi', hia.symm, gfn, ha0]
              · intro ha_not
                exfalso; exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩)
            exact hres.symm
        · rfl
      have hstep_list : ∀ l : List (Fin n),
          ∃ T : List (Matrix.TransvectionStruct (Fin n) ℝ),
            T.length ≤ 6 * l.length ∧
            (l.map f).prod = (T.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod := by
        intro l
        induction l with
        | nil => exact ⟨[], by simp, by simp⟩
        | cons a l ihl =>
          obtain ⟨Tl, hTl_len, hTl_eq⟩ := ihl
          by_cases ha : a = i₀
          · refine ⟨Tl, by simp; omega, ?_⟩
            have hfa : f a = 1 := by simp [f, ha]
            rw [List.map_cons, List.prod_cons, hfa, one_mul, hTl_eq]
          · let Ta : List (Matrix.TransvectionStruct (Fin n) ℝ) :=
              [⟨a, i₀, ha, D a⟩, ⟨i₀, a, Ne.symm ha, -(D a)⁻¹⟩, ⟨a, i₀, ha, D a⟩,
               ⟨a, i₀, ha, -1⟩, ⟨i₀, a, Ne.symm ha, 1⟩, ⟨a, i₀, ha, -1⟩]
            have hTa : f a = (Ta.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod := by
              have hfa : f a = Matrix.SpecialLinearGroup.diag2n ha (D a) (hD_ne a) := by
                simp [f, ha]
              rw [hfa, Matrix.SpecialLinearGroup.diag2n_decompose ha (D a) (hD_ne a)]
              simp [Ta, mul_assoc]
            refine ⟨Ta ++ Tl, by simp [Ta]; omega, ?_⟩
            simp [List.map_cons, List.prod_cons, hTa, hTl_eq]
      obtain ⟨T_D, hT_D_len, hT_D_eq⟩ := hstep_list idxList
      have hlen_idx : idxList.length ≤ n :=
        (List.length_filter_le _ _).trans (by simp)
      exact ⟨T_D, hT_D_len.trans (by omega), hdiag_eq.trans hT_D_eq⟩
  obtain ⟨T_D, hT_D_len, hT_D_eq⟩ := hD_prod
  refine ⟨L_inv ++ T_D ++ L_inv', by simp [L_inv, L_inv']; omega, ?_⟩
  apply Subtype.ext
  have hcoe : ∀ T : List (Matrix.TransvectionStruct (Fin n) ℝ),
      ((T.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod : Matrix (Fin n) (Fin n) ℝ) =
        (T.map Matrix.TransvectionStruct.toMatrix).prod := fun T ↦ by
    induction T with
    | nil => simp
    | cons t T ihT => simp [ihT]
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append, ← hT_D_eq]
  change g.1 = ((L_inv.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod *
      diagSL * (L_inv'.map Matrix.TransvectionStruct.toSpecialLinearGroup).prod).1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hcoe, hcoe]
  exact hg_mat

private lemma list_ofFn_prod_ite_eq {G α : Type*} [Monoid G] [DecidableEq α] {m : ℕ}
    (e : Fin m ≃ α) (a : α) (x : G) :
    (List.ofFn (fun j : Fin m ↦ if e j = a then x else 1)).prod = x := by
  have hnot : ∀ (l : List (Fin m)) (j₀ : Fin m), j₀ ∉ l →
      (l.map (fun j ↦ if j = j₀ then x else 1)).prod = 1 := fun l j₀ hj₀ ↦
    List.prod_eq_one fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj₀ (h ▸ hj))
  have hmem : ∀ (l : List (Fin m)) (j₀ : Fin m), j₀ ∈ l → l.Nodup →
      (l.map (fun j ↦ if j = j₀ then x else 1)).prod = x := by
    intro l j₀ hj₀ hnd
    induction l with
    | nil => simp at hj₀
    | cons k l ihl =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hj₀ with rfl | hj₀'
      · simp [hnot l j₀ hnd.1]
      · have hne : k ≠ j₀ := fun h ↦ hnd.1 (h ▸ hj₀')
        simp [hne, ihl hj₀' hnd.2]
  have hlist : List.ofFn (fun j : Fin m ↦ if e j = a then x else 1) =
      (List.finRange m).map (fun j ↦ if j = e.symm a then x else 1) := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    simp [← Equiv.eq_symm_apply]
  rw [hlist]
  exact hmem (List.finRange m) (e.symm a) (List.mem_finRange _) (List.nodup_finRange m)

private lemma list_ofFn_finProdFinEquiv {G : Type*} [Monoid G] {a b : ℕ} (hb : 0 < b)
    (f : Fin a × Fin b → G) :
    (List.ofFn (fun m : Fin (a * b) ↦ f (finProdFinEquiv.symm m))).prod =
      (List.ofFn (fun i : Fin a ↦ (List.ofFn (fun j : Fin b ↦ f (i, j))).prod)).prod := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (a + 1) * b = a * b + b := by ring
    let eCast : Fin ((a + 1) * b) ≃ Fin (a * b + b) := finCongr hmul
    have hcast : (List.ofFn (fun m : Fin ((a + 1) * b) ↦ f (finProdFinEquiv.symm m))) =
        List.ofFn (fun m : Fin (a * b + b) ↦ f (finProdFinEquiv.symm (eCast.symm m))) := by
      refine List.ext_getElem (by simp [hmul]) fun k hk1 hk2 ↦ ?_
      simp [eCast]
    rw [hcast, List.ofFn_add, List.prod_append, List.ofFn_succ', List.prod_concat]
    congr 1
    · rw [show (List.ofFn fun i : Fin (a * b) ↦
            f (finProdFinEquiv.symm (eCast.symm (Fin.castLE (by omega) i)))) =
          List.ofFn fun m : Fin (a * b) ↦
            f ((finProdFinEquiv.symm m).1.castSucc, (finProdFinEquiv.symm m).2) from by
        refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
        simp only [List.getElem_ofFn]
        refine congrArg f ?_
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        have hk' : k < a * b := by simpa using hk1
        have heq : (eCast.symm (Fin.castLE (by omega) ⟨k, hk'⟩) : Fin ((a + 1) * b)).val = k := rfl
        rw [heq]
        change k = (k % b) + b * (k / b)
        exact (Nat.mod_add_div k b).symm]
      exact ih (fun p ↦ f (p.1.castSucc, p.2))
    · congr 1
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_ofFn]
      refine congrArg f ?_
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      have hk_lt : k < b := by simpa using hk1
      have heq : (eCast.symm (Fin.natAdd (a * b) ⟨k, hk_lt⟩) : Fin ((a + 1) * b)).val =
          a * b + k := rfl
      rw [heq]
      change a * b + k = k + b * a
      ring

/-- **Bounded elementary generation of `SL(n, ℝ)`**: for every `n : ℕ` (in particular `2 ≤ n`),
`SL(n, ℝ)` is boundedly generated by the family of root subgroups
`elementarySubgroupSLReal hij` (`i ≠ j`). -/
theorem isBoundedlyGeneratedBy_elementarySubgroupSLReal (n : ℕ) :
    IsBoundedlyGeneratedBy (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      elementarySubgroupSLReal p.2) := by
  rw [isBoundedlyGeneratedBy_iff]
  let ι := {p : Fin n × Fin n // p.1 ≠ p.2}
  obtain ⟨K, hK⟩ := exists_bound_list_transvec_slReal n
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    refine ⟨0, fun k ↦ k.elim0, fun g ↦ ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩⟩
    obtain ⟨T, -, rfl⟩ := hK g
    cases T with
    | nil => simp
    | cons t _ => exact (this.false ⟨(t.i, t.j), t.hij⟩).elim
  · let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let M : ℕ := K * Fintype.card ι
    let eIdx : Fin K × Fin (Fintype.card ι) ≃ Fin M := finProdFinEquiv
    refine ⟨M, fun m ↦ eι (eIdx.symm m).2, fun g ↦ ?_⟩
    obtain ⟨T, hT_len, rfl⟩ := hK g
    let fPair : Fin K × Fin (Fintype.card ι) → Matrix.SpecialLinearGroup (Fin n) ℝ :=
      fun (r, j) ↦
        if hr : r.val < T.length then
          let t := T[r.val]
          if _ : eι j = ⟨(t.i, t.j), t.hij⟩ then t.toSpecialLinearGroup else 1
        else 1
    refine ⟨fun m ↦ fPair (eIdx.symm m), fun m ↦ ?_, ?_⟩
    · dsimp only [fPair]
      split_ifs with hr hpair
      · rw [mem_elementarySubgroupSLReal_iff]
        let t := T[(eIdx.symm m).1.val]
        refine ⟨t.c, ?_⟩
        rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
        apply Subtype.ext
        simp only [Matrix.SpecialLinearGroup.transvection_coe]
        have hij := congrArg Subtype.val hpair
        have hi : (eι (eIdx.symm m).2).1.1 = t.i := congrArg Prod.fst hij
        have hj : (eι (eIdx.symm m).2).1.2 = t.j := congrArg Prod.snd hij
        rw [hi, hj]
      · exact (elementarySubgroupSLReal _).one_mem
      · exact (elementarySubgroupSLReal _).one_mem
    · rw [show (List.ofFn (fun m : Fin M ↦ fPair (eIdx.symm m))).prod =
          (List.ofFn (fun r : Fin K ↦
            (List.ofFn (fun j : Fin (Fintype.card ι) ↦ fPair (r, j))).prod)).prod from
        list_ofFn_finProdFinEquiv hcard_pos fPair]
      have hblock : (fun r : Fin K ↦
            (List.ofFn (fun j : Fin (Fintype.card ι) ↦ fPair (r, j))).prod) =
          fun r : Fin K ↦
            if hr : r.val < T.length then T[r.val].toSpecialLinearGroup else 1 := by
        funext r
        dsimp only [fPair]
        split_ifs with hr
        · exact list_ofFn_prod_ite_eq eι ⟨(T[r.val].i, T[r.val].j), T[r.val].hij⟩
            T[r.val].toSpecialLinearGroup
        · simp
      rw [hblock]
      have hpad : List.ofFn (fun r : Fin K ↦
            if hr : r.val < T.length then T[r.val].toSpecialLinearGroup else 1) =
          T.map Matrix.TransvectionStruct.toSpecialLinearGroup ++
            List.replicate (K - T.length) (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) := by
        refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_map, List.getElem_map,
          List.getElem_replicate]
      rw [hpad, List.prod_append, List.prod_replicate, one_pow, mul_one]

/-- **Global propagation for `SL(n, ℝ)` (`2 ≤ n`)**: if a continuous isometric action of
`SL(n, ℝ)` on a metric space `X` fixes `w` under a single root subgroup `e_{i₀ j₀}(ℝ)`, then `w`
is globally fixed by `SL(n, ℝ)`. -/
theorem slReal_fix_of_transvection_fixed {n : ℕ} (hn : 2 ≤ n) {X : Type*} [MetricSpace X]
    (ρ : Matrix.SpecialLinearGroup (Fin n) ℝ →* (X ≃ᵢ X))
    (hρ : ∀ x : X, Continuous fun g ↦ ρ g x) {w : X} {i₀ j₀ : Fin n} (hi₀j₀ : i₀ ≠ j₀)
    (hfix : ∀ x : ℝ, ρ (Matrix.SpecialLinearGroup.transvection hi₀j₀ x) w = w)
    (g : Matrix.SpecialLinearGroup (Fin n) ℝ) : ρ g w = w := by
  have hall := slReal_transvection_fixed_of_one_fixed ρ hρ hi₀j₀ hfix
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun x ↦ ρ x w = w) g
    (fun i j hij c hc ↦ ?_) (fun i j hij a ↦ hall i j hij a)
    (fun A B hA hB ↦ by simp [map_mul, hA, hB])
  rw [Matrix.SpecialLinearGroup.diag2n_decompose hij c hc]
  simp [map_mul, hall]

end MetricMautnerAndGeneration

end BanachPropertyT
