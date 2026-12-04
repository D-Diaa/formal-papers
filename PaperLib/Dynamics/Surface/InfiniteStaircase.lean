module

public import PaperLib.Dynamics.Ergodic.IntegerSkewWalk
public import PaperLib.Dynamics.Surface.AffineVeechSymmetry

import all PaperLib.Dynamics.Surface.AffineVeechSymmetry
import PaperLib.Dynamics.Surface.WindTreeUnfolding

/-!
# Theta Subgroups, Infinite Staircases, Wind-Tree Parity Loci, and Panov Homology

Pure arithmetic, combinatorial, and topological constructions for:

* the mod-`2` reduction `SL(2, ℤ) →* SL(2, ZMod 2)`, principal congruence subgroup `Γ(2)`, and
  theta subgroup `Γ_θ = ⟨H, J⟩` of index `3`;
* the width-`2` generalized staircase coordinate projection and first-return conjugacy with the
  integer skew walk `skewWalkMap`;
* the unit-height infinite staircase quotient `InfiniteStaircaseQuotient`, its four infinite-degree
  vertex orbits, its regular locus `InfiniteStaircaseRegular`, and the realization predicate
  `IsInfiniteStaircaseSurface`;
* the Rosen subgroup `G_λ ≤ SL(2, ℝ)`, geometric cylinder-modulus root `r_+(λ)`, general
  `λ`-staircase realization predicate `IsLambdaStaircaseSurface`, orientation-preserving affine
  derivative set `oneFormPosAffineDerivSet`, and Hooper affine group `hooperStaircaseAffineGroup`;
* the reduced-fraction Hubert–Lelièvre–Troubetzkoy wind-tree parity locus and Panov homology shear
  typology (`elliptic`, `hyperbolic`, `parabolic`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.sl2Mod2Hom`, `PaperLib.Dynamics.gamma2Subgroup`,
  `PaperLib.Dynamics.staircaseThetaMod2Subgroup`, `PaperLib.Dynamics.staircaseThetaSubgroup`,
  `PaperLib.Dynamics.staircaseShearH`, `PaperLib.Dynamics.staircaseShearV`,
  `PaperLib.Dynamics.staircaseRotJ`.
* `PaperLib.Dynamics.malagaCircleProj`, `PaperLib.Dynamics.malagaBottomReturn`.
* `PaperLib.Dynamics.generalizedStaircaseRel`, `PaperLib.Dynamics.InfiniteStaircaseQuotient`,
  `PaperLib.Dynamics.infiniteStaircaseMk`,
  `PaperLib.Dynamics.infiniteStaircaseInfiniteVertices`,
  `PaperLib.Dynamics.InfiniteStaircaseRegular`, `PaperLib.Dynamics.infiniteStaircaseInteriorPt`,
  `PaperLib.Dynamics.IsInfiniteStaircaseSurface`.
* `PaperLib.Dynamics.rosenGroup`, `PaperLib.Dynamics.lambdaStaircaseRoot`,
  `PaperLib.Dynamics.scalarGL2`, `PaperLib.Dynamics.oneFormPosAffineDerivSet`,
  `PaperLib.Dynamics.lambdaStaircaseStepX`, `PaperLib.Dynamics.IsLambdaStaircaseSurface`,
  `PaperLib.Dynamics.hooperStaircaseRotGL`, `PaperLib.Dynamics.hooperStaircaseAffineGroup`.
* `PaperLib.Dynamics.windTreeReducedParityLocus`, `PaperLib.Dynamics.panovHomologyH`,
  `PaperLib.Dynamics.panovHomologyV`.

## Main results

* `PaperLib.Dynamics.mem_staircaseThetaSubgroup_iff`,
  `PaperLib.Dynamics.gamma2Subgroup_le_staircaseThetaSubgroup`,
  `PaperLib.Dynamics.staircaseShearH_mem_gamma2Subgroup`,
  `PaperLib.Dynamics.staircaseShearV_mem_gamma2Subgroup`,
  `PaperLib.Dynamics.neg_one_mem_gamma2Subgroup`,
  `PaperLib.Dynamics.staircaseRotJ_not_mem_gamma2Subgroup`,
  `PaperLib.Dynamics.staircaseRotJ_mem_staircaseThetaSubgroup`,
  `PaperLib.Dynamics.gamma2Subgroup_lt_staircaseThetaSubgroup`,
  `PaperLib.Dynamics.staircaseThetaSubgroup_col_parity_ne`,
  `PaperLib.Dynamics.staircaseThetaSubgroup_eq_closure`,
  `PaperLib.Dynamics.sl2Mod2Hom_surjective`,
  `PaperLib.Dynamics.staircaseThetaSubgroup_index_eq_three`.
* `PaperLib.Dynamics.malagaCircleProj_bottomReturn`.
* `PaperLib.Dynamics.generalizedStaircaseRel_iff`,
  `PaperLib.Dynamics.infiniteStaircaseMk_interior_not_mem_infiniteVertices`,
  `PaperLib.Dynamics.infiniteStaircaseInfiniteVertices_eq_four_orbits`.
* `PaperLib.Dynamics.parabolicHoriz_mem_rosenGroup`,
  `PaperLib.Dynamics.parabolicVert_mem_rosenGroup`, `PaperLib.Dynamics.coe_scalarGL2`,
  `PaperLib.Dynamics.one_lt_lambdaStaircaseRoot`, `PaperLib.Dynamics.lambdaStaircaseRoot_sq`,
  `PaperLib.Dynamics.lambdaStaircaseRoot_recurrence`, `PaperLib.Dynamics.lambdaStaircaseRoot_two`,
  `PaperLib.Dynamics.one_le_lambdaStaircaseRoot`,
  `PaperLib.Dynamics.mem_oneFormPosAffineDerivSet_iff`,
  `PaperLib.Dynamics.mem_oneFormVeechSet_iff_mapGL_mem_oneFormPosAffineDerivSet`,
  `PaperLib.Dynamics.lambdaStaircaseStepX_two`, `PaperLib.Dynamics.isLambdaStaircaseSurface_iff`,
  `PaperLib.Dynamics.isLambdaStaircaseSurface_two_iff`,
  `PaperLib.Dynamics.mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup`,
  `PaperLib.Dynamics.mapGL_parabolicVert_mem_hooperStaircaseAffineGroup`,
  `PaperLib.Dynamics.mapGL_mem_hooperStaircaseAffineGroup_of_mem_rosenGroup`,
  `PaperLib.Dynamics.scalarGL2_sq_mem_hooperStaircaseAffineGroup`,
  `PaperLib.Dynamics.hooperStaircaseAffineGroup_two_eq`.
* `PaperLib.Dynamics.windTreeReducedParityLocus_nonempty`,
  `PaperLib.Dynamics.panovHomology_typology`.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
* D. Rosen, *A class of continued fractions associated with certain properly discontinuous groups*,
  *Duke Math. J.* **21** (1954), 549–563, DOI `10.1215/s0012-7094-54-02154-7`.
* V. Delecroix, P. Hubert, and S. Lelièvre, *Diffusion for the periodic wind-tree model*,
  *Ann. Sci. Éc. Norm. Supér.* (4) **47** (2014), no. 6, 1085–1110,
  DOI `10.24033/asens.2234`.
* K. Frączek and M. Schmoll, *Directional localization of light rays in a periodic array of
  retro-reflector lenses*, *Nonlinearity* **27** (2014), no. 7, 1689–1707,
  DOI `10.1088/0951-7715/27/7/1689`.
-/

public section

open scoped MatrixGroups ComplexConjugate
open MeasureTheory Set Filter TopologicalSpace

namespace PaperLib.Dynamics
open _root_.Dynamics

/-! ### 1. Theta Subgroup `Γ_θ ≤ SL(2, ℤ)` -/

/-- Canonical reduction homomorphism `SL(2, ℤ) →* SL(2, ZMod 2)`. -/
def sl2Mod2Hom : SL(2, ℤ) →* SL(2, ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

/-- Underlying entrywise reduction formula for `sl2Mod2Hom`. -/
@[simp] theorem sl2Mod2Hom_apply (A : SL(2, ℤ)) :
    (sl2Mod2Hom A : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 2) :=
  Matrix.SpecialLinearGroup.map_apply_coe (Int.castRingHom (ZMod 2)) A

/-- Principal level-`2` congruence subgroup `Γ(2) = ker(SL(2, ℤ) → SL(2, ZMod 2))`. -/
def gamma2Subgroup : Subgroup SL(2, ℤ) := sl2Mod2Hom.ker

/-- Membership characterization for the principal level-`2` congruence subgroup `Γ(2)`. -/
theorem mem_gamma2Subgroup_iff {A : SL(2, ℤ)} :
    A ∈ gamma2Subgroup ↔ sl2Mod2Hom A = 1 :=
  Iff.rfl

/-- Subgroup of `SL(2, ZMod 2)` fixing `(1, 1)^T ∈ (ZMod 2)²`. -/
def staircaseThetaMod2Subgroup : Subgroup SL(2, ZMod 2) where
  carrier := {M | M.1 0 0 + M.1 0 1 = 1 ∧ M.1 1 0 + M.1 1 1 = 1}
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide

/-- Membership characterization for `staircaseThetaMod2Subgroup`. -/
theorem mem_staircaseThetaMod2Subgroup_iff {M : SL(2, ZMod 2)} :
    M ∈ staircaseThetaMod2Subgroup ↔ M.1 0 0 + M.1 0 1 = 1 ∧ M.1 1 0 + M.1 1 1 = 1 :=
  Iff.rfl

/-- Theta subgroup `Γ_θ = {A ∈ SL(2, ℤ) | A (1, 1)^T ≡ (1, 1)^T (mod 2)}`. -/
def staircaseThetaSubgroup : Subgroup SL(2, ℤ) := staircaseThetaMod2Subgroup.comap sl2Mod2Hom

/-- Horizontal shear generator `H = [[1, 2], [0, 1]] ∈ SL(2, ℤ)`. -/
@[expose] def staircaseShearH : SL(2, ℤ) := ⟨Matrix.of ![![1, 2], ![0, 1]], by decide⟩

/-- Underlying matrix of `staircaseShearH`. -/
theorem staircaseShearH_coe :
    (staircaseShearH : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 2], ![0, 1]] :=
  rfl

/-- Vertical shear `V = [[1, 0], [2, 1]] ∈ SL(2, ℤ)`. -/
@[expose] def staircaseShearV : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![2, 1]], by decide⟩

/-- Underlying matrix of `staircaseShearV`. -/
theorem staircaseShearV_coe :
    (staircaseShearV : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![2, 1]] :=
  rfl

/-- Quarter-turn generator `J = [[0, 1], [-1, 0]] ∈ SL(2, ℤ)` exchanging horizontal and vertical
staircase steps. -/
@[expose] def staircaseRotJ : SL(2, ℤ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by decide⟩

/-- Underlying matrix of `staircaseRotJ`. -/
theorem staircaseRotJ_coe :
    (staircaseRotJ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![-1, 0]] :=
  rfl

/-- Membership characterization for `staircaseThetaSubgroup`. -/
theorem mem_staircaseThetaSubgroup_iff {A : SL(2, ℤ)} :
    A ∈ staircaseThetaSubgroup ↔
      ((A.1 0 0 : ZMod 2) + (A.1 0 1 : ZMod 2) = 1 ∧
        (A.1 1 0 : ZMod 2) + (A.1 1 1 : ZMod 2) = 1) := by
  simp [staircaseThetaSubgroup, staircaseThetaMod2Subgroup, Subgroup.mem_comap, sl2Mod2Hom]

/-- Principal level-`2` congruence subgroup `Γ(2)` is contained in `Γ_θ`. -/
theorem gamma2Subgroup_le_staircaseThetaSubgroup : gamma2Subgroup ≤ staircaseThetaSubgroup :=
  fun _ hA ↦ (show sl2Mod2Hom _ ∈ staircaseThetaMod2Subgroup by
    rw [show sl2Mod2Hom _ = 1 from hA]; exact staircaseThetaMod2Subgroup.one_mem)

/-- The horizontal shear `staircaseShearH = [[1, 2], [0, 1]]` lies in `Γ(2)`. -/
@[simp] theorem staircaseShearH_mem_gamma2Subgroup : staircaseShearH ∈ gamma2Subgroup :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- The vertical shear `staircaseShearV = [[1, 0], [2, 1]]` lies in `Γ(2)`. -/
@[simp] theorem staircaseShearV_mem_gamma2Subgroup : staircaseShearV ∈ gamma2Subgroup :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- The central involution `-1 ∈ SL(2, ℤ)` lies in `Γ(2)`. -/
@[simp] theorem neg_one_mem_gamma2Subgroup : (-1 : SL(2, ℤ)) ∈ gamma2Subgroup :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- The quarter-turn `staircaseRotJ = [[0, 1], [-1, 0]]` does not lie in `Γ(2)`. -/
@[simp] theorem staircaseRotJ_not_mem_gamma2Subgroup : staircaseRotJ ∉ gamma2Subgroup := fun h ↦
  absurd (congrArg (·.1 0 0) (show sl2Mod2Hom staircaseRotJ = 1 from h)) (by decide)

/-- The quarter-turn `staircaseRotJ = [[0, 1], [-1, 0]]` lies in `Γ_θ`. -/
@[simp] theorem staircaseRotJ_mem_staircaseThetaSubgroup : staircaseRotJ ∈ staircaseThetaSubgroup :=
  mem_staircaseThetaSubgroup_iff.mpr (by decide)

/-- Principal level-`2` congruence subgroup `Γ(2)` is a proper subgroup of `Γ_θ`. -/
theorem gamma2Subgroup_lt_staircaseThetaSubgroup : gamma2Subgroup < staircaseThetaSubgroup :=
  lt_of_le_of_ne gamma2Subgroup_le_staircaseThetaSubgroup fun heq ↦
    staircaseRotJ_not_mem_gamma2Subgroup (heq ▸ staircaseRotJ_mem_staircaseThetaSubgroup)

example :
    Subgroup.closure ({staircaseShearH, staircaseShearV, -1} : Set SL(2, ℤ)) ≤ gamma2Subgroup ∧
      staircaseRotJ ∉ gamma2Subgroup ∧
      staircaseRotJ ∈ staircaseThetaSubgroup ∧
      Subgroup.closure ({staircaseShearH, staircaseShearV, -1} : Set SL(2, ℤ)) <
        staircaseThetaSubgroup := by
  have hle : Subgroup.closure ({staircaseShearH, staircaseShearV, -1} : Set SL(2, ℤ)) ≤
      gamma2Subgroup := by
    rw [Subgroup.closure_le]
    rintro A (rfl | rfl | rfl)
    · exact staircaseShearH_mem_gamma2Subgroup
    · exact staircaseShearV_mem_gamma2Subgroup
    · exact neg_one_mem_gamma2Subgroup
  exact ⟨hle, staircaseRotJ_not_mem_gamma2Subgroup, staircaseRotJ_mem_staircaseThetaSubgroup,
    lt_of_le_of_lt hle gamma2Subgroup_lt_staircaseThetaSubgroup⟩

/-- Opposite-parity invariant of the left column of any matrix `A ∈ staircaseThetaSubgroup`:
`A.1 0 0` and `A.1 1 0` have distinct parities modulo `2`, hence `natAbs (A.1 0 0) ≠
natAbs (A.1 1 0)`. -/
theorem staircaseThetaSubgroup_col_parity_ne {A : SL(2, ℤ)} (hA : A ∈ staircaseThetaSubgroup) :
    (A.1 0 0 : ZMod 2) ≠ (A.1 1 0 : ZMod 2) ∧ (A.1 0 0).natAbs ≠ (A.1 1 0).natAbs := by
  obtain ⟨h0, h1⟩ := mem_staircaseThetaSubgroup_iff.mp hA
  have hdet_mod : (A.1 0 0 : ZMod 2) * (A.1 1 1 : ZMod 2) -
      (A.1 0 1 : ZMod 2) * (A.1 1 0 : ZMod 2) = 1 := by
    have h := A.2; rw [Matrix.det_fin_two] at h; simpa using congrArg (Int.cast : ℤ → ZMod 2) h
  have hmod_ne : (A.1 0 0 : ZMod 2) ≠ (A.1 1 0 : ZMod 2) := by
    generalize (A.1 0 0 : ZMod 2) = x, (A.1 0 1 : ZMod 2) = y,
      (A.1 1 0 : ZMod 2) = z, (A.1 1 1 : ZMod 2) = w at h0 h1 hdet_mod; revert x y z w; decide
  exact ⟨hmod_ne, fun habs ↦ hmod_ne <| (Int.natAbs_eq_natAbs_iff.mp habs).elim
    (fun h ↦ by rw [h]) (fun h ↦ by rw [h, Int.cast_neg, CharTwo.neg_eq])⟩

private lemma pow_staircaseShearH (m : ℤ) :
    (staircaseShearH ^ m).1 = Matrix.of ![![1, 2 * m], ![0, 1]] := by
  induction m using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [staircaseShearH]; ring
  | pred k ih =>
    have hinv : staircaseShearH⁻¹ = ⟨Matrix.of ![![1, -2], ![0, 1]], by decide⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide))
    rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- **Generators of the Theta Subgroup `Γ_θ`**: the subgroup `staircaseThetaSubgroup ≤ SL(2, ℤ)` is
generated by `staircaseShearH` and `staircaseRotJ`. -/
theorem staircaseThetaSubgroup_eq_closure :
    staircaseThetaSubgroup =
      Subgroup.closure ({staircaseShearH, staircaseRotJ} : Set SL(2, ℤ)) := by
  let G := Subgroup.closure ({staircaseShearH, staircaseRotJ} : Set SL(2, ℤ))
  have hH_G : staircaseShearH ∈ G := Subgroup.subset_closure (by simp)
  have hJ_G : staircaseRotJ ∈ G := Subgroup.subset_closure (by simp)
  have hm1_G : (-1 : SL(2, ℤ)) ∈ G := (Subtype.ext (by ext i j; fin_cases i <;>
    fin_cases j <;> decide) : staircaseRotJ * staircaseRotJ = -1) ▸ G.mul_mem hJ_G hJ_G
  have hV_G : staircaseShearV ∈ G := (inv_eq_of_mul_eq_one_right (Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> decide)) :
    ((-1) * staircaseRotJ * staircaseShearH * staircaseRotJ)⁻¹ = staircaseShearV) ▸
    G.inv_mem (G.mul_mem (G.mul_mem (G.mul_mem hm1_G hJ_G) hH_G) hJ_G)
  have hG_le : G ≤ staircaseThetaSubgroup := by
    rw [Subgroup.closure_le]
    rintro A (rfl | rfl) <;> exact mem_staircaseThetaSubgroup_iff.mpr (by decide)
  refine le_antisymm ?_ hG_le
  have hupper1 : ∀ B ∈ staircaseThetaSubgroup, B.1 1 0 = 0 → B.1 0 0 = 1 → B ∈ G :=
    fun B hB hc0 ha1 ↦ by
      have hd1 : B.1 1 1 = 1 := by have h := B.2; rw [Matrix.det_fin_two, ha1, hc0] at h; linarith
      obtain ⟨h0, -⟩ := mem_staircaseThetaSubgroup_iff.mp hB; rw [ha1, Int.cast_one] at h0
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by linear_combination h0)
      exact (Subtype.ext (by rw [pow_staircaseShearH]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha1, hm, hc0, hd1]) : B = staircaseShearH ^ m) ▸ G.zpow_mem hH_G m
  have hupper : ∀ B ∈ staircaseThetaSubgroup, B.1 1 0 = 0 → B ∈ G := fun B hB hc0 ↦ by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (show B.1 0 0 * B.1 1 1 = 1 from by
        have h := B.2; rw [Matrix.det_fin_two, hc0] at h; linarith) with ha1 | ham1
    · exact hupper1 B hB hc0 ha1
    · simpa [← mul_assoc] using G.mul_mem hm1_G (hupper1 ((-1) * B)
        (staircaseThetaSubgroup.mul_mem (hG_le hm1_G) hB) (by simp [hc0]) (by simp [ham1]))
  have hstep_V : ∀ B ∈ staircaseThetaSubgroup, 0 < (B.1 0 0).natAbs →
      (B.1 0 0).natAbs < (B.1 1 0).natAbs → ∃ U ∈ G, ((U * B).1 0 0).natAbs +
        ((U * B).1 1 0).natAbs < (B.1 0 0).natAbs + (B.1 1 0).natAbs := fun B _ ha_pos hlt ↦ by
    let Vinv : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![-2, 1]], by decide⟩
    have hVinv : staircaseShearV⁻¹ = Vinv :=
      inv_eq_of_mul_eq_one_right (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide))
    by_cases hsame : 0 < B.1 0 0 * B.1 1 0
    · refine ⟨Vinv, hVinv ▸ G.inv_mem hV_G, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp only [Vinv]; norm_num
      rcases mul_pos_iff.mp hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · refine ⟨staircaseShearV, hV_G, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp only [staircaseShearV]; norm_num
      rcases lt_or_gt_of_ne (Int.natAbs_pos.mp ha_pos) with _ | _ <;>
        [have := (by nlinarith : 0 ≤ B.1 1 0); have := (by nlinarith : B.1 1 0 ≤ 0)] <;> omega
  have hJ_col : ∀ M : SL(2, ℤ),
      (staircaseRotJ * M).1 0 0 = M.1 1 0 ∧ (staircaseRotJ * M).1 1 0 = -M.1 0 0 := fun M ↦ by
    refine ⟨?_, ?_⟩ <;> (rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]; simp [staircaseRotJ])
  have hind : ∀ (n : ℕ) (A : SL(2, ℤ)),
      (A.1 0 0).natAbs + (A.1 1 0).natAbs ≤ n → A ∈ staircaseThetaSubgroup → A ∈ G := by
    intro n; induction n with
    | zero => exact fun A _ hA ↦ hupper A hA (by omega)
    | succ n ih =>
      intro A hn hA; by_cases hc0 : A.1 1 0 = 0; · exact hupper A hA hc0
      by_cases ha0 : A.1 0 0 = 0
      · simpa using G.mul_mem (G.inv_mem hJ_G) (hupper (staircaseRotJ * A)
          (staircaseThetaSubgroup.mul_mem (hG_le hJ_G) hA) (by rw [(hJ_col A).2, ha0, neg_zero]))
      rcases lt_or_gt_of_ne (staircaseThetaSubgroup_col_parity_ne hA).2 with hlt | hgt
      · obtain ⟨U, hUG, hdec⟩ := hstep_V A hA (Int.natAbs_pos.mpr ha0) hlt
        simpa using G.mul_mem (G.inv_mem hUG)
          (ih (U * A) (by omega) (staircaseThetaSubgroup.mul_mem (hG_le hUG) hA))
      let B := staircaseRotJ * A; have hBt := staircaseThetaSubgroup.mul_mem (hG_le hJ_G) hA
      obtain ⟨U, hUG, hdec⟩ := hstep_V B hBt
        (by dsimp only [B]; rw [(hJ_col A).1]; exact Int.natAbs_pos.mpr hc0)
        (by dsimp only [B]; rw [(hJ_col A).1, (hJ_col A).2, Int.natAbs_neg]; exact hgt)
      simpa [B, mul_assoc] using G.mul_mem (G.inv_mem hJ_G) (G.mul_mem (G.inv_mem hUG)
        (ih (U * B) (by dsimp only [B] at hdec ⊢; rw [(hJ_col A).1, (hJ_col A).2,
          Int.natAbs_neg, add_comm] at hdec; omega) (staircaseThetaSubgroup.mul_mem
            (hG_le hUG) hBt)))
  exact fun A hA ↦ hind ((A.1 0 0).natAbs + (A.1 1 0).natAbs) A le_rfl hA

/-- Surjectivity of mod-`2` reduction `SL(2, ℤ) →* SL(2, ZMod 2)`. -/
theorem sl2Mod2Hom_surjective : Function.Surjective sl2Mod2Hom := fun M ↦ by
  let L : Fin 6 → SL(2, ℤ) := ![1, ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩,
    ⟨Matrix.of ![![1, 0], ![1, 1]], by decide⟩, staircaseRotJ,
    ⟨Matrix.of ![![1, 1], ![-1, 0]], by decide⟩, ⟨Matrix.of ![![0, 1], ![-1, 1]], by decide⟩]
  obtain ⟨i, hi⟩ := (by decide : ∀ X : SL(2, ZMod 2), ∃ i : Fin 6, sl2Mod2Hom (L i) = X) M
  exact ⟨L i, hi⟩

/-- The theta subgroup `staircaseThetaSubgroup` has index `3` in `SL(2, ℤ)`. -/
theorem staircaseThetaSubgroup_index_eq_three : staircaseThetaSubgroup.index = 3 := by
  let _ : DecidablePred (· ∈ staircaseThetaMod2Subgroup) := fun M ↦
    inferInstanceAs (Decidable (M.1 0 0 + M.1 0 1 = 1 ∧ M.1 1 0 + M.1 1 1 = 1))
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup staircaseThetaMod2Subgroup
  rw [show Nat.card SL(2, ZMod 2) = 6 by rw [Nat.card_eq_fintype_card]; decide,
    show Nat.card staircaseThetaMod2Subgroup = 2 by rw [Nat.card_eq_fintype_card]; decide] at hmul
  rw [staircaseThetaSubgroup, Subgroup.index_comap_of_surjective _ sl2Mod2Hom_surjective,
    Subgroup.index_eq_card]; omega

/-! ### 2. Generalized Staircase Bottom Return and Integer Skew-Walk Intertwining -/

/-- Coordinate projection `p(x, n) = (((x - 1) / 2) mod 1, n)` from the width-`2` bottom circles
`[0, 2) × ℤ` of a generalized staircase `M_h` to `[0, 1) × ℤ`. -/
noncomputable def malagaCircleProj (x : ℝ) : SkewUnitIco :=
  ⟨Int.fract ((x - 1) / 2), Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Underlying real coordinate `((x - 1) / 2) mod 1` of `malagaCircleProj x`. -/
theorem malagaCircleProj_val (x : ℝ) :
    (malagaCircleProj x).1 = Int.fract ((x - 1) / 2) := by
  rfl

/-- Exact first-return map on the union `[0, 2) × ℤ` of width-`2` bottom horizontal sides of a
generalized staircase `M_h` (`R_n = [0, 2] × [0, h_n]`, where `[0, 1) × {h_n}` glues to
`[1, 2) × {0} ⊂ R_{n+1}` by `+1` and `[1, 2) × {h_n}` glues to `[0, 1) × {0} ⊂ R_{n-1}` by `-1`)
for upward rays with horizontal-to-vertical ratio `cotTheta` (`c_n = h_n * cotTheta`). -/
noncomputable def malagaBottomReturn (h : ℤ → ℝ) (cotTheta : ℝ)
    (p : Set.Ico (0 : ℝ) 2 × ℤ) : Set.Ico (0 : ℝ) 2 × ℤ :=
  let xTop : ℝ := 2 * Int.fract ((p.1.1 + h p.2 * cotTheta) / 2)
  if hx : xTop < 1 then
    (⟨xTop + 1, by dsimp [xTop] at hx ⊢; constructor <;>
      linarith [Int.fract_nonneg ((p.1.1 + h p.2 * cotTheta) / 2)]⟩, p.2 + 1)
  else
    (⟨xTop - 1, by dsimp [xTop] at hx ⊢; constructor <;>
      linarith [Int.fract_lt_one ((p.1.1 + h p.2 * cotTheta) / 2)]⟩, p.2 - 1)

/-- Upward-step branch of `malagaBottomReturn` when `2 * {(p.1 + h(p.2) * cotTheta) / 2} < 1`. -/
theorem malagaBottomReturn_of_lt (h : ℤ → ℝ) (cotTheta : ℝ) (p : Set.Ico (0 : ℝ) 2 × ℤ)
    (hx : 2 * Int.fract ((p.1.1 + h p.2 * cotTheta) / 2) < 1) :
    (malagaBottomReturn h cotTheta p).1.1 =
        2 * Int.fract ((p.1.1 + h p.2 * cotTheta) / 2) + 1 ∧
      (malagaBottomReturn h cotTheta p).2 = p.2 + 1 := by
  dsimp only [malagaBottomReturn]
  split_ifs with hlt
  · exact ⟨rfl, rfl⟩
  · exact absurd hx hlt

/-- Downward-step branch of `malagaBottomReturn` when `1 ≤ 2 * {(p.1 + h(p.2) * cotTheta) / 2}`. -/
theorem malagaBottomReturn_of_ge (h : ℤ → ℝ) (cotTheta : ℝ) (p : Set.Ico (0 : ℝ) 2 × ℤ)
    (hx : 1 ≤ 2 * Int.fract ((p.1.1 + h p.2 * cotTheta) / 2)) :
    (malagaBottomReturn h cotTheta p).1.1 =
        2 * Int.fract ((p.1.1 + h p.2 * cotTheta) / 2) - 1 ∧
      (malagaBottomReturn h cotTheta p).2 = p.2 - 1 := by
  dsimp only [malagaBottomReturn]
  split_ifs with hlt
  · linarith
  · exact ⟨rfl, rfl⟩

/-- **Exact Intertwining of the Generalized Staircase First-Return Map with `skewWalkMap`**:
under `malagaCircleProj(x) = ((x - 1) / 2) mod 1`, the width-`2` generalized-staircase first-return
map `malagaBottomReturn h cotTheta` conjugates identically to `skewWalkMap α` with parameter
`α_n = (1 / 2) * (h_n * cotTheta) + 1 / 2` (carrying the width-`2` normalization factor `1 / 2`). -/
theorem malagaCircleProj_bottomReturn (h : ℤ → ℝ) (cotTheta : ℝ) (p : Set.Ico (0 : ℝ) 2 × ℤ) :
    let proj : Set.Ico (0 : ℝ) 2 × ℤ → SkewUnitIco × ℤ := fun q ↦ (malagaCircleProj q.1.1, q.2)
    proj (malagaBottomReturn h cotTheta p) =
      skewWalkMap (fun n ↦ (1 / 2 : ℝ) * (h n * cotTheta) + 1 / 2) (proj p) := by
  intro proj; let u : ℝ := (p.1.1 + h p.2 * cotTheta) / 2
  have hrot : (skewRotAdd ((1 / 2 : ℝ) * (h p.2 * cotTheta) + 1 / 2) (malagaCircleProj p.1.1)).1 =
      Int.fract u := by
    rw [skewRotAdd_val]; dsimp [malagaCircleProj]
    rw [show Int.fract ((p.1.1 - 1) / 2) + (1 / 2 * (h p.2 * cotTheta) + 1 / 2) =
        u - (Int.floor ((p.1.1 - 1) / 2) : ℝ) by rw [Int.fract]; dsimp only [u]; ring,
      Int.fract_sub_intCast]
  have hbr : (malagaBottomReturn h cotTheta p).1.1 =
      (if 2 * Int.fract u < 1 then 2 * Int.fract u + 1 else 2 * Int.fract u - 1) ∧
      (malagaBottomReturn h cotTheta p).2 = if 2 * Int.fract u < 1 then p.2 + 1 else p.2 - 1 := by
    dsimp only [malagaBottomReturn, u]; split_ifs <;> exact ⟨rfl, rfl⟩
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (malagaCircleProj (malagaBottomReturn h cotTheta p).1.1).1 = _
    rw [skewWalkMap_fst, hrot, hbr.1]; dsimp only [malagaCircleProj]; split_ifs
    · rw [show (2 * Int.fract u + 1 - 1) / 2 = Int.fract u by ring, Int.fract_fract]
    · rw [show (2 * Int.fract u - 1 - 1) / 2 = Int.fract u - ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_sub_intCast, Int.fract_fract]
  · change (malagaBottomReturn h cotTheta p).2 = _; rw [hbr.2, skewWalkMap_snd]; dsimp [proj]
    rw [hrot]; split_ifs <;> [rw [halfIntervalStep_of_lt (by linarith)];
      (rw [halfIntervalStep_of_ge (by linarith)]; omega)]

example :
    let h : ℤ → ℝ := fun _ ↦ 1; let s : ℝ := 1 / 2
    let p : Set.Ico (0 : ℝ) 2 × ℤ := (⟨0, by norm_num, by norm_num⟩, 0)
    (malagaCircleProj (malagaBottomReturn h s p).1.1).1 = 1 / 4 ∧
      (skewWalkMap (fun n ↦ h n * s + 1 / 2) (malagaCircleProj p.1.1, p.2)).1.1 = 1 / 2 ∧
      (malagaCircleProj (malagaBottomReturn h s p).1.1, (malagaBottomReturn h s p).2) ≠
        skewWalkMap (fun n ↦ h n * s + 1 / 2) (malagaCircleProj p.1.1, p.2) := by
  have hf14 : Int.fract (1 / 4 : ℝ) = 1 / 4 := Int.fract_eq_self.mpr (by norm_num)
  have hf12 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
  intro h s p
  have hlt : 2 * Int.fract ((p.1.1 + h p.2 * s) / 2) < 1 := by dsimp [h, s, p]; norm_num [hf14]
  have h1 : (malagaCircleProj (malagaBottomReturn h s p).1.1).1 = 1 / 4 := by
    simp only [malagaBottomReturn, hlt, ↓reduceDIte, malagaCircleProj]; dsimp [h, s, p]
    norm_num [hf14]
  have h2 : (skewWalkMap (fun n ↦ h n * s + 1 / 2) (malagaCircleProj p.1.1, p.2)).1.1 = 1 / 2 := by
    rw [skewWalkMap_fst, skewRotAdd_val]; dsimp [malagaCircleProj, h, s, p]
    rw [show ((0 : ℝ) - 1) / 2 = 1 / 2 - ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_sub_intCast,
      hf12, show (1 / 2 : ℝ) + (1 * (1 / 2) + 1 / 2) = 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, hf12]
  exact ⟨h1, h2, fun heq ↦ by linarith [congrArg (fun q : SkewUnitIco × ℤ ↦ q.1.1) heq]⟩

/-! ### 3. Unit-Height Infinite Staircase Quotient and Realization Predicate -/

/-- Concrete topological space of the unit-height staircase (`R_n = [0, 2] × [0, 1]`):
quotient of `ℤ × [0, 2] × [0, 1]` by `(n, 0, y) ~ (n, 2, y)`, `(n, x, 1) ~ (n + 1, x + 1, 0)` for
`x ∈ [0, 1]`, and `(n, x, 1) ~ (n - 1, x - 1, 0)` for `x ∈ [1, 2]`. -/
def generalizedStaircaseRel (p q : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1) : Prop :=
  (p.1 = q.1 ∧ p.2.1.1 = 0 ∧ q.2.1.1 = 2 ∧ p.2.2 = q.2.2) ∨
    (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ p.2.1.1 ≤ 1 ∧ q.1 = p.1 + 1 ∧ q.2.1.1 = p.2.1.1 + 1) ∨
    (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ 1 ≤ p.2.1.1 ∧ q.1 = p.1 - 1 ∧ q.2.1.1 = p.2.1.1 - 1)

/-- Characterization of an elementary gluing step `generalizedStaircaseRel p q`. -/
theorem generalizedStaircaseRel_iff {p q : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1} :
    generalizedStaircaseRel p q ↔
      (p.1 = q.1 ∧ p.2.1.1 = 0 ∧ q.2.1.1 = 2 ∧ p.2.2 = q.2.2) ∨
        (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ p.2.1.1 ≤ 1 ∧ q.1 = p.1 + 1 ∧ q.2.1.1 = p.2.1.1 + 1) ∨
        (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ 1 ≤ p.2.1.1 ∧ q.1 = p.1 - 1 ∧ q.2.1.1 = p.2.1.1 - 1) := by
  rfl

/-- Underlying topological quotient space of the infinite staircase (`h_n ≡ 1`). -/
abbrev InfiniteStaircaseQuotient : Type := Quotient (Relation.EqvGen.setoid generalizedStaircaseRel)

/-- Canonical quotient map `ℤ × [0, 2] × [0, 1] → InfiniteStaircaseQuotient`. -/
@[expose] def infiniteStaircaseMk (p : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1) :
    InfiniteStaircaseQuotient := Quotient.mk (Relation.EqvGen.setoid generalizedStaircaseRel) p

/-- Quotient equality induced by an elementary gluing step `generalizedStaircaseRel p q`. -/
theorem infiniteStaircaseMk_eq_of_rel {p q : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1}
    (h : generalizedStaircaseRel p q) : infiniteStaircaseMk p = infiniteStaircaseMk q :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

/-- Characterization of equality in `InfiniteStaircaseQuotient`. -/
theorem infiniteStaircaseMk_eq_iff {p q : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1} :
    infiniteStaircaseMk p = infiniteStaircaseMk q ↔ Relation.EqvGen generalizedStaircaseRel p q :=
  Quotient.eq

/-- Infinite-degree vertex classes in `InfiniteStaircaseQuotient`. -/
def infiniteStaircaseInfiniteVertices : Set InfiniteStaircaseQuotient :=
  {q | Infinite (infiniteStaircaseMk ⁻¹' {q})}

/-- Membership characterization for `infiniteStaircaseInfiniteVertices`. -/
theorem mem_infiniteStaircaseInfiniteVertices_iff (q : InfiniteStaircaseQuotient) :
    q ∈ infiniteStaircaseInfiniteVertices ↔ Infinite (infiniteStaircaseMk ⁻¹' {q}) := Iff.rfl

/-- Regular locus of the infinite staircase obtained by deleting infinite-degree vertices. -/
abbrev InfiniteStaircaseRegular : Type := ↑(Set.univ \ infiniteStaircaseInfiniteVertices)

private abbrev StaircasePt := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1

private abbrev spt (k : ℤ) (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2 := by norm_num)
    (hy : y ∈ Set.Icc (0 : ℝ) 1 := by norm_num) : StaircasePt := (k, ⟨x, hx⟩, ⟨y, hy⟩)

private def isStaircaseVertex (p : StaircasePt) : Prop :=
  (p.2.1.1 = 0 ∨ p.2.1.1 = 1 ∨ p.2.1.1 = 2) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1)

private def staircaseSymmRel (p q : StaircasePt) : Prop :=
  generalizedStaircaseRel p q ∨ generalizedStaircaseRel q p

private lemma staircase_pt_ext {p q : StaircasePt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q := Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

private lemma generalizedStaircaseRel_preserves_vertex {p q : StaircasePt}
    (h : generalizedStaircaseRel p q) : isStaircaseVertex p ↔ isStaircaseVertex q := by
  have hp0 := p.2.1.2.1; have hp2 := p.2.1.2.2
  rcases h with ⟨-, hpx, hqx, hpy⟩ | ⟨hpy, hqy, hp1, -, hqx⟩ | ⟨hpy, hqy, hp1, -, hqx⟩
  · simp only [isStaircaseVertex, hpx, hqx, hpy]; tauto
  all_goals simp only [isStaircaseVertex, hpy, hqy, hqx]
  all_goals refine ⟨fun ⟨hx, _⟩ ↦ ⟨?_, by simp⟩, fun ⟨hx, _⟩ ↦ ⟨?_, by simp⟩⟩ <;>
    rcases hx with h0 | h1 | h2 <;> first | linarith | exact Or.inl (by linarith) |
      exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

private lemma staircaseSymmRel_unique {u v w : StaircasePt} (hu : ¬ isStaircaseVertex u)
    (hv : staircaseSymmRel u v) (hw : staircaseSymmRel u w) : v = w := by
  have hv0 := v.2.1.2.1; have hv2 := v.2.1.2.2; have hw0 := w.2.1.2.1; have hw2 := w.2.1.2.2
  have hne : u.2.2.1 = 0 ∨ u.2.2.1 = 1 → u.2.1.1 ≠ 0 ∧ u.2.1.1 ≠ 1 ∧ u.2.1.1 ≠ 2 := fun hy ↦
    ⟨fun h ↦ hu ⟨.inl h, hy⟩, fun h ↦ hu ⟨.inr (.inl h), hy⟩, fun h ↦ hu ⟨.inr (.inr h), hy⟩⟩
  have hdisj {a b} (ha : generalizedStaircaseRel u a) (hb : generalizedStaircaseRel b u) : False :=
    match ha.elim (fun h ↦ Or.inl h.2.1) (fun h ↦ Or.inr (h.elim (·.1) (·.1))),
          hb.elim (fun h ↦ Or.inl h.2.2.1) (fun h ↦ Or.inr (h.elim (·.2.1) (·.2.1))) with
    | .inl h0, .inl h2 => by linarith | .inl h0, .inr h3 => (hne (.inl h3)).1 h0
    | .inr h1, .inl h2 => (hne (.inr h1)).2.2 h2 | .inr _, .inr _ => by linarith
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · rcases hv with ⟨h1, hx0, hx2, hy⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ <;>
      rcases hw with ⟨h1', hx0', hx2', hy'⟩ | ⟨hy1', hy0', _hx1', hw1, hwx⟩ |
        ⟨hy1', hy0', _hx1', hw1, hwx⟩ <;> first
    | exact staircase_pt_ext (by omega) (by linarith) (congrArg Subtype.val (hy.symm.trans hy'))
    | exact staircase_pt_ext (by omega) (by linarith) (by linarith)
    | exact ((hne (Or.inr (by assumption))).1 (by assumption)).elim
    | exact ((hne (Or.inr (by assumption))).2.1 (by linarith)).elim
  · exact (hdisj hv hw).elim
  · exact (hdisj hw hv).elim
  · rcases hv with ⟨h1, hx0, hx2, hy⟩ | ⟨hy1, hy0, _hv1_le, hv1, hvx⟩ |
        ⟨hy1, hy0, _hv1_le, hv1, hvx⟩ <;> rcases hw with ⟨h1', hx0', hx2', hy'⟩ |
        ⟨hy1', hy0', _hw1_le, hw1, hwx⟩ | ⟨hy1', hy0', _hw1_le, hw1, hwx⟩ <;> first
    | exact staircase_pt_ext (by omega) (by linarith) (congrArg Subtype.val (hy.trans hy'.symm))
    | exact staircase_pt_ext (by omega) (by linarith) (by linarith)
    | exact ((hne (Or.inl (by assumption))).2.2 (by assumption)).elim
    | exact ((hne (Or.inl (by assumption))).2.1 (by linarith)).elim

private lemma eqvGen_staircase_invariants {p q : StaircasePt}
    (h : Relation.EqvGen generalizedStaircaseRel p q) :
    (isStaircaseVertex p ↔ isStaircaseVertex q) ∧
    ((isStaircaseVertex p ∧ (p.2.1.1 = 1 ↔ p.2.2.1 = 1)) ↔
      (isStaircaseVertex q ∧ (q.2.1.1 = 1 ↔ q.2.2.1 = 1))) ∧
    (p.1 + if p.2.2.1 = 1 then (1 : ℤ) else 0) % 2 =
      (q.1 + if q.2.2.1 = 1 then (1 : ℤ) else 0) % 2 := by
  induction h with
  | refl _ => exact ⟨Iff.rfl, Iff.rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ _ _ _ a b => exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
  | rel _ _ hr =>
    have hv := generalizedStaircaseRel_preserves_vertex hr; refine ⟨hv, ?_, ?_⟩
    · have hst : ∀ {u v : StaircasePt}, isStaircaseVertex u → generalizedStaircaseRel u v →
          ((u.2.1.1 = 1 ↔ u.2.2.1 = 1) ↔ (v.2.1.1 = 1 ↔ v.2.2.1 = 1)) := fun {u v} hu huv ↦ by
        rcases huv with ⟨-, hux, hvx, huy⟩ | ⟨huy, hvy, hu1, -, hvx⟩ | ⟨huy, hvy, hu1, -, hvx⟩
        · simp only [hux, hvx, huy]; norm_num
        all_goals rcases hu.1 with hux | hux | hux <;>
          first | (rw [hux] at hu1; exfalso; linarith) | (simp only [hux, huy, hvy, hvx]; norm_num)
      exact ⟨fun ⟨ha, he⟩ ↦ ⟨hv.mp ha, (hst ha hr).mp he⟩,
        fun ⟨hb, he⟩ ↦ ⟨hv.mpr hb, (hst (hv.mpr hb) hr).mpr he⟩⟩
    · rcases hr with ⟨hab, -, -, hay⟩ | ⟨hay, hby, -, hb1, -⟩ | ⟨hay, hby, -, hb1, -⟩
      · rw [hab, hay]
      all_goals rw [hay, hby, hb1]; split_ifs <;> first | omega | norm_num at *

private lemma eqvGen_staircase_nonVertex {p q : StaircasePt}
    (h : Relation.EqvGen generalizedStaircaseRel p q) (hp : ¬ isStaircaseVertex p) :
    q = p ∨ staircaseSymmRel p q :=
  h.rec (fun _ _ hr _ ↦ .inr (.inl hr)) (fun _ _ ↦ .inl rfl)
    (fun _ _ hab ih hp ↦ (ih fun h ↦ hp ((eqvGen_staircase_invariants hab).1.mp h)).elim
      (fun h ↦ .inl h.symm) (.inr ∘ .symm))
    (fun _ b _ hab _ ih1 ih2 hp ↦
      have hb : ¬ isStaircaseVertex b := fun h ↦ hp ((eqvGen_staircase_invariants hab).1.mpr h)
      (ih1 hp).elim (fun h ↦ h ▸ ih2 hb) fun h1 ↦ (ih2 hb).elim (fun h ↦ .inr (h.symm ▸ h1))
        fun h2 ↦ .inl (staircaseSymmRel_unique hb h2 h1.symm)) hp

private lemma not_mem_infiniteVertices_of_not_vertex {p : StaircasePt}
    (hp : ¬ isStaircaseVertex p) : infiniteStaircaseMk p ∉ infiniteStaircaseInfiniteVertices :=
  not_infinite_iff_finite.mpr (((Set.finite_singleton p).union (Set.Subsingleton.finite
    (s := {q | staircaseSymmRel p q}) fun _ hv _ hw ↦ staircaseSymmRel_unique hp hv hw)).subset
      (fun r hr ↦ eqvGen_staircase_nonVertex (Quotient.exact
        (show infiniteStaircaseMk r = infiniteStaircaseMk p from hr)).symm hp)).to_subtype

/-- Every open step interior point `(n, x, y)` (`(x, y) ∈ (0, 2) × (0, 1)`) has a singleton
quotient fiber and hence lies outside `infiniteStaircaseInfiniteVertices`. -/
theorem infiniteStaircaseMk_interior_not_mem_infiniteVertices (n : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let p : ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1 :=
      (n, ⟨x, Set.Ioo_subset_Icc_self hx⟩, ⟨y, Set.Ioo_subset_Icc_self hy⟩)
    infiniteStaircaseMk ⁻¹' {infiniteStaircaseMk p} = {p} ∧
      infiniteStaircaseMk p ∉ infiniteStaircaseInfiniteVertices := by
  intro p; have hp_nv : ¬ isStaircaseVertex p :=
    fun ⟨_, hy01⟩ ↦ hy01.elim (fun h0 ↦ hy.1.ne' h0) (fun h1 ↦ hy.2.ne h1)
  refine ⟨by ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact ⟨fun hq ↦
    (eqvGen_staircase_nonVertex (Quotient.exact hq).symm hp_nv).elim id (fun hs ↦ False.elim <| by
      rcases hs with (⟨-, hx0, -, -⟩ | ⟨hy1, -, -⟩ | ⟨hy1, -, -⟩) |
        (⟨-, -, hx2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩) <;> dsimp only [p] at * <;>
        linarith [hx.1, hx.2, hy.1, hy.2]), fun hq ↦ hq ▸ rfl⟩,
    not_mem_infiniteVertices_of_not_vertex hp_nv⟩

private lemma eqvGen_step_two_int {f : ℤ → StaircasePt}
    (hstep : ∀ n, Relation.EqvGen generalizedStaircaseRel (f n) (f (n + 2))) (n m : ℤ) :
    Relation.EqvGen generalizedStaircaseRel (f n) (f (n + 2 * m)) := by
  induction m using Int.induction_on with
  | zero => simpa using Relation.EqvGen.refl (f n)
  | succ k ih =>
    rw [show n + 2 * ((k : ℤ) + 1) = (n + 2 * k) + 2 by omega]; exact ih.trans _ _ _ (hstep _)
  | pred k ih =>
    have h := (hstep (n + 2 * (-k - 1))).symm
    rw [show n + 2 * (-k - 1) + 2 = n + 2 * (-k) by omega] at h; exact ih.trans _ _ _ h

private lemma eqvGen_staircase_shift_zero (n m : ℤ) :
    Relation.EqvGen generalizedStaircaseRel (spt n 0 0) (spt (n + 2 * m) 0 0) :=
  eqvGen_step_two_int (fun k ↦ ((Relation.EqvGen.rel (spt (k + 1) 1 1) (spt k 0 0)
    (Or.inr (Or.inr ⟨rfl, rfl, le_rfl, by dsimp [spt]; omega, by norm_num⟩))).symm.trans _ _ _
    (Relation.EqvGen.rel _ (spt (k + 2) 2 0) (Or.inr (Or.inl ⟨rfl, rfl, le_rfl,
      by dsimp [spt]; omega, by norm_num⟩)))).trans _ _ _
    (Relation.EqvGen.rel (spt (k + 2) 0 0) _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)).symm) n m

private lemma eqvGen_staircase_shift_one (n m : ℤ) :
    Relation.EqvGen generalizedStaircaseRel (spt n 1 0) (spt (n + 2 * m) 1 0) :=
  eqvGen_step_two_int (fun k ↦ ((Relation.EqvGen.rel (spt (k + 1) 2 1) (spt k 1 0)
    (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, by dsimp [spt]; omega, by norm_num⟩))).symm.trans _ _ _
    (Relation.EqvGen.rel (spt (k + 1) 0 1) _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)).symm).trans _ _ _
    (Relation.EqvGen.rel (spt (k + 1) 0 1) _ (Or.inr (Or.inl
      ⟨rfl, rfl, by norm_num, by dsimp [spt]; omega, by norm_num⟩)))) n m

/-- The infinite-degree vertex locus `infiniteStaircaseInfiniteVertices` equals the four
pairwise distinct orbits of `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, and `(1, 1, 0)`. -/
theorem infiniteStaircaseInfiniteVertices_eq_four_orbits :
    let q00 := infiniteStaircaseMk (0, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
    let q10 := infiniteStaircaseMk (1, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
    let q01 := infiniteStaircaseMk (0, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
    let q11 := infiniteStaircaseMk (1, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
    infiniteStaircaseInfiniteVertices = {q00, q10, q01, q11} ∧
      Pairwise (fun i j : Fin 4 ↦ ![q00, q10, q01, q11] i ≠ ![q00, q10, q01, q11] j) := by
  intro q00 q10 q01 q11; have hinf : ∀ {f : ℤ → StaircasePt}, (∀ n, (f n).1 = n) →
      (∀ n m, Relation.EqvGen generalizedStaircaseRel (f n) (f (n + 2 * m))) →
      ∀ k0, infiniteStaircaseMk (f k0) ∈ infiniteStaircaseInfiniteVertices := fun {f} hfst hsh k0 ↦
    Infinite.of_injective (fun m : ℤ ↦ (⟨f (k0 + 2 * m), Quotient.sound (hsh k0 m).symm⟩ :
      infiniteStaircaseMk ⁻¹' {infiniteStaircaseMk (f k0)}))
      fun _ _ hab ↦ by have h1 := congrArg (fun x ↦ x.1.1) hab; rw [hfst, hfst] at h1; omega
  let pts : Fin 4 → StaircasePt := fun i ↦ (((i.1 % 2 : ℕ) : ℤ), ⟨if i.1 < 2 then 0 else 1,
    by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩, ⟨0, by norm_num, by norm_num⟩)
  have hpts : ∀ i : Fin 4, ![q00, q10, q01, q11] i = infiniteStaircaseMk (pts i) :=
    fun i ↦ by fin_cases i <;> rfl
  have hptsA : ∀ i : Fin 4,
      (isStaircaseVertex (pts i) ∧ ((pts i).2.1.1 = 1 ↔ (pts i).2.2.1 = 1)) ↔ i.1 < 2 :=
    fun i ↦ by fin_cases i <;> simp [pts, isStaircaseVertex]
  refine ⟨Set.Subset.antisymm (fun q hq ↦ ?_) ?_, fun i j hij heq ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    have hp_v := Classical.byContradiction fun hnv ↦ not_mem_infiniteVertices_of_not_vertex hnv hq
    let S : Set InfiniteStaircaseQuotient := {q00, q10, q01, q11}
    have hmod {f : ℤ → StaircasePt} (hsh : ∀ n m, Relation.EqvGen generalizedStaircaseRel (f n)
        (f (n + 2 * m))) (h0 : infiniteStaircaseMk (f 0) ∈ S) (h1 : infiniteStaircaseMk (f 1) ∈ S)
        (k : ℤ) : infiniteStaircaseMk (f k) ∈ S := by
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [(infiniteStaircaseMk_eq_iff.mpr (by simpa using hsh 0 m)).symm]; exact h0
      · rw [(infiniteStaircaseMk_eq_iff.mpr (by simpa [add_comm] using hsh 1 m)).symm]; exact h1
    have h0 := hmod eqvGen_staircase_shift_zero (.inl rfl) (.inr (.inl rfl))
    have h1 := hmod eqvGen_staircase_shift_one (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl)))
    have qmem {a b} (h : generalizedStaircaseRel a b) (hb : infiniteStaircaseMk b ∈ S) :
        infiniteStaircaseMk a ∈ S := infiniteStaircaseMk_eq_of_rel h ▸ hb
    change infiniteStaircaseMk p ∈ S
    rcases p with ⟨n, ⟨x, hx⟩, ⟨y, hy⟩⟩; rcases hp_v with ⟨hxv, hyv⟩; dsimp only at hxv hyv
    rcases hxv with rfl | rfl | rfl <;> rcases hyv with rfl | rfl
    · exact h0 n
    · exact qmem (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩)) (h1 (n + 1))
    · exact h1 n
    · exact qmem (Or.inr (Or.inr ⟨rfl, rfl, le_rfl, rfl, by norm_num⟩)) (h0 (n - 1))
    · exact (infiniteStaircaseMk_eq_of_rel (Or.inl ⟨rfl, rfl, rfl, rfl⟩) :
        infiniteStaircaseMk (spt n 0 0) = infiniteStaircaseMk (n, ⟨2, hx⟩, ⟨0, hy⟩)).symm ▸ h0 n
    · exact qmem (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩)) (h1 (n - 1))
  · rintro q (rfl | rfl | rfl | rfl) <;> [exact hinf (fun _ ↦ rfl) eqvGen_staircase_shift_zero 0;
      exact hinf (fun _ ↦ rfl) eqvGen_staircase_shift_zero 1;
      exact hinf (fun _ ↦ rfl) eqvGen_staircase_shift_one 0;
      exact hinf (fun _ ↦ rfl) eqvGen_staircase_shift_one 1]
  · rw [hpts i, hpts j] at heq; have hinv := eqvGen_staircase_invariants (Quotient.exact heq)
    have hB := hinv.2.2; have hA := (hptsA i).symm.trans (hinv.2.1.trans (hptsA j))
    dsimp only [pts] at hB
    split_ifs at hB <;> (have := i.2; have := j.2; exact hij (Fin.ext (by omega)))

/-- Interior point `(n, x, y)` of step `n` in `InfiniteStaircaseRegular` for
`(x, y) ∈ (0, 2) × (0, 1)`. -/
def infiniteStaircaseInteriorPt (n : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    InfiniteStaircaseRegular :=
  ⟨infiniteStaircaseMk (n, ⟨x, Set.Ioo_subset_Icc_self hx⟩, ⟨y, Set.Ioo_subset_Icc_self hy⟩),
    ⟨trivial, (infiniteStaircaseMk_interior_not_mem_infiniteVertices n hx hy).2⟩⟩

/-- Underlying quotient point of `infiniteStaircaseInteriorPt n hx hy`. -/
theorem infiniteStaircaseInteriorPt_val (n : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (infiniteStaircaseInteriorPt n hx hy).1 = infiniteStaircaseMk
      (n, ⟨x, Set.Ioo_subset_Icc_self hx⟩, ⟨y, Set.Ioo_subset_Icc_self hy⟩) := by rfl

/-- Realization predicate for the unit-height infinite staircase on an
`AnalyticTranslationSurface`: `S.Carrier` is homeomorphic to `InfiniteStaircaseRegular` via a map
carrying each width-`2`, height-`1` open step `(0, 2) × (0, 1)` into a flat chart with Euclidean
coordinate `x + i y`. -/
def IsInfiniteStaircaseSurface (S : AnalyticTranslationSurface) : Prop :=
  ∃ e : InfiniteStaircaseRegular ≃ₜ S.Carrier,
    ∀ n : ℤ, ∃ φ : OpenPartialHomeomorph S.Carrier ℂ,
      isFlatChart S.form φ ∧
        ∀ (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
          e (infiniteStaircaseInteriorPt n hx hy) ∈ φ.source ∧
            φ (e (infiniteStaircaseInteriorPt n hx hy)) = (x : ℂ) + (y : ℂ) * Complex.I

/-- Characterization of `IsInfiniteStaircaseSurface`. -/
theorem isInfiniteStaircaseSurface_iff (S : AnalyticTranslationSurface) :
    IsInfiniteStaircaseSurface S ↔
      ∃ e : InfiniteStaircaseRegular ≃ₜ S.Carrier,
        ∀ n : ℤ, ∃ φ : OpenPartialHomeomorph S.Carrier ℂ, isFlatChart S.form φ ∧
          ∀ (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
            e (infiniteStaircaseInteriorPt n hx hy) ∈ φ.source ∧
              φ (e (infiniteStaircaseInteriorPt n hx hy)) = (x : ℂ) + (y : ℂ) * Complex.I := by
  rfl

example : Nonempty InfiniteStaircaseRegular ∧
    ¬ IsInfiniteStaircaseSurface complexPlaneTranslationSurface := by
  have hy0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨⟨infiniteStaircaseInteriorPt 0 (x := 1) (y := 1 / 2) (by norm_num) hy0⟩, ?_⟩
  rintro ⟨e, hstep⟩; obtain ⟨φ, hφ, h0⟩ := hstep 0
  let f : Set.Icc (0 : ℝ) 2 → InfiniteStaircaseRegular := fun x ↦
    ⟨infiniteStaircaseMk (0, x, ⟨1 / 2, Set.Ioo_subset_Icc_self hy0⟩), ⟨trivial,
      not_mem_infiniteVertices_of_not_vertex fun ⟨_, hy⟩ ↦ by norm_num at hy⟩⟩
  have hf_cont : Continuous f := (continuous_quotient_mk'.comp (by fun_prop)).subtype_mk _
  let p0 : ℂ := e (infiniteStaircaseInteriorPt 0 (x := 1 / 2) (by norm_num) hy0)
  have he_eq : ∀ x : Set.Icc (0 : ℝ) 2, x.1 ∈ Set.Ioo (0 : ℝ) 2 →
      e (f x) = p0 + ((x.1 - 1 / 2 : ℝ) : ℂ) := by
    rintro ⟨x, _⟩ hx; obtain ⟨hp0_m, hp0_v⟩ := h0 (1 / 2) (1 / 2) (by norm_num) hy0
    have hseg : segment ℝ (φ p0)
        (φ p0 + ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) ⊆ φ.target := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hu : a * (1 / 2 : ℝ) + b * x ∈ Set.Ioo (0 : ℝ) 2 := by
        rcases eq_or_lt_of_le hb with rfl | _ <;>
          [exact ⟨by linarith, by linarith⟩; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]
      obtain ⟨hmem, hval⟩ := h0 (a * (1 / 2) + b * x) (1 / 2) hu hy0
      convert φ.map_source hmem; rw [hval, hp0_v]
      apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith
    have hfl := ((IsDirectionalTranslationFlow_def _ _ _).mp
      (isDirectionalTranslationFlow_complexPlane 0)).2.2.2 φ hφ p0 hp0_m (x - 1 / 2) hseg
    have hvals : φ (p0 + ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) =
        φ (e (infiniteStaircaseInteriorPt 0 hx hy0)) := by
      rw [hfl.2, hp0_v, (h0 x (1 / 2) hx hy0).2]; simp; ring
    change e (infiniteStaircaseInteriorPt 0 hx hy0) = _
    simpa using (φ.injOn hfl.1 (h0 x (1 / 2) hx hy0).1 hvals).symm
  have hdense : Dense (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 2) :=
    Topology.IsInducing.subtypeVal.dense_iff.mpr fun x ↦ by
      rw [Set.image_preimage_eq_iff.mpr (by simpa using Set.Ioo_subset_Icc_self),
        closure_Ioo (by norm_num)]; exact x.2
  have hall := (e.continuous.comp hf_cont).ext_on hdense (by fun_prop) he_eq
  have hcon := (congrFun hall ⟨0, by norm_num, by norm_num⟩).symm.trans ((congrArg e (Subtype.ext
    (infiniteStaircaseMk_eq_of_rel (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) : f ⟨0, by norm_num,
    by norm_num⟩ = f ⟨2, by norm_num, by norm_num⟩)).trans (congrFun hall ⟨2, by norm_num,
    by norm_num⟩))
  norm_num at hcon

/-! ### 4. Rosen Group and `λ`-Staircase Root -/

/-- Rosen group `G_λ = ⟨[[1, λ], [0, 1]], [[1, 0], [λ, 1]]⟩ ≤ SL(2, ℝ)`. -/
noncomputable def rosenGroup (lam : ℝ) : Subgroup SL(2, ℝ) :=
  Subgroup.closure ({parabolicHoriz lam, parabolicVert lam} : Set SL(2, ℝ))

/-- Subgroup-closure characterization of `rosenGroup lam`. -/
theorem rosenGroup_eq_closure (lam : ℝ) :
    rosenGroup lam = Subgroup.closure ({parabolicHoriz lam, parabolicVert lam} : Set SL(2, ℝ)) := by
  rfl

/-- Horizontal parabolic shear `parabolicHoriz lam` lies in `rosenGroup lam`. -/
@[simp] theorem parabolicHoriz_mem_rosenGroup (lam : ℝ) : parabolicHoriz lam ∈ rosenGroup lam :=
  Subgroup.subset_closure (by simp)

/-- Vertical parabolic shear `parabolicVert lam` lies in `rosenGroup lam`. -/
@[simp] theorem parabolicVert_mem_rosenGroup (lam : ℝ) : parabolicVert lam ∈ rosenGroup lam :=
  Subgroup.subset_closure (by simp)

/-- Positive root `r_+(λ) = (λ + √(λ² - 4)) / 2` of `x² - λ x + 1 = 0` for `λ > 2`. -/
noncomputable def lambdaStaircaseRoot (lam : ℝ) : ℝ :=
  (lam + Real.sqrt (lam ^ 2 - 4)) / 2

/-- Invertible scalar `2 × 2` real matrix `r · I_2 ∈ GL (Fin 2) ℝ` for `r ≠ 0`. -/
@[expose] noncomputable def scalarGL2 (r : ℝ) (hr : r ≠ 0) : GL (Fin 2) ℝ where
  val := Matrix.scalar (Fin 2) r
  inv := Matrix.scalar (Fin 2) r⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hr, map_one]

/-- Underlying matrix of `scalarGL2 r hr` is `Matrix.scalar (Fin 2) r`. -/
@[simp] theorem coe_scalarGL2 (r : ℝ) (hr : r ≠ 0) :
    ((scalarGL2 r hr : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) r := by
  rfl

/-- For `λ > 2`, the positive root `r_+(λ) = (λ + √(λ² - 4)) / 2` satisfies `1 < r_+(λ)`. -/
theorem one_lt_lambdaStaircaseRoot {lam : ℝ} (hlam : 2 < lam) :
    1 < lambdaStaircaseRoot lam := by
  have hdisc : 0 < lam ^ 2 - 4 := by nlinarith
  dsimp [lambdaStaircaseRoot]
  linarith [Real.sqrt_pos.mpr hdisc]

/-- For `λ > 2`, `r_+(λ)` satisfies the quadratic relation `r_+(λ)^2 = λ * r_+(λ) - 1`. -/
theorem lambdaStaircaseRoot_sq {lam : ℝ} (hlam : 2 < lam) :
    lambdaStaircaseRoot lam ^ 2 = lam * lambdaStaircaseRoot lam - 1 := by
  have hdisc : 0 ≤ lam ^ 2 - 4 := by nlinarith
  dsimp [lambdaStaircaseRoot]
  linear_combination (Real.sq_sqrt hdisc) / 4

/-- For `λ > 2`, the geometric sequence `h_n = r_+(λ)^n` satisfies `r_+(λ) > 1` and the
Hooper–Thurston–Veech cylinder-modulus recurrence `h_{n-1} + h_{n+1} = λ * h_n`. -/
theorem lambdaStaircaseRoot_recurrence {lam : ℝ} (hlam : 2 < lam) (n : ℤ) :
    1 < lambdaStaircaseRoot lam ∧
      lambdaStaircaseRoot lam ^ (n - 1) + lambdaStaircaseRoot lam ^ (n + 1) =
        lam * lambdaStaircaseRoot lam ^ n := by
  let r := lambdaStaircaseRoot lam
  have hr1 : 1 < r := one_lt_lambdaStaircaseRoot hlam
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hinv : r⁻¹ + r = lam := mul_left_cancel₀ hr0
    (by rw [mul_add, mul_inv_cancel₀ hr0, ← sq, lambdaStaircaseRoot_sq hlam]; ring)
  exact ⟨hr1, by rw [zpow_sub_one₀ hr0 n, zpow_add_one₀ hr0 n, ← mul_add, hinv, mul_comm]⟩

/-- At `λ = 2`, the `λ`-staircase root equals `1`. -/
@[simp] theorem lambdaStaircaseRoot_two : lambdaStaircaseRoot 2 = 1 := by
  dsimp [lambdaStaircaseRoot]
  norm_num

/-- For `λ ≥ 2`, the positive root `r_+(λ) = (λ + √(λ² - 4)) / 2` satisfies `1 ≤ r_+(λ)`. -/
theorem one_le_lambdaStaircaseRoot {lam : ℝ} (hlam : 2 ≤ lam) :
    1 ≤ lambdaStaircaseRoot lam := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · simp
  · exact (one_lt_lambdaStaircaseRoot hlt).le

/-- Set of orientation-preserving linear derivatives in `GL⁺(2, ℝ)` of affine homeomorphisms of
`(X, ωf)`. -/
def oneFormPosAffineDerivSet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : TauCeti.RiemannSurface.OneForm X) : Set (GL (Fin 2) ℝ) :=
  {A : GL (Fin 2) ℝ | 0 < A.val.det ∧ ∃ f : X ≃ₜ X, IsAffineOneFormHomeomorph ωf f A}

/-- Membership characterization for `oneFormPosAffineDerivSet`. -/
theorem mem_oneFormPosAffineDerivSet_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : TauCeti.RiemannSurface.OneForm X) (A : GL (Fin 2) ℝ) :
    A ∈ oneFormPosAffineDerivSet ωf ↔
      0 < A.val.det ∧ ∃ f : X ≃ₜ X, IsAffineOneFormHomeomorph ωf f A :=
  Iff.rfl

/-- A matrix `A ∈ SL(2, ℝ)` belongs to `oneFormVeechSet ωf` iff its image `mapGL ℝ A` belongs to
`oneFormPosAffineDerivSet ωf`. -/
theorem mem_oneFormVeechSet_iff_mapGL_mem_oneFormPosAffineDerivSet
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : TauCeti.RiemannSurface.OneForm X) (A : SL(2, ℝ)) :
    A ∈ oneFormVeechSet ωf ↔
      Matrix.SpecialLinearGroup.mapGL ℝ A ∈ oneFormPosAffineDerivSet ωf := by
  constructor
  · intro hA
    refine ⟨?_, hA⟩
    change 0 < A.1.det
    rw [A.2]
    exact zero_lt_one
  · exact fun h ↦ h.2

/-- Piecewise-linear horizontal flat coordinate on step `n` of Hooper's `λ`-staircase `S_λ`,
mapping `[0, 1]` linearly onto `[0, r_+(λ)^{2n}]` and `[1, 2]` linearly onto
`[r_+(λ)^{2n}, r_+(λ)^{2n} + r_+(λ)^{2n-2}]`. -/
noncomputable def lambdaStaircaseStepX (lam : ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  let r := lambdaStaircaseRoot lam
  if x ≤ 1 then r ^ (2 * n) * x else r ^ (2 * n) + r ^ (2 * n - 2) * (x - 1)

/-- At `λ = 2`, `lambdaStaircaseStepX 2 n x = x` for every `n : ℤ` and `x : ℝ`. -/
@[simp] theorem lambdaStaircaseStepX_two (n : ℤ) (x : ℝ) :
    lambdaStaircaseStepX 2 n x = x := by
  dsimp [lambdaStaircaseStepX]
  rw [lambdaStaircaseRoot_two, one_zpow, one_zpow]
  split_ifs <;> ring

/-- Realization predicate for Hooper's `λ`-staircase `S_λ` (`λ ≥ 2`) on an
`AnalyticTranslationSurface`: `S.Carrier` is homeomorphic to `InfiniteStaircaseRegular` via a map
carrying each open step `(0, 2) × (0, 1)` into a flat chart with Euclidean coordinate
`lambdaStaircaseStepX lam n x + i · r_+(λ)^{2n - 1} y`. -/
def IsLambdaStaircaseSurface (lam : ℝ) (S : AnalyticTranslationSurface) : Prop :=
  ∃ e : InfiniteStaircaseRegular ≃ₜ S.Carrier,
    ∀ n : ℤ, ∃ φ : OpenPartialHomeomorph S.Carrier ℂ,
      isFlatChart S.form φ ∧
        ∀ (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
          e (infiniteStaircaseInteriorPt n hx hy) ∈ φ.source ∧
            φ (e (infiniteStaircaseInteriorPt n hx hy)) =
              (lambdaStaircaseStepX lam n x : ℂ) +
                ((lambdaStaircaseRoot lam ^ (2 * n - 1) * y : ℝ) : ℂ) * Complex.I

/-- Characterization of `IsLambdaStaircaseSurface`. -/
theorem isLambdaStaircaseSurface_iff (lam : ℝ) (S : AnalyticTranslationSurface) :
    IsLambdaStaircaseSurface lam S ↔
      ∃ e : InfiniteStaircaseRegular ≃ₜ S.Carrier,
        ∀ n : ℤ, ∃ φ : OpenPartialHomeomorph S.Carrier ℂ, isFlatChart S.form φ ∧
          ∀ (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
            e (infiniteStaircaseInteriorPt n hx hy) ∈ φ.source ∧
              φ (e (infiniteStaircaseInteriorPt n hx hy)) =
                (lambdaStaircaseStepX lam n x : ℂ) +
                  ((lambdaStaircaseRoot lam ^ (2 * n - 1) * y : ℝ) : ℂ) * Complex.I := by
  rfl

/-- At `λ = 2`, `IsLambdaStaircaseSurface 2 S` is equivalent to `IsInfiniteStaircaseSurface S`. -/
theorem isLambdaStaircaseSurface_two_iff (S : AnalyticTranslationSurface) :
    IsLambdaStaircaseSurface 2 S ↔ IsInfiniteStaircaseSurface S := by
  simp [IsLambdaStaircaseSurface, IsInfiniteStaircaseSurface]

/-- Scaled quarter-turn generator `R_λ = r_+(λ) · J = [[0, r_+(λ)], [-r_+(λ), 0]] ∈ GL⁺(2, ℝ)`
for `λ ≥ 2`. -/
noncomputable def hooperStaircaseRotGL (lam : ℝ) (hlam : 2 ≤ lam) : GL (Fin 2) ℝ :=
  scalarGL2 (lambdaStaircaseRoot lam) (zero_lt_one.trans_le (one_le_lambdaStaircaseRoot hlam)).ne' *
    Matrix.SpecialLinearGroup.mapGL ℝ
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ)

/-- Orientation-preserving affine derivative group
`⟨[[1, λ], [0, 1]], -I_2, r_+(λ) J⟩ ≤ GL(2, ℝ)` of Hooper's `λ`-staircase `S_λ` (`λ ≥ 2`). -/
noncomputable def hooperStaircaseAffineGroup (lam : ℝ) (hlam : 2 ≤ lam) :
    Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.closure
    ({Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam),
      Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ)),
      hooperStaircaseRotGL lam hlam} : Set (GL (Fin 2) ℝ))

/-- The horizontal parabolic shear `mapGL ℝ (parabolicHoriz lam)` lies in
`hooperStaircaseAffineGroup lam hlam`. -/
@[simp] theorem mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup
    {lam : ℝ} (hlam : 2 ≤ lam) :
    Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam) ∈
      hooperStaircaseAffineGroup lam hlam :=
  Subgroup.subset_closure (by simp)

private lemma hooperStaircaseRotGL_val (lam : ℝ) (hlam : 2 ≤ lam) :
    (hooperStaircaseRotGL lam hlam).val =
      Matrix.of ![![0, lambdaStaircaseRoot lam], ![-lambdaStaircaseRoot lam, 0]] := by
  have hJ : ((Matrix.SpecialLinearGroup.mapGL ℝ
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ)).val :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![-1, 0]] := by
    change ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ :
      Matrix (Fin 2) (Fin 2) ℝ)) = _
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [staircaseRotJ]
  change (scalarGL2 (lambdaStaircaseRoot lam) _).val *
    (Matrix.SpecialLinearGroup.mapGL ℝ
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ)).val = _
  rw [hJ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The vertical parabolic shear `mapGL ℝ (parabolicVert lam)` lies in
`hooperStaircaseAffineGroup lam hlam`, via `(R_λ H_λ R_λ⁻¹)⁻¹ = V_λ`. -/
@[simp] theorem mapGL_parabolicVert_mem_hooperStaircaseAffineGroup
    {lam : ℝ} (hlam : 2 ≤ lam) :
    Matrix.SpecialLinearGroup.mapGL ℝ (parabolicVert lam) ∈
      hooperStaircaseAffineGroup lam hlam := by
  let R := hooperStaircaseRotGL lam hlam
  let H := Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)
  let V := Matrix.SpecialLinearGroup.mapGL ℝ (parabolicVert lam)
  have hR : R ∈ hooperStaircaseAffineGroup lam hlam := Subgroup.subset_closure (by simp [R])
  have hH : H ∈ hooperStaircaseAffineGroup lam hlam :=
    mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup hlam
  have hr0 : lambdaStaircaseRoot lam ≠ 0 :=
    (zero_lt_one.trans_le (one_le_lambdaStaircaseRoot hlam)).ne'
  have hRval : R.val =
      Matrix.of ![![0, lambdaStaircaseRoot lam], ![-lambdaStaircaseRoot lam, 0]] :=
    hooperStaircaseRotGL_val lam hlam
  have hHval : H.val = Matrix.of ![![1, lam], ![0, 1]] := rfl
  have hVval : V.val = Matrix.of ![![1, 0], ![lam, 1]] := rfl
  have hconj : (R * H * R⁻¹)⁻¹ = V := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    have hRinv : (R⁻¹).val = Matrix.of ![![0, -(lambdaStaircaseRoot lam)⁻¹],
        ![(lambdaStaircaseRoot lam)⁻¹, 0]] := by
      have hmul : R.val * Matrix.of ![![0, -(lambdaStaircaseRoot lam)⁻¹],
          ![(lambdaStaircaseRoot lam)⁻¹, 0]] = 1 := by
        rw [hRval]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hr0]
      have hmul' : Matrix.of ![![0, -(lambdaStaircaseRoot lam)⁻¹],
          ![(lambdaStaircaseRoot lam)⁻¹, 0]] * R.val = 1 := by
        rw [hRval]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hr0]
      let Rinv : GL (Fin 2) ℝ := ⟨_, _, hmul', hmul⟩
      have hRinv_eq : R⁻¹ = Rinv := inv_eq_of_mul_eq_one_right (Units.ext hmul)
      rw [hRinv_eq]
    change R.val * H.val * (R⁻¹).val * V.val = 1
    rw [hRval, hHval, hRinv, hVval]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr0]
    field_simp [hr0]; ring
  change V ∈ hooperStaircaseAffineGroup lam hlam
  rw [← hconj]
  exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hR hH)
    (Subgroup.inv_mem _ hR))

/-- Every element of `rosenGroup lam` maps via `mapGL ℝ` into
`hooperStaircaseAffineGroup lam hlam`. -/
theorem mapGL_mem_hooperStaircaseAffineGroup_of_mem_rosenGroup
    {lam : ℝ} (hlam : 2 ≤ lam) {A : SL(2, ℝ)} (hA : A ∈ rosenGroup lam) :
    Matrix.SpecialLinearGroup.mapGL ℝ A ∈ hooperStaircaseAffineGroup lam hlam := by
  have hle : rosenGroup lam ≤
      (hooperStaircaseAffineGroup lam hlam).comap (Matrix.SpecialLinearGroup.mapGL ℝ) := by
    rw [rosenGroup_eq_closure, Subgroup.closure_le]
    rintro B (rfl | rfl)
    · exact mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup hlam
    · exact mapGL_parabolicVert_mem_hooperStaircaseAffineGroup hlam
  exact hle hA

/-- The homothety `r_+(λ)² · I_2` lies in `hooperStaircaseAffineGroup lam hlam`, realized as
`(-I_2) · R_λ²`. -/
theorem scalarGL2_sq_mem_hooperStaircaseAffineGroup
    {lam : ℝ} (hlam : 2 ≤ lam) (hr2 : lambdaStaircaseRoot lam ^ 2 ≠ 0) :
    scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2 ∈ hooperStaircaseAffineGroup lam hlam := by
  let R := hooperStaircaseRotGL lam hlam
  let M := Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ))
  have hR : R ∈ hooperStaircaseAffineGroup lam hlam := Subgroup.subset_closure (by simp [R])
  have hM : M ∈ hooperStaircaseAffineGroup lam hlam := Subgroup.subset_closure (by simp [M])
  have heq : M * (R * R) = scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2 := by
    apply Units.ext
    change M.val * (R.val * R.val) = (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2).val
    rw [hooperStaircaseRotGL_val]
    have hMval : M.val = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [hMval]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two, sq]
  exact heq ▸ Subgroup.mul_mem _ hM (Subgroup.mul_mem _ hR hR)

/-- At `λ = 2`, `hooperStaircaseAffineGroup 2 le_rfl` coincides with the image of
`staircaseThetaSubgroup` under `SL(2, ℤ) → SL(2, ℝ) → GL(2, ℝ)`. -/
theorem hooperStaircaseAffineGroup_two_eq (A : GL (Fin 2) ℝ) :
    A ∈ hooperStaircaseAffineGroup 2 le_rfl ↔
      ∃ B ∈ staircaseThetaSubgroup,
        Matrix.SpecialLinearGroup.mapGL ℝ
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) B) = A := by
  let f : SL(2, ℤ) →* GL (Fin 2) ℝ :=
    (Matrix.SpecialLinearGroup.mapGL ℝ).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))
  have hH : Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz 2) = f staircaseShearH := by
    apply Units.ext
    change (parabolicHoriz 2 : Matrix (Fin 2) (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseShearH : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicHoriz, staircaseShearH]
  have hR : hooperStaircaseRotGL 2 le_rfl = f staircaseRotJ := by
    apply Units.ext
    change (hooperStaircaseRotGL 2 le_rfl).val =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hooperStaircaseRotGL_val, lambdaStaircaseRoot_two,
      Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [staircaseRotJ]
  have hM : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ)) = f (-1 : SL(2, ℤ)) := by
    apply Units.ext
    change ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsub : hooperStaircaseAffineGroup 2 le_rfl = staircaseThetaSubgroup.map f := by
    refine le_antisymm ?_ ?_
    · rw [hooperStaircaseAffineGroup, Subgroup.closure_le]
      rintro X (rfl | rfl | rfl)
      · exact ⟨staircaseShearH, gamma2Subgroup_le_staircaseThetaSubgroup
          staircaseShearH_mem_gamma2Subgroup, hH.symm⟩
      · exact ⟨-1, gamma2Subgroup_le_staircaseThetaSubgroup neg_one_mem_gamma2Subgroup, hM.symm⟩
      · exact ⟨staircaseRotJ, staircaseRotJ_mem_staircaseThetaSubgroup, hR.symm⟩
    · rw [Subgroup.map_le_iff_le_comap, staircaseThetaSubgroup_eq_closure, Subgroup.closure_le]
      rintro B (rfl | rfl)
      · change f staircaseShearH ∈ hooperStaircaseAffineGroup 2 le_rfl
        rw [← hH]; exact Subgroup.subset_closure (by simp)
      · change f staircaseRotJ ∈ hooperStaircaseAffineGroup 2 le_rfl
        rw [← hR]; exact Subgroup.subset_closure (by simp)
  rw [hsub]
  exact Subgroup.mem_map

example :
    lambdaStaircaseRoot 0 = 0 ∧ ¬ (1 ≤ lambdaStaircaseRoot 0) ∧
      lambdaStaircaseRoot 0 ^ 2 ≠ 0 * lambdaStaircaseRoot 0 - 1 ∧
      ∀ lam : ℝ, 2 ≤ lam → ¬ IsLambdaStaircaseSurface lam complexPlaneTranslationSurface := by
  have h0_root : lambdaStaircaseRoot 0 = 0 := by
    dsimp [lambdaStaircaseRoot]
    rw [show (0 : ℝ) ^ 2 - 4 = -4 by norm_num, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num
  refine ⟨h0_root, by rw [h0_root]; norm_num, by rw [h0_root]; norm_num,
    fun lam hlam ⟨e, hstep⟩ ↦ ?_⟩
  obtain ⟨φ, hφ, h0⟩ := hstep 0
  have hr1 : 1 ≤ lambdaStaircaseRoot lam := one_le_lambdaStaircaseRoot hlam
  have hrpos : 0 < lambdaStaircaseRoot lam := zero_lt_one.trans_le hr1
  have hy0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let f : Set.Icc (0 : ℝ) 2 → InfiniteStaircaseRegular := fun x ↦
    ⟨infiniteStaircaseMk (0, x, ⟨1 / 2, Set.Ioo_subset_Icc_self hy0⟩), ⟨trivial,
      not_mem_infiniteVertices_of_not_vertex fun ⟨_, hy⟩ ↦ by norm_num at hy⟩⟩
  have hf_cont : Continuous f := (continuous_quotient_mk'.comp (by fun_prop)).subtype_mk _
  let p0 : ℂ := e (infiniteStaircaseInteriorPt 0 (x := 1 / 2) (by norm_num) hy0)
  have hstepX_cont : Continuous (lambdaStaircaseStepX lam 0) := by
    have hpw : lambdaStaircaseStepX lam 0 =
        fun x ↦ if x ≤ 1 then x else 1 + lambdaStaircaseRoot lam ^ (-2 : ℤ) * (x - 1) := by
      ext x; simp [lambdaStaircaseStepX]
    rw [hpw]
    exact Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const
      (fun x hx ↦ by simp [hx])
  have he_eq : ∀ x : Set.Icc (0 : ℝ) 2, x.1 ∈ Set.Ioo (0 : ℝ) 2 →
      e (f x) = p0 + ((lambdaStaircaseStepX lam 0 x.1 - 1 / 2 : ℝ) : ℂ) := by
    rintro ⟨x, _⟩ hx
    obtain ⟨hp0_m, hp0_v⟩ := h0 (1 / 2) (1 / 2) (by norm_num) hy0
    have hstep_half : lambdaStaircaseStepX lam 0 (1 / 2) = 1 / 2 := by
      dsimp [lambdaStaircaseStepX]; norm_num
    have hstep_pos : 0 < lambdaStaircaseStepX lam 0 x := by
      dsimp [lambdaStaircaseStepX]; split_ifs with hle
      · simpa using hx.1
      · have hgt : 1 < x := lt_of_not_ge hle
        have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
        have : 0 < (1 : ℝ) + lambdaStaircaseRoot lam ^ (-2 : ℤ) * (x - 1) := by nlinarith
        simpa using this
    have hstep_lt : lambdaStaircaseStepX lam 0 x < 1 + lambdaStaircaseRoot lam ^ (-2 : ℤ) := by
      dsimp [lambdaStaircaseStepX]; split_ifs with hle
      · have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
        simpa using (by linarith : x < 1 + lambdaStaircaseRoot lam ^ (-2 : ℤ))
      · have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
        have : (1 : ℝ) + lambdaStaircaseRoot lam ^ (-2 : ℤ) * (x - 1) <
            1 + lambdaStaircaseRoot lam ^ (-2 : ℤ) := by nlinarith [hx.2]
        simpa using this
    have hseg : segment ℝ (φ p0)
        (φ p0 + ((lambdaStaircaseStepX lam 0 x - 1 / 2 : ℝ) : ℂ) *
          Complex.exp ((0 : ℝ) * Complex.I)) ⊆ φ.target := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      let w : ℝ := a * (1 / 2) + b * lambdaStaircaseStepX lam 0 x
      have hw0 : 0 < w := by
        dsimp [w]; rcases eq_or_lt_of_le hb with rfl | _ <;> nlinarith
      have hw1 : w < 1 + lambdaStaircaseRoot lam ^ (-2 : ℤ) := by
        dsimp [w]; have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
        rcases eq_or_lt_of_le hb with rfl | _ <;> nlinarith
      have hex_u : ∃ u ∈ Set.Ioo (0 : ℝ) 2, lambdaStaircaseStepX lam 0 u = w := by
        by_cases hle : w ≤ 1
        · refine ⟨w, ⟨hw0, by linarith⟩, ?_⟩
          dsimp [lambdaStaircaseStepX]; simp [hle]
        · have hgt : 1 < w := lt_of_not_ge hle
          have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
          let u := 1 + (w - 1) / lambdaStaircaseRoot lam ^ (-2 : ℤ)
          have hu1 : 1 < u := by dsimp [u]; linarith [div_pos (by linarith : 0 < w - 1) hpow]
          have hu2 : u < 2 := by
            dsimp [u]
            have hdiv : (w - 1) / lambdaStaircaseRoot lam ^ (-2 : ℤ) < 1 :=
              (div_lt_one hpow).mpr (by linarith)
            linarith
          refine ⟨u, ⟨by linarith, hu2⟩, ?_⟩
          dsimp [lambdaStaircaseStepX]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hu1 (not_lt.mpr h)]
          simp only [zpow_zero, u, add_sub_cancel_left]
          rw [mul_div_cancel₀ _ hpow.ne']; ring
      obtain ⟨u, hu, hu_eq⟩ := hex_u
      obtain ⟨hmem, hval⟩ := h0 u (1 / 2) hu hy0
      convert φ.map_source hmem
      rw [hval, hp0_v, hstep_half, hu_eq]
      apply Complex.ext <;> simp [w, Complex.real_smul]
      · nlinarith
      · linear_combination (lambdaStaircaseRoot lam)⁻¹ * (1 / 2) * hab
    have hfl := ((IsDirectionalTranslationFlow_def _ _ _).mp
      (isDirectionalTranslationFlow_complexPlane 0)).2.2.2 φ hφ p0 hp0_m
        (lambdaStaircaseStepX lam 0 x - 1 / 2) hseg
    have hvals : φ (p0 + ((lambdaStaircaseStepX lam 0 x - 1 / 2 : ℝ) : ℂ) *
        Complex.exp ((0 : ℝ) * Complex.I)) =
        φ (e (infiniteStaircaseInteriorPt 0 hx hy0)) := by
      rw [hfl.2, hp0_v, hstep_half, (h0 x (1 / 2) hx hy0).2]; simp; ring
    change e (infiniteStaircaseInteriorPt 0 hx hy0) = _
    simpa using (φ.injOn hfl.1 (h0 x (1 / 2) hx hy0).1 hvals).symm
  have hdense : Dense (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 2) :=
    Topology.IsInducing.subtypeVal.dense_iff.mpr fun x ↦ by
      rw [Set.image_preimage_eq_iff.mpr (by simpa using Set.Ioo_subset_Icc_self),
        closure_Ioo (by norm_num)]; exact x.2
  have hcont_rhs : Continuous fun x : Set.Icc (0 : ℝ) 2 ↦
      p0 + ((lambdaStaircaseStepX lam 0 x.1 - 1 / 2 : ℝ) : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.comp
      ((hstepX_cont.comp continuous_subtype_val).sub continuous_const))
  have hall := (e.continuous.comp hf_cont).ext_on hdense hcont_rhs he_eq
  have hcon := (congrFun hall ⟨0, by norm_num, by norm_num⟩).symm.trans ((congrArg e (Subtype.ext
    (infiniteStaircaseMk_eq_of_rel (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) : f ⟨0, by norm_num,
    by norm_num⟩ = f ⟨2, by norm_num, by norm_num⟩)).trans (congrFun hall ⟨2, by norm_num,
    by norm_num⟩))
  have h0x : lambdaStaircaseStepX lam 0 0 = 0 := by dsimp [lambdaStaircaseStepX]; norm_num
  have h2x : lambdaStaircaseStepX lam 0 2 = 1 + lambdaStaircaseRoot lam ^ (-2 : ℤ) := by
    dsimp [lambdaStaircaseStepX]; norm_num
  rw [h0x, h2x] at hcon
  have hre := congrArg Complex.re hcon
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have hpow : 0 < lambdaStaircaseRoot lam ^ (-2 : ℤ) := zpow_pos hrpos _
  linarith

/-! ### 5. Wind-Tree Reduced Parity Locus and Panov Homology Shears -/

private def windTreeLiteralCoprimeEvenSet : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | let (p, q, r, s) := x
    Nat.Coprime p q ∧ Nat.Coprime r s ∧ 0 < p ∧ p < q ∧ 0 < r ∧ r < s ∧
      Odd p ∧ Odd q ∧ Even r ∧ Even s}

/-- Reduced-fraction Hubert–Lelièvre–Troubetzkoy parity locus in `(ℚ ∩ (0, 1))²`. -/
def windTreeReducedParityLocus : Set (ℚ × ℚ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
    ((Odd q.1.num.natAbs ∧ Odd q.1.den ∧ Odd (q.2.num.natAbs + q.2.den)) ∨
      (Odd q.2.num.natAbs ∧ Odd q.2.den ∧ Odd (q.1.num.natAbs + q.1.den)))}

/-- Membership characterization for `windTreeReducedParityLocus`. -/
theorem mem_windTreeReducedParityLocus_iff (q : ℚ × ℚ) :
    q ∈ windTreeReducedParityLocus ↔
      0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
        ((Odd q.1.num.natAbs ∧ Odd q.1.den ∧ Odd (q.2.num.natAbs + q.2.den)) ∨
          (Odd q.2.num.natAbs ∧ Odd q.2.den ∧ Odd (q.1.num.natAbs + q.1.den))) :=
  Iff.rfl

/-- The reduced-fraction Hubert–Lelièvre–Troubetzkoy parity locus is nonempty, witnessed e.g. by
`(1/3, 1/2)`. -/
theorem windTreeReducedParityLocus_nonempty : windTreeReducedParityLocus.Nonempty :=
  ⟨((1 / 3 : ℚ), (1 / 2 : ℚ)), by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
    rw [show (1 / 3 : ℚ).num = 1 by norm_num, show (1 / 3 : ℚ).den = 3 by norm_num,
      show (1 / 2 : ℚ).num = 1 by norm_num, show (1 / 2 : ℚ).den = 2 by norm_num]
    decide⟩

example :
    windTreeLiteralCoprimeEvenSet = ∅ ∧
      (∀ b : ℚ, 0 < b → b < 1 →
        ∃ r s : ℕ, 0 < r ∧ r < s ∧ Even r ∧ Even s ∧ b = (r : ℚ) / (s : ℚ)) ∧
      ((1 / 3 : ℚ), (1 / 2 : ℚ)) ∈ windTreeReducedParityLocus := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by
    rw [show (1 / 3 : ℚ).num = 1 by norm_num, show (1 / 3 : ℚ).den = 3 by norm_num,
      show (1 / 2 : ℚ).num = 1 by norm_num, show (1 / 2 : ℚ).den = 2 by norm_num]; decide)⟩⟩
  · ext ⟨p, q, r, s⟩; simp only [windTreeLiteralCoprimeEvenSet, mem_empty_iff_false, iff_false]
    rintro ⟨-, hcop, -, -, -, -, -, -, ⟨kr, rfl⟩, ⟨ks, rfl⟩⟩
    have h2 : 2 ∣ Nat.gcd (kr + kr) (ks + ks) := Nat.dvd_gcd ⟨kr, by omega⟩ ⟨ks, by omega⟩
    rw [hcop.gcd_eq_one] at h2; omega
  · intro b hb0 hb1; have hp : 0 < b.num := Rat.num_pos.mpr hb0
    have hlt : b.num < (b.den : ℤ) := by simpa using (Rat.lt_iff _ _).mp hb1
    refine ⟨2 * b.num.natAbs, 2 * b.den, by omega, by omega,
      ⟨b.num.natAbs, by omega⟩, ⟨b.den, by omega⟩, ?_⟩
    have hc : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hp.le)
    push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0), hc, Rat.num_div_den]

/-- Homology shear `ρ(φ_h) = [[1, 1], [0, 1]] ∈ SL(2, ℝ)` on a square-torus slit Panov plane. -/
@[expose] def panovHomologyH : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Underlying matrix of `panovHomologyH`. -/
theorem panovHomologyH_coe :
    (panovHomologyH : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 1], ![0, 1]] :=
  rfl

/-- Vertical homology shear `ρ(φ_v) = [[1, 0], [1, 1]] ∈ SL(2, ℝ)`. -/
@[expose] def panovHomologyV : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![1, 1]], by simp [Matrix.det_fin_two]⟩

/-- Underlying matrix of `panovHomologyV`. -/
theorem panovHomologyV_coe :
    (panovHomologyV : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![1, 1]] :=
  rfl

/-- **Panov Homology Typology Identities**: elliptic order `4` of `H V⁻¹ H`, hyperbolic trace of
`H V`, and parabolicity of `H V⁻² H`. -/
theorem panovHomology_typology :
    let e := panovHomologyH * panovHomologyV⁻¹ * panovHomologyH
    let hyp := panovHomologyH * panovHomologyV
    let par := panovHomologyH * (panovHomologyV⁻¹ ^ 2) * panovHomologyH
    (e.1.IsElliptic ∧ e ^ 2 = -1 ∧ e ^ 4 = 1) ∧ hyp.1.IsHyperbolic ∧ par.1.IsParabolic := by
  let Vinv : SL(2, ℝ) := ⟨Matrix.of ![![1, 0], ![-1, 1]], by rw [Matrix.det_fin_two]; norm_num⟩
  have hVinv : panovHomologyV⁻¹ = Vinv := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [panovHomologyV, Vinv]
  intro e hyp par
  have he : e.1 = Matrix.of ![![0, 1], ![-1, 0]] := by
    change (panovHomologyH * panovHomologyV⁻¹ * panovHomologyH).1 = _; rw [hVinv]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [panovHomologyH, Vinv]
  have hhyp : hyp.1 = Matrix.of ![![2, 1], ![1, 1]] := by
    change (panovHomologyH * panovHomologyV).1 = _; simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [panovHomologyH, panovHomologyV]; norm_num
  have hpar : par.1 = Matrix.of ![![-1, 0], ![-2, -1]] := by
    change (panovHomologyH * (panovHomologyV⁻¹ ^ 2) * panovHomologyH).1 = _; rw [hVinv, sq]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [panovHomologyH, Vinv]; norm_num
  have he2 : e ^ 2 = -1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, he])
  refine ⟨⟨?_, he2, by rw [show e ^ 4 = (e ^ 2) ^ 2 by rw [← pow_mul], he2]; simp⟩, ?_, ?_⟩
  · rw [Matrix.isElliptic_iff_abs_trace_lt_two e.2, he]; simp [Matrix.trace, Fin.sum_univ_two]
  · rw [Matrix.isHyperbolic_iff_two_lt_abs_trace hyp.2, hhyp]; simp [Matrix.trace]; norm_num
  · refine ⟨fun ⟨c, hc⟩ ↦ ?_,
      by rw [Matrix.discr_fin_two, par.2, hpar]; simp [Matrix.trace]; norm_num⟩
    have h10 := congrFun (congrFun hc 1) 0; rw [hpar] at h10; simp [Matrix.scalar_apply] at h10

end PaperLib.Dynamics
