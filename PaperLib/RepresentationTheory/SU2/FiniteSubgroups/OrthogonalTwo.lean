module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.RealForm

import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Tautological Dihedral Representations and Finite Subgroups of $\mathrm{O}(2, \mathbb{R})$

This module constructs the canonical circle identification `Circle ≃* SO(2, ℝ)`, the
tautological real and complex two-dimensional representations `DihedralGroup.tautRealRep` and
`DihedralGroup.tautComplexRep` of `DihedralGroup n` (faithful for $n \ge 1$), and classifies
all finite subgroups of `Matrix.orthogonalGroup (Fin 2) ℝ` up to $\mathrm{SO}(2, \mathbb{R})$-
and $\mathrm{O}(2, \mathbb{R})$-conjugacy:

1. **Circle and $\mathrm{SO}(2, \mathbb{R})$**:
   `Matrix.circleToSO2 : Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ`, the subgroup
   inclusion `Matrix.so2Incl`, the standard reflection `Matrix.refl2`, cyclic subgroups
   `Matrix.so2CyclicSubgroup n`, and `Matrix.eq_range_toCircle_of_finite` classifying all
   finite subgroups of `Circle`.
2. **Tautological representation of `DihedralGroup n`**:
   `DihedralGroup.tautOrthogonalHom n : DihedralGroup n →* Matrix.orthogonalGroup (Fin 2) ℝ`
   (sending `r i ↦ R(2π i.val / n)` and `sr j ↦ !![1, 0; 0, -1] * R(2π j.val / n)`),
   `DihedralGroup.tautRealRep n : Representation ℝ (DihedralGroup n) (Fin 2 → ℝ)`,
   injectivity for $n \ge 1$, complexification
   `DihedralGroup.tautComplexRep n : FDRep ℂ (DihedralGroup n)`, real-form witness, dimension $2$,
   and character formulas.
3. **Classification of finite subgroups of $\mathrm{O}(2, \mathbb{R})$**:
   `Matrix.orthogonalGroupFinTwo_finite_subgroup_classification`: every finite subgroup
   $K \le \mathrm{O}(2, \mathbb{R})$ either lies in $\mathrm{SO}(2, \mathbb{R})$ and equals
   `Matrix.so2CyclicSubgroup (Nat.card K)`, or is $\mathrm{SO}(2, \mathbb{R})$-conjugate to the
   image of `DihedralGroup.tautOrthogonalHom n` with $n = |K| / 2 \ge 1$ and
   $K \simeq^* \mathrm{Dih}_n$ (where $\neg \mathrm{Comm}(K) \implies n \ge 3$).

## Main declarations

* `Matrix.circleToSO2`, `Matrix.so2Incl`, `Matrix.refl2`, `Matrix.so2CyclicSubgroup`,
  `Matrix.eq_range_toCircle_of_finite`.
* `DihedralGroup.tautOrthogonalHom`, `DihedralGroup.tautRealRep`,
  `DihedralGroup.tautRealRep_mem_orthogonalGroup`, `DihedralGroup.tautRealRep_injective`,
  `DihedralGroup.tautComplexRep`, `DihedralGroup.finrank_tautComplexRep`,
  `DihedralGroup.isRealForm_tautComplexRep`, `DihedralGroup.character_tautComplexRep_r`,
  `DihedralGroup.character_tautComplexRep_sr`.
* `Matrix.orthogonalGroupFinTwo_finite_subgroup_classification`.
-/

public section

open scoped Real TensorProduct

namespace Matrix

/-! ### 1. Circle Identification and Finite Subgroups of `Circle` and `SO(2, ℝ)` -/

section SO2

/-- Canonical isomorphism `Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ` sending `z` to
`!![z.re, -z.im; z.im, z.re]`. -/
noncomputable def circleToSO2 : Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨Matrix.of ![![(z : ℂ).re, -(z : ℂ).im], ![(z : ℂ).im, (z : ℂ).re]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, ?_, ?_⟩
    · simp
    · simpa [sq, Complex.normSq_apply] using Circle.normSq_coe z⟩
  invFun A := ⟨⟨A.1 0 0, A.1 1 0⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have hA := (Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2)
    have hsq : A.1 0 0 ^ 2 + A.1 1 0 ^ 2 = 1 := by
      have := hA.2.2; rw [hA.2.1, neg_sq] at this; exact this
    linarith [sq (A.1 0 0), sq (A.1 1 0)])⟩
  left_inv z := Subtype.ext (Complex.ext rfl rfl)
  right_inv A := by
    apply Subtype.ext
    have hA := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hA.2.1.symm
    · rfl
    · exact hA.1
  map_mul' z w := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem coe_circleToSO2 (z : Circle) :
    (circleToSO2 z : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![(z : ℂ).re, -(z : ℂ).im], ![(z : ℂ).im, (z : ℂ).re]] := (rfl)

/-- Evaluation of `circleToSO2` on `Circle.exp θ` as a `2 × 2` rotation matrix. -/
theorem coe_circleToSO2_exp (θ : ℝ) :
    (circleToSO2 (Circle.exp θ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  simp [coe_circleToSO2]

/-- Inclusion `Matrix.specialOrthogonalGroup (Fin 2) ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def so2Incl : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun A := ⟨A.1, A.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem coe_so2Incl (A : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (so2Incl A : Matrix (Fin 2) (Fin 2) ℝ) = A.1 := (rfl)

theorem so2Incl_injective : Function.Injective so2Incl := fun _ _ h ↦
  Subtype.ext (congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
    (M : Matrix (Fin 2) (Fin 2) ℝ)) h)

theorem mem_range_so2Incl_iff {A : Matrix.orthogonalGroup (Fin 2) ℝ} :
    A ∈ so2Incl.range ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  ⟨fun ⟨B, hB⟩ ↦ hB ▸ B.2.2, fun hdet ↦ ⟨⟨A.1, A.2, hdet⟩, Subtype.ext rfl⟩⟩

/-- Standard reflection `!![1, 0; 0, -1]` in `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def refl2 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, 0], ![0, -1]], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

@[simp] theorem coe_refl2 : (refl2 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, -1]] :=
  (rfl)

@[simp] theorem refl2_sq : refl2 ^ 2 = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem refl2_mul_self : refl2 * refl2 = 1 := by rw [← sq, refl2_sq]

@[simp] theorem refl2_inv : refl2⁻¹ = refl2 := inv_eq_of_mul_eq_one_right refl2_mul_self

theorem det_refl2 : (refl2 : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [Matrix.det_fin_two]

theorem refl2_mul_so2Incl (z : Circle) :
    refl2 * so2Incl (circleToSO2 z) = so2Incl (circleToSO2 z⁻¹) * refl2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem so2Incl_mul_refl2 (z : Circle) :
    so2Incl (circleToSO2 z) * refl2 = refl2 * so2Incl (circleToSO2 z⁻¹) := by
  rw [refl2_mul_so2Incl, inv_inv]

/-- Every finite subgroup of `Circle` of order `n` equals
`(ZMod.toCircle (N := n)).toMonoidHom.range`. -/
theorem eq_range_toCircle_of_finite (C : Subgroup Circle) [Finite C] {n : ℕ} [NeZero n]
    (hn : Nat.card C = n) :
    C = (ZMod.toCircle (N := n)).toMonoidHom.range := by
  have : Fintype C := Fintype.ofFinite C
  have hle : C ≤ (ZMod.toCircle (N := n)).toMonoidHom.range := by
    intro z hz
    have hpow : z ^ n = 1 := by
      have hp := congrArg (Subtype.val : C → Circle) (pow_card_eq_one (x := (⟨z, hz⟩ : C)))
      rw [← hn, Nat.card_eq_fintype_card]
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hp
    obtain ⟨j, hj⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one hpow
    exact ⟨Multiplicative.ofAdd j, hj⟩
  have hinj : Function.Injective (ZMod.toCircle (N := n)).toMonoidHom := fun _ _ h ↦
    Multiplicative.toAdd.injective (ZMod.injective_toCircle h)
  have hfin_r : Finite (ZMod.toCircle (N := n)).toMonoidHom.range :=
    Finite.of_equiv _ (MonoidHom.ofInjective hinj).toEquiv
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).symm.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hn]

private noncomputable def so2CyclicHom (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) →* Matrix.orthogonalGroup (Fin 2) ℝ :=
  so2Incl.comp (circleToSO2.toMonoidHom.comp (ZMod.toCircle (N := n)).toMonoidHom)

/-- **Canonical cyclic subgroup of `O(2, ℝ)`** of order `n`, lying inside `SO(2, ℝ)`. -/
noncomputable def so2CyclicSubgroup (n : ℕ) [NeZero n] :
    Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  (so2CyclicHom n).range

theorem so2CyclicSubgroup_def (n : ℕ) [NeZero n] :
    so2CyclicSubgroup n =
      (so2Incl.comp (circleToSO2.toMonoidHom.comp (ZMod.toCircle (N := n)).toMonoidHom)).range :=
  (rfl)

theorem so2CyclicSubgroup_le_range_so2Incl (n : ℕ) [NeZero n] :
    so2CyclicSubgroup n ≤ so2Incl.range := by
  rw [so2CyclicSubgroup_def]
  rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩

/-- Canonical isomorphism `so2CyclicSubgroup n ≃* Multiplicative (ZMod n)`. -/
noncomputable def so2CyclicSubgroupEquiv (n : ℕ) [NeZero n] :
    so2CyclicSubgroup n ≃* Multiplicative (ZMod n) :=
  let _ : Function.Injective (so2CyclicHom n) := fun _ _ h ↦ Multiplicative.toAdd.injective
    (ZMod.injective_toCircle (circleToSO2.injective (so2Incl_injective h)))
  (MonoidHom.ofInjective (f := so2CyclicHom n) ‹_›).symm

@[simp] theorem natCard_so2CyclicSubgroup (n : ℕ) [NeZero n] :
    Nat.card (so2CyclicSubgroup n) = n := by
  rw [Nat.card_congr (so2CyclicSubgroupEquiv n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

end SO2

end Matrix

/-! ### 2. Tautological Real and Complex Representations of `DihedralGroup n` -/

namespace DihedralGroup

open Matrix

/-- The tautological `O(2, ℝ)` homomorphism of `DihedralGroup n`, sending `r i` to the planar
rotation `R(2π i.val / n)` and `sr j` to `!![1, 0; 0, -1] * R(2π j.val / n)`. For `n ≥ 1`, this
embedding is faithful; at the degenerate `n = 0`, `x / 0 = 0` reduces it to reflection parity. -/
noncomputable def tautOrthogonalHom (n : ℕ) :
    DihedralGroup n →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun
    | .r i => so2Incl (circleToSO2 (Circle.exp (2 * π * (i.val : ℝ) / n)))
    | .sr j => refl2 * so2Incl (circleToSO2 (Circle.exp (2 * π * (j.val : ℝ) / n)))
  map_one' := by
    change so2Incl (circleToSO2 (Circle.exp (2 * π * ((0 : ZMod n).val : ℝ) / n))) = 1
    simp
  map_mul' := by
    by_cases hn : n = 0
    · subst hn
      rintro (i | i) (j | j) <;> simp [refl2_mul_self]
    · have : NeZero n := ⟨hn⟩
      have hce (k : ZMod n) : Circle.exp (2 * π * (k.val : ℝ) / n) = ZMod.toCircle k := by
        rw [ZMod.toCircle_eq_circleExp]; congr 1; ring
      rintro (i | i) (j | j) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, hce]
      · simp [AddChar.map_add_eq_mul]
      · rw [AddChar.map_sub_eq_div, div_eq_inv_mul, map_mul, map_mul, ← mul_assoc,
          refl2_mul_so2Incl, inv_inv, mul_assoc]
      · simp [mul_assoc, AddChar.map_add_eq_mul]
      · rw [AddChar.map_sub_eq_div, div_eq_inv_mul, map_mul, map_mul, mul_assoc refl2,
          ← mul_assoc (so2Incl _), so2Incl_mul_refl2]
        simp only [← mul_assoc, refl2_mul_self, one_mul, ← map_mul]

@[simp] theorem tautOrthogonalHom_r (n : ℕ) (i : ZMod n) :
    tautOrthogonalHom n (.r i) =
      so2Incl (circleToSO2 (Circle.exp (2 * π * (i.val : ℝ) / n))) := (rfl)

@[simp] theorem tautOrthogonalHom_sr (n : ℕ) (j : ZMod n) :
    tautOrthogonalHom n (.sr j) =
      refl2 * so2Incl (circleToSO2 (Circle.exp (2 * π * (j.val : ℝ) / n))) := (rfl)

theorem tautOrthogonalHom_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (tautOrthogonalHom n) := by
  have : NeZero n := ⟨by omega⟩
  rw [injective_iff_map_eq_one]
  rintro (i | j) hg
  · have hce : Circle.exp (2 * π * (i.val : ℝ) / n) = ZMod.toCircle i := by
      rw [ZMod.toCircle_eq_circleExp]; congr 1; ring
    rw [tautOrthogonalHom_r, hce] at hg
    have h1 : ZMod.toCircle i = 1 :=
      circleToSO2.injective (so2Incl_injective (by simpa using hg))
    have hi : i = 0 := ZMod.injective_toCircle (h1.trans (AddChar.map_zero_eq_one _).symm)
    rw [hi, r_zero]
  · rw [tautOrthogonalHom_sr] at hg
    have hdet := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ).det) hg
    have hdet_c : (so2Incl (circleToSO2 (Circle.exp (2 * π * (j.val : ℝ) / n))) :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := (circleToSO2 _).2.2
    simp only [Submonoid.coe_mul, Matrix.det_mul, det_refl2, hdet_c, mul_one,
      OneMemClass.coe_one, Matrix.det_one] at hdet
    norm_num at hdet

private def orthogonalToEndHom :
    Matrix.orthogonalGroup (Fin 2) ℝ →* ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) where
  toFun M := Matrix.toLin' M.1
  map_one' := Matrix.toLin'_one
  map_mul' A B := Matrix.toLin'_mul A.1 B.1

/-- **Tautological $2$-dimensional real representation** of `DihedralGroup n` on `Fin 2 → ℝ`. -/
noncomputable def tautRealRep (n : ℕ) : Representation ℝ (DihedralGroup n) (Fin 2 → ℝ) :=
  orthogonalToEndHom.comp (tautOrthogonalHom n)

theorem tautRealRep_apply (n : ℕ) (g : DihedralGroup n) :
    tautRealRep n g = Matrix.toLin' (tautOrthogonalHom n g : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

theorem tautRealRep_mem_orthogonalGroup (n : ℕ) (g : DihedralGroup n) :
    Matrix.toLin'.symm (tautRealRep n g) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [tautRealRep_apply, LinearEquiv.symm_apply_apply]
  exact (tautOrthogonalHom n g).2

theorem tautRealRep_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (tautRealRep n) :=
  Matrix.toLin'.injective.comp (Subtype.val_injective.comp (tautOrthogonalHom_injective hn))

/-- **Tautological $2$-dimensional complex representation** of `DihedralGroup n` in
`FDRep ℂ (DihedralGroup n)`, obtained by base change from `DihedralGroup.tautRealRep n`. -/
noncomputable def tautComplexRep (n : ℕ) : FDRep ℂ (DihedralGroup n) :=
  FDRep.of (Representation.baseChange ℂ (tautRealRep n))

theorem tautComplexRep_def (n : ℕ) :
    tautComplexRep n = FDRep.of (Representation.baseChange ℂ (tautRealRep n)) := (rfl)

@[simp] theorem finrank_tautComplexRep (n : ℕ) : Module.finrank ℂ (tautComplexRep n) = 2 := by
  change Module.finrank ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) = 2
  rw [Module.finrank_baseChange, Module.finrank_fin_fun]

theorem isRealForm_tautComplexRep (n : ℕ) :
    Representation.IsRealForm (tautComplexRep n).ρ (tautRealRep n) :=
  Representation.isRealForm_iff_nonempty_equiv.mpr ⟨Representation.Equiv.refl _⟩

@[simp] theorem character_tautRealRep_r (n : ℕ) (i : ZMod n) :
    (tautRealRep n).character (.r i) = 2 * Real.cos (2 * π * (i.val : ℝ) / n) := by
  rw [Representation.character, tautRealRep_apply, Matrix.trace_toLin'_eq, tautOrthogonalHom_r,
    coe_so2Incl, coe_circleToSO2_exp, Matrix.trace_fin_two]
  simp; ring

@[simp] theorem character_tautRealRep_sr (n : ℕ) (j : ZMod n) :
    (tautRealRep n).character (.sr j) = 0 := by
  rw [Representation.character, tautRealRep_apply, Matrix.trace_toLin'_eq, tautOrthogonalHom_sr,
    Submonoid.coe_mul, coe_refl2, coe_so2Incl, coe_circleToSO2_exp, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem character_tautComplexRep_r (n : ℕ) (i : ZMod n) :
    (tautComplexRep n).character (.r i) = (2 * Real.cos (2 * π * (i.val : ℝ) / n) : ℂ) := by
  change (Representation.baseChange ℂ (tautRealRep n)).character (.r i) = _
  rw [Representation.character_baseChange, character_tautRealRep_r, Complex.coe_algebraMap]
  push_cast; rfl

@[simp] theorem character_tautComplexRep_sr (n : ℕ) (j : ZMod n) :
    (tautComplexRep n).character (.sr j) = 0 := by
  change (Representation.baseChange ℂ (tautRealRep n)).character (.sr j) = 0
  rw [Representation.character_baseChange, character_tautRealRep_sr, map_zero]

end DihedralGroup

/-! ### 3. Classification of Finite Subgroups of `O(2, ℝ)` -/

namespace Matrix

theorem eq_so2CyclicSubgroup_of_le_so2Incl
    (K : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)) [Finite K]
    (hK : K ≤ so2Incl.range) {n : ℕ} [NeZero n] (hn : Nat.card K = n) :
    K = so2CyclicSubgroup n := by
  let C : Subgroup Circle := K.comap (so2Incl.comp circleToSO2.toMonoidHom)
  have hKC : K = C.map (so2Incl.comp circleToSO2.toMonoidHom) := by
    rw [Subgroup.map_comap_eq_self]
    intro A hA
    obtain ⟨B, rfl⟩ := hK hA
    exact ⟨circleToSO2.symm B, by simp⟩
  have hfinC : Finite C := by
    let e : C ≃* K :=
      (Subgroup.equivMapOfInjective C (so2Incl.comp circleToSO2.toMonoidHom)
        (so2Incl_injective.comp circleToSO2.injective)).trans (MulEquiv.subgroupCongr hKC.symm)
    exact Finite.of_equiv _ e.symm.toEquiv
  have hcardC : Nat.card C = n := by
    let e : C ≃* K :=
      (Subgroup.equivMapOfInjective C (so2Incl.comp circleToSO2.toMonoidHom)
        (so2Incl_injective.comp circleToSO2.injective)).trans (MulEquiv.subgroupCongr hKC.symm)
    rw [Nat.card_congr e.toEquiv, hn]
  have hC := eq_range_toCircle_of_finite C hcardC
  rw [hKC, hC, so2CyclicSubgroup_def]
  ext A
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨ZMod.toCircle (Multiplicative.toAdd x), ⟨x, rfl⟩, rfl⟩

/-- **Classification of finite subgroups of `O(2, ℝ)`**: every finite subgroup
`K ≤ Matrix.orthogonalGroup (Fin 2) ℝ` either lies in `SO(2, ℝ)` (and equals
`so2CyclicSubgroup n` for `n = Nat.card K`), or is `SO(2, ℝ)`-conjugate to the image of
`DihedralGroup.tautOrthogonalHom n` for `n = Nat.card K / 2 ≥ 1` (with `K ≃* DihedralGroup n`,
and `3 ≤ n` whenever `K` is nonabelian). -/
theorem orthogonalGroupFinTwo_finite_subgroup_classification
    (K : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)) [Finite K] :
    (K ≤ so2Incl.range ∧ ∃ (n : ℕ) (_ : NeZero n), n = Nat.card K ∧ K = so2CyclicSubgroup n) ∨
    (¬ K ≤ so2Incl.range ∧ ∃ (n : ℕ) (_ : NeZero n), Nat.card K = 2 * n ∧
      (∃ u : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        K.map (MulAut.conj (so2Incl u)).toMonoidHom =
          (DihedralGroup.tautOrthogonalHom n).range) ∧
      Nonempty (K ≃* DihedralGroup n) ∧
      (¬ IsMulCommutative K → 3 ≤ n)) := by
  by_cases hK : K ≤ so2Incl.range
  · left
    have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
    exact ⟨hK, Nat.card K, this, rfl, eq_so2CyclicSubgroup_of_le_so2Incl K hK rfl⟩
  · right
    refine ⟨hK, ?_⟩
    rw [IsConcreteLE.not_le_iff_exists] at hK
    obtain ⟨s, hsK, hs_not⟩ := hK
    have hs_det : (s : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup s.2 with h1 | hm1
      · exact absurd (mem_range_so2Incl_iff.mpr h1) hs_not
      · exact hm1
    let detSign : K →* Multiplicative (ZMod 2) :=
      { toFun := fun A ↦ if (A.1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 then 1
          else Multiplicative.ofAdd 1
        map_one' := by simp
        map_mul' := fun A B ↦ by
          rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup A.1.2 with hA | hA <;>
            rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup B.1.2 with hB | hB <;>
            simp [hA, hB]
          norm_num; rfl }
    have hsurj : Function.Surjective detSign := fun y ↦ by
      fin_cases y
      · exact ⟨1, map_one _⟩
      · exact ⟨⟨s, hsK⟩, by simp [detSign, hs_det]; norm_num; rfl⟩
    let Krot : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) := K ⊓ so2Incl.range
    have hfin_Krot : Finite Krot :=
      Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
    have hker : detSign.ker = Krot.subgroupOf K := by
      ext ⟨A, hA⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
        iff_true_intro hA, true_and, mem_range_so2Incl_iff]
      dsimp only [detSign, MonoidHom.coe_mk, OneHom.coe_mk]
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup A.2 with h1 | hm1
      · simp [h1]
      · simp [hm1, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]
    have hcard_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup detSign.ker
    have hq2 : Nat.card (K ⧸ detSign.ker) = 2 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detSign hsurj).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hKrot_card : Nat.card Krot = Nat.card detSign.ker := by
      rw [hker]
      exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
    rw [hq2, ← hKrot_card] at hcard_mul
    let n : ℕ := Nat.card Krot
    have hn : NeZero n := ⟨Nat.card_pos.ne'⟩
    have hKrot_eq : Krot = so2CyclicSubgroup n :=
      eq_so2CyclicSubgroup_of_le_so2Incl Krot inf_le_right rfl
    have hs_refl_det : ((refl2 * s : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Submonoid.coe_mul, Matrix.det_mul, det_refl2, hs_det]; norm_num
    obtain ⟨w, hw⟩ := mem_range_so2Incl_iff.mpr hs_refl_det
    let z : Circle := circleToSO2.symm w
    let θ : ℝ := Complex.arg z
    have hz : Circle.exp θ = z := Circle.exp_arg z
    let u : Matrix.specialOrthogonalGroup (Fin 2) ℝ := circleToSO2 (Circle.exp (θ / 2))
    have hu_sq : u * u = w := by
      rw [← map_mul, ← Circle.exp_add, add_halves, hz]
      exact circleToSO2.apply_symm_apply w
    have hus : so2Incl u * s * (so2Incl u)⁻¹ = refl2 := by
      have hws : s = refl2 * so2Incl w := by
        calc s = (refl2 * refl2) * s := by rw [refl2_mul_self, one_mul]
          _ = refl2 * (refl2 * s) := mul_assoc _ _ _
          _ = refl2 * so2Incl w := by rw [hw]
      have hcomm : so2Incl u * refl2 = refl2 * (so2Incl u)⁻¹ := by
        rw [so2Incl_mul_refl2]
        simp [u]
      calc so2Incl u * s * (so2Incl u)⁻¹
          = so2Incl u * (refl2 * so2Incl w) * (so2Incl u)⁻¹ := by rw [hws]
        _ = (so2Incl u * refl2) * so2Incl w * (so2Incl u)⁻¹ := by rw [← mul_assoc (so2Incl u)]
        _ = refl2 * ((so2Incl u)⁻¹ * so2Incl w * (so2Incl u)⁻¹) := by rw [hcomm]; group
        _ = refl2 * so2Incl (u⁻¹ * w * u⁻¹) := by simp only [map_mul, map_inv]
        _ = refl2 * so2Incl 1 := by congr 2; rw [← hu_sq]; group
        _ = refl2 := by simp
    let K' := K.map (MulAut.conj (so2Incl u)).toMonoidHom
    have hK'_rot : K' ⊓ so2Incl.range = so2CyclicSubgroup n := by
      have hconj_rot : ∀ A ∈ Krot, (MulAut.conj (so2Incl u)) A = A := fun A hA ↦ by
        obtain ⟨B, rfl⟩ := hA.2
        rw [MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul,
          show u * B * u⁻¹ = B from by
            rw [← circleToSO2.apply_symm_apply B, ← circleToSO2.apply_symm_apply u]
            simp only [← map_mul, ← map_inv, mul_comm (circleToSO2.symm u),
              mul_assoc, mul_inv_cancel, mul_one]]
      ext A
      simp only [K', Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨⟨B, hBK, hBA⟩, hA_so2⟩
        have hB_so2 : B ∈ so2Incl.range := by
          rw [mem_range_so2Incl_iff] at hA_so2 ⊢
          have h := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
            (M : Matrix (Fin 2) (Fin 2) ℝ).det) hBA
          rw [MulAut.conj_apply, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.det_mul,
            Matrix.det_mul] at h
          have h1 : (so2Incl u : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := u.2.2
          have hinv : ((↑((so2Incl u)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
            rw [← map_inv]; exact u⁻¹.2.2
          rw [h1, one_mul, hinv, mul_one] at h
          exact h.trans hA_so2
        have hBKrot : B ∈ Krot := ⟨hBK, hB_so2⟩
        rw [← hBA, hconj_rot B hBKrot, ← hKrot_eq]
        exact hBKrot
      · intro hA
        have hAKrot : A ∈ Krot := hKrot_eq ▸ hA
        exact ⟨⟨A, hAKrot.1, hconj_rot A hAKrot⟩, hAKrot.2⟩
    have hK'_eq : K' = (DihedralGroup.tautOrthogonalHom n).range := by
      have hrefl_mem : refl2 ∈ K' := ⟨s, hsK, hus⟩
      have hsub_taut : (DihedralGroup.tautOrthogonalHom n).range ≤ K' := by
        rintro _ ⟨r | j, rfl⟩
        · rw [DihedralGroup.tautOrthogonalHom_r,
            show Circle.exp (2 * π * (r.val : ℝ) / n) = ZMod.toCircle r from by
              rw [ZMod.toCircle_eq_circleExp]; congr 1; ring]
          have hmem : so2Incl (circleToSO2 (ZMod.toCircle r)) ∈ so2CyclicSubgroup n := by
            rw [so2CyclicSubgroup_def]; exact ⟨Multiplicative.ofAdd r, rfl⟩
          rw [← hK'_rot] at hmem
          exact hmem.1
        · rw [DihedralGroup.tautOrthogonalHom_sr,
            show Circle.exp (2 * π * (j.val : ℝ) / n) = ZMod.toCircle j from by
              rw [ZMod.toCircle_eq_circleExp]; congr 1; ring]
          have hmem : so2Incl (circleToSO2 (ZMod.toCircle j)) ∈ so2CyclicSubgroup n := by
            rw [so2CyclicSubgroup_def]; exact ⟨Multiplicative.ofAdd j, rfl⟩
          rw [← hK'_rot] at hmem
          exact mul_mem hrefl_mem hmem.1
      have hfin_K' : Finite K' := Finite.of_equiv K
        (Subgroup.equivMapOfInjective K _ (MulAut.conj (so2Incl u)).injective).toEquiv
      refine (Subgroup.eq_of_le_of_card_ge hsub_taut ?_).symm
      have hcardK' : Nat.card K' = 2 * n := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective K _
          (MulAut.conj (so2Incl u)).injective).symm.toEquiv, hcard_mul]
      have hcard_taut : Nat.card (DihedralGroup.tautOrthogonalHom n).range = 2 * n := by
        let e : DihedralGroup n ≃* (DihedralGroup.tautOrthogonalHom n).range :=
          MonoidHom.ofInjective
            (DihedralGroup.tautOrthogonalHom_injective (Nat.pos_of_ne_zero hn.1))
        rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
      rw [hcardK', hcard_taut]
    have hK_equiv : Nonempty (K ≃* DihedralGroup n) := by
      let e1 : K ≃* K' := Subgroup.equivMapOfInjective K _ (MulAut.conj (so2Incl u)).injective
      let e2 : K' ≃* (DihedralGroup.tautOrthogonalHom n).range := MulEquiv.subgroupCongr hK'_eq
      let e3 : DihedralGroup n ≃* (DihedralGroup.tautOrthogonalHom n).range :=
        MonoidHom.ofInjective
          (DihedralGroup.tautOrthogonalHom_injective (Nat.pos_of_ne_zero hn.1))
      exact ⟨(e1.trans e2).trans e3.symm⟩
    refine ⟨n, hn, by omega, ⟨u, hK'_eq⟩, hK_equiv, fun hnot ↦ ?_⟩
    obtain ⟨e⟩ := hK_equiv
    have hnotD : ¬ IsMulCommutative (DihedralGroup n) := fun hc ↦ hnot
      ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, hc.is_comm.comm])⟩⟩
    have hne : n ≠ 1 ∧ n ≠ 2 := not_or.mp (mt (DihedralGroup.commutative_iff (n := n)).mpr hnotD)
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.1
    omega

end Matrix

end
