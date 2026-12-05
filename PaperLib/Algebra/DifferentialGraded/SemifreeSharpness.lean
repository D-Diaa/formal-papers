/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.SemifreeDifferential

import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Sharpness Counterexamples for Semifree Differential Graded Algebra Lifting

This module establishes the independent necessity of both structural hypotheses in
`PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree`
(`PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree.exists_lift_dgAlgHom`) together
with nontrivial positive and negative separation witnesses, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Necessity of degreewise projectivity**
  (`PaperLib.Algebra.DifferentialGraded.exists_nonprojective_semifree_not_lift_dgAlgHom`):
  over `ℤ`, the one-stage tensor DG algebra `TensorAlgebra ℤ (ZMod 2)` concentrated
  in degree `0` with zero differential satisfies internal stage decomposition, homogeneity, and
  triangularity, yet fails to lift `ι 1 ↦ (1 : ZMod 2)` across the trivial fibration
  `(ℤ ⊕ ℤ·ξ, deg ξ = -1, ξ² = 0, d ξ = 2) ↠ ZMod 2`.
- **Necessity of triangularity and conilpotency**
  (`PaperLib.Algebra.DifferentialGraded.exists_nontriangular_cobar_not_lift_dgAlgHom`): over the
  field `ℚ` (where every module is projective), the cobar algebra
  `(TensorAlgebra ℚ ℚ, d(ι 1) = ι 1 * ι 1)` of the group-like coalgebra `Δ(1) = 1 ⊗ 1` fails
  to lift `ι 1 ↦ b` across an explicit four-dimensional trivial fibration `A ↠ ℚ[b]/(b²)`.
- **Nontrivial witnesses**
  (`PaperLib.Algebra.DifferentialGraded.exists_nontrivial_isTriangulatedSemifree`,
  `PaperLib.Algebra.DifferentialGraded.exists_nontrivial_not_isQuasiIso`): positive witness for
  `PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree` over `ℤ` and surjective
  non-quasi-isomorphism witness over `ℚ`.

## Main results

* `PaperLib.Algebra.DifferentialGraded.exists_nonprojective_semifree_not_lift_dgAlgHom`:
  non-projective sharpness failure over `ℤ`.
* `PaperLib.Algebra.DifferentialGraded.exists_nontriangular_cobar_not_lift_dgAlgHom`:
  non-triangular and non-conilpotent cobar sharpness failure over `ℚ`.
* `PaperLib.Algebra.DifferentialGraded.exists_nontrivial_isTriangulatedSemifree`: nontrivial
  positive witness for `PaperLib.Algebra.DifferentialGraded.IsTriangulatedSemifree`.
* `PaperLib.Algebra.DifferentialGraded.exists_nontrivial_not_isQuasiIso`: nontrivial surjective
  morphism failing `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsQuasiIso` and
  `PaperLib.Algebra.DifferentialGraded.DGAlgHom.IsTrivialFibration`.

## References

* J. F. Adams, *On the cobar construction* (1956), Proc. Natl. Acad. Sci. USA 42, 409-412,
  doi:10.1073/pnas.42.7.409, MR79266.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory* (2001), Graduate Texts in
  Mathematics 205, Part I, §§3–6, doi:10.1007/978-1-4613-0105-9, ISBN 0-387-95068-0, MR1802847.

## Tags

differential graded algebra, semifree algebra, cobar construction, trivial fibration,
counterexample
-/

public section

open scoped DirectSum TensorProduct

namespace PaperLib.Algebra.DifferentialGraded

open TauCeti

section SharpnessAndWitnesses

private def weightZeroFiltration (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    ℕ → Submodule R M
  | 0 => ⊤
  | _ + 1 => ⊥

private theorem isInternal_weightZeroFiltration (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : DirectSum.IsInternal (weightZeroFiltration R M) := by
  have heq : Graded.extendByZero (weightZeroFiltration R M) = trivialGrading R M := by
    funext d
    cases d with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Graded.extendByZero_natCast]
      cases n with
      | zero => exact (trivialGrading_zero R M).symm
      | succ n =>
        exact (trivialGrading_eq_bot R M (Int.ofNat_ne_zero.mpr n.succ_ne_zero)).symm
    | negSucc n =>
      rw [Graded.extendByZero_of_neg _ (Int.negSucc_lt_zero n),
        trivialGrading_eq_bot R M (Int.negSucc_ne_zero n)]
  exact Graded.isInternal_extendByZero_iff.mp
    (heq ▸ DirectSum.Decomposition.isInternal (trivialGrading R M))

private theorem component_mem_weightZeroFiltration {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (G : InternalGrading R M ℤ) (n : ℕ) {m : M} (hm : m ∈ weightZeroFiltration R M n)
    (k : ℤ) : (DirectSum.decompose G.piece m k : M) ∈ weightZeroFiltration R M n := by
  cases n with
  | zero => trivial
  | succ _ => have hm0 : m = 0 := hm; subst hm0; simp [weightZeroFiltration]

private theorem projective_weightZeroFiltration {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (h0 : Module.Projective R
      ↥(weightZeroFiltration R M 0 ⊓
        (InternalGrading.ofDecomposition (trivialGrading R M)).piece 0))
    (n : ℕ) (k : ℤ) :
    Module.Projective R ↥(weightZeroFiltration R M n ⊓
      (InternalGrading.ofDecomposition (trivialGrading R M)).piece k) := by
  cases n with
  | zero =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact h0
    · have : Subsingleton ↥(weightZeroFiltration R M 0 ⊓
          (InternalGrading.ofDecomposition (trivialGrading R M)).piece k) :=
        ⟨fun x y ↦ Subtype.ext ((by simpa [hk0] using x.2.2 : x.1 = 0).trans
          (by simpa [hk0] using y.2.2 : y.1 = 0).symm)⟩
      exact Module.Projective.of_free
  | succ j =>
    have : Subsingleton ↥(weightZeroFiltration R M (j + 1) ⊓
        (InternalGrading.ofDecomposition (trivialGrading R M)).piece k) :=
      ⟨fun x y ↦ Subtype.ext (x.2.1.trans y.2.1.symm)⟩
    exact Module.Projective.of_free

private def sqZeroPiece (R : Type*) [CommRing R] (d k : ℤ) : Submodule R (TrivSqZeroExt R R) :=
  if k = 0 then LinearMap.ker (TrivSqZeroExt.sndHom R R)
  else if k = d then LinearMap.ker (TrivSqZeroExt.fstHom R R R).toLinearMap else ⊥

private theorem mem_sqZeroPiece_zero {R : Type*} [CommRing R] {d : ℤ} {z : TrivSqZeroExt R R} :
    z ∈ sqZeroPiece R d 0 ↔ z.snd = 0 := by simp [sqZeroPiece]

private theorem mem_sqZeroPiece_deg {R : Type*} [CommRing R] {d : ℤ} (hd : d ≠ 0)
    {z : TrivSqZeroExt R R} : z ∈ sqZeroPiece R d d ↔ z.fst = 0 := by simp [sqZeroPiece, hd]

private theorem sqZeroPiece_eq_bot {R : Type*} [CommRing R] {d k : ℤ} (hk0 : k ≠ 0)
    (hkd : k ≠ d) : sqZeroPiece R d k = ⊥ := by simp [sqZeroPiece, hk0, hkd]

@[instance_reducible]
private noncomputable def gradedAlgebraSqZeroPiece (R : Type*) [CommRing R] {d : ℤ}
    (hd : d ≠ 0) : GradedAlgebra (sqZeroPiece R d) := by
  let p0 : TrivSqZeroExt R R →ₗ[R] ↥(sqZeroPiece R d 0) :=
    ((TrivSqZeroExt.inlAlgHom R R R).toLinearMap.comp
      (TrivSqZeroExt.fstHom R R R).toLinearMap).codRestrict _ fun x ↦ by
        rw [mem_sqZeroPiece_zero]; simp
  let pd : TrivSqZeroExt R R →ₗ[R] ↥(sqZeroPiece R d d) :=
    ((TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.sndHom R R)).codRestrict _ fun x ↦ by
      rw [mem_sqZeroPiece_deg hd]; simp
  let dec : TrivSqZeroExt R R →ₗ[R] ⨁ k : ℤ, ↥(sqZeroPiece R d k) :=
    (DirectSum.lof R ℤ (fun k ↦ ↥(sqZeroPiece R d k)) 0).comp p0 +
      (DirectSum.lof R ℤ (fun k ↦ ↥(sqZeroPiece R d k)) d).comp pd
  refine { one_mem := by rw [mem_sqZeroPiece_zero, TrivSqZeroExt.snd_one]
           mul_mem := fun i j a b ha hb ↦ ?_
           decompose' := dec
           left_inv := fun z ↦ by
             simpa [dec, p0, pd, DirectSum.lof_eq_of] using TrivSqZeroExt.inl_fst_add_inr_snd_eq z
           right_inv := fun w ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rw [zero_add, show a = TrivSqZeroExt.inl a.fst from
        TrivSqZeroExt.ext rfl (by simp [mem_sqZeroPiece_zero.mp ha]),
        TrivSqZeroExt.inl_mul_eq_smul]
      exact Submodule.smul_mem _ _ hb
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero, mul_comm, show b = TrivSqZeroExt.inl b.fst from
          TrivSqZeroExt.ext rfl (by simp [mem_sqZeroPiece_zero.mp hb]),
          TrivSqZeroExt.inl_mul_eq_smul]
        exact Submodule.smul_mem _ _ ha
      · rcases eq_or_ne i d with rfl | hid
        · rcases eq_or_ne j i with rfl | hjd
          · have hab : a * b = 0 := by
              ext <;> simp [(mem_sqZeroPiece_deg hd).mp ha, (mem_sqZeroPiece_deg hd).mp hb]
            rw [hab]; exact zero_mem _
          · rw [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hj0 hjd) b hb, mul_zero]
            exact zero_mem _
        · rw [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hi0 hid) a ha, zero_mul]
          exact zero_mem _
  · induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hs := mem_sqZeroPiece_zero.mp x.2
        simp [dec, DirectSum.lof_eq_of,
          show p0 x.1 = x from Subtype.ext (TrivSqZeroExt.ext rfl hs.symm),
          show pd x.1 = 0 from Subtype.ext (TrivSqZeroExt.ext rfl hs)]
      · rcases eq_or_ne k d with rfl | hkd
        · have hf := (mem_sqZeroPiece_deg hk0).mp x.2
          simp [dec, DirectSum.lof_eq_of,
            show p0 x.1 = 0 from Subtype.ext (TrivSqZeroExt.ext hf rfl),
            show pd x.1 = x from Subtype.ext (TrivSqZeroExt.ext hf.symm rfl)]
        · have hx0 : x = 0 :=
            Subtype.ext ((Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hk0 hkd) x.1 x.2)
          subst hx0; simp

private noncomputable instance instGradedAlgebraSqZeroPieceNegOne :
    GradedAlgebra (sqZeroPiece ℤ (-1)) :=
  gradedAlgebraSqZeroPiece ℤ (by omega)

private noncomputable instance instGradedAlgebraSqZeroPiecePosOne :
    GradedAlgebra (sqZeroPiece ℚ 1) :=
  gradedAlgebraSqZeroPiece ℚ one_ne_zero

private def nonprojectiveTargetDiff : TrivSqZeroExt ℤ ℤ →ₗ[ℤ] TrivSqZeroExt ℤ ℤ where
  toFun z := TrivSqZeroExt.inl (2 * z.snd)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := TrivSqZeroExt.ext (by simp; ring) (by simp)

private theorem isDGAlgebra_nonprojectiveTargetDiff :
    IsDGAlgebra (sqZeroPiece ℤ (-1)) nonprojectiveTargetDiff where
  map_mem {k a} ha := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [nonprojectiveTargetDiff, mem_sqZeroPiece_zero.mp ha]
    · rcases eq_or_ne k (-1) with rfl | hk1
      · rw [neg_add_cancel, mem_sqZeroPiece_zero]; simp [nonprojectiveTargetDiff]
      · simp [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hk0 hk1) a ha]
  sq_zero _ := by ext <;> simp [nonprojectiveTargetDiff]
  leibniz {k a} ha b := by
    rcases eq_or_ne k 0 with rfl | hk0
    · ext <;> simp [nonprojectiveTargetDiff, mem_sqZeroPiece_zero.mp ha]; ring
    · rcases eq_or_ne k (-1) with rfl | hk1
      · ext <;> simp [nonprojectiveTargetDiff, (mem_sqZeroPiece_deg (by omega)).mp ha,
          Int.negOnePow_neg, Int.negOnePow_one] <;> ring
      · simp [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hk0 hk1) a ha]

private def nonprojectiveTargetProj :
    DGAlgHom isDGAlgebra_nonprojectiveTargetDiff
      (isDGAlgebra_zero (trivialGrading ℤ (ZMod 2))) where
  toGradedAlgHom :=
    { toAlgHom := (Int.castRingHom (ZMod 2)).toIntAlgHom.comp (TrivSqZeroExt.fstHom ℤ ℤ ℤ)
      map_mem := fun {k z} hz ↦ by
        rcases eq_or_ne k 0 with rfl | hk0; · simp
        rcases eq_or_ne k (-1) with rfl | hk1
        · simp [(mem_sqZeroPiece_deg (by omega)).mp hz]
        · simp [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hk0 hk1) z hz] }
  map_d' z := by
    symm
    change ((2 * z.snd : ℤ) : ZMod 2) = 0
    push_cast
    exact zero_mul _

private theorem nonprojectiveTargetProj_isTrivialFibration :
    DGAlgHom.IsTrivialFibration nonprojectiveTargetProj := by
  refine ⟨fun y ↦ ⟨TrivSqZeroExt.inl (y.val : ℤ), ?_⟩, ?_⟩
  · change ((y.val : ℤ) : ZMod 2) = y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [DGAlgHom.isQuasiIso_iff]; constructor
    · rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [DGAlgHom.cohomologyMap_mk, (isDGAlgebra_zero _).quotientMk_eq_zero_iff,
        boundaries_isDGAlgebra_zero, TwoSidedIdeal.mem_bot] at hc
      have hwsnd : (w : TrivSqZeroExt ℤ ℤ).snd = 0 := by
        have hfst : 2 * (w : TrivSqZeroExt ℤ ℤ).snd = 0 :=
          congrArg TrivSqZeroExt.fst (isDGAlgebra_nonprojectiveTargetDiff.mem_cycles.mp w.2)
        omega
      have hwfst_cast : (((w : TrivSqZeroExt ℤ ℤ).fst : ℤ) : ZMod 2) = 0 := by
        have hval := congrArg Subtype.val hc; rwa [DGAlgHom.cyclesMap_apply_coe] at hval
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hwfst_cast
      rw [isDGAlgebra_nonprojectiveTargetDiff.quotientMk_eq_zero_iff,
        isDGAlgebra_nonprojectiveTargetDiff.mem_boundaries]
      exact ⟨TrivSqZeroExt.inr m, TrivSqZeroExt.ext hm.symm hwsnd.symm⟩
    · intro c
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
      let w : isDGAlgebra_nonprojectiveTargetDiff.cycles :=
        ⟨TrivSqZeroExt.inl ((y : ZMod 2).val : ℤ), by
          rw [isDGAlgebra_nonprojectiveTargetDiff.mem_cycles]
          ext <;> simp [nonprojectiveTargetDiff]⟩
      refine ⟨Ideal.Quotient.mk isDGAlgebra_nonprojectiveTargetDiff.boundaries.asIdeal w, ?_⟩
      rw [DGAlgHom.cohomologyMap_mk]; congr 1; ext; rw [DGAlgHom.cyclesMap_apply_coe]
      change (((y : ZMod 2).val : ℤ) : ZMod 2) = (y : ZMod 2)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Non-projective sharpness counterexample over `ℤ`**: on `TensorAlgebra ℤ (ZMod 2)` with zero
differential concentrated in degree `0` and weight `0`, all axioms of `IsTriangulatedSemifree`
except degreewise projectivity hold, yet the morphism sending `ι 1 ↦ (1 : ZMod 2)` fails to lift
across the trivial fibration `(ℤ ⊕ ℤ·ξ, deg ξ = -1, ξ² = 0, d ξ = 2) ↠ ZMod 2`. -/
theorem exists_nonprojective_semifree_not_lift_dgAlgHom :
    ∃ (G : InternalGrading ℤ (ZMod 2) ℤ) (W : ℕ → Submodule ℤ (ZMod 2))
      (hD : IsDGAlgebra (tensorAlgebraPiece G)
        (tensorAlgebraDerivation G (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2))))
      (𝒜 : ℤ → Submodule ℤ (TrivSqZeroExt ℤ ℤ)) (inst𝒜 : GradedAlgebra 𝒜)
      (dA : TrivSqZeroExt ℤ ℤ →ₗ[ℤ] TrivSqZeroExt ℤ ℤ) (hA : @IsDGAlgebra ℤ _ _ _ _ 𝒜 inst𝒜 dA)
      (p : @DGAlgHom ℤ _ _ _ _ _ _ _ 𝒜 _ inst𝒜 _ dA 0 hA
        (isDGAlgebra_zero (trivialGrading ℤ (ZMod 2))))
      (g : DGAlgHom hD (isDGAlgebra_zero (trivialGrading ℤ (ZMod 2)))),
      G.piece 0 = ⊤ ∧ DirectSum.IsInternal W ∧
      (∀ (n : ℕ) {m : ZMod 2}, m ∈ W n → ∀ (k : ℤ),
        (DirectSum.decompose G.piece m k : ZMod 2) ∈ W n) ∧
      (∀ (n : ℕ) {m : ZMod 2}, m ∈ W n →
        (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2)) m ∈
          Algebra.adjoin ℤ (TensorAlgebra.ι ℤ '' (↑(⨆ j < n, W j) : Set (ZMod 2)))) ∧
      ¬ Module.Projective ℤ ↥(W 0 ⊓ G.piece 0) ∧ DGAlgHom.IsTrivialFibration p ∧
      g (TensorAlgebra.ι ℤ (1 : ZMod 2)) = (1 : ZMod 2) ∧
      ¬ ∃ g' : @DGAlgHom ℤ _ _ _ _ _ _ _ _ 𝒜 _ inst𝒜 _ dA hD hA, p.comp g' = g := by
  -- Step 1: Set up the degree-0 weight-0 tensor DG algebra and the target trivial fibration.
  let G : InternalGrading ℤ (ZMod 2) ℤ :=
    InternalGrading.ofDecomposition (trivialGrading ℤ (ZMod 2))
  let W : ℕ → Submodule ℤ (ZMod 2) := weightZeroFiltration ℤ (ZMod 2)
  have hD : IsDGAlgebra (tensorAlgebraPiece G)
      (tensorAlgebraDerivation G (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2))) :=
    isDGAlgebra_tensorAlgebraDerivation (fun {_ _} _ ↦ zero_mem _) (fun _ ↦ map_zero _)
  let p := nonprojectiveTargetProj
  have hp_tf : DGAlgHom.IsTrivialFibration p := nonprojectiveTargetProj_isTrivialFibration
  -- Step 2: Construct the base morphism `g : T_ℤ(ℤ/2ℤ) → ℤ/2ℤ` sending `ι 1 ↦ 1`.
  let gGrad : tensorAlgebraPiece G →ₐᵍ[ℤ] trivialGrading ℤ (ZMod 2) :=
    tensorAlgebraGradedLift G (trivialGrading ℤ (ZMod 2)) LinearMap.id
      (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by simpa [G] using hx)
  have hD_zero : tensorAlgebraDerivation G (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2)) = 0 :=
    (tensorAlgebraDerivation_unique G 0 0 (fun _ _ ↦ by simp) (fun _ ↦ rfl)).symm
  let g : DGAlgHom hD (isDGAlgebra_zero (trivialGrading ℤ (ZMod 2))) :=
    { toGradedAlgHom := gGrad, map_d' _ := by simp [hD_zero] }
  -- Step 3: Show `g` cannot lift through `p` because `2 * u = 0` in `ℤ ⊕ ℤ·ξ` forces `u.fst = 0`.
  have hno_lift : ¬ ∃ g' : DGAlgHom hD isDGAlgebra_nonprojectiveTargetDiff, p.comp g' = g := by
    rintro ⟨g', hg'⟩
    let u : TrivSqZeroExt ℤ ℤ := g' (TensorAlgebra.ι ℤ (1 : ZMod 2))
    have hu2 : u + u = 0 := by
      calc
        u + u = g' (TensorAlgebra.ι ℤ ((1 : ZMod 2) + 1)) := by simp [u, map_add]
        _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 from rfl, map_zero, map_zero]
    have hufst0 : u.fst = 0 := by
      have h : u.fst + u.fst = 0 := congrArg TrivSqZeroExt.fst hu2; omega
    have hpu : p u = (1 : ZMod 2) := by
      simpa [g, gGrad, u] using
        congrArg (fun φ : DGAlgHom hD _ ↦ φ (TensorAlgebra.ι ℤ (1 : ZMod 2))) hg'
    have hpu0 : p u = 0 := by change (u.fst : ZMod 2) = 0; rw [hufst0, Int.cast_zero]
    exact zero_ne_one (hpu0.symm.trans hpu)
  -- Step 4: Deduce non-projectivity of `W 0 ⊓ G.piece 0` from `IsTriangulatedSemifree` lifting.
  have hW_int : DirectSum.IsInternal W := isInternal_weightZeroFiltration ℤ (ZMod 2)
  have hW_comp := component_mem_weightZeroFiltration G
  have hW_lt : ∀ (n : ℕ) {m : ZMod 2}, m ∈ W n →
      (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2)) m ∈
        Algebra.adjoin ℤ (TensorAlgebra.ι ℤ '' (↑(⨆ j < n, W j) : Set (ZMod 2))) :=
    fun _ _ _ ↦ zero_mem _
  have hnot_proj : ¬ Module.Projective ℤ ↥(W 0 ⊓ G.piece 0) := fun hproj00 ↦ by
    have _ : IsTriangulatedSemifree G (0 : ZMod 2 →ₗ[ℤ] TensorAlgebra ℤ (ZMod 2)) W :=
      ⟨hW_int, fun n {_} hm k ↦ hW_comp n hm k,
        projective_weightZeroFiltration hproj00, hW_lt⟩
    exact hno_lift (IsTriangulatedSemifree.exists_lift_dgAlgHom (W := W) hp_tf g)
  exact ⟨G, W, hD, sqZeroPiece ℤ (-1), inferInstance, nonprojectiveTargetDiff,
    isDGAlgebra_nonprojectiveTargetDiff, p, g, by simp [G], hW_int,
    fun n {_} hm k ↦ hW_comp n hm k, hW_lt, hnot_proj, hp_tf, by simp [g, gGrad], hno_lift⟩

@[ext] private structure FourDimQAlg where v : Fin 4 → ℚ

namespace FourDimQAlg

private instance : Zero FourDimQAlg := ⟨⟨0⟩⟩

private instance : Add FourDimQAlg := ⟨fun x y ↦ ⟨x.v + y.v⟩⟩

private instance : Neg FourDimQAlg := ⟨fun x ↦ ⟨-x.v⟩⟩

private instance : Sub FourDimQAlg := ⟨fun x y ↦ ⟨x.v - y.v⟩⟩

private instance : SMul ℕ FourDimQAlg := ⟨fun n x ↦ ⟨n • x.v⟩⟩

private instance : SMul ℤ FourDimQAlg := ⟨fun n x ↦ ⟨n • x.v⟩⟩

private instance : AddCommGroup FourDimQAlg :=
  Function.Injective.addCommGroup v (fun _ _ ↦ FourDimQAlg.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance : One FourDimQAlg := ⟨⟨![1, 0, 0, 0]⟩⟩

private instance : Mul FourDimQAlg :=
  ⟨fun u w ↦ ⟨![u.v 0 * w.v 0, u.v 0 * w.v 1 + u.v 1 * w.v 0, u.v 0 * w.v 2 + u.v 2 * w.v 0,
    u.v 0 * w.v 3 + u.v 3 * w.v 0 + u.v 1 * w.v 1 + u.v 2 * w.v 2]⟩⟩

private instance : SMul ℚ FourDimQAlg := ⟨fun r x ↦ ⟨r • x.v⟩⟩

@[simp] private lemma v_zero (i : Fin 4) : (0 : FourDimQAlg).v i = 0 := rfl

@[simp] private lemma v_add (x y : FourDimQAlg) (i : Fin 4) : (x + y).v i = x.v i + y.v i := rfl

@[simp] private lemma v_neg (x : FourDimQAlg) (i : Fin 4) : (-x).v i = -x.v i := rfl

@[simp] private lemma v_smul (r : ℚ) (x : FourDimQAlg) (i : Fin 4) : (r • x).v i = r * x.v i := rfl

@[simp] private lemma v_one : (1 : FourDimQAlg).v = ![1, 0, 0, 0] := rfl

@[simp] private lemma v_mul (u w : FourDimQAlg) :
    (u * w).v = ![u.v 0 * w.v 0, u.v 0 * w.v 1 + u.v 1 * w.v 0, u.v 0 * w.v 2 + u.v 2 * w.v 0,
      u.v 0 * w.v 3 + u.v 3 * w.v 0 + u.v 1 * w.v 1 + u.v 2 * w.v 2] := rfl

private instance : CommRing FourDimQAlg where
  left_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  zero_mul _ := by ext i; fin_cases i <;> simp
  mul_zero _ := by ext i; fin_cases i <;> simp
  mul_assoc _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  one_mul _ := by ext i; fin_cases i <;> simp
  mul_one _ := by ext i; fin_cases i <;> simp
  mul_comm _ _ := by ext i; fin_cases i <;> simp <;> ring

private instance : Algebra ℚ FourDimQAlg where
  algebraMap := { toFun r := ⟨![r, 0, 0, 0]⟩, map_one' := rfl,
                  map_mul' _ _ := by ext i; fin_cases i <;> simp,
                  map_zero' := by ext i; fin_cases i <;> rfl,
                  map_add' _ _ := by ext i; fin_cases i <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext i; fin_cases i <;> simp

@[simp] private lemma v_algebraMap (r : ℚ) : (algebraMap ℚ FourDimQAlg r).v = ![r, 0, 0, 0] := rfl

private instance : Nontrivial FourDimQAlg :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun u ↦ u.v 0) h)⟩⟩

private def piece (k : ℤ) : Submodule ℚ FourDimQAlg where
  carrier :=
    if k = 0 then {u | u.v 1 = 0 ∧ u.v 2 = 0 ∧ u.v 3 = 0}
    else if k = 1 then {u | u.v 0 = 0 ∧ u.v 3 = 0}
    else if k = 2 then {u | u.v 0 = 0 ∧ u.v 1 = 0 ∧ u.v 2 = 0} else {0}
  zero_mem' := by split_ifs <;> simp
  add_mem' {_ _} hu hv := by split_ifs at hu hv ⊢ <;> simp_all
  smul_mem' _ {_} hu := by split_ifs at hu ⊢ <;> simp_all

private noncomputable instance : GradedAlgebra piece := by
  let p0 : FourDimQAlg →ₗ[ℚ] ↥(piece 0) :=
    { toFun u := ⟨⟨![u.v 0, 0, 0, 0]⟩, ⟨rfl, rfl, rfl⟩⟩,
      map_add' _ _ := by ext i; fin_cases i <;> simp,
      map_smul' _ _ := by ext i; fin_cases i <;> simp }
  let p1 : FourDimQAlg →ₗ[ℚ] ↥(piece 1) :=
    { toFun u := ⟨⟨![0, u.v 1, u.v 2, 0]⟩, ⟨rfl, rfl⟩⟩,
      map_add' _ _ := by ext i; fin_cases i <;> simp,
      map_smul' _ _ := by ext i; fin_cases i <;> simp }
  let p2 : FourDimQAlg →ₗ[ℚ] ↥(piece 2) :=
    { toFun u := ⟨⟨![0, 0, 0, u.v 3]⟩, ⟨rfl, rfl, rfl⟩⟩,
      map_add' _ _ := by ext i; fin_cases i <;> simp,
      map_smul' _ _ := by ext i; fin_cases i <;> simp }
  let dec : FourDimQAlg →ₗ[ℚ] ⨁ k : ℤ, ↥(piece k) :=
    (DirectSum.lof ℚ ℤ (fun k ↦ ↥(piece k)) 0).comp p0 +
      (DirectSum.lof ℚ ℤ (fun k ↦ ↥(piece k)) 1).comp p1 +
      (DirectSum.lof ℚ ℤ (fun k ↦ ↥(piece k)) 2).comp p2
  refine { one_mem := ⟨rfl, rfl, rfl⟩
           mul_mem := fun i j u w hu hw ↦ ?_
           decompose' := dec
           left_inv := fun u ↦ by
             simp only [dec, LinearMap.add_apply, LinearMap.comp_apply, map_add,
               DirectSum.coeAddMonoidHom_of, DirectSum.lof_eq_of]
             ext i; fin_cases i <;> simp [p0, p1, p2]
           right_inv := fun z ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rw [zero_add, show u = u.v 0 • 1 by ext m; fin_cases m <;> simp [hu.1, hu.2.1, hu.2.2],
        Algebra.smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hw
    · rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero, show w = w.v 0 • 1 by ext m; fin_cases m <;> simp [hw.1, hw.2.1, hw.2.2],
          Algebra.mul_smul_comm, mul_one]
        exact Submodule.smul_mem _ _ hu
      · rcases eq_or_ne i 1 with rfl | hi1
        · rcases eq_or_ne j 1 with rfl | hj1
          · exact ⟨by simp [hu.1], by simp [hu.1, hw.1], by simp [hu.1, hw.1]⟩
          · rcases eq_or_ne j 2 with rfl | hj2
            · rw [show u * w = 0 by ext m; fin_cases m <;> simp [hu.1, hu.2, hw.1, hw.2.1, hw.2.2]]
              exact zero_mem _
            · rw [show w = 0 by simpa [piece, hj0, hj1, hj2] using hw, mul_zero]; exact zero_mem _
        · rcases eq_or_ne i 2 with rfl | hi2
          · have hw0 : w.v 0 = 0 := by
              rcases eq_or_ne j 1 with rfl | hj1; · exact hw.1
              rcases eq_or_ne j 2 with rfl | hj2; · exact hw.1
              rw [show w = 0 by simpa [piece, hj0, hj1, hj2] using hw]; rfl
            rw [show u * w = 0 by ext m; fin_cases m <;> simp [hu.1, hu.2.1, hu.2.2, hw0]]
            exact zero_mem _
          · rw [show u = 0 by simpa [piece, hi0, hi1, hi2] using hu, zero_mul]; exact zero_mem _
  · induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain ⟨h1, h2, h3⟩ := x.2
        simp [dec, DirectSum.lof_eq_of,
          show p0 x.1 = x from Subtype.ext (by ext m; fin_cases m <;> simp [p0, h1, h2, h3]),
          show p1 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p1, h1, h2]),
          show p2 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p2, h3])]
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp [dec, DirectSum.lof_eq_of,
            show p0 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p0, x.2.1]),
            show p1 x.1 = x from Subtype.ext (by ext m; fin_cases m <;> simp [p1, x.2.1, x.2.2]),
            show p2 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p2, x.2.2])]
        · rcases eq_or_ne k 2 with rfl | hk2
          · obtain ⟨h0, h1, h2⟩ := x.2
            simp [dec, DirectSum.lof_eq_of,
              show p0 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p0, h0]),
              show p1 x.1 = 0 from Subtype.ext (by ext m; fin_cases m <;> simp [p1, h1, h2]),
              show p2 x.1 = x from Subtype.ext (by ext m; fin_cases m <;> simp [p2, h0, h1, h2])]
          · have hx0 : x = 0 := Subtype.ext (by simpa [piece, hk0, hk1, hk2] using x.2)
            subst hx0; simp

private def diff : FourDimQAlg →ₗ[ℚ] FourDimQAlg where
  toFun u := ⟨![0, 0, 0, u.v 2]⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private theorem isDGAlgebra : IsDGAlgebra piece diff where
  map_mem {k u} hu := by
    rcases eq_or_ne k 0 with rfl | hk0; · exact ⟨rfl, hu.2.1⟩
    rcases eq_or_ne k 1 with rfl | hk1; · exact ⟨rfl, rfl, rfl⟩
    rcases eq_or_ne k 2 with rfl | hk2
    · rw [show diff u = 0 by ext i; fin_cases i <;> simp [diff, hu.2.2]]; exact zero_mem _
    · rw [show u = 0 by simpa [piece, hk0, hk1, hk2] using hu, map_zero]; exact zero_mem _
  sq_zero _ := by ext i; fin_cases i <;> rfl
  leibniz {k u} hu w := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Int.negOnePow_zero, one_smul]; ext i; fin_cases i <;> simp [diff, hu.1, hu.2.1, hu.2.2]
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [Int.negOnePow_one, Units.neg_smul, one_smul]; ext i; fin_cases i <;> simp [diff, hu.1]
      · rcases eq_or_ne k 2 with rfl | hk2
        · rw [show (2 : ℤ).negOnePow = 1 by decide, one_smul]
          ext i; fin_cases i <;> simp [diff, hu.1, hu.2.1, hu.2.2]
        · simp [show u = 0 by simpa [piece, hk0, hk1, hk2] using hu]

private def projAlg : FourDimQAlg →ₐ[ℚ] TrivSqZeroExt ℚ ℚ where
  toFun u := TrivSqZeroExt.inl (u.v 0) + TrivSqZeroExt.inr (u.v 1)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp] private lemma projAlg_apply (u : FourDimQAlg) :
    projAlg u = TrivSqZeroExt.inl (u.v 0) + TrivSqZeroExt.inr (u.v 1) := rfl

private def proj :
    DGAlgHom isDGAlgebra (isDGAlgebra_zero (sqZeroPiece ℚ 1)) where
  toGradedAlgHom :=
    { toAlgHom := projAlg
      map_mem := fun {k u} hu ↦ by
        rcases eq_or_ne k 0 with rfl | hk0; · rw [mem_sqZeroPiece_zero]; simp [hu.1]
        rcases eq_or_ne k 1 with rfl | hk1; · rw [mem_sqZeroPiece_deg one_ne_zero]; simp [hu.1]
        rcases eq_or_ne k 2 with rfl | hk2
        · have h0 : projAlg u = 0 := by ext <;> simp [hu.1, hu.2.1]
          change projAlg u ∈ sqZeroPiece ℚ 1 2
          rw [h0]
          exact zero_mem _
        · rw [show u = 0 by simpa [piece, hk0, hk1, hk2] using hu, map_zero]
          exact zero_mem _ }
  map_d' _ := by ext <;> simp [diff]

private theorem proj_isTrivialFibration : DGAlgHom.IsTrivialFibration proj := by
  refine ⟨fun z ↦ ⟨⟨![z.fst, z.snd, 0, 0]⟩, by ext <;> simp [proj]⟩, ?_⟩
  rw [DGAlgHom.isQuasiIso_iff]; constructor
  · rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [DGAlgHom.cohomologyMap_mk, (isDGAlgebra_zero _).quotientMk_eq_zero_iff,
      boundaries_isDGAlgebra_zero, TwoSidedIdeal.mem_bot] at hc
    have hw2 : (w : FourDimQAlg).v 2 = 0 :=
      congrArg (fun u ↦ u.v 3) (isDGAlgebra.mem_cycles.mp w.2)
    have hpw : proj (w : FourDimQAlg) = 0 := by
      have hval := congrArg Subtype.val hc; rwa [DGAlgHom.cyclesMap_apply_coe] at hval
    have hw0 : (w : FourDimQAlg).v 0 = 0 := by
      simpa [proj] using congrArg TrivSqZeroExt.fst hpw
    have hw1 : (w : FourDimQAlg).v 1 = 0 := by
      simpa [proj] using congrArg TrivSqZeroExt.snd hpw
    rw [isDGAlgebra.quotientMk_eq_zero_iff, isDGAlgebra.mem_boundaries]
    refine ⟨⟨![0, 0, (w : FourDimQAlg).v 3, 0]⟩, ?_⟩
    ext i; fin_cases i <;> simp [diff, hw0, hw1, hw2]
  · intro c
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    let w : isDGAlgebra.cycles :=
      ⟨⟨![(z : TrivSqZeroExt ℚ ℚ).fst, (z : TrivSqZeroExt ℚ ℚ).snd, 0, 0]⟩,
        isDGAlgebra.mem_cycles.mpr (by ext i; fin_cases i <;> rfl)⟩
    refine ⟨Ideal.Quotient.mk isDGAlgebra.boundaries.asIdeal w, ?_⟩
    rw [DGAlgHom.cohomologyMap_mk]; congr 1; apply Subtype.ext
    rw [DGAlgHom.cyclesMap_apply_coe]; ext <;> simp [proj, w]

end FourDimQAlg

/-- **Non-triangular and non-conilpotent cobar sharpness counterexample over `ℚ`**: for the
group-like noncounital DG coalgebra `(ℚ, Δ(1) = 1 ⊗ 1, d = 0)` concentrated in degree `0`, the
cobar DG algebra `(TensorAlgebra ℚ ℚ, cobarDifferential)` has generator `ι 1` in degree `1` with
`d (ι 1) = ι 1 * ι 1`, satisfies degreewise projectivity and `d = 0` on weight `0`, yet the morphism
sending `ι 1 ↦ b` fails to lift across a 4-dimensional trivial fibration `A ↠ ℚ[b]/(b²)`. -/
theorem exists_nontriangular_cobar_not_lift_dgAlgHom :
    ∃ (G : InternalGrading ℚ ℚ ℤ) (Δ : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ)
      (hC : IsNonCounitalDGCoalgebra G Δ 0) (W : ℕ → Submodule ℚ ℚ)
      (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule ℚ A) (_ : GradedAlgebra 𝒜) (dA : A →ₗ[ℚ] A) (hA : IsDGAlgebra 𝒜 dA)
      (ℬ : ℤ → Submodule ℚ (TrivSqZeroExt ℚ ℚ)) (_ : GradedAlgebra ℬ)
      (p : DGAlgHom hA (isDGAlgebra_zero ℬ))
      (g : DGAlgHom hC.isDGAlgebra_cobarDifferential (isDGAlgebra_zero ℬ))
      (bLift x y : A),
      G.piece 0 = ⊤ ∧
      cobarDifferential G Δ 0 (TensorAlgebra.ι ℚ 1) =
        TensorAlgebra.ι ℚ 1 * TensorAlgebra.ι ℚ 1 ∧
      DirectSum.IsInternal W ∧
      (∀ (n : ℕ) {c : ℚ}, c ∈ W n → ∀ (k : ℤ),
        (DirectSum.decompose G.piece c k : ℚ) ∈ W n) ∧
      (∀ (n : ℕ) (k : ℤ), Module.Projective ℚ ↥(W n ⊓ G.piece k)) ∧
      (∀ (n : ℕ) {c : ℚ}, c ∈ W n → (0 : ℚ →ₗ[ℚ] ℚ) c ∈ ⨆ j < n, W j) ∧
      ¬ IsTriangulatedSemifree (G.shift (-1))
          ((cobarDifferential G Δ 0).comp (TensorAlgebra.ι ℚ)) W ∧
      bLift ∈ 𝒜 1 ∧ x ∈ 𝒜 1 ∧ y ∈ 𝒜 2 ∧
      dA x = y ∧ bLift * bLift = y ∧ x * x = y ∧
      DGAlgHom.IsTrivialFibration p ∧
      p bLift = TrivSqZeroExt.inr 1 ∧ p x = 0 ∧ p y = 0 ∧
      g (TensorAlgebra.ι ℚ 1) = TrivSqZeroExt.inr 1 ∧
      ¬ ∃ g' : DGAlgHom hC.isDGAlgebra_cobarDifferential hA, p.comp g' = g := by
  -- Step 1: Build the group-like coalgebra `(ℚ, Δ(1) = 1 ⊗ 1, d = 0)` and verify `d(ι 1) = (ι 1)²`.
  let G : InternalGrading ℚ ℚ ℤ := InternalGrading.ofDecomposition (trivialGrading ℚ ℚ)
  let Δ : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ := (TensorProduct.lid ℚ ℚ).symm.toLinearMap
  have hΔ_apply : ∀ q : ℚ, Δ q = (1 : ℚ) ⊗ₜ[ℚ] q := fun _ ↦ rfl
  have hC : IsNonCounitalDGCoalgebra G Δ 0 :=
    { coassoc := by ext; simp [hΔ_apply]
      isHomogeneous_comul := LinearMap.isHomogeneous_def.mpr fun k q hq ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [add_zero, hΔ_apply]
          simpa using G.tmul_mem_tensorProduct G (by simp [G] : (1 : ℚ) ∈ G.piece 0) hq
        · rw [show q = 0 by simpa [G, hk0] using hq]; simp
      map_mem := fun _ ↦ zero_mem _, sq_zero := fun _ ↦ rfl
      comul_differential := by ext; simp }
  have hcobar_ι1 : cobarDifferential G Δ 0 (TensorAlgebra.ι ℚ 1) =
      TensorAlgebra.ι ℚ 1 * TensorAlgebra.ι ℚ 1 := by
    rw [cobarDifferential_ι, hΔ_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
      G.koszulTwist_apply_of_mem_zero (by simp [G] : (1 : ℚ) ∈ G.piece 0) 1, LinearMap.mul'_apply,
      LinearMap.zero_apply, map_zero, sub_zero]
  -- Step 2: Construct `g : Ω(ℚ) → ℚ[b]/(b²)` sending `ι 1 ↦ b`.
  let p := FourDimQAlg.proj
  have hp_tf : DGAlgHom.IsTrivialFibration p := FourDimQAlg.proj_isTrivialFibration
  let gGrad : tensorAlgebraPiece (G.shift (-1)) →ₐᵍ[ℚ] sqZeroPiece ℚ 1 :=
    tensorAlgebraGradedLift (G.shift (-1)) (sqZeroPiece ℚ 1) (TrivSqZeroExt.inrHom ℚ ℚ)
      (LinearMap.isHomogeneous_def.mpr fun k q hq ↦ by
        rw [add_zero]; rw [InternalGrading.shift_piece] at hq
        rcases eq_or_ne k 1 with rfl | hk1; · rw [mem_sqZeroPiece_deg one_ne_zero]; rfl
        have hk0 : k + -1 ≠ 0 := by omega
        rw [show q = 0 by simpa [G, hk0] using hq]; simp)
  have hg_d : ∀ z : TensorAlgebra ℚ ℚ, (0 : TrivSqZeroExt ℚ ℚ →ₗ[ℚ] _) (gGrad z) =
      gGrad (cobarDifferential G Δ 0 z) := fun z ↦ by
    symm; change gGrad (cobarDifferential G Δ 0 z) = 0
    rw [cobarDifferential_eq_tensorAlgebraDerivation]
    induction z using TensorAlgebra.induction with
    | algebraMap _ => simp
    | ι q =>
      have hq : TensorAlgebra.ι ℚ q = q • TensorAlgebra.ι ℚ 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      have hg1 : gGrad (TensorAlgebra.ι ℚ 1) = TrivSqZeroExt.inr 1 := by simp [gGrad]
      rw [tensorAlgebraDerivation_ι, LinearMap.comp_apply, hq, map_smul, hcobar_ι1,
        Algebra.smul_def, map_mul, map_mul, hg1, TrivSqZeroExt.inr_mul_inr, mul_zero]
    | add _ _ hx hy => simp [map_add, hx, hy]
    | mul _ _ hx hy =>
      rw [tensorAlgebraDerivation_mul, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero,
        add_zero]
  let g : DGAlgHom hC.isDGAlgebra_cobarDifferential (isDGAlgebra_zero (sqZeroPiece ℚ 1)) :=
    ⟨gGrad, hg_d⟩
  -- Step 3: Rule out any lift `g' : Ω(ℚ) → FourDimQAlg` via `(2λ - 1)² + 3 = 0` over `ℚ`.
  have hno_lift :
      ¬ ∃ g' : DGAlgHom hC.isDGAlgebra_cobarDifferential FourDimQAlg.isDGAlgebra,
          p.comp g' = g := by
    rintro ⟨g', hg'⟩
    let w : FourDimQAlg := g' (TensorAlgebra.ι ℚ 1)
    have hι1 : TensorAlgebra.ι ℚ (1 : ℚ) ∈ tensorAlgebraPiece (G.shift (-1)) 1 :=
      ι_mem_tensorAlgebraPiece (G.shift (-1)) (by simp [G])
    obtain ⟨hw0, hw3⟩ : w.v 0 = 0 ∧ w.v 3 = 0 := GradedFunLike.map_mem g' hι1
    have hpw : p w = TrivSqZeroExt.inr 1 := by
      simpa [g, gGrad, w] using congrArg (fun φ : DGAlgHom _ _ ↦ φ (TensorAlgebra.ι ℚ 1)) hg'
    have hw1 : w.v 1 = 1 := by simpa [p, FourDimQAlg.proj] using congrArg TrivSqZeroExt.snd hpw
    have hdw : FourDimQAlg.diff w = w * w :=
      (g'.map_d (TensorAlgebra.ι ℚ 1)).trans ((congrArg g' hcobar_ι1).trans (map_mul g' _ _))
    have hcy : w.v 2 = 1 + w.v 2 * w.v 2 := by
      have h := congrArg (fun u ↦ u.v 3) hdw
      simp only [FourDimQAlg.diff, LinearMap.coe_mk, AddHom.coe_mk, FourDimQAlg.v_mul,
        Matrix.cons_val, hw0, hw3, hw1] at h
      linarith
    have hsq : (2 * w.v 2 - 1) * (2 * w.v 2 - 1) + 3 = 0 := by
      calc
        (2 * w.v 2 - 1) * (2 * w.v 2 - 1) + 3 = 4 * (1 + w.v 2 * w.v 2 - w.v 2) := by ring
        _ = 4 * 0 := by rw [← hcy, sub_self]
        _ = 0 := mul_zero 4
    exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by norm_num)) hsq
  -- Step 4: Conclude that `W` cannot satisfy `IsTriangulatedSemifree` and pack witnesses.
  let W : ℕ → Submodule ℚ ℚ := weightZeroFiltration ℚ ℚ
  have hW_int : DirectSum.IsInternal W := isInternal_weightZeroFiltration ℚ ℚ
  have hW_hom := component_mem_weightZeroFiltration G
  have hW_proj : ∀ (n : ℕ) (k : ℤ), Module.Projective ℚ ↥(W n ⊓ G.piece k) :=
    fun _ _ ↦ Module.Projective.of_free
  have hnot_sf : ¬ IsTriangulatedSemifree (G.shift (-1))
      ((cobarDifferential G Δ 0).comp (TensorAlgebra.ι ℚ)) W := fun _ ↦ by
    let fΩ := (cobarDifferential G Δ 0).comp (TensorAlgebra.ι ℚ)
    have heq : cobarDifferential G Δ 0 = tensorAlgebraDerivation (G.shift (-1)) fΩ :=
      cobarDifferential_eq_tensorAlgebraDerivation G Δ 0
    have hD : IsDGAlgebra (tensorAlgebraPiece (G.shift (-1)))
        (tensorAlgebraDerivation (G.shift (-1)) fΩ) :=
      heq ▸ hC.isDGAlgebra_cobarDifferential
    let gDer : DGAlgHom hD (isDGAlgebra_zero (sqZeroPiece ℚ 1)) :=
      { toGradedAlgHom := g.toGradedAlgHom, map_d' z := by rw [← heq]; exact g.map_d z }
    obtain ⟨g'Der, hg'Der⟩ := IsTriangulatedSemifree.exists_lift_dgAlgHom (W := W) hp_tf gDer
    refine hno_lift ⟨{ toGradedAlgHom := g'Der.toGradedAlgHom
                       map_d' z := by rw [heq]; exact g'Der.map_d z }, ?_⟩
    apply DGAlgHom.ext; intro z
    simpa only [DGAlgHom.comp_apply, DGAlgHom.coe_mk, DGAlgHom.coe_toGradedAlgHom, gDer] using
      congrArg (fun φ : DGAlgHom hD _ ↦ φ z) hg'Der
  refine ⟨G, Δ, hC, W, FourDimQAlg, inferInstance, inferInstance, inferInstance,
    FourDimQAlg.piece, inferInstance, FourDimQAlg.diff, FourDimQAlg.isDGAlgebra,
    sqZeroPiece ℚ 1, inferInstance, p, g, ⟨![0, 1, 0, 0]⟩, ⟨![0, 0, 1, 0]⟩, ⟨![0, 0, 0, 1]⟩,
    by simp [G], hcobar_ι1, hW_int, fun n {_} hc k ↦ hW_hom n hc k, hW_proj,
    fun _ _ _ ↦ zero_mem _, hnot_sf,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    by ext i; fin_cases i <;> simp [FourDimQAlg.diff],
    by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp,
    hp_tf, by ext <;> simp [p, FourDimQAlg.proj], by ext <;> simp [p, FourDimQAlg.proj],
    by ext <;> simp [p, FourDimQAlg.proj], by simp [g, gGrad], hno_lift⟩

/-- Nontrivial positive witness for `IsTriangulatedSemifree`: `TensorAlgebra ℤ ℤ` concentrated in
degree `0` and weight `0` with zero differential is triangulated semifree. -/
theorem exists_nontrivial_isTriangulatedSemifree :
    ∃ (G : InternalGrading ℤ ℤ ℤ) (f : ℤ →ₗ[ℤ] TensorAlgebra ℤ ℤ) (W : ℕ → Submodule ℤ ℤ),
      Nontrivial ℤ ∧ IsTriangulatedSemifree G f W := by
  let G : InternalGrading ℤ ℤ ℤ := InternalGrading.ofDecomposition (trivialGrading ℤ ℤ)
  let W : ℕ → Submodule ℤ ℤ := weightZeroFiltration ℤ ℤ
  have hproj00 : Module.Projective ℤ ↥(W 0 ⊓ G.piece 0) :=
    Module.Projective.of_equiv'
      ({ toFun := fun z ↦ ⟨z, trivial, by simp [G]⟩, invFun := fun x ↦ x.1,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : ℤ ≃ₗ[ℤ] ↥(W 0 ⊓ G.piece 0))
  exact ⟨G, 0, W, inferInstance,
    ⟨isInternal_weightZeroFiltration ℤ ℤ,
      fun n {_} hm k ↦ component_mem_weightZeroFiltration G n hm k,
      projective_weightZeroFiltration hproj00,
      fun _ _ _ ↦ zero_mem _⟩⟩

/-- Nontrivial negative separation witness for `DGAlgHom.IsQuasiIso` and
`DGAlgHom.IsTrivialFibration`: the surjective augmentation `ℚ[b]/(b²) → ℚ` (with `deg b = 1` and
zero differentials) is surjective on nontrivial DG algebras, yet is neither a quasi-isomorphism nor
a trivial fibration. -/
theorem exists_nontrivial_not_isQuasiIso :
    ∃ (𝒜 : ℤ → Submodule ℚ (TrivSqZeroExt ℚ ℚ)) (inst𝒜 : GradedAlgebra 𝒜)
      (p : @DGAlgHom ℚ (TrivSqZeroExt ℚ ℚ) ℚ _ _ _ _ _ 𝒜 (trivialGrading ℚ ℚ) inst𝒜 _ 0 0
        (@isDGAlgebra_zero ℚ _ _ _ _ 𝒜 inst𝒜) (isDGAlgebra_zero (trivialGrading ℚ ℚ))),
      Nontrivial (TrivSqZeroExt ℚ ℚ) ∧ Nontrivial ℚ ∧
        Function.Surjective p ∧ ¬ DGAlgHom.IsQuasiIso p ∧
        ¬ DGAlgHom.IsTrivialFibration p := by
  let pGrad : sqZeroPiece ℚ 1 →ₐᵍ[ℚ] trivialGrading ℚ ℚ :=
    { toAlgHom := TrivSqZeroExt.fstHom ℚ ℚ ℚ
      map_mem := fun {k z} hz ↦ by
        rcases eq_or_ne k 0 with rfl | hk0; · simp
        rcases eq_or_ne k 1 with rfl | hk1
        · simpa [hk0] using (mem_sqZeroPiece_deg one_ne_zero).mp hz
        simp [(Submodule.eq_bot_iff _).mp (sqZeroPiece_eq_bot hk0 hk1) z hz] }
  let p : DGAlgHom (isDGAlgebra_zero (sqZeroPiece ℚ 1))
      (isDGAlgebra_zero (trivialGrading ℚ ℚ)) := { toGradedAlgHom := pGrad, map_d' _ := rfl }
  have hp_surj : Function.Surjective p := fun q ↦ ⟨TrivSqZeroExt.inl q, rfl⟩
  have hnot_qi : ¬ DGAlgHom.IsQuasiIso p := by
    rw [DGAlgHom.isQuasiIso_iff]; rintro ⟨hinj, -⟩
    let z : (isDGAlgebra_zero (sqZeroPiece ℚ 1)).cycles :=
      ⟨TrivSqZeroExt.inr 1, (isDGAlgebra_zero _).mem_cycles.mpr rfl⟩
    let c := Ideal.Quotient.mk (isDGAlgebra_zero (sqZeroPiece ℚ 1)).boundaries.asIdeal z
    have hmap : p.cohomologyMap c = p.cohomologyMap 0 := by
      rw [map_zero, DGAlgHom.cohomologyMap_mk, (isDGAlgebra_zero _).quotientMk_eq_zero_iff,
        boundaries_isDGAlgebra_zero, TwoSidedIdeal.mem_bot]
      apply Subtype.ext; rw [DGAlgHom.cyclesMap_apply_coe]; rfl
    have hc0 : c = 0 := hinj hmap
    rw [(isDGAlgebra_zero _).quotientMk_eq_zero_iff, boundaries_isDGAlgebra_zero,
      TwoSidedIdeal.mem_bot] at hc0
    exact one_ne_zero (congrArg (fun w : (isDGAlgebra_zero (sqZeroPiece ℚ 1)).cycles ↦
      (w : TrivSqZeroExt ℚ ℚ).snd) hc0)
  exact ⟨sqZeroPiece ℚ 1, inferInstance, p, inferInstance, inferInstance, hp_surj, hnot_qi,
    fun htf ↦ hnot_qi htf.isQuasiIso⟩

end SharpnessAndWitnesses

end PaperLib.Algebra.DifferentialGraded
