module

public import PaperLib.NumberTheory.HermitianLattices.SymplecticHyperbolicPair
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic Witt Extension, Group Order, and Gross Even-Degree Motive Point Counts

Builds on `SymplecticHyperbolicPair` to prove symplectic Witt extension (transitivity of
$\mathrm{Sp}_{2n}(F)$ on hyperbolic pairs) and the stabilizer isomorphism
$\mathrm{Stab}_{\mathrm{Sp}_{2n}(F)}(e, f) \cong \mathrm{Sp}_{2(n-1)}(F)$, derives the closed-form
group order $|\mathrm{Sp}_{2n}(\mathbb{F}_q)| = q^{n^2}\prod_{j=1}^n (q^{2j} - 1)$ and Gross's
even-degree motive rational density $\prod_{j=1}^n (1 - q^{-2j})$ in $\mathbb{Q}$, proves the
universal low-rank isomorphism $\mathrm{Sp}_2(F) \cong \mathrm{SL}_2(F)$ over any commutative ring
together with concrete finite-field evaluations, and establishes the odd-dimensional degeneracy
obstruction for alternating forms in all characteristics.

## Main declarations

- `NumberTheory.HermitianLattices.exists_smul_stdHyperbolicPair_eq`,
  `NumberTheory.HermitianLattices.isPretransitive_finiteSymplecticSubgroup_hyperbolicPairSet`,
  `NumberTheory.HermitianLattices.stabilizerStdHyperbolicPairMulEquiv`,
  `NumberTheory.HermitianLattices.stabilizerHyperbolicPairMulEquiv`:
  symplectic Witt extension, transitive action on hyperbolic pairs, and stabilizer isomorphism.
- `NumberTheory.HermitianLattices.card_finiteSymplecticSubgroup`,
  `NumberTheory.HermitianLattices.card_finiteSymplecticSubgroupFin2n`,
  `NumberTheory.HermitianLattices.grossSymplecticDegree`,
  `NumberTheory.HermitianLattices.sum_grossSymplecticTangentDim`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_finiteSymplecticSubgroup`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_finiteSymplecticSubgroupFin2n`:
  exact order of $\mathrm{Sp}_{2n}(\mathbb{F}_q)$ and Gross motive rational density.
- `NumberTheory.HermitianLattices.stdSymplecticForm_mulVec_fin_one`,
  `NumberTheory.HermitianLattices.finiteSymplecticSubgroupOneMulEquivSL2`,
  `NumberTheory.HermitianLattices.card_finiteSymplecticSubgroup_zmod_two_one`,
  `NumberTheory.HermitianLattices.card_finiteSymplecticSubgroup_zmod_three_one`,
  `NumberTheory.HermitianLattices.card_finiteSymplecticSubgroup_zmod_two_two`:
  $\mathrm{Sp}_2(F) \cong \mathrm{SL}_2(F)$ over any commutative ring and concrete finite-field
  witnesses.
- `NumberTheory.HermitianLattices.not_nondegenerate_of_isAlt_odd`,
  `NumberTheory.HermitianLattices.not_nondegenerate_of_skew_odd`,
  `NumberTheory.HermitianLattices.exists_skew_nondegenerate_zmod_two_fin_one`:
  odd-dimensional degeneracy and characteristic-two sharpness.

## Source correspondence

- B. H. Gross, *On the motive of a reductive group*, Invent. Math. **130** (1997), 287--313,
  Sections 1--2.
- E. Artin, *Geometric Algebra*, Interscience Publishers (1957), Chapter III.
- L. C. Grove, *Classical Groups and Geometric Algebra*, Amer. Math. Soc. (2002), Chapter 3.
-/

@[expose] public section

open Finset Matrix
open scoped NumberTheory.HermitianLattices

namespace NumberTheory.HermitianLattices

attribute [local instance] instMulActionFiniteSymplecticSubgroupHyperbolicPairSet

/-! ### 1. Symplectic Witt extension and stabilizer isomorphism -/

/-- Symplectic Witt extension for hyperbolic pairs: every `p : hyperbolicPairSet F (m + 1)` over a
field is in the `finiteSymplecticSubgroup F (m + 1)`-orbit of `stdHyperbolicPair F m`
(\label{thm:hl-witt-stabilizer}). -/
theorem exists_smul_stdHyperbolicPair_eq {F : Type*} [Field F] (m : ℕ)
    (p : hyperbolicPairSet F (m + 1)) :
    ∃ g : finiteSymplecticSubgroup F (m + 1), g • stdHyperbolicPair F m = p := by
  have hp : stdSymplecticForm p.1.1 p.1.2 = 1 := mem_hyperbolicPairSet_iff.mp p.2
  obtain ⟨ψ⟩ := orthogonal_hyperbolicPair_isometryEquiv (Nat.succ_pos m) p.2
  let id1 := LinearMap.BilinForm.IsometryEquiv.refl (stdSymplecticForm (F := F) (n := 1))
  let Θ : (stdSymplecticForm (F := F) (n := m + 1)).IsometryEquiv
      (stdSymplecticForm (F := F) (n := m + 1)) :=
    (stdSymplecticSuccIsometryEquiv F m).symm.trans
      ((orthSumIsometryCongr id1 ψ.symm).trans
        (hyperbolicPlaneIsometryEquiv isAlt_stdSymplecticForm hp).symm)
  refine ⟨symplecticGroupOfIsometryEquiv Θ, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [smul_hyperbolicPairSet_fst, stdHyperbolicPair_fst, symplecticGroupOfIsometryEquiv_mulVec]
    have hz : ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inl 0) 1)).2 = 0 := by
      ext y
      rcases y with i | i
      · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inl]
        exact Pi.single_eq_of_ne (fun h ↦ Fin.succ_ne_zero i (Sum.inl.inj h)) 1
      · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inr]
        simp
    change (hyperbolicPlaneIsometryEquiv isAlt_stdSymplecticForm hp).symm
      (orthSumIsometryCongr id1 ψ.symm
        ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inl 0) 1))) = p.1.1
    rw [orthSumIsometryCongr_apply, hz, map_zero, hyperbolicPlaneIsometryEquiv_symm_apply]
    change (((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inl 0) 1)).1 (.inl 0) • p.1.1 +
      ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inl 0) 1)).1 (.inr 0) • p.1.2) +
      0 = p.1.1
    simp
  · rw [smul_hyperbolicPairSet_snd, stdHyperbolicPair_snd, symplecticGroupOfIsometryEquiv_mulVec]
    have hz : ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inr 0) 1)).2 = 0 := by
      ext y
      rcases y with i | i
      · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inl]
        simp
      · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inr]
        exact Pi.single_eq_of_ne (fun h ↦ Fin.succ_ne_zero i (Sum.inr.inj h)) 1
    change (hyperbolicPlaneIsometryEquiv isAlt_stdSymplecticForm hp).symm
      (orthSumIsometryCongr id1 ψ.symm
        ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inr 0) 1))) = p.1.2
    rw [orthSumIsometryCongr_apply, hz, map_zero, hyperbolicPlaneIsometryEquiv_symm_apply]
    change (((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inr 0) 1)).1 (.inl 0) • p.1.1 +
      ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inr 0) 1)).1 (.inr 0) • p.1.2) +
      0 = p.1.2
    simp

/-- `finiteSymplecticSubgroup F n` acts transitively on `hyperbolicPairSet F n` over any field `F`
(\label{thm:hl-witt-stabilizer}). -/
theorem isPretransitive_finiteSymplecticSubgroup_hyperbolicPairSet
    (F : Type*) [Field F] (n : ℕ) :
    MulAction.IsPretransitive (finiteSymplecticSubgroup F n) (hyperbolicPairSet F n) := by
  refine ⟨fun p q ↦ ?_⟩
  rcases n with _ | m
  · have hp : stdSymplecticForm p.1.1 p.1.2 = 1 := p.2
    rw [stdSymplecticForm_apply] at hp
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp
    exact absurd hp zero_ne_one
  · obtain ⟨gp, hgp⟩ := exists_smul_stdHyperbolicPair_eq m p
    obtain ⟨gq, hgq⟩ := exists_smul_stdHyperbolicPair_eq m q
    exact ⟨gq * gp⁻¹, by rw [mul_smul, ← hgp, inv_smul_smul, hgq]⟩

private lemma succSplit_decomp {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin (m + 1) ⊕ Fin (m + 1) → F) :
    w = w (.inl 0) • Pi.single (.inl 0) 1 + w (.inr 0) • Pi.single (.inr 0) 1 +
      stdSymplecticSuccIsometryEquiv F m (0, ((stdSymplecticSuccIsometryEquiv F m).symm w).2) := by
  ext x
  rcases x with j | j
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp [show (Sum.inl i.succ : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl 0 from
        fun h ↦ Fin.succ_ne_zero i (Sum.inl.inj h)]
  · refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp [show (Sum.inr i.succ : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr 0 from
        fun h ↦ Fin.succ_ne_zero i (Sum.inr.inj h)]

private lemma stab_mulVec_zero_coords {F : Type*} [CommRing F] {m : ℕ}
    {k : finiteSymplecticSubgroup F (m + 1)}
    (hke : k.1.1 *ᵥ Pi.single (.inl 0) 1 = Pi.single (.inl 0) 1)
    (hkf : k.1.1 *ᵥ Pi.single (.inr 0) 1 = Pi.single (.inr 0) 1)
    (u : Fin m ⊕ Fin m → F) :
    k.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u) =
      stdSymplecticSuccIsometryEquiv F m
        (0, ((stdSymplecticSuccIsometryEquiv F m).symm
          (k.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u))).2) := by
  set v := k.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u)
  have hv_inl : v (.inl 0) = 0 := by
    rw [← stdSymplecticForm_right_single_inr v 0, ← hkf, k.2,
      stdSymplecticForm_right_single_inr, stdSymplecticSuccIsometryEquiv_inl_zero]
    rfl
  have hv_inr : v (.inr 0) = 0 := neg_eq_zero.mp (by
    rw [← stdSymplecticForm_right_single_inl v 0, ← hke, k.2,
      stdSymplecticForm_right_single_inl, stdSymplecticSuccIsometryEquiv_inr_zero]
    exact neg_zero)
  conv_lhs => rw [succSplit_decomp v]
  rw [hv_inl, hv_inr, zero_smul, zero_smul, add_zero, zero_add]

/-- Block-diagonal linear automorphism lifting `h ∈ GL(Fin m ⊕ Fin m, F)` to dimension `2(m + 1)`
by acting trivially on the first hyperbolic plane (\label{thm:hl-witt-stabilizer}). -/
def liftSuccLinearEquiv {F : Type*} [CommRing F] {m : ℕ}
    (h : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) F) :
    (Fin (m + 1) ⊕ Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) ⊕ Fin (m + 1) → F) :=
  (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.symm.trans
    (((LinearEquiv.refl F _).prodCongr (glToLinearEquiv F m h)).trans
      (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv)

@[scoped simp]
theorem liftSuccLinearEquiv_apply {F : Type*} [CommRing F] {m : ℕ}
    (h : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) F) (v : Fin (m + 1) ⊕ Fin (m + 1) → F) :
    liftSuccLinearEquiv h v = stdSymplecticSuccIsometryEquiv F m
      (((stdSymplecticSuccIsometryEquiv F m).symm v).1,
       h.1 *ᵥ ((stdSymplecticSuccIsometryEquiv F m).symm v).2) := rfl

/-- Block-diagonal group homomorphism embedding `Sp_{2m}(F)` into the stabilizer of
`stdHyperbolicPair F m` in `Sp_{2(m+1)}(F)` (\label{thm:hl-witt-stabilizer}). -/
def embedStabilizerStdHyperbolicPair (F : Type*) [CommRing F] (m : ℕ) :
    finiteSymplecticSubgroup F m →*
      MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) (stdHyperbolicPair F m) where
  toFun h :=
    ⟨⟨(glToLinearEquiv F (m + 1)).symm (liftSuccLinearEquiv h.1),
      mem_finiteSymplecticSubgroup_iff.mpr fun u v ↦ by
        rw [glToLinearEquiv_symm_mulVec, glToLinearEquiv_symm_mulVec,
          liftSuccLinearEquiv_apply, liftSuccLinearEquiv_apply]
        let p := (stdSymplecticSuccIsometryEquiv F m).symm u
        let q := (stdSymplecticSuccIsometryEquiv F m).symm v
        have hu : u = stdSymplecticSuccIsometryEquiv F m p :=
          ((stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.right_inv u).symm
        have hv : v = stdSymplecticSuccIsometryEquiv F m q :=
          ((stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.right_inv v).symm
        rw [(stdSymplecticSuccIsometryEquiv F m).map_app (q.1, h.1.1 *ᵥ q.2) (p.1, h.1.1 *ᵥ p.2),
          orthSumBilin_apply]
        dsimp only []
        rw [mem_finiteSymplecticSubgroup_iff.mp h.2 p.2 q.2]
        conv_rhs => rw [hu, hv, (stdSymplecticSuccIsometryEquiv F m).map_app q p]
        rfl⟩, by
      rw [MulAction.mem_stabilizer_iff]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rw [smul_hyperbolicPairSet_fst, stdHyperbolicPair_fst, glToLinearEquiv_symm_mulVec,
          liftSuccLinearEquiv_apply]
        have hz : ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inl 0) 1)).2 = 0 := by
          ext y
          rcases y with k | k
          · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inl]
            exact Pi.single_eq_of_ne (fun hc ↦ Fin.succ_ne_zero k (Sum.inl.inj hc)) 1
          · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inr]
            simp
        rw [hz, Matrix.mulVec_zero, ← hz, Prod.mk.eta]
        exact (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.right_inv _
      · rw [smul_hyperbolicPairSet_snd, stdHyperbolicPair_snd, glToLinearEquiv_symm_mulVec,
          liftSuccLinearEquiv_apply]
        have hz : ((stdSymplecticSuccIsometryEquiv F m).symm (Pi.single (.inr 0) 1)).2 = 0 := by
          ext y
          rcases y with k | k
          · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inl]
            simp
          · rw [stdSymplecticSuccIsometryEquiv_symm_snd_inr]
            exact Pi.single_eq_of_ne (fun hc ↦ Fin.succ_ne_zero k (Sum.inr.inj hc)) 1
        rw [hz, Matrix.mulVec_zero, ← hz, Prod.mk.eta]
        exact (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.right_inv _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply (glToLinearEquiv F (m + 1)).injective
    dsimp only [Subgroup.coe_one]
    rw [map_one, MulEquiv.apply_symm_apply]
    ext v x
    rw [liftSuccLinearEquiv_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec,
      Prod.mk.eta]
    exact congrFun ((stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.right_inv v) x
  map_mul' h₁ h₂ := by
    apply Subtype.ext
    apply Subtype.ext
    apply (glToLinearEquiv F (m + 1)).injective
    dsimp only [Subgroup.coe_mul]
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    ext v x
    change liftSuccLinearEquiv (h₁.1 * h₂.1) v x =
      liftSuccLinearEquiv h₁.1 (liftSuccLinearEquiv h₂.1 v) x
    have hleft := (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.left_inv
      (((stdSymplecticSuccIsometryEquiv F m).symm v).1,
       h₂.1.1 *ᵥ ((stdSymplecticSuccIsometryEquiv F m).symm v).2)
    change (stdSymplecticSuccIsometryEquiv F m).symm
      (stdSymplecticSuccIsometryEquiv F m _) = _ at hleft
    rw [liftSuccLinearEquiv_apply, liftSuccLinearEquiv_apply, liftSuccLinearEquiv_apply,
      hleft, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Group isomorphism between the stabilizer of `stdHyperbolicPair F m` in `Sp_{2(m+1)}(F)` and
`Sp_{2m}(F)` over any commutative ring (\label{thm:hl-witt-stabilizer}). -/
noncomputable def stabilizerStdHyperbolicPairMulEquiv (F : Type*) [CommRing F] (m : ℕ) :
    MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) (stdHyperbolicPair F m) ≃*
      finiteSymplecticSubgroup F m :=
  (MulEquiv.ofBijective (embedStabilizerStdHyperbolicPair F m) ⟨by
    intro h₁ h₂ heq
    apply Subtype.ext
    apply (glToLinearEquiv F m).injective
    ext u x
    have hm := congrArg
      (fun k : MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) (stdHyperbolicPair F m) ↦
        ((stdSymplecticSuccIsometryEquiv F m).symm
          (k.1.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u))).2 x) heq
    dsimp only [embedStabilizerStdHyperbolicPair, MonoidHom.coe_mk, OneHom.coe_mk] at hm
    have hleft0 : (stdSymplecticSuccIsometryEquiv F m).symm
        (stdSymplecticSuccIsometryEquiv F m (0, u)) = (0, u) :=
      (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.left_inv (0, u)
    have hleft1 : ∀ v : Fin m ⊕ Fin m → F, (stdSymplecticSuccIsometryEquiv F m).symm
        (stdSymplecticSuccIsometryEquiv F m (0, v)) = (0, v) :=
      fun v ↦ (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.left_inv (0, v)
    rw [glToLinearEquiv_symm_mulVec, glToLinearEquiv_symm_mulVec,
      liftSuccLinearEquiv_apply, liftSuccLinearEquiv_apply, hleft0, hleft1, hleft1] at hm
    exact hm, by
    intro g
    have hleft0 : ∀ v : Fin m ⊕ Fin m → F, (stdSymplecticSuccIsometryEquiv F m).symm
        (stdSymplecticSuccIsometryEquiv F m (0, v)) = (0, v) :=
      fun v ↦ (stdSymplecticSuccIsometryEquiv F m).toLinearEquiv.left_inv (0, v)
    have hg_stab : g.1 • stdHyperbolicPair F m = stdHyperbolicPair F m := g.2
    have hge : g.1.1.1 *ᵥ Pi.single (.inl 0) 1 = Pi.single (.inl 0) 1 :=
      congrArg (fun p ↦ p.1.1) hg_stab
    have hgf : g.1.1.1 *ᵥ Pi.single (.inr 0) 1 = Pi.single (.inr 0) 1 :=
      congrArg (fun p ↦ p.1.2) hg_stab
    have hginv_stab : g.1⁻¹ • stdHyperbolicPair F m = stdHyperbolicPair F m :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ g.2)
    have hginve : g.1⁻¹.1.1 *ᵥ Pi.single (.inl 0) 1 = Pi.single (.inl 0) 1 :=
      congrArg (fun p ↦ p.1.1) hginv_stab
    have hginvf : g.1⁻¹.1.1 *ᵥ Pi.single (.inr 0) 1 = Pi.single (.inr 0) 1 :=
      congrArg (fun p ↦ p.1.2) hginv_stab
    let tailIso : (stdSymplecticForm (F := F) (n := m)).IsometryEquiv
        (stdSymplecticForm (F := F) (n := m)) :=
      { toFun := fun u ↦ ((stdSymplecticSuccIsometryEquiv F m).symm
          (g.1.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u))).2
        map_add' := fun u v ↦ by
          have hadd : stdSymplecticSuccIsometryEquiv F m (0, u + v) =
              stdSymplecticSuccIsometryEquiv F m (0, u) +
                stdSymplecticSuccIsometryEquiv F m (0, v) := by
            rw [← map_add]
            simp
          rw [hadd, Matrix.mulVec_add, map_add]
          rfl
        map_smul' := fun c u ↦ by
          have hsmul : stdSymplecticSuccIsometryEquiv F m (0, c • u) =
              c • stdSymplecticSuccIsometryEquiv F m (0, u) := by
            rw [← map_smul]
            simp
          rw [hsmul, Matrix.mulVec_smul, map_smul]
          rfl
        invFun := fun u ↦ ((stdSymplecticSuccIsometryEquiv F m).symm
          (g.1⁻¹.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u))).2
        left_inv := fun u ↦ by
          dsimp only []
          rw [← stab_mulVec_zero_coords hge hgf u, Matrix.mulVec_mulVec,
            show g.1⁻¹.1.1 * g.1.1.1 = 1 from congrArg Units.val (inv_mul_cancel g.1.1),
            Matrix.one_mulVec, hleft0 u]
        right_inv := fun u ↦ by
          dsimp only []
          rw [← stab_mulVec_zero_coords hginve hginvf u, Matrix.mulVec_mulVec,
            show g.1.1.1 * g.1⁻¹.1.1 = 1 from congrArg Units.val (mul_inv_cancel g.1.1),
            Matrix.one_mulVec, hleft0 u]
        map_app' := fun u v ↦ by
          have h1 := (stdSymplecticSuccIsometryEquiv F m).map_app
            (0, ((stdSymplecticSuccIsometryEquiv F m).symm
              (g.1.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, v))).2)
            (0, ((stdSymplecticSuccIsometryEquiv F m).symm
              (g.1.1.1 *ᵥ stdSymplecticSuccIsometryEquiv F m (0, u))).2)
          rw [← stab_mulVec_zero_coords hge hgf u, ← stab_mulVec_zero_coords hge hgf v,
            g.1.2, (stdSymplecticSuccIsometryEquiv F m).map_app (0, v) (0, u),
            orthSumBilin_apply, orthSumBilin_apply] at h1
          dsimp only [] at h1
          rw [stdSymplecticForm_self, zero_add, zero_add] at h1
          exact h1.symm }
    refine ⟨symplecticGroupOfIsometryEquiv tailIso, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (glToLinearEquiv F (m + 1)).injective
    dsimp only [embedStabilizerStdHyperbolicPair, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [MulEquiv.apply_symm_apply]
    ext w x
    change liftSuccLinearEquiv (symplecticGroupOfIsometryEquiv tailIso).1 w x = (g.1.1.1 *ᵥ w) x
    rw [liftSuccLinearEquiv_apply, symplecticGroupOfIsometryEquiv_mulVec]
    have hw_rhs : g.1.1.1 *ᵥ w =
        w (.inl 0) • Pi.single (.inl 0) 1 + w (.inr 0) • Pi.single (.inr 0) 1 +
          stdSymplecticSuccIsometryEquiv F m
            (0, tailIso ((stdSymplecticSuccIsometryEquiv F m).symm w).2) := by
      conv_lhs => rw [succSplit_decomp w]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hge, hgf, stab_mulVec_zero_coords hge hgf]
      rfl
    rw [hw_rhs]
    rcases x with j | j
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp [show (Sum.inl i.succ : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl 0 from
          fun h ↦ Fin.succ_ne_zero i (Sum.inl.inj h)]
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp [show (Sum.inr i.succ : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr 0 from
          fun h ↦ Fin.succ_ne_zero i (Sum.inr.inj h)]⟩).symm

/-- For every hyperbolic pair `p ∈ hyperbolicPairSet F n` (`1 ≤ n`) over a field, its stabilizer
in `finiteSymplecticSubgroup F n` is isomorphic to `finiteSymplecticSubgroup F (n - 1)`
(\label{thm:hl-witt-stabilizer}). -/
noncomputable def stabilizerHyperbolicPairMulEquiv {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {p : (Fin n ⊕ Fin n → F) × (Fin n ⊕ Fin n → F)} (hp : p ∈ hyperbolicPairSet F n) :
    MulAction.stabilizer (finiteSymplecticSubgroup F n) (⟨p, hp⟩ : hyperbolicPairSet F n) ≃*
      finiteSymplecticSubgroup F (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    let pm : hyperbolicPairSet F (m + 1) := ⟨p, hp⟩
    let g := (exists_smul_stdHyperbolicPair_eq m pm).choose
    have hg : g • stdHyperbolicPair F m = pm :=
      (exists_smul_stdHyperbolicPair_eq m pm).choose_spec
    let conjStab :
        MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) pm ≃*
          MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) (stdHyperbolicPair F m) :=
      { toFun := fun k ↦
          ⟨g⁻¹ * k.1 * g, by
            rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, k.2, ← hg, inv_smul_smul]⟩
        invFun := fun k ↦
          ⟨g * k.1 * g⁻¹, by
            rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hg, inv_smul_smul, k.2]⟩
        left_inv := fun k ↦ Subtype.ext (by
          dsimp only []
          group)
        right_inv := fun k ↦ Subtype.ext (by
          dsimp only []
          group)
        map_mul' := fun k₁ k₂ ↦ Subtype.ext (by
          dsimp only [Subgroup.coe_mul]
          group) }
    exact conjStab.trans (stabilizerStdHyperbolicPairMulEquiv F m)

/-! ### 2. Exact group order and Gross even-degree motive point-count density -/

/-- In rank `0`, `finiteSymplecticSubgroup F 0` is the trivial group of order `1`
(\label{thm:hl-sp-order-motive}). -/
theorem card_finiteSymplecticSubgroup_zero (F : Type*) [CommRing F] :
    Nat.card (finiteSymplecticSubgroup F 0) = 1 := by
  have hsub : Subsingleton (finiteSymplecticSubgroup F 0) :=
    ⟨fun _ _ ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun i ↦
      Fin.elim0 (Sum.casesOn i id id))⟩
  exact @Nat.card_unique _ ⟨1⟩ hsub

/-- Orbit-stabilizer cardinality recurrence
$|\mathrm{Sp}_{2(m+1)}(F)| = |\mathcal{H}_{m+1}(F)| \cdot |\mathrm{Sp}_{2m}(F)|$
(\label{thm:hl-sp-order-motive}). -/
theorem card_finiteSymplecticSubgroup_succ (F : Type*) [Field F] (m : ℕ) :
    Nat.card (finiteSymplecticSubgroup F (m + 1)) =
      Nat.card (hyperbolicPairSet F (m + 1)) * Nat.card (finiteSymplecticSubgroup F m) := by
  let p₀ := stdHyperbolicPair F m
  let orbEquiv : MulAction.orbit (finiteSymplecticSubgroup F (m + 1)) p₀ ≃
      hyperbolicPairSet F (m + 1) :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, exists_smul_stdHyperbolicPair_eq m p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    Nat.card (finiteSymplecticSubgroup F (m + 1))
      = Nat.card (MulAction.orbit (finiteSymplecticSubgroup F (m + 1)) p₀ ×
          MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) p₀) :=
          (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
            (finiteSymplecticSubgroup F (m + 1)) p₀)).symm
    _ = Nat.card (MulAction.orbit (finiteSymplecticSubgroup F (m + 1)) p₀) *
          Nat.card (MulAction.stabilizer (finiteSymplecticSubgroup F (m + 1)) p₀) :=
          Nat.card_prod _ _
    _ = Nat.card (hyperbolicPairSet F (m + 1)) * Nat.card (finiteSymplecticSubgroup F m) := by
          rw [Nat.card_congr orbEquiv,
            Nat.card_congr (stabilizerStdHyperbolicPairMulEquiv F m).toEquiv]

/-- Closed-form order $|\mathrm{Sp}_{2n}(\mathbb{F}_q)| = q^{n^2} \prod_{j=1}^n (q^{2j} - 1)$
over any finite field (\label{thm:hl-sp-order-motive}). -/
theorem card_finiteSymplecticSubgroup (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (finiteSymplecticSubgroup F n) =
      Fintype.card F ^ (n ^ 2) *
        ∏ j ∈ Finset.Icc 1 n, (Fintype.card F ^ (2 * j) - 1) := by
  induction n with
  | zero =>
    rw [card_finiteSymplecticSubgroup_zero]
    simp
  | succ m ih =>
    rw [card_finiteSymplecticSubgroup_succ, card_hyperbolicPairSet F (Nat.succ_pos m), ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    have hexp : 2 * (m + 1) - 1 + m ^ 2 = (m + 1) ^ 2 := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      ring
    calc
      Fintype.card F ^ (2 * (m + 1) - 1) * (Fintype.card F ^ (2 * (m + 1)) - 1) *
          (Fintype.card F ^ (m ^ 2) * ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ (2 * j) - 1))
        = (Fintype.card F ^ (2 * (m + 1) - 1) * Fintype.card F ^ (m ^ 2)) *
            ((∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ (2 * j) - 1)) *
              (Fintype.card F ^ (2 * (m + 1)) - 1)) := by ring
      _ = Fintype.card F ^ ((m + 1) ^ 2) *
            ((∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ (2 * j) - 1)) *
              (Fintype.card F ^ (2 * (m + 1)) - 1)) := by rw [← pow_add, hexp]

/-- Closed-form order of the flat model `finiteSymplecticSubgroupFin2n F n` inside `GL_{2n}(F)`
(\label{thm:hl-sp-order-motive}). -/
theorem card_finiteSymplecticSubgroupFin2n (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (finiteSymplecticSubgroupFin2n F n) =
      Fintype.card F ^ (n ^ 2) *
        ∏ j ∈ Finset.Icc 1 n, (Fintype.card F ^ (2 * j) - 1) := by
  rw [← Nat.card_congr (finiteSymplecticSubgroupMulEquivFin2n F n).toEquiv,
    card_finiteSymplecticSubgroup]

/-- Strictly positive order $|\mathrm{Sp}_{2n}(\mathbb{F}_q)| > 0$ over any finite field
(\label{thm:hl-sp-order-motive}). -/
theorem card_finiteSymplecticSubgroup_pos (F : Type*) [Field F] [Finite F] (n : ℕ) :
    0 < Nat.card (finiteSymplecticSubgroup F n) := by
  have : Fintype F := Fintype.ofFinite F
  rw [card_finiteSymplecticSubgroup]
  refine Nat.mul_pos (pow_pos Fintype.card_pos _) (Finset.prod_pos fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h4 : 2 ≤ Fintype.card F ^ (2 * j) :=
    le_trans h2le (Nat.le_self_pow (by omega) (Fintype.card F))
  omega

/-- Fundamental invariant degrees $d_j = 2j$ ($1 \le j \le n$) of the reductive group
$\mathrm{Sp}_{2n}$ in Gross's motive $M_{\mathrm{Sp}_{2n}} = \bigoplus_{j=1}^n \mathbb{Q}(1 - 2j)$
(\label{thm:hl-sp-order-motive}). -/
def grossSymplecticDegree (j : ℕ) : ℕ :=
  2 * j

/-- The odd-sphere tangent-dimension sum $\sum_{j=1}^n (2 d_j - 1) = \sum_{j=1}^n (4j - 1)$
equals $\dim \mathrm{Sp}_{2n} = n(2n + 1)$ (\label{thm:hl-sp-order-motive}). -/
theorem sum_grossSymplecticTangentDim (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 * grossSymplecticDegree j - 1) = n * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, grossSymplecticDegree,
      show 2 * (2 * (m + 1)) - 1 = 4 * m + 3 by omega]
    ring

/-- Gross's rational point-count density identity
$|\mathrm{Sp}_{2n}(\mathbb{F}_q)| / q^{n(2n + 1)} = \prod_{j=1}^n (1 - q^{-2j})$ in `ℚ`
(\label{thm:hl-sp-order-motive}). -/
theorem gross_pointCount_density_finiteSymplecticSubgroup
    (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (finiteSymplecticSubgroup F n) : ℚ) /
        (Fintype.card F : ℚ) ^ (n * (2 * n + 1)) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (Fintype.card F : ℚ) ^ (-(2 * j : ℤ))) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  induction n with
  | zero =>
    rw [card_finiteSymplecticSubgroup_zero]
    simp
  | succ m ih =>
    rw [card_finiteSymplecticSubgroup_succ, card_hyperbolicPairSet F (Nat.succ_pos m),
      Finset.prod_Icc_succ_top (Nat.succ_pos m), ← ih]
    have h1le : 1 ≤ Fintype.card F ^ (2 * (m + 1)) := Nat.one_le_pow _ _ hq_pos
    have hzpow : (Fintype.card F : ℚ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) =
        ((Fintype.card F : ℚ) ^ (2 * (m + 1)))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [hzpow]
    have hexp_dim : (m + 1) * (2 * (m + 1) + 1) =
        (2 * (m + 1) - 1) + 2 * (m + 1) + m * (2 * m + 1) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      ring
    rw [hexp_dim, pow_add, pow_add, show 2 * m.succ - 1 = 2 * (m + 1) - 1 from rfl]
    push_cast [Nat.cast_sub h1le]
    field_simp [hq_ne]

/-- Gross's rational point-count density identity for `finiteSymplecticSubgroupFin2n F n`
(\label{thm:hl-sp-order-motive}). -/
theorem gross_pointCount_density_finiteSymplecticSubgroupFin2n
    (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (finiteSymplecticSubgroupFin2n F n) : ℚ) /
        (Fintype.card F : ℚ) ^ (n * (2 * n + 1)) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (Fintype.card F : ℚ) ^ (-(2 * j : ℤ))) := by
  rw [card_finiteSymplecticSubgroupFin2n, ← card_finiteSymplecticSubgroup,
    gross_pointCount_density_finiteSymplecticSubgroup]

/-! ### 3. Low-rank isomorphism $\mathrm{Sp}_2(F) \cong \mathrm{SL}_2(F)$ and concrete orders -/

/-- Over any commutative ring `F`, a $2 \times 2$ matrix on `Fin 1 ⊕ Fin 1` scales
`stdSymplecticForm` by its determinant (\label{prop:hl-sp2-sl2-witnesses}). -/
theorem stdSymplecticForm_mulVec_fin_one {F : Type*} [CommRing F]
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F) (u v : Fin 1 ⊕ Fin 1 → F) :
    stdSymplecticForm (A *ᵥ u) (A *ᵥ v) = A.det * stdSymplecticForm u v := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumEquivFinTwoMul 1
  rw [← Matrix.det_reindex_self e A, Matrix.det_fin_two]
  have he0 : e.symm 0 = .inl 0 := rfl
  have he1 : e.symm 1 = .inr 0 := rfl
  simp only [stdSymplecticForm_apply, Fin.sum_univ_one, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1]
  ring

/-- Over every commutative ring `F`, a matrix `g ∈ GL(Fin 1 ⊕ Fin 1, F)` is symplectic if and
only if `g.1.det = 1` (\label{prop:hl-sp2-sl2-witnesses}). -/
theorem mem_finiteSymplecticSubgroup_one_iff_det_eq_one {F : Type*} [CommRing F]
    (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) F) :
    g ∈ finiteSymplecticSubgroup F 1 ↔ g.1.det = 1 :=
  ⟨det_eq_one_of_mem_finiteSymplecticSubgroup, fun hdet u v ↦ by
    rw [stdSymplecticForm_mulVec_fin_one, hdet, one_mul]⟩

/-- Universal isomorphism $\mathrm{Sp}_2(F) \cong \mathrm{SL}_2(F)$ over every commutative ring `F`
(\label{prop:hl-sp2-sl2-witnesses}). -/
def finiteSymplecticSubgroupOneMulEquivSL2 (F : Type*) [CommRing F] :
    finiteSymplecticSubgroup F 1 ≃* Matrix.SpecialLinearGroup (Fin 2) F where
  toFun g := ⟨(glSumMulEquivFinTwoMul F 1 g.1).1, by
    rw [glSumMulEquivFinTwoMul_val, Matrix.det_reindex_self]
    exact det_eq_one_of_mem_finiteSymplecticSubgroup g.2⟩
  invFun s := ⟨(glSumMulEquivFinTwoMul F 1).symm (Matrix.SpecialLinearGroup.toGL s), by
    rw [mem_finiteSymplecticSubgroup_one_iff_det_eq_one, glSumMulEquivFinTwoMul_symm_val]
    change (Matrix.reindex (finSumEquivFinTwoMul 1).symm
      (finSumEquivFinTwoMul 1).symm s.1).det = 1
    rw [Matrix.det_reindex_self]
    exact s.2⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    change ((glSumMulEquivFinTwoMul F 1).symm (glSumMulEquivFinTwoMul F 1 g.1)).1 = g.1.1
    rw [MulEquiv.symm_apply_apply]
  right_inv s := Subtype.ext (congrArg Units.val
    ((glSumMulEquivFinTwoMul F 1).apply_symm_apply (Matrix.SpecialLinearGroup.toGL s)))
  map_mul' g h := Subtype.ext (congrArg Units.val (map_mul (glSumMulEquivFinTwoMul F 1) g.1 h.1))

/-- Isomorphism $\mathrm{Sp}_2^{\mathrm{flat}}(F) \cong \mathrm{SL}_2(F)$ on `Fin (2 * 1)` over any
commutative ring (\label{prop:hl-sp2-sl2-witnesses}). -/
noncomputable def finiteSymplecticSubgroupFin2nOneMulEquivSL2 (F : Type*) [CommRing F] :
    finiteSymplecticSubgroupFin2n F 1 ≃* Matrix.SpecialLinearGroup (Fin 2) F :=
  (finiteSymplecticSubgroupMulEquivFin2n F 1).symm.trans
    (finiteSymplecticSubgroupOneMulEquivSL2 F)

/-- Concrete witness $|\mathrm{Sp}_2(\mathbb{F}_2)| = 6$ (\label{prop:hl-sp2-sl2-witnesses}). -/
theorem card_finiteSymplecticSubgroup_zmod_two_one :
    Nat.card (finiteSymplecticSubgroup (ZMod 2) 1) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_finiteSymplecticSubgroup, ZMod.card]
  norm_num

/-- Concrete witness $|\mathrm{Sp}_2(\mathbb{F}_3)| = 24$ (\label{prop:hl-sp2-sl2-witnesses}). -/
theorem card_finiteSymplecticSubgroup_zmod_three_one :
    Nat.card (finiteSymplecticSubgroup (ZMod 3) 1) = 24 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [card_finiteSymplecticSubgroup, ZMod.card]
  norm_num

/-- Concrete witness $|\mathrm{Sp}_4(\mathbb{F}_2)| = 720$ (\label{prop:hl-sp2-sl2-witnesses}). -/
theorem card_finiteSymplecticSubgroup_zmod_two_two :
    Nat.card (finiteSymplecticSubgroup (ZMod 2) 2) = 720 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_finiteSymplecticSubgroup, ZMod.card,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  norm_num

/-- Concrete witness $|\mathrm{Sp}_4(\mathbb{F}_3)| = 51840$
(\label{prop:hl-sp2-sl2-witnesses}). -/
theorem card_finiteSymplecticSubgroup_zmod_three_two :
    Nat.card (finiteSymplecticSubgroup (ZMod 3) 2) = 51840 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [card_finiteSymplecticSubgroup, ZMod.card,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  norm_num

/-- Concrete Gross rational density $|\mathrm{Sp}_2(\mathbb{F}_2)| / 2^3 = 3/4$
(\label{prop:hl-sp2-sl2-witnesses}). -/
theorem gross_density_zmod_two_one :
    (Nat.card (finiteSymplecticSubgroup (ZMod 2) 1) : ℚ) /
        (Fintype.card (ZMod 2) : ℚ) ^ (1 * (2 * 1 + 1)) = 3 / 4 := by
  rw [card_finiteSymplecticSubgroup_zmod_two_one, ZMod.card]
  norm_num

/-- Concrete Gross rational density $|\mathrm{Sp}_4(\mathbb{F}_2)| / 2^{10} = 45/64$
(\label{prop:hl-sp2-sl2-witnesses}). -/
theorem gross_density_zmod_two_two :
    (Nat.card (finiteSymplecticSubgroup (ZMod 2) 2) : ℚ) /
        (Fintype.card (ZMod 2) : ℚ) ^ (2 * (2 * 2 + 1)) = 45 / 64 := by
  rw [card_finiteSymplecticSubgroup_zmod_two_two, ZMod.card]
  norm_num

/-! ### 4. Odd-dimensional degeneracy obstruction and characteristic-two sharpness -/

/-- Every alternating bilinear form on `Fin 1 → F` over any commutative ring is identically zero
(\label{prop:hl-odd-dim-obstruction}). -/
theorem eq_zero_of_isAlt_fin_one {F : Type*} [CommRing F]
    (B : LinearMap.BilinForm F (Fin 1 → F)) (hAlt : B.IsAlt) :
    B = 0 :=
  LinearMap.BilinForm.ext fun x y ↦ by
    have hx : x = x 0 • Pi.single 0 1 := funext fun i ↦ by
      rw [Fin.eq_zero i]
      simp
    have hy : y = y 0 • Pi.single 0 1 := funext fun i ↦ by
      rw [Fin.eq_zero i]
      simp
    rw [hx, hy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hAlt.self_eq_zero (Pi.single 0 1), mul_zero, mul_zero, LinearMap.BilinForm.zero_apply]

/-- Over a nontrivial commutative ring, no alternating bilinear form on `Fin 1 → F` is
nondegenerate (\label{prop:hl-odd-dim-obstruction}). -/
theorem not_nondegenerate_of_isAlt_fin_one {F : Type*} [CommRing F] [Nontrivial F]
    (B : LinearMap.BilinForm F (Fin 1 → F)) (hAlt : B.IsAlt) :
    ¬B.Nondegenerate := by
  rw [eq_zero_of_isAlt_fin_one B hAlt]
  exact LinearMap.BilinForm.not_nondegenerate_zero F (Fin 1 → F)

/-- Odd-dimensional parity obstruction (basis form): over any field `F` (in all characteristics),
no vector space with a basis of odd cardinality `2 * n + 1` admits a nondegenerate alternating
bilinear form (\label{prop:hl-odd-dim-obstruction}). -/
theorem not_nondegenerate_of_isAlt_odd_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Module.Basis (Fin (2 * n + 1)) F V) (B : LinearMap.BilinForm F V)
    (hAlt : B.IsAlt) :
    ¬B.Nondegenerate := by
  induction n generalizing V with
  | zero =>
    intro hNon
    refine b.ne_zero 0 (hNon.1 (b 0) fun v ↦ ?_)
    have hv : v = b.repr v 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr v]
      rw [Fin.sum_univ_one]
    rw [hv, map_smul, smul_eq_mul, hAlt.self_eq_zero (b 0), mul_zero]
  | succ m ih =>
    intro hNon
    let i0 : Fin (2 * (m + 1) + 1) := ⟨0, by omega⟩
    have hex : ∃ v₀ : V, B (b i0) v₀ ≠ 0 := by
      by_contra hno
      exact b.ne_zero i0 (hNon.1 (b i0) fun v ↦ Classical.not_not.mp fun hv ↦ hno ⟨v, hv⟩)
    obtain ⟨v₀, hv₀⟩ := hex
    let f : V := (B (b i0) v₀)⁻¹ • v₀
    have hef : B (b i0) f = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
    set W := B.orthogonal (Submodule.span F ({b i0, f} : Set V))
    let φ₁ := hyperbolicPlaneIsometryEquiv hAlt hef
    have : Module.Finite F V := Module.Finite.of_basis b
    have : Module.Finite F ((Fin 1 ⊕ Fin 1 → F) × W) := Module.Finite.equiv φ₁.toLinearEquiv
    have : Module.Finite F W :=
      Module.Finite.of_surjective (LinearMap.snd F (Fin 1 ⊕ Fin 1 → F) W) Prod.snd_surjective
    have hrankEq : Module.finrank F V =
        Module.finrank F (Fin 1 ⊕ Fin 1 → F) + Module.finrank F W :=
      (LinearEquiv.finrank_eq φ₁.toLinearEquiv).trans (Module.finrank_prod (M := _) (M' := W))
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrankEq
    let bW : Module.Basis (Fin (2 * m + 1)) F W := Module.finBasisOfFinrankEq F W (by omega)
    exact ih bW (B.restrict W) (fun w ↦ hAlt w.1)
      (nondegenerate_restrict_hyperbolic_orthogonal hAlt hef hNon)

/-- Over any field `F` (including characteristic `2`), no alternating bilinear form on
`Fin (2 * n + 1) → F` is nondegenerate (\label{prop:hl-odd-dim-obstruction}). -/
theorem not_nondegenerate_of_isAlt_odd {F : Type*} [Field F] (n : ℕ)
    (B : LinearMap.BilinForm F (Fin (2 * n + 1) → F)) (hAlt : B.IsAlt) :
    ¬B.Nondegenerate :=
  not_nondegenerate_of_isAlt_odd_basis (Module.Basis.ofEquivFun (LinearEquiv.refl F _)) B hAlt

/-- Over any field of characteristic $\neq 2$, no skew-symmetric bilinear form on
`Fin (2 * n + 1) → F` is nondegenerate (\label{prop:hl-odd-dim-obstruction}). -/
theorem not_nondegenerate_of_skew_odd {F : Type*} [Field F] [NeZero (2 : F)] (n : ℕ)
    (B : LinearMap.BilinForm F (Fin (2 * n + 1) → F))
    (hSkew : ∀ u v, B u v = -B v u) :
    ¬B.Nondegenerate := by
  refine not_nondegenerate_of_isAlt_odd n B fun u ↦ ?_
  have h2 : (2 : F) * B u u = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact hSkew u u
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))

/-- Characteristic-two sharpness witness: on `Fin 1 → ZMod 2`, there exists a skew-symmetric
bilinear form (`∀ u v, B u v = -B v u`) that is nondegenerate because it fails to be alternating
(\label{prop:hl-odd-dim-obstruction}). -/
theorem exists_skew_nondegenerate_zmod_two_fin_one :
    ∃ B : LinearMap.BilinForm (ZMod 2) (Fin 1 → ZMod 2),
      (∀ u v, B u v = -B v u) ∧ B.Nondegenerate ∧ ¬B.IsAlt := by
  let B : LinearMap.BilinForm (ZMod 2) (Fin 1 → ZMod 2) :=
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 1 ↦ ZMod 2) 0).smulRight
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 1 ↦ ZMod 2) 0)
  refine ⟨B, fun u v ↦ ?_, ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun hAlt ↦ ?_⟩
  · change u 0 * v 0 = -(v 0 * u 0)
    rw [mul_comm, CharTwo.neg_eq]
  · ext i
    rw [Fin.eq_zero i]
    simpa [B] using hu (fun _ ↦ 1)
  · ext i
    rw [Fin.eq_zero i]
    simpa [B] using hv (fun _ ↦ 1)
  · have h1 : B (fun _ ↦ 1) (fun _ ↦ 1) = 0 := hAlt (fun _ ↦ 1)
    change (1 : ZMod 2) * 1 = 0 at h1
    simp at h1

end NumberTheory.HermitianLattices
