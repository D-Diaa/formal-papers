module

public import PaperLib.Analysis.CStarAlgebra.DiagonalCalkin
public import PaperLib.Analysis.CStarAlgebra.Quasicentral
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.PartitionOfUnity

/-!
# The Choi–Effros Lifting Theorem, Commutative Nuclearity, and Finite-Dimensional OMAX Lifting

This module proves the Choi–Effros lifting theorem (1976) for separable nuclear unital
$C^*$-algebras, establishes nuclearity of commutative unital $C^*$-algebras and c.c.p.-split
quotients, and proves the finite-dimensional OMAX operator-system lifting theorem (Kavruk 2014,
Lemma 9.10, repaired via a finite-dimensional hypothesis) together with a sharp non-separable
commutative counterexample (`CStarAlgebra.LInfModC0`) under standard Lean axioms.

## Main declarations

- **Matrix algebra c.c.p./u.c.p. lifting (Choi–Effros 1976, Lemma 3.9):**
  `CStarAlgebra.exists_ccp_lift_of_cstarMatrix`,
  `CStarAlgebra.exists_ucp_lift_of_cstarMatrix`.
- **Choi–Effros Lifting Theorem (1976, Theorem 3.10):**
  `CStarAlgebra.exists_ucp_lift_of_isNuclearCStarAlgebra`,
  `CStarAlgebra.exists_ucp_splitting_of_isNuclearCStarAlgebra_quotient`.
- **Commutative nuclearity and split quotients:**
  `CStarAlgebra.instIsNuclearCStarAlgebraContinuousMap`,
  `CStarAlgebra.isNuclearCStarAlgebra_of_comm`,
  `CStarAlgebra.isNuclearCStarAlgebra_quotient_of_exists_ccp_splitting`.
- **Finite-dimensional OMAX lifting and non-separable sharpness witness:**
  `Submodule.hasLiftingProperty_of_isOMAX_of_finiteDimensional`,
  `CStarAlgebra.isOMAX_lInfModC0_and_not_hasLiftingProperty`.

## Source correspondence

- Choi & Effros (1976), *The completely positive lifting problem for $C^*$-algebras*,
  Ann. of Math. 104(3), 585–609 (Lemma 3.9, Theorem 3.10).
- Arveson (1977), *Notes on extensions of $C^*$-algebras*, Duke Math. J. 44(2), 329–355.
- Kavruk (2014), *Nuclearity related properties in operator systems*, J. Operator Theory 71(1),
  95–156 (Lemma 9.10, with the finite-dimensional hypothesis restored).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder

/-! ### Section 1: Matrix Algebra CCP and UCP Lifting -/

namespace CStarAlgebra

local instance {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)] :
    NonUnitalContinuousFunctionalCalculus ℝ (B ⧸ I) IsSelfAdjoint :=
  letI : NonUnitalCStarAlgebra (B ⧸ I) := TwoSidedIdeal.Quotient.nonUnitalCStarAlgebra I
  (IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus
    (A := B ⧸ I)).toNonUnitalContinuousFunctionalCalculus

local instance {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {k : ℕ} :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) (B ⧸ I))
      IsSelfAdjoint :=
  letI : NonUnitalCStarAlgebra (B ⧸ I) := TwoSidedIdeal.Quotient.nonUnitalCStarAlgebra I
  CStarMatrix.instNonUnitalContinuousFunctionalCalculusReal

local instance {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {k : ℕ} :
    NonnegSpectrumClass ℝ (CStarMatrix (Fin k) (Fin k) (B ⧸ I)) :=
  letI : NonUnitalCStarAlgebra (B ⧸ I) := TwoSidedIdeal.Quotient.nonUnitalCStarAlgebra I
  CStarMatrix.instNonnegSpectrumClassReal

section MatrixLifting

private lemma mkUnitalStarAlgHom_cfc_eq_algebraMap {B : Type*} [CStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] {f : ℝ → ℝ} (hf : Continuous f) {a : B}
    (ha : IsSelfAdjoint a) {c : ℝ}
    (hspec : ∀ t ∈ quasispectrum ℝ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I a), f t = c) :
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let πₙ := TwoSidedIdeal.Quotient.mkStarAlgHom I
  have hπₙ_cont : Continuous πₙ :=
    TwoSidedIdeal.Quotient.coe_mkStarAlgHom I ▸ TwoSidedIdeal.Quotient.continuous_mk I
  have hπ_eq_a : πₙ a = π a := by
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  have hf0 : f 0 = c := hspec 0 (quasispectrum.zero_mem ℝ (π a))
  let g : ℝ → ℝ := fun t ↦ f t - c
  have hg_cont : Continuous g := hf.sub continuous_const
  have hg0 : g 0 = 0 := sub_eq_zero.mpr hf0
  have hdecomp : cfc f a = algebraMap ℝ B c + cfcₙ g a := by
    rw [cfcₙ_eq_cfc, cfc_sub f (fun _ ↦ c) a hf.continuousOn continuous_const.continuousOn,
      cfc_const (R := ℝ) c a]
    abel
  have hπg : πₙ (cfcₙ g a) = 0 := by
    have hπa_sa : IsSelfAdjoint (πₙ a) := ha.map πₙ
    rw [πₙ.map_cfcₙ g a hg_cont.continuousOn hg0 hπₙ_cont ha hπa_sa]
    rw [← cfcₙ_const_zero ℝ (πₙ a)]
    refine cfcₙ_congr fun t ht ↦ ?_
    rw [hπ_eq_a] at ht
    exact sub_eq_zero.mpr (hspec t ht)
  have hπ_alg : π (algebraMap ℝ B c) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ B]
    exact π.commutes (c : ℂ)
  have hπ_eq : π (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) + πₙ (cfcₙ g a) := by
    rw [hdecomp, map_add, hπ_alg, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
      TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  rw [hπ_eq, hπg, add_zero]

private lemma norm_smul_quotient_le {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    [IsClosed (I : Set B)] (c : ℂ) (q : B ⧸ I) : ‖c • q‖ ≤ ‖c‖ * ‖q‖ := by
  rw [Algebra.smul_def]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q))
  have hcomm : algebraMap ℂ (B ⧸ I) c = TwoSidedIdeal.Quotient.mk I (algebraMap ℂ B c) := by
    rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    exact ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).commutes c).symm
  rw [hcomm]
  refine (TwoSidedIdeal.Quotient.norm_mk_le I (algebraMap ℂ B c)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, norm_smul]
  by_cases hnt : Nontrivial B
  · rw [norm_one, mul_one]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (1 : B) 0, norm_zero, mul_zero]; exact norm_nonneg c

private lemma smul_zero_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) : c • (0 : B ⧸ I) = 0 := by rw [Algebra.smul_def, mul_zero]

private lemma smul_smul_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : c • d • q = (c * d) • q := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]

private lemma smul_sub_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q₁ q₂ : B ⧸ I) : c • (q₁ - q₂) = c • q₁ - c • q₂ := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_sub]

private lemma sub_smul_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : (c - d) • q = c • q - d • q := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_sub, sub_mul]

private lemma neg_smul_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q : B ⧸ I) : (-c) • q = -(c • q) := by
  rw [Algebra.smul_def, Algebra.smul_def, map_neg, neg_mul]

private lemma one_smul_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (q : B ⧸ I) : (1 : ℂ) • q = q := by
  rw [Algebra.smul_def, map_one, one_mul]

private lemma ofReal_smul_nonneg_quotient {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    [IsClosed (I : Set B)] [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    {t : ℝ} (ht : 0 ≤ t) {q : B ⧸ I} (hq : 0 ≤ q) : 0 ≤ (t : ℂ) • q := by
  let a : B ⧸ I := algebraMap ℂ (B ⧸ I) (Real.sqrt t : ℂ)
  have ha_comm :
      a = TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (algebraMap ℂ B (Real.sqrt t : ℂ)) :=
    ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).commutes (Real.sqrt t : ℂ)).symm
  have ha_star : star a = a := by
    rw [ha_comm, ← map_star]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have h1 : (t : ℂ) • q = star a * q * a := by
    rw [ha_star, Algebra.smul_def]
    calc algebraMap ℂ (B ⧸ I) (t : ℂ) * q
        = (a * a) * q := by
            congr 1; dsimp only [a]; rw [← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
      _ = a * (a * q) := mul_assoc _ _ _
      _ = a * (q * a) := by rw [show a * q = q * a from Algebra.commutes _ q]
      _ = a * q * a := (mul_assoc _ _ _).symm
  rw [h1]; exact map_nonneg (CompletelyPositiveMap.conj a) hq

private lemma ofReal_smul_nonneg_cstar {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {t : ℝ} (ht : 0 ≤ t) {c : C} (hc : 0 ≤ c) : 0 ≤ (t : ℂ) • c := by
  rw [show (t : ℂ) • c = t • c from (algebraMap_smul ℂ t c).symm]; exact smul_nonneg ht hc

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
  [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]

private lemma exists_nonneg_lift_cstarMatrix {k : ℕ}
    (C : CStarMatrix (Fin k) (Fin k) (B ⧸ I)) (hC : 0 ≤ C) :
    ∃ D : CStarMatrix (Fin k) (Fin k) B, 0 ≤ D ∧
      D.map (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) = C := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC
  have hlift (i j : Fin k) : ∃ b : B, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = R i j :=
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (R i j)
  choose S hS using hlift
  let M : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix (Matrix.of S)
  refine ⟨star M * M, star_mul_self_nonneg M, ?_⟩
  ext i j
  simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    map_sum, map_mul, map_star]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change star (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (S r i)) *
      TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (S r j) = star (R r i) * R r j
  rw [hS r i, hS r j]

/-- **Matrix algebra c.c.p. lifting (Choi–Effros 1976, Lemma 3.9).** Every contractive completely
positive map `φ : M_k(ℂ) →CP (B ⧸ I)` into a unital $C^*$-quotient admits a contractive completely
positive lift `ψ : M_k(ℂ) →CP B` satisfying `mkUnitalStarAlgHom I (ψ X) = φ X` for all `X`. -/
theorem exists_ccp_lift_of_cstarMatrix {k : ℕ}
    (φ : CStarMatrix (Fin k) (Fin k) ℂ →CP (B ⧸ I)) (hφ : φ.IsContractive) :
    ∃ ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP B, ψ.IsContractive ∧
      ∀ X : CStarMatrix (Fin k) (Fin k) ℂ,
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ X) = φ X := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  obtain ⟨D, hD_nn, hD_lift⟩ :=
    exists_nonneg_lift_cstarMatrix I (CStarMatrix.choiMatrix φ.toLinearMap) φ.choiMatrix_nonneg
  have hD_choi : 0 ≤ CStarMatrix.choiMatrix (CStarMatrix.choiEquiv.symm D) := by
    have hEq : CStarMatrix.choiMatrix (CStarMatrix.choiEquiv.symm D) = D :=
      CStarMatrix.choiEquiv.apply_symm_apply D
    rwa [hEq]
  let ψ₀ : CStarMatrix (Fin k) (Fin k) ℂ →CP B :=
    CompletelyPositiveMap.ofChoiNonneg (CStarMatrix.choiEquiv.symm D) hD_choi
  have hψ₀_lift : ∀ X, π (ψ₀ X) = φ X := fun X ↦ by
    have hL : ψ₀ X = ∑ i, ∑ j, X i j • D i j := rfl
    have hR : φ X = ∑ i, ∑ j, X i j • CStarMatrix.choiMatrix φ.toLinearMap i j :=
      CStarMatrix.apply_eq_sum_choiMatrix φ.toLinearMap X
    rw [hL, hR, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    congr 1
    exact CStarMatrix.ext_iff.mpr hD_lift i j
  let s : B := ψ₀ 1
  have hs_nn : 0 ≤ s := map_nonneg ψ₀ zero_le_one
  have hs_sa : IsSelfAdjoint s := hs_nn.isSelfAdjoint
  let f : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max 1 t)
  have hden_pos (t : ℝ) : 0 < Real.sqrt (max 1 t) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
  have hf_cont : Continuous f :=
    continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
      fun t ↦ (hden_pos t).ne'
  let c : B := cfc f s
  have hc_sa : IsSelfAdjoint c := cfc_predicate f s
  let ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP B := (CompletelyPositiveMap.conj c).comp ψ₀
  have hπc : π c = 1 := by
    have hπs_norm : ‖π s‖ ≤ 1 := by
      rw [show π s = φ 1 from hψ₀_lift 1]
      exact (CompletelyPositiveMap.isContractive_iff_norm_map_one_le φ).mp hφ
    have hspec : ∀ t ∈ quasispectrum ℝ (π s), f t = 1 := fun t ht ↦ by
      have ht_le : t ≤ 1 := by
        have hn : ‖t‖ ≤ ‖π s‖ := quasispectrum.norm_le_norm_of_mem ht
        rw [Real.norm_eq_abs] at hn
        exact ((le_abs_self t).trans hn).trans hπs_norm
      dsimp only [f]
      rw [max_eq_left ht_le, Real.sqrt_one, div_one]
    have h := mkUnitalStarAlgHom_cfc_eq_algebraMap I hf_cont hs_sa hspec
    exact h.trans (by rw [Complex.ofReal_one, map_one])
  have hψ1_le : ψ 1 ≤ 1 := by
    have hval : ψ 1 = cfc (fun t : ℝ ↦ f t * t * f t) s := by
      change star c * s * c = _
      rw [hc_sa.star_eq]
      have hcs : c * s = cfc (fun t : ℝ ↦ f t * t) s := by
        change cfc f s * s = _
        conv_lhs => arg 2; rw [← cfc_id' ℝ s hs_sa]
        exact (cfc_mul f id s hf_cont.continuousOn continuous_id.continuousOn).symm
      rw [hcs]
      exact (cfc_mul (fun t : ℝ ↦ f t * t) f s
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    rw [hval, ← cfc_const_one ℝ s]
    refine cfc_mono fun t _ ↦ ?_
    have hm_pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
    dsimp only [f]
    have hsq : Real.sqrt (max 1 t) ^ 2 = max 1 t := Real.sq_sqrt hm_pos.le
    have heq : 1 / Real.sqrt (max 1 t) * t * (1 / Real.sqrt (max 1 t)) = t / max 1 t := by
      field_simp [(hden_pos t).ne', hm_pos.ne']
      rw [hsq, mul_comm]
    rw [heq, div_le_one hm_pos]
    exact le_max_right 1 t
  refine ⟨ψ, (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ).mpr hψ1_le, fun X ↦ ?_⟩
  change π (star c * ψ₀ X * c) = φ X
  rw [map_mul, map_mul, map_star, hπc, star_one, one_mul, mul_one, hψ₀_lift X]

/-- **Matrix algebra u.c.p. lifting (Choi–Effros 1976, Lemma 3.9).** Every unital completely
positive map `φ : M_k(ℂ) →CP (B ⧸ I)` (`[NeZero k]`) into a unital $C^*$-quotient admits a unital
completely positive lift `ψ : M_k(ℂ) →CP B` satisfying `ψ 1 = 1` and
`mkUnitalStarAlgHom I (ψ X) = φ X`. -/
theorem exists_ucp_lift_of_cstarMatrix {k : ℕ} [NeZero k]
    (φ : CStarMatrix (Fin k) (Fin k) ℂ →CP (B ⧸ I)) (hφ1 : φ 1 = 1) :
    ∃ ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP B, ψ 1 = 1 ∧
      ∀ X : CStarMatrix (Fin k) (Fin k) ℂ,
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ X) = φ X := by
  have hφ_contr : φ.IsContractive :=
    (CompletelyPositiveMap.isContractive_iff_map_one_le_one φ).mpr hφ1.le
  obtain ⟨ψ₀, hψ₀_contr, hψ₀_lift⟩ := exists_ccp_lift_of_cstarMatrix I φ hφ_contr
  let r : B := 1 - ψ₀ 1
  have hr_nn : 0 ≤ r := sub_nonneg.mpr
    ((CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ₀).mp hψ₀_contr)
  have hπr : TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I r = 0 := by
    change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (1 - ψ₀ 1) = 0
    rw [map_sub, map_one, hψ₀_lift 1, hφ1, sub_self]
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  let ω : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun X := X i₀ i₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hω_cp : ∀ (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) ℂ)),
      0 ≤ M → 0 ≤ M.map ω := fun m M hM ↦ by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
      (fun p : Fin m × Fin k ↦ if p.2 = i₀ then v p.1 else 0)
    have heq : (∑ p : Fin m × Fin k, ∑ q : Fin m × Fin k,
          star (if p.2 = i₀ then v p.1 else 0) * CStarMatrix.blockNonUnitalStarAlgEquiv M p q *
            (if q.2 = i₀ then v q.1 else 0)) =
        ∑ p : Fin m, ∑ q : Fin m, star (v p) * (M.map ω) p q * v q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_eq_single i₀]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Fintype.sum_eq_single i₀]; · rfl
        · intro b hb; simp [hb]
      · intro a ha; exact Finset.sum_eq_zero fun q _ ↦ by simp [ha]
    exact heq ▸ hq
  let δ : CStarMatrix (Fin k) (Fin k) ℂ →CP B :=
    { toLinearMap :=
        { toFun X := ω X • r, map_add' _ _ := by rw [map_add, add_smul]
          map_smul' _ _ := by rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
      map_cstarMatrix_nonneg' m M hM :=
        (show M.map (fun X ↦ ω X • r) = (M.map ω).map (fun z : ℂ ↦ z • r) by ext; rfl) ▸
          Submodule.cstarMatrix_smul_nonneg (hω_cp m M hM) hr_nn }
  let ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP B :=
    { toLinearMap := ψ₀.toLinearMap + δ.toLinearMap
      map_cstarMatrix_nonneg' m M hM :=
        (show M.map (ψ₀.toLinearMap + δ.toLinearMap) = M.map ψ₀ + M.map δ by ext; rfl) ▸
          add_nonneg (ψ₀.map_cstarMatrix_nonneg M hM) (δ.map_cstarMatrix_nonneg M hM) }
  refine ⟨ψ, by change ψ₀ 1 + (1 : CStarMatrix (Fin k) (Fin k) ℂ) i₀ i₀ • (1 - ψ₀ 1) = 1; simp,
    fun X ↦ ?_⟩
  change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ₀ X + ω X • r) = φ X
  rw [map_add, map_smul, hπr, smul_zero_quotient I, add_zero, hψ₀_lift X]

end MatrixLifting

/-! ### Section 2: The Choi–Effros Lifting Theorem -/

section ChoiEffros

private lemma exists_state_cp {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] :
    ∃ ω : A →CP ℂ, ω 1 = 1 ∧ ω.IsContractive := by
  obtain ⟨s, hs_ext, -⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm
    (zero_le_one : (0 : A) ≤ 1)
  have hs : s ∈ TauCeti.stateSpace A := hs_ext.1
  let ω_lin : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual s).toLinearMap
  have hω_pos : ∀ a : A, 0 ≤ a → 0 ≤ ω_lin a := fun _ ha ↦
    TauCeti.map_nonneg_of_mem_stateSpace hs ha
  have hω_cp : ∀ (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) A), 0 ≤ M → 0 ≤ M.map ω_lin := by
    intro m M hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (star (v i) * v j) • M i j := by
      have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun i ↦ v i • (1 : A))
      refine le_of_le_of_eq hq ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [star_smul, smul_smul, mul_comm]
    have hmap : ω_lin (∑ i : Fin m, ∑ j : Fin m, (star (v i) * v j) • M i j) =
        ∑ i : Fin m, ∑ j : Fin m, star (v i) * ω_lin (M i j) * v j := by
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hmap ▸ hω_pos _ hsum_nn
  let ω : A →CP ℂ := ⟨ω_lin, hω_cp⟩
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hs
  exact ⟨ω, hω1, (CompletelyPositiveMap.isContractive_iff_map_one_le_one ω).mpr hω1.le⟩

private def topLinearToCP {A C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : (⊤ : Submodule ℂ A) →ₗ[ℂ] C)
    (hφ : PaperLib.Submodule.IsCompletelyPositiveOn (⊤ : Submodule ℂ A) φ) :
    A →CP C where
  toLinearMap := φ.comp (Submodule.topEquiv (R := ℂ) (M := A)).symm.toLinearMap
  map_cstarMatrix_nonneg' m M hM := by
    let M' : CStarMatrix (Fin m) (Fin m) (⊤ : Submodule ℂ A) :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨M i j, Submodule.mem_top⟩)
    have hM' : M'.map (⊤ : Submodule ℂ A).subtype = M := by ext; rfl
    have hEq : M.map (φ.comp (Submodule.topEquiv (R := ℂ) (M := A)).symm.toLinearMap) =
        M'.map φ := by ext; rfl
    exact hEq ▸ hφ m M' (hM'.symm ▸ hM)

/-- **Choi–Effros Lifting Theorem (1976, Theorem 3.10).** Let `A` be a separable, nontrivial,
nuclear unital $C^*$-algebra and `I` a closed two-sided ideal in a unital $C^*$-algebra `B`.
Every unital completely positive map `φ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (B ⧸ I)` admits a unital
completely positive lift `Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] B`. -/
theorem exists_ucp_lift_of_isNuclearCStarAlgebra {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [TopologicalSpace.SeparableSpace A] [IsNuclearCStarAlgebra A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (B ⧸ I))
    (hφ : (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top φ) :
    ∃ Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] B,
      (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top Ψ ∧
      ∀ x : (⊤ : Submodule ℂ A), TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Ψ x) = φ x := by
  classical
  have hsep : TopologicalSpace.SeparableSpace (⊤ : Submodule ℂ A) := by
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense A
    refine ⟨⟨Subtype.val ⁻¹' s, hs_cnt.preimage Subtype.val_injective, fun x ↦ ?_⟩⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    exact (show (Subtype.val : (⊤ : Submodule ℂ A) → A) '' (Subtype.val ⁻¹' s) = s by
      ext a; simp).symm ▸ hs_dense x.1
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let φ_cp : A →CP (B ⧸ I) := topLinearToCP φ hφ.2
  have hφ_cp1 : φ_cp 1 = 1 := hφ.1
  have hφ_contr : φ_cp.IsContractive :=
    (CompletelyPositiveMap.isContractive_iff_map_one_le_one φ_cp).mpr hφ_cp1.le
  obtain ⟨ω, hω1, hω_contr⟩ := exists_state_cp (A := A)
  have happrox : ∀ (F : Finset (⊤ : Submodule ℂ A)) {ε : ℝ}, 0 < ε →
      ∃ ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] B,
        PaperLib.Submodule.IsCompletelyPositiveOn (⊤ : Submodule ℂ A) ψ ∧
        ψ ⟨1, Submodule.mem_top⟩ = 1 ∧
        ∀ x ∈ F, ‖π (ψ x) - φ x‖ < ε := by
    intro F ε hε
    let M : ℝ := ((F.sup (fun x ↦ ‖x‖₊) : NNReal) : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hM_ge : ∀ x ∈ F, ‖(x : A)‖ ≤ M := fun x hx ↦ by
      have hle : (‖x‖₊ : ℝ) ≤ ((F.sup (fun y ↦ ‖y‖₊) : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦ ‖y‖₊) hx)
      linarith [show (‖x‖₊ : ℝ) = ‖(x : A)‖ from rfl]
    let δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := by positivity
    obtain ⟨k, ψ_mat, η_mat, hψ_mat, hη_mat, hcpap⟩ :=
      IsNuclearCStarAlgebra.approx_cpap (insert (1 : A) (F.image Subtype.val)) hδ
    obtain ⟨η_lift, hη_lift_contr, hη_lift_eq⟩ :=
      exists_ccp_lift_of_cstarMatrix I (φ_cp.comp η_mat) (hφ_contr.comp hη_mat)
    let θ₀ : A →CP B := η_lift.comp ψ_mat
    let r : B := 1 - θ₀ 1
    have hr_nn : 0 ≤ r := sub_nonneg.mpr
      ((CompletelyPositiveMap.isContractive_iff_map_one_le_one θ₀).mp (hη_lift_contr.comp hψ_mat))
    let θ_lin : (⊤ : Submodule ℂ A) →ₗ[ℂ] B :=
      { toFun x := θ₀ x.1 + ω x.1 • r
        map_add' _ _ := by simp [map_add, add_smul]; abel
        map_smul' _ _ := by simp [map_smul, smul_add, mul_smul] }
    have hθ_cp : PaperLib.Submodule.IsCompletelyPositiveOn (⊤ : Submodule ℂ A) θ_lin :=
      fun m N hN ↦
        (show N.map θ_lin = (N.map (⊤ : Submodule ℂ A).subtype).map θ₀ +
            ((N.map (⊤ : Submodule ℂ A).subtype).map ω).map (fun z : ℂ ↦ z • r) by ext; rfl) ▸
          add_nonneg (θ₀.map_cstarMatrix_nonneg _ hN)
            (Submodule.cstarMatrix_smul_nonneg (ω.map_cstarMatrix_nonneg _ hN) hr_nn)
    have hθ1 : θ_lin ⟨1, Submodule.mem_top⟩ = 1 := by
      change θ₀ 1 + ω 1 • (1 - θ₀ 1) = 1; rw [hω1, one_smul, add_sub_cancel]
    have hπθ₀ (a : A) : π (θ₀ a) = φ_cp (η_mat (ψ_mat a)) := hη_lift_eq (ψ_mat a)
    have hπr_norm : ‖π r‖ < δ := by
      have hr_eq : π r = φ_cp (1 - η_mat (ψ_mat 1)) := by
        change π (1 - θ₀ 1) = _; rw [map_sub, map_one, hπθ₀ 1, map_sub, hφ_cp1]
      rw [hr_eq]
      calc ‖φ_cp (1 - η_mat (ψ_mat 1))‖ ≤ ‖1 - η_mat (ψ_mat 1)‖ := hφ_contr _
        _ = ‖η_mat (ψ_mat 1) - 1‖ := norm_sub_rev _ _
        _ < δ := hcpap 1 (Finset.mem_insert_self 1 _)
    refine ⟨θ_lin, hθ_cp, hθ1, fun x hx ↦ ?_⟩
    have hdiff : π (θ_lin x) - φ x = φ_cp (η_mat (ψ_mat x.1) - x.1) + ω x.1 • π r := by
      have h1 : π (θ_lin x) = π (θ₀ x.1) + ω x.1 • π r := by
        change π (θ₀ x.1 + ω x.1 • r) = _; rw [map_add, map_smul]
      rw [h1, hπθ₀ x.1, show φ x = φ_cp x.1 from rfl, map_sub φ_cp]; abel
    have h1 : ‖φ_cp (η_mat (ψ_mat x.1) - x.1)‖ < δ :=
      (hφ_contr _).trans_lt (hcpap x.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
    have h2 : ‖ω x.1 • π r‖ ≤ M * δ :=
      (norm_smul_quotient_le I (ω x.1) (π r)).trans <|
        mul_le_mul ((hω_contr x.1).trans (hM_ge x hx)) hπr_norm.le (norm_nonneg _) hM_pos.le
    have hM1 : 1 ≤ M := by dsimp only [M]; linarith [NNReal.coe_nonneg (F.sup fun y ↦ ‖y‖₊)]
    calc ‖π (θ_lin x) - φ x‖
        ≤ ‖φ_cp (η_mat (ψ_mat x.1) - x.1)‖ + ‖ω x.1 • π r‖ := hdiff ▸ norm_add_le _ _
      _ < δ + M * δ := add_lt_add_of_lt_of_le h1 h2
      _ ≤ M * δ + M * δ := by linarith [mul_le_mul_of_nonneg_right hM1 hδ.le]
      _ = ε := by dsimp only [δ]; field_simp [hM_pos.ne']; ring
  obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
    Submodule.exists_ucp_lift_of_pointNorm_limit (⊤ : Submodule ℂ A)
      PaperLib.Submodule.isOperatorSystem_top I φ hφ.2 hφ.1 happrox
  exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩

/-- **Choi–Effros UCP Splitting Theorem.** Every separable, nontrivial, nuclear unital
$C^*$-quotient `B ⧸ I` admits a unital completely positive splitting `σ : (B ⧸ I) →CP B`
satisfying `σ 1 = 1` and `mkUnitalStarAlgHom I (σ q) = q` for all `q`. -/
theorem exists_ucp_splitting_of_isNuclearCStarAlgebra_quotient {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] [Nontrivial (B ⧸ I)]
    [TopologicalSpace.SeparableSpace (B ⧸ I)]
    [hNuc : IsNuclearCStarAlgebra (B ⧸ I)] :
    ∃ σ : (B ⧸ I) →CP B, σ 1 = 1 ∧
      ∀ q : B ⧸ I, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (σ q) = q := by
  let id_top : (⊤ : Submodule ℂ (B ⧸ I)) →ₗ[ℂ] (B ⧸ I) := (⊤ : Submodule ℂ (B ⧸ I)).subtype
  obtain ⟨Ψ, hΨ_ucp, hΨ_lift⟩ := @exists_ucp_lift_of_isNuclearCStarAlgebra (B ⧸ I) B
    _ _ _ _ _ hNuc _ _ _ I _ _ _ id_top ⟨rfl, fun _ _ hM ↦ hM⟩
  exact ⟨topLinearToCP Ψ hΨ_ucp.2, hΨ_ucp.1, fun q ↦ hΨ_lift ⟨q, Submodule.mem_top⟩⟩

end ChoiEffros

/-! ### Section 3: Nuclearity of Commutative $C^*$-Algebras and Split Quotients -/

section CommutativeNuclearity

/-- Every commutative $C^*$-algebra `C(X, ℂ)` on a compact Hausdorff space `X` is nuclear,
witnessed by finite open covers and continuous partitions of unity. -/
instance instIsNuclearCStarAlgebraContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : IsNuclearCStarAlgebra C(X, ℂ) where
  approx_cpap F {ε} hε := by
    classical
    by_cases hne : Nonempty X
    · let U : X → Set X := fun x ↦ ⋂ f ∈ F, {y : X | ‖f y - f x‖ < ε / 2}
      have hU_open (x : X) : IsOpen (U x) :=
        isOpen_biInter_finset fun f _ ↦
          isOpen_lt ((f.continuous.sub continuous_const).norm) continuous_const
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
        (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by simp [U, half_pos hε]⟩)
      let e := t.equivFin
      let xPt : Fin t.card → X := fun r ↦ (e.symm r).1
      let s : Fin t.card → Set X := fun r ↦ U (xPt r)
      have hs_cov : (Set.univ : Set X) ⊆ ⋃ r : Fin t.card, s r := fun y hy ↦ by
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hy)
        obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨e ⟨x, hxt⟩, by simpa [s, xPt] using hyx⟩
      obtain ⟨ρ, hρ_supp, hρ_sum, hρ_Icc, -⟩ :=
        exists_continuous_sum_one_of_isOpen_isCompact (fun r ↦ hU_open _) isCompact_univ hs_cov
      let ρC : Fin t.card → C(X, ℂ) := fun r ↦
        ⟨fun y ↦ (ρ r y : ℂ), Complex.continuous_ofReal.comp (ρ r).continuous⟩
      let ρSqrt : Fin t.card → C(X, ℂ) := fun r ↦
        ⟨fun y ↦ (Real.sqrt (ρ r y) : ℂ),
          Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (ρ r).continuous)⟩
      let ψ_hom : C(X, ℂ) →⋆ₙₐ[ℂ] CStarMatrix (Fin t.card) (Fin t.card) ℂ :=
        { toFun f := CStarMatrix.ofMatrix (Matrix.diagonal fun r ↦ f (xPt r))
          map_zero' := by ext i j; by_cases hij : i = j <;> simp [hij]
          map_add' f g := by ext i j; by_cases hij : i = j <;> simp [hij]
          map_smul' c f := by ext i j; by_cases hij : i = j <;> simp [hij]
          map_mul' f g := by
            ext i j
            simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
              ContinuousMap.mul_apply]
            by_cases hij : i = j
            · subst hij
              rw [Fintype.sum_eq_single i]
              · simp
              · intro r hr; simp [hr.symm]
            · simp only [hij, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
              by_cases hir : i = r
              · subst hir; simp [hij]
              · simp [hir]
          map_star' f := by
            ext i j
            simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
              ContinuousMap.star_apply]
            by_cases hij : i = j <;> simp [hij, eq_comm] }
      let ψ : C(X, ℂ) →CP CStarMatrix (Fin t.card) (Fin t.card) ℂ :=
        CompletelyPositiveMap.ofNonUnitalStarAlgHom ψ_hom
      let η_lin : CStarMatrix (Fin t.card) (Fin t.card) ℂ →ₗ[ℂ] C(X, ℂ) :=
        { toFun M := ∑ r : Fin t.card, M r r • ρC r
          map_add' M N := by
            have hadd (r : Fin t.card) : (M + N) r r = M r r + N r r := rfl
            simp_rw [hadd, add_smul, Finset.sum_add_distrib]
          map_smul' c M := by
            ext y
            change (∑ r : Fin t.card, (c * M r r) • ρC r) y =
              c * (∑ r : Fin t.card, M r r • ρC r) y
            simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
              smul_eq_mul, Finset.mul_sum, mul_assoc] }
      have hη_choi : 0 ≤ CStarMatrix.choiMatrix η_lin := by
        let S : CStarMatrix (Fin t.card) (Fin t.card) C(X, ℂ) :=
          CStarMatrix.ofMatrix (Matrix.diagonal ρSqrt)
        have hEq : CStarMatrix.choiMatrix η_lin = star S * S := by
          refine CStarMatrix.ext fun i j ↦ ContinuousMap.ext fun y ↦ ?_
          change (∑ r : Fin t.card, CStarMatrix.stdBasis i j r r • ρC r) y =
            (∑ r : Fin t.card, star (S r i) * S r j) y
          simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
            CStarMatrix.stdBasis_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
            S, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            rw [Fintype.sum_eq_single i (fun r hr ↦ by simp [hr.symm]),
              Fintype.sum_eq_single i (fun r hr ↦ by simp [hr])]
            simp only [and_self, ↓reduceIte, one_smul, ρC, ρSqrt, ContinuousMap.coe_mk,
              Complex.star_def, Complex.conj_ofReal]
            exact_mod_cast (Real.mul_self_sqrt (hρ_Icc i y).1).symm
          · rw [Finset.sum_eq_zero (fun r _ ↦ by
                have hne' : ¬ (i = r ∧ j = r) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
                simp [hne']),
              Finset.sum_eq_zero (fun r _ ↦ by
                by_cases hir : r = i
                · subst hir; simp [hij]
                · simp [hir])]
        exact hEq ▸ star_mul_self_nonneg S
      let η : CStarMatrix (Fin t.card) (Fin t.card) ℂ →CP C(X, ℂ) :=
        CompletelyPositiveMap.ofChoiNonneg η_lin hη_choi
      have hη1 : η 1 = 1 := by
        ext y
        change (∑ r : Fin t.card, (1 : CStarMatrix (Fin t.card) (Fin t.card) ℂ) r r • ρC r) y = 1
        simp only [ContinuousMap.coe_sum, Finset.sum_apply,
          CStarMatrix.one_apply, ↓reduceIte, one_smul, ρC, ContinuousMap.coe_mk]
        have hsum1 : ∑ r : Fin t.card, ρ r y = 1 := by
          simpa [Finset.sum_apply] using hρ_sum (Set.mem_univ y)
        exact_mod_cast hsum1
      refine ⟨t.card, ψ, η, CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom ψ_hom,
        (CompletelyPositiveMap.isContractive_iff_map_one_le_one η).mpr hη1.le, fun f hf ↦ ?_⟩
      have hle : ‖η (ψ f) - f‖ ≤ ε / 2 := by
        rw [ContinuousMap.norm_le _ (half_pos hε).le]
        intro y
        have hsum1 : ∑ r : Fin t.card, ρ r y = 1 := by
          simpa [Finset.sum_apply] using hρ_sum (Set.mem_univ y)
        have hsum1C : (∑ r : Fin t.card, (ρ r y : ℂ)) = 1 := by exact_mod_cast hsum1
        have hηψ : η (ψ f) = ∑ r : Fin t.card, f (xPt r) • ρC r := by
          change ∑ r : Fin t.card, (ψ_hom f) r r • ρC r = _
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [ψ_hom]
        have hdiff : (η (ψ f) - f) y = ∑ r : Fin t.card, (ρ r y : ℂ) * (f (xPt r) - f y) := by
          rw [ContinuousMap.sub_apply, hηψ]
          simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
            smul_eq_mul, ρC, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hsum1C, one_mul]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        rw [hdiff]
        calc ‖∑ r : Fin t.card, (ρ r y : ℂ) * (f (xPt r) - f y)‖
            ≤ ∑ r : Fin t.card, ‖(ρ r y : ℂ) * (f (xPt r) - f y)‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin t.card, ρ r y * (ε / 2) := Finset.sum_le_sum fun r _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_Icc r y).1]
              by_cases h0 : ρ r y = 0
              · simp [h0]
              · have hyU : y ∈ U (xPt r) := hρ_supp r (subset_tsupport _ h0)
                have hlt : ‖f y - f (xPt r)‖ < ε / 2 :=
                  Set.mem_iInter.mp (Set.mem_iInter.mp hyU f) hf
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_left hlt.le (hρ_Icc r y).1
          _ = ε / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
      linarith
    · have : IsEmpty X := not_nonempty_iff.mp hne
      refine ⟨0, 0, 0, CompletelyPositiveMap.isContractive_zero,
        CompletelyPositiveMap.isContractive_zero, fun f _ ↦ ?_⟩
      have hf0 : f = 0 := by ext x; exact (IsEmpty.false x).elim
      simpa [hf0] using hε

/-- Every commutative unital $C^*$-algebra `A` is nuclear, via Gelfand duality
`gelfandStarTransform A : A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)`. -/
theorem isNuclearCStarAlgebra_of_comm {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsNuclearCStarAlgebra A :=
  (gelfandStarTransform A).isNuclearCStarAlgebra_iff.mpr inferInstance

/-- If `B` is a nuclear $C^*$-algebra and `I` is a closed two-sided ideal admitting a contractive
completely positive splitting `σ : (B ⧸ I) →CP B` of the quotient map, then `B ⧸ I` is nuclear. -/
theorem isNuclearCStarAlgebra_quotient_of_exists_ccp_splitting {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [IsNuclearCStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (hsplit : ∃ σ : (B ⧸ I) →CP B, σ.IsContractive ∧
      ∀ q : B ⧸ I, TwoSidedIdeal.Quotient.mkStarAlgHom I (σ q) = q) :
    IsNuclearCStarAlgebra (B ⧸ I) := by
  obtain ⟨σ, hσ_contr, hσ_right⟩ := hsplit
  exact IsNuclearCStarAlgebra.of_ccp_retract σ
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom (TwoSidedIdeal.Quotient.mkStarAlgHom I))
    hσ_contr (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _) hσ_right

end CommutativeNuclearity

end CStarAlgebra

/-! ### Section 4: Finite-Dimensional OMAX Lifting and Non-Separable Sharpness Counterexample -/

namespace Submodule

section FiniteDimOMAXLifting

private lemma isCompact_pos_sphere {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : Submodule ℂ A) [FiniteDimensional ℂ S] :
    IsCompact {x : S | 0 ≤ (x : A) ∧ ‖x‖ = 1} :=
  (show {x : S | 0 ≤ (x : A) ∧ ‖x‖ = 1} = {x : S | 0 ≤ (x : A)} ∩ Metric.sphere (0 : S) 1 by
    ext x; simp) ▸
    (isCompact_sphere (0 : S) 1).of_isClosed_subset
      ((isClosed_Ici.preimage continuous_subtype_val).inter Metric.isClosed_sphere)
      Set.inter_subset_right

private lemma exists_faithful_state_on_finiteDimensional {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S) :
    ∃ (ω : S →ₗ[ℂ] ℂ) (c₀ : ℝ), 0 < c₀ ∧ ω ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x) ∧
      (∀ x : S, ‖ω x‖ ≤ ‖x‖) ∧
      (∀ x : S, 0 ≤ (x : A) → ‖x‖ = 1 → (c₀ : ℂ) ≤ ω x) := by
  classical
  let K : Set S := {x : S | 0 ≤ (x : A) ∧ ‖x‖ = 1}
  have hK_cpt : IsCompact K := isCompact_pos_sphere S
  have hK_ne : K.Nonempty := ⟨⟨1, hS.one_mem⟩, zero_le_one, by change ‖(1 : A)‖ = 1; exact norm_one⟩
  have hex_state : ∀ x : S, ∃ s : WeakDual ℂ A, s ∈ TauCeti.stateSpace A ∧
      (0 ≤ (x : A) → s (x : A) = (‖(x : A)‖ : ℂ)) := fun x ↦ by
    by_cases hx : 0 ≤ (x : A)
    · obtain ⟨s, hs, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm hx
      exact ⟨s, hs.1, fun _ ↦ hval⟩
    · obtain ⟨s, hs, -⟩ :=
        TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm (zero_le_one : (0 : A) ≤ 1)
      exact ⟨s, hs.1, fun h ↦ (hx h).elim⟩
  choose st hst_mem hst_val using hex_state
  let U : S → Set S := fun x ↦ {y : S | (1 / 2 : ℝ) < (st x (y : A)).re}
  have hU_open (x : S) : IsOpen (U x) := isOpen_lt continuous_const <|
    Complex.continuous_re.comp
      ((WeakDual.toStrongDual (st x)).continuous.comp continuous_subtype_val)
  have hK_cov : K ⊆ ⋃ x ∈ K, U x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, by
      change (1 / 2 : ℝ) < (st x (x : A)).re
      rw [hst_val x hx.1, show ‖(x : A)‖ = 1 from hx.2, Complex.ofReal_one, Complex.one_re]
      norm_num⟩⟩
  obtain ⟨tSet, _, ht_fin, ht_cov⟩ :=
    hK_cpt.elim_finite_subcover_image (fun x _ ↦ hU_open x) hK_cov
  let t : Finset S := ht_fin.toFinset
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht_cov hx₀)
    obtain ⟨hxt, -⟩ := Set.mem_iUnion.mp hx
    exact ⟨x, ht_fin.mem_toFinset.mpr hxt⟩
  have hm_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht_ne.card_pos
  let invCard : ℝ := (t.card : ℝ)⁻¹
  have hinv_nn : 0 ≤ invCard := inv_nonneg.mpr hm_pos.le
  let ω : S →ₗ[ℂ] ℂ :=
    { toFun y := (invCard : ℂ) * ∑ x ∈ t, st x (y : A)
      map_add' y z := by
        simp only [Submodule.coe_add]
        have hadd (x : S) : st x ((y : A) + (z : A)) = st x (y : A) + st x (z : A) :=
          map_add (WeakDual.toStrongDual (st x)) (y : A) (z : A)
        simp_rw [hadd, Finset.sum_add_distrib, mul_add]
      map_smul' c y := by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        have hsmul (x : S) : st x (c • (y : A)) = c * st x (y : A) :=
          map_smul (WeakDual.toStrongDual (st x)) c (y : A)
        simp_rw [hsmul, ← Finset.mul_sum]; ring }
  refine ⟨ω, (2 * (t.card : ℝ))⁻¹, by positivity, ?_, ?_, ?_, ?_⟩
  · change (invCard : ℂ) * ∑ x ∈ t, st x (1 : A) = 1
    have h1 : ∑ x ∈ t, st x (1 : A) = ((t.card : ℝ) : ℂ) := by
      calc ∑ x ∈ t, st x (1 : A) = ∑ _x ∈ t, (1 : ℂ) :=
            Finset.sum_congr rfl fun x _ ↦ TauCeti.map_one_of_mem_stateSpace (hst_mem x)
        _ = (t.card : ℂ) := by simp
        _ = ((t.card : ℝ) : ℂ) := by rw [Complex.ofReal_natCast]
    have hmul : invCard * (t.card : ℝ) = 1 := inv_mul_cancel₀ hm_pos.ne'
    rw [h1, ← Complex.ofReal_mul, hmul, Complex.ofReal_one]
  · intro y hy
    change 0 ≤ (invCard : ℂ) * ∑ x ∈ t, st x (y : A)
    have hinvC : (0 : ℂ) ≤ (invCard : ℂ) := by exact_mod_cast hinv_nn
    exact mul_nonneg hinvC (Finset.sum_nonneg fun x _ ↦
      TauCeti.map_nonneg_of_mem_stateSpace (hst_mem x) hy)
  · intro y
    change ‖(invCard : ℂ) * ∑ x ∈ t, st x (y : A)‖ ≤ ‖y‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv_nn]
    have hsum : ‖∑ x ∈ t, st x (y : A)‖ ≤ (t.card : ℝ) * ‖y‖ :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun x _ ↦
          TauCeti.norm_apply_le_of_mem_stateSpace (hst_mem x) (y : A)).trans_eq (by simp)
    calc invCard * ‖∑ x ∈ t, st x (y : A)‖
        ≤ invCard * ((t.card : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hsum hinv_nn
      _ = ‖y‖ := by dsimp only [invCard]; field_simp [hm_pos.ne']
  · intro y hy hy_norm
    have hyK : y ∈ K := ⟨hy, hy_norm⟩
    obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp (ht_cov hyK)
    obtain ⟨hx₀t, hyU⟩ := Set.mem_iUnion.mp hx₀
    have hx₀_mem : x₀ ∈ t := ht_fin.mem_toFinset.mpr hx₀t
    have hre_ge : (1 / 2 : ℝ) ≤ (∑ x ∈ t, st x (y : A)).re := by
      rw [Complex.re_sum]
      have hterm_nn : ∀ x ∈ t, (0 : ℝ) ≤ (st x (y : A)).re := fun x _ ↦
        (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace (hst_mem x) hy)).1
      have hsingle : (st x₀ (y : A)).re ≤ ∑ x ∈ t, (st x (y : A)).re :=
        Finset.single_le_sum hterm_nn hx₀_mem
      exact le_trans (le_of_lt hyU) hsingle
    have him_zero : (∑ x ∈ t, st x (y : A)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun x _ ↦
        (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace (hst_mem x) hy)).2.symm
    have hω_re : (ω y).re = invCard * (∑ x ∈ t, st x (y : A)).re := by
      change ((invCard : ℂ) * ∑ x ∈ t, st x (y : A)).re = _
      rw [Complex.re_ofReal_mul]
    have hω_im : (ω y).im = 0 := by
      change ((invCard : ℂ) * ∑ x ∈ t, st x (y : A)).im = 0
      rw [Complex.im_ofReal_mul, him_zero, mul_zero]
    rw [Complex.le_def]
    refine ⟨?_, by simp [hω_im]⟩
    rw [Complex.ofReal_re, hω_re]
    calc (2 * (t.card : ℝ))⁻¹ = invCard * (1 / 2 : ℝ) := by
          dsimp only [invCard]; field_simp [hm_pos.ne']
      _ ≤ invCard * (∑ x ∈ t, st x (y : A)).re :=
          mul_le_mul_of_nonneg_left hre_ge hinv_nn

private lemma exists_unital_star_linear_lift {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ)
    (ω : S →ₗ[ℂ] ℂ) (hω1 : ω ⟨1, hS.one_mem⟩ = 1) :
    ∃ ψ₀ : S →ₗ[ℂ] B, ψ₀ ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, ψ₀ ⟨star (x : A), hS.star_mem x.2⟩ = star (ψ₀ x)) ∧
      (∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ₀ x) = φ x) := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let b := Module.finBasis ℂ S
  have hlift (i : Fin (Module.finrank ℂ S)) : ∃ y : B, π y = φ (b i) :=
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (φ (b i))
  choose y hy using hlift
  let ψ₁ : S →ₗ[ℂ] B := b.constr ℂ y
  have hπψ₁ : ∀ x : S, π (ψ₁ x) = φ x := by
    have hcomp : π.toLinearMap.comp ψ₁ = φ := b.ext fun i ↦ by
      simp [ψ₁, hy i]
      rfl
    intro x; exact congrArg (fun f : S →ₗ[ℂ] (B ⧸ I) ↦ f x) hcomp
  let v₁ : S := ⟨1, hS.one_mem⟩
  let ψ₂ : S →ₗ[ℂ] B :=
    { toFun x := ψ₁ x + ω x • (1 - ψ₁ v₁)
      map_add' x z := by simp [map_add, add_smul]; abel
      map_smul' c x := by simp [map_smul, smul_add, mul_smul] }
  have hψ₂_1 : ψ₂ v₁ = 1 := by
    change ψ₁ v₁ + ω v₁ • (1 - ψ₁ v₁) = 1
    rw [hω1, one_smul, add_sub_cancel]
  have hπψ₂ : ∀ x : S, π (ψ₂ x) = φ x := fun x ↦ by
    change π (ψ₁ x + ω x • (1 - ψ₁ v₁)) = φ x
    have hφv₁ : φ v₁ = 1 := hφ.1
    rw [map_add, map_smul, map_sub, map_one, hπψ₁ x, hπψ₁ v₁, hφv₁, sub_self,
      CStarAlgebra.smul_zero_quotient I, add_zero]
  let ψ₀ : S →ₗ[ℂ] B :=
    { toFun x := (2⁻¹ : ℂ) • (ψ₂ x + star (ψ₂ ⟨star (x : A), hS.star_mem x.2⟩))
      map_add' x z := by
        have hst : (⟨star ((x + z : S) : A), hS.star_mem (x + z).2⟩ : S) =
            ⟨star (x : A), hS.star_mem x.2⟩ + ⟨star (z : A), hS.star_mem z.2⟩ := by
          ext; simp [star_add]
        rw [hst, map_add, map_add, star_add, smul_add]
        simp only [smul_add]; abel
      map_smul' c x := by
        have hst : (⟨star ((c • x : S) : A), hS.star_mem (c • x).2⟩ : S) =
            star c • ⟨star (x : A), hS.star_mem x.2⟩ := by
          ext; simp [star_smul]
        rw [hst, map_smul, map_smul, star_smul, star_star, ← smul_add, smul_comm]
        rfl }
  refine ⟨ψ₀, ?_, ?_, ?_⟩
  · have hst1 : (⟨star (v₁ : A), hS.star_mem v₁.2⟩ : S) = v₁ := by ext; simp [v₁]
    change (2⁻¹ : ℂ) • (ψ₂ v₁ + star (ψ₂ ⟨star (v₁ : A), hS.star_mem v₁.2⟩)) = 1
    rw [hst1, hψ₂_1, star_one, ← two_smul ℂ (1 : B), smul_smul]; norm_num
  · intro x
    have hst : (⟨star (star (x : A)), hS.star_mem (hS.star_mem x.2)⟩ : S) = x := by
      ext; simp
    change (2⁻¹ : ℂ) • (ψ₂ ⟨star (x : A), hS.star_mem x.2⟩ +
        star (ψ₂ ⟨star (star (x : A)), hS.star_mem (hS.star_mem x.2)⟩)) =
      star ((2⁻¹ : ℂ) • (ψ₂ x + star (ψ₂ ⟨star (x : A), hS.star_mem x.2⟩)))
    rw [hst, star_smul, star_add, star_star,
      show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by norm_num, add_comm]
  · intro x
    have hφst : φ ⟨star (x : A), hS.star_mem x.2⟩ = star (φ x) := hφ.map_star x.2
    have h2 : φ x + φ x = (2 : ℂ) • φ x := by
      rw [Algebra.smul_def, map_ofNat, two_mul]
    change π ((2⁻¹ : ℂ) • (ψ₂ x + star (ψ₂ ⟨star (x : A), hS.star_mem x.2⟩))) = φ x
    rw [map_smul, map_add, map_star, hπψ₂ x, hπψ₂ ⟨star (x : A), hS.star_mem x.2⟩,
      hφst, star_star, h2, CStarAlgebra.smul_smul_quotient I,
      show (2⁻¹ : ℂ) * 2 = 1 by norm_num, CStarAlgebra.one_smul_quotient I]

private lemma cfc_sqrt_one_sub_props {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    {e : B} (heI : e ∈ I) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    let b := cfc Real.sqrt (1 - e)
    IsSelfAdjoint b ∧ b * b = 1 - e ∧ ‖b‖ ≤ 1 ∧
      TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = 1 := by
  have h1e0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have h1e1 : 1 - e ≤ 1 := sub_le_self 1 he0
  set b := cfc Real.sqrt (1 - e)
  have hb_sa : IsSelfAdjoint b := cfc_predicate Real.sqrt (1 - e)
  have hb_sq : b * b = 1 - e := by
    rw [← cfc_mul Real.sqrt Real.sqrt (1 - e) Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    conv_rhs => rw [← cfc_id ℝ (1 - e) h1e0.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h1e0 ht)
  have hb_norm : ‖b‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have ht1 : t ≤ 1 :=
      (le_algebraMap_iff_spectrum_le (a := 1 - e) (r := (1 : ℝ))).mp (by simpa using h1e1) t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact Real.sqrt_le_one.mpr ht1
  have hπb : TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = 1 := by
    have hb_eq : b = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) e := by
      have h1e : 1 - e = cfc (fun t : ℝ ↦ 1 - t) e := by
        rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t ↦ t) e continuous_const.continuousOn
          continuous_id.continuousOn, cfc_const_one ℝ e, cfc_id' ℝ e he0.isSelfAdjoint]
      change cfc Real.sqrt (1 - e) = _
      conv_lhs => rw [h1e]
      exact (cfc_comp Real.sqrt (fun t : ℝ ↦ 1 - t) e he0.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (continuous_const.sub continuous_id).continuousOn).symm
    have hπe : TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I e = 0 := by
      rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact heI
    have hspec : ∀ t ∈ quasispectrum ℝ (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I e),
        Real.sqrt (1 - t) = 1 := fun t ht ↦ by
      rw [hπe, quasispectrum.zero_eq] at ht
      rw [Set.mem_singleton_iff.mp ht, sub_zero, Real.sqrt_one]
    have h := CStarAlgebra.mkUnitalStarAlgHom_cfc_eq_algebraMap I
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)) he0.isSelfAdjoint hspec
    rw [hb_eq]
    exact h.trans (by rw [Complex.ofReal_one, map_one])
  exact ⟨hb_sa, hb_sq, hb_norm, hπb⟩

private lemma exists_pos_decomp_of_ge_smul_one {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {a : B} (ha_sa : IsSelfAdjoint a) {η : ℝ}
    (hq_nn : 0 ≤ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (a - (η : ℂ) • (1 : B))) :
    ∃ (P : B) (Z : I), 0 ≤ P ∧ IsSelfAdjoint (Z : B) ∧ a = (η : ℂ) • (1 : B) + P + (Z : B) := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  obtain ⟨P, hP_nn, hπP, -⟩ := TwoSidedIdeal.Quotient.exists_nonneg_lift_norm_eq I hq_nn
  let Zval : B := a - (η : ℂ) • (1 : B) - P
  have hZ_mem : Zval ∈ I := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      ← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    have hπP' : π P = π (a - (η : ℂ) • (1 : B)) := by
      rw [show π P = TwoSidedIdeal.Quotient.mkStarAlgHom I P by
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.mkStarAlgHom_apply], hπP]
    change π (a - (η : ℂ) • (1 : B) - P) = 0
    rw [map_sub, hπP', sub_self]
  have hZ_sa : IsSelfAdjoint Zval :=
    (ha_sa.sub (by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal])).sub
      hP_nn.isSelfAdjoint
  exact ⟨P, ⟨Zval, hZ_mem⟩, hP_nn, hZ_sa, by dsimp only [Zval]; abel⟩

private lemma nonneg_of_pos_decomp_approx {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {e b P Z d : B} {η : ℝ} {z : ℂ}
    (he0 : 0 ≤ e) (hb_sa : IsSelfAdjoint b) (hb_sq : b * b = 1 - e) (hb_norm : ‖b‖ ≤ 1)
    (hP : 0 ≤ P) (hZ_sa : IsSelfAdjoint Z) (hd_sa : IsSelfAdjoint d) (hη : 0 < η)
    (hcomm : ‖b * Z - Z * b‖ < η / 8) (hleft : ‖(1 - e) * Z‖ < η / 8)
    (hd_norm : ‖d‖ < η / 4) (hz : (η : ℂ) ≤ z) :
    0 ≤ b * ((η : ℂ) • (1 : B) + P + Z + d) * b + z • e := by
  let W : B := b * Z * b + b * d * b
  have hW_sa : IsSelfAdjoint W :=
    (show IsSelfAdjoint (b * Z * b) by
      rw [IsSelfAdjoint, star_mul, star_mul, hb_sa.star_eq, hZ_sa.star_eq, mul_assoc]).add
      (show IsSelfAdjoint (b * d * b) by
        rw [IsSelfAdjoint, star_mul, star_mul, hb_sa.star_eq, hd_sa.star_eq, mul_assoc])
  have hbZb : ‖b * Z * b‖ < η / 4 := by
    have hsplit : b * Z * b = b * (Z * b - b * Z) + (1 - e) * Z := by
      calc b * Z * b = b * (Z * b - b * Z) + (b * b) * Z := by noncomm_ring
        _ = b * (Z * b - b * Z) + (1 - e) * Z := by rw [hb_sq]
    have h1 : ‖b * (Z * b - b * Z)‖ < η / 8 := by
      calc ‖b * (Z * b - b * Z)‖ ≤ ‖b‖ * ‖Z * b - b * Z‖ := norm_mul_le _ _
        _ ≤ 1 * ‖b * Z - Z * b‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)
        _ = ‖b * Z - Z * b‖ := one_mul _
        _ < η / 8 := hcomm
    calc ‖b * Z * b‖ ≤ ‖b * (Z * b - b * Z)‖ + ‖(1 - e) * Z‖ := hsplit ▸ norm_add_le _ _
      _ < η / 8 + η / 8 := add_lt_add h1 hleft
      _ = η / 4 := by ring
  have hbdb : ‖b * d * b‖ < η / 4 := by
    calc ‖b * d * b‖ ≤ ‖b * d‖ * ‖b‖ := norm_mul_le _ _
      _ ≤ (‖b‖ * ‖d‖) * 1 := mul_le_mul (norm_mul_le _ _) hb_norm (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * ‖d‖) * 1 := by gcongr
      _ = ‖d‖ := by ring
      _ < η / 4 := hd_norm
  have hW_norm : ‖W‖ ≤ η := by
    calc ‖W‖ ≤ ‖b * Z * b‖ + ‖b * d * b‖ := norm_add_le _ _
      _ ≤ η / 4 + η / 4 := add_le_add hbZb.le hbdb.le
      _ ≤ η := by linarith
  have hηW : 0 ≤ (η : ℂ) • (1 : B) + W := by
    have h1 : -(‖W‖ • (1 : B)) ≤ W := by
      simpa [Algebra.algebraMap_eq_smul_one] using hW_sa.neg_algebraMap_norm_le_self
    have h2 : -(η • (1 : B)) ≤ -(‖W‖ • (1 : B)) :=
      neg_le_neg_iff.mpr (smul_le_smul_of_nonneg_right hW_norm zero_le_one)
    have h3 : 0 ≤ η • (1 : B) + W := by
      have := neg_le_iff_add_nonneg'.mp (h2.trans h1); simpa [add_comm] using this
    simpa [Complex.real_smul] using h3
  have hP_conj : 0 ≤ b * P * b := by
    rw [show b * P * b = star b * P * b by rw [hb_sa.star_eq]]
    exact map_nonneg (CompletelyPositiveMap.conj b) hP
  have hze : 0 ≤ (z - (η : ℂ)) • e := by
    have hdiff_nn : (0 : ℂ) ≤ z - (η : ℂ) := sub_nonneg.mpr hz
    have hre : 0 ≤ (z - (η : ℂ)).re := (Complex.nonneg_iff.mp hdiff_nn).1
    have him : (z - (η : ℂ)).im = 0 := (Complex.nonneg_iff.mp hdiff_nn).2.symm
    have hreal : z - (η : ℂ) = ((z - (η : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [him, Complex.ofReal_im])
    rw [hreal]; exact CStarAlgebra.ofReal_smul_nonneg_cstar hre he0
  have hdecomp : b * ((η : ℂ) • (1 : B) + P + Z + d) * b + z • e =
      b * P * b + (z - (η : ℂ)) • e + ((η : ℂ) • (1 : B) + W) := by
    have hterm : b * ((η : ℂ) • (1 : B)) * b = (η : ℂ) • (1 : B) - (η : ℂ) • e := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hb_sq, smul_sub]
    calc b * ((η : ℂ) • (1 : B) + P + Z + d) * b + z • e
        = b * ((η : ℂ) • (1 : B)) * b + b * P * b + W + z • e := by dsimp only [W]; noncomm_ring
      _ = ((η : ℂ) • (1 : B) - (η : ℂ) • e) + b * P * b + W + z • e := by rw [hterm]
      _ = b * P * b + (z - (η : ℂ)) • e + ((η : ℂ) • (1 : B) + W) := by rw [sub_smul]; abel
  rw [hdecomp]
  exact add_nonneg (add_nonneg hP_conj hze) hηW

private lemma exists_positive_approx_lift_of_finiteDimensional {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ)
    (ω : S →ₗ[ℂ] ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hω1 : ω ⟨1, hS.one_mem⟩ = 1)
    (hω_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ ω x)
    (hω_lb : ∀ x : S, 0 ≤ (x : A) → ‖x‖ = 1 → (c₀ : ℂ) ≤ ω x)
    (ψ₀ : S →ₗ[ℂ] B) (hψ₀_1 : ψ₀ ⟨1, hS.one_mem⟩ = 1)
    (hψ₀_star : ∀ x : S, ψ₀ ⟨star (x : A), hS.star_mem x.2⟩ = star (ψ₀ x))
    (hψ₀_lift : ∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ₀ x) = φ x)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ψ : S →ₗ[ℂ] B, ψ ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, 0 ≤ (x : A) → 0 ≤ ψ x) ∧
      (∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) =
        (r : ℂ) • φ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B ⧸ I))) := by
  classical
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let ψr : S →ₗ[ℂ] B :=
    { toFun x := (r : ℂ) • ψ₀ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B))
      map_add' x y := by simp [map_add, add_smul, smul_add]; abel
      map_smul' c x := by simp [map_smul, smul_add, smul_comm c, mul_smul] }
  have hψr_1 : ψr ⟨1, hS.one_mem⟩ = 1 := by
    change (r : ℂ) • ψ₀ ⟨1, hS.one_mem⟩ + ((1 - r : ℝ) : ℂ) • (ω ⟨1, hS.one_mem⟩ • (1 : B)) = 1
    rw [hψ₀_1, hω1, one_smul, ← add_smul,
      show (r : ℂ) + ((1 - r : ℝ) : ℂ) = 1 by exact_mod_cast add_sub_cancel r 1, one_smul]
  have hψr_sa : ∀ x : S, IsSelfAdjoint (x : A) → IsSelfAdjoint (ψr x) := fun x hx ↦ by
    have hx' : (⟨star (x : A), hS.star_mem x.2⟩ : S) = x := Subtype.ext hx.star_eq
    have hψ₀_sa : IsSelfAdjoint (ψ₀ x) := (hx' ▸ hψ₀_star x).symm
    have hω_sa : IsSelfAdjoint (ω x) :=
      (hx' ▸ Submodule.map_star_of_positive hS ω hω_pos x.2).symm
    change star ((r : ℂ) • ψ₀ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B))) =
      (r : ℂ) • ψ₀ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B))
    rw [star_add, star_smul, star_smul, star_smul, star_one, hψ₀_sa.star_eq, hω_sa.star_eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hπψr : ∀ x : S, π (ψr x) = (r : ℂ) • φ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B ⧸ I)) :=
    fun x ↦ by
      change π ((r : ℂ) • ψ₀ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B))) = _
      rw [map_add, map_smul, map_smul, map_smul, map_one, hψ₀_lift x]
  obtain ⟨L₀, hL₀_pos, hL₀_bd⟩ :=
    SemilinearMapClass.bound_of_continuous ψr (LinearMap.continuous_of_finiteDimensional ψr)
  let η : ℝ := (1 - r) * c₀
  have hη : 0 < η := mul_pos (sub_pos.mpr hr1) hc₀
  have hη_le_c₀ : η ≤ c₀ := by nlinarith
  let δ : ℝ := η / (4 * L₀)
  have hδ : 0 < δ := by positivity
  let K : Set S := {x : S | 0 ≤ (x : A) ∧ ‖x‖ = 1}
  obtain ⟨FKSet, hFK_sub, hFK_fin, hFK_cov⟩ :=
    (isCompact_pos_sphere S).elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Metric.mem_ball_self hδ⟩⟩)
  let FK : Finset S := hFK_fin.toFinset
  have hdec_all : ∀ x : FK, ∃ (P : B) (Z : I),
      0 ≤ P ∧ IsSelfAdjoint (Z : B) ∧ ψr x.1 = (η : ℂ) • (1 : B) + P + (Z : B) := fun x ↦ by
    have hx : x.1 ∈ K := hFK_sub (hFK_fin.mem_toFinset.mp x.2)
    refine exists_pos_decomp_of_ge_smul_one I (hψr_sa x.1 hx.1.isSelfAdjoint) ?_
    rw [map_sub, hπψr x.1, map_smul, map_one, sub_nonneg]
    have hφx : 0 ≤ (r : ℂ) • φ x.1 :=
      CStarAlgebra.ofReal_smul_nonneg_quotient I hr0.le (hφ.2.map_nonneg hx.1)
    have hω_ge : (η : ℂ) • (1 : B ⧸ I) ≤ ((1 - r : ℝ) : ℂ) • (ω x.1 • (1 : B ⧸ I)) := by
      rw [CStarAlgebra.smul_smul_quotient I, ← sub_nonneg, ← CStarAlgebra.sub_smul_quotient I]
      have hdiff_nn : (0 : ℂ) ≤ ((1 - r : ℝ) : ℂ) * ω x.1 - (η : ℂ) := by
        rw [sub_nonneg,
          show (η : ℂ) = ((1 - r : ℝ) : ℂ) * (c₀ : ℂ) by dsimp only [η]; push_cast; rfl]
        exact mul_le_mul_of_nonneg_left (hω_lb x.1 hx.1 hx.2)
          (by exact_mod_cast (sub_pos.mpr hr1).le)
      have hre : 0 ≤ (((1 - r : ℝ) : ℂ) * ω x.1 - (η : ℂ)).re := (Complex.nonneg_iff.mp hdiff_nn).1
      have him : (((1 - r : ℝ) : ℂ) * ω x.1 - (η : ℂ)).im = 0 :=
        (Complex.nonneg_iff.mp hdiff_nn).2.symm
      rw [show ((1 - r : ℝ) : ℂ) * ω x.1 - (η : ℂ) =
          ((((1 - r : ℝ) : ℂ) * ω x.1 - (η : ℂ)).re : ℂ) from
        Complex.ext rfl (by rw [him, Complex.ofReal_im])]
      exact CStarAlgebra.ofReal_smul_nonneg_quotient I hre zero_le_one
    exact hω_ge.trans (le_add_of_nonneg_left hφx)
  choose Pf Zf hP_nn hZ_sa hPZ_eq using hdec_all
  let FI : Finset I := Finset.univ.image Zf
  let SB : Finset B := Finset.univ.image (fun x : FK ↦ (Zf x : B))
  obtain ⟨e, heI, he0, he1, heF, -, -, heSqrt1⟩ :=
    TwoSidedIdeal.exists_quasicentral_approxUnit I SB FI (ε := η / 8) (by positivity)
  obtain ⟨hb_sa, hb_sq, hb_norm, hπb⟩ := cfc_sqrt_one_sub_props I heI he0 he1
  set b := cfc Real.sqrt (1 - e)
  let ψ : S →ₗ[ℂ] B :=
    { toFun x := b * ψr x * b + ω x • e
      map_add' x y := by simp only [map_add, add_smul]; noncomm_ring
      map_smul' c x := by
        simp only [map_smul, RingHom.id_apply, smul_add, mul_smul_comm, smul_mul_assoc,
          smul_eq_mul, mul_smul] }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change b * ψr ⟨1, hS.one_mem⟩ * b + ω ⟨1, hS.one_mem⟩ • e = 1
    rw [hψr_1, hω1, mul_one, one_smul, hb_sq, sub_add_cancel]
  · intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]
    · have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : S := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hu_nn : 0 ≤ (u : A) :=
        CStarAlgebra.ofReal_smul_nonneg_cstar (inv_nonneg.mpr hny_pos.le) hy
      have hu_norm : ‖u‖ = 1 := by
        change ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hny_pos.le),
          inv_mul_cancel₀ hny_pos.ne']
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hFK_cov ⟨hu_nn, hu_norm⟩)
      obtain ⟨hxFK_set, hux_ball⟩ := Set.mem_iUnion.mp hx
      let x' : FK := ⟨x, hFK_fin.mem_toFinset.mpr hxFK_set⟩
      have hux_norm : ‖u - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hux_ball
      have hu_pos : 0 ≤ ψ u := by
        have hu_eq : ψr u = (η : ℂ) • (1 : B) + Pf x' + (Zf x' : B) + ψr (u - x) := by
          rw [← hPZ_eq x', ← map_add, add_sub_cancel]
        change 0 ≤ b * ψr u * b + ω u • e
        rw [hu_eq]
        refine nonneg_of_pos_decomp_approx he0 hb_sa hb_sq hb_norm (hP_nn x') (hZ_sa x')
          (hψr_sa _ (hu_nn.isSelfAdjoint.sub (hFK_sub hxFK_set).1.isSelfAdjoint)) hη
          (heSqrt1 _ (Finset.mem_image.mpr ⟨x', Finset.mem_univ x', rfl⟩))
          (heF _ (Finset.mem_image_of_mem Zf (Finset.mem_univ x'))) ?_
          ((by exact_mod_cast hη_le_c₀ : (η : ℂ) ≤ (c₀ : ℂ)).trans (hω_lb u hu_nn hu_norm))
        calc ‖ψr (u - x)‖ ≤ L₀ * ‖u - x‖ := hL₀_bd (u - x)
          _ < L₀ * δ := mul_lt_mul_of_pos_left hux_norm hL₀_pos
          _ = η / 4 := by dsimp only [δ]; field_simp [hL₀_pos.ne']
      have hy_eq : y = ((‖y‖ : ℝ) : ℂ) • u := by
        dsimp only [u]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hny_pos.ne', Complex.ofReal_one,
          one_smul]
      rw [hy_eq, map_smul]
      exact CStarAlgebra.ofReal_smul_nonneg_cstar hny_pos.le hu_pos
  · intro x
    have hπe : π e = 0 := by
      rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact heI
    change π (b * ψr x * b + ω x • e) = _
    rw [map_add, map_mul, map_mul, map_smul, hπb, hπe, one_mul, mul_one,
      CStarAlgebra.smul_zero_quotient I, add_zero, hπψr x]

/-- **Finite-Dimensional OMAX Lifting Theorem (Kavruk 2014, Lemma 9.10, repaired).** Every
finite-dimensional OMAX operator system `S ≤ A` in a nontrivial unital $C^*$-algebra `A` satisfies
the lifting property `Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_of_isOMAX_of_finiteDimensional.{u, v} {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (hOM : S.IsOMAX hS) : S.HasLiftingProperty.{u, v} hS := by
  intro B _ _ _ I _ _ _ φ hφ
  obtain ⟨ω, c₀, hc₀, hω1, hω_pos, hω_norm, hω_lb⟩ :=
    exists_faithful_state_on_finiteDimensional S hS
  obtain ⟨ψ₀, hψ₀_1, hψ₀_star, hψ₀_lift⟩ :=
    exists_unital_star_linear_lift S hS I φ hφ ω hω1
  have happrox : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) - φ x‖ < ε := by
    intro F ε hε
    let M : ℝ := ((F.sup (fun x ↦ ‖x‖₊) : NNReal) : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hM_ge : ∀ x ∈ F, ‖x‖ ≤ M := fun x hx ↦ by
      have hle : (‖x‖₊ : ℝ) ≤ ((F.sup (fun y ↦ ‖y‖₊) : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦ ‖y‖₊) hx)
      have hval : (‖x‖₊ : ℝ) = ‖x‖ := rfl
      linarith
    let t : ℝ := min (1 / 2) (ε / (4 * M))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let r : ℝ := 1 - t
    have hr0 : 0 < r := sub_pos.mpr ht1
    have hr1 : r < 1 := sub_lt_self 1 ht0
    obtain ⟨ψ, hψ1, hψ_pos, hψ_quot⟩ :=
      exists_positive_approx_lift_of_finiteDimensional S hS I φ hφ ω hc₀ hω1 hω_pos hω_lb
        ψ₀ hψ₀_1 hψ₀_star hψ₀_lift hr0 hr1
    have hψ_cp : PaperLib.Submodule.IsCompletelyPositiveOn S ψ :=
      (isOMAX_iff_forall_cstar.{u, v} hS).mp hOM B ψ hψ_pos
    refine ⟨ψ, hψ_cp, hψ1, fun x hx ↦ ?_⟩
    rw [hψ_quot x]
    have hdiff :
        (r : ℂ) • φ x + ((1 - r : ℝ) : ℂ) • (ω x • (1 : B ⧸ I)) - φ x =
          (t : ℂ) • (ω x • (1 : B ⧸ I) - φ x) := by
      have h1r : (1 - r : ℝ) = t := by dsimp only [r]; ring
      have hr_sub : (r : ℂ) - 1 = -(t : ℂ) := by
        dsimp only [r]; push_cast; ring
      rw [h1r, CStarAlgebra.smul_sub_quotient I (t : ℂ) (ω x • (1 : B ⧸ I)) (φ x)]
      calc (r : ℂ) • φ x + (t : ℂ) • (ω x • (1 : B ⧸ I)) - φ x
          = ((r : ℂ) - 1) • φ x + (t : ℂ) • (ω x • (1 : B ⧸ I)) := by
              rw [CStarAlgebra.sub_smul_quotient I, CStarAlgebra.one_smul_quotient I]; abel
        _ = (t : ℂ) • (ω x • (1 : B ⧸ I)) - (t : ℂ) • φ x := by
              rw [hr_sub, CStarAlgebra.neg_smul_quotient I]; abel
    rw [hdiff]
    have h1_le : ‖(1 : B ⧸ I)‖ ≤ 1 := by
      by_cases hnt : Nontrivial (B ⧸ I)
      · exact norm_one.le
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [Subsingleton.elim (1 : B ⧸ I) 0, norm_zero]; exact zero_le_one
    have hω_bd : ‖ω x • (1 : B ⧸ I)‖ ≤ ‖x‖ :=
      (CStarAlgebra.norm_smul_quotient_le I (ω x) 1).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) h1_le).trans (hω_norm x)
    have hsub_bd : ‖ω x • (1 : B ⧸ I) - φ x‖ ≤ 2 * M := by
      calc ‖ω x • (1 : B ⧸ I) - φ x‖
          ≤ ‖ω x • (1 : B ⧸ I)‖ + ‖φ x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hω_bd (hφ.norm_le x)
        _ ≤ M + M := add_le_add (hM_ge x hx) (hM_ge x hx)
        _ = 2 * M := by ring
    have ht_le : t ≤ ε / (4 * M) := min_le_right _ _
    have hnorm_t : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc ‖(t : ℂ) • (ω x • (1 : B ⧸ I) - φ x)‖
        ≤ ‖(t : ℂ)‖ * ‖ω x • (1 : B ⧸ I) - φ x‖ :=
          CStarAlgebra.norm_smul_quotient_le I (t : ℂ) _
      _ = t * ‖ω x • (1 : B ⧸ I) - φ x‖ := by rw [hnorm_t]
      _ ≤ (ε / (4 * M)) * (2 * M) :=
          mul_le_mul ht_le hsub_bd (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']; ring
      _ < ε := half_lt_self hε
  obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
    exists_ucp_lift_of_pointNorm_limit S hS I φ hφ.2 hφ.1 happrox
  exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩

end FiniteDimOMAXLifting

end Submodule

namespace CStarAlgebra

/-- **Sharpness counterexample:** the non-separable commutative unital $C^*$-algebra
$\ell^\infty(\mathbb{N}) / c_0(\mathbb{N})$ (`CStarAlgebra.LInfModC0`) is both OMAX (as the top
operator system) and nuclear, yet fails `Submodule.HasLiftingProperty`. This demonstrates that
separability in the Choi–Effros lifting theorem and finite-dimensionality in Kavruk's OMAX lifting
theorem are strictly sharp. -/
theorem isOMAX_lInfModC0_and_not_hasLiftingProperty :
    (⊤ : Submodule ℂ LInfModC0).IsOMAX PaperLib.Submodule.isOperatorSystem_top ∧
      IsNuclearCStarAlgebra LInfModC0 ∧
      ¬ (⊤ : Submodule ℂ LInfModC0).HasLiftingProperty.{0, 0}
          PaperLib.Submodule.isOperatorSystem_top := by
  refine ⟨Submodule.isOMAX_top_of_comm, isNuclearCStarAlgebra_of_comm, fun hLP ↦ ?_⟩
  let id_top : (⊤ : Submodule ℂ LInfModC0) →ₗ[ℂ] LInfModC0 := (⊤ : Submodule ℂ LInfModC0).subtype
  have hid_ucp :
      (⊤ : Submodule ℂ LInfModC0).IsUCPOn PaperLib.Submodule.isOperatorSystem_top id_top :=
    ⟨rfl, fun _ _ hM ↦ hM⟩
  obtain ⟨ψ, hψ_ucp, hψ_lift⟩ := hLP (ℕ →ᵇ ℂ) c0TwoSidedIdeal id_top hid_ucp
  exact not_exists_ucp_lift_lInfModC0
    ⟨ψ, hψ_ucp.2, hψ_ucp.1, fun q ↦ hψ_lift ⟨q, Submodule.mem_top⟩⟩

end CStarAlgebra

end
