module

public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import PaperLib.Analysis.OperatorSpace.UniversalCStar
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.CStarAlgebra.Quasicentral
import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
import PaperLib.Analysis.OperatorSpace.NumericalRadius

/-!
# Operator System Lifting Examples: Universal $C^*$-Algebras and Quotient Lifting

This module establishes the finite-dimensional point-norm closedness theorem for liftable UCP maps
(Arveson's Theorem 6), contraction / self-adjoint contraction / row-contraction quotient lifting
theorems in arbitrary unital $C^*$-algebras, and the lifting property
(`Submodule.HasLiftingProperty`) for the canonical finite-dimensional operator systems inside the
universal $C^*$-algebras $C^*(\mathbb{F}_d)$ (`FreeGroupCStar d`), $C^*(*_1^d \mathbb{Z}_2)$
(`FreeSymmetryCStar d`), and the spherical $C^*$-algebra `SphericalCStar d` ($d \ge 1$), under
standard Lean axioms.

## Main declarations

- `Submodule.exists_ucp_lift_of_approx_ucp_lifts`.
- `CStarAlgebra.exists_contraction_lift_quotient`,
  `CStarAlgebra.exists_selfAdjoint_contraction_lift_quotient`,
  `CStarAlgebra.exists_rowContraction_lift_quotient`.
- `Submodule.hasLiftingProperty_opSysOfTuple_freeUnitaryTuple`,
  `Submodule.hasLiftingProperty_opSysOfTuple_freeSymmetryTuple`,
  `Submodule.hasLiftingProperty_opSysOfTuple_sphericalGen`.

## Source correspondence

- W. Arveson (1977), *Notes on extensions of $C^*$-algebras*, Duke Math. J. **44**(2), 329–355
  (Theorem 6).
- M. D. Choi and E. G. Effros (1976); D. Farenick, A. Kavruk, V. I. Paulsen, and I. G. Todorov
  (2014) on the lifting property of universal operator systems.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder

private lemma norm_smul_quotient_le_ex {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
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

private lemma smul_sub_quotient_ex {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q₁ q₂ : B ⧸ I) : c • (q₁ - q₂) = c • q₁ - c • q₂ := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_sub]

private lemma smul_smul_quotient_ex {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : c • d • q = (c * d) • q := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]

private lemma one_smul_quotient_ex {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (q : B ⧸ I) : (1 : ℂ) • q = q := by
  rw [Algebra.smul_def, map_one, one_mul]

/-! ### Section 1: Finite-Dimensional Point-Norm Closedness of Liftable UCP Maps -/

namespace Submodule

section FiniteDimArvesonTheorem6

/-- **Arveson's Theorem 6 (finite-dimensional spanning-set form)**: if `S ≤ A` is a
finite-dimensional operator system spanned by a finite set `G : Finset S`, and
`φ : S →ₗ[ℂ] (B ⧸ I)` is a UCP map that can be approximated arbitrarily closely on `G` by
quotient images of UCP maps `ψ : S →ₗ[ℂ] B`, then `φ` admits an exact UCP lift
`Ψ : S →ₗ[ℂ] B`. -/
theorem exists_ucp_lift_of_approx_ucp_lifts {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) [FiniteDimensional ℂ S] (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : S.IsUCPOn hS φ)
    (G : Finset S) (hG : Submodule.span ℂ (G : Set S) = ⊤)
    (happrox : ∀ {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, S.IsUCPOn hS ψ ∧
        ∀ x ∈ G, ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) - φ x‖ < ε) :
    ∃ Ψ : S →ₗ[ℂ] B, S.IsUCPOn hS Ψ ∧
      ∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Ψ x) = φ x := by
  classical
  have : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  have : TopologicalSpace.SeparableSpace S := inferInstance
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have hF_approx : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖π (ψ x) - φ x‖ < ε := by
    intro F ε hε
    have hex (x : S) : ∃ c : S → ℂ, ∑ g ∈ G, c g • g = x := by
      have hx : x ∈ Submodule.span ℂ (G : Set S) := hG ▸ Submodule.mem_top
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hx
      exact ⟨c, hc⟩
    choose c hc using hex
    let weight (x : S) : ℝ := ∑ g ∈ G, ‖c x g‖
    let M : ℝ := (F.sup fun x ↦ ⟨weight x, Finset.sum_nonneg fun g _ ↦ norm_nonneg _⟩ : NNReal) + 1
    have hM_pos : 0 < M := by positivity
    have hM_ge (x : S) (hx : x ∈ F) : weight x < M := by
      have hle : weight x ≤
          (F.sup fun y ↦ ⟨weight y, Finset.sum_nonneg fun g _ ↦ norm_nonneg _⟩ : NNReal) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦
          (⟨weight y, Finset.sum_nonneg fun g _ ↦ norm_nonneg _⟩ : NNReal)) hx)
      linarith
    obtain ⟨ψ, hψ_ucp, hψ_close⟩ := happrox (div_pos hε hM_pos)
    refine ⟨ψ, hψ_ucp.2, hψ_ucp.1, fun x hx ↦ ?_⟩
    have hdiff : π (ψ x) - φ x = ∑ g ∈ G, c x g • (π (ψ g) - φ g) := by
      conv_lhs => rw [← hc x]
      rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, map_smul, map_smul, smul_sub_quotient_ex I]
    rw [hdiff]
    calc ‖∑ g ∈ G, c x g • (π (ψ g) - φ g)‖
        ≤ ∑ g ∈ G, ‖c x g • (π (ψ g) - φ g)‖ := norm_sum_le _ _
      _ ≤ ∑ g ∈ G, ‖c x g‖ * (ε / M) := Finset.sum_le_sum fun g hg ↦
          (norm_smul_quotient_le_ex I _ _).trans
            (mul_le_mul_of_nonneg_left (hψ_close g hg).le (norm_nonneg _))
      _ = weight x * (ε / M) := (Finset.sum_mul _ _ _).symm
      _ < M * (ε / M) := mul_lt_mul_of_pos_right (hM_ge x hx) (div_pos hε hM_pos)
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
    Submodule.exists_ucp_lift_of_pointNorm_limit S hS I φ hφ.2 hφ.1 hF_approx
  exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩

end FiniteDimArvesonTheorem6

end Submodule

/-! ### Section 2: Contraction, Self-Adjoint Contraction, and Row-Contraction Quotient Lifting -/

namespace CStarAlgebra

section QuotientLifts

private lemma mkUnitalStarAlgHom_cfc_eq_algebraMap_le {B : Type*} [CStarAlgebra B]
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
    let _ : NonUnitalContinuousFunctionalCalculus ℝ (B ⧸ I) IsSelfAdjoint :=
      IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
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

/-- **Contraction quotient lifting**: every contraction `q : B ⧸ I` (`‖q‖ ≤ 1`) in a unital
$C^*$-quotient lifts to a contraction `b : B` (`‖b‖ ≤ 1`). -/
theorem exists_contraction_lift_quotient {B : Type*} [CStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] {q : B ⧸ I} (hq : ‖q‖ ≤ 1) :
    ∃ b : B, ‖b‖ ≤ 1 ∧ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = q := by
  obtain ⟨b, hπb, hnb⟩ := TwoSidedIdeal.Quotient.exists_lift_norm_le I hq
  exact ⟨b, hnb, hπb⟩

/-- **Self-adjoint contraction quotient lifting**: every self-adjoint contraction `q : B ⧸ I`
(`IsSelfAdjoint q`, `‖q‖ ≤ 1`) in a unital $C^*$-quotient lifts to a self-adjoint contraction
`h : B` (`IsSelfAdjoint h`, `‖h‖ ≤ 1`). -/
theorem exists_selfAdjoint_contraction_lift_quotient {B : Type*} [CStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] {q : B ⧸ I}
    (hsa : IsSelfAdjoint q) (hq : ‖q‖ ≤ 1) :
    ∃ h : B, IsSelfAdjoint h ∧ ‖h‖ ≤ 1 ∧ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I h = q := by
  obtain ⟨b, hb_norm, hπb⟩ := exists_contraction_lift_quotient I hq
  let h : B := (1 / 2 : ℂ) • (b + star b)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff]
    change star ((1 / 2 : ℂ) • (b + star b)) = (1 / 2 : ℂ) • (b + star b)
    rw [star_smul, star_add, star_star, show star (1 / 2 : ℂ) = 1 / 2 by norm_num, add_comm]
  · change ‖(1 / 2 : ℂ) • (b + star b)‖ ≤ 1
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri : ‖b + star b‖ ≤ ‖b‖ + ‖star b‖ := norm_add_le _ _
    rw [norm_star] at htri
    linarith
  · change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I ((1 / 2 : ℂ) • (b + star b)) = q
    have h2 : q + q = (2 : ℂ) • q := by
      rw [Algebra.smul_def, map_ofNat, two_mul]
    rw [map_smul, map_add, map_star, hπb, hsa.star_eq, h2, smul_smul_quotient_ex I,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul_quotient_ex I]

/-- **Row-contraction quotient lifting**: every row contraction `q : Fin d → B ⧸ I`
(`∑ i, star (q i) * q i ≤ 1`) in a unital $C^*$-quotient lifts to a row contraction `b : Fin d → B`
(`∑ i, star (b i) * b i ≤ 1`). -/
theorem exists_rowContraction_lift_quotient {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {d : ℕ} {q : Fin d → B ⧸ I}
    (hq : ∑ i : Fin d, star (q i) * q i ≤ 1) :
    ∃ b : Fin d → B, (∑ i : Fin d, star (b i) * b i ≤ 1) ∧
      ∀ i : Fin d, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (b i) = q i := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have hlift (i : Fin d) : ∃ x : B, π x = q i :=
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I (q i)
  choose x hx using hlift
  let S : B := ∑ i : Fin d, star (x i) * x i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (x i)
  have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
  have hπS : π S = ∑ i : Fin d, star (q i) * q i := by
    simp only [S, map_sum, map_mul, map_star, hx]
  let f : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (max 1 t)
  have hden_pos (t : ℝ) : 0 < Real.sqrt (max 1 t) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
  have hf_cont : Continuous f :=
    continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
      fun t ↦ (hden_pos t).ne'
  let c : B := cfc f S
  have hc_sa : IsSelfAdjoint c := cfc_predicate f S
  have hπc : π c = 1 := by
    have hπS_nn : 0 ≤ π S := map_nonneg π hS_nn
    have hπS_norm : ‖π S‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (π S) hπS_nn).mpr (hπS ▸ hq)
    have hspec : ∀ t ∈ quasispectrum ℝ (π S), f t = 1 := fun t ht ↦ by
      have ht_le : t ≤ 1 := by
        have hn : ‖t‖ ≤ ‖π S‖ := quasispectrum.norm_le_norm_of_mem ht
        rw [Real.norm_eq_abs] at hn
        exact ((le_abs_self t).trans hn).trans hπS_norm
      dsimp only [f]
      rw [max_eq_left ht_le, Real.sqrt_one, div_one]
    exact (mkUnitalStarAlgHom_cfc_eq_algebraMap_le I hf_cont hS_sa hspec).trans
      (by rw [Complex.ofReal_one, map_one])
  refine ⟨fun i ↦ x i * c, ?_, fun i ↦ by rw [map_mul, hx i, hπc, mul_one]⟩
  have hsum_eq : ∑ i : Fin d, star (x i * c) * (x i * c) = c * S * c := by
    simp only [S, star_mul, hc_sa.star_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hsum_eq]
  have hcfc : c * S * c = cfc (fun t : ℝ ↦ f t * t * f t) S := by
    have hcS : c * S = cfc (fun t : ℝ ↦ f t * t) S := by
      change cfc f S * S = _
      conv_lhs => arg 2; rw [← cfc_id' ℝ S hS_sa]
      exact (cfc_mul f id S hf_cont.continuousOn continuous_id.continuousOn).symm
    rw [hcS]
    exact (cfc_mul (fun t : ℝ ↦ f t * t) f S
      (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
  rw [hcfc, ← cfc_const_one ℝ S]
  refine cfc_mono (hf := ((hf_cont.mul continuous_id).mul hf_cont).continuousOn)
    (hg := continuous_const.continuousOn) fun t _ ↦ ?_
  have hm_pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hsq : Real.sqrt (max 1 t) ^ 2 = max 1 t := Real.sq_sqrt hm_pos.le
  have heq : f t * t * f t = t / max 1 t := by
    dsimp only [f]
    field_simp [(hden_pos t).ne', hm_pos.ne']
    rw [hsq, mul_comm]
  rw [heq, div_le_one hm_pos]
  exact le_max_right 1 t

end QuotientLifts

end CStarAlgebra

/-! ### Section 3: Lifting Properties of Universal Operator Systems -/

namespace Submodule

section UniversalLifting

private lemma ucp_lift_of_universal_cp {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    {d : ℕ} {x : Fin d → A}
    (φ : Submodule.opSysOfTuple x →ₗ[ℂ] (B ⧸ I))
    (hφ : (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) φ)
    (Φ : A →CP B) (hΦ1 : Φ 1 = 1)
    (hΦval : ∀ i : Fin d, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Φ (x i)) =
      φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩) :
    ∃ ψ : Submodule.opSysOfTuple x →ₗ[ℂ] B,
      (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) ψ ∧
      ∀ u : Submodule.opSysOfTuple x, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ u) = φ u := by
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let ψ : Submodule.opSysOfTuple x →ₗ[ℂ] B :=
    Φ.toLinearMap.comp (Submodule.opSysOfTuple x).subtype
  have hψ_cp : PaperLib.Submodule.IsCompletelyPositiveOn (Submodule.opSysOfTuple x) ψ :=
    fun k M hM ↦ by
    have heq : M.map ψ = (M.map (Submodule.opSysOfTuple x).subtype).map Φ := by ext i j; rfl
    exact heq ▸ Φ.map_cstarMatrix_nonneg _ hM
  have hψ_ucp : (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) ψ :=
    ⟨hΦ1, hψ_cp⟩
  refine ⟨ψ, hψ_ucp, fun u ↦ ?_⟩
  obtain ⟨c₀, c₁, c₂, hu⟩ := Submodule.mem_opSysOfTuple_iff_exists_comb.mp u.2
  have hu_eq : u = c₀ • ⟨1, Submodule.one_mem_opSysOfTuple x⟩ +
      ∑ i : Fin d, c₁ i • ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ +
      ∑ i : Fin d, c₂ i • ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ :=
    Subtype.ext (by simpa using hu)
  change π (ψ u) = φ u
  rw [hu_eq]
  have h1 : π (ψ ⟨1, Submodule.one_mem_opSysOfTuple x⟩) =
      φ ⟨1, Submodule.one_mem_opSysOfTuple x⟩ := by
    rw [hψ_ucp.map_one, map_one]; exact hφ.map_one.symm
  have h2 (i : Fin d) : π (ψ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩) =
      φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ := hΦval i
  have h3 (i : Fin d) : π (ψ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩) =
      φ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ :=
    calc π (ψ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩)
        = π (star (ψ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩)) :=
          congrArg π (hψ_ucp.map_star (Submodule.apply_mem_opSysOfTuple x i))
      _ = star (π (ψ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩)) := map_star π _
      _ = star (φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩) := congrArg star (h2 i)
      _ = φ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ :=
          (hφ.map_star (Submodule.apply_mem_opSysOfTuple x i)).symm
  simp only [map_add, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [map_smul, map_smul, map_smul, h1]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, map_smul, h2 i]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, map_smul, h3 i]

/-- **Lifting property of the free-unitary operator system
$\mathcal{S}_d \subseteq C^*(\mathbb{F}_d)$**: for every `d : ℕ` and every target universe `v`,
`opSysOfTuple (freeUnitaryTuple d)` satisfies `Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_opSysOfTuple_freeUnitaryTuple.{v} (d : ℕ) :
    (Submodule.opSysOfTuple (CStarAlgebra.freeUnitaryTuple d)).HasLiftingProperty.{0, v}
      (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ I _ _ _ φ hφ
  let q : Fin d → (B ⧸ I) :=
    fun i ↦ φ ⟨CStarAlgebra.freeUnitaryTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩
  have hq_norm (i : Fin d) : ‖q i‖ ≤ 1 := by
    have h1 := hφ.norm_le ⟨CStarAlgebra.freeUnitaryTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩
    have h2 : ‖CStarAlgebra.freeUnitaryTuple d i‖ ≤ 1 := by
      have hu := CStarAlgebra.freeUnitaryTuple_mem_unitary d i
      have hmul :
          star (CStarAlgebra.freeUnitaryTuple d i) * CStarAlgebra.freeUnitaryTuple d i = 1 :=
        (Unitary.mem_iff.mp hu).1
      have hsq :
          ‖CStarAlgebra.freeUnitaryTuple d i‖ * ‖CStarAlgebra.freeUnitaryTuple d i‖ ≤ 1 := by
        rw [← CStarRing.norm_star_mul_self, hmul]
        by_cases hnt : Nontrivial (CStarAlgebra.FreeGroupCStar d)
        · simp
        · rw [not_nontrivial_iff_subsingleton] at hnt
          rw [Subsingleton.elim (1 : CStarAlgebra.FreeGroupCStar d) 0, norm_zero]
          exact zero_le_one
      nlinarith [norm_nonneg (CStarAlgebra.freeUnitaryTuple d i)]
    exact h1.trans h2
  choose b hb_norm hπb using fun i : Fin d ↦
    CStarAlgebra.exists_contraction_lift_quotient I (hq_norm i)
  obtain ⟨Φ, hΦ1, hΦval⟩ := CStarAlgebra.FreeGroupCStar.exists_ucp_map_tuple b hb_norm
  exact ucp_lift_of_universal_cp I φ hφ Φ hΦ1 fun i ↦ by rw [hΦval i, hπb i]

/-- **Lifting property of the free-symmetry operator system $\mathrm{NC}(d) \subseteq
C^*(*_1^d \mathbb{Z}_2)$**: for every `d : ℕ` and every target universe `v`,
`opSysOfTuple (freeSymmetryTuple d)` satisfies `Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_opSysOfTuple_freeSymmetryTuple.{v} (d : ℕ) :
    (Submodule.opSysOfTuple (CStarAlgebra.freeSymmetryTuple d)).HasLiftingProperty.{0, v}
      (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ I _ _ _ φ hφ
  let q : Fin d → (B ⧸ I) :=
    fun i ↦ φ ⟨CStarAlgebra.freeSymmetryTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩
  have hq_sa (i : Fin d) : IsSelfAdjoint (q i) :=
    ((hφ.map_star (Submodule.apply_mem_opSysOfTuple _ i)).symm).trans
      (congrArg φ (Subtype.ext (CStarAlgebra.freeSymmetryTuple_isSelfAdjoint d i).star_eq))
  have hq_norm (i : Fin d) : ‖q i‖ ≤ 1 := by
    have h1 := hφ.norm_le ⟨CStarAlgebra.freeSymmetryTuple d i, Submodule.apply_mem_opSysOfTuple _ i⟩
    have h2 : ‖CStarAlgebra.freeSymmetryTuple d i‖ ≤ 1 := by
      have hsa := CStarAlgebra.freeSymmetryTuple_isSelfAdjoint d i
      have hsq1 := CStarAlgebra.freeSymmetryTuple_mul_self d i
      have hsq :
          ‖CStarAlgebra.freeSymmetryTuple d i‖ * ‖CStarAlgebra.freeSymmetryTuple d i‖ ≤ 1 := by
        rw [← CStarRing.norm_star_mul_self, hsa.star_eq, hsq1]
        by_cases hnt : Nontrivial (CStarAlgebra.FreeSymmetryCStar d)
        · simp
        · rw [not_nontrivial_iff_subsingleton] at hnt
          rw [Subsingleton.elim (1 : CStarAlgebra.FreeSymmetryCStar d) 0, norm_zero]
          exact zero_le_one
      nlinarith [norm_nonneg (CStarAlgebra.freeSymmetryTuple d i)]
    exact h1.trans h2
  choose h hh_sa hh_norm hπh using fun i : Fin d ↦
    CStarAlgebra.exists_selfAdjoint_contraction_lift_quotient I (hq_sa i) (hq_norm i)
  obtain ⟨Φ, hΦ1, hΦval⟩ :=
    CStarAlgebra.FreeSymmetryCStar.exists_ucp_map_tuple h fun i ↦ ⟨hh_sa i, hh_norm i⟩
  exact ucp_lift_of_universal_cp I φ hφ Φ hΦ1 fun i ↦ by rw [hΦval i, hπh i]

private lemma rowContraction_schur_quad_eq {C : Type*} [Ring C] [StarRing C] {d : ℕ}
    (z : Fin d → C) (v : Fin (d + 1) → C) :
    let M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) C :=
      CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
        if hij : i = j then 1
        else if h : i = 0 then star (z ⟨j.val - 1, by
          have hj0 : j.val ≠ 0 := fun h0 ↦ hij (h.trans (Fin.ext h0).symm)
          omega⟩)
        else if j = 0 then z ⟨i.val - 1, by
          have hi0 : i.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
          omega⟩
        else 0
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), star (v i) * M i j * v j) =
      (∑ k : Fin d, star (z k * v 0 + v k.succ) * (z k * v 0 + v k.succ)) +
        star (v 0) * (1 - ∑ k : Fin d, star (z k) * z k) * v 0 := by
  intro M
  rw [Fin.sum_univ_succ]
  have hrow0 : (∑ j : Fin (d + 1), star (v 0) * M 0 j * v j) =
      star (v 0) * v 0 + ∑ k : Fin d, star (v 0) * star (z k) * v k.succ := by
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [M]) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hne : (0 : Fin (d + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [M, hne]
  have hrowSucc (k : Fin d) : (∑ j : Fin (d + 1), star (v k.succ) * M k.succ j * v j) =
      star (v k.succ) * z k * v 0 + star (v k.succ) * v k.succ := by
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by have hne : k.succ ≠ 0 := Fin.succ_ne_zero k; simp [M, hne]) ?_
    rw [Finset.sum_eq_single k]
    · simp [M]
    · intro j _ hjk
      have h1 : k.succ ≠ j.succ := fun h ↦ hjk (Fin.succ_injective _ h).symm
      simp [M, h1, Fin.succ_ne_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [hrow0]
  simp_rw [hrowSucc, Finset.sum_add_distrib]
  have hexp (k : Fin d) : star (z k * v 0 + v k.succ) * (z k * v 0 + v k.succ) =
      star (v 0) * star (z k) * z k * v 0 + star (v 0) * star (z k) * v k.succ +
        star (v k.succ) * z k * v 0 + star (v k.succ) * v k.succ := by
    simp only [star_add, star_mul]
    noncomm_ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hrem : star (v 0) * (1 - ∑ k : Fin d, star (z k) * z k) * v 0 =
      star (v 0) * v 0 - ∑ k : Fin d, star (v 0) * star (z k) * z k * v 0 := by
    rw [mul_sub, mul_one, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by noncomm_ring
  rw [hrem]
  abel

/-- **Lifting property of the spherical operator system inside `SphericalCStar d` ($d \ge 1$)**:
for every `d ≥ 1` and every target universe `v`, `opSysOfTuple (sphericalGen d)` satisfies
`Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_opSysOfTuple_sphericalGen.{v} {d : ℕ} (hd : 1 ≤ d) :
    (Submodule.opSysOfTuple (CStarAlgebra.sphericalGen d)).HasLiftingProperty.{0, v}
      (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ I _ _ _ φ hφ
  let z := CStarAlgebra.sphericalGen d
  let q : Fin d → (B ⧸ I) := fun i ↦ φ ⟨z i, Submodule.apply_mem_opSysOfTuple z i⟩
  let M : CStarMatrix (Fin (d + 1)) (Fin (d + 1)) (Submodule.opSysOfTuple z) :=
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      if hij : i = j then ⟨1, Submodule.one_mem_opSysOfTuple z⟩
      else if h : i = 0 then ⟨star (z ⟨j.val - 1, by
        have hj0 : j.val ≠ 0 := fun h0 ↦ hij (h.trans (Fin.ext h0).symm)
        omega⟩), Submodule.star_apply_mem_opSysOfTuple z _⟩
      else if j = 0 then ⟨z ⟨i.val - 1, by
        have hi0 : i.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
        omega⟩, Submodule.apply_mem_opSysOfTuple z _⟩
      else 0
  have hM_nn : 0 ≤ M.map (Submodule.opSysOfTuple z).subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hmap : M.map (Submodule.opSysOfTuple z).subtype =
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          if hij : i = j then (1 : CStarAlgebra.SphericalCStar d)
          else if h : i = 0 then star (z ⟨j.val - 1, by
            have hj0 : j.val ≠ 0 := fun h0 ↦ hij (h.trans (Fin.ext h0).symm)
            omega⟩)
          else if j = 0 then z ⟨i.val - 1, by
            have hi0 : i.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
            omega⟩
          else 0) := by
      ext i j
      dsimp only [M, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      split_ifs <;> rfl
    rw [hmap, rowContraction_schur_quad_eq z v, CStarAlgebra.sum_star_mul_sphericalGen d,
      sub_self, mul_zero, zero_mul, add_zero]
    exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg _
  have hMq_nn : 0 ≤ M.map φ := hφ.2 (d + 1) M hM_nn
  have hMq_eq : M.map φ =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        if hij : i = j then (1 : B ⧸ I)
        else if h : i = 0 then star (q ⟨j.val - 1, by
          have hj0 : j.val ≠ 0 := fun h0 ↦ hij (h.trans (Fin.ext h0).symm)
          omega⟩)
        else if j = 0 then q ⟨i.val - 1, by
          have hi0 : i.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
          omega⟩
        else 0) := by
    ext i j
    dsimp only [M, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · exact hφ.map_one
    · exact hφ.map_star (Submodule.apply_mem_opSysOfTuple z _)
    · rfl
    · exact map_zero φ
  have hq_row : ∑ i : Fin d, star (q i) * q i ≤ 1 := by
    rw [← sub_nonneg]
    let v : Fin (d + 1) → (B ⧸ I) := Fin.cons 1 (fun k ↦ -q k)
    have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hMq_eq ▸ hMq_nn) v
    rw [rowContraction_schur_quad_eq q v] at hquad
    have hzero : (∑ k : Fin d, star (q k * v 0 + v k.succ) * (q k * v 0 + v k.succ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [v]
    rw [hzero, zero_add] at hquad
    simpa [v] using hquad
  obtain ⟨b, hb_row, hπb⟩ := CStarAlgebra.exists_rowContraction_lift_quotient I hq_row
  obtain ⟨Φ, hΦ1, hΦval⟩ := CStarAlgebra.SphericalCStar.exists_ucp_map_tuple hd b hb_row
  exact ucp_lift_of_universal_cp I φ hφ Φ hΦ1 fun i ↦
    (congrArg (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) (hΦval i)).trans (hπb i)

end UniversalLifting

end Submodule

end
