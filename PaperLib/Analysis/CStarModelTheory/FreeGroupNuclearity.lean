module

public import PaperLib.Analysis.CStarModelTheory.Bidual
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear

import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Amenability from Group $C^*$-Algebra Nuclearity and Non-Nuclearity of Free Group $C^*$-Algebras

This module proves that for any group `Γ`, nuclearity of either the full group $C^*$-algebra
`GroupCStarAlgebra Γ` ($C^*(\Gamma)$) or the reduced group $C^*$-algebra
`ReducedGroupCStarAlgebra Γ` ($C^*_r(\Gamma)$) produces a right-invariant finitely additive
probability measure on $\mathcal{P}(\Gamma)$ via unital CPAP perturbation, Choi-matrix square-root
factorization on $\bigoplus_{r,j < k}^{\ell^2} \ell^2(\Gamma)$, commutation of $C^*_r(\Gamma)$
with the right regular representation, and a pointwise ultralimit along finite subsets of `Γ`.
Combining this with the reduced-word paradoxical partition of `FreeGroup S` when
`2 ≤ ENat.card S` yields the non-nuclearity of $C^*(\mathbf{F}_S)$ and $C^*_r(\mathbf{F}_S)$ (and
in particular $C^*(\mathbb{F})$ and $C^*_r(\mathbb{F})$), contrasted with nuclearity for
subsingleton groups.

## Main declarations

- `CStarAlgebra.IsRightInvariantFinitelyAdditiveProb`: predicate that `μ : Set Γ → ℝ` is a
  right-invariant finitely additive probability measure on $\mathcal{P}(\Gamma)$
- `CStarAlgebra.exists_rightInvariantFinitelyAdditiveProb_of_approx_ucp_group`: approximate u.c.p.
  matrix factorizations of the canonical quotient $C^*(\Gamma) \to C^*_r(\Gamma)$ on group elements
  yield a right-invariant finitely additive probability measure on `Γ`
- `CStarAlgebra.exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_groupCStarAlgebra`,
  `CStarAlgebra.exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_reducedGroupCStarAlgebra`:
  nuclearity of $C^*(\Gamma)$ or $C^*_r(\Gamma)$ implies existence of a right-invariant finitely
  additive probability measure on `Γ`
- `CStarAlgebra.not_exists_rightInvariantFinitelyAdditiveProb_freeGroup`: no free group
  `FreeGroup S` on at least two generators (`2 ≤ ENat.card S`) admits a right-invariant finitely
  additive probability measure
- `CStarAlgebra.not_isNuclearCStarAlgebra_groupCStarAlgebra_freeGroup`,
  `CStarAlgebra.not_isNuclearCStarAlgebra_reducedGroupCStarAlgebra_freeGroup`,
  `CStarAlgebra.not_isNuclearCStarAlgebra_countableFreeGroup`,
  `CStarAlgebra.not_isNuclearCStarAlgebra_reducedFreeGroupCStarAlgebra`: non-nuclearity of full
  and reduced group $C^*$-algebras of nonabelian free groups
- `CStarAlgebra.isNuclearCStarAlgebra_groupCStarAlgebra_of_subsingleton`,
  `CStarAlgebra.isNuclearCStarAlgebra_reducedGroupCStarAlgebra_of_subsingleton`: sharp boundary
  witnesses establishing nuclearity when `Γ` is a subsingleton group
-/

@[expose] public noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace
open Filter Topology

namespace CStarAlgebra

/-! ### 1. Unital CPAP from contractive CPAP on nontrivial unital $C^*$-algebras -/

section UnitalCPAP

private def addCP {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ₁ φ₂ : A →CP B) : A →CP B where
  toLinearMap := φ₁.toLinearMap + φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hsum : M.map (φ₁.toLinearMap + φ₂.toLinearMap) = M.map φ₁ + M.map φ₂ := by
      ext i j; rfl
    rw [hsum]
    exact add_nonneg (φ₁.map_cstarMatrix_nonneg' k M hM) (φ₂.map_cstarMatrix_nonneg' k M hM)

@[simp]
private lemma addCP_apply {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ₁ φ₂ : A →CP B) (a : A) : addCP φ₁ φ₂ a = φ₁ a + φ₂ a := rfl

private def smulRightCP {C D : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (ω : C →ₗ[ℂ] ℂ) (hω : ∀ c : C, 0 ≤ c → 0 ≤ ω c) {p : D} (hp : 0 ≤ p) : C →CP D where
  toLinearMap :=
    { toFun := fun c ↦ ω c • p
      map_add' := fun x y ↦ by rw [map_add, add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] }
  map_cstarMatrix_nonneg' m M hM := by
    have hMω : 0 ≤ M.map ω := by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro v
      let x : Fin m → C := fun i ↦ v i • (1 : C)
      have hx : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (x i) * M i j * x j :=
        CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM x
      have hrew : (∑ i : Fin m, ∑ j : Fin m, star (x i) * M i j * x j) =
          ∑ i : Fin m, ∑ j : Fin m, (star (v i) * v j) • M i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [x, star_smul, smul_smul, mul_comm]
      have hω_nonneg := hω _ (hrew ▸ hx)
      have hω_eq : ω (∑ i : Fin m, ∑ j : Fin m, (star (v i) * v j) • M i j) =
          ∑ i : Fin m, ∑ j : Fin m, star (v i) * (M.map ω) i j * v j := by
        simp only [map_sum, map_smul, CStarMatrix.map_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rwa [hω_eq] at hω_nonneg
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hMω
    obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro u
    let z : Fin m → D := fun t ↦ ∑ j : Fin m, S t j • (r * u j)
    have hquad : (∑ i : Fin m, ∑ j : Fin m, star (u i) * (ω (M i j) • (star r * r)) * u j) =
        ∑ t : Fin m, star (z t) * z t := by
      have hω_entry (i j : Fin m) : ω (M i j) = ∑ t : Fin m, star (S t i) * S t j := by
        have h := congrArg (fun Z ↦ Z i j) hS
        simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using h
      have hz (t : Fin m) : star (z t) * z t =
          ∑ i : Fin m, ∑ j : Fin m,
            (star (S t i) * S t j) • (star (u i) * (star r * r) * u j) := by
        simp only [z, star_sum, star_smul, star_mul, Finset.sum_mul, Finset.mul_sum,
          smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (S t j) (star (S t i))]
        simp [mul_assoc]
      simp_rw [hz, hω_entry, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    change 0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (u i) * (ω (M i j) • (star r * r)) * u j
    rw [hquad]
    exact Finset.sum_nonneg fun t _ ↦ star_mul_self_nonneg (z t)

@[simp]
private lemma smulRightCP_apply {C D : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (ω : C →ₗ[ℂ] ℂ) (hω : ∀ c : C, 0 ≤ c → 0 ≤ ω c) {p : D} (hp : 0 ≤ p) (c : C) :
    smulRightCP ω hω hp c = ω c • p := rfl

private lemma unital_approx_of_isNuclearCStarAlgebra {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] [IsNuclearCStarAlgebra A]
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ))
      (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A),
      ∀ a ∈ F, ‖η (ψ a) - a‖ < ε := by
  classical
  let M₀ : ℝ := 1 + ∑ b ∈ F, ‖b‖
  have hsum_nonneg : 0 ≤ ∑ b ∈ F, ‖b‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM₀_ge_one : 1 ≤ M₀ := by linarith
  have hM₀_pos : 0 < M₀ := by linarith
  let δ : ℝ := min (ε / (4 * M₀)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : δ ≤ ε / (4 * M₀) := min_le_left _ _
  obtain ⟨k, ψ, η, hψ, hη, happrox⟩ :=
    IsNuclearCStarAlgebra.approx_cpap (insert (1 : A) F) hδ_pos
  have h1_err : ‖η (ψ 1) - 1‖ < δ := happrox 1 (Finset.mem_insert_self 1 F)
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have hψ0 : ψ 1 = 0 := by ext i; exact i.elim0
    have herr1 : ‖η (ψ 1) - 1‖ = 1 := by simp [hψ0]
    linarith
  have hψ1_le : ψ 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ).mp hψ
  have hη1_le : η 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one η).mp hη
  have h1_sub_ψ1 : 0 ≤ 1 - ψ 1 := sub_nonneg.mpr hψ1_le
  have h1_sub_η1 : 0 ≤ 1 - η 1 := sub_nonneg.mpr hη1_le
  have hη_diff_nonneg : 0 ≤ η (1 - ψ 1) := map_nonneg η h1_sub_ψ1
  have hη_diff_le : η (1 - ψ 1) ≤ 1 - η (ψ 1) := by
    rw [map_sub]
    exact sub_le_sub_right hη1_le (η (ψ 1))
  have h1_sub_η1_le : 1 - η 1 ≤ 1 - η (ψ 1) := by
    have hle : η (ψ 1) ≤ η 1 := by
      have h := hη_diff_nonneg
      rwa [map_sub, sub_nonneg] at h
    exact sub_le_sub_left hle 1
  have hnorm_1_sub_ηψ1 : ‖1 - η (ψ 1)‖ < δ := by
    rwa [norm_sub_rev]
  have hnorm_η_diff : ‖η (1 - ψ 1)‖ < δ :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hη_diff_le hη_diff_nonneg).trans_lt hnorm_1_sub_ηψ1
  have hnorm_1_sub_η1 : ‖1 - η 1‖ < δ :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1_sub_η1_le h1_sub_η1).trans_lt hnorm_1_sub_ηψ1
  obtain ⟨φ, hφ⟩ := TauCeti.stateSpace_nonempty (A := A)
  let ωLin : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ).toLinearMap
  have hω_pos : ∀ a : A, 0 ≤ a → 0 ≤ ωLin a :=
    fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ ha
  have hω_one : ωLin 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ
  have hω_norm : ∀ a : A, ‖ωLin a‖ ≤ ‖a‖ := TauCeti.norm_apply_le_of_mem_stateSpace hφ
  let ψ₁CP : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
    addCP ψ (smulRightCP ωLin hω_pos h1_sub_ψ1)
  have hψ₁_one : ψ₁CP 1 = 1 := by
    simp [ψ₁CP, hω_one]
  let ψ₁ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ) :=
    UCPMap.ofCompletelyPositiveMap ψ₁CP hψ₁_one
  let i₀ : Fin k := ⟨0, hk⟩
  let eval00 : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ X i₀ i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heval00_pos : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ, 0 ≤ X → 0 ≤ eval00 X :=
    fun _ hX ↦ cstarMatrix_diag_nonneg hX i₀
  let η₁CP : CStarMatrix (Fin k) (Fin k) ℂ →CP A :=
    addCP η (smulRightCP eval00 heval00_pos h1_sub_η1)
  have hη₁_one : η₁CP 1 = 1 := by
    have h100 : eval00 1 = 1 := by
      change (1 : CStarMatrix (Fin k) (Fin k) ℂ) i₀ i₀ = 1
      simp
    simp [η₁CP, h100]
  let η₁ : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A :=
    UCPMap.ofCompletelyPositiveMap η₁CP hη₁_one
  refine ⟨k, hk, ψ₁, η₁, fun a ha ↦ ?_⟩
  have ha_norm_le : ‖a‖ ≤ ∑ b ∈ F, ‖b‖ :=
    Finset.single_le_sum (f := fun b : A ↦ ‖b‖) (fun _ _ ↦ norm_nonneg _) ha
  have hdecomp : η₁ (ψ₁ a) - a =
      ωLin a • η (1 - ψ 1) + (ψ₁ a i₀ i₀) • (1 - η 1) + (η (ψ a) - a) := by
    change η (ψ a + ωLin a • (1 - ψ 1)) + (ψ₁ a i₀ i₀) • (1 - η 1) - a = _
    rw [map_add, map_smul]
    abel
  have hterm1 : ‖ωLin a • η (1 - ψ 1)‖ ≤ ‖a‖ * δ := by
    rw [norm_smul]
    exact mul_le_mul (hω_norm a) hnorm_η_diff.le (norm_nonneg _) (norm_nonneg a)
  have hψ₁_entry : ‖ψ₁ a i₀ i₀‖ ≤ ‖a‖ :=
    CStarMatrix.norm_entry_le_norm.trans (ψ₁.norm_apply_le a)
  have hterm2 : ‖(ψ₁ a i₀ i₀) • (1 - η 1)‖ ≤ ‖a‖ * δ := by
    rw [norm_smul]
    exact mul_le_mul hψ₁_entry hnorm_1_sub_η1.le (norm_nonneg _) (norm_nonneg a)
  have hterm3 : ‖η (ψ a) - a‖ < δ := happrox a (Finset.mem_insert_of_mem ha)
  have htri : ‖η₁ (ψ₁ a) - a‖ ≤
      ‖ωLin a • η (1 - ψ 1)‖ + ‖(ψ₁ a i₀ i₀) • (1 - η 1)‖ + ‖η (ψ a) - a‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hlt1 : ‖η₁ (ψ₁ a) - a‖ < (2 * ‖a‖ + 1) * δ := by linarith
  have hlt2 : (2 * ‖a‖ + 1) * δ < 4 * M₀ * δ := by
    have hcoeff : 2 * ‖a‖ + 1 < 4 * M₀ := by linarith
    exact mul_lt_mul_of_pos_right hcoeff hδ_pos
  have hle3 : 4 * M₀ * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hδ_eps (by positivity : 0 ≤ 4 * M₀)
    rwa [mul_div_cancel₀ _ (by positivity : (4 * M₀) ≠ 0)] at this
  linarith

end UnitalCPAP

/-! ### 2. Right-invariant finitely additive probability measures from u.c.p. approximations -/

section AmenabilityFromUCP

/-- A set function `μ : Set Γ → ℝ` on a group `Γ` is a right-invariant finitely additive
probability measure on $\mathcal{P}(\Gamma)$ if `μ Set.univ = 1`, `μ` is nonnegative and finitely
additive on disjoint subsets, and `μ ((· * g) '' E) = μ E` for all `E : Set Γ` and `g : Γ`. -/
def IsRightInvariantFinitelyAdditiveProb (Γ : Type*) [Group Γ] (μ : Set Γ → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ E : Set Γ, 0 ≤ μ E) ∧
    (∀ E F : Set Γ, Disjoint E F → μ (E ∪ F) = μ E + μ F) ∧
    ∀ (E : Set Γ) (g : Γ), μ ((· * g) '' E) = μ E

/-- Definitional unfolding of `CStarAlgebra.IsRightInvariantFinitelyAdditiveProb`. -/
theorem isRightInvariantFinitelyAdditiveProb_def (Γ : Type*) [Group Γ] (μ : Set Γ → ℝ) :
    IsRightInvariantFinitelyAdditiveProb Γ μ =
      (μ Set.univ = 1 ∧ (∀ E : Set Γ, 0 ≤ μ E) ∧
        (∀ E F : Set Γ, Disjoint E F → μ (E ∪ F) = μ E + μ F) ∧
        ∀ (E : Set Γ) (g : Γ), μ ((· * g) '' E) = μ E) := rfl

/-- Logical characterization of `CStarAlgebra.IsRightInvariantFinitelyAdditiveProb`. -/
@[simp, grind =]
theorem isRightInvariantFinitelyAdditiveProb_iff {Γ : Type*} [Group Γ] {μ : Set Γ → ℝ} :
    IsRightInvariantFinitelyAdditiveProb Γ μ ↔
      μ Set.univ = 1 ∧ (∀ E : Set Γ, 0 ≤ μ E) ∧
        (∀ E F : Set Γ, Disjoint E F → μ (E ∪ F) = μ E + μ F) ∧
        ∀ (E : Set Γ) (g : Γ), μ ((· * g) '' E) = μ E := Iff.rfl

private lemma IsRightInvariantFinitelyAdditiveProb.mono {Γ : Type*} [Group Γ] {μ : Set Γ → ℝ}
    (hμ : IsRightInvariantFinitelyAdditiveProb Γ μ) {E F : Set Γ} (hEF : E ⊆ F) :
    μ E ≤ μ F := by
  have hunion : E ∪ (F \ E) = F := Set.union_sdiff_cancel hEF
  have hdisj : Disjoint E (F \ E) := disjoint_sdiff_self_right
  have hadd := hμ.2.2.1 E (F \ E) hdisj
  rw [hunion] at hadd
  linarith [hμ.2.1 (F \ E)]

private lemma IsRightInvariantFinitelyAdditiveProb.union_le {Γ : Type*} [Group Γ] {μ : Set Γ → ℝ}
    (hμ : IsRightInvariantFinitelyAdditiveProb Γ μ) (E F : Set Γ) :
    μ (E ∪ F) ≤ μ E + μ F := by
  have hunion : E ∪ F = E ∪ (F \ E) := (Set.union_sdiff_self).symm
  rw [hunion, hμ.2.2.1 E (F \ E) disjoint_sdiff_self_right]
  linarith [hμ.mono (Set.sdiff_subset (s := F) (t := E))]

private lemma l2Group_norm_sq {Γ : Type*} (f : L2Group Γ) :
    ‖f‖ ^ 2 = ∑' h : Γ, ‖f h‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum hp f
  simpa using h

private lemma l2Group_summable_norm_sq {Γ : Type*} (f : L2Group Γ) :
    Summable (fun h : Γ ↦ ‖f h‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  simpa using (lp.memℓp f).summable hp

private lemma memℓp_indicator_l2Group {Γ : Type*} (E : Set Γ) (f : L2Group Γ) :
    Memℓp (E.indicator f) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  refine Summable.of_nonneg_of_le (fun h ↦ by positivity) (fun h ↦ ?_)
    ((lp.memℓp f).summable hp)
  by_cases hh : h ∈ E <;> simp [hh]

private def projL2 {Γ : Type*} (E : Set Γ) (f : L2Group Γ) : L2Group Γ :=
  ⟨E.indicator f, memℓp_indicator_l2Group E f⟩

@[simp]
private lemma projL2_apply {Γ : Type*} (E : Set Γ) (f : L2Group Γ) (h : Γ) :
    projL2 E f h = E.indicator f h := rfl

private lemma projL2_sub {Γ : Type*} (E : Set Γ) (f₁ f₂ : L2Group Γ) :
    projL2 E (f₁ - f₂) = projL2 E f₁ - projL2 E f₂ := by
  ext h
  simp only [projL2_apply, lp.coeFn_sub, Pi.sub_apply]
  by_cases hh : h ∈ E
  · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, Set.indicator_of_mem hh]; rfl
  · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, Set.indicator_of_notMem hh,
      sub_zero]

private lemma norm_sq_projL2_union {Γ : Type*} {E F : Set Γ}
    (hEF : Disjoint E F) (f : L2Group Γ) :
    ‖projL2 (E ∪ F) f‖ ^ 2 = ‖projL2 E f‖ ^ 2 + ‖projL2 F f‖ ^ 2 := by
  rw [l2Group_norm_sq, l2Group_norm_sq, l2Group_norm_sq,
    ← (l2Group_summable_norm_sq (projL2 E f)).tsum_add (l2Group_summable_norm_sq (projL2 F f))]
  refine tsum_congr fun h ↦ ?_
  have hnot : ¬ (h ∈ E ∧ h ∈ F) := fun ⟨he, hf⟩ ↦ Set.disjoint_left.mp hEF he hf
  by_cases he : h ∈ E
  · have hf : h ∉ F := fun hf ↦ hnot ⟨he, hf⟩
    simp [he, hf]
  · by_cases hf : h ∈ F <;> simp [he, hf]

private def projHk {Γ : Type*} (k : ℕ) (E : Set Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ) :=
  WithLp.toLp 2 fun p ↦ projL2 E (Φ p)

@[simp]
private lemma projHk_apply {Γ : Type*} (k : ℕ) (E : Set Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) (p : Fin k × Fin k) :
    projHk k E Φ p = projL2 E (Φ p) := rfl

private lemma projHk_univ {Γ : Type*} (k : ℕ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    projHk k Set.univ Φ = Φ := by
  ext p h
  simp

private lemma projHk_sub {Γ : Type*} (k : ℕ) (E : Set Γ)
    (Φ Ψ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    projHk k E (Φ - Ψ) = projHk k E Φ - projHk k E Ψ := by
  ext p h
  simp only [projHk_apply, PiLp.sub_apply, projL2_sub]

private lemma norm_sq_projHk_union {Γ : Type*} (k : ℕ) {E F : Set Γ}
    (hEF : Disjoint E F) (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    ‖projHk k (E ∪ F) Φ‖ ^ 2 = ‖projHk k E Φ‖ ^ 2 + ‖projHk k F Φ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, projHk_apply, norm_sq_projL2_union hEF,
    Finset.sum_add_distrib]

private lemma norm_sq_eq_projHk_add_compl {Γ : Type*} (k : ℕ) (E : Set Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    ‖Φ‖ ^ 2 = ‖projHk k E Φ‖ ^ 2 + ‖projHk k Eᶜ Φ‖ ^ 2 := by
  have h := norm_sq_projHk_union k (E := E) (F := Eᶜ) disjoint_compl_right Φ
  rwa [Set.union_compl_self, projHk_univ] at h

private lemma norm_projHk_le {Γ : Type*} (k : ℕ) (E : Set Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    ‖projHk k E Φ‖ ≤ ‖Φ‖ := by
  have hsq : ‖projHk k E Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
    have h := norm_sq_eq_projHk_add_compl k E Φ
    nlinarith [sq_nonneg ‖projHk k Eᶜ Φ‖]
  nlinarith [norm_nonneg (projHk k E Φ), norm_nonneg Φ]

private def tensorRight {Γ : Type*} (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) ℂ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ) :=
  WithLp.toLp 2 fun p ↦ ∑ j : Fin k, X p.2 j • Φ (p.1, j)

@[simp]
private lemma tensorRight_apply {Γ : Type*} (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) ℂ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) (r i : Fin k) :
    tensorRight k X Φ (r, i) = ∑ j : Fin k, X i j • Φ (r, j) := rfl

private lemma projHk_tensorRight {Γ : Type*} (k : ℕ) (E : Set Γ)
    (X : CStarMatrix (Fin k) (Fin k) ℂ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    projHk k E (tensorRight k X Φ) = tensorRight k X (projHk k E Φ) := by
  ext ⟨r, i⟩ h
  have hsum_eval (v : Fin k → L2Group Γ) : (∑ j : Fin k, v j) h = ∑ j : Fin k, v j h := by
    let ev : L2Group Γ →+ ℂ :=
      { toFun := fun f ↦ f h, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact map_sum ev v Finset.univ
  simp only [projHk_apply, tensorRight_apply, projL2_apply]
  by_cases hh : h ∈ E
  · rw [Set.indicator_of_mem hh, hsum_eval, hsum_eval]
    simp [Set.indicator_of_mem hh]
  · rw [Set.indicator_of_notMem hh, hsum_eval]
    simp [Set.indicator_of_notMem hh]

private lemma row_norm_sq_eq_re_gram {Γ : Type*} {k : ℕ}
    (A : CStarMatrix (Fin k) (Fin k) ℂ) (v : Fin k → L2Group Γ) :
    (∑ i : Fin k, ‖∑ j : Fin k, A i j • v j‖ ^ 2) =
      RCLike.re (∑ j₁ : Fin k, ∑ j₂ : Fin k, (star A * A) j₁ j₂ * ⟪v j₁, v j₂⟫_ℂ) := by
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← map_sum]
  congr 1
  calc (∑ i : Fin k, ⟪∑ j₁ : Fin k, A i j₁ • v j₁, ∑ j₂ : Fin k, A i j₂ • v j₂⟫_ℂ)
      = ∑ i : Fin k, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          (star (A i j₁) * A i j₂) * ⟪v j₁, v j₂⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    _ = ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          (∑ i : Fin k, star (A i j₁) * A i j₂) * ⟪v j₁, v j₂⟫_ℂ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
    _ = ∑ j₁ : Fin k, ∑ j₂ : Fin k, (star A * A) j₁ j₂ * ⟪v j₁, v j₂⟫_ℂ := by
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]

private lemma norm_sq_tensorRight_le {Γ : Type*} {k : ℕ}
    {X : CStarMatrix (Fin k) (Fin k) ℂ} (hX : ‖X‖ ≤ 1)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    ‖tensorRight k X Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
  have hle1 : star X * X ≤ 1 :=
    star_mul_self_le_one_of_twoByTwoContraction_nonneg
      (twoByTwoContraction_nonneg_of_norm_le_one hX)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hle1)
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, tensorRight_apply]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hrowX := row_norm_sq_eq_re_gram X (fun j ↦ Φ (r, j))
  have hrowS := row_norm_sq_eq_re_gram S (fun j ↦ Φ (r, j))
  have hS_nonneg : 0 ≤ ∑ i : Fin k, ‖∑ j : Fin k, S i j • Φ (r, j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hadd : (∑ i : Fin k, ‖∑ j : Fin k, X i j • Φ (r, j)‖ ^ 2) +
      (∑ i : Fin k, ‖∑ j : Fin k, S i j • Φ (r, j)‖ ^ 2) =
      ∑ j : Fin k, ‖Φ (r, j)‖ ^ 2 := by
    rw [hrowX, hrowS, ← map_add, ← Finset.sum_add_distrib]
    have hmat (j₁ j₂ : Fin k) : (star X * X) j₁ j₂ + (star S * S) j₁ j₂ =
        (1 : CStarMatrix (Fin k) (Fin k) ℂ) j₁ j₂ := by
      have := congrArg (fun M ↦ M j₁ j₂) hS
      simp only [CStarMatrix.sub_apply] at this
      linear_combination -this
    have hsum : (∑ j₁ : Fin k,
          ((∑ j₂ : Fin k, (star X * X) j₁ j₂ * ⟪Φ (r, j₁), Φ (r, j₂)⟫_ℂ) +
          ∑ j₂ : Fin k, (star S * S) j₁ j₂ * ⟪Φ (r, j₁), Φ (r, j₂)⟫_ℂ)) =
        ∑ j : Fin k, ⟪Φ (r, j), Φ (r, j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single j₁]
      · rw [← add_mul, hmat j₁ j₁, CStarMatrix.one_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
      · intro j₂ _ hj
        rw [← add_mul, hmat j₁ j₂, CStarMatrix.one_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hj h.symm).elim), zero_mul]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₁))
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (Φ (r, j))).symm
  linarith

private def rhoTilde {Γ : Type*} [Group Γ] (k : ℕ) (g : Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ) :=
  WithLp.toLp 2 fun p ↦ rightRegularEquiv g⁻¹ (Φ p)

@[simp]
private lemma rhoTilde_apply {Γ : Type*} [Group Γ] (k : ℕ) (g : Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) (p : Fin k × Fin k) :
    rhoTilde k g Φ p = rightRegularEquiv g⁻¹ (Φ p) := rfl

private lemma norm_sq_rhoTilde {Γ : Type*} [Group Γ] (k : ℕ) (g : Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    ‖rhoTilde k g Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2]

private lemma projHk_image_mul_rhoTilde {Γ : Type*} [Group Γ] (k : ℕ)
    (E : Set Γ) (g : Γ)
    (Φ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ)) :
    projHk k ((· * g) '' E) (rhoTilde k g Φ) = rhoTilde k g (projHk k E Φ) := by
  ext p h
  have hmem : h ∈ (· * g) '' E ↔ h * g⁻¹ ∈ E := by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hx; exact ⟨h * g⁻¹, hx, by simp⟩
  simp only [projHk_apply, rhoTilde_apply, projL2_apply, rightRegularEquiv_apply]
  by_cases hh : h * g⁻¹ ∈ E
  · rw [Set.indicator_of_mem (hmem.mpr hh), Set.indicator_of_mem hh, rightRegularEquiv_apply]
  · rw [Set.indicator_of_notMem (mt hmem.mp hh), Set.indicator_of_notMem hh]

private lemma exists_approx_invariant_prob {Γ : Type*} [Group Γ]
    (K : Finset Γ) {ε : ℝ} (k : ℕ)
    (ψ : UCPMap (GroupCStarAlgebra Γ) (CStarMatrix (Fin k) (Fin k) ℂ))
    (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) (ReducedGroupCStarAlgebra Γ))
    (happrox : ∀ g ∈ K,
      ‖η (ψ (GroupCStarAlgebra.ofGroup Γ g)) -
        canonicalQuotient Γ (GroupCStarAlgebra.ofGroup Γ g)‖ < ε) :
    ∃ ν : Set Γ → ℝ,
      ν Set.univ = 1 ∧
      (∀ E : Set Γ, 0 ≤ ν E ∧ ν E ≤ 1) ∧
      (∀ E F : Set Γ, Disjoint E F → ν (E ∪ F) = ν E + ν F) ∧
      ∀ (E : Set Γ) (g : Γ), g ∈ K →
        |ν ((· * g) '' E) - ν E| ≤ 2 * ε + 2 * Real.sqrt (2 * ε) := by
  classical
  have hchoi : 0 ≤ CStarMatrix.choiMatrix η.toLinearMap :=
    η.toCompletelyPositiveMap.choiMatrix_nonneg
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hchoi
  have hη_eq (X : CStarMatrix (Fin k) (Fin k) ℂ) :
      η X = ∑ i : Fin k, ∑ j : Fin k, X i j • ∑ r : Fin k, star (R r i) * R r j := by
    conv_lhs => rw [← UCPMap.toLinearMap_apply, CStarMatrix.apply_eq_sum_choiMatrix η.toLinearMap X]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR]; simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
  have hsum_R_one : (∑ r : Fin k, ∑ j : Fin k, star (R r j) * R r j) = 1 := by
    have h1 := (hη_eq 1).symm.trans η.map_one
    rw [← h1, Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [CStarMatrix.one_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_smul]
    · intro i _ hij
      rw [CStarMatrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), zero_smul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hδ₁_inner : ⟪δ₁, δ₁⟫_ℂ = 1 := by simp [δ₁]
  have hδ₁_norm : ‖δ₁‖ = 1 := by
    have hsq : ‖δ₁‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hδ₁_inner]; simp
    nlinarith [norm_nonneg δ₁]
  let Ξ : PiLp 2 (fun _ : Fin k × Fin k ↦ L2Group Γ) :=
    WithLp.toLp 2 fun p ↦ (R p.1 p.2 : L2Group Γ →L[ℂ] L2Group Γ) δ₁
  have hΞ_norm_sq : ‖Ξ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hinner : ⟪Ξ, Ξ⟫_ℂ = 1 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      have hterm (r j : Fin k) : ⟪Ξ (r, j), Ξ (r, j)⟫_ℂ =
          ⟪δ₁, ((star (R r j) * R r j : ReducedGroupCStarAlgebra Γ) :
            L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ := by
        change ⟪(R r j : L2Group Γ →L[ℂ] L2Group Γ) δ₁,
          (R r j : L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_right, map_mul, map_star]
        rfl
      simp_rw [hterm, ← inner_sum]
      have hop : (∑ x : Fin k, ∑ y : Fin k,
          ((star (R x y) * R x y : ReducedGroupCStarAlgebra Γ) :
            L2Group Γ →L[ℂ] L2Group Γ) δ₁) =
          ((∑ x : Fin k, ∑ y : Fin k, star (R x y) * R x y : ReducedGroupCStarAlgebra Γ) :
            L2Group Γ →L[ℂ] L2Group Γ) δ₁ := by
        simp [map_sum]
      rw [hop, hsum_R_one, map_one, one_apply_eq_self, hδ₁_inner]
    rw [hinner]; simp
  let ν : Set Γ → ℝ := fun E ↦ ‖projHk k E Ξ‖ ^ 2
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · simpa [ν, projHk_univ] using hΞ_norm_sq
  · intro E
    refine ⟨sq_nonneg _, ?_⟩
    have hle := norm_projHk_le k E Ξ
    have hsq := mul_self_le_mul_self (norm_nonneg _) hle
    nlinarith [hΞ_norm_sq]
  · intro E F hEF
    exact norm_sq_projHk_union k hEF Ξ
  · intro E g hg
    let ug : GroupCStarAlgebra Γ := GroupCStarAlgebra.ofGroup Γ g
    let X : CStarMatrix (Fin k) (Fin k) ℂ := ψ ug
    have hug_norm : ‖ug‖ ≤ 1 := by
      have hsq : ‖ug‖ * ‖ug‖ ≤ 1 := by
        rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]
        exact norm_one.le
      nlinarith [norm_nonneg ug]
    have hX_norm : ‖X‖ ≤ 1 := (ψ.norm_apply_le ug).trans hug_norm
    let u := tensorRight k X Ξ
    let v := rhoTilde k g Ξ
    have hv_sq : ‖v‖ ^ 2 = 1 := (norm_sq_rhoTilde k g Ξ).trans hΞ_norm_sq
    have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
    have hu_sq : ‖u‖ ^ 2 ≤ 1 := (norm_sq_tensorRight_le hX_norm Ξ).trans_eq hΞ_norm_sq
    have hu_norm : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
    have hinner_uv : ⟪v, u⟫_ℂ =
        ⟪leftRegularEquiv g δ₁, (η X : L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      have hrow (r i : Fin k) : ⟪v (r, i), u (r, i)⟫_ℂ =
          ∑ j : Fin k, X i j *
            ⟪leftRegularEquiv g δ₁, ((star (R r i) * R r j : ReducedGroupCStarAlgebra Γ) :
              L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ := by
        simp only [v, u, rhoTilde_apply, tensorRight_apply, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (X i j * ·) ?_
        change ⟪rightRegularEquiv g⁻¹ ((R r i : L2Group Γ →L[ℂ] L2Group Γ) δ₁),
          (R r j : L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ = _
        rw [← commute_rightRegular_apply (R r i) g⁻¹ δ₁, ← leftRegularEquiv_single_one g,
          ← ContinuousLinearMap.adjoint_inner_right, map_mul, map_star]
        rfl
      simp_rw [hrow]
      rw [Finset.sum_comm]
      have hrhs : (η X : L2Group Γ →L[ℂ] L2Group Γ) δ₁ =
          ∑ i : Fin k, ∑ j : Fin k, X i j • ∑ r : Fin k,
            ((star (R r i) * R r j : ReducedGroupCStarAlgebra Γ) :
              L2Group Γ →L[ℂ] L2Group Γ) δ₁ := by
        rw [hη_eq X]
        simp [map_sum, map_smul]
      rw [hrhs, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_sum, Finset.mul_sum]
    have hre_bound : 1 - RCLike.re ⟪v, u⟫_ℂ < ε := by
      have hl_norm : ‖leftRegularEquiv g δ₁‖ = 1 := by simp [hδ₁_norm]
      have hl_inner : ⟪leftRegularEquiv g δ₁, leftRegularEquiv g δ₁⟫_ℂ = 1 :=
        ((leftRegularEquiv g).inner_map_map δ₁ δ₁).trans hδ₁_inner
      have hquot_δ₁ : (canonicalQuotient Γ ug : L2Group Γ →L[ℂ] L2Group Γ) δ₁ =
          leftRegularEquiv g δ₁ := by
        rw [subtype_canonicalQuotient, leftRegularHom_ofGroup]
        rfl
      have hdiff_inner : 1 - ⟪v, u⟫_ℂ =
          ⟪leftRegularEquiv g δ₁,
            ((canonicalQuotient Γ ug - η X : ReducedGroupCStarAlgebra Γ) :
              L2Group Γ →L[ℂ] L2Group Γ) δ₁⟫_ℂ := by
        rw [hinner_uv, ← hl_inner, map_sub, sub_apply, inner_sub_right, hquot_δ₁]
      calc 1 - RCLike.re ⟪v, u⟫_ℂ = RCLike.re (1 - ⟪v, u⟫_ℂ) := by simp
        _ ≤ ‖1 - ⟪v, u⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖leftRegularEquiv g δ₁‖ *
            ‖((canonicalQuotient Γ ug - η X : ReducedGroupCStarAlgebra Γ) :
              L2Group Γ →L[ℂ] L2Group Γ) δ₁‖ := by
          rw [hdiff_inner]; exact norm_inner_le_norm _ _
        _ ≤ 1 * (‖(canonicalQuotient Γ ug - η X : ReducedGroupCStarAlgebra Γ)‖ * ‖δ₁‖) := by
          rw [hl_norm, ← ReducedGroupCStarAlgebra.norm_subtype (canonicalQuotient Γ ug - η X)]
          gcongr
          exact ((canonicalQuotient Γ ug - η X : ReducedGroupCStarAlgebra Γ) :
            L2Group Γ →L[ℂ] L2Group Γ).le_opNorm δ₁
        _ = ‖η X - canonicalQuotient Γ ug‖ := by rw [one_mul, hδ₁_norm, mul_one, norm_sub_rev]
        _ < ε := happrox g hg
    have huv_sq : ‖u - v‖ ^ 2 ≤ 2 * ε := by
      have hsub := norm_sub_sq (𝕜 := ℂ) u v
      have hsymm : RCLike.re ⟪u, v⟫_ℂ = RCLike.re ⟪v, u⟫_ℂ := inner_re_symm u v
      nlinarith
    have huv_norm : ‖u - v‖ ≤ Real.sqrt (2 * ε) := by
      rw [← Real.sqrt_sq (norm_nonneg (u - v))]
      exact Real.sqrt_le_sqrt huv_sq
    have h1_sub_u_sq : 1 - ‖u‖ ^ 2 ≤ 2 * ε := by
      have hcs : RCLike.re ⟪v, u⟫_ℂ ≤ ‖u‖ :=
        (RCLike.re_le_norm _).trans ((norm_inner_le_norm v u).trans (by rw [hv_norm, one_mul]))
      nlinarith [norm_nonneg u]
    let S : Set Γ := (· * g) '' E
    have hdefect (B : Set Γ) : 0 ≤ ‖projHk k B Ξ‖ ^ 2 - ‖projHk k B u‖ ^ 2 := by
      rw [projHk_tensorRight]
      linarith [norm_sq_tensorRight_le hX_norm (projHk k B Ξ)]
    have hdefect_S : |‖projHk k S Ξ‖ ^ 2 - ‖projHk k S u‖ ^ 2| ≤ 2 * ε := by
      have h0 : 0 ≤ ‖projHk k S Ξ‖ ^ 2 - ‖projHk k S u‖ ^ 2 := hdefect S
      have h0c : 0 ≤ ‖projHk k Sᶜ Ξ‖ ^ 2 - ‖projHk k Sᶜ u‖ ^ 2 := hdefect Sᶜ
      have hsum_Ξ := norm_sq_eq_projHk_add_compl k S Ξ
      have hsum_u := norm_sq_eq_projHk_add_compl k S u
      rw [abs_of_nonneg h0]
      linarith
    have hdiff_uv : |‖projHk k S u‖ ^ 2 - ‖projHk k S v‖ ^ 2| ≤ 2 * Real.sqrt (2 * ε) := by
      have hpu_le : ‖projHk k S u‖ ≤ 1 := (norm_projHk_le k S u).trans hu_norm
      have hpv_le : ‖projHk k S v‖ ≤ 1 := (norm_projHk_le k S v).trans hv_norm.le
      have hsub_norm : |‖projHk k S u‖ - ‖projHk k S v‖| ≤ ‖u - v‖ :=
        (abs_norm_sub_norm_le _ _).trans
          (by rw [← projHk_sub]; exact norm_projHk_le k S (u - v))
      have hfac : |‖projHk k S u‖ ^ 2 - ‖projHk k S v‖ ^ 2| =
          |‖projHk k S u‖ - ‖projHk k S v‖| * (‖projHk k S u‖ + ‖projHk k S v‖) := by
        rw [sq_sub_sq, abs_mul, mul_comm,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hfac]
      calc |‖projHk k S u‖ - ‖projHk k S v‖| * (‖projHk k S u‖ + ‖projHk k S v‖)
          ≤ ‖u - v‖ * 2 := mul_le_mul hsub_norm (by linarith)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ Real.sqrt (2 * ε) * 2 := mul_le_mul_of_nonneg_right huv_norm (by norm_num)
        _ = 2 * Real.sqrt (2 * ε) := by ring
    have hv_S : ‖projHk k S v‖ ^ 2 = ν E := by
      change ‖projHk k ((· * g) '' E) (rhoTilde k g Ξ)‖ ^ 2 = ‖projHk k E Ξ‖ ^ 2
      rw [projHk_image_mul_rhoTilde, norm_sq_rhoTilde]
    have htri : |ν S - ν E| ≤
        |‖projHk k S Ξ‖ ^ 2 - ‖projHk k S u‖ ^ 2| +
        |‖projHk k S u‖ ^ 2 - ‖projHk k S v‖ ^ 2| := by
      rw [← hv_S]
      simpa only [ν] using abs_sub_le (‖projHk k S Ξ‖ ^ 2) (‖projHk k S u‖ ^ 2) (‖projHk k S v‖ ^ 2)
    linarith

/-- If every finite subset `K : Finset Γ` and tolerance `ε > 0` admit `k ≥ 1` and unital completely
positive maps `ψ : UCPMap (GroupCStarAlgebra Γ) (CStarMatrix (Fin k) (Fin k) ℂ)` and
`η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) (ReducedGroupCStarAlgebra Γ)` approximating the
canonical quotient on `K` within `ε`, then `Γ` admits a right-invariant finitely additive
probability measure on $\mathcal{P}(\Gamma)$. -/
theorem exists_rightInvariantFinitelyAdditiveProb_of_approx_ucp_group
    {Γ : Type*} [Group Γ]
    (happrox : ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε →
      ∃ (k : ℕ) (_ : 1 ≤ k) (ψ : UCPMap (GroupCStarAlgebra Γ) (CStarMatrix (Fin k) (Fin k) ℂ))
        (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) (ReducedGroupCStarAlgebra Γ)),
        ∀ g ∈ K,
          ‖η (ψ (GroupCStarAlgebra.ofGroup Γ g)) -
            canonicalQuotient Γ (GroupCStarAlgebra.ofGroup Γ g)‖ < ε) :
    ∃ μ : Set Γ → ℝ, IsRightInvariantFinitelyAdditiveProb Γ μ := by
  classical
  let I := Finset Γ × ℕ
  let εSeq : I → ℝ := fun i ↦ ((i.2 : ℝ) + 1)⁻¹
  have hε_pos (i : I) : 0 < εSeq i := by positivity
  have hex (i : I) : ∃ ν : Set Γ → ℝ,
      ν Set.univ = 1 ∧
      (∀ E : Set Γ, 0 ≤ ν E ∧ ν E ≤ 1) ∧
      (∀ E F : Set Γ, Disjoint E F → ν (E ∪ F) = ν E + ν F) ∧
      ∀ (E : Set Γ) (g : Γ), g ∈ i.1 →
        |ν ((· * g) '' E) - ν E| ≤ 2 * εSeq i + 2 * Real.sqrt (2 * εSeq i) := by
    obtain ⟨k, _, ψ, η, hi⟩ := happrox i.1 (hε_pos i)
    exact exists_approx_invariant_prob i.1 k ψ η hi
  choose ν hν_univ hν_bounds hν_add hν_inv using hex
  let ω : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
  have hlim (E : Set Γ) : ∃ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun i : I ↦ ν i E) (ω : Filter I) (𝓝 x) :=
    isCompact_Icc.ultrafilter_le_nhds' (ω.map fun i ↦ ν i E)
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun i ↦ hν_bounds i E))
  choose μ hμ_mem hμ_tendsto using hlim
  refine ⟨μ, ?_, fun E ↦ (hμ_mem E).1, ?_, ?_⟩
  · refine tendsto_nhds_unique (hμ_tendsto Set.univ) ?_
    simpa only [hν_univ] using tendsto_const_nhds
  · intro E F hEF
    refine tendsto_nhds_unique (hμ_tendsto (E ∪ F)) ?_
    simpa only [hν_add _ E F hEF] using (hμ_tendsto E).add (hμ_tendsto F)
  · intro E g
    suffices hdiff : μ ((· * g) '' E) - μ E = 0 by linarith
    refine tendsto_nhds_unique ((hμ_tendsto ((· * g) '' E)).sub (hμ_tendsto E)) ?_
    refine (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_).mono_left (Ultrafilter.of_le _)
    let δ₀ : ℝ := min (δ / 4) ((δ / 4) ^ 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ₀)
    refine ⟨({g}, N), fun i hi ↦ ?_⟩
    have hg_mem : g ∈ i.1 := hi.1 (Finset.mem_singleton_self g)
    have hN_le : N ≤ i.2 := hi.2
    have h2ε_lt : 2 * εSeq i < δ₀ := by
      have h1 : 2 / δ₀ < (i.2 : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hN_le)
      have h2 : 2 < ((i.2 : ℝ) + 1) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp h1
      rw [mul_comm] at h2
      simpa [εSeq, mul_comm] using (mul_inv_lt_iff₀ (by positivity)).mpr h2
    have hterm1 : 2 * εSeq i < δ / 4 := h2ε_lt.trans_le (min_le_left _ _)
    have hterm2 : 2 * Real.sqrt (2 * εSeq i) ≤ δ / 2 := by
      have hsq : Real.sqrt (2 * εSeq i) ≤ δ / 4 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 4)]
        exact Real.sqrt_le_sqrt (h2ε_lt.le.trans (min_le_right _ _))
      linarith
    rw [Real.dist_eq, sub_zero]
    exact (hν_inv i E g hg_mem).trans_lt (by linarith)

/-- **Amenability from full group $C^*$-algebra nuclearity**: if `GroupCStarAlgebra Γ` is nuclear,
then `Γ` admits a right-invariant finitely additive probability measure on $\mathcal{P}(\Gamma)$. -/
theorem exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_groupCStarAlgebra
    {Γ : Type*} [Group Γ] [IsNuclearCStarAlgebra (GroupCStarAlgebra Γ)] :
    ∃ μ : Set Γ → ℝ, IsRightInvariantFinitelyAdditiveProb Γ μ := by
  classical
  refine exists_rightInvariantFinitelyAdditiveProb_of_approx_ucp_group fun K {ε} hε ↦ ?_
  let F : Finset (GroupCStarAlgebra Γ) :=
    K.image fun g ↦ (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ)
  obtain ⟨k, hk, ψ, η₀, hF⟩ := unital_approx_of_isNuclearCStarAlgebra F hε
  refine ⟨k, hk, ψ, (UCPMap.ofStarAlgHom (canonicalQuotient Γ)).comp η₀, fun g hg ↦ ?_⟩
  rw [UCPMap.comp_apply, UCPMap.ofStarAlgHom_apply, ← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (canonicalQuotient Γ).toNonUnitalStarAlgHom _).trans_lt
    (hF _ (Finset.mem_image_of_mem _ hg))

/-- **Amenability from reduced group $C^*$-algebra nuclearity**: if `ReducedGroupCStarAlgebra Γ` is
nuclear, then `Γ` admits a right-invariant finitely additive probability measure on
$\mathcal{P}(\Gamma)$. -/
theorem exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_reducedGroupCStarAlgebra
    {Γ : Type*} [Group Γ] [IsNuclearCStarAlgebra (ReducedGroupCStarAlgebra Γ)] :
    ∃ μ : Set Γ → ℝ, IsRightInvariantFinitelyAdditiveProb Γ μ := by
  classical
  refine exists_rightInvariantFinitelyAdditiveProb_of_approx_ucp_group fun K {ε} hε ↦ ?_
  let F : Finset (ReducedGroupCStarAlgebra Γ) :=
    K.image fun g ↦ canonicalQuotient Γ (GroupCStarAlgebra.ofGroup Γ g)
  obtain ⟨k, hk, ψ₀, η, hF⟩ := unital_approx_of_isNuclearCStarAlgebra F hε
  refine ⟨k, hk, ψ₀.comp (UCPMap.ofStarAlgHom (canonicalQuotient Γ)), η, fun g hg ↦ ?_⟩
  exact hF _ (Finset.mem_image_of_mem _ hg)

end AmenabilityFromUCP

/-! ### 3. Paradoxical decomposition of `FreeGroup S` and non-nuclearity of $C^*(\mathbf{F}_S)$ and
$C^*_r(\mathbf{F}_S)$ -/

section FreeGroupNonNuclear

/-- No free group `FreeGroup S` on at least two generators (`2 ≤ ENat.card S`) admits a
right-invariant finitely additive probability measure on $\mathcal{P}(\mathrm{FreeGroup}\ S)$. -/
theorem not_exists_rightInvariantFinitelyAdditiveProb_freeGroup
    {S : Type*} (hS : 2 ≤ ENat.card S) :
    ¬ ∃ μ : Set (FreeGroup S) → ℝ, IsRightInvariantFinitelyAdditiveProb (FreeGroup S) μ := by
  classical
  rintro ⟨μ, hμ⟩
  have h1lt : 1 < ENat.card S := lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hS
  have : Nontrivial S := (ENat.one_lt_card_iff_nontrivial S).mp h1lt
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let W : S × Bool → Set (FreeGroup S) := fun p ↦ {x : FreeGroup S | x.toWord.getLast? = some p}
  have hdisj {p q : S × Bool} (hpq : p ≠ q) : Disjoint (W p) (W q) :=
    Set.disjoint_left.mpr fun x hxp hxq ↦ hpq (Option.some.inj (hxp.symm.trans hxq))
  have hcover (s : S) :
      (Set.univ : Set (FreeGroup S)) =
        W (s, false) ∪ (· * (FreeGroup.of s)⁻¹) '' W (s, true) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, true_iff]
    by_cases hx : x ∈ W (s, false)
    · exact Or.inl hx
    · refine Or.inr ⟨x * FreeGroup.of s, ?_, mul_inv_cancel_right x (FreeGroup.of s)⟩
      change (x * FreeGroup.mk [(s, true)]).toWord.getLast? = some (s, true)
      rw [FreeGroup.toWord_mul_mk_eq]
      have hne : x.toWord.getLast? ≠ some (s, !true) := hx
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), List.concat_eq_append,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  have hge_one (s : S) : 1 ≤ μ (W (s, false) ∪ W (s, true)) := by
    have hdisj_s : Disjoint (W (s, false)) (W (s, true)) := hdisj (by simp)
    rw [hμ.2.2.1 _ _ hdisj_s]
    have h1 : 1 ≤ μ (W (s, false)) + μ ((· * (FreeGroup.of s)⁻¹) '' W (s, true)) := by
      have huniv := hμ.1
      rw [hcover s] at huniv
      linarith [hμ.union_le (W (s, false)) ((· * (FreeGroup.of s)⁻¹) '' W (s, true))]
    rwa [hμ.2.2.2 (W (s, true)) (FreeGroup.of s)⁻¹] at h1
  let Ua := W (a, false) ∪ W (a, true)
  let Ub := W (b, false) ∪ W (b, true)
  have hdisj_ab : Disjoint Ua Ub := by
    refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
    rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;>
      exact hab (congrArg Prod.fst (Option.some.inj (hxa.symm.trans hxb)))
  have hle_one : μ (Ua ∪ Ub) ≤ 1 := by
    simpa [hμ.1] using hμ.mono (Set.subset_univ (Ua ∪ Ub))
  rw [hμ.2.2.1 Ua Ub hdisj_ab] at hle_one
  linarith [hge_one a, hge_one b]

/-- For any generating type `S` with `2 ≤ ENat.card S`, the full group $C^*$-algebra
`GroupCStarAlgebra (FreeGroup S)` is not nuclear. -/
theorem not_isNuclearCStarAlgebra_groupCStarAlgebra_freeGroup
    {S : Type*} (hS : 2 ≤ ENat.card S) :
    ¬ IsNuclearCStarAlgebra (GroupCStarAlgebra (FreeGroup S)) :=
  fun _ ↦ not_exists_rightInvariantFinitelyAdditiveProb_freeGroup hS
    exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_groupCStarAlgebra

/-- For any generating type `S` with `2 ≤ ENat.card S`, the reduced group $C^*$-algebra
`ReducedGroupCStarAlgebra (FreeGroup S)` is not nuclear. -/
theorem not_isNuclearCStarAlgebra_reducedGroupCStarAlgebra_freeGroup
    {S : Type*} (hS : 2 ≤ ENat.card S) :
    ¬ IsNuclearCStarAlgebra (ReducedGroupCStarAlgebra (FreeGroup S)) :=
  fun _ ↦ not_exists_rightInvariantFinitelyAdditiveProb_freeGroup hS
    exists_rightInvariantFinitelyAdditiveProb_of_isNuclear_reducedGroupCStarAlgebra

/-- The full group $C^*$-algebra `GroupCStarAlgebra CountableFreeGroup` ($C^*(\mathbb{F})$) of the
free group on countably many generators is not nuclear. -/
theorem not_isNuclearCStarAlgebra_countableFreeGroup :
    ¬ IsNuclearCStarAlgebra (GroupCStarAlgebra CountableFreeGroup) :=
  not_isNuclearCStarAlgebra_groupCStarAlgebra_freeGroup (S := ℕ)
    (by simp [ENat.card_eq_top_of_infinite])

/-- The reduced group $C^*$-algebra `ReducedFreeGroupCStarAlgebra` ($C^*_r(\mathbb{F})$) of the
free group on countably many generators is not nuclear. -/
theorem not_isNuclearCStarAlgebra_reducedFreeGroupCStarAlgebra :
    ¬ IsNuclearCStarAlgebra ReducedFreeGroupCStarAlgebra :=
  not_isNuclearCStarAlgebra_reducedGroupCStarAlgebra_freeGroup (S := ℕ)
    (by simp [ENat.card_eq_top_of_infinite])

/-- Sharpness witness: for any subsingleton group `Γ`, `GroupCStarAlgebra Γ` is nuclear. -/
theorem isNuclearCStarAlgebra_groupCStarAlgebra_of_subsingleton
    (Γ : Type*) [Group Γ] [Subsingleton Γ] :
    IsNuclearCStarAlgebra (GroupCStarAlgebra Γ) :=
  (GroupCStarAlgebra.equivComplexOfSubsingleton Γ).symm.isNuclearCStarAlgebra_iff.mp inferInstance

/-- Sharpness witness: for any subsingleton group `Γ`, `ReducedGroupCStarAlgebra Γ` is nuclear. -/
theorem isNuclearCStarAlgebra_reducedGroupCStarAlgebra_of_subsingleton
    (Γ : Type*) [Group Γ] [Subsingleton Γ] :
    IsNuclearCStarAlgebra (ReducedGroupCStarAlgebra Γ) :=
  (ReducedGroupCStarAlgebra.equivComplexOfSubsingleton Γ).symm.isNuclearCStarAlgebra_iff.mp
    inferInstance

end FreeGroupNonNuclear

end CStarAlgebra
