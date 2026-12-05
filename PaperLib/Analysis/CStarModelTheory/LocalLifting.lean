module

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct
public import PaperLib.Analysis.CStarModelTheory.WEP
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Unital CPAP, Choi–Effros Lifting, the Local Lifting Property, and Kirchberg's Factorization

This module establishes the equivalence between contractive nuclearity
(`CStarAlgebra.IsNuclearCStarAlgebra`) and the unital completely positive approximation property
(`CStarAlgebra.HasUnitalCPAP`) for unital $C^*$-algebras, proves that every nuclear unital
$C^*$-algebra has the weak expectation property (WEP) and quotient weak expectation property (QWEP),
exhibits the principal-ultrafilter matrix ultraproduct nuclearity witness, formalizes operator
subsystems and Kirchberg's local lifting property (LLP), proves the Choi–Effros contractive
completely positive lifting theorem for matrix algebras $M_k(\mathbb{C})$, proves Kirchberg's
factorization theorem ($\mathrm{QWEP} + \mathrm{LLP} \implies \mathrm{WEP}$), and states
Kirchberg's weak QWEP conjecture.

## Main declarations

- `CStarAlgebra.HasUnitalCPAP`, `CStarAlgebra.isNuclearCStarAlgebra_iff_hasUnitalCPAP`:
  unital completely positive approximation property through $M_k(\mathbb{C})$ and its equivalence
  with canonical contractive nuclearity `CStarAlgebra.IsNuclearCStarAlgebra`.
- `CStarAlgebra.IsNuclearCStarAlgebra.hasWEP`, `CStarAlgebra.IsNuclearCStarAlgebra.hasQWEP`,
  `CStarAlgebra.isNuclearCStarAlgebra_of_subsingleton`,
  `CStarAlgebra.isNuclearCStarAlgebra_cstarMatrix_complex`,
  `CStarAlgebra.isNuclearCStarAlgebra_complex`,
  `CStarAlgebra.isNuclearCStarAlgebra_matrixUltraproduct_pure`: WEP and QWEP of nuclear unital
  $C^*$-algebras and nuclearity witnesses including principal-ultrafilter matrix ultraproducts.
- `CStarAlgebra.IsOperatorSubsystem`, `CStarAlgebra.IsLocalCCPLift`, `CStarAlgebra.HasLLP`:
  operator subsystems, local contractive completely positive lifts, and Kirchberg's LLP.
- `CStarAlgebra.exists_ccpLift_cstarMatrix_complex`, `CStarAlgebra.hasLLP_cstarMatrix_complex`,
  `CStarAlgebra.hasLLP_complex`, `CStarAlgebra.hasLLP_of_subsingleton`: Choi–Effros contractive
  completely positive lifting theorem for $M_k(\mathbb{C})$ and LLP witnesses.
- `CStarAlgebra.hasWEP_of_hasQWEP_of_hasLLP`: Kirchberg's factorization of WEP into QWEP and LLP.
- `CStarAlgebra.IsWeakQWEPWitness`, `CStarAlgebra.WeakQWEPConjecture`,
  `CStarAlgebra.not_isWeakQWEPWitness_of_isNuclear`,
  `CStarAlgebra.not_isWeakQWEPWitness_matrixUltraproduct_pure`: Kirchberg's weak QWEP conjecture
  and nuclear non-witness theorems.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra NNReal Matrix
open Filter Topology

namespace CStarAlgebra

/-! ### 1. Rank-one complete positivity and order-independence helpers -/

/-- Scoped low-priority spectral partial order on any non-unital $C^*$-algebra `A`. -/
noncomputable scoped instance (priority := 100) instSpectralPartialOrder
    (A : Type*) [NonUnitalCStarAlgebra A] : PartialOrder A :=
  CStarAlgebra.spectralOrder A

/-- Scoped low-priority `StarOrderedRing` instance for the spectral partial order on any non-unital
$C^*$-algebra `A`. -/
scoped instance (priority := 100) instSpectralStarOrderedRing
    (A : Type*) [NonUnitalCStarAlgebra A] : StarOrderedRing A :=
  CStarAlgebra.spectralOrderedRing A

section Helpers

private lemma partialOrder_eq_of_starOrderedRing {R : Type*} [NonUnitalRing R] [StarRing R]
    (o₁ o₂ : PartialOrder R) (h₁ : @StarOrderedRing R _ o₁ _) (h₂ : @StarOrderedRing R _ o₂ _) :
    o₁ = o₂ :=
  PartialOrder.ext fun x y ↦ by
    rw [@StarOrderedRing.le_iff R _ o₁ _ h₁, @StarOrderedRing.le_iff R _ o₂ _ h₂]

private lemma isNuclearCStarAlgebra_congr_order {A : Type*} [NonUnitalCStarAlgebra A]
    (o₁ o₂ : PartialOrder A) (s₁ : @StarOrderedRing A _ o₁ _) (s₂ : @StarOrderedRing A _ o₂ _) :
    @IsNuclearCStarAlgebra A _ o₁ s₁ ↔ @IsNuclearCStarAlgebra A _ o₂ s₂ := by
  obtain rfl := partialOrder_eq_of_starOrderedRing o₁ o₂ s₁ s₂
  obtain rfl : s₁ = s₂ := Subsingleton.elim _ _
  rfl

private lemma cstarMatrix_map_positiveFunctional_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : A →ₗ[ℂ] ℂ) (hω : ∀ a : A, 0 ≤ a → 0 ≤ ω a)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map ω := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro c
  refine le_of_le_of_eq (hω _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM
    (fun i ↦ c i • (1 : A)))) ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, map_smul,
    CStarMatrix.map_apply, smul_eq_mul]; ring

private lemma cstarMatrix_map_smulRight_nonneg {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {b : B} (hb : 0 ≤ b) (k : ℕ)
    (N : CStarMatrix (Fin k) (Fin k) ℂ) (hN : 0 ≤ N) :
    0 ≤ N.map ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b) := by
  let L : ℂ →ₗ[ℂ] B := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b
  change 0 ≤ CStarMatrix.mapₗ L N
  rw [StarOrderedRing.nonneg_iff] at hN
  induction hN using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨S, rfl⟩
    change 0 ≤ (star S * S).map L
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro y
    have hsum : (∑ i : Fin k, ∑ j : Fin k, star (y i) * ((star S * S).map L i j) * y j) =
        ∑ r : Fin k, star (∑ j : Fin k, S r j • y j) * b * (∑ j : Fin k, S r j • y j) := by
      calc (∑ i : Fin k, ∑ j : Fin k, star (y i) * ((star S * S) i j • b) * y j)
          = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k,
              (star (S r i) * S r j) • (star (y i) * b * y j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [CStarMatrix.mul_apply, mul_smul_comm, smul_mul_assoc, Finset.sum_smul]; rfl
        _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
              (star (S r i) * S r j) • (star (y i) * b * y j) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        _ = ∑ r : Fin k, star (∑ j : Fin k, S r j • y j) * b * (∑ j : Fin k, S r j • y j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
              mul_smul_comm, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    rw [hsum]
    exact Finset.sum_nonneg fun r _ ↦ star_left_conjugate_nonneg hb _
  | zero => rw [map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂

private noncomputable def rankOneCP {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ω : A →ₗ[ℂ] ℂ) (hω : ∀ a : A, 0 ≤ a → 0 ≤ ω a) {b : B} (hb : 0 ≤ b) : A →CP B where
  toLinearMap := ω.smulRight b
  map_cstarMatrix_nonneg' k M hM := by
    rw [show M.map (ω.smulRight b) =
      (M.map ω).map ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b) from by ext i j; simp]
    exact cstarMatrix_map_smulRight_nonneg hb k (M.map ω)
      (cstarMatrix_map_positiveFunctional_nonneg ω hω k M hM)

private lemma rankOne_isCompletelyPositiveOn {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (E : Submodule ℂ A) (ω : A →ₗ[ℂ] ℂ) (hω : ∀ a : A, 0 ≤ a → 0 ≤ ω a)
    {b : B} (hb : 0 ≤ b) :
    PaperLib.Submodule.IsCompletelyPositiveOn E ((ω.comp E.subtype).smulRight b) := by
  rw [PaperLib.Submodule.isCompletelyPositiveOn_iff]; intro k M hM
  rw [show M.map ((ω.comp E.subtype).smulRight b) =
    (M.map E.subtype).map (rankOneCP ω hω hb) from by ext i j; rfl]
  exact (rankOneCP ω hω hb).map_cstarMatrix_nonneg' k (M.map E.subtype) hM

end Helpers

/-! ### 2. Unital CPAP and equivalence with canonical `IsNuclearCStarAlgebra` -/

section NuclearAndUnitalCPAP

/-- A unital $C^*$-algebra $A$ satisfies the unital completely positive approximation property
(unital CPAP) if for every finite subset $F \subseteq A$ and every $\varepsilon > 0$ there exist
$k \in \mathbb{N}$ and unital completely positive maps $\psi : A \to M_k(\mathbb{C})$ and
$\eta : M_k(\mathbb{C}) \to A$ such that $\|\eta(\psi(a)) - a\| < \varepsilon$ for all
$a \in F$. -/
def HasUnitalCPAP (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ))
      (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A), ∀ a ∈ F, ‖η (ψ a) - a‖ < ε

/-- Definitional unfolding of `CStarAlgebra.HasUnitalCPAP`. -/
theorem hasUnitalCPAP_def (A : Type*) [CStarAlgebra A] :
    HasUnitalCPAP A = ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ))
        (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A), ∀ a ∈ F, ‖η (ψ a) - a‖ < ε := rfl

/-- Characterization of `CStarAlgebra.HasUnitalCPAP` by finite-subset u.c.p. approximations. -/
@[simp, grind =]
theorem hasUnitalCPAP_iff {A : Type*} [CStarAlgebra A] :
    HasUnitalCPAP A ↔ ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ))
        (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A), ∀ a ∈ F, ‖η (ψ a) - a‖ < ε := Iff.rfl

/-- Every subsingleton unital $C^*$-algebra satisfies `HasUnitalCPAP` (witnessed by $k = 0$). -/
theorem hasUnitalCPAP_of_subsingleton (A : Type*) [CStarAlgebra A] [Subsingleton A] :
    HasUnitalCPAP A := by
  intro F ε hε
  refine ⟨0,
    ⟨0, by ext i; exact i.elim0, fun m M _ ↦ by
      rw [show M.map (0 : A →ₗ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 from by
        ext p q i; exact i.elim0]⟩,
    ⟨0, Subsingleton.elim _ _, fun m M _ ↦ by
      rw [show M.map (0 : CStarMatrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] A) = 0 from by
        ext p q; exact Subsingleton.elim _ _]⟩,
    fun a _ ↦ ?_⟩
  rw [Subsingleton.elim (_ - a) (0 : A), norm_zero]; exact hε

/-- **Equivalence of Nuclearity and Unital CPAP**: a unital $C^*$-algebra $A$ is nuclear (via
contractive completely positive matrix factorizations) if and only if it satisfies the unital
completely positive approximation property `HasUnitalCPAP A`. -/
theorem isNuclearCStarAlgebra_iff_hasUnitalCPAP {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsNuclearCStarAlgebra A ↔ HasUnitalCPAP A := by
  refine ⟨fun hA ↦ ?_, fun hUCP ↦ ?_⟩
  · by_cases hnt : Nontrivial A
    · intro F ε hε
      classical
      let M₀ : ℝ := 1 + ∑ x ∈ F, ‖x‖
      have hM₀_ge : 1 ≤ M₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ norm_nonneg x)
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge
      let δ : ℝ := min (ε / (4 * M₀)) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
      have hδ_eps : δ ≤ ε / (4 * M₀) := min_le_left _ _
      have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
      obtain ⟨k, ψ, η, hψ_c, hη_c, happrox⟩ := hA.approx_cpap (insert 1 F) hδ_pos
      have hk : 0 < k := by
        by_contra hk0
        obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
        have h1 := happrox 1 (Finset.mem_insert_self 1 F)
        rw [show ψ 1 = 0 from by ext i; exact i.elim0, map_zero, zero_sub, norm_neg, norm_one] at h1
        linarith
      let i₀ : Fin k := ⟨0, hk⟩
      obtain ⟨ω₀, hω₀⟩ := TauCeti.stateSpace_nonempty (A := A)
      let f₀ : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual ω₀ : A →L[ℂ] ℂ).toLinearMap
      have hf₀_pos : ∀ a : A, 0 ≤ a → 0 ≤ f₀ a :=
        fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hω₀ ha
      have hf₀_one : f₀ 1 = 1 := TauCeti.map_one_of_mem_stateSpace hω₀
      have hf₀_norm : ∀ a : A, ‖f₀ a‖ ≤ ‖a‖ := TauCeti.norm_apply_le_of_mem_stateSpace hω₀
      have hψ1_le : ψ 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψ).mp hψ_c
      have h1_sub_ψ1 : 0 ≤ 1 - ψ 1 := sub_nonneg.mpr hψ1_le
      have hη1_le : η 1 ≤ 1 := (CompletelyPositiveMap.isContractive_iff_map_one_le_one η).mp hη_c
      have h1_sub_η1 : 0 ≤ 1 - η 1 := sub_nonneg.mpr hη1_le
      have hη_sub_nn : 0 ≤ η 1 - η (ψ 1) := by rw [← map_sub]; exact map_nonneg η h1_sub_ψ1
      have h1_sub_η1_le : 1 - η 1 ≤ 1 - η (ψ 1) := sub_le_sub_left (sub_nonneg.mp hη_sub_nn) 1
      have hη_diff_le : η 1 - η (ψ 1) ≤ 1 - η (ψ 1) := sub_le_sub_right hη1_le (η (ψ 1))
      have h1_approx : ‖1 - η (ψ 1)‖ < δ := by
        rw [norm_sub_rev]; exact happrox 1 (Finset.mem_insert_self 1 F)
      have hnorm_1_sub_η1 : ‖1 - η 1‖ < δ :=
        (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1_sub_η1_le h1_sub_η1).trans_lt h1_approx
      have hnorm_η_diff : ‖η (1 - ψ 1)‖ < δ := by
        rw [map_sub]
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hη_diff_le hη_sub_nn).trans_lt h1_approx
      let diagLin : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
        { toFun X := X i₀ i₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      have hdiag_pos : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ, 0 ≤ X → 0 ≤ diagLin X :=
        fun _ hX ↦ cstarMatrix_diag_nonneg hX i₀
      have hdiag_one : diagLin 1 = 1 := by
        change (1 : CStarMatrix (Fin k) (Fin k) ℂ) i₀ i₀ = 1; simp
      let ψ₁CP : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
        { toLinearMap := ψ.toLinearMap + (rankOneCP f₀ hf₀_pos h1_sub_ψ1).toLinearMap
          map_cstarMatrix_nonneg' m M hM := by
            rw [show M.map (ψ.toLinearMap + (rankOneCP f₀ hf₀_pos h1_sub_ψ1).toLinearMap) =
              M.map ψ + M.map (rankOneCP f₀ hf₀_pos h1_sub_ψ1) from by ext p q; rfl]
            exact add_nonneg (ψ.map_cstarMatrix_nonneg' m M hM)
              ((rankOneCP f₀ hf₀_pos h1_sub_ψ1).map_cstarMatrix_nonneg' m M hM) }
      have hψ₁_one : ψ₁CP 1 = 1 := by
        change ψ 1 + f₀ 1 • (1 - ψ 1) = 1; rw [hf₀_one, one_smul, add_sub_cancel]
      let η₁CP : CStarMatrix (Fin k) (Fin k) ℂ →CP A :=
        { toLinearMap := η.toLinearMap + (rankOneCP diagLin hdiag_pos h1_sub_η1).toLinearMap
          map_cstarMatrix_nonneg' m M hM := by
            rw [show M.map (η.toLinearMap + (rankOneCP diagLin hdiag_pos h1_sub_η1).toLinearMap) =
              M.map η + M.map (rankOneCP diagLin hdiag_pos h1_sub_η1) from by ext p q; rfl]
            exact add_nonneg (η.map_cstarMatrix_nonneg' m M hM)
              ((rankOneCP diagLin hdiag_pos h1_sub_η1).map_cstarMatrix_nonneg' m M hM) }
      have hη₁_one : η₁CP 1 = 1 := by
        change η 1 + diagLin 1 • (1 - η 1) = 1; rw [hdiag_one, one_smul, add_sub_cancel]
      let ψ₁ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ) :=
        UCPMap.ofCompletelyPositiveMap ψ₁CP hψ₁_one
      let η₁ : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A :=
        UCPMap.ofCompletelyPositiveMap η₁CP hη₁_one
      let diagUCP : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) ℂ :=
        UCPMap.ofCompletelyPositiveMap
          ⟨diagLin, fun m M hM ↦ cstarMatrix_map_positiveFunctional_nonneg diagLin hdiag_pos m M hM⟩
          hdiag_one
      refine ⟨k, ψ₁, η₁, fun a ha ↦ ?_⟩
      have hdiag_ψ₁_le : ‖diagLin (ψ₁ a)‖ ≤ ‖a‖ := (diagUCP.comp ψ₁).norm_apply_le a
      have ha_le : ‖a‖ ≤ M₀ - 1 := by
        have hle : ‖a‖ ≤ ∑ x ∈ F, ‖x‖ := Finset.single_le_sum (fun x _ ↦ norm_nonneg x) ha
        linarith
      have hdecomp : η₁ (ψ₁ a) - a =
          (η (ψ a) - a) + (f₀ a • η (1 - ψ 1) + diagLin (ψ₁ a) • (1 - η 1)) := by
        change (η (ψ a + f₀ a • (1 - ψ 1)) + diagLin (ψ₁ a) • (1 - η 1)) - a = _
        rw [map_add, map_smul]; abel
      have hb1 : ‖η (ψ a) - a‖ < δ := happrox a (Finset.mem_insert_of_mem ha)
      have hb2 : ‖f₀ a • η (1 - ψ 1)‖ ≤ ‖a‖ * δ := by
        rw [norm_smul]
        exact mul_le_mul (hf₀_norm a) hnorm_η_diff.le (norm_nonneg _) (norm_nonneg a)
      have hb3 : ‖diagLin (ψ₁ a) • (1 - η 1)‖ ≤ ‖a‖ * δ := by
        rw [norm_smul]
        exact mul_le_mul hdiag_ψ₁_le hnorm_1_sub_η1.le (norm_nonneg _) (norm_nonneg a)
      have hsum_lt : ‖η₁ (ψ₁ a) - a‖ < δ * (1 + 2 * ‖a‖) := by
        rw [hdecomp]
        calc ‖(η (ψ a) - a) + (f₀ a • η (1 - ψ 1) + diagLin (ψ₁ a) • (1 - η 1))‖
            ≤ ‖η (ψ a) - a‖ + ‖f₀ a • η (1 - ψ 1) + diagLin (ψ₁ a) • (1 - η 1)‖ := norm_add_le _ _
          _ ≤ ‖η (ψ a) - a‖ + (‖f₀ a • η (1 - ψ 1)‖ + ‖diagLin (ψ₁ a) • (1 - η 1)‖) :=
              add_le_add_right (norm_add_le _ _) _
          _ < δ + (‖a‖ * δ + ‖a‖ * δ) := add_lt_add_of_lt_of_le hb1 (add_le_add hb2 hb3)
          _ = δ * (1 + 2 * ‖a‖) := by ring
      have hcoef : 1 + 2 * ‖a‖ ≤ 4 * M₀ := by linarith
      refine hsum_lt.trans_le ?_
      calc δ * (1 + 2 * ‖a‖) ≤ δ * (4 * M₀) := mul_le_mul_of_nonneg_left hcoef hδ_pos.le
        _ ≤ (ε / (4 * M₀)) * (4 * M₀) := mul_le_mul_of_nonneg_right hδ_eps (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
      exact hasUnitalCPAP_of_subsingleton A
  · rw [isNuclearCStarAlgebra_iff]; intro F ε hε
    obtain ⟨k, ψ, η, hF⟩ := hUCP F ε hε
    exact ⟨k, ψ.toCompletelyPositiveMap, η.toCompletelyPositiveMap,
      fun a ↦ ψ.norm_apply_le a, fun X ↦ η.norm_apply_le X, fun a ha ↦ hF a ha⟩

/-- Nuclearity of unital $C^*$-algebras is preserved under unital $*$-algebra isomorphisms. -/
lemma IsNuclearCStarAlgebra.of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsNuclearCStarAlgebra A) (e : A ≃⋆ₐ[ℂ] B) : IsNuclearCStarAlgebra B :=
  e.isNuclearCStarAlgebra_iff.mp hA

/-- Nuclearity of unital $C^*$-algebras is invariant under unital $*$-algebra isomorphisms. -/
lemma isNuclearCStarAlgebra_congr {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) : IsNuclearCStarAlgebra A ↔ IsNuclearCStarAlgebra B :=
  e.isNuclearCStarAlgebra_iff

/-- `HasUnitalCPAP` is preserved under unital $*$-algebra isomorphisms. -/
lemma HasUnitalCPAP.of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasUnitalCPAP A) (e : A ≃⋆ₐ[ℂ] B) : HasUnitalCPAP B :=
  isNuclearCStarAlgebra_iff_hasUnitalCPAP.mp
    ((isNuclearCStarAlgebra_iff_hasUnitalCPAP.mpr hA).of_starAlgEquiv e)

/-- `HasUnitalCPAP` is invariant under unital $*$-algebra isomorphisms. -/
lemma hasUnitalCPAP_congr {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasUnitalCPAP A ↔ HasUnitalCPAP B :=
  ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

/-- Every subsingleton unital $C^*$-algebra is nuclear (witnessed by $k = 0$). -/
theorem isNuclearCStarAlgebra_of_subsingleton (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Subsingleton A] : IsNuclearCStarAlgebra A :=
  isNuclearCStarAlgebra_iff_hasUnitalCPAP.mpr (hasUnitalCPAP_of_subsingleton A)

/-- `PUnit` equipped with any unital $C^*$-algebra structure is nuclear. -/
theorem isNuclearCStarAlgebra_punit.{u} [CStarAlgebra PUnit.{u + 1}] [PartialOrder PUnit.{u + 1}]
    [StarOrderedRing PUnit.{u + 1}] : IsNuclearCStarAlgebra PUnit.{u + 1} :=
  isNuclearCStarAlgebra_of_subsingleton PUnit.{u + 1}

/-- Every finite-dimensional complex matrix $C^*$-algebra $M_k(\mathbb{C})$ is nuclear. -/
theorem isNuclearCStarAlgebra_cstarMatrix_complex (k : ℕ) :
    IsNuclearCStarAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) := inferInstance

/-- $\mathbb{C}$ is a nuclear unital $C^*$-algebra. -/
theorem isNuclearCStarAlgebra_complex : IsNuclearCStarAlgebra ℂ := inferInstance

/-- For every $n \in \mathbb{N}$, the matrix ultraproduct along the principal ultrafilter `pure n`
is $*$-isomorphic to $M_{n+1}(\mathbb{C})$ and hence nuclear. -/
theorem isNuclearCStarAlgebra_matrixUltraproduct_pure (n : ℕ) :
    IsNuclearCStarAlgebra (MatrixUltraproduct (pure n)) :=
  (matrixUltraproductPureEquiv n).isNuclearCStarAlgebra_iff.mpr inferInstance

end NuclearAndUnitalCPAP

/-! ### 3. Nuclearity implies WEP and QWEP -/

section NuclearImpliesWEP

universe u

/-- Every unital $C^*$-algebra satisfying `HasUnitalCPAP` has the weak expectation property (WEP).
-/
theorem HasUnitalCPAP.hasWEP {A : Type u} [CStarAlgebra A] (hA : HasUnitalCPAP A) : HasWEP A := by
  classical
  rw [hasWEP_iff]; intro B _ ι hι
  let I : Type u := Finset A × ℕ
  have hcpap : ∀ i : I, ∃ (k : ℕ) (ψ : UCPMap A (CStarMatrix (Fin k) (Fin k) ℂ))
      (η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) A),
      ∀ a ∈ i.1, ‖η (ψ a) - a‖ < ((i.2 : ℝ) + 1)⁻¹ :=
    fun i ↦ hA i.1 ((i.2 : ℝ) + 1)⁻¹ (by positivity)
  choose k ψ η happrox using hcpap
  choose Ψ hΨ using fun i : I ↦ arveson_extension_cstarMatrix ι hι (k i) (ψ i)
  let ω : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
  let Φ : I → UCPBidualMap B A := fun i ↦ UCPBidualMap.ofUCPMap ((η i).comp (Ψ i))
  refine isRelativelyWeaklyInjective_iff.mpr ⟨UCPBidualMap.ultralimit ω Φ, ?_⟩
  rw [isWeakConditionalExpectation_iff]; intro a; ext f
  refine tendsto_nhds_unique (UCPBidualMap.ultralimit_apply_eval_tendsto ω Φ (ι a) f) ?_
  rw [evalBidual_apply]
  refine (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_).mono_left (Ultrafilter.of_le _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖f‖ + 1) / ε)
  refine ⟨({a}, N), fun i hi ↦ ?_⟩
  have hval : Φ i (ι a) f = f (η i (ψ i a)) := by simp [Φ, hΨ i a]
  rw [hval, dist_eq_norm, ← map_sub]
  have h1 : ‖f (η i (ψ i a) - a)‖ ≤ ‖f‖ * ‖η i (ψ i a) - a‖ := f.le_opNorm _
  have h2 : ‖η i (ψ i a) - a‖ < ((N : ℝ) + 1)⁻¹ :=
    (happrox i a (hi.1 (Finset.mem_singleton_self a))).trans_le <|
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hi.2 1)
  have h3 : ‖f‖ * ‖η i (ψ i a) - a‖ ≤ ‖f‖ * ((N : ℝ) + 1)⁻¹ :=
    mul_le_mul_of_nonneg_left h2.le (norm_nonneg f)
  have h4 : ‖f‖ * ((N : ℝ) + 1)⁻¹ < (‖f‖ + 1) * ((N : ℝ) + 1)⁻¹ :=
    mul_lt_mul_of_pos_right (lt_add_one ‖f‖) (by positivity)
  have h5 : (‖f‖ + 1) * ((N : ℝ) + 1)⁻¹ < ε := by
    have hmul : ‖f‖ + 1 < ((N : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp (hN.trans (lt_add_one (N : ℝ)))
    rw [mul_comm] at hmul
    exact (mul_inv_lt_iff₀ (by positivity)).mpr hmul
  exact (h1.trans h3).trans_lt (h4.trans h5)

/-- **Nuclearity implies WEP**: every nuclear unital $C^*$-algebra has the weak expectation
property (WEP). -/
theorem IsNuclearCStarAlgebra.hasWEP {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsNuclearCStarAlgebra A) : HasWEP A :=
  (isNuclearCStarAlgebra_iff_hasUnitalCPAP.mp hA).hasWEP

/-- Every nuclear unital $C^*$-algebra has Kirchberg's quotient weak expectation property (QWEP). -/
theorem IsNuclearCStarAlgebra.hasQWEP {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsNuclearCStarAlgebra A) : HasQWEP A :=
  hA.hasWEP.hasQWEP

end NuclearImpliesWEP

/-! ### 4. Operator subsystems, local c.c.p. lifts, and Kirchberg's LLP -/

section LLPDefinitions

universe u

/-- A complex linear subspace $E \subseteq A$ of a unital $C^*$-algebra $A$ is an operator
subsystem if it contains $1 \in A$ and is closed under `star`. -/
def IsOperatorSubsystem {A : Type*} [CStarAlgebra A] (E : Submodule ℂ A) : Prop :=
  (1 : A) ∈ E ∧ ∀ a ∈ E, star a ∈ E

/-- Definitional unfolding of `CStarAlgebra.IsOperatorSubsystem`. -/
theorem isOperatorSubsystem_def {A : Type*} [CStarAlgebra A] (E : Submodule ℂ A) :
    IsOperatorSubsystem E = ((1 : A) ∈ E ∧ ∀ a ∈ E, star a ∈ E) := rfl

/-- Characterization of `CStarAlgebra.IsOperatorSubsystem` by membership of `1` and `star`. -/
@[simp, grind =] theorem isOperatorSubsystem_iff {A : Type*} [CStarAlgebra A] {E : Submodule ℂ A} :
    IsOperatorSubsystem E ↔ (1 : A) ∈ E ∧ ∀ a ∈ E, star a ∈ E := Iff.rfl

lemma IsOperatorSubsystem.one_mem {A : Type*} [CStarAlgebra A] {E : Submodule ℂ A}
    (hE : IsOperatorSubsystem E) : (1 : A) ∈ E := hE.1

lemma IsOperatorSubsystem.star_mem {A : Type*} [CStarAlgebra A] {E : Submodule ℂ A}
    (hE : IsOperatorSubsystem E) {a : A} (ha : a ∈ E) : star a ∈ E := hE.2 a ha

/-- The whole algebra $A$ is an operator subsystem of $A$. -/
lemma isOperatorSubsystem_top (A : Type*) [CStarAlgebra A] :
    IsOperatorSubsystem (⊤ : Submodule ℂ A) := ⟨Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩

/-- The zero subspace $\bot \subseteq \mathbb{C}$ is not an operator subsystem. -/
lemma not_isOperatorSubsystem_bot_complex : ¬ IsOperatorSubsystem (⊥ : Submodule ℂ ℂ) :=
  fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from h.one_mem)

/-- A linear map $\psi : E \to B$ on a subspace $E \subseteq A$ is a local contractive completely
positive lift of a u.c.p. map $\varphi : A \to C$ along $\pi : B \to C$ if $\pi(\psi(e)) =
\varphi(e)$, $\|\psi(e)\| \le \|e\|$, and $\psi$ preserves positivity of $k \times k$ matrices over
$E$ for all $k \in \mathbb{N}$. -/
def IsLocalCCPLift {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (π : B →⋆ₐ[ℂ] C) (φ : UCPMap A C) (E : Submodule ℂ A) (ψ : E →ₗ[ℂ] B) : Prop :=
  (∀ e : E, π (ψ e) = φ e) ∧ (∀ e : E, ‖ψ e‖ ≤ ‖(e : A)‖) ∧
    (∀ ⦃_ : PartialOrder A⦄ [StarOrderedRing A] ⦃_ : PartialOrder B⦄ [StarOrderedRing B]
      (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map Subtype.val → 0 ≤ M.map ψ)

/-- Definitional unfolding of `CStarAlgebra.IsLocalCCPLift`. -/
theorem isLocalCCPLift_def {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (π : B →⋆ₐ[ℂ] C) (φ : UCPMap A C) (E : Submodule ℂ A) (ψ : E →ₗ[ℂ] B) :
    IsLocalCCPLift π φ E ψ =
      ((∀ e : E, π (ψ e) = φ e) ∧ (∀ e : E, ‖ψ e‖ ≤ ‖(e : A)‖) ∧
        (∀ ⦃_ : PartialOrder A⦄ [StarOrderedRing A] ⦃_ : PartialOrder B⦄ [StarOrderedRing B]
          (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map Subtype.val → 0 ≤ M.map ψ)) := rfl

/-- Characterization of `CStarAlgebra.IsLocalCCPLift` by lifting, contraction, and positivity. -/
@[simp, grind =] theorem isLocalCCPLift_iff {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [CStarAlgebra C] {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} {E : Submodule ℂ A} {ψ : E →ₗ[ℂ] B} :
    IsLocalCCPLift π φ E ψ ↔
      (∀ e : E, π (ψ e) = φ e) ∧ (∀ e : E, ‖ψ e‖ ≤ ‖(e : A)‖) ∧
        (∀ ⦃_ : PartialOrder A⦄ [StarOrderedRing A] ⦃_ : PartialOrder B⦄ [StarOrderedRing B]
          (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map Subtype.val → 0 ≤ M.map ψ) :=
  Iff.rfl

lemma IsLocalCCPLift.map_lift {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} {E : Submodule ℂ A} {ψ : E →ₗ[ℂ] B}
    (h : IsLocalCCPLift π φ E ψ) (e : E) : π (ψ e) = φ e := h.1 e

lemma IsLocalCCPLift.norm_apply_le {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [CStarAlgebra C] {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} {E : Submodule ℂ A} {ψ : E →ₗ[ℂ] B}
    (h : IsLocalCCPLift π φ E ψ) (e : E) : ‖ψ e‖ ≤ ‖(e : A)‖ := h.2.1 e

lemma IsLocalCCPLift.map_cstarMatrix_nonneg {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [CStarAlgebra C] {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} {E : Submodule ℂ A} {ψ : E →ₗ[ℂ] B}
    (h : IsLocalCCPLift π φ E ψ) [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E)
    (hM : 0 ≤ M.map Subtype.val) : 0 ≤ M.map ψ := h.2.2 k M hM

/-- Restricting any global contractive completely positive lift `Ψ : CCPMap A B` of `φ` along `π`
yields a local c.c.p. lift on every subspace $E \subseteq A$. -/
lemma IsLocalCCPLift.of_ccpMap {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} (E : Submodule ℂ A) (Ψ : CCPMap A B)
    (hΨ : ∀ a : A, π (Ψ a) = φ a) :
    IsLocalCCPLift π φ E (Ψ.toContinuousLinearMap.toLinearMap.comp E.subtype) := by
  refine ⟨fun e ↦ hΨ e, fun e ↦ Ψ.norm_apply_le e, fun {_ _ _ _} k M hM ↦ ?_⟩
  rw [show M.map (Ψ.toContinuousLinearMap.toLinearMap.comp E.subtype) =
    (M.map Subtype.val).map Ψ from by ext i j; rfl]
  exact Ψ.map_cstarMatrix_nonneg k (M.map Subtype.val) hM

/-- Restricting any global unital completely positive lift `Ψ : UCPMap A B` of `φ` along `π`
yields a local c.c.p. lift on every subspace $E \subseteq A$. -/
lemma IsLocalCCPLift.of_ucpMap {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {π : B →⋆ₐ[ℂ] C} {φ : UCPMap A C} (E : Submodule ℂ A) (Ψ : UCPMap A B)
    (hΨ : ∀ a : A, π (Ψ a) = φ a) :
    IsLocalCCPLift π φ E (Ψ.toContinuousLinearMap.toLinearMap.comp E.subtype) :=
  .of_ccpMap E Ψ.toCCPMap hΨ

/-- A unital $C^*$-algebra $A$ has Kirchberg's local lifting property (LLP) if for every surjective
unital $*$-algebra homomorphism $\pi : B \to C$ (in the same universe), every unital completely
positive map $\varphi : A \to C$, and every finite-dimensional operator subsystem $E \subseteq A$,
there exists a local contractive completely positive lift $\psi : E \to B$ of $\varphi|_E$ along
$\pi$. -/
def HasLLP (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (B C : Type u) [CStarAlgebra B] [CStarAlgebra C] (π : B →⋆ₐ[ℂ] C), Function.Surjective π →
    ∀ (φ : UCPMap A C) (E : Submodule ℂ A), IsOperatorSubsystem E → FiniteDimensional ℂ E →
      ∃ ψ : E →ₗ[ℂ] B, IsLocalCCPLift π φ E ψ

/-- Definitional unfolding of `CStarAlgebra.HasLLP`. -/
theorem hasLLP_def (A : Type u) [CStarAlgebra A] :
    HasLLP A = ∀ (B C : Type u) [CStarAlgebra B] [CStarAlgebra C] (π : B →⋆ₐ[ℂ] C),
      Function.Surjective π → ∀ (φ : UCPMap A C) (E : Submodule ℂ A),
        IsOperatorSubsystem E → FiniteDimensional ℂ E →
        ∃ ψ : E →ₗ[ℂ] B, IsLocalCCPLift π φ E ψ := rfl

/-- Characterization of `CStarAlgebra.HasLLP` via local c.c.p. lifts on finite-dimensional operator
subsystems. -/
@[simp, grind =] theorem hasLLP_iff {A : Type u} [CStarAlgebra A] :
    HasLLP A ↔ ∀ (B C : Type u) [CStarAlgebra B] [CStarAlgebra C] (π : B →⋆ₐ[ℂ] C),
      Function.Surjective π → ∀ (φ : UCPMap A C) (E : Submodule ℂ A),
        IsOperatorSubsystem E → FiniteDimensional ℂ E →
        ∃ ψ : E →ₗ[ℂ] B, IsLocalCCPLift π φ E ψ := Iff.rfl

/-- Kirchberg's local lifting property (LLP) is preserved under unital $*$-algebra isomorphisms. -/
lemma HasLLP.of_starAlgEquiv {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : HasLLP A) (e : A ≃⋆ₐ[ℂ] B) : HasLLP B := by
  intro D C _ _ π hπ φ E hE hEfin
  let E' : Submodule ℂ A := E.map e.symm.toStarAlgHom.toLinearMap
  have hE' : IsOperatorSubsystem E' :=
    ⟨⟨1, hE.one_mem, map_one e.symm⟩, fun a ⟨b, hb, hba⟩ ↦
      ⟨star b, hE.star_mem hb, hba ▸ map_star e.symm b⟩⟩
  obtain ⟨ψ', hψ'_lift, hψ'_norm, hψ'_cp⟩ := hA D C π hπ
    (φ.comp (UCPMap.ofStarAlgHom e.toStarAlgHom)) E' hE'
    (Module.Finite.map E e.symm.toStarAlgHom.toLinearMap)
  let eSub : E →ₗ[ℂ] E' :=
    { toFun b := ⟨e.symm b, ⟨b, b.2, rfl⟩⟩
      map_add' _ _ := Subtype.ext (map_add e.symm _ _)
      map_smul' _ _ := Subtype.ext (map_smul e.symm _ _) }
  refine ⟨ψ'.comp eSub, fun b ↦ by simpa [eSub] using hψ'_lift (eSub b), fun b ↦ ?_,
    fun {oB sB _ _} k M hM ↦ ?_⟩
  · exact (hψ'_norm (eSub b)).trans
      (NonUnitalStarAlgHom.norm_map e.symm.toNonUnitalStarAlgHom e.symm.injective (b : B)).le
  · obtain rfl := partialOrder_eq_of_starOrderedRing (instSpectralPartialOrder B) oB
      (instSpectralStarOrderedRing B) sB
    rw [show M.map (ψ'.comp eSub) = (M.map eSub).map ψ' from by ext i j; rfl]
    refine hψ'_cp k (M.map eSub) ?_
    rw [show (M.map eSub).map Subtype.val =
      (M.map Subtype.val).map e.symm.toStarAlgHom from by ext i j; rfl]
    exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg' e.symm.toStarAlgHom k
      (M.map Subtype.val) hM

/-- Kirchberg's local lifting property (LLP) is invariant under unital $*$-algebra isomorphisms. -/
lemma hasLLP_congr {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasLLP A ↔ HasLLP B :=
  ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

/-- Every subsingleton unital $C^*$-algebra has the local lifting property (LLP). -/
theorem hasLLP_of_subsingleton (A : Type u) [CStarAlgebra A] [Subsingleton A] : HasLLP A := by
  intro B C _ _ π _ φ E _ _
  refine ⟨0, fun e ↦ by simp [Subsingleton.elim (e : A) 0], fun _ ↦ by simp,
    fun {_ _ _ _} k M _ ↦ ?_⟩
  rw [show M.map (0 : E →ₗ[ℂ] B) = 0 from by ext i j; rfl]

/-- `PUnit` equipped with any unital $C^*$-algebra structure has the local lifting property (LLP).
-/
theorem hasLLP_punit [CStarAlgebra PUnit.{u + 1}] : HasLLP PUnit.{u + 1} :=
  hasLLP_of_subsingleton PUnit.{u + 1}

end LLPDefinitions

/-! ### 5. Choi–Effros c.c.p. lifting theorem for $M_k(\mathbb{C})$ and LLP witnesses -/

section ChoiEffrosMatrixLifting

private lemma exists_sqrt_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) :
    ∃ s : A, IsSelfAdjoint s ∧ s * s = a := by
  obtain ⟨s, hs_sa, -, hs_mul⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    (.of_nonneg ha) (.nnreal_of_nonneg ha)
  exact ⟨s, hs_sa, hs_mul⟩

private lemma cstarMatrix_choi_cpLift {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C]
    (π : B →⋆ₐ[ℂ] C) (hπ : Function.Surjective π) (n : ℕ)
    (φ : UCPMap (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) C) :
    ∃ ψ₀ : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ →CP B,
      ∀ A : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ, π (ψ₀ A) = φ A := by
  let k : ℕ := n + 1
  let E : Fin k → Fin k → CStarMatrix (Fin k) (Fin k) ℂ := fun i j ↦ cstarMatrixSingle k i j (1 : ℂ)
  let U : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of E)
  let V : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun r j ↦
      if r = (0 : Fin (n + 1)) then E (0 : Fin (n + 1)) j else 0)
  have hU_eq : U = star V * V := by
    ext i j a b
    have hmul : (star V * V) i j = star (E (0 : Fin (n + 1)) i) * E (0 : Fin (n + 1)) j := by
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, V, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply]
      rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro r hr; simp [hr]
    rw [hmul]
    change E i j a b = ∑ t : Fin k, star (E (0 : Fin (n + 1)) i t a) * E (0 : Fin (n + 1)) j t b
    rw [Fintype.sum_eq_single (0 : Fin (n + 1))]
    · simp only [E, cstarMatrixSingle_apply, true_and]; split_ifs <;> simp_all
    · intro t ht; simp [E, cstarMatrixSingle_apply, ht]
  have hCMat_nonneg : 0 ≤ U.map φ :=
    hU_eq ▸ φ.map_cstarMatrix_nonneg k (star V * V) (star_mul_self_nonneg V)
  obtain ⟨S, hS_sa, hS_mul⟩ := exists_sqrt_of_nonneg hCMat_nonneg
  choose Xfun hXfun using fun (i j : Fin k) ↦ hπ (S i j)
  let X : CStarMatrix (Fin k) (Fin k) B := CStarMatrix.ofMatrix (Matrix.of Xfun)
  let P : CStarMatrix (Fin k) (Fin k) B := star X * X
  have hP_lift (i j : Fin k) : π (P i j) = φ (E i j) := by
    let πK := CStarMatrix.mapₙₐ (n := Fin k) π.toNonUnitalStarAlgHom
    have hXmap : πK X = S := by ext r t; exact hXfun r t
    have hPmap : πK P = U.map φ := by
      change πK (star X * X) = U.map φ; rw [map_mul, map_star, hXmap, hS_sa.star_eq, hS_mul]
    exact congr_fun (congr_fun hPmap i) j
  let ψ₀ : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] B :=
    { toFun A := ∑ i : Fin k, ∑ j : Fin k, A i j • P i j
      map_add' _ _ := by simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  have hψ₀_lift (A : CStarMatrix (Fin k) (Fin k) ℂ) : π (ψ₀ A) = φ A := by
    have hA : A = ∑ i : Fin k, ∑ j : Fin k, A i j • E i j := by
      conv_lhs => rw [← sum_cstarMatrixSingle k A]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ext r t; simp only [E, CStarMatrix.smul_apply, cstarMatrixSingle_apply]; split_ifs <;> simp
    conv_rhs => rw [hA]
    simp only [ψ₀, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hP_lift]
  refine ⟨⟨ψ₀, fun m M hM ↦ ?_⟩, hψ₀_lift⟩
  cases m with
  | zero => rw [show M.map ψ₀ = 0 from by ext p; exact p.elim0]
  | succ m' =>
    rw [StarOrderedRing.nonneg_iff] at hM
    change 0 ≤ CStarMatrix.mapₗ ψ₀ M
    induction hM using AddSubmonoid.closure_induction with
    | mem Y hY =>
      rcases hY with ⟨T, rfl⟩
      let W (t : Fin (m' + 1)) (u r : Fin k) : CStarMatrix (Fin (m' + 1)) (Fin (m' + 1)) B :=
        CStarMatrix.ofMatrix (Matrix.of fun a q ↦
          if a = (0 : Fin (m' + 1)) then ∑ j : Fin k, T t q u j • X r j else 0)
      have hdecomp : CStarMatrix.mapₗ ψ₀ (star T * T) =
          ∑ t : Fin (m' + 1), ∑ u : Fin k, ∑ r : Fin k, star (W t u r) * W t u r := by
        ext p q
        let evalPQ : CStarMatrix (Fin (m' + 1)) (Fin (m' + 1)) B →+ B :=
          { toFun N := N p q, map_zero' := rfl, map_add' _ _ := rfl }
        have hsum_apply (G : Fin (m' + 1) → CStarMatrix (Fin (m' + 1)) (Fin (m' + 1)) B) :
            (∑ t, G t) p q = ∑ t, G t p q := map_sum evalPQ G Finset.univ
        have hsum_apply_k (G : Fin k → CStarMatrix (Fin (m' + 1)) (Fin (m' + 1)) B) :
            (∑ r, G r) p q = ∑ r, G r p q := map_sum evalPQ G Finset.univ
        rw [hsum_apply]; simp_rw [hsum_apply_k]
        have hW_entry (t : Fin (m' + 1)) (u r : Fin k) :
            (star (W t u r) * W t u r) p q =
              ∑ i : Fin k, ∑ j : Fin k,
                (star (T t p u i) * T t q u j) • (star (X r i) * X r j) := by
          simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, W, CStarMatrix.ofMatrix_apply,
            Matrix.of_apply]
          rw [Fintype.sum_eq_single (0 : Fin (m' + 1))]
          · simp only [↓reduceIte, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
              smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
          · intro a ha; simp [ha]
        simp_rw [hW_entry]
        change ∑ i : Fin k, ∑ j : Fin k, ((star T * T) p q i j) • P i j = _
        have hT_entry (i j : Fin k) : (star T * T) p q i j =
            ∑ t : Fin (m' + 1), ∑ u : Fin k, star (T t p u i) * T t q u j := by
          let evalIJ : CStarMatrix (Fin k) (Fin k) ℂ →+ ℂ :=
            { toFun N := N i j, map_zero' := rfl, map_add' _ _ := rfl }
          rw [show (star T * T) p q = ∑ t : Fin (m' + 1), star (T t p) * T t q by
                simp [CStarMatrix.mul_apply, CStarMatrix.star_apply],
              show (∑ t : Fin (m' + 1), star (T t p) * T t q) i j =
                ∑ t : Fin (m' + 1), (star (T t p) * T t q) i j from
                  map_sum evalIJ (fun t ↦ star (T t p) * T t q) Finset.univ]
          exact Finset.sum_congr rfl fun t _ ↦ by
            simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]; rfl
        have hP_entry (i j : Fin k) : P i j = ∑ r : Fin k, star (X r i) * X r j := by
          simp [P, CStarMatrix.mul_apply, CStarMatrix.star_apply]
        simp_rw [hT_entry, hP_entry, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [hdecomp]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (W t u r)
    | zero => rw [map_zero]
    | add _ _ _ _ hX hY => rw [map_add]; exact add_nonneg hX hY

private lemma cstarMatrix_cfc_rescale {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder B] [StarOrderedRing B] (π : B →⋆ₐ[ℂ] C) {P₀ : B}
    (hP₀_nonneg : 0 ≤ P₀) (hP₀_lift : π P₀ = 1) :
    ∃ h : B, IsSelfAdjoint h ∧ π h = 1 ∧ h * P₀ * h ≤ 1 := by
  have hP₀_sa : IsSelfAdjoint P₀ := IsSelfAdjoint.of_nonneg hP₀_nonneg
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max 1 t))⁻¹
  have hf_cont : Continuous f :=
    Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) fun t ↦
      ne_of_gt <| Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
  refine ⟨cfc f P₀, by rw [IsSelfAdjoint, ← cfc_star f P₀]; simp, ?_, ?_⟩
  · have hmap : π (cfc f P₀) = cfc f (π P₀) :=
      π.map_cfc f P₀ hf_cont.continuousOn (map_continuous π) hP₀_sa
        (by rw [hP₀_lift]; exact IsSelfAdjoint.one C)
    rw [hmap, hP₀_lift, cfc_apply_one, show f 1 = 1 by simp [f], map_one]
  · have heq : cfc f P₀ * P₀ * cfc f P₀ = cfc (fun t : ℝ ↦ f t * t * f t) P₀ := by
      have h1 : cfc f P₀ * P₀ = cfc (fun t : ℝ ↦ f t * t) P₀ := by
        calc cfc f P₀ * P₀ = cfc f P₀ * cfc (fun t : ℝ ↦ t) P₀ := by rw [cfc_id' ℝ P₀ hP₀_sa]
          _ = cfc (fun t : ℝ ↦ f t * t) P₀ :=
            (cfc_mul f (fun t : ℝ ↦ t) P₀ hf_cont.continuousOn continuous_id.continuousOn).symm
      rw [h1]
      exact (cfc_mul (fun t : ℝ ↦ f t * t) f P₀
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    rw [heq]
    refine cfc_le_one (fun t : ℝ ↦ f t * t * f t) P₀ fun t _ ↦ ?_
    have hm_pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
    have hsq : f t * f t = (max 1 t)⁻¹ := by simp only [f, ← mul_inv, Real.mul_self_sqrt hm_pos.le]
    calc f t * t * f t = (f t * f t) * t := by ring
      _ = (max 1 t)⁻¹ * t := by rw [hsq]
      _ ≤ (max 1 t)⁻¹ * max 1 t :=
        mul_le_mul_of_nonneg_left (le_max_right 1 t) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'

private lemma exists_ccpLift_cstarMatrix_complex_succ {B C : Type*} [CStarAlgebra B]
    [CStarAlgebra C] (π : B →⋆ₐ[ℂ] C) (hπ : Function.Surjective π) (n : ℕ)
    (φ : UCPMap (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) C) :
    ∃ Ψ : CCPMap (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B,
      ∀ a : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ, π (Ψ a) = φ a := by
  let k : ℕ := n + 1
  let oM0 : PartialOrder (CStarMatrix (Fin k) (Fin k) ℂ) := inferInstance
  let sM0 : StarOrderedRing (CStarMatrix (Fin k) (Fin k) ℂ) := inferInstance
  obtain ⟨ψ₀, hψ₀_lift⟩ := cstarMatrix_choi_cpLift π hπ n φ
  obtain ⟨h, hh_sa, hh_lift, hhPh_le⟩ :=
    cstarMatrix_cfc_rescale π (map_nonneg ψ₀ zero_le_one) (by rw [hψ₀_lift 1, φ.map_one])
  let ψCP : CStarMatrix (Fin k) (Fin k) ℂ →CP B := (CompletelyPositiveMap.conj h).comp ψ₀
  have hψ_contr : ψCP.IsContractive :=
    (CompletelyPositiveMap.isContractive_iff_map_one_le_one ψCP).mpr
      (by simpa [ψCP, hh_sa.star_eq] using hhPh_le)
  refine ⟨⟨ψCP.toLinearMap.mkContinuous 1 fun A ↦ by
      change ‖ψCP A‖ ≤ 1 * ‖A‖; simpa using hψ_contr A, hψ_contr,
    fun {oM sM oB sB} m M hM ↦ ?_⟩, fun A ↦ ?_⟩
  · obtain rfl := partialOrder_eq_of_starOrderedRing oM0 oM sM0 sM
    obtain rfl := partialOrder_eq_of_starOrderedRing (CStarAlgebra.spectralOrder B) oB
      (CStarAlgebra.spectralOrderedRing B) sB
    exact ψCP.map_cstarMatrix_nonneg' m M hM
  · change π (star h * ψ₀ A * h) = φ A
    rw [hh_sa.star_eq, map_mul, map_mul, hh_lift, hψ₀_lift A, one_mul, mul_one]

/-- **Choi–Effros lifting theorem for $M_k(\mathbb{C})$**: for every surjective unital
$*$-homomorphism $\pi : B \to C$ between unital $C^*$-algebras and every u.c.p. map
$\varphi : M_k(\mathbb{C}) \to C$, there exists a global contractive completely positive lift
$\Psi : M_k(\mathbb{C}) \to B$ satisfying $\pi(\Psi(a)) = \varphi(a)$ for all
$a \in M_k(\mathbb{C})$. -/
theorem exists_ccpLift_cstarMatrix_complex {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (π : B →⋆ₐ[ℂ] C) (hπ : Function.Surjective π) (k : ℕ)
    (φ : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) C) :
    ∃ Ψ : CCPMap (CStarMatrix (Fin k) (Fin k) ℂ) B,
      ∀ a : CStarMatrix (Fin k) (Fin k) ℂ, π (Ψ a) = φ a := by
  cases k with
  | zero =>
    exact ⟨CCPMap.zero _ B, fun a ↦ by simp [show a = 0 from by ext i; exact i.elim0]⟩
  | succ n => exact exists_ccpLift_cstarMatrix_complex_succ π hπ n φ

/-- Every finite-dimensional complex matrix $C^*$-algebra $M_k(\mathbb{C})$ has Kirchberg's local
lifting property (LLP). -/
theorem hasLLP_cstarMatrix_complex (k : ℕ) : HasLLP (CStarMatrix (Fin k) (Fin k) ℂ) := by
  intro B C _ _ π hπ φ E _ _
  obtain ⟨Ψ, hΨ⟩ := exists_ccpLift_cstarMatrix_complex π hπ k φ
  exact ⟨Ψ.toContinuousLinearMap.toLinearMap.comp E.subtype, .of_ccpMap E Ψ hΨ⟩

/-- $\mathbb{C}$ has Kirchberg's local lifting property (LLP). -/
theorem hasLLP_complex : HasLLP ℂ :=
  (hasLLP_cstarMatrix_complex 1).of_starAlgEquiv (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm

end ChoiEffrosMatrixLifting

/-! ### 6. Kirchberg's factorization of WEP into QWEP and LLP -/

section KirchbergFactorization

universe u

private lemma isOperatorSubsystem_span_one_self_star {A : Type*} [CStarAlgebra A] (a : A) :
    IsOperatorSubsystem (Submodule.span ℂ ({(1 : A), a, star a} : Set A)) := by
  refine ⟨Submodule.subset_span (by simp), fun x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl
    · rw [star_one]; exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [star_star]; exact Submodule.subset_span (by simp)
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

private lemma exists_local_bidual_expectation {A W B : Type u} [CStarAlgebra A] [CStarAlgebra W]
    [CStarAlgebra B] [Nontrivial A] {π : W →⋆ₐ[ℂ] A} (hπ : Function.Surjective π)
    (hLLP : HasLLP A) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : W →⋆ₐ[ℂ] (H →L[ℂ] H)) (Θ : UCPBidualMap (H →L[ℂ] H) W)
    (hΘ : ∀ w : W, Θ (k w) = evalBidual W w) {ι : A →⋆ₐ[ℂ] B} (hι : Function.Injective ι)
    (E : Submodule ℂ A) (hE : IsOperatorSubsystem E) (hEfin : FiniteDimensional ℂ E) :
    ∃ Λ : UCPBidualMap B A, ∀ e : E, Λ (ι e) = evalBidual A (e : A) := by
  obtain ⟨ω₀, hω₀⟩ := TauCeti.stateSpace_nonempty (A := A)
  let f₀ : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual ω₀ : A →L[ℂ] ℂ).toLinearMap
  have hf₀_pos : ∀ a : A, 0 ≤ a → 0 ≤ f₀ a :=
    fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hω₀ ha
  have hf₀_one : f₀ 1 = 1 := TauCeti.map_one_of_mem_stateSpace hω₀
  obtain ⟨ψ, hψ⟩ := hasLLP_iff.mp hLLP W A π hπ (UCPMap.id A) E hE hEfin
  let oneE : E := ⟨1, hE.one_mem⟩
  have hψ1_nonneg : 0 ≤ ψ oneE := by
    let M₁ : CStarMatrix (Fin 1) (Fin 1) E := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ oneE)
    have hM₁ : 0 ≤ M₁.map Subtype.val := by
      rw [show M₁.map Subtype.val = (1 : CStarMatrix (Fin 1) (Fin 1) A) from by
        ext p q; fin_cases p; fin_cases q; rfl]
      exact zero_le_one
    simpa [M₁] using cstarMatrix_diag_nonneg (hψ.map_cstarMatrix_nonneg 1 M₁ hM₁) 0
  have h1_sub_ψ1 : 0 ≤ 1 - ψ oneE := sub_nonneg.mpr <|
    (CStarAlgebra.norm_le_one_iff_of_nonneg (ψ oneE) hψ1_nonneg).mp
      (by simpa [oneE] using hψ.norm_apply_le oneE)
  let ψ₁ : E →ₗ[ℂ] W := ψ + (f₀.comp E.subtype).smulRight (1 - ψ oneE)
  have hψ₁_one : ψ₁ oneE = 1 := by
    change ψ oneE + f₀ 1 • (1 - ψ oneE) = 1; rw [hf₀_one, one_smul, add_sub_cancel]
  have hψ₁_lift (e : E) : π (ψ₁ e) = (e : A) := by
    change π (ψ e + f₀ e • (1 - ψ oneE)) = (e : A)
    rw [map_add, map_smul, map_sub, map_one, hψ.map_lift e, hψ.map_lift oneE, UCPMap.id_apply,
      UCPMap.id_apply]; simp [oneE]
  have hψ₁_cp : PaperLib.Submodule.IsCompletelyPositiveOn E ψ₁ := by
    rw [PaperLib.Submodule.isCompletelyPositiveOn_iff]; intro m M hM
    rw [show M.map ψ₁ = M.map ψ + M.map ((f₀.comp E.subtype).smulRight (1 - ψ oneE)) from by
      ext p q; rfl]
    exact add_nonneg (hψ.map_cstarMatrix_nonneg m M hM)
      ((PaperLib.Submodule.isCompletelyPositiveOn_iff E _).mp
        (rankOne_isCompletelyPositiveOn E f₀ hf₀_pos h1_sub_ψ1) m M hM)
  let S : Submodule ℂ B := E.map ι.toLinearMap
  have hS : PaperLib.Submodule.IsOperatorSystem S := (PaperLib.Submodule.isOperatorSystem_iff S).mpr
    ⟨⟨1, hE.one_mem, map_one ι⟩, fun _ ⟨a, ha, hba⟩ ↦ ⟨star a, hE.star_mem ha, hba ▸ map_star ι a⟩⟩
  let eS : E ≃ₗ[ℂ] S := E.equivMapOfInjective ι.toLinearMap hι
  let φS : S →ₗ[ℂ] (H →L[ℂ] H) := k.toLinearMap.comp (ψ₁.comp eS.symm.toLinearMap)
  have hφS_cp : PaperLib.Submodule.IsCompletelyPositiveOn S φS := by
    rw [PaperLib.Submodule.isCompletelyPositiveOn_iff]; intro m M hM
    let N : CStarMatrix (Fin m) (Fin m) E := M.map eS.symm.toLinearMap
    have hinj_m : Function.Injective (CStarMatrix.mapₙₐ (n := Fin m) ι.toNonUnitalStarAlgHom) :=
      fun X Y h ↦ CStarMatrix.ext fun p q ↦ hι (CStarMatrix.ext_iff.mpr h p q)
    have hN_map : CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom (N.map E.subtype) =
        M.map S.subtype := by
      ext p q; exact congrArg Subtype.val (eS.apply_symm_apply (M p q))
    have hN_nn : 0 ≤ N.map E.subtype := by
      rwa [← NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom) hinj_m,
        map_zero, hN_map]
    rw [show M.map φS = (N.map ψ₁).map k from by ext p q; rfl]
    exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg' k m (N.map ψ₁)
      ((PaperLib.Submodule.isCompletelyPositiveOn_iff E ψ₁).mp hψ₁_cp m N hN_nn)
  obtain ⟨Φ, hΦ⟩ := PaperLib.Submodule.exists_cp_extension_hilbert S hS φS hφS_cp
  have hΦ_one : Φ 1 = 1 := by
    rw [show (1 : B) = ((eS oneE : S) : B) from (map_one ι).symm, hΦ (eS oneE)]
    change k (ψ₁ (eS.symm (eS oneE))) = 1; rw [eS.symm_apply_apply, hψ₁_one, map_one]
  let U : UCPMap B (H →L[ℂ] H) := UCPMap.ofCompletelyPositiveMap Φ hΦ_one
  refine ⟨(Θ.compUCPMap U).postcompStarAlgHom π, fun e ↦ ?_⟩
  have hU_e : U (ι e) = k (ψ₁ e) := by
    change Φ ((eS e : S) : B) = k (ψ₁ e); rw [hΦ (eS e)]
    change k (ψ₁ (eS.symm (eS e))) = k (ψ₁ e); rw [eS.symm_apply_apply]
  have hΘ_e : (Θ.compUCPMap U) (ι e) = evalBidual W (ψ₁ e) := by
    rw [UCPBidualMap.compUCPMap_apply, hU_e, hΘ (ψ₁ e)]
  rw [UCPBidualMap.postcompStarAlgHom_eq_of_eq_evalBidual π (Θ.compUCPMap U) (ι e) (ψ₁ e) hΘ_e,
    hψ₁_lift e]

/-- **Factorization of WEP into QWEP and LLP** (Kirchberg): every unital $C^*$-algebra having both
the QWEP and the LLP has the WEP. -/
theorem hasWEP_of_hasQWEP_of_hasLLP {A : Type u} [CStarAlgebra A]
    (hQWEP : HasQWEP A) (hLLP : HasLLP A) : HasWEP A := by
  by_cases hnt : Nontrivial A
  · classical
    obtain ⟨W, _, π, hW, hπ⟩ := hasQWEP_iff.mp hQWEP
    let k := unitalGelfandNaimarkRep W
    obtain ⟨Θ, hΘ⟩ := isRelativelyWeaklyInjective_iff.mp
      (hasWEP_iff.mp hW k (injective_unitalGelfandNaimarkRep W))
    rw [isWeakConditionalExpectation_iff] at hΘ
    rw [hasWEP_iff]; intro B _ ι hι
    let Idx : Type u := {E : Submodule ℂ A // IsOperatorSubsystem E ∧ FiniteDimensional ℂ E}
    have : Nonempty Idx := ⟨⟨Submodule.span ℂ ({(1 : A), 1, star 1} : Set A),
      isOperatorSubsystem_span_one_self_star 1, FiniteDimensional.span_of_finite ℂ (by simp)⟩⟩
    let _ : Preorder Idx := Preorder.lift Subtype.val
    have : IsDirected Idx (· ≤ ·) := ⟨fun E₁ E₂ ↦ by
      have := E₁.2.2; have := E₂.2.2
      have hsup_sys : IsOperatorSubsystem (E₁.1 ⊔ E₂.1) := by
        refine ⟨Submodule.mem_sup_left E₁.2.1.one_mem, fun a ha ↦ ?_⟩
        rcases Submodule.mem_sup.mp ha with ⟨x, hx, y, hy, rfl⟩
        rw [star_add]
        exact add_mem (Submodule.mem_sup_left (E₁.2.1.star_mem hx))
          (Submodule.mem_sup_right (E₂.2.1.star_mem hy))
      exact ⟨⟨E₁.1 ⊔ E₂.1, hsup_sys, inferInstance⟩,
        show E₁.1 ≤ E₁.1 ⊔ E₂.1 from le_sup_left, show E₂.1 ≤ E₁.1 ⊔ E₂.1 from le_sup_right⟩⟩
    choose Λ hΛ using fun E : Idx ↦
      exists_local_bidual_expectation hπ hLLP k Θ hΘ hι E.1 E.2.1 E.2.2
    let 𝒰 : Ultrafilter Idx := Ultrafilter.of (Filter.atTop : Filter Idx)
    refine isRelativelyWeaklyInjective_iff.mpr ⟨UCPBidualMap.ultralimit 𝒰 Λ, ?_⟩
    rw [isWeakConditionalExpectation_iff]; intro a
    let Ea : Idx := ⟨Submodule.span ℂ ({(1 : A), a, star a} : Set A),
      isOperatorSubsystem_span_one_self_star a, FiniteDimensional.span_of_finite ℂ (by simp)⟩
    have ha_mem : a ∈ Ea.1 := Submodule.subset_span (by simp)
    exact UCPBidualMap.ultralimit_apply_eq_of_eventually_eq 𝒰 Λ (ι a) (evalBidual A a) <|
      (Filter.eventually_atTop.mpr ⟨Ea, fun E hE ↦ hΛ E ⟨a, hE ha_mem⟩⟩).filter_mono
        (Ultrafilter.of_le _)
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact hasWEP_of_subsingleton A

end KirchbergFactorization

/-! ### 7. Kirchberg's Weak QWEP Conjecture and nuclear non-witnesses -/

section WeakQWEPDefinitions

universe u

/-- A unital $C^*$-algebra $A$ witnesses Kirchberg's weak QWEP conjecture if it is non-nuclear and
has both the weak expectation property (WEP) and the local lifting property (LLP). -/
def IsWeakQWEPWitness (A : Type u) [CStarAlgebra A] : Prop :=
  ¬ IsNuclearCStarAlgebra A ∧ HasWEP A ∧ HasLLP A

/-- Definitional unfolding of `CStarAlgebra.IsWeakQWEPWitness`. -/
theorem isWeakQWEPWitness_def (A : Type u) [CStarAlgebra A] :
    IsWeakQWEPWitness A = (¬ IsNuclearCStarAlgebra A ∧ HasWEP A ∧ HasLLP A) := rfl

/-- Characterization of `CStarAlgebra.IsWeakQWEPWitness` by non-nuclearity, WEP, and LLP. -/
@[simp, grind =] theorem isWeakQWEPWitness_iff {A : Type u} [CStarAlgebra A] :
    IsWeakQWEPWitness A ↔ ¬ IsNuclearCStarAlgebra A ∧ HasWEP A ∧ HasLLP A := Iff.rfl

lemma IsWeakQWEPWitness.not_isNuclear {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (h : IsWeakQWEPWitness A) : ¬ IsNuclearCStarAlgebra A :=
  fun hA ↦ h.1 ((isNuclearCStarAlgebra_congr_order _ _ _ _).mp hA)

lemma IsWeakQWEPWitness.hasWEP {A : Type u} [CStarAlgebra A]
    (h : IsWeakQWEPWitness A) : HasWEP A := h.2.1

lemma IsWeakQWEPWitness.hasLLP {A : Type u} [CStarAlgebra A]
    (h : IsWeakQWEPWitness A) : HasLLP A := h.2.2

lemma IsWeakQWEPWitness.hasQWEP {A : Type u} [CStarAlgebra A]
    (h : IsWeakQWEPWitness A) : HasQWEP A := h.2.1.hasQWEP

/-- `IsWeakQWEPWitness` is preserved under unital $*$-algebra isomorphisms. -/
lemma IsWeakQWEPWitness.of_starAlgEquiv {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : IsWeakQWEPWitness A) (e : A ≃⋆ₐ[ℂ] B) : IsWeakQWEPWitness B :=
  ⟨fun hB ↦ hA.1 (hB.of_starAlgEquiv e.symm), hA.2.1.of_starAlgEquiv e, hA.2.2.of_starAlgEquiv e⟩

/-- `IsWeakQWEPWitness` is invariant under unital $*$-algebra isomorphisms. -/
lemma isWeakQWEPWitness_congr {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsWeakQWEPWitness A ↔ IsWeakQWEPWitness B :=
  ⟨fun h ↦ h.of_starAlgEquiv e, fun h ↦ h.of_starAlgEquiv e.symm⟩

/-- **Kirchberg's Weak QWEP Conjecture**: there exists a non-nuclear unital $C^*$-algebra having
both the weak expectation property (WEP) and the local lifting property (LLP). -/
def WeakQWEPConjecture : Prop := ∃ (A : Type u) (_ : CStarAlgebra A), IsWeakQWEPWitness A

/-- Definitional unfolding of `CStarAlgebra.WeakQWEPConjecture`. -/
theorem weakQWEPConjecture_def :
    WeakQWEPConjecture.{u} = ∃ (A : Type u) (_ : CStarAlgebra A), IsWeakQWEPWitness A := rfl

/-- Characterization of `CStarAlgebra.WeakQWEPConjecture`. -/
@[simp, grind =] theorem weakQWEPConjecture_iff :
    WeakQWEPConjecture.{u} ↔ ∃ (A : Type u) (_ : CStarAlgebra A), IsWeakQWEPWitness A := Iff.rfl

lemma IsWeakQWEPWitness.weakQWEPConjecture {A : Type u} [CStarAlgebra A]
    (h : IsWeakQWEPWitness A) : WeakQWEPConjecture.{u} := ⟨A, inferInstance, h⟩

/-- No nuclear unital $C^*$-algebra witnesses Kirchberg's weak QWEP conjecture. -/
theorem not_isWeakQWEPWitness_of_isNuclear {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsNuclearCStarAlgebra A) : ¬ IsWeakQWEPWitness A :=
  fun h ↦ h.not_isNuclear hA

/-- No subsingleton unital $C^*$-algebra witnesses the weak QWEP conjecture. -/
lemma not_isWeakQWEPWitness_of_subsingleton (A : Type u) [CStarAlgebra A] [Subsingleton A] :
    ¬ IsWeakQWEPWitness A :=
  not_isWeakQWEPWitness_of_isNuclear (isNuclearCStarAlgebra_of_subsingleton A)

/-- $\mathbb{C}$ is not a witness to the weak QWEP conjecture. -/
lemma not_isWeakQWEPWitness_complex : ¬ IsWeakQWEPWitness ℂ :=
  not_isWeakQWEPWitness_of_isNuclear isNuclearCStarAlgebra_complex

/-- No finite-dimensional complex matrix algebra $M_k(\mathbb{C})$ witnesses the weak QWEP
conjecture. -/
lemma not_isWeakQWEPWitness_cstarMatrix_complex (k : ℕ) :
    ¬ IsWeakQWEPWitness (CStarMatrix (Fin k) (Fin k) ℂ) :=
  not_isWeakQWEPWitness_of_isNuclear (isNuclearCStarAlgebra_cstarMatrix_complex k)

/-- No principal-ultrafilter matrix ultraproduct witnesses the weak QWEP conjecture. -/
theorem not_isWeakQWEPWitness_matrixUltraproduct_pure (n : ℕ) :
    ¬ IsWeakQWEPWitness (MatrixUltraproduct (pure n)) :=
  not_isWeakQWEPWitness_of_isNuclear (isNuclearCStarAlgebra_matrixUltraproduct_pure n)

end WeakQWEPDefinitions

end CStarAlgebra
