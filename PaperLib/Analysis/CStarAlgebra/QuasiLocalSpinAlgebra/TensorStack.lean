module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Locality

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Disjoint Sum Embeddings, Product Automorphisms, Stacked Chains, and Transpose

This module constructs disjoint-sum $*$-embeddings (`CStarAlgebra.sumInlEmbed`,
`CStarAlgebra.sumInrEmbed`), proves mutual commutativity and product factorization of the canonical
tracial state (`CStarAlgebra.tracialState_sumInlEmbed_mul_sumInrEmbed`), constructs product
$*$-automorphisms `CStarAlgebra.sumAut`, identifies disjoint sums with stacked spin chains
(`CStarAlgebra.stackDim`, `CStarAlgebra.sumStackEquiv`), develops the entrywise transpose involution
`CStarAlgebra.quasiLocalTranspose`, and records an explicit qubit-chain witness
`CStarAlgebra.nonVacuity_spinShiftEquiv_noncomm_radius_zero`.

## Main declarations

- `CStarAlgebra.sumInlEmbed`, `CStarAlgebra.sumInrEmbed`,
  `CStarAlgebra.commute_sumInlEmbed_sumInrEmbed`,
  `CStarAlgebra.tracialState_sumInlEmbed_mul_sumInrEmbed`: disjoint-sum embeddings and trace
  factorization.
- `CStarAlgebra.sumAut`, `CStarAlgebra.stackDim`, `CStarAlgebra.sumStackEquiv`: product
  automorphisms and stacked spin chains.
- `CStarAlgebra.quasiLocalTranspose`: isometric positive anti-multiplicative transpose involution.
- `CStarAlgebra.nonVacuity_spinShiftEquiv_noncomm_radius_zero`: explicit qubit-chain witness.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped ComplexOrder CStarModule Matrix TensorProduct WithCStarModule

namespace CStarAlgebra

/-! ### 1. Disjoint Sum Embeddings, Product Automorphisms & Stacked Chains -/

section DisjointSumAndStack

/-- Canonical left $*$-embedding into the disjoint-sum spin algebra
`QuasiLocalSiteAlgebra (Sum.elim d₁ d₂)`. -/
noncomputable def sumInlEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    QuasiLocalSiteAlgebra d₁ →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  siteEmbedOfInjective Sum.inl Sum.inl_injective (Sum.elim d₁ d₂)

/-- Action of `CStarAlgebra.sumInlEmbed` on single-site embeddings. -/
@[simp]
theorem sumInlEmbed_siteEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (i : Γ₁)
    (a : LocalSpinMat d₁ i) :
    sumInlEmbed d₁ d₂ (siteEmbed d₁ i a) = siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a :=
  siteEmbedOfInjective_siteEmbed Sum.inl Sum.inl_injective (Sum.elim d₁ d₂) i a

/-- Defining formula for `CStarAlgebra.sumInlEmbed`. -/
theorem sumInlEmbed_def {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    sumInlEmbed d₁ d₂ = siteEmbedOfInjective Sum.inl Sum.inl_injective (Sum.elim d₁ d₂) :=
  starAlgHom_ext_siteEmbed fun i a ↦
    (sumInlEmbed_siteEmbed d₁ d₂ i a).trans
      (siteEmbedOfInjective_siteEmbed Sum.inl Sum.inl_injective (Sum.elim d₁ d₂) i a).symm

/-- `CStarAlgebra.sumInlEmbed` is an isometry. -/
theorem sumInlEmbed_isometry {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    Isometry (sumInlEmbed d₁ d₂) := siteEmbedOfInjective_isometry Sum.inl Sum.inl_injective _

/-- `CStarAlgebra.sumInlEmbed` is injective. -/
theorem sumInlEmbed_injective {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    Function.Injective (sumInlEmbed d₁ d₂) := (sumInlEmbed_isometry d₁ d₂).injective

/-- Image of `localSubalgebra d₁ X` under `CStarAlgebra.sumInlEmbed`. -/
theorem sumInlEmbed_localSubalgebra {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (X : Set Γ₁) :
    (localSubalgebra d₁ X).map (sumInlEmbed d₁ d₂) =
      localSubalgebra (Sum.elim d₁ d₂) (Sum.inl '' X) :=
  siteEmbedOfInjective_localSubalgebra Sum.inl Sum.inl_injective (Sum.elim d₁ d₂) X

/-- Canonical right $*$-embedding into the disjoint-sum spin algebra
`QuasiLocalSiteAlgebra (Sum.elim d₁ d₂)`. -/
noncomputable def sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    QuasiLocalSiteAlgebra d₂ →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  siteEmbedOfInjective Sum.inr Sum.inr_injective (Sum.elim d₁ d₂)

/-- Action of `CStarAlgebra.sumInrEmbed` on single-site embeddings. -/
@[simp]
theorem sumInrEmbed_siteEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (j : Γ₂)
    (b : LocalSpinMat d₂ j) :
    sumInrEmbed d₁ d₂ (siteEmbed d₂ j b) = siteEmbed (Sum.elim d₁ d₂) (Sum.inr j) b :=
  siteEmbedOfInjective_siteEmbed Sum.inr Sum.inr_injective (Sum.elim d₁ d₂) j b

/-- Defining formula for `CStarAlgebra.sumInrEmbed`. -/
theorem sumInrEmbed_def {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    sumInrEmbed d₁ d₂ = siteEmbedOfInjective Sum.inr Sum.inr_injective (Sum.elim d₁ d₂) :=
  starAlgHom_ext_siteEmbed fun j b ↦
    (sumInrEmbed_siteEmbed d₁ d₂ j b).trans
      (siteEmbedOfInjective_siteEmbed Sum.inr Sum.inr_injective (Sum.elim d₁ d₂) j b).symm

/-- `CStarAlgebra.sumInrEmbed` is an isometry. -/
theorem sumInrEmbed_isometry {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    Isometry (sumInrEmbed d₁ d₂) := siteEmbedOfInjective_isometry Sum.inr Sum.inr_injective _

/-- `CStarAlgebra.sumInrEmbed` is injective. -/
theorem sumInrEmbed_injective {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) :
    Function.Injective (sumInrEmbed d₁ d₂) := (sumInrEmbed_isometry d₁ d₂).injective

/-- Image of `localSubalgebra d₂ Y` under `CStarAlgebra.sumInrEmbed`. -/
theorem sumInrEmbed_localSubalgebra {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (Y : Set Γ₂) :
    (localSubalgebra d₂ Y).map (sumInrEmbed d₁ d₂) =
      localSubalgebra (Sum.elim d₁ d₂) (Sum.inr '' Y) :=
  siteEmbedOfInjective_localSubalgebra Sum.inr Sum.inr_injective (Sum.elim d₁ d₂) Y

/-- Images of `sumInlEmbed` and `sumInrEmbed` commute pairwise. -/
theorem commute_sumInlEmbed_sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (x : QuasiLocalSiteAlgebra d₁) (y : QuasiLocalSiteAlgebra d₂) :
    Commute (sumInlEmbed d₁ d₂ x) (sumInrEmbed d₁ d₂ y) := by
  have hdisj : Disjoint (Sum.inl '' (Set.univ : Set Γ₁)) (Sum.inr '' (Set.univ : Set Γ₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  refine commute_localSubalgebra_of_disjoint (Sum.elim d₁ d₂) hdisj ?_ ?_
  · rw [← sumInlEmbed_localSubalgebra, localSubalgebra_univ]; exact ⟨x, StarSubalgebra.mem_top, rfl⟩
  · rw [← sumInrEmbed_localSubalgebra, localSubalgebra_univ]; exact ⟨y, StarSubalgebra.mem_top, rfl⟩

private lemma tracialState_sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (y : QuasiLocalSiteAlgebra d₂) :
    tracialState (Sum.elim d₁ d₂) (sumInrEmbed d₁ d₂ y) = tracialState d₂ y := by
  let φ : QuasiLocalSiteAlgebra d₂ →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ ((tracialState (Sum.elim d₁ d₂)).toLinearMap.comp
      (sumInrEmbed d₁ d₂).toAlgHom.toLinearMap) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      change 0 ≤ tracialState (Sum.elim d₁ d₂) (sumInrEmbed d₁ d₂ (star b * b))
      rw [map_mul (sumInrEmbed d₁ d₂), map_star (sumInrEmbed d₁ d₂)]
      exact map_nonneg (tracialState (Sum.elim d₁ d₂)) (star_mul_self_nonneg _)
  have hφ : φ.IsTracialState :=
    ⟨by change tracialState (Sum.elim d₁ d₂) (sumInrEmbed d₁ d₂ 1) = 1
        rw [map_one, (tracialState_isTracialState (Sum.elim d₁ d₂)).1],
     fun a b ↦ by
       change tracialState (Sum.elim d₁ d₂) (sumInrEmbed d₁ d₂ (a * b)) =
         tracialState (Sum.elim d₁ d₂) (sumInrEmbed d₁ d₂ (b * a))
       rw [map_mul (sumInrEmbed d₁ d₂), map_mul (sumInrEmbed d₁ d₂)]
       exact (tracialState_isTracialState (Sum.elim d₁ d₂)).2 _ _⟩
  exact DFunLike.congr_fun (tracialState_unique d₂ hφ) y

private lemma tracialState_sumInlEmbed_mul_sumInrEmbed_nonneg {Γ₁ Γ₂ : Type*}
    (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+) (x : QuasiLocalSiteAlgebra d₁)
    {y : QuasiLocalSiteAlgebra d₂} (hy : 0 ≤ y) :
    tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ y) =
      tracialState d₁ x * tracialState d₂ y := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
  by_cases h0 : tracialState d₂ (star b * b) = 0
  · have hb0 : b = 0 := tracialState_isFaithful d₂ b h0
    subst hb0; simp
  · have hinv : 0 ≤ (tracialState d₂ (star b * b))⁻¹ :=
      inv_nonneg.mpr (map_nonneg (tracialState d₂) (star_mul_self_nonneg b))
    let L : QuasiLocalSiteAlgebra d₁ →ₗ[ℂ] ℂ :=
      { toFun := fun a ↦ (tracialState d₂ (star b * b))⁻¹ *
          tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ a * sumInrEmbed d₁ d₂ (star b * b))
        map_add' := fun a₁ a₂ ↦ by rw [map_add, add_mul, map_add, mul_add]
        map_smul' := fun c a ↦ by
          simp only [map_smul, smul_mul_assoc, smul_eq_mul, RingHom.id_apply]; ring }
    let φ : QuasiLocalSiteAlgebra d₁ →ₚ[ℂ] ℂ :=
      PositiveLinearMap.mk₀ L fun a ha ↦ by
        obtain ⟨u, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
        have hprod : sumInlEmbed d₁ d₂ (star u * u) * sumInrEmbed d₁ d₂ (star b * b) =
            star (sumInlEmbed d₁ d₂ u * sumInrEmbed d₁ d₂ b) *
              (sumInlEmbed d₁ d₂ u * sumInrEmbed d₁ d₂ b) := by
          have hc1 : Commute (star (sumInlEmbed d₁ d₂ u)) (star (sumInrEmbed d₁ d₂ b)) := by
            rw [← map_star, ← map_star]; exact commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _
          have hc2 : Commute (sumInlEmbed d₁ d₂ u) (star (sumInrEmbed d₁ d₂ b)) := by
            rw [← map_star]; exact commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _
          rw [map_mul (sumInlEmbed d₁ d₂), map_mul (sumInrEmbed d₁ d₂), map_star, map_star,
            star_mul, mul_assoc, ← mul_assoc (sumInlEmbed d₁ d₂ u), hc2.eq, mul_assoc, ← mul_assoc,
            hc1.eq, mul_assoc]
        change 0 ≤ (tracialState d₂ (star b * b))⁻¹ * tracialState (Sum.elim d₁ d₂) _
        rw [hprod]
        exact mul_nonneg hinv (map_nonneg (tracialState (Sum.elim d₁ d₂)) (star_mul_self_nonneg _))
    have hφ : φ.IsTracialState :=
      ⟨by change (tracialState d₂ (star b * b))⁻¹ *
            tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ 1 * sumInrEmbed d₁ d₂ (star b * b)) = 1
          rw [map_one, one_mul, tracialState_sumInrEmbed, inv_mul_cancel₀ h0],
       fun a₁ a₂ ↦ by
         change (tracialState d₂ (star b * b))⁻¹ * tracialState (Sum.elim d₁ d₂)
             (sumInlEmbed d₁ d₂ (a₁ * a₂) * sumInrEmbed d₁ d₂ (star b * b)) = _
         congr 1
         rw [map_mul (sumInlEmbed d₁ d₂), map_mul (sumInlEmbed d₁ d₂), mul_assoc,
           (tracialState_isTracialState (Sum.elim d₁ d₂)).2, mul_assoc,
           (commute_sumInlEmbed_sumInrEmbed d₁ d₂ a₁ (star b * b)).symm.eq, ← mul_assoc]⟩
    have heq : (tracialState d₂ (star b * b))⁻¹ *
        tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ (star b * b)) =
        tracialState d₁ x := DFunLike.congr_fun (tracialState_unique d₁ hφ) x
    rw [← heq, mul_comm (tracialState d₂ (star b * b))⁻¹, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-- Product factorization of `CStarAlgebra.tracialState` on the disjoint-sum spin algebra. -/
theorem tracialState_sumInlEmbed_mul_sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (x : QuasiLocalSiteAlgebra d₁) (y : QuasiLocalSiteAlgebra d₂) :
    tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ y) =
      tracialState d₁ x * tracialState d₂ y := by
  have hp1 : star (1 + y) * (1 + y) - star (1 - y) * (1 - y) =
      (2 : ℂ) • y + (2 : ℂ) • star y := by
    simp only [star_add, star_sub, star_one, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    rw [two_smul, two_smul]; abel
  have hp2 : star (1 + Complex.I • y) * (1 + Complex.I • y) -
      star (1 - Complex.I • y) * (1 - Complex.I • y) =
      (2 * Complex.I) • y - (2 * Complex.I) • star y := by
    have ha : star (1 + Complex.I • y) * (1 + Complex.I • y) =
        1 + Complex.I • y - Complex.I • star y + star y * y := by
      simp only [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
        add_mul, mul_add, one_mul, mul_one, mul_smul_comm, neg_mul]
      rw [smul_add, smul_neg, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      abel
    have hb : star (1 - Complex.I • y) * (1 - Complex.I • y) =
        1 - Complex.I • y + Complex.I • star y + star y * y := by
      simp only [star_sub, star_one, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
        sub_neg_eq_add, add_mul, mul_sub, one_mul, mul_one, mul_smul_comm]
      rw [smul_add, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [ha, hb, show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul, add_smul]
    abel
  have hpol : (4 : ℂ) • y =
      (star (1 + y) * (1 + y) - star (1 - y) * (1 - y)) -
        Complex.I • (star (1 + Complex.I • y) * (1 + Complex.I • y) -
          star (1 - Complex.I • y) * (1 - Complex.I • y)) := by
    rw [hp1, hp2, smul_sub, smul_smul, smul_smul,
      show Complex.I * (2 * Complex.I) = -2 by linear_combination 2 * Complex.I_mul_I]
    simp only [neg_smul, sub_neg_eq_add]
    rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]; abel
  have hterm (w : QuasiLocalSiteAlgebra d₂) :
      tracialState (Sum.elim d₁ d₂)
          (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ (star w * w)) =
        tracialState d₁ x * tracialState d₂ (star w * w) :=
    tracialState_sumInlEmbed_mul_sumInrEmbed_nonneg d₁ d₂ x (star_mul_self_nonneg w)
  have h4 : (4 : ℂ) * tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ y) =
      (4 : ℂ) * (tracialState d₁ x * tracialState d₂ y) := by
    let F : QuasiLocalSiteAlgebra d₂ → ℂ := fun z ↦
      tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ z)
    have hF_sub (u v : QuasiLocalSiteAlgebra d₂) : F (u - v) = F u - F v := by
      simp only [F, map_sub, mul_sub]
    have hF_smul (c : ℂ) (u : QuasiLocalSiteAlgebra d₂) : F (c • u) = c * F u := by
      simp only [F, map_smul, mul_smul_comm, smul_eq_mul]
    calc
      (4 : ℂ) * tracialState (Sum.elim d₁ d₂) (sumInlEmbed d₁ d₂ x * sumInrEmbed d₁ d₂ y)
          = F ((4 : ℂ) • y) := by
            simp only [F, map_smul, mul_smul_comm, smul_eq_mul]
      _ = tracialState d₁ x * tracialState d₂ ((4 : ℂ) • y) := by
            rw [hpol, hF_sub, hF_sub, hF_smul, hF_sub]
            dsimp only [F]
            rw [hterm (1 + y), hterm (1 - y), hterm (1 + Complex.I • y), hterm (1 - Complex.I • y)]
            simp only [map_sub, map_smul, mul_sub, mul_smul_comm, smul_eq_mul]
            ring
      _ = (4 : ℂ) * (tracialState d₁ x * tracialState d₂ y) := by rw [map_smul, smul_eq_mul]; ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

private noncomputable def sumAutGen {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    ∀ p : Γ₁ ⊕ Γ₂, LocalSpinMat (Sum.elim d₁ d₂) p →⋆ₐ[ℂ]
      QuasiLocalSiteAlgebra (Sum.elim d₁ d₂)
  | Sum.inl i => (sumInlEmbed d₁ d₂).comp (α.toStarAlgHom.comp (siteEmbed d₁ i))
  | Sum.inr j => (sumInrEmbed d₁ d₂).comp (β.toStarAlgHom.comp (siteEmbed d₂ j))

private lemma sumAutGen_comm {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    {p q : Γ₁ ⊕ Γ₂} (hpq : p ≠ q)
    (a : LocalSpinMat (Sum.elim d₁ d₂) p) (b : LocalSpinMat (Sum.elim d₁ d₂) q) :
    Commute (sumAutGen d₁ d₂ α β p a) (sumAutGen d₁ d₂ α β q b) := by
  cases p with
  | inl i₁ =>
    cases q with
    | inl i₂ =>
      exact ((commute_siteEmbed d₁ (fun h ↦ hpq (congrArg Sum.inl h)) a b).map α).map
        (sumInlEmbed d₁ d₂)
    | inr j₂ => exact commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _
  | inr j₁ =>
    cases q with
    | inl i₂ => exact (commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _).symm
    | inr j₂ =>
      exact ((commute_siteEmbed d₂ (fun h ↦ hpq (congrArg Sum.inr h)) a b).map β).map
        (sumInrEmbed d₁ d₂)

private noncomputable def sumAutHom {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  liftQuasiLocalSites (Sum.elim d₁ d₂) (sumAutGen d₁ d₂ α β) (sumAutGen_comm d₁ d₂ α β)

private lemma sumAutHom_sumInlEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    sumAutHom d₁ d₂ α β (sumInlEmbed d₁ d₂ x) = sumInlEmbed d₁ d₂ (α x) :=
  DFunLike.congr_fun
    (starAlgHom_ext_siteEmbed (f := (sumAutHom d₁ d₂ α β).comp (sumInlEmbed d₁ d₂))
      (g := (sumInlEmbed d₁ d₂).comp α.toStarAlgHom) fun i a ↦ by
        change sumAutHom d₁ d₂ α β (sumInlEmbed d₁ d₂ (siteEmbed d₁ i a)) = _
        rw [sumInlEmbed_siteEmbed]; dsimp only [sumAutHom]
        exact liftQuasiLocalSites_siteEmbed (Sum.elim d₁ d₂)
          (sumAutGen d₁ d₂ α β) (sumAutGen_comm d₁ d₂ α β) (Sum.inl i) a) x

private lemma sumAutHom_sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (y : QuasiLocalSiteAlgebra d₂) :
    sumAutHom d₁ d₂ α β (sumInrEmbed d₁ d₂ y) = sumInrEmbed d₁ d₂ (β y) :=
  DFunLike.congr_fun
    (starAlgHom_ext_siteEmbed (f := (sumAutHom d₁ d₂ α β).comp (sumInrEmbed d₁ d₂))
      (g := (sumInrEmbed d₁ d₂).comp β.toStarAlgHom) fun j b ↦ by
        change sumAutHom d₁ d₂ α β (sumInrEmbed d₁ d₂ (siteEmbed d₂ j b)) = _
        rw [sumInrEmbed_siteEmbed]; dsimp only [sumAutHom]
        exact liftQuasiLocalSites_siteEmbed (Sum.elim d₁ d₂)
          (sumAutGen d₁ d₂ α β) (sumAutGen_comm d₁ d₂ α β) (Sum.inr j) b) y

private lemma sumAutHom_cancel {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α₁ α₂ : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β₁ β₂ : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (hα : ∀ x, α₁ (α₂ x) = x) (hβ : ∀ y, β₁ (β₂ y) = y) :
    (sumAutHom d₁ d₂ α₁ β₁).comp (sumAutHom d₁ d₂ α₂ β₂) = StarAlgHom.id ℂ _ :=
  starAlgHom_ext_siteEmbed fun p a ↦ by
    cases p with
    | inl i =>
      change sumAutHom d₁ d₂ α₁ β₁ (sumAutHom d₁ d₂ α₂ β₂
        (siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a)) = siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a
      rw [← sumInlEmbed_siteEmbed d₁ d₂ i a, sumAutHom_sumInlEmbed, sumAutHom_sumInlEmbed, hα]
    | inr j =>
      change sumAutHom d₁ d₂ α₁ β₁ (sumAutHom d₁ d₂ α₂ β₂
        (siteEmbed (Sum.elim d₁ d₂) (Sum.inr j) a)) = siteEmbed (Sum.elim d₁ d₂) (Sum.inr j) a
      rw [← sumInrEmbed_siteEmbed d₁ d₂ j a, sumAutHom_sumInrEmbed, sumAutHom_sumInrEmbed, hβ]

/-- Product $*$-automorphism $\alpha \otimes \beta$ on `QuasiLocalSiteAlgebra (Sum.elim d₁ d₂)`
intertwining `sumInlEmbed` with `α` and `sumInrEmbed` with `β`. -/
noncomputable def sumAut {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  StarAlgEquiv.ofStarAlgHom (sumAutHom d₁ d₂ α β) (sumAutHom d₁ d₂ α.symm β.symm)
    (sumAutHom_cancel d₁ d₂ α.symm α β.symm β
      (StarAlgEquiv.symm_apply_apply α) (StarAlgEquiv.symm_apply_apply β))
    (sumAutHom_cancel d₁ d₂ α α.symm β β.symm
      (StarAlgEquiv.apply_symm_apply α) (StarAlgEquiv.apply_symm_apply β))

/-- Defining formula for `CStarAlgebra.sumAut` on the underlying $*$-homomorphism. -/
theorem sumAut_def {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (sumAut d₁ d₂ α β).toStarAlgHom =
      liftQuasiLocalSites (Sum.elim d₁ d₂)
        (fun p ↦ match p with
          | Sum.inl i => (sumInlEmbed d₁ d₂).comp (α.toStarAlgHom.comp (siteEmbed d₁ i))
          | Sum.inr j => (sumInrEmbed d₁ d₂).comp (β.toStarAlgHom.comp (siteEmbed d₂ j)))
        (fun {p q} hpq a b ↦ by
          cases p with
          | inl i₁ =>
            cases q with
            | inl i₂ =>
              exact ((commute_siteEmbed d₁ (fun h ↦ hpq (congrArg Sum.inl h)) a b).map α).map
                (sumInlEmbed d₁ d₂)
            | inr j₂ => exact commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _
          | inr j₁ =>
            cases q with
            | inl i₂ => exact (commute_sumInlEmbed_sumInrEmbed d₁ d₂ _ _).symm
            | inr j₂ =>
              exact ((commute_siteEmbed d₂ (fun h ↦ hpq (congrArg Sum.inr h)) a b).map β).map
                (sumInrEmbed d₁ d₂)) := by
  refine starAlgHom_ext_siteEmbed fun p a ↦ ?_
  rw [liftQuasiLocalSites_siteEmbed (Sum.elim d₁ d₂)]
  cases p with
  | inl i =>
    change sumAutHom d₁ d₂ α β (siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a) =
      sumInlEmbed d₁ d₂ (α (siteEmbed d₁ i a))
    rw [← sumInlEmbed_siteEmbed d₁ d₂ i a, sumAutHom_sumInlEmbed]
  | inr j =>
    change sumAutHom d₁ d₂ α β (siteEmbed (Sum.elim d₁ d₂) (Sum.inr j) a) =
      sumInrEmbed d₁ d₂ (β (siteEmbed d₂ j a))
    rw [← sumInrEmbed_siteEmbed d₁ d₂ j a, sumAutHom_sumInrEmbed]

/-- `CStarAlgebra.sumAut` intertwines `sumInlEmbed` with `α`. -/
@[simp]
theorem sumAut_sumInlEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (x : QuasiLocalSiteAlgebra d₁) :
    sumAut d₁ d₂ α β (sumInlEmbed d₁ d₂ x) = sumInlEmbed d₁ d₂ (α x) :=
  sumAutHom_sumInlEmbed d₁ d₂ α β x

/-- `CStarAlgebra.sumAut` intertwines `sumInrEmbed` with `β`. -/
@[simp]
theorem sumAut_sumInrEmbed {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂)
    (y : QuasiLocalSiteAlgebra d₂) :
    sumAut d₁ d₂ α β (sumInrEmbed d₁ d₂ y) = sumInrEmbed d₁ d₂ (β y) :=
  sumAutHom_sumInrEmbed d₁ d₂ α β y

/-- Inverse of `CStarAlgebra.sumAut`. -/
@[simp]
theorem sumAut_symm {Γ₁ Γ₂ : Type*} (d₁ : Γ₁ → ℕ+) (d₂ : Γ₂ → ℕ+)
    (α : QuasiLocalSiteAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₁)
    (β : QuasiLocalSiteAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d₂) :
    (sumAut d₁ d₂ α β).symm = sumAut d₁ d₂ α.symm β.symm := by
  ext x
  apply (sumAut d₁ d₂ α β).injective
  change (sumAut d₁ d₂ α β) ((sumAut d₁ d₂ α β).symm x) =
    (sumAut d₁ d₂ α β) ((sumAut d₁ d₂ α.symm β.symm) x)
  rw [StarAlgEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun
    (sumAutHom_cancel d₁ d₂ α α.symm β β.symm
      (StarAlgEquiv.apply_symm_apply α) (StarAlgEquiv.apply_symm_apply β)) x).symm

/-- On-site stacked dimension `d₁ i * d₂ i` on a shared lattice `Γ`. -/
def stackDim {Γ : Type*} (d₁ d₂ : Γ → ℕ+) (i : Γ) : ℕ+ :=
  d₁ i * d₂ i

/-- Defining formula for `CStarAlgebra.stackDim`. -/
theorem stackDim_def {Γ : Type*} (d₁ d₂ : Γ → ℕ+) :
    stackDim d₁ d₂ = fun i ↦ d₁ i * d₂ i := (rfl)

/-- Evaluation of `CStarAlgebra.stackDim`. -/
@[simp]
theorem stackDim_apply {Γ : Type*} (d₁ d₂ : Γ → ℕ+) (i : Γ) :
    stackDim d₁ d₂ i = d₁ i * d₂ i := (rfl)

@[reducible]
private noncomputable def stackPairFinset {Γ : Type*} [DecidableEq Γ] (i : Γ) :
    Finset (Γ ⊕ Γ) :=
  {Sum.inl i, Sum.inr i}

private noncomputable def stackConfigEquiv {Γ : Type*} [DecidableEq Γ]
    (d₁ d₂ : Γ → ℕ+) (i : Γ) :
    Fin (stackDim d₁ d₂ i) ≃ SpinConfig (Sum.elim d₁ d₂) (stackPairFinset i) :=
  ((finCongr (congrArg PNat.val (stackDim_apply d₁ d₂ i))).trans finProdFinEquiv.symm).trans
    { toFun := fun p k ↦
        match k with
        | ⟨Sum.inl j, hj⟩ =>
          Fin.cast (congrArg (fun x ↦ (d₁ x : ℕ)) (by
            simp only [stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with h | h
            · exact (Sum.inl.inj h).symm
            · exact absurd h Sum.inl_ne_inr)) p.1
        | ⟨Sum.inr j, hj⟩ =>
          Fin.cast (congrArg (fun x ↦ (d₂ x : ℕ)) (by
            simp only [stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with h | h
            · exact absurd h Sum.inr_ne_inl
            · exact (Sum.inr.inj h).symm)) p.2
      invFun := fun σ ↦
        (σ ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
         σ ⟨Sum.inr i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      right_inv := fun σ ↦ funext fun ⟨k, hk⟩ ↦ by
        simp only [stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Fin.ext rfl }

private noncomputable def sumStackFwdGen {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+) :
    ∀ p : Γ ⊕ Γ, LocalSpinMat (Sum.elim d₁ d₂) p →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (stackDim d₁ d₂)
  | Sum.inl i => (siteEmbed (stackDim d₁ d₂) i).comp
      ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm.toStarAlgHom.comp
        (singleToFinsetMat (Sum.elim d₁ d₂) (Finset.mem_insert_self _ _)))
  | Sum.inr i => (siteEmbed (stackDim d₁ d₂) i).comp
      ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm.toStarAlgHom.comp
        (singleToFinsetMat (Sum.elim d₁ d₂)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

private lemma sumStackFwdGen_comm {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    {p q : Γ ⊕ Γ} (hpq : p ≠ q)
    (a : LocalSpinMat (Sum.elim d₁ d₂) p) (b : LocalSpinMat (Sum.elim d₁ d₂) q) :
    Commute (sumStackFwdGen d₁ d₂ p a) (sumStackFwdGen d₁ d₂ q b) := by
  cases p with
  | inl i =>
    cases q with
    | inl j => exact commute_siteEmbed (stackDim d₁ d₂) (fun h ↦ hpq (congrArg Sum.inl h)) _ _
    | inr j =>
      by_cases hij : i = j
      · subst hij
        exact ((commute_singleToFinsetMat (Sum.elim d₁ d₂)
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          Sum.inl_ne_inr a b).map
          (CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm).map
          (siteEmbed (stackDim d₁ d₂) i)
      · exact commute_siteEmbed (stackDim d₁ d₂) hij _ _
  | inr i =>
    cases q with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        exact ((commute_singleToFinsetMat (Sum.elim d₁ d₂)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _)
          Sum.inr_ne_inl a b).map
          (CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm).map
          (siteEmbed (stackDim d₁ d₂) i)
      · exact commute_siteEmbed (stackDim d₁ d₂) hij _ _
    | inr j => exact commute_siteEmbed (stackDim d₁ d₂) (fun h ↦ hpq (congrArg Sum.inr h)) _ _

private noncomputable def sumStackFwdHom {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+) :
    QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (stackDim d₁ d₂) :=
  liftQuasiLocalSites (Sum.elim d₁ d₂) (sumStackFwdGen d₁ d₂) (sumStackFwdGen_comm d₁ d₂)

private lemma sumStackFwdHom_siteEmbed_inl {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    (i : Γ) (a : LocalSpinMat d₁ i) :
    sumStackFwdHom d₁ d₂ (siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a) =
      siteEmbed (stackDim d₁ d₂) i
        ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm
          (singleToFinsetMat (Sum.elim d₁ d₂) (Finset.mem_insert_self _ _) a)) :=
  liftQuasiLocalSites_siteEmbed (Sum.elim d₁ d₂)
    (sumStackFwdGen d₁ d₂) (sumStackFwdGen_comm d₁ d₂) (Sum.inl i) a

private lemma sumStackFwdHom_siteEmbed_inr {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    (i : Γ) (a : LocalSpinMat d₂ i) :
    sumStackFwdHom d₁ d₂ (siteEmbed (Sum.elim d₁ d₂) (Sum.inr i) a) =
      siteEmbed (stackDim d₁ d₂) i
        ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm
          (singleToFinsetMat (Sum.elim d₁ d₂)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) a)) :=
  liftQuasiLocalSites_siteEmbed (Sum.elim d₁ d₂)
    (sumStackFwdGen d₁ d₂) (sumStackFwdGen_comm d₁ d₂) (Sum.inr i) a

private noncomputable def sumStackInvGen {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    (i : Γ) : LocalSpinMat (stackDim d₁ d₂) i →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  (finsetEmbed (Sum.elim d₁ d₂) (stackPairFinset i)).comp
    (CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).toStarAlgHom

private lemma sumStackInvGen_comm {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    {i j : Γ} (hij : i ≠ j)
    (a : LocalSpinMat (stackDim d₁ d₂) i) (b : LocalSpinMat (stackDim d₁ d₂) j) :
    Commute (sumStackInvGen d₁ d₂ i a) (sumStackInvGen d₁ d₂ j b) := by
  have hdisj : Disjoint (stackPairFinset i) (stackPairFinset j) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h
    · exact hij (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hij (Sum.inr.inj h)
  exact commute_localSubalgebra_of_disjoint (Sum.elim d₁ d₂) (Finset.disjoint_coe.mpr hdisj)
    (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)
    (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)

private noncomputable def sumStackInvHom {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+) :
    QuasiLocalSiteAlgebra (stackDim d₁ d₂) →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) :=
  liftQuasiLocalSites (stackDim d₁ d₂) (sumStackInvGen d₁ d₂) (sumStackInvGen_comm d₁ d₂)

private lemma sumStackInvHom_siteEmbed {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+)
    (i : Γ) (M : LocalSpinMat (stackDim d₁ d₂) i) :
    sumStackInvHom d₁ d₂ (siteEmbed (stackDim d₁ d₂) i M) =
      finsetEmbed (Sum.elim d₁ d₂) (stackPairFinset i)
        (CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i) M) :=
  liftQuasiLocalSites_siteEmbed (stackDim d₁ d₂)
    (sumStackInvGen d₁ d₂) (sumStackInvGen_comm d₁ d₂) i M

/-- Canonical $*$-isomorphism identifying the disjoint-sum algebra
`QuasiLocalSiteAlgebra (Sum.elim d₁ d₂)` with the stacked spin algebra
`QuasiLocalSiteAlgebra (stackDim d₁ d₂)` on the same lattice `Γ`. -/
noncomputable def sumStackEquiv {Γ : Type*} (d₁ d₂ : Γ → ℕ+) :
    QuasiLocalSiteAlgebra (Sum.elim d₁ d₂) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra (stackDim d₁ d₂) := by
  classical
  exact StarAlgEquiv.ofStarAlgHom (sumStackFwdHom d₁ d₂) (sumStackInvHom d₁ d₂)
    (starAlgHom_ext_siteEmbed fun p a ↦ by
      cases p with
      | inl i =>
        exact (congrArg (sumStackInvHom d₁ d₂)
          (sumStackFwdHom_siteEmbed_inl d₁ d₂ i a)).trans
          ((sumStackInvHom_siteEmbed d₁ d₂ i _).trans
            ((congrArg (finsetEmbed (Sum.elim d₁ d₂) (stackPairFinset i))
              (StarAlgEquiv.apply_symm_apply _ _)).trans
              (finsetEmbed_singleToFinsetMat (Sum.elim d₁ d₂) (Finset.mem_insert_self _ _) a)))
      | inr i =>
        exact (congrArg (sumStackInvHom d₁ d₂)
          (sumStackFwdHom_siteEmbed_inr d₁ d₂ i a)).trans
          ((sumStackInvHom_siteEmbed d₁ d₂ i _).trans
            ((congrArg (finsetEmbed (Sum.elim d₁ d₂) (stackPairFinset i))
              (StarAlgEquiv.apply_symm_apply _ _)).trans
              (finsetEmbed_singleToFinsetMat (Sum.elim d₁ d₂)
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) a))))
    (starAlgHom_ext_siteEmbed fun i M ↦ by
      change sumStackFwdHom d₁ d₂ (sumStackInvHom d₁ d₂ (siteEmbed (stackDim d₁ d₂) i M)) =
        siteEmbed (stackDim d₁ d₂) i M
      let eM := CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)
      have hcomp :
          ((((sumStackFwdHom d₁ d₂).comp (sumStackInvHom d₁ d₂)).comp
            (siteEmbed (stackDim d₁ d₂) i)).toAlgHom.comp
            eM.symm.toAlgEquiv.toAlgHom).comp
            (finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i)).toAlgHom =
          ((siteEmbed (stackDim d₁ d₂) i).toAlgHom.comp
            eM.symm.toAlgEquiv.toAlgHom).comp
            (finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i)).toAlgHom := by
        ext ⟨k, hk⟩ a
        have hstep1 : sumStackInvHom d₁ d₂ (siteEmbed (stackDim d₁ d₂) i
            (eM.symm ((finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i))
              (PiTensorProduct.singleAlgHom ⟨k, hk⟩ a)))) =
            siteEmbed (Sum.elim d₁ d₂) k a := by
          rw [sumStackInvHom_siteEmbed]
          dsimp only [eM]
          rw [StarAlgEquiv.apply_symm_apply, ← singleToFinsetMat_apply]
          exact finsetEmbed_singleToFinsetMat (Sum.elim d₁ d₂) hk a
        change sumStackFwdHom d₁ d₂ (sumStackInvHom d₁ d₂ (siteEmbed (stackDim d₁ d₂) i
            (eM.symm ((finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i))
              (PiTensorProduct.singleAlgHom ⟨k, hk⟩ a))))) =
          siteEmbed (stackDim d₁ d₂) i (eM.symm
            ((finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i))
              (PiTensorProduct.singleAlgHom ⟨k, hk⟩ a)))
        rw [hstep1, ← singleToFinsetMat_apply]
        have hk' := hk
        simp only [stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hk'
        rcases hk' with rfl | rfl
        · exact sumStackFwdHom_siteEmbed_inl d₁ d₂ i a
        · exact sumStackFwdHom_siteEmbed_inr d₁ d₂ i a
      simpa using DFunLike.congr_fun hcomp
        ((finsetMatrixEquiv (Sum.elim d₁ d₂) (stackPairFinset i)).symm (eM M)))

/-- Action of `(CStarAlgebra.sumStackEquiv d₁ d₂).symm` on single-site embeddings. -/
@[simp]
private lemma sumStackEquiv_symm_siteEmbed_aux {Γ : Type*} [inst : DecidableEq Γ]
    (d₁ d₂ : Γ → ℕ+) (i : Γ) (M : LocalSpinMat (stackDim d₁ d₂) i) :
    (sumStackEquiv d₁ d₂).symm (siteEmbed (stackDim d₁ d₂) i M) =
      finsetEmbed (Sum.elim d₁ d₂) (stackPairFinset i)
        (CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i) M) := by
  cases Subsingleton.elim (Classical.decEq Γ) inst
  exact @sumStackInvHom_siteEmbed Γ (Classical.decEq Γ) d₁ d₂ i M

theorem sumStackEquiv_symm_siteEmbed {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+) (i : Γ)
    (M : LocalSpinMat (stackDim d₁ d₂) i) :
    (sumStackEquiv d₁ d₂).symm (siteEmbed (stackDim d₁ d₂) i M) =
      finsetEmbed (Sum.elim d₁ d₂) ({Sum.inl i, Sum.inr i} : Finset (Γ ⊕ Γ))
        (CStarMatrix.reindexₐ ℂ ℂ
          (((finCongr (congrArg PNat.val (stackDim_apply d₁ d₂ i))).trans
            finProdFinEquiv.symm).trans
            { toFun := fun p k ↦
                match k with
                | ⟨Sum.inl j, hj⟩ =>
                  Fin.cast (congrArg (fun x ↦ (d₁ x : ℕ)) (by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with h | h
                    · exact (Sum.inl.inj h).symm
                    · exact absurd h Sum.inl_ne_inr)) p.1
                | ⟨Sum.inr j, hj⟩ =>
                  Fin.cast (congrArg (fun x ↦ (d₂ x : ℕ)) (by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with h | h
                    · exact absurd h Sum.inr_ne_inl
                    · exact (Sum.inr.inj h).symm)) p.2
              invFun := fun σ ↦
                (σ ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
                 σ ⟨Sum.inr i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
              left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)
              right_inv := fun σ ↦ funext fun ⟨k, hk⟩ ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> exact Fin.ext rfl }) M) :=
  sumStackEquiv_symm_siteEmbed_aux d₁ d₂ i M

/-- Unfolding characterization of `CStarAlgebra.sumStackEquiv`: on each site `i : Γ`,
`(sumStackEquiv d₁ d₂).symm` sends `siteEmbed (stackDim d₁ d₂) i M` into the two-site pair
subalgebra `finsetEmbed (Sum.elim d₁ d₂) {Sum.inl i, Sum.inr i}` via Kronecker reindexing. -/
theorem sumStackEquiv_def {Γ : Type*} [DecidableEq Γ] (d₁ d₂ : Γ → ℕ+) :
    (sumStackEquiv d₁ d₂).symm.toStarAlgHom =
      liftQuasiLocalSites (stackDim d₁ d₂)
        (fun i ↦
          (finsetEmbed (Sum.elim d₁ d₂) ({Sum.inl i, Sum.inr i} : Finset (Γ ⊕ Γ))).comp
            (CStarMatrix.reindexₐ ℂ ℂ
              (((finCongr (congrArg PNat.val (stackDim_apply d₁ d₂ i))).trans
                finProdFinEquiv.symm).trans
                { toFun := fun p k ↦
                    match k with
                    | ⟨Sum.inl j, hj⟩ =>
                      Fin.cast (congrArg (fun x ↦ (d₁ x : ℕ)) (by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                        rcases hj with h | h
                        · exact (Sum.inl.inj h).symm
                        · exact absurd h Sum.inl_ne_inr)) p.1
                    | ⟨Sum.inr j, hj⟩ =>
                      Fin.cast (congrArg (fun x ↦ (d₂ x : ℕ)) (by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                        rcases hj with h | h
                        · exact absurd h Sum.inr_ne_inl
                        · exact (Sum.inr.inj h).symm)) p.2
                  invFun := fun σ ↦
                    (σ ⟨Sum.inl i, Finset.mem_insert_self _ _⟩,
                     σ ⟨Sum.inr i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
                  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)
                  right_inv := fun σ ↦ funext fun ⟨k, hk⟩ ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                    rcases hk with rfl | rfl <;> exact Fin.ext rfl })).toStarAlgHom)
        (fun {i j} hij _ _ ↦ by
          have hdisj : Disjoint ({Sum.inl i, Sum.inr i} : Finset (Γ ⊕ Γ))
              {Sum.inl j, Sum.inr j} := by
            rw [Finset.disjoint_left]; intro k hk₁ hk₂
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
            rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h
            · exact hij (Sum.inl.inj h)
            · exact Sum.inl_ne_inr h
            · exact Sum.inr_ne_inl h
            · exact hij (Sum.inr.inj h)
          exact commute_localSubalgebra_of_disjoint (Sum.elim d₁ d₂) (Finset.disjoint_coe.mpr hdisj)
            (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)
            (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)) := by
  refine starAlgHom_ext_siteEmbed fun i M ↦ ?_
  rw [liftQuasiLocalSites_siteEmbed (stackDim d₁ d₂)]
  exact sumStackEquiv_symm_siteEmbed d₁ d₂ i M

/-- `CStarAlgebra.sumStackEquiv` maps
`localSubalgebra (Sum.elim d₁ d₂) (Sum.inl '' X ∪ Sum.inr '' X)` onto
`localSubalgebra (stackDim d₁ d₂) X`. -/
theorem sumStackEquiv_localSubalgebra {Γ : Type*} (d₁ d₂ : Γ → ℕ+) (X : Set Γ) :
    (localSubalgebra (Sum.elim d₁ d₂) (Sum.inl '' X ∪ Sum.inr '' X)).map
        (sumStackEquiv d₁ d₂).toStarAlgHom =
      localSubalgebra (stackDim d₁ d₂) X := by
  classical
  refine starSubalgebra_map_localSubalgebra_of_equiv (sumStackEquiv d₁ d₂) ?_ ?_
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) a
    · have hb : sumStackEquiv d₁ d₂ (siteEmbed (Sum.elim d₁ d₂) (Sum.inl i) a) =
          siteEmbed (stackDim d₁ d₂) i
            ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm
              (singleToFinsetMat (Sum.elim d₁ d₂) (Finset.mem_insert_self _ _) a)) :=
        sumStackFwdHom_siteEmbed_inl d₁ d₂ i a
      rw [hb]; exact siteEmbed_mem_localSubalgebra (stackDim d₁ d₂) hi _
    · have hb : sumStackEquiv d₁ d₂ (siteEmbed (Sum.elim d₁ d₂) (Sum.inr i) a) =
          siteEmbed (stackDim d₁ d₂) i
            ((CStarMatrix.reindexₐ ℂ ℂ (stackConfigEquiv d₁ d₂ i)).symm
              (singleToFinsetMat (Sum.elim d₁ d₂)
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) a)) :=
        sumStackFwdHom_siteEmbed_inr d₁ d₂ i a
      rw [hb]; exact siteEmbed_mem_localSubalgebra (stackDim d₁ d₂) hi _
  · intro i hi a
    have hmem : (sumStackEquiv d₁ d₂).symm (siteEmbed (stackDim d₁ d₂) i a) ∈
        localSubalgebra (Sum.elim d₁ d₂) (stackPairFinset i : Set (Γ ⊕ Γ)) := by
      rw [localSubalgebra_finset]
      change sumStackInvHom d₁ d₂ (siteEmbed (stackDim d₁ d₂) i a) ∈ _
      rw [sumStackInvHom_siteEmbed]
      exact ⟨_, rfl⟩
    refine localSubalgebra_mono (Sum.elim d₁ d₂) (fun p hp ↦ ?_) hmem
    simp only [Finset.mem_coe, stackPairFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

end DisjointSumAndStack

/-! ### 2. Transpose Involution -/

section Transpose

private lemma cstarMatrix_transpose_transpose {m n A : Type*} (M : CStarMatrix m n A) :
    M.transpose.transpose = M :=
  CStarMatrix.ext fun _ _ ↦ rfl

private lemma cstarMatrix_transpose_one {n A : Type*} [DecidableEq n] [Zero A] [One A] :
    (1 : CStarMatrix n n A).transpose = 1 :=
  CStarMatrix.ext fun i j ↦ by
    simp only [CStarMatrix.transpose_apply, CStarMatrix.one_apply, eq_comm]

private noncomputable def cstarConjVec {k : Type*} (v : C⋆ᵐᵒᵈ(ℂ, k → ℂ)) :
    C⋆ᵐᵒᵈ(ℂ, k → ℂ) :=
  (WithCStarModule.equiv ℂ (k → ℂ)).symm fun i ↦ star (v i)

private lemma norm_cstarConjVec {k : Type*} [Fintype k] (v : C⋆ᵐᵒᵈ(ℂ, k → ℂ)) :
    ‖cstarConjVec v‖ = ‖v‖ := by
  have hinner : @inner ℂ _ _ (cstarConjVec v) (cstarConjVec v) = @inner ℂ _ _ v v := by
    simp only [cstarConjVec, WithCStarModule.pi_inner, WithCStarModule.equiv_symm_pi_apply,
      RCLike.inner_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact mul_comm _ _
  have hsq : ‖cstarConjVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [CStarModule.norm_sq_eq (A := ℂ) (x := cstarConjVec v),
      CStarModule.norm_sq_eq (A := ℂ) (x := v), hinner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma cstarMatrix_norm_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n ℂ) : ‖M.transpose‖ ≤ ‖M‖ := by
  refine CStarMatrix.norm_le_of_forall_inner_le (M := M.transpose) (C := ‖M‖₊) fun v w ↦ ?_
  have hinner : @inner ℂ _ _ w (CStarMatrix.toCLM M.transpose v) =
      @inner ℂ _ _ (cstarConjVec v) (CStarMatrix.toCLM M (cstarConjVec w)) := by
    simp only [cstarConjVec, CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.pi_inner,
      WithCStarModule.equiv_symm_pi_apply, RCLike.inner_apply, CStarMatrix.transpose_apply,
      Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    ‖@inner ℂ _ _ w (CStarMatrix.toCLM M.transpose v)‖
        = ‖@inner ℂ _ _ (cstarConjVec v) (CStarMatrix.toCLM M (cstarConjVec w))‖ := by rw [hinner]
    _ ≤ ‖cstarConjVec v‖ * ‖CStarMatrix.toCLM M (cstarConjVec w)‖ :=
        CStarModule.norm_inner_le (A := ℂ) (x := cstarConjVec v)
          (y := CStarMatrix.toCLM M (cstarConjVec w))
    _ ≤ ‖cstarConjVec v‖ * (‖CStarMatrix.toCLM M‖ * ‖cstarConjVec w‖) := by
        gcongr
        exact (CStarMatrix.toCLM M).le_opNorm _
    _ = (‖M‖₊ : ℝ) * ‖v‖ * ‖w‖ := by
        rw [norm_cstarConjVec, norm_cstarConjVec, ← CStarMatrix.norm_def, coe_nnNorm]
        ring

private lemma cstarMatrix_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n ℂ) : ‖M.transpose‖ = ‖M‖ :=
  le_antisymm (cstarMatrix_norm_transpose_le M)
    (by
      simpa only [cstarMatrix_transpose_transpose] using
        cstarMatrix_norm_transpose_le M.transpose)

private lemma finsetMatrixTransition_transpose {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    (finsetMatrixTransition d h M).transpose = finsetMatrixTransition d h M.transpose := by
  refine CStarMatrix.ext fun σ τ ↦ ?_
  simp only [CStarMatrix.transpose_apply, finsetMatrixTransition_apply, splitSpinConfigEquiv_apply]
  by_cases heq : (fun j : ↥(J₂ \ J₁) ↦ τ ⟨j.1, Finset.sdiff_subset j.2⟩) =
      (fun j : ↥(J₂ \ J₁) ↦ σ ⟨j.1, Finset.sdiff_subset j.2⟩)
  · simp [heq]
  · simp [heq, Ne.symm heq]

private noncomputable def strictTransposeFun {Γ : Type*} (d : Γ → ℕ+) :
    StrictSpinAlgebra d → StrictSpinAlgebra d :=
  let _ := Classical.decEq Γ
  _root_.DirectLimit.lift
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
    (fun J x ↦ strictOfFinset d J (finsetMatrixEquiv d J x).transpose)
    (fun {_ _} h x ↦ by
      rw [finsetMatrixEquiv_finsetTransition, finsetMatrixTransition_transpose,
        strictOfFinset_finsetMatrixTransition])

private lemma strictTransposeFun_strictOfFinset {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ) (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    strictTransposeFun d (strictOfFinset d J M) = strictOfFinset d J M.transpose := by
  have hdec : Classical.decEq Γ = ‹DecidableEq Γ› := Subsingleton.elim _ _
  let x := (finsetMatrixEquiv d J).symm M
  let z : StrictSpinAlgebra d := PaperLib.InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) J x
  have h1 : strictTransposeFun d z = strictOfFinset d J (finsetMatrixEquiv d J x).transpose :=
    congrArg (fun dec : DecidableEq Γ ↦
      @strictOfFinset Γ d dec J (@finsetMatrixEquiv Γ d dec J x).transpose) hdec
  rw [strictOfFinset_apply]; change strictTransposeFun d z = _
  rw [h1]; dsimp only [x]; rw [AlgEquiv.apply_symm_apply]

private noncomputable def strictTransposeLinear {Γ : Type*} (d : Γ → ℕ+) :
    StrictSpinAlgebra d →ₗ[ℂ] QuasiLocalSiteAlgebra d where
  toFun z := strictEmbed d (strictTransposeFun d z)
  map_add' x y := by
    classical
    obtain ⟨J, hJ⟩ := exists_mem_range_strictOfFinset d {x, y}
    obtain ⟨M₁, hM₁⟩ := (hJ x (Finset.mem_insert_self _ _) : x ∈ (strictOfFinset d J).range)
    obtain ⟨M₂, hM₂⟩ := (hJ y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
      y ∈ (strictOfFinset d J).range)
    have hM₁' : strictOfFinset d J M₁ = x := hM₁
    have hM₂' : strictOfFinset d J M₂ = y := hM₂
    subst hM₁'; subst hM₂'
    rw [← map_add (strictOfFinset d J), strictTransposeFun_strictOfFinset,
      strictTransposeFun_strictOfFinset, strictTransposeFun_strictOfFinset,
      show (M₁ + M₂).transpose = M₁.transpose + M₂.transpose from CStarMatrix.ext fun _ _ ↦ rfl,
      map_add, map_add]
  map_smul' c x := by
    classical
    refine strictSpinAlgebra_induction_on d
      (C := fun y ↦ strictEmbed d (strictTransposeFun d (c • y)) =
        (RingHom.id ℂ) c • strictEmbed d (strictTransposeFun d y)) x fun J M ↦ ?_
    rw [← map_smul, strictTransposeFun_strictOfFinset, strictTransposeFun_strictOfFinset,
      RingHom.id_apply,
      show (c • M).transpose = c • M.transpose from CStarMatrix.ext fun _ _ ↦ rfl,
      map_smul, map_smul]

private lemma strictTransposeLinear_norm {Γ : Type*} (d : Γ → ℕ+) (z : StrictSpinAlgebra d) :
    ‖strictTransposeLinear d z‖ = ‖(strictEmbed d).toAlgHom.toLinearMap z‖ := by
  classical
  refine strictSpinAlgebra_induction_on d
    (C := fun y ↦ ‖strictTransposeLinear d y‖ = ‖(strictEmbed d).toAlgHom.toLinearMap y‖)
    z fun J M ↦ ?_
  change ‖strictEmbed d (strictTransposeFun d (strictOfFinset d J M))‖ =
    ‖strictEmbed d (strictOfFinset d J M)‖
  rw [strictTransposeFun_strictOfFinset, norm_strictEmbed, norm_strictEmbed, norm_strictOfFinset,
    norm_strictOfFinset, cstarMatrix_norm_transpose]

private noncomputable def quasiLocalTransposeLI {Γ : Type*} (d : Γ → ℕ+) :
    QuasiLocalSiteAlgebra d →ₗᵢ[ℂ] QuasiLocalSiteAlgebra d :=
  (strictTransposeLinear d).extendOfIsometry (denseRange_strictEmbed d)
    (strictTransposeLinear_norm d)

private lemma quasiLocalTransposeLI_finsetEmbed {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ) (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    quasiLocalTransposeLI d (finsetEmbed d J M) = finsetEmbed d J M.transpose := by
  rw [finsetEmbed_apply, finsetEmbed_apply]
  exact (LinearMap.extendOfIsometry_eq (strictTransposeLinear d) (denseRange_strictEmbed d)
    (strictTransposeLinear_norm d) (strictOfFinset d J M)).trans
    (by change strictEmbed d (strictTransposeFun d (strictOfFinset d J M)) = _
        rw [strictTransposeFun_strictOfFinset])

private lemma quasiLocalTransposeLI_involutive {Γ : Type*} (d : Γ → ℕ+) :
    Function.Involutive (quasiLocalTransposeLI d) := by
  classical
  intro x
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun y ↦ quasiLocalTransposeLI d (quasiLocalTransposeLI d y) = y) x
    (isClosed_eq ((quasiLocalTransposeLI d).continuous.comp (quasiLocalTransposeLI d).continuous)
      continuous_id) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ quasiLocalTransposeLI d (quasiLocalTransposeLI d (strictEmbed d w)) =
      strictEmbed d w) z fun J M ↦ ?_
  rw [← finsetEmbed_apply, quasiLocalTransposeLI_finsetEmbed, quasiLocalTransposeLI_finsetEmbed,
    cstarMatrix_transpose_transpose]

/-- Entrywise transpose involution on `QuasiLocalSiteAlgebra d`, extending matrix transpose on
every finite-subset matrix subalgebra `CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ`. -/
noncomputable def quasiLocalTranspose {Γ : Type*} (d : Γ → ℕ+) :
    QuasiLocalSiteAlgebra d ≃ₗ[ℂ] QuasiLocalSiteAlgebra d :=
  LinearEquiv.ofInvolutive (quasiLocalTransposeLI d).toLinearMap
    (quasiLocalTransposeLI_involutive d)

/-- Unfolding characterization of `CStarAlgebra.quasiLocalTranspose` on finite-subset matrix
embeddings. -/
theorem quasiLocalTranspose_def {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ) (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    quasiLocalTranspose d (finsetEmbed d J M) = finsetEmbed d J M.transpose :=
  quasiLocalTransposeLI_finsetEmbed d J M

/-- Action of `CStarAlgebra.quasiLocalTranspose` on finite-subset matrix embeddings. -/
@[simp]
theorem quasiLocalTranspose_finsetEmbed {Γ : Type*} [DecidableEq Γ] (d : Γ → ℕ+)
    (J : Finset Γ) (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    quasiLocalTranspose d (finsetEmbed d J M) = finsetEmbed d J M.transpose :=
  quasiLocalTransposeLI_finsetEmbed d J M

/-- `CStarAlgebra.quasiLocalTranspose` fixes `1`. -/
@[simp]
theorem quasiLocalTranspose_one {Γ : Type*} (d : Γ → ℕ+) :
    quasiLocalTranspose d 1 = 1 := by
  classical
  rw [← map_one (finsetEmbed d ∅), quasiLocalTranspose_finsetEmbed,
    cstarMatrix_transpose_one, map_one]

/-- `CStarAlgebra.quasiLocalTranspose` is an involution. -/
theorem quasiLocalTranspose_involutive {Γ : Type*} (d : Γ → ℕ+) :
    Function.Involutive (quasiLocalTranspose d) :=
  quasiLocalTransposeLI_involutive d

/-- Applying `CStarAlgebra.quasiLocalTranspose` twice is the identity. -/
@[simp]
theorem quasiLocalTranspose_quasiLocalTranspose {Γ : Type*} (d : Γ → ℕ+)
    (x : QuasiLocalSiteAlgebra d) :
    quasiLocalTranspose d (quasiLocalTranspose d x) = x :=
  quasiLocalTranspose_involutive d x

/-- `CStarAlgebra.quasiLocalTranspose` is self-inverse. -/
@[simp]
theorem quasiLocalTranspose_symm {Γ : Type*} (d : Γ → ℕ+) :
    (quasiLocalTranspose d).symm = quasiLocalTranspose d :=
  LinearEquiv.ext fun x ↦ (quasiLocalTranspose d).injective
    (by rw [LinearEquiv.apply_symm_apply, quasiLocalTranspose_quasiLocalTranspose])

/-- `CStarAlgebra.quasiLocalTranspose` is an isometry (preserves norms). -/
@[simp]
theorem norm_quasiLocalTranspose {Γ : Type*} (d : Γ → ℕ+) (x : QuasiLocalSiteAlgebra d) :
    ‖quasiLocalTranspose d x‖ = ‖x‖ :=
  (quasiLocalTransposeLI d).norm_map x

/-- `CStarAlgebra.quasiLocalTranspose` is anti-multiplicative. -/
theorem quasiLocalTranspose_mul {Γ : Type*} (d : Γ → ℕ+)
    (x y : QuasiLocalSiteAlgebra d) :
    quasiLocalTranspose d (x * y) = quasiLocalTranspose d y * quasiLocalTranspose d x := by
  classical
  have hcont : Continuous (quasiLocalTranspose d) := (quasiLocalTransposeLI d).continuous
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ quasiLocalTranspose d (u * y) =
      quasiLocalTranspose d y * quasiLocalTranspose d u) x
    (isClosed_eq (hcont.comp (continuous_id.mul continuous_const))
      (continuous_const.mul hcont)) fun z₁ ↦ ?_
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun v ↦ quasiLocalTranspose d (strictEmbed d z₁ * v) =
      quasiLocalTranspose d v * quasiLocalTranspose d (strictEmbed d z₁)) y
    (isClosed_eq (hcont.comp (continuous_const.mul continuous_id))
      (hcont.mul continuous_const)) fun z₂ ↦ ?_
  obtain ⟨J, hJ⟩ := exists_mem_range_strictOfFinset d {z₁, z₂}
  obtain ⟨M₁, hM₁⟩ := (hJ z₁ (Finset.mem_insert_self _ _) : z₁ ∈ (strictOfFinset d J).range)
  obtain ⟨M₂, hM₂⟩ := (hJ z₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
    z₂ ∈ (strictOfFinset d J).range)
  have hM₁' : strictOfFinset d J M₁ = z₁ := hM₁
  have hM₂' : strictOfFinset d J M₂ = z₂ := hM₂
  subst hM₁'; subst hM₂'
  rw [← finsetEmbed_apply, ← finsetEmbed_apply, ← map_mul, quasiLocalTranspose_finsetEmbed,
    quasiLocalTranspose_finsetEmbed, quasiLocalTranspose_finsetEmbed, ← map_mul]
  congr 1; refine CStarMatrix.ext fun σ τ ↦ ?_
  simp only [CStarMatrix.transpose_apply, CStarMatrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `CStarAlgebra.quasiLocalTranspose` commutes with `star`. -/
@[simp]
theorem quasiLocalTranspose_star {Γ : Type*} (d : Γ → ℕ+) (x : QuasiLocalSiteAlgebra d) :
    quasiLocalTranspose d (star x) = star (quasiLocalTranspose d x) := by
  classical
  have hcont : Continuous (quasiLocalTranspose d) := (quasiLocalTransposeLI d).continuous
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ quasiLocalTranspose d (star u) = star (quasiLocalTranspose d u)) x
    (isClosed_eq (hcont.comp continuous_star) (continuous_star.comp hcont)) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ quasiLocalTranspose d (star (strictEmbed d w)) =
      star (quasiLocalTranspose d (strictEmbed d w))) z fun J M ↦ ?_
  rw [← finsetEmbed_apply, ← map_star, quasiLocalTranspose_finsetEmbed,
    quasiLocalTranspose_finsetEmbed, ← map_star]
  congr 1

/-- `CStarAlgebra.quasiLocalTranspose` preserves positive elements. -/
theorem quasiLocalTranspose_nonneg {Γ : Type*} (d : Γ → ℕ+) {x : QuasiLocalSiteAlgebra d}
    (hx : 0 ≤ x) : 0 ≤ quasiLocalTranspose d x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [quasiLocalTranspose_mul, quasiLocalTranspose_star, ← star_star (quasiLocalTranspose d y)]
  nth_rw 2 [star_star]
  exact star_mul_self_nonneg (star (quasiLocalTranspose d y))

/-- `CStarAlgebra.quasiLocalTranspose` preserves the canonical tracial state. -/
@[simp]
theorem tracialState_quasiLocalTranspose {Γ : Type*} (d : Γ → ℕ+)
    (x : QuasiLocalSiteAlgebra d) :
    tracialState d (quasiLocalTranspose d x) = tracialState d x := by
  classical
  have hcont : Continuous (quasiLocalTranspose d) := (quasiLocalTransposeLI d).continuous
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ tracialState d (quasiLocalTranspose d u) = tracialState d u) x
    (isClosed_eq ((map_continuous (tracialState d)).comp hcont) (map_continuous (tracialState d)))
    fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ tracialState d (quasiLocalTranspose d (strictEmbed d w)) =
      tracialState d (strictEmbed d w)) z fun J M ↦ ?_
  rw [← finsetEmbed_apply, quasiLocalTranspose_finsetEmbed, tracialState_finsetEmbed,
    tracialState_finsetEmbed]
  congr 1

/-- `CStarAlgebra.quasiLocalTranspose` preserves every local subalgebra `localSubalgebra d X`. -/
theorem quasiLocalTranspose_mem_localSubalgebra {Γ : Type*} (d : Γ → ℕ+) {X : Set Γ}
    {x : QuasiLocalSiteAlgebra d} (hx : x ∈ localSubalgebra d X) :
    quasiLocalTranspose d x ∈ localSubalgebra d X := by
  classical
  let S : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
    { carrier := {y | quasiLocalTranspose d y ∈ localSubalgebra d X}
      mul_mem' := fun {a b} ha hb ↦ by
        change quasiLocalTranspose d (a * b) ∈ localSubalgebra d X
        rw [quasiLocalTranspose_mul]; exact mul_mem hb ha
      one_mem' := by
        change quasiLocalTranspose d 1 ∈ localSubalgebra d X
        rw [quasiLocalTranspose_one]; exact one_mem _
      add_mem' := fun {a b} ha hb ↦ by
        change quasiLocalTranspose d (a + b) ∈ localSubalgebra d X
        rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change quasiLocalTranspose d 0 ∈ localSubalgebra d X
        rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun c ↦ by
        change quasiLocalTranspose d (algebraMap ℂ _ c) ∈ localSubalgebra d X
        rw [Algebra.algebraMap_eq_smul_one, map_smul, quasiLocalTranspose_one,
          ← Algebra.algebraMap_eq_smul_one]
        exact algebraMap_mem _ c
      star_mem' := fun {a} ha ↦ by
        change quasiLocalTranspose d (star a) ∈ localSubalgebra d X
        rw [quasiLocalTranspose_star]; exact star_mem ha }
  have hle : localSubalgebra d X ≤ S := by
    rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun y hy ↦ ?_)
      ((isClosed_localSubalgebra d X).preimage (quasiLocalTransposeLI d).continuous)
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hy
    obtain ⟨i, hi, a, rfl⟩ := hy
    change quasiLocalTranspose d (siteEmbed d i a) ∈ localSubalgebra d X
    rw [← finsetEmbed_singleToFinsetMat d (Finset.mem_singleton_self i) a,
      quasiLocalTranspose_finsetEmbed]
    refine localSubalgebra_mono d (Set.singleton_subset_iff.mpr hi) ?_
    rw [← Finset.coe_singleton, localSubalgebra_finset]; exact ⟨_, rfl⟩
  exact hle hx

end Transpose

/-! ### 3. Non-Vacuity Witness -/

section NonVacuity

/-- Explicit qubit-chain non-vacuity witness: on `d₀ = 2`, shifting the Pauli-$Z$ matrix at site
`0` by `k = 1` moves it to site `-1`, outside `localSubalgebra _ {0}`, while the unit metric ball
around `{0}` in `ℤ` is `Set.Icc (-1) 1`. -/
theorem nonVacuity_spinShiftEquiv_noncomm_radius_zero :
    let d : ℤ → ℕ+ := fun _ ↦ (2 : ℕ+)
    let a : LocalSpinMat d 0 := CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), -1])
    spinShiftEquiv 2 1 (siteEmbed d 0 a) = siteEmbed d (-1) a ∧
      spinShiftEquiv 2 1 (siteEmbed d 0 a) ∉ localSubalgebra d ({0} : Set ℤ) ∧
      ballNeighborhood ({0} : Set ℤ) 1 = Set.Icc (-1) 1 := by
  intro d a
  refine ⟨(spinShiftEquiv_siteEmbed 2 1 0 a).trans
    (congrArg (siteEmbed d · a) (by norm_num : (0 : ℤ) - 1 = -1)), ?_, ?_⟩
  · rw [spinShiftEquiv_siteEmbed, show (0 : ℤ) - 1 = -1 by norm_num]
    intro hmem
    let b : LocalSpinMat d (-1) :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0)
    have hcomm : Commute (siteEmbed d (-1) a) (siteEmbed d (-1) b) :=
      commute_localSubalgebra_of_disjoint d (by simp : Disjoint ({0} : Set ℤ) ({-1} : Set ℤ)) hmem
        (siteEmbed_mem_localSubalgebra d (Set.mem_singleton (-1)) b)
    have hcommM : a * b = b * a :=
      siteEmbed_injective d (-1) (by rw [map_mul, map_mul]; exact hcomm.eq)
    have hentry : (a * b) 0 1 = (b * a) 0 1 :=
      congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcommM
    change ∑ k : Fin 2, (Matrix.diagonal ![(1 : ℂ), -1]) 0 k *
        (if k ≠ (1 : Fin 2) then (1 : ℂ) else 0) =
      ∑ k : Fin 2, (if (0 : Fin 2) ≠ k then (1 : ℂ) else 0) *
        (Matrix.diagonal ![(1 : ℂ), -1]) k 1 at hentry
    simp [Fin.sum_univ_two] at hentry
    norm_num at hentry
  · rw [ballNeighborhood_singleton_int 0 (by norm_num : (0 : ℝ) ≤ 1)]; norm_num

end NonVacuity

end CStarAlgebra
