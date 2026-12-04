module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.UniversalTorsor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.Toric.HeightZeta.DyadicBox
import PaperLib.Geometry.Toric.SimplicialCone
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Elementary Dyadic-Box Lower Bound for the Universal Torsor Counting Function

For every regular complete finite fan `Φ` in an integral lattice `i : N →+ V` of positive rank
`m ≥ 1` (without any Fano, weak-Fano, or projectivity assumption), we prove an elementary
asymptotic lower bound for the universal torsor counting function `toricTorsorCount`:
`∃ c > 0, ∀ᶠ B in Filter.atTop, c * B * (Real.log B) ^ (r - 1) ≤ toricTorsorCount Φ hreg hcomp B`,
where `r = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)` is the rational Picard rank of `Φ`.

The proof selects a full-dimensional regular cone `σ₀ ∈ Φ.cones` whose `m` primitive ray generators
form a `ℤ`-basis of `N`, expresses the remaining `r` ray generators in this basis, constructs a
strictly positive linear relation among all ray generators from completeness, and evaluates
`toricTorsorHeight` exactly on `σ₀`-balanced tuples where the `m` coordinates in `σ₀` cancel
identically. Combining this with the dyadic arithmetic-progression box Markov bound and coprime
interval counting from `PaperLib.AlgebraicGeometry.Toric.HeightZeta.DyadicBox` yields the
required lower bound.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.exists_fullDim_cone_of_isComplete`: every complete fan contains
  a cone
  spanning `V`.
- `PaperLib.AlgebraicGeometry.Toric.exists_lower_bound_toricTorsorCount`: elementary asymptotic
  lower bound
  `c * B * (Real.log B) ^ (r - 1) ≤ toricTorsorCount Φ hreg hcomp B` for every regular complete
  fan of positive dimension.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric
open scoped TensorProduct

universe u v

/-! ### 1. Full-Dimensional Cone, Ray Basis, and Positive Linear Relation -/

section ConeAndRelation

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every complete finite fan `Φ` contains a cone `σ ∈ Φ.cones` whose real linear span is `⊤`. -/
theorem exists_fullDim_cone_of_isComplete (Φ : Fan i) (hcomp : Φ.IsComplete) :
    ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤ := by
  classical
  by_contra hnone; push Not at hnone
  let S : Finset (PointedCone ℝ V) := Φ.finite_cones.toFinset
  have hne : ∀ σ : PointedCone ℝ V,
      (if σ ∈ Φ.cones then Submodule.span ℝ (σ : Set V) else ⊥) ≠ ⊤ := fun σ ↦ by
    split_ifs with hσ
    · exact hnone σ hσ
    · intro hbot; obtain ⟨τ, hτ, _⟩ := Φ.isComplete_iff.1 hcomp 0
      exact hnone τ hτ (by rw [eq_top_iff, ← hbot]; exact bot_le)
  have hcard : (S.card : ℕ∞) < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]; exact WithTop.coe_lt_top S.card
  have hsub := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt S
    (fun σ ↦ if σ ∈ Φ.cones then Submodule.span ℝ (σ : Set V) else ⊥) hne hcard
  have huniv : (⋃ σ ∈ S, ((if σ ∈ Φ.cones then Submodule.span ℝ (σ : Set V) else ⊥ :
      Submodule ℝ V) : Set V)) = Set.univ := Set.eq_univ_of_forall fun v ↦ by
    obtain ⟨σ, hσ, hvσ⟩ := Φ.isComplete_iff.1 hcomp v
    refine Set.mem_iUnion₂.2 ⟨σ, Φ.finite_cones.mem_toFinset.2 hσ, ?_⟩
    simp only [hσ, ↓reduceIte]; exact Submodule.subset_span hvσ
  exact hsub.ne huniv

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b :=
  map_sum (Finsupp.applyAddHom b) f s

private lemma exists_positive_ray_relation (Φ : Fan i) (hcomp : Φ.IsComplete) :
    ∃ a : Φ.Ray → ℝ, (∀ ρ, 0 < a ρ) ∧ ∑ᶠ ρ : Φ.Ray, a ρ • i (Φ.rayGenerator ρ) = 0 := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hex : ∀ μ : Φ.Ray, ∃ c : Φ.Ray → ℝ, (∀ ρ, 0 ≤ c ρ) ∧
      ∑ ρ : Φ.Ray, c ρ • i (Φ.rayGenerator ρ) = -i (Φ.rayGenerator μ) := fun μ ↦ by
    obtain ⟨σ, hσ, hmem⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator μ))
    have hhull : -i (Φ.rayGenerator μ) ∈ PointedCone.hull ℝ
        ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
      rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
    obtain ⟨c, _, hc0, hcsum⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hhull
    refine ⟨fun ρ ↦ c ρ, hc0, ?_⟩
    have h1 : ∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = -i (Φ.rayGenerator μ) := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcsum
    rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ c.support) fun ρ _ hρ ↦ by
      simp [Finsupp.notMem_support_iff.1 hρ]).symm
  choose c hc0 hcsum using hex
  refine ⟨fun ρ ↦ 1 + ∑ μ : Φ.Ray, c μ ρ, fun ρ ↦ ?_, ?_⟩
  · linarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) ↦ hc0 μ ρ]
  · rw [finsum_eq_sum_of_fintype]
    simp_rw [add_smul, one_smul, Finset.sum_add_distrib, Finset.sum_smul]
    rw [Finset.sum_comm]; simp_rw [hcsum, Finset.sum_neg_distrib, add_neg_cancel]

private structure BalancedFanData (Φ : Fan i) (m : ℕ) where
  σ₀ : PointedCone ℝ V
  hσ₀ : σ₀ ∈ Φ.cones
  R₀ : Finset Φ.Ray
  R₁ : Finset Φ.Ray
  hR₀_mem : ∀ ρ : Φ.Ray, ρ ∈ R₀ ↔ ρ.toCone ≤ ⟨σ₀, hσ₀⟩
  hdisj : Disjoint R₀ R₁
  hcover : ∀ ρ : Φ.Ray, ρ ∈ R₀ ∨ ρ ∈ R₁
  hR₀_card : R₀.card = m
  hR₁_card : R₁.card = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  hR₁_pos : 1 ≤ R₁.card
  lam : Φ.Ray → R₀ → ℤ
  hlam : ∀ ν ∈ R₁, i (Φ.rayGenerator ν) = -∑ ρ : R₀, (lam ν ρ : ℝ) • i (Φ.rayGenerator ρ.1)
  L : Φ.Ray → ℤ
  hL : ∀ ν : Φ.Ray, L ν = 1 + ∑ ρ : R₀, lam ν ρ
  a : Φ.Ray → ℝ
  ha_pos : ∀ ρ : Φ.Ray, 0 < a ρ
  ha_R₀ : ∀ ρ : R₀, ∑ ν ∈ R₁, a ν * (lam ν ρ : ℝ) = a ρ.1
  ha_norm : ∑ ν ∈ R₁, (L ν : ℝ) * a ν = 1
  νStar : Φ.Ray
  hνStar_mem : νStar ∈ R₁
  hL_νStar : 1 ≤ L νStar

private lemma exists_balancedFanData (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    Nonempty (BalancedFanData Φ m) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨σ₀, hσ₀, hspan⟩ := exists_fullDim_cone_of_isComplete Φ hcomp
  have hσ₀_reg : IsRegularCone i σ₀ := (Fan.isRegular_iff.1 hreg) σ₀ hσ₀
  have hσ₀_simp : IsSimplicialCone i σ₀ := hσ₀_reg.isSimplicialCone Φ.lattice
  have _ : Finite (ToricRay σ₀) := (Φ.rayEquiv ⟨σ₀, hσ₀⟩).symm.finite_iff.2 inferInstance
  let _ : Fintype (ToricRay σ₀) := Fintype.ofFinite (ToricRay σ₀)
  have _ := Φ.lattice.finiteDimensional
  have hfinV : Module.finrank ℝ V = m := by
    rw [Module.finrank_eq_card_basis (Φ.lattice.isBaseChange.basis b), Fintype.card_fin]
  have hcard_toric : Fintype.card (ToricRay σ₀) = m := by
    have h1 := hσ₀_simp.finrank_span
    rw [hspan, finrank_top, hfinV, Nat.card_eq_fintype_card] at h1; exact h1.symm
  obtain ⟨l, B, hB⟩ := hσ₀_reg.exists_basis_sum
  have hl0 : l = 0 := by
    have hmN : Module.finrank ℤ N = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hB_card := Module.finrank_eq_card_basis B
    rw [Fintype.card_sum, Fintype.card_fin, hcard_toric, hmN] at hB_card; omega
  subst hl0
  let R₀ : Finset Φ.Ray := Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ ⟨σ₀, hσ₀⟩)
  let R₁ : Finset Φ.Ray := Finset.univ \ R₀
  have hR₀_mem : ∀ ρ : Φ.Ray, ρ ∈ R₀ ↔ ρ.toCone ≤ ⟨σ₀, hσ₀⟩ := fun ρ ↦ by simp [R₀]
  have hdisj : Disjoint R₀ R₁ := Finset.disjoint_sdiff
  have hunion : R₀ ∪ R₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcover : ∀ ρ : Φ.Ray, ρ ∈ R₀ ∨ ρ ∈ R₁ := fun ρ ↦
    Finset.mem_union.1 (hunion ▸ Finset.mem_univ ρ)
  let e₀ : R₀ ≃ ToricRay σ₀ :=
    { toFun := fun ρ ↦ ρ.1.toToricRay Φ ⟨σ₀, hσ₀⟩ ((hR₀_mem ρ.1).1 ρ.2)
      invFun := fun r ↦ ⟨Fan.Ray.ofToricRay Φ ⟨σ₀, hσ₀⟩ r,
        (hR₀_mem _).2 (Fan.Ray.toCone_ofToricRay_le Φ ⟨σ₀, hσ₀⟩ r)⟩
      left_inv := fun ⟨ρ, hρ⟩ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
        rw [Fan.Ray.toCone_ofToricRay, Fan.Ray.toPointedCone_toToricRay])))
      right_inv := fun r ↦ ToricRay.toPointedCone_injective (by
        rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toCone_ofToricRay]) }
  let eSum : ToricRay σ₀ ⊕ Fin 0 ≃ R₀ := (Equiv.sumEmpty (ToricRay σ₀) (Fin 0)).trans e₀.symm
  let B₀ : Module.Basis R₀ ℤ N := B.reindex eSum
  have hB₀_apply : ∀ ρ : R₀, B₀ ρ = Φ.rayGenerator ρ.1 := fun ρ ↦ by
    have h1 : eSum.symm ρ = Sum.inl (e₀ ρ) := rfl
    rw [Module.Basis.reindex_apply, h1]
    have hgen := (isPrimitiveGenerator_iff_eq_primitiveGenerator Φ.lattice
      (Φ.isToricCone hσ₀) (e₀ ρ)).1 (hB (e₀ ρ))
    rw [hgen, ← Φ.rayGenerator_ofToricRay ⟨σ₀, hσ₀⟩ (e₀ ρ)]
    congr 1; apply Subtype.ext; apply Subtype.ext; rw [Fan.Ray.toCone_ofToricRay]
    exact Fan.Ray.toPointedCone_toToricRay Φ ρ.1 ⟨σ₀, hσ₀⟩ ((hR₀_mem ρ.1).1 ρ.2)
  have hR₀_card : R₀.card = m := by rw [← Fintype.card_coe, Fintype.card_congr e₀, hcard_toric]
  let eQ : (ℚ ⊗[ℤ] Φ.ToricPicardGroup) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
    LinearEquiv.baseChange ℤ ℚ _ _ (Φ.toricPicardEquivClassGroup hreg).toIntLinearEquiv
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) + m = Fintype.card Φ.Ray := by
    have h1 := Φ.finrank_rat_toricClassGroup_add_finrank_eq hcomp.hasSpanningRays
    have hmN : Module.finrank ℤ N = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [← eQ.finrank_eq, hmN, Nat.card_eq_fintype_card] at h1; exact h1
  have hR₁_card : R₁.card = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) := by
    have htot : R₀.card + R₁.card = Fintype.card Φ.Ray := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  let lam : Φ.Ray → R₀ → ℤ := fun ν ρ ↦ B₀.repr (-Φ.rayGenerator ν) ρ
  have hlam : ∀ ν ∈ R₁, i (Φ.rayGenerator ν) =
      -∑ ρ : R₀, (lam ν ρ : ℝ) • i (Φ.rayGenerator ρ.1) := fun ν _ ↦ by
    have hZ : Φ.rayGenerator ν = -∑ ρ : R₀, lam ν ρ • Φ.rayGenerator ρ.1 := by
      rw [← neg_neg (Φ.rayGenerator ν)]; congr 1
      conv_lhs => rw [← B₀.sum_repr (-Φ.rayGenerator ν)]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hB₀_apply ρ]
    rw [hZ, map_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  let L : Φ.Ray → ℤ := fun ν ↦ 1 + ∑ ρ : R₀, lam ν ρ
  obtain ⟨a₀, ha₀_pos, ha₀_sum⟩ := exists_positive_ray_relation Φ hcomp
  rw [finsum_eq_sum_of_fintype] at ha₀_sum
  let B₀ℝ : Module.Basis R₀ ℝ V := Φ.lattice.isBaseChange.basis B₀
  have hB₀ℝ_apply : ∀ ρ : R₀, B₀ℝ ρ = i (Φ.rayGenerator ρ.1) := fun ρ ↦ by
    rw [Φ.lattice.isBaseChange.basis_apply B₀ ρ, hB₀_apply ρ]; rfl
  have ha₀_R₀ : ∀ ρ : R₀, ∑ ν ∈ R₁, a₀ ν * (lam ν ρ : ℝ) = a₀ ρ.1 := fun ρ ↦ by
    have hsplit : (∑ μ : Φ.Ray, a₀ μ • i (Φ.rayGenerator μ)) =
        (∑ μ ∈ R₀, a₀ μ • i (Φ.rayGenerator μ)) + ∑ ν ∈ R₁, a₀ ν • i (Φ.rayGenerator ν) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hR₀_sum : (∑ μ ∈ R₀, a₀ μ • i (Φ.rayGenerator μ)) = ∑ μ : R₀, a₀ μ.1 • B₀ℝ μ := by
      rw [← Finset.sum_coe_sort R₀]; exact Finset.sum_congr rfl fun μ _ ↦ by rw [hB₀ℝ_apply μ]
    have hR₁_sum : (∑ ν ∈ R₁, a₀ ν • i (Φ.rayGenerator ν)) =
        -∑ μ : R₀, (∑ ν ∈ R₁, a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ := by
      calc (∑ ν ∈ R₁, a₀ ν • i (Φ.rayGenerator ν))
          = ∑ ν ∈ R₁, -(∑ μ : R₀, (a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ) :=
            Finset.sum_congr rfl fun ν hν ↦ by
              rw [hlam ν hν, smul_neg, Finset.smul_sum]; congr 1
              exact Finset.sum_congr rfl fun μ _ ↦ by rw [smul_smul, hB₀ℝ_apply μ]
        _ = -∑ ν ∈ R₁, ∑ μ : R₀, (a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ := by rw [Finset.sum_neg_distrib]
        _ = -∑ μ : R₀, ∑ ν ∈ R₁, (a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ := by rw [Finset.sum_comm]
        _ = -∑ μ : R₀, (∑ ν ∈ R₁, a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ := by
            congr 1; exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_smul.symm
    have h0 : B₀ℝ.repr ((∑ μ : R₀, a₀ μ.1 • B₀ℝ μ) -
        ∑ μ : R₀, (∑ ν ∈ R₁, a₀ ν * (lam ν μ : ℝ)) • B₀ℝ μ) ρ = 0 := by
      rw [show (∑ μ : R₀, a₀ μ.1 • B₀ℝ μ) - _ = 0 by
        rw [sub_eq_add_neg, ← hR₀_sum, ← hR₁_sum, ← hsplit, ha₀_sum], map_zero, Finsupp.zero_apply]
    simp only [map_sub, map_sum, map_smul, Finsupp.sub_apply, finsupp_finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul, B₀ℝ.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    linarith
  have hR₀_ne : R₀.Nonempty := Finset.card_pos.1 (by omega)
  have hR₁_pos : 1 ≤ R₁.card := by
    by_contra hlt; obtain ⟨ρ₀, hρ₀⟩ := hR₀_ne; have h0 := ha₀_R₀ ⟨ρ₀, hρ₀⟩
    rw [Finset.card_eq_zero.1 (by omega : R₁.card = 0), Finset.sum_empty] at h0
    linarith [ha₀_pos ρ₀]
  let S : ℝ := ∑ ν ∈ R₁, (L ν : ℝ) * a₀ ν
  have hS_eq : S = ∑ ρ : Φ.Ray, a₀ ρ := by
    calc S = ∑ ν ∈ R₁, (1 + ∑ ρ : R₀, (lam ν ρ : ℝ)) * a₀ ν :=
          Finset.sum_congr rfl fun ν _ ↦ by simp [L]
      _ = (∑ ν ∈ R₁, a₀ ν) + ∑ ν ∈ R₁, ∑ ρ : R₀, a₀ ν * (lam ν ρ : ℝ) := by
          simp_rw [add_mul, one_mul, Finset.sum_mul, mul_comm _ (a₀ _), Finset.sum_add_distrib]
      _ = (∑ ν ∈ R₁, a₀ ν) + ∑ ρ : R₀, a₀ ρ.1 := by
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ρ _ ↦ ha₀_R₀ ρ
      _ = (∑ ρ ∈ R₀, a₀ ρ) + ∑ ν ∈ R₁, a₀ ν := by rw [Finset.sum_coe_sort R₀, add_comm]
      _ = ∑ ρ : Φ.Ray, a₀ ρ := by rw [← Finset.sum_union hdisj, hunion]
  have hS_pos : 0 < S := by
    rw [hS_eq]; obtain ⟨ρ₀, _⟩ := hR₀_ne
    exact Finset.sum_pos (fun ρ _ ↦ ha₀_pos ρ) ⟨ρ₀, Finset.mem_univ ρ₀⟩
  let a : Φ.Ray → ℝ := fun ρ ↦ a₀ ρ / S
  have ha_pos : ∀ ρ, 0 < a ρ := fun ρ ↦ div_pos (ha₀_pos ρ) hS_pos
  have ha_R₀ : ∀ ρ : R₀, ∑ ν ∈ R₁, a ν * (lam ν ρ : ℝ) = a ρ.1 := fun ρ ↦ by
    simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, ha₀_R₀ ρ]
  have ha_norm : ∑ ν ∈ R₁, (L ν : ℝ) * a ν = 1 := by
    simp only [a, mul_div_assoc', ← Finset.sum_div]; exact div_self hS_pos.ne'
  obtain ⟨νStar, hνStar_mem, hL_νStar⟩ : ∃ ν ∈ R₁, 1 ≤ L ν := by
    by_contra hnot; push Not at hnot
    have hle : ∑ ν ∈ R₁, (L ν : ℝ) * a ν ≤ 0 := Finset.sum_nonpos fun ν hν ↦
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int.le_of_lt_add_one (hnot ν hν))
        (ha_pos ν).le
    linarith
  exact ⟨{
    σ₀ := σ₀, hσ₀ := hσ₀, R₀ := R₀, R₁ := R₁, hR₀_mem := hR₀_mem, hdisj := hdisj,
    hcover := hcover, hR₀_card := hR₀_card, hR₁_card := hR₁_card, hR₁_pos := hR₁_pos,
    lam := lam, hlam := hlam, L := L, hL := fun _ ↦ rfl, a := a, ha_pos := ha_pos,
    ha_R₀ := ha_R₀, ha_norm := ha_norm, νStar := νStar, hνStar_mem := hνStar_mem,
    hL_νStar := hL_νStar }⟩

end ConeAndRelation

/-! ### 2. Exact Height Identity and Coprimality Sufficiency -/

section HeightAndCoprimality

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private noncomputable def balancedX {Φ : Fan i} {m : ℕ} (D : BalancedFanData Φ m)
    (u : Φ.Ray → ℕ) (ρ : D.R₀) : ℝ :=
  ∏ ν ∈ D.R₁, (u ν : ℝ) ^ (D.lam ν ρ)

private lemma prod_balancedX_mul_prod_eq {Φ : Fan i} {m : ℕ} (D : BalancedFanData Φ m)
    {u : D.R₁ → ℕ} (hu : ∀ ν : D.R₁, 0 < u ν) :
    (∏ ρ : D.R₀, ∏ ν : D.R₁, (u ν : ℝ) ^ (D.lam ν.1 ρ)) * (∏ ν : D.R₁, (u ν : ℝ)) =
      ∏ ν : D.R₁, (u ν : ℝ) ^ (D.L ν.1) := by
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  have hu_ne : (u ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu ν).ne'
  rw [D.hL ν.1, zpow_add₀ hu_ne, zpow_one, mul_comm]; congr 1
  induction (Finset.univ : Finset D.R₀) using Finset.induction_on with
  | empty => simp
  | insert ρ s hρ ih => rw [Finset.prod_insert hρ, Finset.sum_insert hρ, zpow_add₀ hu_ne, ih]

private lemma toricTorsorHeight_eq_prod_zpow_of_balanced {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (D : BalancedFanData Φ m) {u : Φ.Ray → ℕ}
    (hu : ∀ ρ : Φ.Ray, 0 < u ρ)
    (hbal : ∀ ρ : D.R₀, (u ρ.1 : ℝ) ≤ balancedX D u ρ) :
    toricTorsorHeight Φ hreg hcomp u = ∏ ν ∈ D.R₁, (u ν : ℝ) ^ (D.L ν) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hunion : D.R₀ ∪ D.R₁ = Finset.univ := Finset.eq_univ_iff_forall.2 fun ρ ↦
    Finset.mem_union.2 (D.hcover ρ)
  rw [toricTorsorHeight_def, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  have hXpos : ∀ ρ : D.R₀, 0 < balancedX D u ρ := fun ρ ↦
    Finset.prod_pos fun ν _ ↦ zpow_pos (Nat.cast_pos.2 (hu ν)) _
  have hlogX : ∀ ρ : D.R₀,
      Real.log (balancedX D u ρ) = ∑ ν ∈ D.R₁, (D.lam ν ρ : ℝ) * Real.log (u ν : ℝ) := fun ρ ↦ by
    rw [balancedX, Real.log_prod fun ν _ ↦ (zpow_pos (Nat.cast_pos.2 (hu ν)) _).ne']
    exact Finset.sum_congr rfl fun ν _ ↦ Real.log_zpow _ _
  have hy_eq : (-∑ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ)) =
      ∑ ρ : D.R₀, (Real.log (balancedX D u ρ) - Real.log (u ρ.1 : ℝ)) •
        i (Φ.rayGenerator ρ.1) := by
    rw [← hunion, Finset.sum_union D.hdisj, neg_add]
    have hR₁ : -(∑ ν ∈ D.R₁, Real.log (u ν : ℝ) • i (Φ.rayGenerator ν)) =
        ∑ ρ : D.R₀, Real.log (balancedX D u ρ) • i (Φ.rayGenerator ρ.1) := by
      calc -(∑ ν ∈ D.R₁, Real.log (u ν : ℝ) • i (Φ.rayGenerator ν))
          = ∑ ν ∈ D.R₁, -(Real.log (u ν : ℝ) • i (Φ.rayGenerator ν)) := by
            rw [Finset.sum_neg_distrib]
        _ = ∑ ν ∈ D.R₁, ∑ ρ : D.R₀,
              ((D.lam ν ρ : ℝ) * Real.log (u ν : ℝ)) • i (Φ.rayGenerator ρ.1) :=
            Finset.sum_congr rfl fun ν hν ↦ by
              rw [D.hlam ν hν, smul_neg, neg_neg, Finset.smul_sum]
              exact Finset.sum_congr rfl fun ρ _ ↦ by rw [smul_smul, mul_comm]
        _ = ∑ ρ : D.R₀, ∑ ν ∈ D.R₁,
              ((D.lam ν ρ : ℝ) * Real.log (u ν : ℝ)) • i (Φ.rayGenerator ρ.1) := Finset.sum_comm
        _ = ∑ ρ : D.R₀, Real.log (balancedX D u ρ) • i (Φ.rayGenerator ρ.1) :=
            Finset.sum_congr rfl fun ρ _ ↦ by rw [← Finset.sum_smul, ← hlogX ρ]
    rw [hR₁, ← Finset.sum_coe_sort D.R₀, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ (sub_smul _ _ _).symm
  have hdiff_nn : ∀ ρ : D.R₀, 0 ≤ Real.log (balancedX D u ρ) - Real.log (u ρ.1 : ℝ) := fun ρ ↦
    sub_nonneg.2 (Real.log_le_log (Nat.cast_pos.2 (hu ρ.1)) (hbal ρ))
  have hyσ₀ : (-∑ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ)) ∈ D.σ₀ := by
    rw [hy_eq]
    exact Submodule.sum_mem D.σ₀ fun ρ _ ↦
      D.σ₀.smul_mem (hdiff_nn ρ) (Φ.rayGenerator_mem_of_le ((D.hR₀_mem ρ.1).1 ρ.2))
  obtain ⟨m', hm'⟩ := (Φ.canonicalSupportFunction hreg).exists_character D.σ₀ D.hσ₀
  have hm'_coe : ∀ (z : V) (hz : z ∈ D.σ₀),
      Φ.canonicalSupportFunction hreg ⟨z, Φ.subset_support D.hσ₀ hz⟩ =
        Φ.lattice.realCharacter m' z := fun z hz ↦ by
    simpa only [Fan.SupportFunction.toFun_eq_coe] using hm' z hz
  have hψ : Φ.canonicalSupportFunction hreg
      ⟨-∑ ρ : Φ.Ray, Real.log (u ρ : ℝ) • i (Φ.rayGenerator ρ),
        (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩ =
      ∑ ρ : D.R₀, (Real.log (balancedX D u ρ) - Real.log (u ρ.1 : ℝ)) := by
    change Φ.canonicalSupportFunction hreg ⟨_, Φ.subset_support D.hσ₀ hyσ₀⟩ = _
    rw [hm'_coe _ hyσ₀, hy_eq, map_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hval := hm'_coe (i (Φ.rayGenerator ρ.1))
      (Φ.rayGenerator_mem_of_le ((D.hR₀_mem ρ.1).1 ρ.2))
    rw [Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ.1] at hval
    rw [map_smul, smul_eq_mul, ← hval, mul_one]
  rw [hψ, Real.exp_sum]
  have hexp_eq : (∏ ρ : D.R₀, Real.exp (Real.log (balancedX D u ρ) - Real.log (u ρ.1 : ℝ))) =
      (∏ ρ : D.R₀, balancedX D u ρ) / ∏ ρ : D.R₀, (u ρ.1 : ℝ) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun ρ _ ↦ by
      rw [Real.exp_sub, Real.exp_log (hXpos ρ), Real.exp_log (Nat.cast_pos.2 (hu ρ.1))]
  have hprod_split : (∏ ρ : Φ.Ray, (u ρ : ℝ)) =
      (∏ ρ : D.R₀, (u ρ.1 : ℝ)) * ∏ ν ∈ D.R₁, (u ν : ℝ) := by
    rw [Finset.prod_coe_sort D.R₀ (fun ρ ↦ (u ρ : ℝ)), ← Finset.prod_union D.hdisj, hunion]
  have hden_ne : (∏ ρ : D.R₀, (u ρ.1 : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun ρ _ ↦ Nat.cast_pos.2 (hu ρ.1)).ne'
  rw [hexp_eq, hprod_split, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hden_ne]
  have h1 : (∏ ρ : D.R₀, balancedX D u ρ) =
      ∏ ρ : D.R₀, ∏ ν : D.R₁, (u ν.1 : ℝ) ^ (D.lam ν.1 ρ) :=
    Finset.prod_congr rfl fun ρ _ ↦ (Finset.prod_coe_sort D.R₁ _).symm
  rw [h1, ← Finset.prod_coe_sort D.R₁ (fun ν ↦ (u ν : ℝ)),
    ← Finset.prod_coe_sort D.R₁ (fun ν ↦ (u ν : ℝ) ^ (D.L ν))]
  exact prod_balancedX_mul_prod_eq D (u := fun ν : D.R₁ ↦ u ν.1) fun ν ↦ hu ν.1

private lemma mem_toricTorsorTuple_of_coprime {Φ : Fan i} {m : ℕ} (D : BalancedFanData Φ m)
    {u : Φ.Ray → ℕ} (hu : ∀ ρ : Φ.Ray, 0 < u ρ)
    (hpair : ∀ ν₁ ∈ D.R₁, ∀ ν₂ ∈ D.R₁, ν₁ ≠ ν₂ → Nat.Coprime (u ν₁) (u ν₂))
    (hcross : ∀ ρ ∈ D.R₀, Nat.Coprime (u ρ) (∏ ν ∈ D.R₁, u ν)) :
    u ∈ ToricTorsorTuple Φ := by
  refine (mem_toricTorsorTuple_iff Φ).2 ⟨hu, fun p hp ↦ ?_⟩
  by_cases hex : ∃ ν ∈ D.R₁, p ∣ u ν
  · obtain ⟨ν, hν, hpdvd⟩ := hex
    refine ⟨ν.toCone.1, ν.toCone.2, fun ρ hρdvd ↦ ?_⟩
    by_cases hρR₁ : ρ ∈ D.R₁
    · by_cases hEq : ρ = ν
      · subst hEq; exact le_rfl
      · exact absurd (hp.not_dvd_one ((hpair ρ hρR₁ ν hν hEq).gcd_eq_one ▸
          Nat.dvd_gcd hρdvd hpdvd)) id
    · have hcop := (hcross ρ ((D.hcover ρ).resolve_right hρR₁)).coprime_dvd_right
        (Finset.dvd_prod_of_mem u hν)
      exact absurd (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hρdvd hpdvd)) id
  · push Not at hex
    refine ⟨D.σ₀, D.hσ₀, fun ρ hρdvd ↦ ?_⟩
    exact (D.hR₀_mem ρ).1 ((D.hcover ρ).resolve_right fun hρR₁ ↦ hex ρ hρR₁ hρdvd)

end HeightAndCoprimality

/-! ### 3. Main Theorem: Asymptotic Lower Bound for `toricTorsorCount` -/

section MainLowerBound

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.1 h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hpb⟩ := ih h2; exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private lemma primeFactors_card_le_of_lt_two_pow {n k : ℕ} (hn : 0 < n) (hlt : n < 2 ^ k) :
    n.primeFactors.card ≤ k := by
  have hpow : 2 ^ n.primeFactors.card ≤ n :=
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt hpow hlt)).le

private lemma exists_prime_tail_bound (r : ℕ) :
    ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ S : Finset ℕ, (∀ p ∈ S, P₀ < p) →
      ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 / (100 * ((r : ℝ) + 1) ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  have htend := hsum.hasSum.tendsto_sum_nat
  set δ : ℝ := 1 / (100 * ((r : ℝ) + 1) ^ 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend δ (by positivity)
  refine ⟨max N₀ 2, le_max_right _ _, fun S hS ↦ ?_⟩
  let P₀ := max N₀ 2
  have hdisj : Disjoint (Finset.range (P₀ + 1)) S := Finset.disjoint_left.2 fun n hn hnS ↦ by
    have := Finset.mem_range.1 hn; have := hS n hnS; omega
  have hle_tsum : (∑ n ∈ Finset.range (P₀ + 1), (1 / (n : ℝ) ^ 2)) +
      ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ ∑' n : ℕ, (1 / (n : ℝ) ^ 2) := by
    rw [← Finset.sum_union hdisj]; exact hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  have hdist := hN₀ (P₀ + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hdist; linarith

private lemma zpow_bounds_of_dyadic {u k : ℕ} (hu₁ : 2 ^ k ≤ u) (hu₂ : u < 2 ^ (k + 1)) (z : ℤ) :
    (2 : ℝ) ^ ((z : ℝ) * (k : ℝ) - ((-z).toNat : ℝ)) ≤ (u : ℝ) ^ z ∧
      (u : ℝ) ^ z ≤ (2 : ℝ) ^ ((z : ℝ) * (k : ℝ) + (z.toNat : ℝ)) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (pow_pos two_pos _) hu₁)
  have h1 : (2 : ℝ) ^ k ≤ (u : ℝ) := by exact_mod_cast hu₁
  have h2 : (u : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hu₂.le
  rw [← Real.rpow_intCast (u : ℝ) z]
  rcases le_or_gt 0 z with hz | hz
  · have hpos : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    have hneg : ((-z).toNat : ℝ) = 0 := by exact_mod_cast Int.toNat_of_nonpos (neg_nonpos.2 hz)
    rw [hpos, hneg, sub_zero]
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ ((z : ℝ) * (k : ℝ)) = ((2 : ℝ) ^ k) ^ (z : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
        _ ≤ (u : ℝ) ^ (z : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by exact_mod_cast hz)
    · calc (u : ℝ) ^ (z : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (z : ℝ) :=
            Real.rpow_le_rpow hu_pos.le h2 (by exact_mod_cast hz)
        _ = (2 : ℝ) ^ ((z : ℝ) * (k : ℝ) + (z : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  · have hpos : (z.toNat : ℝ) = 0 := by exact_mod_cast Int.toNat_of_nonpos hz.le
    have hneg : ((-z).toNat : ℝ) = -(z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.2 hz.le)
    rw [hpos, hneg, add_zero, sub_neg_eq_add]
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ ((z : ℝ) * (k : ℝ) + (z : ℝ)) = ((2 : ℝ) ^ (k + 1)) ^ (z : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
        _ ≤ (u : ℝ) ^ (z : ℝ) := Real.rpow_le_rpow_of_nonpos hu_pos h2 (by exact_mod_cast hz.le)
    · calc (u : ℝ) ^ (z : ℝ) ≤ ((2 : ℝ) ^ k) ^ (z : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by exact_mod_cast hz.le)
        _ = (2 : ℝ) ^ ((z : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]

private lemma eventually_lin_log_le_mul_rpow {α A C D : ℝ} (hα : 0 < α) (hD : 0 < D) :
    ∀ᶠ B : ℝ in Filter.atTop, A * Real.log B + C ≤ D * B ^ α := by
  have hdiv : Filter.Tendsto (fun B : ℝ ↦ Real.log B / B ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hBα : Filter.Tendsto (fun B : ℝ ↦ B ^ α) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hα
  have h1 : ∀ᶠ B : ℝ in Filter.atTop, Real.log B / B ^ α < (D / 2) / (|A| + 1) :=
    hdiv.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ B : ℝ in Filter.atTop, C ≤ (D / 2) * B ^ α :=
    (hBα.const_mul_atTop (by positivity : 0 < D / 2)).eventually_ge_atTop C
  filter_upwards [h1, h2, Filter.eventually_gt_atTop (1 : ℝ)] with B h1B h2B hB1
  have hBα_pos : 0 < B ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB1.le
  have hlt : Real.log B < ((D / 2) / (|A| + 1)) * B ^ α := (div_lt_iff₀ hBα_pos).1 h1B
  have hA : A * Real.log B ≤ (|A| + 1) * Real.log B :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hlog_nn
  have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ |A| + 1)
  have hcancel : (|A| + 1) * ((D / 2) / (|A| + 1)) = D / 2 := mul_div_cancel₀ _ (by positivity)
  nlinarith

private noncomputable def boxComp {Φ : Fan i} [DecidableEq Φ.Ray] {m : ℕ} (D : BalancedFanData Φ m)
    (u₁ : D.R₁ → ℕ) : Finset (D.R₀ → ℕ) :=
  Fintype.piFinset fun ρ : D.R₀ ↦
    let X : ℝ := ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.lam ν.1 ρ)
    (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter fun n ↦ Nat.Coprime n (∏ ν : D.R₁, u₁ ν)

/-- Per-box lower bound: for a single dyadic exponent tuple `k : D.R₁ → ℕ`, there exists a subset
`Good` of pairwise coprime tuples in `∏ ν, apDyadic Q₀ (k ν)` whose coprime completions in `D.R₀`
have total cardinality at least `c₂ * B`. -/
private lemma exists_single_box_good_and_comp_ge {Φ : Fan i} [DecidableEq Φ.Ray] {m : ℕ}
    (D : BalancedFanData Φ m)
    {P₀ Q₀ : ℕ} (hQ₀_ge2 : 2 ≤ Q₀)
    (hQ₀_dvd : ∀ p : ℕ, p.Prime → p ≤ P₀ → p ∣ Q₀)
    (hQ₀_cop : ∀ p : ℕ, p.Prime → P₀ < p → Nat.Coprime p Q₀)
    (htail : ∀ S : Finset ℕ, (∀ p ∈ S, P₀ < p) →
      ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 / (100 * ((D.R₁.card : ℝ) + 1) ^ 2))
    {B T α ε aMin aMax Λsum cH cN cX : ℝ} {C₀ Cneg ΛnegMax : ℕ}
    (hB1 : 1 < B) (hT_pos : 0 < T) (hα_eq : α = aMin / 2)
    (haMin_pos : 0 < aMin) (haMin_le : ∀ ρ : Φ.Ray, aMin ≤ D.a ρ) (haMax_ge : aMin ≤ aMax)
    (hε_eq : ε = aMin / (4 * Λsum)) (hΛsum_ge : 1 ≤ Λsum)
    (hΛsum_def : Λsum = 1 + ∑ ρ : D.R₀, ∑ ν ∈ D.R₁, |(D.lam ν ρ : ℝ)|)
    (hCneg_def : Cneg = ∑ ν ∈ D.R₁, (-D.L ν).toNat)
    (hΛneg_def : ΛnegMax = ∑ ρ : D.R₀, ∑ ν ∈ D.R₁, (-D.lam ν ρ).toNat)
    (hcH_def : cH = (2 : ℝ) ^ (-((C₀ : ℝ) + (D.L D.νStar : ℝ) + (Cneg : ℝ))))
    (hcN_def : cN = (2 : ℝ) ^ (-(C₀ : ℝ) * α) / (2 * (Q₀ : ℝ)))
    (hcX_def : cX = (2 : ℝ) ^ (-(C₀ : ℝ) * α - (ΛnegMax : ℝ)))
    (htwo_TC₀ : (2 : ℝ) ^ (T + (C₀ : ℝ)) = B)
    (htwo_Tα : (2 : ℝ) ^ (T * α) = (2 : ℝ) ^ (-(C₀ : ℝ) * α) * B ^ α)
    (hcN_ge1 : 1 ≤ cN * B ^ α)
    (hsmall_B : 2 * ((D.R₁.card : ℝ) ^ 2) * ((aMax + 2 * ε) / Real.log 2) * Real.log B +
      4 * ((D.R₁.card : ℝ) ^ 2) ≤ (cN / 16) * B ^ α)
    (hcomp_B : 2 * (D.R₁.card : ℝ) * ((aMax + 2 * ε) / Real.log 2) * Real.log B +
      (1 + 4 * (D.R₁.card : ℝ)) ≤ (cX / 8) * B ^ α)
    (hlogQ₀ : Real.log (4 * (Q₀ : ℝ)) / Real.log 2 ≤ T * α)
    (k : D.R₁ → ℕ)
    (hk_close : ∀ ν : D.R₁, |((k ν : ℝ) / T) - D.a ν.1| ≤ 2 * ε)
    (hk_hi : ∀ ν : D.R₁, (k ν : ℝ) ≤ ((aMax + 2 * ε) / Real.log 2) * Real.log B)
    (hLk_lo : T - (D.L D.νStar : ℝ) < ∑ ν : D.R₁, (D.L ν.1 : ℝ) * (k ν : ℝ)) :
    ∃ Good ⊆ Fintype.piFinset (fun ν : D.R₁ ↦ apDyadic Q₀ (k ν)),
      (∀ u₁ ∈ Good, Pairwise (fun ν₁ ν₂ : D.R₁ ↦ Nat.Coprime (u₁ ν₁) (u₁ ν₂))) ∧
      ((1 / 2) * (1 / (2 * (Q₀ : ℝ)) ^ D.R₁.card) * (1 / 4) ^ m *
        (cH / (2 : ℝ) ^ D.R₁.card)) * B ≤ ∑ u₁ ∈ Good, ((boxComp D u₁).card : ℝ) := by
  set r : ℕ := D.R₁.card
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_q : ε ≤ aMin / 4 := by
    rw [hε_eq]; exact div_le_div_of_nonneg_left haMin_pos.le (by norm_num) (by linarith)
  have hk_lo : ∀ ν : D.R₁, T * α ≤ (k ν : ℝ) := fun ν ↦ by
    have h1 := (abs_le.1 (hk_close ν)).1
    have h3 := (le_div_iff₀ hT_pos).1 (show D.a ν.1 - 2 * ε ≤ (k ν : ℝ) / T by linarith)
    have h4 : α ≤ D.a ν.1 - 2 * ε := by rw [hα_eq]; linarith [hε_q, haMin_le ν.1]
    exact (mul_le_mul_of_nonneg_left h4 hT_pos.le).trans (by linarith)
  have hside_ge : ∀ ν : D.R₁, (2 ^ (k ν) : ℝ) / (2 * (Q₀ : ℝ)) ≤ ((apDyadic Q₀ (k ν)).card : ℝ) :=
    fun ν ↦ card_apDyadic_ge hQ₀_ge2 (by
      have hpow : (4 * (Q₀ : ℝ)) ≤ (2 : ℝ) ^ (k ν) :=
        calc (4 * (Q₀ : ℝ)) = (2 : ℝ) ^ (Real.log (4 * (Q₀ : ℝ)) / Real.log 2) := by
              rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2_pos.ne',
                Real.exp_log (by positivity)]
          _ ≤ (2 : ℝ) ^ (k ν : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (hlogQ₀.trans (hk_lo ν))
          _ = (2 : ℝ) ^ (k ν) := Real.rpow_natCast _ _
      exact_mod_cast hpow)
  let Nmin : ℕ := ⌊cN * B ^ α⌋₊
  let Kmax : ℕ := ⌊((aMax + 2 * ε) / Real.log 2) * Real.log B + 1⌋₊
  have hNmin_pos : 0 < Nmin := Nat.floor_pos.2 hcN_ge1
  have hNmin_le : ∀ ν : D.R₁, Nmin ≤ (apDyadic Q₀ (k ν)).card := fun ν ↦ by
    have hpow : (2 : ℝ) ^ (T * α) ≤ (2 : ℝ) ^ (k ν) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (hk_lo ν)
    rw [htwo_Tα] at hpow
    have h2 : cN * B ^ α ≤ (2 ^ (k ν) : ℝ) / (2 * (Q₀ : ℝ)) := by
      rw [hcN_def, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hpow (by positivity)
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ cN * B ^ α)).trans (h2.trans (hside_ge ν))
  have hsmall_k : 2 * ((Fintype.card D.R₁ : ℝ) ^ 2) * ((Kmax : ℝ) + 1) / (Nmin : ℝ) ≤ 1 / 8 := by
    rw [Fintype.card_coe, div_le_iff₀ (Nat.cast_pos.2 hNmin_pos)]
    have hK_le : (Kmax : ℝ) + 1 ≤ ((aMax + 2 * ε) / Real.log 2) * Real.log B + 2 := by
      have haMax_nn : 0 ≤ aMax := le_trans haMin_pos.le haMax_ge
      have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB1.le
      linarith [Nat.floor_le (by positivity : 0 ≤ ((aMax + 2 * ε) / Real.log 2) * Real.log B + 1)]
    have hfloor_half : cN * B ^ α / 2 ≤ (Nmin : ℝ) := by
      by_cases h2 : cN * B ^ α < 2
      · linarith [show (1 : ℝ) ≤ (Nmin : ℝ) by exact_mod_cast hNmin_pos]
      · push Not at h2; linarith [Nat.sub_one_lt_floor (cN * B ^ α)]
    have hnum : 2 * ((r : ℝ) ^ 2) * ((Kmax : ℝ) + 1) ≤ (cN / 16) * B ^ α :=
      (mul_le_mul_of_nonneg_left hK_le (by positivity)).trans (by linarith)
    linarith
  obtain ⟨Good, hGsub, hGprop, hGood_card⟩ := exists_good_dyadic_box_tuples hQ₀_ge2 hQ₀_dvd hQ₀_cop
    (by rw [Fintype.card_coe]; exact htail) hNmin_pos hNmin_le
    (fun ν ↦ Nat.le_floor (by linarith [hk_hi ν])) hsmall_k
  refine ⟨Good, hGsub, fun u₁ hu₁ ↦ (hGprop u₁ hu₁).1, ?_⟩
  have hBox_card_ge : (1 / (2 * (Q₀ : ℝ)) ^ r) * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ) ≤
      ((Fintype.piFinset fun ν : D.R₁ ↦ apDyadic Q₀ (k ν)).card : ℝ) := by
    rw [show ((Fintype.piFinset fun ν : D.R₁ ↦ apDyadic Q₀ (k ν)).card : ℝ) =
      ∏ ν : D.R₁, ((apDyadic Q₀ (k ν)).card : ℝ) by exact_mod_cast Fintype.card_piFinset _]
    calc (1 / (2 * (Q₀ : ℝ)) ^ r) * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)
        = ∏ ν : D.R₁, ((2 ^ (k ν) : ℝ) / (2 * (Q₀ : ℝ))) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            one_div, inv_mul_eq_div]
      _ ≤ ∏ ν : D.R₁, ((apDyadic Q₀ (k ν)).card : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ν _ ↦ hside_ge ν
  have hcH_pos : 0 < cH := by rw [hcH_def]; exact Real.rpow_pos_of_pos two_pos _
  have hcX_pos : 0 < cX := by rw [hcX_def]; exact Real.rpow_pos_of_pos two_pos _
  have hBα_pos : 0 < B ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hComp_ge : ∀ u₁ ∈ Good,
      (1 / 4) ^ m * (cH * B / ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ))) ≤
        ((boxComp D u₁).card : ℝ) := fun u₁ hu₁ ↦ by
    have hu₁Box := hGsub hu₁
    have hrecip := (hGprop u₁ hu₁).2
    have hu₁_dyad : ∀ ν : D.R₁, 2 ^ (k ν) ≤ u₁ ν ∧ u₁ ν < 2 ^ (k ν + 1) :=
      fun ν ↦ let h := mem_apDyadic_iff.1 (Fintype.mem_piFinset.1 hu₁Box ν); ⟨h.1, h.2.1⟩
    have hM_pos : 0 < ∏ ν : D.R₁, u₁ ν :=
      Finset.prod_pos fun ν _ ↦ lt_of_lt_of_le (pow_pos two_pos _) (hu₁_dyad ν).1
    have hM_pf : ((∏ ν : D.R₁, u₁ ν).primeFactors.card : ℝ) ≤
        (r : ℝ) * (((aMax + 2 * ε) / Real.log 2) * Real.log B + 2) := by
      have hlt : ∏ ν : D.R₁, u₁ ν < 2 ^ (∑ ν : D.R₁, (k ν + 1)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        let ν₀ : D.R₁ := ⟨D.νStar, D.hνStar_mem⟩
        rw [← Finset.mul_prod_erase Finset.univ u₁ (Finset.mem_univ ν₀),
          ← Finset.mul_prod_erase Finset.univ (fun ν ↦ 2 ^ (k ν + 1)) (Finset.mem_univ ν₀)]
        exact Nat.mul_lt_mul_of_lt_of_le (hu₁_dyad ν₀).2
          (Finset.prod_le_prod fun ν _ ↦ (hu₁_dyad ν).2.le)
          (Finset.prod_pos fun _ _ ↦ pow_pos two_pos _)
      have hcast : ((∏ ν : D.R₁, u₁ ν).primeFactors.card : ℝ) ≤ ∑ ν : D.R₁, ((k ν : ℝ) + 1) := by
        exact_mod_cast primeFactors_card_le_of_lt_two_pow hM_pos hlt
      calc ((∏ ν : D.R₁, u₁ ν).primeFactors.card : ℝ)
          ≤ ∑ _ν : D.R₁, (((aMax + 2 * ε) / Real.log 2) * Real.log B + 2) :=
            hcast.trans (Finset.sum_le_sum fun ν _ ↦ by linarith [hk_hi ν])
        _ = (r : ℝ) * (((aMax + 2 * ε) / Real.log 2) * Real.log B + 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    let Xof (ρ : D.R₀) : ℝ := ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.lam ν.1 ρ)
    have hX_ge : ∀ ρ : D.R₀, cX * B ^ α ≤ Xof ρ := fun ρ ↦ by
      have hlam_lo : T * α ≤ ∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * (k ν : ℝ) := by
        have heq : (∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * ((k ν : ℝ) / T)) - D.a ρ.1 =
            ∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * (((k ν : ℝ) / T) - D.a ν.1) := by
          rw [← D.ha_R₀ ρ, ← Finset.sum_coe_sort D.R₁, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hdiff : |(∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * ((k ν : ℝ) / T)) - D.a ρ.1| ≤ aMin / 2 := by
          rw [heq]
          calc |∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * (((k ν : ℝ) / T) - D.a ν.1)|
              ≤ ∑ ν : D.R₁, |(D.lam ν.1 ρ : ℝ)| * (2 * ε) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk_close ν) (abs_nonneg _))
            _ ≤ Λsum * (2 * ε) := by
                rw [← Finset.sum_mul, Finset.sum_coe_sort D.R₁ (fun ν ↦ |(D.lam ν ρ : ℝ)|)]
                have hle := Finset.single_le_sum
                  (f := fun ρ' : D.R₀ ↦ ∑ ν ∈ D.R₁, |(D.lam ν ρ' : ℝ)|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ρ)
                exact mul_le_mul_of_nonneg_right (by linarith [hΛsum_def, hle]) (by positivity)
            _ = aMin / 2 := by rw [hε_eq]; field_simp [show Λsum ≠ 0 by linarith]; ring
        have hge : α ≤ ∑ ν : D.R₁, (D.lam ν.1 ρ : ℝ) * ((k ν : ℝ) / T) := by
          rw [hα_eq]; linarith [(abs_le.1 hdiff).1, haMin_le ρ.1]
        have hmul := mul_le_mul_of_nonneg_left hge hT_pos.le
        rw [Finset.mul_sum] at hmul
        exact hmul.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hT_pos.ne'])
      have hΛ_le : (∑ ν : D.R₁, ((-D.lam ν.1 ρ).toNat : ℝ)) ≤ (ΛnegMax : ℝ) := by
        exact_mod_cast (by
          rw [hΛneg_def, Finset.sum_coe_sort D.R₁ (fun ν ↦ (-D.lam ν ρ).toNat)]
          exact Finset.single_le_sum (f := fun ρ' : D.R₀ ↦ ∑ ν ∈ D.R₁, (-D.lam ν ρ').toNat)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ) : _ ≤ ΛnegMax)
      calc cX * B ^ α = (2 : ℝ) ^ (T * α - (ΛnegMax : ℝ)) := by
            rw [show T * α - (ΛnegMax : ℝ) = -(ΛnegMax : ℝ) + T * α by ring,
              Real.rpow_add two_pos, htwo_Tα, hcX_def, ← mul_assoc, ← Real.rpow_add two_pos]
            congr 2; ring
        _ ≤ ∏ ν : D.R₁, (2 : ℝ) ^ ((D.lam ν.1 ρ : ℝ) * (k ν : ℝ) - ((-D.lam ν.1 ρ).toNat : ℝ)) := by
            rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_sub_distrib]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ ≤ Xof ρ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.rpow_pos_of_pos two_pos _).le) fun ν _ ↦
              (zpow_bounds_of_dyadic (hu₁_dyad ν).1 (hu₁_dyad ν).2 (D.lam ν.1 ρ)).1
    have hComp_prod : (1 / 4) ^ m * (∏ ρ : D.R₀, Xof ρ) ≤ ((boxComp D u₁).card : ℝ) := by
      have hcard_eq : ((boxComp D u₁).card : ℝ) =
          ∏ ρ : D.R₀, (((Finset.Ioc ⌊Xof ρ / 2⌋₊ ⌊Xof ρ⌋₊).filter
            (fun n ↦ Nat.Coprime n (∏ ν : D.R₁, u₁ ν))).card : ℝ) := by
        simp only [boxComp]; exact_mod_cast Fintype.card_piFinset _
      rw [hcard_eq]
      calc (1 / 4) ^ m * (∏ ρ : D.R₀, Xof ρ) = ∏ ρ : D.R₀, ((1 / 4) * Xof ρ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              D.hR₀_card]
        _ ≤ ∏ ρ : D.R₀, _ := Finset.prod_le_prod₀ (fun ρ _ ↦ by linarith [hX_ge ρ]) fun ρ _ ↦ by
            have hXnn : 0 ≤ Xof ρ := le_trans (by positivity) (hX_ge ρ)
            have h1 := card_Ioc_filter_coprime_ge hM_pos hXnn
            have hmul : Xof ρ / 2 * (3 / 4) ≤
                Xof ρ / 2 * (1 - ∑ p ∈ (∏ ν : D.R₁, u₁ ν).primeFactors, (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            linarith [hX_ge ρ]
    have hprodX_ge : cH * B / ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)) ≤
        ∏ ρ : D.R₀, Xof ρ := by
      have hH_lo : cH * B ≤ ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.L ν.1) := by
        have hCneg : ∑ ν : D.R₁, ((-D.L ν.1).toNat : ℝ) = (Cneg : ℝ) := by
          rw [hCneg_def, Finset.sum_coe_sort D.R₁ (fun ν ↦ ((-D.L ν).toNat : ℝ))]; push_cast; rfl
        calc cH * B = (2 : ℝ) ^ (T - (D.L D.νStar : ℝ) - (Cneg : ℝ)) := by
              rw [← htwo_TC₀, hcH_def, ← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ ∏ ν : D.R₁, (2 : ℝ) ^ ((D.L ν.1 : ℝ) * (k ν : ℝ) - ((-D.L ν.1).toNat : ℝ)) := by
              rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_sub_distrib, hCneg]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ ≤ ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.L ν.1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (Real.rpow_pos_of_pos two_pos _).le) fun ν _ ↦
                (zpow_bounds_of_dyadic (hu₁_dyad ν).1 (hu₁_dyad ν).2 (D.L ν.1)).1
      have hprod_u_le : (∏ ν : D.R₁, (u₁ ν : ℝ)) ≤ (2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ) := by
        calc (∏ ν : D.R₁, (u₁ ν : ℝ)) ≤ ∏ ν : D.R₁, (2 * (2 ^ (k ν) : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun ν _ ↦ by
                have h1 : (u₁ ν : ℝ) ≤ (2 ^ (k ν + 1) : ℝ) := by exact_mod_cast (hu₁_dyad ν).2.le
                simpa [pow_succ, mul_comm] using h1
          _ = (2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [div_le_iff₀ (by positivity)]
      have hprod_id := prod_balancedX_mul_prod_eq D fun ν ↦
        lt_of_lt_of_le (pow_pos two_pos _) (hu₁_dyad ν).1
      calc cH * B ≤ (∏ ρ : D.R₀, Xof ρ) * (∏ ν : D.R₁, (u₁ ν : ℝ)) := hprod_id ▸ hH_lo
        _ ≤ (∏ ρ : D.R₀, Xof ρ) * ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_u_le
              (Finset.prod_nonneg fun ρ _ ↦ le_trans (by positivity) (hX_ge ρ))
    exact (mul_le_mul_of_nonneg_left hprodX_ge (by positivity)).trans hComp_prod
  have hPpos : 0 < ∏ ν : D.R₁, (2 ^ (k ν) : ℝ) := Finset.prod_pos fun _ _ ↦ pow_pos two_pos _
  calc ((1 / 2) * (1 / (2 * (Q₀ : ℝ)) ^ r) * (1 / 4) ^ m * (cH / (2 : ℝ) ^ r)) * B
      = ((1 / 2) * ((1 / (2 * (Q₀ : ℝ)) ^ r) * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ))) *
          ((1 / 4) ^ m * (cH * B / ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)))) := by
        field_simp [hPpos.ne']
    _ ≤ (Good.card : ℝ) *
          ((1 / 4) ^ m * (cH * B / ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ∑ _u₁ ∈ Good, ((1 / 4) ^ m * (cH * B / ((2 : ℝ) ^ r * ∏ ν : D.R₁, (2 ^ (k ν) : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u₁ ∈ Good, ((boxComp D u₁).card : ℝ) := Finset.sum_le_sum hComp_ge

private lemma sigma_card_le_toricTorsorCount {Φ : Fan i} [DecidableEq Φ.Ray] (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (D : BalancedFanData Φ m)
    {Q₀ C₀ : ℕ} {B T : ℝ}
    (hC₀_def : C₀ = ∑ ν ∈ D.R₁, (D.L ν).toNat)
    (htwo_TC₀ : (2 : ℝ) ^ (T + (C₀ : ℝ)) = B)
    (Kbox : Finset ((D.R₁.erase D.νStar) → ℕ))
    (extendK : ((D.R₁.erase D.νStar) → ℕ) → D.R₁ → ℕ)
    (hextend_ne : ∀ k' (μ : D.R₁.erase D.νStar),
      extendK k' ⟨μ.1, Finset.mem_of_mem_erase μ.2⟩ = k' μ)
    (hLk_hi : ∀ k' ∈ Kbox, ∑ ν : D.R₁, (D.L ν.1 : ℝ) * (extendK k' ν : ℝ) ≤ T)
    (GoodOf : ((D.R₁.erase D.νStar) → ℕ) → Finset (D.R₁ → ℕ))
    (hGoodSub : ∀ k' ∈ Kbox, GoodOf k' ⊆ Fintype.piFinset fun ν : D.R₁ ↦ apDyadic Q₀ (extendK k' ν))
    (hGoodPair : ∀ k' ∈ Kbox, ∀ u₁ ∈ GoodOf k',
      Pairwise fun ν₁ ν₂ : D.R₁ ↦ Nat.Coprime (u₁ ν₁) (u₁ ν₂)) :
    (∑ k' ∈ Kbox, ∑ u₁ ∈ GoodOf k', ((boxComp D u₁).card : ℝ)) ≤
      (toricTorsorCount Φ hreg hcomp B : ℝ) := by
  classical
  let combine (u₀ : D.R₀ → ℕ) (u₁ : D.R₁ → ℕ) (ρ : Φ.Ray) : ℕ :=
    if h : ρ ∈ D.R₀ then u₀ ⟨ρ, h⟩ else u₁ ⟨ρ, (D.hcover ρ).resolve_left h⟩
  let Total := Kbox.sigma fun k' ↦ (GoodOf k').sigma fun u₁ ↦ boxComp D u₁
  have hmem : ∀ x ∈ Total, combine x.2.2 x.2.1 ∈ ToricTorsorTuple Φ ∧
      toricTorsorHeight Φ hreg hcomp (combine x.2.2 x.2.1) ≤ B := by
    rintro ⟨k', u₁, u₀⟩ hx
    rcases Finset.mem_sigma.1 hx with ⟨hk', hx2⟩
    rcases Finset.mem_sigma.1 hx2 with ⟨hu₁, hu₀⟩
    have hu₁Box := hGoodSub k' hk' hu₁
    have hpair := hGoodPair k' hk' u₁ hu₁
    have hu₁_dyad : ∀ ν : D.R₁, 2 ^ (extendK k' ν) ≤ u₁ ν ∧ u₁ ν < 2 ^ (extendK k' ν + 1) :=
      fun ν ↦ let h := mem_apDyadic_iff.1 (Fintype.mem_piFinset.1 hu₁Box ν); ⟨h.1, h.2.1⟩
    have hcomb_R₀ : ∀ ρ : D.R₀, combine u₀ u₁ ρ.1 = u₀ ρ := fun ρ ↦ by
      dsimp only [combine]; split_ifs with h
      · rfl
      · exact absurd ρ.2 h
    have hcomb_R₁ : ∀ ν : D.R₁, combine u₀ u₁ ν.1 = u₁ ν := fun ν ↦ by
      dsimp only [combine]; split_ifs with h
      · exact absurd h (Finset.disjoint_right.1 D.hdisj ν.2)
      · rfl
    have hu₀_mem : ∀ ρ : D.R₀,
        u₀ ρ ∈ (Finset.Ioc ⌊(∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.lam ν.1 ρ)) / 2⌋₊
          ⌊∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.lam ν.1 ρ)⌋₊).filter
          fun n ↦ Nat.Coprime n (∏ ν : D.R₁, u₁ ν) := fun ρ ↦ by
      have h := Fintype.mem_piFinset.1 (by simpa only [boxComp] using hu₀) ρ
      exact h
    have hpos_all : ∀ ρ : Φ.Ray, 0 < combine u₀ u₁ ρ := fun ρ ↦ by
      by_cases hρ : ρ ∈ D.R₀
      · rw [show combine u₀ u₁ ρ = u₀ ⟨ρ, hρ⟩ from hcomb_R₀ ⟨ρ, hρ⟩]
        exact lt_of_le_of_lt (Nat.zero_le _)
          (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hu₀_mem _)).1).1
      · have hρ₁ := (D.hcover ρ).resolve_left hρ
        rw [show combine u₀ u₁ ρ = u₁ ⟨ρ, hρ₁⟩ from hcomb_R₁ ⟨ρ, hρ₁⟩]
        exact lt_of_lt_of_le (pow_pos two_pos _) (hu₁_dyad ⟨ρ, hρ₁⟩).1
    have htorsor : combine u₀ u₁ ∈ ToricTorsorTuple Φ :=
      mem_toricTorsorTuple_of_coprime D hpos_all
        (fun ν₁ hν₁ ν₂ hν₂ hne ↦ by
          rw [hcomb_R₁ ⟨ν₁, hν₁⟩, hcomb_R₁ ⟨ν₂, hν₂⟩]
          exact hpair fun h ↦ hne (congrArg Subtype.val h))
        (fun ρ hρ ↦ by
          rw [hcomb_R₀ ⟨ρ, hρ⟩, ← Finset.prod_coe_sort D.R₁,
            Finset.prod_congr rfl fun ν _ ↦ hcomb_R₁ ν]
          exact (Finset.mem_filter.1 (hu₀_mem ⟨ρ, hρ⟩)).2)
    have hbal : ∀ ρ : D.R₀, (combine u₀ u₁ ρ.1 : ℝ) ≤ balancedX D (combine u₀ u₁) ρ := fun ρ ↦ by
      rw [hcomb_R₀ ρ, balancedX, ← Finset.prod_coe_sort D.R₁,
        Finset.prod_congr rfl fun ν _ ↦ by rw [hcomb_R₁ ν]]
      have hle := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hu₀_mem ρ)).1).2
      have hXpos : 0 ≤ ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.lam ν.1 ρ) := Finset.prod_nonneg fun ν _ ↦
        (zpow_pos (Nat.cast_pos.2 (lt_of_lt_of_le (pow_pos two_pos _) (hu₁_dyad ν).1)) _).le
      exact (by exact_mod_cast hle : (u₀ ρ : ℝ) ≤ _).trans (Nat.floor_le hXpos)
    refine ⟨htorsor, ?_⟩
    rw [toricTorsorHeight_eq_prod_zpow_of_balanced hreg hcomp D hpos_all hbal,
      ← Finset.prod_coe_sort D.R₁]
    have hC₀_cast : ∑ ν : D.R₁, ((D.L ν.1).toNat : ℝ) = (C₀ : ℝ) := by
      rw [hC₀_def, Finset.sum_coe_sort D.R₁ (fun ν ↦ ((D.L ν).toNat : ℝ))]; push_cast; rfl
    calc (∏ ν : D.R₁, (combine u₀ u₁ ν.1 : ℝ) ^ (D.L ν.1))
        = ∏ ν : D.R₁, (u₁ ν : ℝ) ^ (D.L ν.1) := Finset.prod_congr rfl fun ν _ ↦ by rw [hcomb_R₁ ν]
      _ ≤ ∏ ν : D.R₁, (2 : ℝ) ^ ((D.L ν.1 : ℝ) * (extendK k' ν : ℝ) + ((D.L ν.1).toNat : ℝ)) :=
          Finset.prod_le_prod₀ (fun ν _ ↦ (zpow_pos (Nat.cast_pos.2 (lt_of_lt_of_le
            (pow_pos two_pos _) (hu₁_dyad ν).1)) _).le) fun ν _ ↦
            (zpow_bounds_of_dyadic (hu₁_dyad ν).1 (hu₁_dyad ν).2 (D.L ν.1)).2
      _ = (2 : ℝ) ^ ((∑ ν : D.R₁, (D.L ν.1 : ℝ) * (extendK k' ν : ℝ)) + (C₀ : ℝ)) := by
          rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_add_distrib, hC₀_cast]
      _ ≤ (2 : ℝ) ^ (T + (C₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hLk_hi k' hk'])
      _ = B := htwo_TC₀
  have hinj : Set.InjOn (fun x : Σ _k' : (D.R₁.erase D.νStar) → ℕ, Σ _u₁ : D.R₁ → ℕ, (D.R₀ → ℕ) ↦
      combine x.2.2 x.2.1) (Total : Set _) := by
    rintro ⟨k₁', u₁, u₀⟩ hx₁ ⟨k₂', v₁, v₀⟩ hx₂ hEq
    have hu₀ : u₀ = v₀ := funext fun ρ ↦ by
      have h := congrFun hEq ρ.1
      simp only [combine, ρ.2, ↓reduceDIte] at h
      exact h
    have hu₁ : u₁ = v₁ := funext fun ν ↦ by
      have h := congrFun hEq ν.1; have hnot := Finset.disjoint_right.1 D.hdisj ν.2
      simp only [combine, hnot, ↓reduceDIte] at h
      exact h
    have hk' : k₁' = k₂' := funext fun μ ↦ by
      rcases Finset.mem_sigma.1 hx₁ with ⟨hk₁, hx₁'⟩
      rcases Finset.mem_sigma.1 hx₂ with ⟨hk₂, hx₂'⟩
      let ν : D.R₁ := ⟨μ.1, Finset.mem_of_mem_erase μ.2⟩
      have hm1 := mem_apDyadic_iff.1 (Fintype.mem_piFinset.1
        (hGoodSub k₁' hk₁ (Finset.mem_sigma.1 hx₁').1) ν)
      have hm2 := mem_apDyadic_iff.1 (Fintype.mem_piFinset.1
        (hGoodSub k₂' hk₂ (Finset.mem_sigma.1 hx₂').1) ν)
      dsimp only at hm1 hm2
      rw [hu₁, hextend_ne k₁' μ] at hm1; rw [hextend_ne k₂' μ] at hm2
      by_contra hneq; rcases lt_or_gt_of_ne hneq with hlt | hlt
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt); omega
      · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt); omega
    subst hk'; subst hu₁; subst hu₀; rfl
  have hcard_eq : (Total.card : ℝ) = ∑ k' ∈ Kbox, ∑ u₁ ∈ GoodOf k', ((boxComp D u₁).card : ℝ) := by
    have h1 : Total.card = ∑ k' ∈ Kbox, ((GoodOf k').sigma fun u₁ ↦ boxComp D u₁).card :=
      Finset.card_sigma _ _
    simp_rw [Finset.card_sigma] at h1; exact_mod_cast h1
  rw [← hcard_eq, toricTorsorCount_def]
  let img : Finset (ToricTorsorTuple Φ) :=
    Total.attach.image fun x ↦ ⟨combine x.1.2.2 x.1.2.1, (hmem x.1 x.2).1⟩
  have himg_card : img.card = Total.card := by
    rw [Finset.card_image_of_injective _ fun x y hxy ↦ Subtype.ext
      (hinj x.2 y.2 (congrArg Subtype.val hxy)), Finset.card_attach]
  have himg_sub : (img : Set (ToricTorsorTuple Φ)) ⊆
      {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B} := fun u hu ↦ by
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨x, _, rfl⟩; exact (hmem x.1 x.2).2
  have hnat : Total.card ≤
      Nat.card {u : ToricTorsorTuple Φ | toricTorsorHeight Φ hreg hcomp u.1 ≤ B} := by
    have hcard_img : img.card = Nat.card (img : Set (ToricTorsorTuple Φ)) := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [← himg_card, hcard_img]
    exact Nat.card_mono (finite_toricTorsorHeight_le Φ hreg hcomp B) himg_sub
  exact_mod_cast hnat

/-- **Elementary asymptotic lower bound for the universal torsor counting function**: for every
regular complete finite fan `Φ` in an integral lattice of positive rank `m ≥ 1` (without any Fano
or projectivity hypothesis), there exists `c > 0` such that
`c * B * (Real.log B) ^ (r - 1) ≤ toricTorsorCount Φ hreg hcomp B` for all sufficiently large `B`,
where `r = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)`. -/
theorem exists_lower_bound_toricTorsorCount
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℝ in Filter.atTop,
      c * B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1) ≤
        (toricTorsorCount Φ hreg hcomp B : ℝ) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨D⟩ := exists_balancedFanData Φ hreg hcomp hm b
  set r : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  have hr_eq : D.R₁.card = r := D.hR₁_card
  obtain ⟨P₀, hP₀2, htail⟩ := exists_prime_tail_bound r
  let Q₀ : ℕ := ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, p
  have hQ₀_dvd : ∀ p : ℕ, p.Prime → p ≤ P₀ → p ∣ Q₀ := fun p hp hpP ↦
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.one_le, hpP⟩, hp⟩)
  have hQ₀_ge2 : 2 ≤ Q₀ := Nat.le_of_dvd
    (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.1 hp).2.pos) (hQ₀_dvd 2 Nat.prime_two hP₀2)
  have hQ₀_cop : ∀ p : ℕ, p.Prime → P₀ < p → Nat.Coprime p Q₀ := fun p hp hpP ↦
    hp.coprime_iff_not_dvd.2 fun hdvd ↦ by
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
      rcases Finset.mem_filter.1 hq with ⟨hqI, hqPrime⟩
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPrime).1 hpq
      have hle := (Finset.mem_Icc.1 hqI).2; omega
  let R₁' : Finset Φ.Ray := D.R₁.erase D.νStar
  have hR₁'_card : R₁'.card = r - 1 := by rw [Finset.card_erase_of_mem D.hνStar_mem, hr_eq]
  have hRay_ne : (Finset.univ : Finset Φ.Ray).Nonempty := ⟨D.νStar, Finset.mem_univ _⟩
  let aMin : ℝ := Finset.univ.inf' hRay_ne D.a
  have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff hRay_ne).2 fun ρ _ ↦ D.ha_pos ρ
  have haMin_le : ∀ ρ : Φ.Ray, aMin ≤ D.a ρ := fun ρ ↦ Finset.inf'_le D.a (Finset.mem_univ ρ)
  let aMax : ℝ := Finset.univ.sup' hRay_ne D.a
  have haMax_ge : ∀ ρ : Φ.Ray, D.a ρ ≤ aMax := fun ρ ↦ Finset.le_sup' D.a (Finset.mem_univ ρ)
  have haMin_le_aMax : aMin ≤ aMax := (haMin_le D.νStar).trans (haMax_ge D.νStar)
  let Λsum : ℝ := 1 + ∑ ρ : D.R₀, ∑ ν ∈ D.R₁, |(D.lam ν ρ : ℝ)|
  have hΛsum_ge : 1 ≤ Λsum := by
    have hnn : 0 ≤ ∑ ρ : D.R₀, ∑ ν ∈ D.R₁, |(D.lam ν ρ : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let Lsum : ℝ := 1 + ∑ ν ∈ R₁', |(D.L ν : ℝ)|
  have hLsum_ge : 1 ≤ Lsum := by
    have hnn : 0 ≤ ∑ ν ∈ R₁', |(D.L ν : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let ε : ℝ := aMin / (4 * Λsum)
  have hε_pos : 0 < ε := by positivity
  have hLstar_pos : (0 : ℝ) < (D.L D.νStar : ℝ) := by
    have := D.hL_νStar; exact_mod_cast (by omega : 0 < D.L D.νStar)
  let ε' : ℝ := min ε (ε * (D.L D.νStar : ℝ) / Lsum)
  have hε'_pos : 0 < ε' := lt_min hε_pos (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_L : ε' * (∑ ν ∈ R₁', |(D.L ν : ℝ)|) ≤ ε * (D.L D.νStar : ℝ) := by
    calc ε' * (∑ ν ∈ R₁', |(D.L ν : ℝ)|) ≤ ε' * Lsum :=
          mul_le_mul_of_nonneg_left (by linarith) hε'_pos.le
      _ ≤ (ε * (D.L D.νStar : ℝ) / Lsum) * Lsum :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε * (D.L D.νStar : ℝ) := div_mul_cancel₀ _ (by positivity)
  let C₀ : ℕ := ∑ ν ∈ D.R₁, (D.L ν).toNat
  let Cneg : ℕ := ∑ ν ∈ D.R₁, (-D.L ν).toNat
  let ΛnegMax : ℕ := ∑ ρ : D.R₀, ∑ ν ∈ D.R₁, (-D.lam ν ρ).toNat
  let cH : ℝ := (2 : ℝ) ^ (-((C₀ : ℝ) + (D.L D.νStar : ℝ) + (Cneg : ℝ)))
  have hcH_pos : 0 < cH := Real.rpow_pos_of_pos two_pos _
  let c₂ : ℝ := (1 / 2) * (1 / (2 * (Q₀ : ℝ)) ^ r) * (1 / 4) ^ m * (cH / (2 : ℝ) ^ r)
  have hc₂_pos : 0 < c₂ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := (ε' / (2 * Real.log 2)) ^ (r - 1) * c₂
  refine ⟨c, by positivity, ?_⟩
  set α : ℝ := aMin / 2
  have hα_pos : 0 < α := by positivity
  let cN : ℝ := (2 : ℝ) ^ (-(C₀ : ℝ) * α) / (2 * (Q₀ : ℝ))
  let cX : ℝ := (2 : ℝ) ^ (-(C₀ : ℝ) * α - (ΛnegMax : ℝ))
  have hcN_pos : 0 < cN := by positivity
  have hcX_pos : 0 < cX := Real.rpow_pos_of_pos two_pos _
  have hT_tend : Filter.Tendsto (fun B : ℝ ↦ Real.log B / Real.log 2 - (C₀ : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.atTop_div_const hlog2_pos).atTop_add tendsto_const_nhds
  have hBα_tend : Filter.Tendsto (fun B : ℝ ↦ B ^ α) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hα_pos
  have hev₁ := Filter.eventually_gt_atTop (1 : ℝ)
  have hev₂ := Real.tendsto_log_atTop.eventually_ge_atTop (2 * (C₀ : ℝ) * Real.log 2)
  have hev₃ := hT_tend.eventually_ge_atTop
    (max (max (1 / ε) (2 / ε')) (2 * (Real.log (4 * (Q₀ : ℝ)) / Real.log 2 + 1) / aMin))
  have hev₄ := (hBα_tend.const_mul_atTop hcN_pos).eventually_ge_atTop 1
  have hev₆ := eventually_lin_log_le_mul_rpow (α := α)
    (A := 2 * ((r : ℝ) ^ 2) * ((aMax + 2 * ε) / Real.log 2)) (C := 4 * ((r : ℝ) ^ 2))
    (D := cN / 16) hα_pos (by positivity)
  have hev₇ := eventually_lin_log_le_mul_rpow (α := α)
    (A := 2 * (r : ℝ) * ((aMax + 2 * ε) / Real.log 2)) (C := 1 + 4 * (r : ℝ))
    (D := cX / 8) hα_pos (by positivity)
  filter_upwards [hev₁, hev₂, hev₃, hev₄, hev₆, hev₇] with
    B hB1 hlogC₀ hT_big hcN_ge1 hsmall_B hcomp_B
  have hB0 : 0 < B := by linarith
  set T : ℝ := Real.log B / Real.log 2 - (C₀ : ℝ)
  have hT_ge_invε : 1 / ε ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT_big)
  have hT_ge_invε' : 2 / ε' ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT_big)
  have hT_ge_Q₀ : 2 * (Real.log (4 * (Q₀ : ℝ)) / Real.log 2 + 1) / aMin ≤ T :=
    (le_max_right _ _).trans hT_big
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge_invε
  have hT_half : Real.log B / (2 * Real.log 2) ≤ T := by
    have h1 : (C₀ : ℝ) ≤ Real.log B / (2 * Real.log 2) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith [show Real.log B / Real.log 2 = 2 * (Real.log B / (2 * Real.log 2)) by ring]
  have htwo_pow_TC₀ : (2 : ℝ) ^ (T + (C₀ : ℝ)) = B := by
    rw [show T + (C₀ : ℝ) = Real.log B / Real.log 2 by simp [T],
      Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hB0]
  have htwo_pow_Tα : (2 : ℝ) ^ (T * α) = (2 : ℝ) ^ (-(C₀ : ℝ) * α) * B ^ α := by
    rw [← htwo_pow_TC₀, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
  have hε_quarter : ε ≤ aMin / 4 :=
    div_le_div_of_nonneg_left haMin_pos.le (by norm_num) (by linarith)
  let Krange (ν : R₁') : Finset ℕ := Finset.Icc ⌈T * (D.a ν.1 - ε')⌉₊ ⌊T * (D.a ν.1 + ε')⌋₊
  let Kbox : Finset (R₁' → ℕ) := Fintype.piFinset Krange
  have hKbox_card : (ε' * T) ^ (r - 1) ≤ (Kbox.card : ℝ) := by
    rw [show (Kbox.card : ℝ) = ∏ ν : R₁', ((Krange ν).card : ℝ) by
      exact_mod_cast Fintype.card_piFinset Krange]
    calc (ε' * T) ^ (r - 1) = ∏ _ν : R₁', (ε' * T) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hR₁'_card]
      _ ≤ ∏ ν : R₁', ((Krange ν).card : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ν _ ↦ by
            have hlo_pos : 0 ≤ T * (D.a ν.1 - ε') :=
              mul_nonneg hT_pos.le (by linarith [haMin_le ν.1])
            have h2 : 2 ≤ T * (2 * ε') := by linarith [(div_le_iff₀ hε'_pos).1 hT_ge_invε']
            have hceil := Nat.ceil_lt_add_one hlo_pos
            have hfl := Nat.sub_one_lt_floor (T * (D.a ν.1 + ε'))
            have hle_cf : ⌈T * (D.a ν.1 - ε')⌉₊ ≤ ⌊T * (D.a ν.1 + ε')⌋₊ :=
              Nat.le_floor (by linarith)
            rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
  let valStar (k' : R₁' → ℕ) : ℝ :=
    (T - ∑ ν : R₁', (D.L ν.1 : ℝ) * (k' ν : ℝ)) / (D.L D.νStar : ℝ)
  let extendK (k' : R₁' → ℕ) (ν : D.R₁) : ℕ :=
    if h : ν.1 = D.νStar then ⌊valStar k'⌋₊ else k' ⟨ν.1, Finset.mem_erase.2 ⟨h, ν.2⟩⟩
  have hLk_split : ∀ k' : R₁' → ℕ, ∑ ν : D.R₁, (D.L ν.1 : ℝ) * (extendK k' ν : ℝ) =
      (D.L D.νStar : ℝ) * (⌊valStar k'⌋₊ : ℝ) + ∑ μ : R₁', (D.L μ.1 : ℝ) * (k' μ : ℝ) := fun k' ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨D.νStar, D.hνStar_mem⟩ : D.R₁))]
    congr 1
    · dsimp only [extendK]; split_ifs with h
      · rfl
      · exact absurd rfl h
    · refine Finset.sum_bij (fun ν hν ↦ ⟨ν.1, Finset.mem_erase.2
          ⟨fun h ↦ Finset.ne_of_mem_erase hν (Subtype.ext h), ν.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun μ _ ↦ ⟨⟨μ.1, Finset.mem_of_mem_erase μ.2⟩,
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.ne_of_mem_erase μ.2) (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        fun ν hν ↦ by
          have hne : ν.1 ≠ D.νStar := fun h ↦ Finset.ne_of_mem_erase hν (Subtype.ext h)
          dsimp only [extendK]; split_ifs with h
          · exact absurd h hne
          · rfl
  have hvalStar_diff : ∀ k' ∈ Kbox, |valStar k' - T * D.a D.νStar| ≤ ε * T ∧ 0 ≤ valStar k' :=
    fun k' hk' ↦ by
      have hk'_close : ∀ μ : R₁', |(k' μ : ℝ) - T * D.a μ.1| ≤ ε' * T := fun μ ↦ by
        have hmem := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk' μ)
        have hlo : T * (D.a μ.1 - ε') ≤ (k' μ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hmem.1)
        have hhi : (k' μ : ℝ) ≤ T * (D.a μ.1 + ε') :=
          (by exact_mod_cast hmem.2 : (k' μ : ℝ) ≤ _).trans
            (Nat.floor_le (by positivity [D.ha_pos μ.1]))
        rw [abs_le]; constructor <;> linarith
      have hnorm : (D.L D.νStar : ℝ) * D.a D.νStar = 1 - ∑ μ : R₁', (D.L μ.1 : ℝ) * D.a μ.1 := by
        have h1 := D.ha_norm; rw [← Finset.add_sum_erase _ _ D.hνStar_mem] at h1
        have h2 : ∑ μ ∈ R₁', (D.L μ : ℝ) * D.a μ = ∑ μ : R₁', (D.L μ.1 : ℝ) * D.a μ.1 :=
          (Finset.sum_coe_sort R₁' (fun μ ↦ (D.L μ : ℝ) * D.a μ)).symm
        linarith
      have hmul : (D.L D.νStar : ℝ) * (valStar k' - T * D.a D.νStar) =
          -∑ μ : R₁', (D.L μ.1 : ℝ) * ((k' μ : ℝ) - T * D.a μ.1) := by
        have h1 : (D.L D.νStar : ℝ) * valStar k' = T - ∑ μ : R₁', (D.L μ.1 : ℝ) * (k' μ : ℝ) := by
          simp only [valStar]; exact mul_div_cancel₀ _ hLstar_pos.ne'
        have h2 : (D.L D.νStar : ℝ) * (T * D.a D.νStar) =
            T - ∑ μ : R₁', (D.L μ.1 : ℝ) * (T * D.a μ.1) := by
          calc (D.L D.νStar : ℝ) * (T * D.a D.νStar) = T * ((D.L D.νStar : ℝ) * D.a D.νStar) := by
                ring
            _ = T - T * ∑ μ : R₁', (D.L μ.1 : ℝ) * D.a μ.1 := by rw [hnorm]; ring
            _ = T - ∑ μ : R₁', (D.L μ.1 : ℝ) * (T * D.a μ.1) := by
                congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h3 : ∑ μ : R₁', (D.L μ.1 : ℝ) * ((k' μ : ℝ) - T * D.a μ.1) =
            (∑ μ : R₁', (D.L μ.1 : ℝ) * (k' μ : ℝ)) -
              ∑ μ : R₁', (D.L μ.1 : ℝ) * (T * D.a μ.1) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have habs : (D.L D.νStar : ℝ) * |valStar k' - T * D.a D.νStar| ≤
          ε * (D.L D.νStar : ℝ) * T := by
        conv_lhs => rw [← abs_of_pos hLstar_pos, ← abs_mul, hmul, abs_neg]
        calc |∑ μ : R₁', (D.L μ.1 : ℝ) * ((k' μ : ℝ) - T * D.a μ.1)|
            ≤ ∑ μ : R₁', |(D.L μ.1 : ℝ) * ((k' μ : ℝ) - T * D.a μ.1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ μ : R₁', |(D.L μ.1 : ℝ)| * (ε' * T) := Finset.sum_le_sum fun μ _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk'_close μ) (abs_nonneg _)
          _ = (ε' * (∑ μ ∈ R₁', |(D.L μ : ℝ)|)) * T := by
                rw [← Finset.sum_mul, Finset.sum_coe_sort R₁' (fun μ ↦ |(D.L μ : ℝ)|)]; ring
          _ ≤ (ε * (D.L D.νStar : ℝ)) * T := mul_le_mul_of_nonneg_right hε'_L hT_pos.le
      have hdiff : |valStar k' - T * D.a D.νStar| ≤ ε * T :=
        le_of_mul_le_mul_left (by linarith :
          (D.L D.νStar : ℝ) * |valStar k' - T * D.a D.νStar| ≤ (D.L D.νStar : ℝ) * (ε * T))
          hLstar_pos
      exact ⟨hdiff, by linarith [(abs_le.1 hdiff).1,
        mul_le_mul_of_nonneg_left (by linarith [haMin_le D.νStar] : ε ≤ D.a D.νStar) hT_pos.le]⟩
  have hextend_close : ∀ k' ∈ Kbox, ∀ ν : D.R₁,
      |((extendK k' ν : ℝ) / T) - D.a ν.1| ≤ 2 * ε := fun k' hk' ν ↦ by
    rw [show (extendK k' ν : ℝ) / T - D.a ν.1 = ((extendK k' ν : ℝ) - T * D.a ν.1) / T by
        field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
    dsimp only [extendK]; split_ifs with hν
    · obtain ⟨hdiff, hnn⟩ := hvalStar_diff k' hk'
      have hfl : |(⌊valStar k'⌋₊ : ℝ) - valStar k'| ≤ 1 :=
        abs_le.2 ⟨by linarith [Nat.sub_one_lt_floor (valStar k')], by linarith [Nat.floor_le hnn]⟩
      have h1T : 1 ≤ ε * T := by linarith [(div_le_iff₀ hε_pos).1 hT_ge_invε]
      have htri := abs_add_le ((⌊valStar k'⌋₊ : ℝ) - valStar k') (valStar k' - T * D.a D.νStar)
      rw [show ((⌊valStar k'⌋₊ : ℝ) - valStar k') + (valStar k' - T * D.a D.νStar) =
          (⌊valStar k'⌋₊ : ℝ) - T * D.a D.νStar by ring] at htri
      rw [hν]; linarith
    · let μ : R₁' := ⟨ν.1, Finset.mem_erase.2 ⟨hν, ν.2⟩⟩
      have hmem := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk' μ)
      have hlo : T * (D.a ν.1 - ε') ≤ (k' μ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hmem.1)
      have hhi : (k' μ : ℝ) ≤ T * (D.a ν.1 + ε') :=
        (by exact_mod_cast hmem.2 : (k' μ : ℝ) ≤ _).trans
          (Nat.floor_le (by positivity [D.ha_pos ν.1]))
      have hTε_nn : 0 ≤ T * ε := mul_nonneg hT_pos.le hε_pos.le
      have hεT : T * ε' ≤ T * ε := mul_le_mul_of_nonneg_left hε'_le_ε hT_pos.le
      rw [abs_le]; constructor <;> linarith
  have hlogQ₀ : Real.log (4 * (Q₀ : ℝ)) / Real.log 2 ≤ T * α := by
    have := (div_le_iff₀ haMin_pos).1 hT_ge_Q₀
    linarith [show T * α = (T * aMin) / 2 by simp only [α]; ring]
  have haMax_nn : 0 ≤ aMax := le_trans haMin_pos.le haMin_le_aMax
  have hex_good : ∀ k' : R₁' → ℕ, ∃ G : Finset (D.R₁ → ℕ),
      (k' ∈ Kbox → G ⊆ Fintype.piFinset fun ν : D.R₁ ↦ apDyadic Q₀ (extendK k' ν)) ∧
      (k' ∈ Kbox → ∀ u₁ ∈ G, Pairwise fun ν₁ ν₂ : D.R₁ ↦ Nat.Coprime (u₁ ν₁) (u₁ ν₂)) ∧
      (k' ∈ Kbox → c₂ * B ≤ ∑ u₁ ∈ G, ((boxComp D u₁).card : ℝ)) := fun k' ↦ by
    by_cases hk' : k' ∈ Kbox
    · have hk_hi : ∀ ν : D.R₁, (extendK k' ν : ℝ) ≤ ((aMax + 2 * ε) / Real.log 2) * Real.log B :=
        fun ν ↦ by
          have h1 := (abs_le.1 (hextend_close k' hk' ν)).2
          have h2 := (div_le_iff₀ hT_pos).1
            (show (extendK k' ν : ℝ) / T ≤ D.a ν.1 + 2 * ε by linarith)
          have hT_le : T ≤ Real.log B / Real.log 2 := sub_le_self _ (Nat.cast_nonneg C₀)
          have h5 := mul_le_mul (by linarith [haMax_ge ν.1] : D.a ν.1 + 2 * ε ≤ aMax + 2 * ε)
            hT_le hT_pos.le (by positivity)
          linarith [show (aMax + 2 * ε) * (Real.log B / Real.log 2) =
            ((aMax + 2 * ε) / Real.log 2) * Real.log B by ring]
      have hLk_lo : T - (D.L D.νStar : ℝ) < ∑ ν : D.R₁, (D.L ν.1 : ℝ) * (extendK k' ν : ℝ) := by
        rw [hLk_split k']
        have hmul := mul_lt_mul_of_pos_left (Nat.sub_one_lt_floor (valStar k')) hLstar_pos
        simp only [valStar] at hmul; rw [mul_sub, mul_div_cancel₀ _ hLstar_pos.ne', mul_one] at hmul
        linarith
      obtain ⟨G, hGsub, hGpair, hGsum⟩ := exists_single_box_good_and_comp_ge D hQ₀_ge2 hQ₀_dvd
        hQ₀_cop (hr_eq ▸ htail) hB1 hT_pos rfl haMin_pos haMin_le haMin_le_aMax rfl hΛsum_ge rfl
        rfl rfl rfl rfl rfl htwo_pow_TC₀ htwo_pow_Tα hcN_ge1 (hr_eq ▸ hsmall_B) (hr_eq ▸ hcomp_B)
        hlogQ₀ (extendK k') (hextend_close k' hk') hk_hi hLk_lo
      exact ⟨G, fun _ ↦ hGsub, fun _ ↦ hGpair, fun _ ↦ by simpa only [c₂, hr_eq] using hGsum⟩
    · exact ⟨∅, fun h ↦ absurd h hk', fun h ↦ absurd h hk', fun h ↦ absurd h hk'⟩
  choose GoodOf hGoodSub hGoodPair hGoodSum using hex_good
  have hLk_hi : ∀ k' ∈ Kbox, ∑ ν : D.R₁, (D.L ν.1 : ℝ) * (extendK k' ν : ℝ) ≤ T := fun k' hk' ↦ by
    rw [hLk_split k']
    have hmul := mul_le_mul_of_nonneg_left (Nat.floor_le (hvalStar_diff k' hk').2) hLstar_pos.le
    simp only [valStar] at hmul; rw [mul_div_cancel₀ _ hLstar_pos.ne'] at hmul; linarith
  have hcount := sigma_card_le_toricTorsorCount hreg hcomp D rfl htwo_pow_TC₀ Kbox extendK
    (fun k' μ ↦ by simp [extendK, Finset.ne_of_mem_erase μ.2])
    hLk_hi GoodOf hGoodSub hGoodPair
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1.le
  have hTotal_ge : c * B * (Real.log B) ^ (r - 1) ≤
      ∑ k' ∈ Kbox, ∑ u₁ ∈ GoodOf k', ((boxComp D u₁).card : ℝ) := by
    calc c * B * (Real.log B) ^ (r - 1)
        = (ε' * (Real.log B / (2 * Real.log 2))) ^ (r - 1) * (c₂ * B) := by
          simp only [c]
          rw [show (ε' / (2 * Real.log 2)) ^ (r - 1) * c₂ * B * Real.log B ^ (r - 1) =
              ((ε' / (2 * Real.log 2)) ^ (r - 1) * Real.log B ^ (r - 1)) * (c₂ * B) by ring,
            ← mul_pow]
          congr 2; ring
      _ ≤ (ε' * T) ^ (r - 1) * (c₂ * B) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hT_half hε'_pos.le) _) (by positivity)
      _ ≤ (Kbox.card : ℝ) * (c₂ * B) := mul_le_mul_of_nonneg_right hKbox_card (by positivity)
      _ = ∑ _k' ∈ Kbox, (c₂ * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k' ∈ Kbox, ∑ u₁ ∈ GoodOf k', ((boxComp D u₁).card : ℝ) := Finset.sum_le_sum hGoodSum
  exact hTotal_ge.trans hcount

end MainLowerBound

end PaperLib.AlgebraicGeometry.Toric
