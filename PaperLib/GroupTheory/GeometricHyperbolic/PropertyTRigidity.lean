module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup
public import PaperLib.GroupTheory.BoundedCohomology.Comparison
public import PaperLib.GroupTheory.GroupAction.PropertyFW.Basic
public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.GroupTheory.Amenable.Foelner
public import TauCeti.GroupTheory.HaagerupProperty.Basic
public import TauCeti.GroupTheory.PropertyT.Basic
public import TauCeti.GroupTheory.PropertyT.KazhdanPair

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import PaperLib.GroupTheory.Amenable.Elementary
import PaperLib.GroupTheory.BoundedCohomology.BavardDuality
import PaperLib.GroupTheory.GroupAction.PropertyFW.SerreTree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Amenable.Subgroup
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Kazhdan's Property `(T)`, Fixed-Point Rigidity, and Classifying Spaces `E_ℱ G`

This module develops Kazhdan's Property $(\mathrm{T})$ for discrete groups, its rigidity web with
amenability, Haagerup's a-$\mathrm{T}$-menability, Serre's Property $(\mathrm{FH})$, Cornulier's
Properties $(\mathrm{FW})$ and $(\mathrm{PW})$, and bounded cohomology, together with subgroup
families and Lück–Weiermann relative classifying extensions under standard Lean axioms:

* `Subgroup.IsKazhdanPair.of_univ`, `Subgroup.RelativePropertyT.of_univ`: GNS isometric-embedding
  transfer of Kazhdan pairs and relative Property $(\mathrm{T})$ across arbitrary Hilbert-space
  universes.
* `Group.HasPropertyT`: Kazhdan's Property $(\mathrm{T})$ for discrete groups `G : Type u` via
  `(⊤ : Subgroup G).RelativePropertyT.{u}`, with Kazhdan-pair and Kazhdan-constant equivalences,
  quotient and isomorphism functoriality across universes, and the finite-group base case.
* `Group.hasHaagerupProperty_of_hasFoelnerSets`, `Group.hasHaagerupProperty_of_amenable`:
  Bekka–Cherix–Valette theorem that discrete amenable groups have the Haagerup property, yielding
  `Finite G ↔ HasHaagerupProperty G ∧ HasPropertyT G` and `Finite G ↔ Amenable G ∧ HasPropertyT G`.
* `Group.HasPropertyT.addMonoidHom_real_eq_zero`,
  `Group.HasPropertyT.monoidHom_multiplicative_int_eq_one`,
  `Group.HasPropertyT.finite_abelianization`: vanishing of homomorphisms into `ℝ` and `ℤ` under
  Property $(\mathrm{T})$, non-Property-$(\mathrm{T})$ of `Multiplicative ℤ`, and finiteness of
  `Abelianization G` for finitely generated Property-$(\mathrm{T})$ groups.
* `Group.HasPropertyT.hasPropertyFH`, `Group.HasPropertyFH.hasPropertyFW`,
  `Group.HasPropertyT.hasPropertyFW`, `Group.HasPropertyT.hasPropertyFA`,
  `Group.finite_iff_hasPropertyT_and_hasPropertyPW`: Delorme–Guichardet theorem `(T) ⟹ (FH)` via
  Schoenberg's theorem and GNS representations, Cornulier–Watatani theorem `(FH) ⟹ (FW)` via
  indicator cocycles in `ℓ²(S; ℝ)`, Serre's `(T) ⟹ (FA)`, and `Finite G ↔ (T) ∧ (PW)`.
* `Group.amenable_boundedCohomology_subsingleton_and_hqm_additive`,
  `Group.HasPropertyT.hqm_eq_zero_of_quasimorphismDefect_eq_zero`: bounded-cohomology and
  homogeneous-quasimorphism rigidity for amenable and Property-$(\mathrm{T})$ groups.
* `Subgroup.amenableSubgroupFamily`, `Subgroup.allSubgroupFamily`,
  `Subgroup.IsRelativeClassifyingExtension`: the hierarchy
  `trivialSubgroupFamily ⊆ finiteSubgroupFamily ⊆ virtuallyCyclicSubgroupFamily ⊆
  amenableSubgroupFamily ⊆ allSubgroupFamily`, intersection closure, Lück–Weiermann relative
  classifying extensions, and the equivariant map obstruction when `ℱ ⊂ 𝒢`.

## Main declarations

* `Group.HasPropertyT`, `Group.hasPropertyT_iff_exists_isKazhdanPair`,
  `Group.hasPropertyT_iff_exists_kazhdanConstant_pos`, `Group.HasPropertyT.of_surjective`,
  `Group.hasPropertyT_congr`, `Group.hasPropertyT_of_finite`.
* `Group.hasHaagerupProperty_of_amenable`,
  `Group.finite_iff_hasHaagerupProperty_and_hasPropertyT`,
  `Group.finite_iff_amenable_and_hasPropertyT`.
* `Group.HasPropertyT.addMonoidHom_real_eq_zero`,
  `Group.HasPropertyT.monoidHom_multiplicative_int_eq_one`,
  `Group.not_hasPropertyT_multiplicative_int`, `Group.HasPropertyT.finite_abelianization`.
* `Group.HasPropertyT.hasPropertyFH`, `Group.HasPropertyFH.hasPropertyFW`,
  `Group.HasPropertyT.hasPropertyFW`, `Group.HasPropertyT.hasPropertyFA`,
  `Group.finite_iff_hasPropertyT_and_hasPropertyPW`.
* `Group.amenable_boundedCohomology_subsingleton_and_hqm_additive`,
  `Group.HasPropertyT.hqm_eq_zero_of_quasimorphismDefect_eq_zero`.
* `Subgroup.amenableSubgroupFamily`, `Subgroup.allSubgroupFamily`,
  `Subgroup.isSubgroupFamily_amenableSubgroupFamily`, `Subgroup.isSubgroupFamily_sInter`,
  `Subgroup.subgroupFamily_inclusion_chain`, `Subgroup.IsRelativeClassifyingExtension`,
  `Subgroup.isRelativeClassifyingExtension_real_punit_multiplicative_int`,
  `Subgroup.not_exists_equivariant_of_ssubset_classifyingGSpace`.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped Pointwise symmDiff ComplexOrder ENNReal

universe u v w

/-! ### GNS Universe Transfer for Kazhdan Pairs and Relative Property `(T)` -/

namespace Subgroup

/-- If `(F, δ)` is a Kazhdan pair for `Λ ≤ G` (`G : Type u`) with respect to complex Hilbert
spaces in `Type u`, then it is a Kazhdan pair for `Λ` with respect to complex Hilbert spaces in
any universe `Type v`, via the GNS isometric intertwining embedding of cyclic matrix-coefficient
spaces. -/
theorem IsKazhdanPair.of_univ {G : Type u} [Group G] {Λ : Subgroup G} {F : Finset G} {δ : ℝ}
    (hΛ : Λ.IsKazhdanPair.{u} F δ) : Λ.IsKazhdanPair.{v} F δ := by
  rw [isKazhdanPair_def]
  rintro V _ _ _ π hπ ⟨ξ, hξ_norm, hξF⟩
  let φ : G → ℂ := fun g ↦ ⟪ξ, π g ξ⟫_ℂ
  have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := hπ.posSemidef_inner_map_inv_mul ξ
  let T : hφ.gnsSpace →ₗᵢ[ℂ] V := hφ.gnsIsometry hπ (fun _ ↦ rfl)
  have hT_one : T (hφ.gnsVector 1) = ξ := by
    change hφ.gnsIsometry hπ (fun _ ↦ rfl) (hφ.gnsVector 1) = ξ
    rw [hφ.gnsIsometry_gnsVector, map_one, one_apply_eq_self]
  have hξ₀_norm : ‖hφ.gnsVector 1‖ = 1 := by
    rw [← T.norm_map, hT_one, hξ_norm]
  have hξ₀F : ∀ g ∈ F, ‖hφ.gnsRepresentation g (hφ.gnsVector 1) - hφ.gnsVector 1‖ < δ := by
    intro g hg
    rw [← T.norm_map, map_sub, hφ.gnsIsometry_gnsRepresentation, hT_one]
    exact hξF g hg
  obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := (isKazhdanPair_def Λ F δ).mp hΛ
    hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
    ⟨hφ.gnsVector 1, hξ₀_norm, hξ₀F⟩
  refine ⟨T v₀, fun h0 ↦ hv₀_ne (T.injective (h0.trans T.map_zero.symm)), fun g ↦ ?_⟩
  change π g.1 (T v₀) = T v₀
  rw [← hφ.gnsIsometry_gnsRepresentation hπ (fun _ ↦ rfl) g.1 v₀]
  exact congrArg T (hv₀_inv g)

/-- Relative Property $(\mathrm{T})$ in Hilbert-space universe `Type u` for a subgroup `Λ` of
`G : Type u` transfers to every Hilbert-space universe `Type v`. -/
theorem RelativePropertyT.of_univ {G : Type u} [Group G] {Λ : Subgroup G}
    (hΛ : Λ.RelativePropertyT.{u}) : Λ.RelativePropertyT.{v} := by
  obtain ⟨F, δ, hδ, hK⟩ := (relativePropertyT_iff_exists_isKazhdanPair Λ).mp
    (hΛ : Λ.RelativePropertyT.{max u u})
  exact hK.of_univ.relativePropertyT hδ

end Subgroup

/-! ### Kazhdan's Property `(T)` for Discrete Groups -/

namespace Group

/-- A discrete group `G : Type u` has **Kazhdan's Property $(\mathrm{T})$** if `(⊤ : Subgroup G)`
has relative Property $(\mathrm{T})$ on complex Hilbert spaces in `Type u`. -/
def HasPropertyT (G : Type u) [Group G] : Prop :=
  (⊤ : Subgroup G).RelativePropertyT.{u}

/-- Definitional unfolding of `Group.HasPropertyT`. -/
theorem hasPropertyT_def (G : Type u) [Group G] :
    HasPropertyT G = (⊤ : Subgroup G).RelativePropertyT.{u} := rfl

/-- Characterization of `Group.HasPropertyT` as relative Property $(\mathrm{T})$ of `⊤`. -/
@[simp, grind =]
theorem hasPropertyT_iff_relativePropertyT_top {G : Type u} [Group G] :
    HasPropertyT G ↔ (⊤ : Subgroup G).RelativePropertyT.{u} := Iff.rfl

/-- Kazhdan-pair characterization of `Group.HasPropertyT`: `G` has Property $(\mathrm{T})$ if and
only if `(⊤ : Subgroup G)` admits a Kazhdan pair `(Q, δ)` with `0 < δ`. -/
theorem hasPropertyT_iff_exists_isKazhdanPair {G : Type u} [Group G] :
    HasPropertyT G ↔ ∃ (Q : Finset G) (δ : ℝ), 0 < δ ∧ (⊤ : Subgroup G).IsKazhdanPair.{u} Q δ :=
  Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{u, u} (⊤ : Subgroup G)

/-- Positivity characterization of `Group.HasPropertyT` via `Group.kazhdanConstant` on nontrivial
groups: `G` has Property $(\mathrm{T})$ if and only if some finite subset `Q : Finset G` has
strictly positive Kazhdan constant `0 < kazhdanConstant G (Q : Set G)`. -/
theorem hasPropertyT_iff_exists_kazhdanConstant_pos {G : Type u} [Group G] [Nontrivial G] :
    HasPropertyT G ↔ ∃ Q : Finset G, 0 < kazhdanConstant G (Q : Set G) := by
  rw [hasPropertyT_iff_exists_isKazhdanPair]
  refine ⟨fun ⟨Q, δ, hδ, hK⟩ ↦ ⟨Q, hδ.trans_le (kazhdanConstant_ge_of_isKazhdanPair hK)⟩,
    fun ⟨Q, hpos⟩ ↦ ⟨Q, kazhdanConstant G (Q : Set G), hpos,
      isKazhdanPair_of_le_kazhdanConstant hpos le_rfl⟩⟩

/-- Kazhdan's Property $(\mathrm{T})$ passes to surjective homomorphic images across arbitrary
universes. -/
theorem HasPropertyT.of_surjective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : HasPropertyT G) (φ : G →* G') (hφ : Function.Surjective φ) : HasPropertyT G' := by
  have hmap : ((⊤ : Subgroup G).map φ).RelativePropertyT.{v} := (hG.of_univ).map φ
  rwa [Subgroup.map_top_of_surjective φ hφ] at hmap

/-- Kazhdan's Property $(\mathrm{T})$ is invariant under group isomorphisms `G ≃* G'`. -/
theorem hasPropertyT_congr {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G') :
    HasPropertyT G ↔ HasPropertyT G' :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every finite group has Kazhdan's Property $(\mathrm{T})$. -/
theorem hasPropertyT_of_finite (G : Type u) [Group G] [Finite G] : HasPropertyT G :=
  Subgroup.relativePropertyT_top_of_finite

/-! ### Bekka–Cherix–Valette Theorem and Haagerup / Amenable Rigidity -/

/-- **Bekka–Cherix–Valette Theorem (Følner form)**: every group admitting Følner sets has
Haagerup's a-$\mathrm{T}$-menability property. -/
theorem hasHaagerupProperty_of_hasFoelnerSets (G : Type u) [Group G]
    (hG : TauCeti.HasFoelnerSets G) : TauCeti.HasHaagerupProperty G := by
  classical
  rw [TauCeti.hasHaagerupProperty_iff]
  intro K ε hε
  obtain ⟨A, hAne, hKA⟩ := TauCeti.hasFoelnerSets_iff.mp hG K ε hε
  have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hA0C : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
  let φ : G → ℂ := fun g ↦ (((g • A) ∩ A).card : ℂ) / (A.card : ℂ)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · have hcard_eq : ∀ g h : G, ((g⁻¹ * h) • A ∩ A).card = ((g • A) ∩ (h • A)).card := by
      intro g h
      have himg : g • (((g⁻¹ * h) • A) ∩ A) = (h • A) ∩ (g • A) := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_smul_finset.mp hy with ⟨x, hx_inter, rfl⟩
          rcases Finset.mem_inter.mp hx_inter with ⟨hx_smul, hxA⟩
          rcases Finset.mem_smul_finset.mp hx_smul with ⟨a, ha, hax⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_smul_finset.mpr ⟨a, ha, by simp [← hax, smul_eq_mul, mul_assoc]⟩,
              Finset.mem_smul_finset.mpr ⟨x, hxA, rfl⟩⟩
        · intro hy
          rcases Finset.mem_inter.mp hy with ⟨hyh, hyg⟩
          rcases Finset.mem_smul_finset.mp hyh with ⟨a, ha, hya⟩
          rcases Finset.mem_smul_finset.mp hyg with ⟨b, hb, hyb⟩
          refine Finset.mem_smul_finset.mpr ⟨b, Finset.mem_inter.mpr ⟨?_, hb⟩, hyb⟩
          refine Finset.mem_smul_finset.mpr ⟨a, ha, ?_⟩
          have heq : g * b = h * a := by simpa [smul_eq_mul] using hyb.trans hya.symm
          simp [smul_eq_mul, mul_assoc, ← heq]
      rw [← Finset.card_smul_finset g, himg, Finset.inter_comm]
    change Matrix.PosSemidef fun g h : G ↦ φ (g⁻¹ * h)
    refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun g h ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
    · dsimp only [φ]
      rw [star_div₀, star_natCast, star_natCast, hcard_eq g h, hcard_eq h g, Finset.inter_comm]
    · let S : Finset G := Finset.univ.biUnion fun i : ι ↦ v i • A
      have hterm : ∀ i j : ι, φ ((v i)⁻¹ * v j) =
          ((A.card : ℂ))⁻¹ * ∑ y ∈ S,
            (if y ∈ v i • A then (1 : ℂ) else 0) * (if y ∈ v j • A then (1 : ℂ) else 0) := by
        intro i j
        have hsub : (v i • A) ∩ (v j • A) ⊆ S :=
          Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem (fun k ↦ v k • A)
            (Finset.mem_univ i))
        have hsum_ind : (∑ y ∈ S, (if y ∈ v i • A then (1 : ℂ) else 0) *
            (if y ∈ v j • A then (1 : ℂ) else 0)) = (((v i • A) ∩ (v j • A)).card : ℂ) := by
          have h1 : ∀ y ∈ S, (if y ∈ v i • A then (1 : ℂ) else 0) *
              (if y ∈ v j • A then (1 : ℂ) else 0) =
              if y ∈ (v i • A) ∩ (v j • A) then 1 else 0 := by
            intro y _
            by_cases hi : y ∈ v i • A <;> by_cases hj : y ∈ v j • A <;> simp [hi, hj]
          rw [Finset.sum_congr rfl h1, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub]
        dsimp only [φ]
        rw [hsum_ind, hcard_eq, div_eq_inv_mul]
      have hrewrite : (∑ i : ι, ∑ j : ι, star (x i) * φ ((v i)⁻¹ * v j) * x j) =
          ((A.card : ℂ))⁻¹ * ∑ y ∈ S,
            star (∑ i : ι, (if y ∈ v i • A then (1 : ℂ) else 0) * x i) *
              (∑ j : ι, (if y ∈ v j • A then (1 : ℂ) else 0) * x j) := by
        have hstep1 : (∑ i : ι, ∑ j : ι, star (x i) * φ ((v i)⁻¹ * v j) * x j) =
            ∑ i : ι, ∑ j : ι, ∑ y ∈ S,
              ((A.card : ℂ))⁻¹ * (star (x i) *
                (if y ∈ v i • A then (1 : ℂ) else 0) *
                (if y ∈ v j • A then (1 : ℂ) else 0) * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hterm i j, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        have hstep2 : (∑ i : ι, ∑ j : ι, ∑ y ∈ S,
            ((A.card : ℂ))⁻¹ * (star (x i) *
              (if y ∈ v i • A then (1 : ℂ) else 0) *
              (if y ∈ v j • A then (1 : ℂ) else 0) * x j)) =
            ∑ y ∈ S, ∑ i : ι, ∑ j : ι,
              ((A.card : ℂ))⁻¹ * (star (x i) *
                (if y ∈ v i • A then (1 : ℂ) else 0) *
                (if y ∈ v j • A then (1 : ℂ) else 0) * x j) := by
          trans (∑ i : ι, ∑ y ∈ S, ∑ j : ι,
            ((A.card : ℂ))⁻¹ * (star (x i) *
              (if y ∈ v i • A then (1 : ℂ) else 0) *
              (if y ∈ v j • A then (1 : ℂ) else 0) * x j))
          · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        rw [hstep1, hstep2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hstar : star (∑ i : ι, (if y ∈ v i • A then (1 : ℂ) else 0) * x i) =
            ∑ i : ι, star ((if y ∈ v i • A then (1 : ℂ) else 0) * x i) :=
          star_sum Finset.univ _
        rw [hstar, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : y ∈ v i • A <;> by_cases hj : y ∈ v j • A <;>
          simp only [hi, hj, ite_true, ite_false, star_mul', star_one, star_zero] <;> ring
      rw [hrewrite]
      refine mul_nonneg ?_ (Finset.sum_nonneg fun y _ ↦ star_mul_self_nonneg _)
      rw [RCLike.nonneg_iff]
      simp [Nat.cast_nonneg]
  · simp [φ, hA0C]
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_cofinite]
    refine ((A ×ˢ A).image fun p : G × G ↦ p.1 * p.2⁻¹).finite_toSet.subset ?_
    intro g hg
    have hne0 : φ g ≠ 0 := fun h0 ↦ hg h0.symm
    have hcard_ne : ((g • A) ∩ A).card ≠ 0 := by
      intro hc; apply hne0; simp [φ, hc]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
    rcases Finset.mem_inter.mp hy with ⟨hy_smul, hyA⟩
    rcases Finset.mem_smul_finset.mp hy_smul with ⟨b, hbA, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(g • b, b), Finset.mem_product.mpr ⟨hyA, hbA⟩, by simp [smul_eq_mul]⟩)
  · intro g hgK
    have hsdiff : A.card - ((g • A) ∩ A).card = (A \ (g • A)).card :=
      (Finset.card_sdiff (s := g • A) (t := A)).symm
    have hle_symm : (A \ (g • A)).card ≤ ((g • A) ∆ A).card :=
      Finset.card_le_card fun y hy ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hy))
    have hle_card : ((g • A) ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have hreal_eq : φ g - 1 =
        (((((g • A) ∩ A).card : ℝ) / (A.card : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast [φ]; rfl
    rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
    have hdiv_le : (((g • A) ∩ A).card : ℝ) / (A.card : ℝ) ≤ 1 :=
      (div_le_one hAposR).mpr (Nat.cast_le.mpr hle_card)
    rw [abs_of_nonpos (sub_nonpos.mpr hdiv_le), neg_sub, one_sub_div hAposR.ne', div_lt_iff₀ hAposR]
    have hsub_cast : (A.card : ℝ) - (((g • A) ∩ A).card : ℝ) = ((A \ (g • A)).card : ℝ) := by
      rw [← hsdiff, Nat.cast_sub hle_card]
    linarith [hKA g hgK, show ((A \ (g • A)).card : ℝ) ≤ (((g • A) ∆ A).card : ℝ) from
      Nat.cast_le.mpr hle_symm]

/-- **Bekka–Cherix–Valette Theorem**: every discrete amenable group has Haagerup's
a-$\mathrm{T}$-menability property. -/
theorem hasHaagerupProperty_of_amenable (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] : TauCeti.HasHaagerupProperty G :=
  hasHaagerupProperty_of_hasFoelnerSets G TauCeti.Amenable.hasFoelnerSets

/-- A discrete group `G` is finite if and only if it has both the Haagerup property and Kazhdan's
Property $(\mathrm{T})$. -/
theorem finite_iff_hasHaagerupProperty_and_hasPropertyT {G : Type u} [Group G] :
    Finite G ↔ TauCeti.HasHaagerupProperty G ∧ HasPropertyT G := by
  refine ⟨fun _ ↦ ⟨TauCeti.hasHaagerupProperty_of_finite, hasPropertyT_of_finite G⟩,
    fun ⟨hHaag, hT⟩ ↦ ?_⟩
  have hT_top : (⊤ : Subgroup (⊤ : Subgroup G)).RelativePropertyT.{u} :=
    (hasPropertyT_congr (Subgroup.topEquiv (G := G)).symm).mp hT
  have hfin : Finite (⊤ : Subgroup G) :=
    finite_subgroup_of_hasHaagerupProperty_of_relativePropertyT_top hHaag ⊤ hT_top
  exact Finite.of_equiv (⊤ : Subgroup G) Subgroup.topEquiv.toEquiv

/-- A discrete topological group `G` is finite if and only if it is both amenable and has Kazhdan's
Property $(\mathrm{T})$. -/
theorem finite_iff_amenable_and_hasPropertyT {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Finite G ↔ TauCeti.Amenable G ∧ HasPropertyT G := by
  refine ⟨fun _ ↦ ⟨TauCeti.Amenable.of_isVirtuallySolvable, hasPropertyT_of_finite G⟩,
    fun ⟨hAm, hT⟩ ↦ ?_⟩
  exact finite_iff_hasHaagerupProperty_and_hasPropertyT.mpr
    ⟨@hasHaagerupProperty_of_amenable G _ _ _ hAm, hT⟩

/-! ### Homomorphisms to `ℝ` and `ℤ`, and Finiteness of Abelianization -/

/-- Every additive homomorphism `Additive G →+ ℝ` from a group `G` with Kazhdan's Property
$(\mathrm{T})$ vanishes identically. -/
theorem HasPropertyT.addMonoidHom_real_eq_zero {G : Type u} [Group G] (hG : HasPropertyT G)
    (f : Additive G →+ ℝ) : f = 0 := by
  classical
  obtain ⟨Q, δ, hδ, hK₀⟩ := hasPropertyT_iff_exists_isKazhdanPair.mp hG
  have hK : (⊤ : Subgroup G).IsKazhdanPair.{0} Q δ := hK₀.of_univ
  ext x
  by_contra hne
  let g₀ : G := Additive.toMul x
  have hg₀ : f (Additive.ofMul g₀) ≠ 0 := hne
  let M : ℝ := 1 + |f (Additive.ofMul g₀)| + ∑ q ∈ Q, |f (Additive.ofMul q)|
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ q ∈ Q, |f (Additive.ofMul q)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have habs_nn : 0 ≤ |f (Additive.ofMul g₀)| := abs_nonneg _
    linarith
  let t : ℝ := min (1 / 2) (δ / 3) / M
  have ht_pos : 0 < t := div_pos (lt_min (by norm_num) (by positivity)) hM_pos
  let χ : G → ℂ := fun g ↦ Complex.exp (((t * f (Additive.ofMul g) : ℝ) : ℂ) * Complex.I)
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ Complex.norm_exp_ofReal_mul_I _
  have hχ_one : χ 1 = 1 := by simp [χ]
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    dsimp only [χ]
    rw [ofMul_mul, map_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  let π : ContRepresentation ℂ G ℂ := .ofMonoidHom
    { toFun g := ContinuousLinearMap.mul ℂ ℂ (χ g)
      map_one' := by ext; simp [hχ_one]
      map_mul' g h := by ext; simp [hχ_mul] }
  have hπ_apply : ∀ (g : G) (z : ℂ), π g z = χ g * z := fun g z ↦ by
    change ContinuousLinearMap.mul ℂ ℂ (χ g) z = χ g * z
    simp
  have hπ_unit : π.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g z ↦ by
      rw [hπ_apply, norm_mul, hχ_norm, one_mul]
  have hQ_move : ∀ q ∈ Q, ‖π q (1 : ℂ) - 1‖ < δ := by
    intro q hq
    rw [hπ_apply, mul_one]
    have hle_M : |f (Additive.ofMul q)| ≤ M := by
      have hq_le : |f (Additive.ofMul q)| ≤ ∑ r ∈ Q, |f (Additive.ofMul r)| :=
        Finset.single_le_sum (f := fun r ↦ |f (Additive.ofMul r)|) (fun _ _ ↦ abs_nonneg _) hq
      linarith [abs_nonneg (f (Additive.ofMul g₀))]
    have htf_le : |t * f (Additive.ofMul q)| ≤ min (1 / 2) (δ / 3) := by
      rw [abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left hle_M ht_pos.le).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
    let w : ℂ := ((t * f (Additive.ofMul q) : ℝ) : ℂ) * Complex.I
    have hw_norm : ‖w‖ = |t * f (Additive.ofMul q)| := by simp [w]
    have hw1 : ‖w‖ ≤ 1 := by
      rw [hw_norm]; exact htf_le.trans ((min_le_left _ _).trans (by norm_num))
    calc ‖χ q - 1‖ = ‖Complex.exp w - 1‖ := rfl
      _ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
      _ = 2 * |t * f (Additive.ofMul q)| := by rw [hw_norm]
      _ ≤ 2 * (δ / 3) := mul_le_mul_of_nonneg_left (htf_le.trans (min_le_right _ _)) (by norm_num)
      _ < δ := by linarith
  obtain ⟨v, hv_ne, hv_inv⟩ := (Subgroup.isKazhdanPair_def (⊤ : Subgroup G) Q δ).mp hK
    ℂ π hπ_unit ⟨1, norm_one, hQ_move⟩
  have hfix : χ g₀ * v = v := by
    simpa [hπ_apply] using hv_inv ⟨g₀, Subgroup.mem_top g₀⟩
  have hχ_eq_one : χ g₀ = 1 := mul_right_cancel₀ hv_ne (hfix.trans (one_mul v).symm)
  let w₀ : ℂ := ((t * f (Additive.ofMul g₀) : ℝ) : ℂ) * Complex.I
  have hw₀_norm : ‖w₀‖ = |t * f (Additive.ofMul g₀)| := by simp [w₀]
  have hw₀_pos : 0 < ‖w₀‖ := by
    rw [hw₀_norm, abs_mul, abs_of_pos ht_pos]
    exact mul_pos ht_pos (abs_pos.mpr hg₀)
  have hw₀_half : ‖w₀‖ ≤ 1 / 2 := by
    have hle_M : |f (Additive.ofMul g₀)| ≤ M := by
      have hsum_nn : 0 ≤ ∑ r ∈ Q, |f (Additive.ofMul r)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rw [hw₀_norm, abs_mul, abs_of_pos ht_pos]
    calc t * |f (Additive.ofMul g₀)| ≤ t * M := mul_le_mul_of_nonneg_left hle_M ht_pos.le
      _ = min (1 / 2) (δ / 3) := div_mul_cancel₀ _ hM_pos.ne'
      _ ≤ 1 / 2 := min_le_left _ _
  have hquad : ‖Complex.exp w₀ - 1 - w₀‖ ≤ ‖w₀‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (hw₀_half.trans (by norm_num))
  have hexp : Complex.exp w₀ = 1 := hχ_eq_one
  rw [hexp, sub_self, zero_sub, norm_neg] at hquad
  nlinarith

/-- Every group homomorphism `G →* Multiplicative ℤ` from a group `G` with Kazhdan's Property
$(\mathrm{T})$ is trivial. -/
theorem HasPropertyT.monoidHom_multiplicative_int_eq_one {G : Type u} [Group G]
    (hG : HasPropertyT G) (φ : G →* Multiplicative ℤ) : φ = 1 := by
  let ψ : Additive G →+ ℝ := (Int.castAddHom ℝ).comp φ.toAdditive
  have hψ : ψ = 0 := hG.addMonoidHom_real_eq_zero ψ
  ext g
  have hg : ((Multiplicative.toAdd (φ g) : ℤ) : ℝ) = 0 :=
    congrArg (fun f : Additive G →+ ℝ ↦ f (Additive.ofMul g)) hψ
  exact Multiplicative.toAdd.injective (Int.cast_eq_zero.mp hg)

/-- The infinite cyclic group `Multiplicative ℤ` does not have Kazhdan's Property
$(\mathrm{T})$. -/
theorem not_hasPropertyT_multiplicative_int : ¬ HasPropertyT (Multiplicative ℤ) := fun hT ↦ by
  have hid := hT.monoidHom_multiplicative_int_eq_one (.id (Multiplicative ℤ))
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
    congrArg (fun φ : Multiplicative ℤ →* Multiplicative ℤ ↦ φ (Multiplicative.ofAdd 1)) hid
  exact one_ne_zero (Multiplicative.ofAdd.injective h1)

/-- If a finitely generated group `G` has Kazhdan's Property $(\mathrm{T})$, then its
abelianization `Abelianization G` is finite. -/
theorem HasPropertyT.finite_abelianization {G : Type u} [Group G] [Group.FG G]
    (hG : HasPropertyT G) : Finite (Group.Abelianization G) := by
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) QuotientGroup.mk_surjective
  obtain ⟨ι, J, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Group.Abelianization G)
  have hJ : IsEmpty J := ⟨fun j₀ ↦ by
    classical
    let projJ : ((J → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) →*
        Multiplicative ℤ :=
      (Pi.evalMonoidHom (fun _ : J ↦ Multiplicative ℤ) j₀).comp (MonoidHom.fst _ _)
    let φ : G →* Multiplicative ℤ :=
      projJ.comp (equiv.toMonoidHom.comp Group.Abelianization.of)
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective
      (equiv.symm (Pi.mulSingle j₀ (Multiplicative.ofAdd 1), 1))
    have hφ1 : φ g₀ = Multiplicative.ofAdd 1 := by
      change projJ (equiv (Group.Abelianization.of g₀)) = Multiplicative.ofAdd 1
      change projJ (equiv (QuotientGroup.mk g₀)) = Multiplicative.ofAdd 1
      rw [hg₀, equiv.apply_symm_apply]
      simp [projJ]
    rw [hG.monoidHom_multiplicative_int_eq_one φ, MonoidHom.one_apply] at hφ1
    exact one_ne_zero (Multiplicative.ofAdd.injective hφ1.symm)⟩
  have hneZero : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  exact Finite.of_equiv _ equiv.symm.toEquiv

/-! ### Delorme–Guichardet and Cornulier–Watatani Rigidity: `(T) ⟹ (FH) ⟹ (FW) ⟹ (FA)` -/

/-- **Delorme–Guichardet Theorem (`(T) ⟹ (FH)`)**: every discrete group `G : Type u` with
Kazhdan's Property $(\mathrm{T})$ has Serre's Property $(\mathrm{FH})$. -/
theorem HasPropertyT.hasPropertyFH {G : Type u} [Group G] (hG : HasPropertyT G) :
    HasPropertyFH.{u} G := by
  classical
  rw [hasPropertyFH_iff_isBounded_range]
  intro H _ _ _ π c hc
  obtain ⟨Q, δ, hδ, hKP⟩ := hasPropertyT_iff_exists_isKazhdanPair.mp hG
  let M : ℝ := 1 + ∑ q ∈ Q, ‖c q‖ ^ 2
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ q ∈ Q, ‖c q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let t : ℝ := (δ ^ 2 / 4) / M
  have ht_pos : 0 < t := div_pos (by positivity) hM_pos
  let φ : G → ℂ := fun g ↦ (Real.exp (-(t * ‖c g‖ ^ 2)) : ℂ)
  have hK_cnd : TauCeti.IsConditionallyNegDef (fun g h : G ↦ ‖c g - c h‖ ^ 2) :=
    TauCeti.isConditionallyNegDef_norm_sub_sq.comp c
  have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := by
    have heq_mat : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)) =
        (fun g h : G ↦ (Real.exp (-(t * ‖c g - c h‖ ^ 2)) : ℂ)) := by
      ext g h; simp [φ, hc.norm_inv_mul]
    rw [heq_mat]
    exact hK_cnd.posSemidef_exp_of_pos ht_pos
  have hφ1 : φ 1 = 1 := by simp [φ, hc.map_one]
  have hξ_norm : ‖hφ.gnsVector (1 : G)‖ = 1 := by
    nlinarith [norm_nonneg (hφ.gnsVector (1 : G)), show ‖hφ.gnsVector (1 : G)‖ ^ 2 = 1 by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hφ.inner_gnsVector, inv_one, one_mul, hφ1]; simp]
  have hξ_move : ∀ q ∈ Q, ‖hφ.gnsRepresentation q (hφ.gnsVector 1) - hφ.gnsVector 1‖ < δ := by
    intro q hq
    rw [hφ.gnsRepresentation_gnsVector_one, norm_sub_rev]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [hφ.norm_gnsVector_sub_sq, hφ1, inv_one, one_mul]
    have hre : RCLike.re (φ q) = Real.exp (-(t * ‖c q‖ ^ 2)) := Complex.ofReal_re _
    rw [RCLike.one_re, hre]
    have hq_le : ‖c q‖ ^ 2 ≤ M := by
      have hle : ‖c q‖ ^ 2 ≤ ∑ r ∈ Q, ‖c r‖ ^ 2 :=
        Finset.single_le_sum (f := fun r ↦ ‖c r‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hq
      linarith
    have htq : t * ‖c q‖ ^ 2 ≤ δ ^ 2 / 4 :=
      (mul_le_mul_of_nonneg_left hq_le ht_pos.le).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
    have hexp_lb : 1 - t * ‖c q‖ ^ 2 ≤ Real.exp (-(t * ‖c q‖ ^ 2)) := by
      linarith [Real.add_one_le_exp (-(t * ‖c q‖ ^ 2))]
    nlinarith
  obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := (Subgroup.isKazhdanPair_def (⊤ : Subgroup G) Q δ).mp hKP
    hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
    ⟨hφ.gnsVector 1, hξ_norm, hξ_move⟩
  let v : hφ.gnsSpace := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀_ne)]
  have hv_fixed : ∀ g : G, hφ.gnsRepresentation g v = v := fun g ↦ by
    dsimp only [v]
    rw [ContinuousLinearMap.map_smul_of_tower,
      show hφ.gnsRepresentation g v₀ = v₀ from hv₀_inv ⟨g, Subgroup.mem_top g⟩]
  have hdense : Dense (Submodule.span ℂ (Set.range hφ.gnsVector) : Set hφ.gnsSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ.gnsVector_dense
  obtain ⟨w, hw_mem, hvw⟩ := Metric.mem_closure_iff.mp (hdense v) (1 / 3) (by norm_num)
  rw [dist_eq_norm] at hvw
  have hw_norm : ‖w‖ ≤ 4 / 3 := by
    linarith [hv_norm, hvw.le, show ‖w‖ ≤ ‖v‖ + ‖v - w‖ by simpa using norm_sub_le v (v - w)]
  have hcoeff_lb : ∀ g : G, 2 / 9 ≤ ‖⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ := fun g ↦ by
    have hvv : ⟪v, hφ.gnsRepresentation g v⟫_ℂ = 1 := by
      rw [hv_fixed g, inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hdiff_norm :
        ‖⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ‖ ≤ 7 / 9 := by
      rw [(by rw [inner_sub_left, map_sub, inner_sub_right]; ring :
        ⟪v, hφ.gnsRepresentation g v⟫_ℂ - ⟪w, hφ.gnsRepresentation g w⟫_ℂ =
          ⟪v - w, hφ.gnsRepresentation g v⟫_ℂ + ⟪w, hφ.gnsRepresentation g (v - w)⟫_ℂ)]
      calc ‖⟪v - w, hφ.gnsRepresentation g v⟫_ℂ + ⟪w, hφ.gnsRepresentation g (v - w)⟫_ℂ‖
          ≤ ‖v - w‖ * ‖hφ.gnsRepresentation g v‖ + ‖w‖ * ‖hφ.gnsRepresentation g (v - w)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = ‖v - w‖ * ‖v‖ + ‖w‖ * ‖v - w‖ := by
            rw [hφ.isUnitary_gnsRepresentation.norm_map, hφ.isUnitary_gnsRepresentation.norm_map]
        _ ≤ 7 / 9 := by nlinarith [hvw.le, hv_norm, hw_norm, norm_nonneg w, norm_nonneg (v - w)]
    have htri := norm_sub_norm_le (1 : ℂ) ⟪w, hφ.gnsRepresentation g w⟫_ℂ
    rw [norm_one] at htri; rw [hvv] at hdiff_norm; linarith
  by_contra hnot_bdd
  rw [isBounded_iff_forall_norm_le] at hnot_bdd
  push Not at hnot_bdd
  let l : Filter G := Filter.comap (fun g : G ↦ ‖c g‖) atTop
  have hl_neBot : l.NeBot := Filter.comap_neBot fun S hS ↦ by
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
    obtain ⟨_, ⟨g, rfl⟩, hgR⟩ := hnot_bdd R
    exact ⟨g, hR ‖c g‖ hgR.le⟩
  have hφ_lim : ∀ x y : G, Tendsto (fun g : G ↦ φ (x⁻¹ * (g * y))) l (𝓝 0) := by
    intro x y
    have hnorm_atTop : Tendsto (fun g : G ↦ ‖c (x⁻¹ * (g * y))‖) l atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      have hmem : {g : G | B + ‖c x‖ + ‖c y‖ ≤ ‖c g‖} ∈ l :=
        Filter.preimage_mem_comap (Filter.mem_atTop (B + ‖c x‖ + ‖c y‖))
      refine Filter.mem_of_superset hmem fun g hg ↦ ?_
      have hg_le : B + ‖c x‖ + ‖c y‖ ≤ ‖c g‖ := Set.mem_ofPred.mp hg
      have h1 : ‖c (x⁻¹ * (g * y))‖ = ‖c (g * y) - c x‖ := by
        rw [hc.norm_inv_mul, norm_sub_rev]
      have h2 : c (g * y) = π g (c y) + c g := hc g y
      have h3 : ‖π g (c y)‖ = ‖c y‖ := (π g).norm_map (c y)
      have htri1 : ‖c g‖ ≤ ‖c (g * y)‖ + ‖π g (c y)‖ := by
        simpa [h2] using norm_sub_le (π g (c y) + c g) (π g (c y))
      have htri2 : ‖c (g * y)‖ ≤ ‖c x‖ + ‖c (g * y) - c x‖ := norm_le_insert' (c (g * y)) (c x)
      change B ≤ ‖c (x⁻¹ * (g * y))‖
      linarith
    have hsq_atTop : Tendsto (fun g : G ↦ t * ‖c (x⁻¹ * (g * y))‖ ^ 2) l atTop :=
      Filter.Tendsto.const_mul_atTop ht_pos
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm_atTop)
    have hreal_lim : Tendsto (fun g : G ↦ Real.exp (-(t * ‖c (x⁻¹ * (g * y))‖ ^ 2))) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsq_atTop)
    exact ((Complex.continuous_ofReal.tendsto 0).comp hreal_lim :
      Tendsto (fun g : G ↦ (Real.exp (-(t * ‖c (x⁻¹ * (g * y))‖ ^ 2)) : ℂ)) l (𝓝 0))
  have hw_lim : ∀ u ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
      ∀ z ∈ Submodule.span ℂ (Set.range hφ.gnsVector),
      Tendsto (fun g : G ↦ ⟪u, hφ.gnsRepresentation g z⟫_ℂ) l (𝓝 0) := fun u hu ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩ z hz; refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, rfl⟩
        have heq : (fun g : G ↦ ⟪hφ.gnsVector x, hφ.gnsRepresentation g (hφ.gnsVector y)⟫_ℂ) =
            fun g : G ↦ φ (x⁻¹ * (g * y)) :=
          funext fun g ↦ by rw [hφ.gnsRepresentation_gnsVector, hφ.inner_gnsVector]
        rw [heq]; exact hφ_lim x y
      · simp
      · intro _ _ _ _ ih₁ ih₂; simpa only [map_add, inner_add_right, add_zero] using ih₁.add ih₂
      · intro a _ _ ih; simpa only [map_smul, inner_smul_right, mul_zero] using ih.const_mul a
    · intro _ _; simp
    · intro _ _ _ _ ih₁ ih₂ z hz
      simpa only [inner_add_left, add_zero] using (ih₁ z hz).add (ih₂ z hz)
    · intro a _ _ ih z hz
      simpa only [inner_smul_left, mul_zero] using (ih z hz).const_mul (starRingEnd ℂ a)
  have hzero := (hw_lim w hw_mem w hw_mem).norm
  rw [norm_zero] at hzero
  obtain ⟨g, hg⟩ := (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))).exists
  linarith [hcoeff_lb g, Set.mem_ofPred.mp hg]

/-- **Cornulier–Watatani Theorem (`(FH) ⟹ (FW)`)**: every group `G : Type u` with Serre's
Property $(\mathrm{FH})$ has Cornulier's Property $(\mathrm{FW})$. -/
theorem HasPropertyFH.hasPropertyFW {G : Type u} [Group G] (hG : HasPropertyFH.{u} G) :
    HasPropertyFW G := by
  classical
  rw [hasPropertyFW_iff]
  intro S _ A hA
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let H := lp (fun _ : S ↦ ℝ) 2
  let π : G →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun g := Wallspace.lpPermLinearIsometryEquiv (MulAction.toPerm g)
      map_one' := by ext u s; simp
      map_mul' g₁ g₂ := by ext u s; simp [mul_inv_rev, mul_smul] }
  let d : G → S → ℝ := fun g s ↦
    (g • A).indicator (fun _ ↦ (1 : ℝ)) s - A.indicator (fun _ ↦ (1 : ℝ)) s
  have hd_mem : ∀ g : G, Memℓp (d g) 2 := fun g ↦ by
    have hsupp : Function.support (d g) ⊆ (g • A) ∆ A := by
      intro s hs
      rw [Function.mem_support] at hs
      by_cases h1 : s ∈ g • A <;> by_cases h2 : s ∈ A <;> simp [d, h1, h2] at hs
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    have hfin : (Function.support (d g)).Finite := (hA g).subset hsupp
    refine memℓp_gen (summable_of_ne_finset_zero (s := hfin.toFinset) fun s hs ↦ ?_)
    have hd0 : d g s = 0 := by
      by_contra hne; exact hs (hfin.mem_toFinset.mpr hne)
    simp [hd0]
  let c : G → H := fun g ↦ ⟨d g, hd_mem g⟩
  have hc : IsLinearIsometricCocycle π c := by
    intro g h
    ext s
    change d (g * h) s = d h (g⁻¹ • s) + d g s
    have hsmul1 : g⁻¹ • s ∈ h • A ↔ s ∈ (g * h) • A := by
      constructor
      · rintro ⟨a, ha, ha_eq⟩
        dsimp only at ha_eq
        exact ⟨a, ha, by dsimp only; rw [mul_smul, ha_eq, smul_inv_smul]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by dsimp only; rw [mul_smul, inv_smul_smul]⟩
    have hsmul2 : g⁻¹ • s ∈ A ↔ s ∈ g • A := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
    have hi1 : (h • A).indicator (fun _ ↦ (1 : ℝ)) (g⁻¹ • s) =
        ((g * h) • A).indicator (fun _ ↦ (1 : ℝ)) s := by
      by_cases hm : s ∈ (g * h) • A
      · rw [Set.indicator_of_mem (hsmul1.mpr hm), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (fun h' ↦ hm (hsmul1.mp h')), Set.indicator_of_notMem hm]
    have hi2 : A.indicator (fun _ ↦ (1 : ℝ)) (g⁻¹ • s) =
        (g • A).indicator (fun _ ↦ (1 : ℝ)) s := by
      by_cases hm : s ∈ g • A
      · rw [Set.indicator_of_mem (hsmul2.mpr hm), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (fun h' ↦ hm (hsmul2.mp h')), Set.indicator_of_notMem hm]
    dsimp only [d]
    linarith
  obtain ⟨v, hv⟩ := hasPropertyFH_iff.mp hG H π c hc
  let f : S → ℝ := fun s ↦ A.indicator (fun _ ↦ (1 : ℝ)) s + (v : S → ℝ) s
  have hf_inv : ∀ (g : G) (s : S), f (g • s) = f s := by
    intro g s
    have hv_eq : (v : S → ℝ) ((g⁻¹)⁻¹ • s) + d g⁻¹ s = (v : S → ℝ) s :=
      congrArg (fun u : H ↦ (u : S → ℝ) s) (hv g⁻¹)
    rw [inv_inv] at hv_eq
    have hind : (g⁻¹ • A).indicator (fun _ ↦ (1 : ℝ)) s =
        A.indicator (fun _ ↦ (1 : ℝ)) (g • s) := by
      by_cases hm : g • s ∈ A
      · have hm' : s ∈ g⁻¹ • A := ⟨g • s, hm, inv_smul_smul g s⟩
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
      · have hm' : s ∉ g⁻¹ • A := by
          rintro ⟨a, ha, rfl⟩; exact hm (by dsimp only; rwa [smul_inv_smul])
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
    dsimp only [f, d] at hv_eq ⊢
    linarith [hv_eq, hind]
  let B : Set S := {s : S | (1 / 2 : ℝ) ≤ f s}
  refine MulAction.isTransfixed_iff.mpr ⟨B, fun g b hb ↦ ?_, ?_⟩
  · change (1 / 2 : ℝ) ≤ f (g • b)
    rw [hf_inv g b]
    exact hb
  · have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : Summable (fun s : S ↦ ‖(v : S → ℝ) s‖ ^ (2 : ℝ)) := by
      simpa using (memℓp_gen_iff hp).mp v.2
    have hfin_v : {s : S | (1 / 4 : ℝ) ≤ ‖(v : S → ℝ) s‖ ^ (2 : ℝ)}.Finite := by
      have hlt : ∀ᶠ s in cofinite, ‖(v : S → ℝ) s‖ ^ (2 : ℝ) < 1 / 4 :=
        hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      refine (eventually_cofinite.mp hlt).subset fun s hs hlt_s ↦ ?_
      linarith [Set.mem_ofPred.mp hs]
    refine hfin_v.subset fun s hs ↦ ?_
    have hv_half : (1 / 2 : ℝ) ≤ |(v : S → ℝ) s| := by
      rcases hs with ⟨hsA, hsB⟩ | ⟨hsB, hsA⟩
      · have hf_lt : f s < 1 / 2 := not_le.mp hsB
        have hA1 : A.indicator (fun _ ↦ (1 : ℝ)) s = 1 := Set.indicator_of_mem hsA _
        have hvs : (1 / 2 : ℝ) < -(v : S → ℝ) s := by dsimp only [f] at hf_lt; linarith
        exact hvs.le.trans (neg_le_abs _)
      · have hf_ge : (1 / 2 : ℝ) ≤ f s := hsB
        have hA0 : A.indicator (fun _ ↦ (1 : ℝ)) s = 0 := Set.indicator_of_notMem hsA _
        have hvs : (1 / 2 : ℝ) ≤ (v : S → ℝ) s := by dsimp only [f] at hf_ge; linarith
        exact hvs.trans (le_abs_self _)
    change (1 / 4 : ℝ) ≤ ‖(v : S → ℝ) s‖ ^ (2 : ℝ)
    rw [Real.rpow_two, Real.norm_eq_abs]
    nlinarith [abs_nonneg ((v : S → ℝ) s)]

/-- **Cornulier–Watatani Corollary (`(T) ⟹ (FW)`)**: every discrete group with Kazhdan's
Property $(\mathrm{T})$ has Cornulier's Property $(\mathrm{FW})$. -/
theorem HasPropertyT.hasPropertyFW {G : Type u} [Group G] (hG : HasPropertyT G) :
    HasPropertyFW G :=
  hG.hasPropertyFH.hasPropertyFW

/-- **Watatani's Theorem (`(T) ⟹ (FA)`)**: every discrete group with Kazhdan's Property
$(\mathrm{T})$ has Serre's Property $(\mathrm{FA})$ for actions on trees. -/
theorem HasPropertyT.hasPropertyFA {G : Type u} [Group G] (hG : HasPropertyT G) :
    HasPropertyFA.{v, w} G :=
  hG.hasPropertyFW.hasPropertyFA

/-- A group `G` is finite if and only if it has both Kazhdan's Property $(\mathrm{T})$ and
Cornulier's Property $(\mathrm{PW})$. -/
theorem finite_iff_hasPropertyT_and_hasPropertyPW {G : Type u} [Group G] :
    Finite G ↔ HasPropertyT G ∧ HasPropertyPW G :=
  ⟨fun _ ↦ ⟨hasPropertyT_of_finite G,
    hasPropertyPW_multiplicative_int.of_ker_finite (1 : G →* Multiplicative ℤ) (Set.toFinite _)⟩,
    fun ⟨hT, hPW⟩ ↦ finite_of_hasPropertyFW_of_hasPropertyPW hT.hasPropertyFW hPW⟩

/-! ### Bounded Cohomology and Homogeneous Quasimorphism Rigidity -/

/-- On a discrete amenable group `G`, bounded group cohomology `H_b^{n+1}(G; ℝ)` with trivial real
coefficients is a subsingleton for all `n : ℕ`, and every homogeneous quasimorphism `φ : G → ℝ` is
additive (`φ (x * y) = φ x + φ y`). -/
theorem amenable_boundedCohomology_subsingleton_and_hqm_additive (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    (∀ n : ℕ, Subsingleton (groupCohomology.BoundedCohomology (Representation.trivial ℝ G ℝ)
      (n + 1))) ∧
      (∀ φ : G → ℝ, IsHomogeneousQuasimorphism φ → ∀ x y : G, φ (x * y) = φ x + φ y) :=
  ⟨fun _ ↦ inferInstance,
    forall_stableCommutatorLength_eq_zero_iff.mp stableCommutatorLength_eq_zero_of_amenable⟩

/-- If `G` has Kazhdan's Property $(\mathrm{T})$, then every homogeneous quasimorphism `φ : G → ℝ`
with `quasimorphismDefect φ = 0` vanishes identically. -/
theorem HasPropertyT.hqm_eq_zero_of_quasimorphismDefect_eq_zero {G : Type u} [Group G]
    (hG : HasPropertyT G) {φ : G → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (hdef : quasimorphismDefect φ = 0) : ∀ g : G, φ g = 0 := by
  have hmul : ∀ x y : G, φ (x * y) = φ x + φ y :=
    (isHomogeneousQuasimorphism_iff.mp hφ).1.quasimorphismDefect_eq_zero_iff.mp hdef
  have hone : φ 1 = 0 := by
    have h11 := hmul 1 1
    rw [mul_one] at h11
    linarith
  let f : Additive G →+ ℝ :=
    { toFun x := φ (Additive.toMul x)
      map_zero' := hone
      map_add' x y := hmul (Additive.toMul x) (Additive.toMul y) }
  have hf : f = 0 := hG.addMonoidHom_real_eq_zero f
  exact fun g ↦ congrArg (fun ψ : Additive G →+ ℝ ↦ ψ (Additive.ofMul g)) hf

end Group

/-! ### Subgroup Families, Classifying Spaces `E_ℱ G`, and Lück–Weiermann Extensions -/

namespace Subgroup

/-- The family $\mathcal{F}_{\mathrm{Am}}(G)$ of subgroups `H ≤ G` that are amenable when equipped
with the discrete topology `⊥ : TopologicalSpace H`. -/
def amenableSubgroupFamily (G : Type u) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G |
    let _ : TopologicalSpace H := ⊥
    have : DiscreteTopology H := discreteTopology_bot H
    TauCeti.Amenable H}

/-- Definitional unfolding of `Subgroup.amenableSubgroupFamily`. -/
theorem amenableSubgroupFamily_def (G : Type u) [Group G] :
    amenableSubgroupFamily G =
      {H : Subgroup G |
        let _ : TopologicalSpace H := ⊥
        have : DiscreteTopology H := discreteTopology_bot H
        TauCeti.Amenable H} := rfl

/-- Membership characterization for `Subgroup.amenableSubgroupFamily` via discrete amenability. -/
@[simp, grind =]
theorem mem_amenableSubgroupFamily_iff {G : Type u} [Group G] (H : Subgroup G) :
    H ∈ amenableSubgroupFamily G ↔
      (let _ : TopologicalSpace H := ⊥
       have : DiscreteTopology H := discreteTopology_bot H
       TauCeti.Amenable H) := Iff.rfl

/-- A subgroup `H ≤ G` belongs to `Subgroup.amenableSubgroupFamily G` if and only if `H` admits
Følner sets. -/
theorem mem_amenableSubgroupFamily_iff_hasFoelnerSets {G : Type u} [Group G] (H : Subgroup G) :
    H ∈ amenableSubgroupFamily G ↔ TauCeti.HasFoelnerSets H := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := discreteTopology_bot H
  exact TauCeti.amenable_iff_hasFoelnerSets (G := H)

/-- When the ambient group `G` carries a discrete topology, `H ∈ amenableSubgroupFamily G` is
equivalent to `TauCeti.Amenable H` for the induced discrete subgroup topology. -/
theorem mem_amenableSubgroupFamily_iff_amenable {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) :
    H ∈ amenableSubgroupFamily G ↔ TauCeti.Amenable H := by
  rw [mem_amenableSubgroupFamily_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets]

/-- The universal family $\mathcal{F}_{\mathrm{All}}(G)$ consisting of all subgroups of `G`. -/
def allSubgroupFamily (G : Type u) [Group G] : Set (Subgroup G) := Set.univ

/-- Definitional unfolding of `Subgroup.allSubgroupFamily`. -/
theorem allSubgroupFamily_def (G : Type u) [Group G] : allSubgroupFamily G = Set.univ := rfl

/-- Every subgroup `H ≤ G` belongs to `Subgroup.allSubgroupFamily G`. -/
@[simp, grind =]
theorem mem_allSubgroupFamily_iff {G : Type u} [Group G] (H : Subgroup G) :
    H ∈ allSubgroupFamily G ↔ True := Iff.rfl

/-- The collection `Subgroup.amenableSubgroupFamily G` of discrete-amenable subgroups is a
subgroup family of `G`. -/
theorem isSubgroupFamily_amenableSubgroupFamily (G : Type u) [Group G] :
    TauCeti.IsSubgroupFamily (amenableSubgroupFamily G) := by
  refine ⟨⟨⊥, ?_⟩, fun {H K} hH hKH ↦ ?_, fun g {H} hH ↦ ?_⟩
  · rw [mem_amenableSubgroupFamily_iff_hasFoelnerSets]
    exact (Group.IsElementaryAmenable.of_finite (⊥ : Subgroup G)).hasFoelnerSets
  · rw [mem_amenableSubgroupFamily_iff_hasFoelnerSets] at hH ⊢
    let _ : TopologicalSpace H := ⊥
    have : DiscreteTopology H := discreteTopology_bot H
    let _ : TopologicalSpace K := ⊥
    have : DiscreteTopology K := discreteTopology_bot K
    have : TauCeti.Amenable H := (TauCeti.amenable_iff_hasFoelnerSets (G := H)).mpr hH
    have : TauCeti.Amenable K :=
      TauCeti.Amenable.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
    exact TauCeti.Amenable.hasFoelnerSets
  · rw [mem_amenableSubgroupFamily_iff_hasFoelnerSets] at hH ⊢
    exact (MulEquiv.hasFoelnerSets_iff ((MulAut.conj g).subgroupMap H)).mp hH

/-- The universal collection `Subgroup.allSubgroupFamily G` is a subgroup family of `G`. -/
theorem isSubgroupFamily_allSubgroupFamily (G : Type u) [Group G] :
    TauCeti.IsSubgroupFamily (allSubgroupFamily G) :=
  ⟨⟨⊥, trivial⟩, fun {_ _} _ _ ↦ trivial, fun _ {_} _ ↦ trivial⟩

/-- Any intersection `⋂₀ S` of subgroup families of `G` is again a subgroup family of `G`. -/
theorem isSubgroupFamily_sInter {G : Type u} [Group G] {S : Set (Set (Subgroup G))}
    (hS : ∀ ℱ ∈ S, TauCeti.IsSubgroupFamily ℱ) : TauCeti.IsSubgroupFamily (⋂₀ S) :=
  ⟨⟨⊥, Set.mem_sInter.mpr fun ℱ hℱ ↦ (hS ℱ hℱ).bot_mem⟩,
    fun {_ _} hH hKH ↦ Set.mem_sInter.mpr fun ℱ hℱ ↦
      (hS ℱ hℱ).2.1 (Set.mem_sInter.mp hH ℱ hℱ) hKH,
    fun g {_} hH ↦ Set.mem_sInter.mpr fun ℱ hℱ ↦ (hS ℱ hℱ).2.2 g (Set.mem_sInter.mp hH ℱ hℱ)⟩

/-- Any indexed intersection `⋂ i, F i` of subgroup families of `G` is a subgroup family of `G`. -/
theorem isSubgroupFamily_iInter {G : Type u} [Group G] {ι : Sort*} {F : ι → Set (Subgroup G)}
    (hF : ∀ i, TauCeti.IsSubgroupFamily (F i)) : TauCeti.IsSubgroupFamily (⋂ i, F i) := by
  rw [← Set.sInter_range]
  exact isSubgroupFamily_sInter (by rintro _ ⟨i, rfl⟩; exact hF i)

/-- Every trivial subgroup of `G` is finite: `trivialSubgroupFamily G ⊆ finiteSubgroupFamily G`. -/
theorem trivialSubgroupFamily_subset_finiteSubgroupFamily (G : Type u) [Group G] :
    TauCeti.trivialSubgroupFamily G ⊆ TauCeti.finiteSubgroupFamily G := fun H hH ↦ by
  rw [TauCeti.mem_trivialSubgroupFamily_iff] at hH
  rw [TauCeti.mem_finiteSubgroupFamily_iff, hH]
  infer_instance

/-- Every virtually cyclic subgroup of `G` is amenable as a discrete group:
`virtuallyCyclicSubgroupFamily G ⊆ amenableSubgroupFamily G`. -/
theorem virtuallyCyclicSubgroupFamily_subset_amenableSubgroupFamily (G : Type u) [Group G] :
    TauCeti.virtuallyCyclicSubgroupFamily G ⊆ amenableSubgroupFamily G := fun H hH ↦ by
  obtain ⟨C, hC_cyc, hC_fin⟩ := (TauCeti.isVirtuallyCyclicGroup_iff H).mp hH
  rw [mem_amenableSubgroupFamily_iff_hasFoelnerSets]
  have : C.FiniteIndex := hC_fin
  rw [TauCeti.hasFoelnerSets_iff_of_finiteIndex C]
  have : IsMulCommutative C := ⟨⟨fun a b ↦ by
    obtain ⟨g, hg⟩ := hC_cyc.exists_generator
    obtain ⟨m, rfl⟩ := hg a
    obtain ⟨n, rfl⟩ := hg b
    rw [← zpow_add, ← zpow_add, add_comm]⟩⟩
  exact (Group.IsElementaryAmenable.of_comm C).hasFoelnerSets

/-- Every discrete-amenable subgroup belongs to `allSubgroupFamily G`. -/
theorem amenableSubgroupFamily_subset_allSubgroupFamily (G : Type u) [Group G] :
    amenableSubgroupFamily G ⊆ allSubgroupFamily G :=
  Set.subset_univ _

/-- Full subgroup-family inclusion hierarchy:
`trivialSubgroupFamily G ⊆ finiteSubgroupFamily G ⊆ virtuallyCyclicSubgroupFamily G ⊆
amenableSubgroupFamily G ⊆ allSubgroupFamily G`. -/
theorem subgroupFamily_inclusion_chain (G : Type u) [Group G] :
    TauCeti.trivialSubgroupFamily G ⊆ TauCeti.finiteSubgroupFamily G ∧
      TauCeti.finiteSubgroupFamily G ⊆ TauCeti.virtuallyCyclicSubgroupFamily G ∧
      TauCeti.virtuallyCyclicSubgroupFamily G ⊆ amenableSubgroupFamily G ∧
      amenableSubgroupFamily G ⊆ allSubgroupFamily G :=
  ⟨trivialSubgroupFamily_subset_finiteSubgroupFamily G,
    TauCeti.finiteSubgroupFamily_subset_virtuallyCyclicSubgroupFamily G,
    virtuallyCyclicSubgroupFamily_subset_amenableSubgroupFamily G,
    amenableSubgroupFamily_subset_allSubgroupFamily G⟩

/-- A singleton `PUnit` equipped with the trivial `G`-action is a classifying `G`-space for
`Subgroup.allSubgroupFamily G`. -/
theorem isClassifyingGSpace_allSubgroupFamily_punit (G : Type u) [Group G] :
    @TauCeti.IsClassifyingGSpace G _ (allSubgroupFamily G) PUnit.{v + 1} _
      (TauCeti.punitTrivialMulAction G) := by
  let _ : MulAction G PUnit.{v + 1} := TauCeti.punitTrivialMulAction G
  refine ⟨fun H _ ↦ ?_, fun _ hnot ↦ False.elim (hnot trivial)⟩
  have : Nonempty (MulAction.fixedPoints H PUnit.{v + 1}) := ⟨⟨PUnit.unit, fun _ ↦ rfl⟩⟩
  infer_instance

/-- A map `p : E → Y` between topological `G`-spaces is a **relative `(𝒢, ℱ)`-classifying
extension** (modeling the Lück–Weiermann relative pushout from $E_{\mathcal{F}} G$ to
$E_{\mathcal{G}} G$) if `E` is a classifying `G`-space for `ℱ`, `Y` is a classifying `G`-space for
`𝒢`, `p` is continuous and `G`-equivariant, and every point `y ∉ Set.range p` has stabilizer in
`𝒢 \ ℱ`. -/
def IsRelativeClassifyingExtension {G : Type*} [Group G] (𝒢 ℱ : Set (Subgroup G))
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [MulAction G E] [MulAction G Y]
    (p : E → Y) : Prop :=
  TauCeti.IsClassifyingGSpace ℱ E ∧
    TauCeti.IsClassifyingGSpace 𝒢 Y ∧
    Continuous p ∧
    (∀ (g : G) (x : E), p (g • x) = g • p x) ∧
    ∀ y : Y, y ∉ Set.range p → MulAction.stabilizer G y ∈ 𝒢 \ ℱ

/-- Definitional unfolding of `Subgroup.IsRelativeClassifyingExtension`. -/
theorem isRelativeClassifyingExtension_def {G : Type*} [Group G] (𝒢 ℱ : Set (Subgroup G))
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [MulAction G E] [MulAction G Y]
    (p : E → Y) :
    IsRelativeClassifyingExtension 𝒢 ℱ p =
      (TauCeti.IsClassifyingGSpace ℱ E ∧
        TauCeti.IsClassifyingGSpace 𝒢 Y ∧
        Continuous p ∧
        (∀ (g : G) (x : E), p (g • x) = g • p x) ∧
        ∀ y : Y, y ∉ Set.range p → MulAction.stabilizer G y ∈ 𝒢 \ ℱ) := rfl

/-- Equivalence characterization of `Subgroup.IsRelativeClassifyingExtension`. -/
@[simp, grind =]
theorem isRelativeClassifyingExtension_iff {G : Type*} [Group G] {𝒢 ℱ : Set (Subgroup G)}
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [MulAction G E] [MulAction G Y]
    {p : E → Y} :
    IsRelativeClassifyingExtension 𝒢 ℱ p ↔
      TauCeti.IsClassifyingGSpace ℱ E ∧
        TauCeti.IsClassifyingGSpace 𝒢 Y ∧
        Continuous p ∧
        (∀ (g : G) (x : E), p (g • x) = g • p x) ∧
        ∀ y : Y, y ∉ Set.range p → MulAction.stabilizer G y ∈ 𝒢 \ ℱ := Iff.rfl

/-- Concrete Lück–Weiermann relative classifying extension witness for `G = Multiplicative ℤ`: the
collapse map `ℝ → PUnit` from `ℝ` (with integer translation action, classifying
`trivialSubgroupFamily`) to `PUnit` (with trivial action, classifying `allSubgroupFamily`) is a
relative classifying extension whose target stabilizer is `⊤ ∈ allSubgroupFamily \
trivialSubgroupFamily`. -/
theorem isRelativeClassifyingExtension_real_punit_multiplicative_int :
    @IsRelativeClassifyingExtension (Multiplicative ℤ) _
      (allSubgroupFamily (Multiplicative ℤ))
      (TauCeti.trivialSubgroupFamily (Multiplicative ℤ))
      ℝ PUnit.{v + 1} _ _ TauCeti.intTranslationMulAction
      (TauCeti.punitTrivialMulAction (Multiplicative ℤ)) (fun _ ↦ PUnit.unit) ∧
      @MulAction.stabilizer (Multiplicative ℤ) PUnit.{v + 1} _
        (TauCeti.punitTrivialMulAction (Multiplicative ℤ)) PUnit.unit ∈
        allSubgroupFamily (Multiplicative ℤ) \
          TauCeti.trivialSubgroupFamily (Multiplicative ℤ) := by
  let _ : MulAction (Multiplicative ℤ) ℝ := TauCeti.intTranslationMulAction
  let _ : MulAction (Multiplicative ℤ) PUnit.{v + 1} :=
    TauCeti.punitTrivialMulAction (Multiplicative ℤ)
  have hE : TauCeti.IsClassifyingGSpace
      (TauCeti.trivialSubgroupFamily (Multiplicative ℤ)) ℝ :=
    ((TauCeti.isProperClassifyingGSpace_iff_trivialSubgroupFamily (Multiplicative ℤ) ℝ).mp
      TauCeti.isProperClassifyingGSpace_real_int).2
  have hstab : MulAction.stabilizer (Multiplicative ℤ) PUnit.unit ∈
      allSubgroupFamily (Multiplicative ℤ) \
        TauCeti.trivialSubgroupFamily (Multiplicative ℤ) := by
    refine ⟨trivial, fun hbot ↦ ?_⟩
    rw [TauCeti.mem_trivialSubgroupFamily_iff] at hbot
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈
        MulAction.stabilizer (Multiplicative ℤ) PUnit.unit := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    exact one_ne_zero (Multiplicative.ofAdd.injective hmem)
  exact ⟨⟨hE, isClassifyingGSpace_allSubgroupFamily_punit (Multiplicative ℤ), continuous_const,
    fun _ _ ↦ rfl, fun y _ ↦ Subsingleton.elim PUnit.unit y ▸ hstab⟩, hstab⟩

/-- **Equivariant Obstruction for Classifying Spaces**: if `ℱ ⊂ 𝒢` is a strict inclusion of
subgroup sets and `Eℱ`, `E𝒢` are classifying `G`-spaces for `ℱ` and `𝒢`, then there exists no
`G`-equivariant map `E𝒢 → Eℱ`. -/
theorem not_exists_equivariant_of_ssubset_classifyingGSpace {G : Type u} [Group G]
    {ℱ 𝒢 : Set (Subgroup G)} (hss : ℱ ⊂ 𝒢) {Eℱ : Type v} {E𝒢 : Type w}
    [TopologicalSpace Eℱ] [TopologicalSpace E𝒢] [MulAction G Eℱ] [MulAction G E𝒢]
    (hEℱ : TauCeti.IsClassifyingGSpace ℱ Eℱ) (hE𝒢 : TauCeti.IsClassifyingGSpace 𝒢 E𝒢) :
    ¬ ∃ f : E𝒢 → Eℱ, ∀ (g : G) (x : E𝒢), f (g • x) = g • f x := by
  obtain ⟨H, hH𝒢, hHℱ⟩ := Set.exists_of_ssubset hss
  have hcontr : ContractibleSpace (MulAction.fixedPoints H E𝒢) := hE𝒢.1 H hH𝒢
  have hempty : IsEmpty (MulAction.fixedPoints H Eℱ) := hEℱ.2 H hHℱ
  obtain ⟨hv⟩ := @ContractibleSpace.hequiv_unit (MulAction.fixedPoints H E𝒢) _ hcontr
  let x : MulAction.fixedPoints H E𝒢 := hv.invFun ()
  rintro ⟨f, hf⟩
  exact hempty.false ⟨f x.1, fun h ↦ (hf h.1 x.1).symm.trans (congrArg f (x.2 h))⟩

end Subgroup

end
