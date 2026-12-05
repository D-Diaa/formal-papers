/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import TauCeti.GroupTheory.Amenable.Int
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum

import PaperLib.Analysis.StarAlgebra.EnvelopingGNS
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Full Group C⋆-Algebras

This module constructs the full (maximal) group C⋆-algebra `CStarAlgebra.FullGroupCStar G` of a
discrete group `G` as the universal enveloping C⋆-algebra of the complex group ⋆-algebra
`MonoidAlgebra ℂ G`, establishes its universal property for unitary group representations and
functoriality in `G`, characterizes positivity via faithful representations, universal unitary
representations, and faithful direct sums, constructs the canonical quotient onto the reduced group
C⋆-algebra `PaperLib.ReducedGroupCStar G`, and proves via Følner sets that this quotient is an
isometric ⋆-isomorphism whenever `G` is amenable, endowing `FullGroupCStar G` with a faithful
canonical tracial state.

## Main declarations

* `MonoidAlgebra.cstarSeminorm_le_l1`, `MonoidAlgebra.instIsCStarBounded`: every C⋆-seminorm on
  `MonoidAlgebra ℂ G` is bounded by the `ℓ¹`-norm, making `MonoidAlgebra ℂ G` C⋆-bounded (scoped in
  `GroupStarAlgebra`).
* `CStarAlgebra.FullGroupCStar`, `CStarAlgebra.toFullGroupCStar`,
  `CStarAlgebra.denseRange_toFullGroupCStar`, `CStarAlgebra.norm_toFullGroupCStar`,
  `CStarAlgebra.fullGroupCStar_hom_ext`, `CStarAlgebra.fullGroupCStarGen`,
  `CStarAlgebra.fullGroupCStarGen_coe_eq`, `CStarAlgebra.realToFullGroupCStar`: the full group
  C⋆-algebra equipped with its spectral order, canonical complex and real group-algebra embeddings,
  and generating unitaries.
* `CStarAlgebra.fullGroupCStarLiftUnitary`, `CStarAlgebra.fullGroupCStarRep`,
  `CStarAlgebra.FullGroupCStar.map`: universal lifting of unitary homomorphisms and unitary
  continuous representations, and functoriality in group homomorphisms.
* `CStarAlgebra.FullGroupCStar.nonneg_iff_map_nonneg_of_injective`,
  `CStarAlgebra.FullGroupCStar.nonneg_iff_forall_unitary_rep`,
  `CStarAlgebra.FullGroupCStar.nonneg_iff_forall_unitary_rep_inner`,
  `CStarAlgebra.FullGroupCStar.nonneg_iff_forall_family_nonneg`: positivity characterizations in
  `FullGroupCStar G`.
* `CStarAlgebra.fullGroupCStarToReduced`, `CStarAlgebra.surjective_fullGroupCStarToReduced`,
  `CStarAlgebra.isometry_fullGroupCStarToReduced`,
  `CStarAlgebra.injective_fullGroupCStarToReduced`, `CStarAlgebra.fullGroupCStarEquivReduced`,
  `CStarAlgebra.amenableCanonicalTrace`,
  `CStarAlgebra.amenableCanonicalTrace_star_mul_self_eq_zero_iff`: canonical surjection onto the
  reduced group C⋆-algebra, isometric isomorphism for amenable discrete groups, and faithful
  canonical tracial state.
* `CStarAlgebra.fullGroupCStarGen_multiplicative_int_ne_one`,
  `CStarAlgebra.amenableCanonicalTrace_multiplicative_int_witness`,
  `CStarAlgebra.zmodTwoPosElem_nonneg_and_ne_zero`,
  `CStarAlgebra.zmodTwoSelfAdjointGen_isSelfAdjoint_and_not_nonneg`: concrete nontrivial witnesses
  on `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.
-/

@[expose] public section

universe u v w

noncomputable section

/-! ### C⋆-Boundedness of `MonoidAlgebra ℂ G` -/

namespace MonoidAlgebra
section CStarBounded
open scoped GroupStarAlgebra
variable {G : Type*} [Group G]
/-- Every C⋆-seminorm on `MonoidAlgebra ℂ G` evaluates to at most `1` on each group generator
`single g 1` (under `open scoped GroupStarAlgebra`). -/
theorem cstarSeminorm_single_one_le_one (p : CStarSeminorm (MonoidAlgebra ℂ G)) (g : G) :
    p (single g (1 : ℂ)) ≤ 1 := by
  have hsq : p (single g (1 : ℂ)) ^ 2 ≤ 1 := by
    rw [sq, ← p.map_star_mul_self, star_single_of_group, star_one, single_mul_single,
      inv_mul_cancel, mul_one, ← one_def]
    exact p.map_one_le_one
  exact (sq_le_one_iff₀ (p.apply_nonneg _)).mp hsq

/-- Every C⋆-seminorm on `MonoidAlgebra ℂ G` satisfies `p (single g c) ≤ ‖c‖`
(under `open scoped GroupStarAlgebra`). -/
theorem cstarSeminorm_single_le (p : CStarSeminorm (MonoidAlgebra ℂ G)) (g : G) (c : ℂ) :
    p (single g c) ≤ ‖c‖ := by
  have hsmul : single g c = c • single g (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [hsmul, p.map_smul_eq_mul]
  exact mul_le_of_le_one_right (norm_nonneg c) (cstarSeminorm_single_one_le_one p g)

private lemma cstarSeminorm_sum_le (p : CStarSeminorm (MonoidAlgebra ℂ G)) {ι : Type*}
    (s : Finset ι) (f : ι → MonoidAlgebra ℂ G) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (p.map_add_le_add _ _).trans (add_le_add_right ih _)

/-- **ℓ¹-domination of C⋆-seminorms on `ℂ[G]`**: every C⋆-seminorm `p` on `MonoidAlgebra ℂ G`
satisfies `p a ≤ ∑ g ∈ a.coeff.support, ‖a.coeff g‖` (under `open scoped GroupStarAlgebra`). -/
theorem cstarSeminorm_le_l1 (p : CStarSeminorm (MonoidAlgebra ℂ G)) (a : MonoidAlgebra ℂ G) :
    p a ≤ ∑ g ∈ a.coeff.support, ‖a.coeff g‖ := by
  conv_lhs => rw [← sum_coeff_single a]
  rw [Finsupp.sum]
  exact (cstarSeminorm_sum_le p _ _).trans
    (Finset.sum_le_sum fun g _ ↦ cstarSeminorm_single_le p g (a.coeff g))

/-- `MonoidAlgebra ℂ G` is C⋆-bounded for every group `G`.
Enable with `open scoped GroupStarAlgebra`. -/
theorem instIsCStarBounded : StarAlgebra.IsCStarBounded (MonoidAlgebra ℂ G) :=
  StarAlgebra.IsCStarBounded.of_le (fun a ↦ ∑ g ∈ a.coeff.support, ‖a.coeff g‖)
    cstarSeminorm_le_l1
scoped[GroupStarAlgebra] attribute [instance] MonoidAlgebra.instIsCStarBounded
end CStarBounded
end MonoidAlgebra

/-! ### Full Group C⋆-Algebra `CStarAlgebra.FullGroupCStar G` -/

namespace CStarAlgebra

section DefinitionAndInstances
open scoped GroupStarAlgebra
/-- The **full (maximal) group C⋆-algebra** `C*[G]` of a discrete group `G`, defined as the
universal enveloping C⋆-algebra of the complex group ⋆-algebra `MonoidAlgebra ℂ G`. -/
def FullGroupCStar (G : Type u) [Group G] : Type u :=
  StarAlgebra.EnvelopingCStarAlgebra (MonoidAlgebra ℂ G)

/-- Canonical unital C⋆-algebra structure on `FullGroupCStar G`. -/
instance instCStarAlgebraFullGroupCStar (G : Type u) [Group G] :
    CStarAlgebra (FullGroupCStar G) :=
  inferInstanceAs <| CStarAlgebra (StarAlgebra.EnvelopingCStarAlgebra (MonoidAlgebra ℂ G))

/-- Canonical spectral partial order on `FullGroupCStar G`. -/
instance instPartialOrderFullGroupCStar (G : Type u) [Group G] :
    PartialOrder (FullGroupCStar G) :=
  CStarAlgebra.spectralOrder (FullGroupCStar G)

/-- Canonical `StarOrderedRing` structure on `FullGroupCStar G`. -/
instance instStarOrderedRingFullGroupCStar (G : Type u) [Group G] :
    StarOrderedRing (FullGroupCStar G) :=
  CStarAlgebra.spectralOrderedRing (FullGroupCStar G)

/-- Canonical unital complex ⋆-algebra homomorphism `ℂ[G] →⋆ₐ[ℂ] C*[G]` into the full group
C⋆-algebra (under `open scoped GroupStarAlgebra`). -/
def toFullGroupCStar (G : Type u) [Group G] : MonoidAlgebra ℂ G →⋆ₐ[ℂ] FullGroupCStar G :=
  StarAlgebra.toEnveloping (MonoidAlgebra ℂ G)

/-- Definitional identification of `toFullGroupCStar G` with
`StarAlgebra.toEnveloping (MonoidAlgebra ℂ G)`. -/
theorem toFullGroupCStar_def (G : Type u) [Group G] :
    toFullGroupCStar G = StarAlgebra.toEnveloping (MonoidAlgebra ℂ G) := rfl

/-- The canonical image of `MonoidAlgebra ℂ G` is dense in `FullGroupCStar G`. -/
theorem denseRange_toFullGroupCStar (G : Type u) [Group G] :
    DenseRange (toFullGroupCStar G) :=
  StarAlgebra.denseRange_toEnveloping
variable {G : Type u} [Group G]
/-- The norm on `FullGroupCStar G` pulls back along `toFullGroupCStar G` to the enveloping
C⋆-seminorm of `MonoidAlgebra ℂ G`. -/
@[simp, grind =] theorem norm_toFullGroupCStar (a : MonoidAlgebra ℂ G) :
    ‖toFullGroupCStar G a‖ = StarAlgebra.envelopingSeminorm (MonoidAlgebra ℂ G) a :=
  StarAlgebra.norm_toEnveloping a

/-- An element of `MonoidAlgebra ℂ G` vanishes in `FullGroupCStar G` iff its enveloping
C⋆-seminorm is zero. -/
@[simp, grind =] theorem toFullGroupCStar_eq_zero_iff {a : MonoidAlgebra ℂ G} :
    toFullGroupCStar G a = 0 ↔ StarAlgebra.envelopingSeminorm (MonoidAlgebra ℂ G) a = 0 :=
  StarAlgebra.toEnveloping_eq_zero_iff

/-- Unital ⋆-homomorphisms out of `FullGroupCStar G` into a C⋆-algebra are determined on
`MonoidAlgebra ℂ G`. -/
@[ext] theorem fullGroupCStar_hom_ext {B : Type*} [CStarAlgebra B]
    {φ ψ : FullGroupCStar G →⋆ₐ[ℂ] B}
    (h : φ.comp (toFullGroupCStar G) = ψ.comp (toFullGroupCStar G)) : φ = ψ :=
  StarAlgebra.enveloping_hom_ext h
end DefinitionAndInstances

section Generators
open scoped GroupStarAlgebra
/-- Canonical group homomorphism `G →* unitary (FullGroupCStar G)` sending each group element `g`
to its generating unitary in `FullGroupCStar G`. -/
def fullGroupCStarGen (G : Type u) [Group G] : G →* unitary (FullGroupCStar G) :=
  (MonoidAlgebra.liftUnitary ℂ).symm (toFullGroupCStar G)

private instance instStarModuleRealFullGroupCStar (G : Type u) [Group G] :
    StarModule ℝ (FullGroupCStar G) where
  star_smul r x := by
    rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.coe_smul, star_trivial r]

/-- Canonical unital real ⋆-algebra homomorphism `ℝ[G] →⋆ₐ[ℝ] C*[G]` sending each basis element
`single g r` to `(r : ℂ) • (fullGroupCStarGen G g : FullGroupCStar G)`
(under `open scoped GroupStarAlgebra`). -/
def realToFullGroupCStar (G : Type u) [Group G] : MonoidAlgebra ℝ G →⋆ₐ[ℝ] FullGroupCStar G :=
  MonoidAlgebra.liftUnitary ℝ (fullGroupCStarGen G)

/-- Definitional formula unfolding `realToFullGroupCStar G`. -/
theorem realToFullGroupCStar_def (G : Type u) [Group G] :
    realToFullGroupCStar G = MonoidAlgebra.liftUnitary ℝ (fullGroupCStarGen G) := rfl
variable {G : Type u} [Group G]
/-- Formula expressing the coercion of `fullGroupCStarGen G g` as
`toFullGroupCStar G (MonoidAlgebra.single g 1)`. -/
theorem fullGroupCStarGen_coe_eq (g : G) :
    (fullGroupCStarGen G g : FullGroupCStar G) = toFullGroupCStar G (MonoidAlgebra.single g 1) :=
  MonoidAlgebra.coe_liftUnitary_symm_apply ℂ (toFullGroupCStar G) g

/-- The involution of a generating unitary in `FullGroupCStar G` is the generator of the inverse. -/
@[simp, grind =] theorem star_fullGroupCStarGen (g : G) :
    star (fullGroupCStarGen G g : FullGroupCStar G) = (fullGroupCStarGen G g⁻¹ : _) := by
  rw [fullGroupCStarGen_coe_eq, fullGroupCStarGen_coe_eq, ← map_star,
    MonoidAlgebra.star_single_of_group, star_one]

/-- `toFullGroupCStar G` sends a basis monomial `single g c` to `c • fullGroupCStarGen G g`. -/
theorem toFullGroupCStar_single (g : G) (c : ℂ) :
    toFullGroupCStar G (MonoidAlgebra.single g c) = c • (fullGroupCStarGen G g : _) := by
  rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, fullGroupCStarGen_coe_eq]

/-- Unital ⋆-homomorphisms out of `FullGroupCStar G` into a C⋆-algebra are determined on the
generating unitaries `fullGroupCStarGen G g`. -/
theorem fullGroupCStar_hom_ext_gen {B : Type*} [CStarAlgebra B]
    {φ ψ : FullGroupCStar G →⋆ₐ[ℂ] B}
    (h : ∀ g : G, φ (fullGroupCStarGen G g) = ψ (fullGroupCStarGen G g)) : φ = ψ := by
  refine fullGroupCStar_hom_ext (StarAlgHom.ext fun x ↦ ?_)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    simp only [StarAlgHom.comp_apply] at hx hy ⊢; rw [map_add, map_add, map_add, hx, hy]
  | single g c => simp [toFullGroupCStar_single, h g]

/-- `realToFullGroupCStar G` sends `single g r` to `(r : ℂ) • (fullGroupCStarGen G g)`. -/
theorem realToFullGroupCStar_single (g : G) (r : ℝ) :
    realToFullGroupCStar G (MonoidAlgebra.single g r) = (r : ℂ) • (fullGroupCStarGen G g : _) := by
  rw [realToFullGroupCStar_def, MonoidAlgebra.liftUnitary_apply_single, Complex.coe_smul]

/-- Relating `realToFullGroupCStar G` to `toFullGroupCStar G` via scalar extension `ℝ → ℂ`. -/
theorem realToFullGroupCStar_eq_toFullGroupCStar (a : MonoidAlgebra ℝ G) :
    realToFullGroupCStar G a =
      toFullGroupCStar G (MonoidAlgebra.mapAlgHom (M := G) (Algebra.ofId ℝ ℂ) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g r =>
    rw [realToFullGroupCStar_single, MonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply,
      Complex.coe_algebraMap, toFullGroupCStar_single]
end Generators

/-! ### Universal Property, Unitary Representations, and Functoriality -/

section UniversalProperty
open scoped GroupStarAlgebra
variable {G : Type u} [Group G]
/-- **Universal property of `FullGroupCStar G`**: unitary group homomorphisms `G →* unitary B`
into any unital C⋆-algebra `B` correspond bijectively to unital ⋆-homomorphisms
`FullGroupCStar G →⋆ₐ[ℂ] B`. -/
def fullGroupCStarLiftUnitary {B : Type*} [CStarAlgebra B] :
    (G →* unitary B) ≃ (FullGroupCStar G →⋆ₐ[ℂ] B) :=
  (MonoidAlgebra.liftUnitary ℂ).trans StarAlgebra.envelopingLiftEquiv.symm

/-- Definitional formula for `fullGroupCStarLiftUnitary`. -/
theorem fullGroupCStarLiftUnitary_def {B : Type*} [CStarAlgebra B] (ρ : G →* unitary B) :
    fullGroupCStarLiftUnitary ρ =
      StarAlgebra.envelopingLiftEquiv.symm (MonoidAlgebra.liftUnitary ℂ ρ) := rfl

/-- `fullGroupCStarLiftUnitary ρ` agrees with `MonoidAlgebra.liftUnitary ℂ ρ` on `ℂ[G]`. -/
theorem fullGroupCStarLiftUnitary_apply_toFullGroupCStar {B : Type*} [CStarAlgebra B]
    (ρ : G →* unitary B) (a : MonoidAlgebra ℂ G) :
    fullGroupCStarLiftUnitary ρ (toFullGroupCStar G a) = MonoidAlgebra.liftUnitary ℂ ρ a :=
  StarAlgebra.envelopingLiftEquiv_symm_apply (MonoidAlgebra.liftUnitary ℂ ρ) a

/-- `fullGroupCStarLiftUnitary ρ` sends each generating unitary `fullGroupCStarGen G g` to `ρ g`. -/
@[simp, grind =] theorem fullGroupCStarLiftUnitary_apply_gen {B : Type*} [CStarAlgebra B]
    (ρ : G →* unitary B) (g : G) :
    fullGroupCStarLiftUnitary ρ (fullGroupCStarGen G g) = (ρ g : B) := by
  rw [fullGroupCStarGen_coe_eq, fullGroupCStarLiftUnitary_apply_toFullGroupCStar,
    MonoidAlgebra.liftUnitary_apply_single, one_smul]

/-- `(fullGroupCStarLiftUnitary).symm Φ` evaluates at `g : G` to `Φ (fullGroupCStarGen G g)`. -/
@[simp, grind =] theorem fullGroupCStarLiftUnitary_symm_apply {B : Type*} [CStarAlgebra B]
    (Φ : FullGroupCStar G →⋆ₐ[ℂ] B) (g : G) :
    (fullGroupCStarLiftUnitary.symm Φ g : B) = Φ (fullGroupCStarGen G g) := by
  have h : (fullGroupCStarLiftUnitary.symm Φ g : B) =
      ((MonoidAlgebra.liftUnitary ℂ).symm (Φ.comp (toFullGroupCStar G)) g : B) := rfl
  rw [h, MonoidAlgebra.coe_liftUnitary_symm_apply, StarAlgHom.comp_apply, fullGroupCStarGen_coe_eq]

section HilbertRep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Integrated ⋆-representation `FullGroupCStar G →⋆ₐ[ℂ] (H →L[ℂ] H)` associated to a unitary
continuous representation `π : ContRepresentation ℂ G H` on a complex Hilbert space `H`. -/
def fullGroupCStarRep (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    FullGroupCStar G →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  fullGroupCStarLiftUnitary
    { toFun := fun g ↦ ⟨π g, hπ.mem_unitary g⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun g k ↦ Subtype.ext (map_mul π g k) }

/-- Definitional formula unfolding `fullGroupCStarRep π hπ`. -/
theorem fullGroupCStarRep_def (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    fullGroupCStarRep π hπ = fullGroupCStarLiftUnitary
      { toFun := fun g ↦ ⟨π g, hπ.mem_unitary g⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun g k ↦ Subtype.ext (map_mul π g k) } := rfl

/-- `fullGroupCStarRep π hπ` evaluates on `fullGroupCStarGen G g` to `π g`. -/
@[simp, grind =] theorem fullGroupCStarRep_gen (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (g : G) : fullGroupCStarRep π hπ (fullGroupCStarGen G g) = π g :=
  fullGroupCStarLiftUnitary_apply_gen _ g

/-- `fullGroupCStarRep π hπ` evaluates on `toFullGroupCStar G (single g c)` to `c • π g`. -/
@[simp, grind =] theorem fullGroupCStarRep_toFullGroupCStar_single
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (g : G) (c : ℂ) :
    fullGroupCStarRep π hπ (toFullGroupCStar G (MonoidAlgebra.single g c)) = c • π g := by
  rw [toFullGroupCStar_single, map_smul, fullGroupCStarRep_gen]

/-- `fullGroupCStarRep π hπ` evaluates on `realToFullGroupCStar G (single g r)` to
`(r : ℂ) • π g`. -/
@[simp, grind =] theorem fullGroupCStarRep_realToFullGroupCStar_single
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (g : G) (r : ℝ) :
    fullGroupCStarRep π hπ (realToFullGroupCStar G (MonoidAlgebra.single g r)) =
      (r : ℂ) • π g := by
  rw [realToFullGroupCStar_single, map_smul, fullGroupCStarRep_gen]

private def unitaryRepOfStarAlgHom (Φ : FullGroupCStar G →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ContRepresentation ℂ G H :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ Φ (fullGroupCStarGen G g)
      map_one' := by simp
      map_mul' := fun g k ↦ by simp }

private lemma unitaryRepOfStarAlgHom_isUnitary (Φ : FullGroupCStar G →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (unitaryRepOfStarAlgHom Φ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_mem_unitary _).mpr fun g ↦
    Unitary.mem_iff.mpr
      ⟨by change star (Φ (fullGroupCStarGen G g)) * Φ (fullGroupCStarGen G g) = 1
          rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem (fullGroupCStarGen G g).2,
            map_one],
       by change Φ (fullGroupCStarGen G g) * star (Φ (fullGroupCStarGen G g)) = 1
          rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem (fullGroupCStarGen G g).2,
            map_one]⟩

private lemma fullGroupCStarRep_unitaryRepOfStarAlgHom (Φ : FullGroupCStar G →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    fullGroupCStarRep (unitaryRepOfStarAlgHom Φ) (unitaryRepOfStarAlgHom_isUnitary Φ) = Φ :=
  fullGroupCStar_hom_ext_gen fun g ↦ fullGroupCStarRep_gen _ _ g
end HilbertRep
end UniversalProperty

namespace FullGroupCStar

section Functoriality
open scoped GroupStarAlgebra
/-- Functorial induced unital ⋆-homomorphism `FullGroupCStar G →⋆ₐ[ℂ] FullGroupCStar K` attached
to a group homomorphism `f : G →* K`. -/
def map {G : Type u} {K : Type v} [Group G] [Group K] (f : G →* K) :
    FullGroupCStar G →⋆ₐ[ℂ] FullGroupCStar K :=
  fullGroupCStarLiftUnitary ((fullGroupCStarGen K).comp f)

/-- Definitional formula unfolding `FullGroupCStar.map f`. -/
theorem map_def {G : Type u} {K : Type v} [Group G] [Group K] (f : G →* K) :
    map f = fullGroupCStarLiftUnitary ((fullGroupCStarGen K).comp f) := rfl

/-- `FullGroupCStar.map f` sends `fullGroupCStarGen G g` to `fullGroupCStarGen K (f g)`. -/
@[simp, grind =] theorem map_gen {G : Type u} {K : Type v} [Group G] [Group K]
    (f : G →* K) (g : G) :
    map f (fullGroupCStarGen G g) = (fullGroupCStarGen K (f g) : FullGroupCStar K) :=
  fullGroupCStarLiftUnitary_apply_gen _ g

/-- `FullGroupCStar.map f` intertwines `toFullGroupCStar` with `MonoidAlgebra.mapDomainAlgHom`. -/
@[simp, grind =] theorem map_toFullGroupCStar {G : Type u} {K : Type v} [Group G] [Group K]
    (f : G →* K) (a : MonoidAlgebra ℂ G) :
    map f (toFullGroupCStar G a) = toFullGroupCStar K (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g c =>
    rw [toFullGroupCStar_single, map_smul, map_gen, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, toFullGroupCStar_single]

/-- `FullGroupCStar.map f` intertwines `realToFullGroupCStar` with
`MonoidAlgebra.mapDomainAlgHom`. -/
@[simp, grind =] theorem map_realToFullGroupCStar {G : Type u} {K : Type v} [Group G] [Group K]
    (f : G →* K) (a : MonoidAlgebra ℝ G) :
    map f (realToFullGroupCStar G a) =
      realToFullGroupCStar K (MonoidAlgebra.mapDomainAlgHom ℝ ℝ f a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g r =>
    rw [realToFullGroupCStar_single, map_smul, map_gen, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, realToFullGroupCStar_single]

/-- `FullGroupCStar.map` preserves the identity homomorphism. -/
@[simp] theorem map_id (G : Type u) [Group G] :
    map (MonoidHom.id G) = StarAlgHom.id ℂ (FullGroupCStar G) :=
  fullGroupCStar_hom_ext_gen fun g ↦ by simp

/-- `FullGroupCStar.map` preserves composition of group homomorphisms. -/
@[simp] theorem map_comp {G : Type u} {K : Type v} {L : Type w} [Group G] [Group K] [Group L]
    (g : K →* L) (f : G →* K) :
    map (g.comp f) = (map g).comp (map f) :=
  fullGroupCStar_hom_ext_gen fun x ↦ by simp
end Functoriality

/-! ### Positivity in `FullGroupCStar G` -/

section Positivity
open scoped ComplexOrder InnerProductSpace
private lemma clm_nonneg_iff_forall_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    0 ≤ T ↔ ∀ v : H, 0 ≤ ⟪v, T v⟫_ℂ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  refine forall_congr' fun v ↦ ?_
  have hsym : ⟪v, T v⟫_ℂ = star ⟪T v, v⟫_ℂ := (inner_conj_symm v (T v)).symm
  rw [hsym, Complex.nonneg_iff, Complex.star_def, Complex.conj_re, Complex.conj_im,
    RCLike.re_to_complex, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.ofReal_im] at him
    exact (neg_eq_zero.mpr him.symm).symm
  · intro him
    have him0 : (⟪T v, v⟫_ℂ).im = 0 := neg_eq_zero.mp him.symm
    exact Complex.ext rfl (by simp [him0])

/-- **Order reflection along injective ⋆-homomorphisms**: if `Φ : FullGroupCStar G →⋆ₐ[ℂ] B` is
injective into a star-ordered C⋆-algebra `B`, then `0 ≤ a ↔ 0 ≤ Φ a`. -/
theorem nonneg_iff_map_nonneg_of_injective {G : Type u} [Group G] {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {Φ : FullGroupCStar G →⋆ₐ[ℂ] B}
    (hΦ : Function.Injective Φ) (a : FullGroupCStar G) :
    0 ≤ a ↔ 0 ≤ Φ a := by
  simpa only [map_zero] using (NonUnitalStarAlgHom.map_le_map_iff Φ hΦ (x := 0) (y := a)).symm

/-- **Positivity via all unitary representations**: an element `a : FullGroupCStar G` is
nonnegative iff `fullGroupCStarRep π hπ a ≥ 0` for every unitary representation `π` of `G` on a
complex Hilbert space in universe `u`. -/
theorem nonneg_iff_forall_unitary_rep {G : Type u} [Group G] (a : FullGroupCStar G) :
    0 ≤ a ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary), 0 ≤ fullGroupCStarRep π hπ a := by
  refine ⟨fun ha H _ _ _ π hπ ↦ ?_, fun h ↦ ?_⟩
  · simpa only [map_zero] using OrderHomClass.mono (fullGroupCStarRep π hπ) ha
  · have hnonneg := h (StarAlgebra.UniversalGNSHilbert (FullGroupCStar G))
      (unitaryRepOfStarAlgHom (StarAlgebra.universalGNSRepresentation (FullGroupCStar G)))
      (unitaryRepOfStarAlgHom_isUnitary (StarAlgebra.universalGNSRepresentation (FullGroupCStar G)))
    rw [fullGroupCStarRep_unitaryRepOfStarAlgHom] at hnonneg
    exact (nonneg_iff_map_nonneg_of_injective
      (StarAlgebra.injective_universalGNSRepresentation (FullGroupCStar G)) a).mpr hnonneg

/-- **Inner-product positivity characterization**: an element `a : FullGroupCStar G` is nonnegative
iff `0 ≤ ⟪v, fullGroupCStarRep π hπ a v⟫_ℂ` for every unitary representation `π` of `G` on a
complex Hilbert space `H : Type u` and every `v : H`. -/
theorem nonneg_iff_forall_unitary_rep_inner {G : Type u} [Group G] (a : FullGroupCStar G) :
    0 ≤ a ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (v : H),
      0 ≤ ⟪v, fullGroupCStarRep π hπ a v⟫_ℂ := by
  rw [nonneg_iff_forall_unitary_rep]
  refine forall_congr' fun H ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun π ↦ forall_congr' fun hπ ↦ ?_
  exact clm_nonneg_iff_forall_inner_nonneg (fullGroupCStarRep π hπ a)

/-- The integrated representation of a Hilbert direct sum acts coordinatewise on `lp H 2`. -/
theorem fullGroupCStarRep_hilbertSum_apply {G : Type u} [Group G] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, ContRepresentation ℂ G (H i))
    (hπ : ∀ i, (π i).IsUnitary) (a : FullGroupCStar G) (x : lp H 2) (i : ι) :
    fullGroupCStarRep (ContRepresentation.hilbertSum π hπ)
        (ContRepresentation.isUnitary_hilbertSum π hπ) a x i =
      fullGroupCStarRep (π i) (hπ i) a (x i) := by
  let Φ : FullGroupCStar G →⋆ₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) :=
    { toFun := fun b ↦ lp.mapCLM 2 (fun j ↦ fullGroupCStarRep (π j) (hπ j) b) (norm_nonneg b)
        fun j ↦ NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarRep (π j) (hπ j)) b
      map_one' := by ext y j; simp
      map_mul' := fun b c ↦ by ext y j; simp
      map_zero' := by ext y j; simp
      map_add' := fun b c ↦ by ext y j; simp
      commutes' := fun c ↦ by ext y j; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun b ↦ by
        rw [lp.star_mapCLM (fun j ↦ fullGroupCStarRep (π j) (hπ j) b) (norm_nonneg b)
          (fun j ↦ NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarRep (π j) (hπ j)) b)
          (norm_nonneg (star b))
          (fun j ↦ by
            rw [← map_star]
            exact NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarRep (π j) (hπ j)) (star b))]
        ext y j
        simp [StarHomClass.map_star] }
  have hEq : fullGroupCStarRep (ContRepresentation.hilbertSum π hπ)
      (ContRepresentation.isUnitary_hilbertSum π hπ) = Φ :=
    fullGroupCStar_hom_ext_gen fun g ↦ by ext y j; simp [Φ]
  rw [hEq]
  rfl

private lemma mapCLM_nonneg_iff {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i, H i →L[ℂ] H i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    0 ≤ lp.mapCLM 2 T hK hTK ↔ ∀ i, 0 ≤ T i := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [clm_nonneg_iff_forall_inner_nonneg]
  refine ⟨fun h i ↦ (clm_nonneg_iff_forall_inner_nonneg (T i)).mpr fun v ↦ ?_, fun h x ↦ ?_⟩
  · have hv := h (lp.single 2 i v)
    rw [lp.mapCLM_single, lp.inner_single_left] at hv
    simpa [lp.single_apply] using hv
  · rw [lp.inner_eq_tsum]
    have hterm : ∀ i, 0 ≤ ⟪x i, lp.mapCLM 2 T hK hTK x i⟫_ℂ := fun i ↦
      (clm_nonneg_iff_forall_inner_nonneg (T i)).mp (h i) (x i)
    have hsum : Summable fun i ↦ ⟪x i, lp.mapCLM 2 T hK hTK x i⟫_ℂ :=
      lp.summable_inner x (lp.mapCLM 2 T hK hTK x)
    rw [Complex.nonneg_iff, Complex.re_tsum hsum, Complex.im_tsum hsum]
    refine ⟨tsum_nonneg fun i ↦ (Complex.nonneg_iff.mp (hterm i)).1, ?_⟩
    rw [tsum_congr fun i ↦ (Complex.nonneg_iff.mp (hterm i)).2.symm, tsum_zero]

/-- **Positivity via a faithful family of unitary representations**: if the Hilbert direct sum of a
family `(π i)` of unitary representations is injective on `FullGroupCStar G`, then an element `a`
is nonnegative iff `0 ≤ fullGroupCStarRep (π i) (hπ i) a` for every `i`. -/
theorem nonneg_iff_forall_family_nonneg {G : Type u} [Group G] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (hinj : Function.Injective (fullGroupCStarRep (ContRepresentation.hilbertSum π hπ)
      (ContRepresentation.isUnitary_hilbertSum π hπ)))
    (a : FullGroupCStar G) :
    0 ≤ a ↔ ∀ i, 0 ≤ fullGroupCStarRep (π i) (hπ i) a := by
  rw [nonneg_iff_map_nonneg_of_injective hinj a]
  have heq : fullGroupCStarRep (ContRepresentation.hilbertSum π hπ)
      (ContRepresentation.isUnitary_hilbertSum π hπ) a =
      lp.mapCLM 2 (fun i ↦ fullGroupCStarRep (π i) (hπ i) a) (norm_nonneg a)
        (fun i ↦ NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarRep (π i) (hπ i)) a) := by
    ext x i
    exact fullGroupCStarRep_hilbertSum_apply π hπ a x i
  rw [heq]
  exact mapCLM_nonneg_iff _ _ _
end Positivity

end FullGroupCStar

/-! ### Reduced Quotient and Amenability Isomorphism $C^*[G] \cong C^*_r(G)$ -/

section ReducedQuotient
open scoped GroupStarAlgebra
variable (G : Type u) [Group G]
/-- Canonical unital ⋆-homomorphism `FullGroupCStar G →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G` lifting
the left regular representation `g ↦ PaperLib.leftRegular G g`. -/
def fullGroupCStarToReduced : FullGroupCStar G →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G :=
  fullGroupCStarLiftUnitary
    { toFun := fun g ↦ ⟨PaperLib.leftRegular G g, PaperLib.leftRegular_mem_unitary g⟩
      map_one' := Subtype.ext (PaperLib.leftRegular_one G)
      map_mul' := fun g k ↦ Subtype.ext (PaperLib.leftRegular_mul g k) }

/-- Definitional formula unfolding `fullGroupCStarToReduced G`. -/
theorem fullGroupCStarToReduced_def :
    fullGroupCStarToReduced G = fullGroupCStarLiftUnitary
      { toFun := fun g ↦ ⟨PaperLib.leftRegular G g, PaperLib.leftRegular_mem_unitary g⟩
        map_one' := Subtype.ext (PaperLib.leftRegular_one G)
        map_mul' := fun g k ↦ Subtype.ext (PaperLib.leftRegular_mul g k) } := rfl

variable {G} in
/-- `fullGroupCStarToReduced G` sends `fullGroupCStarGen G g` to `PaperLib.leftRegular G g`. -/
@[simp, grind =] theorem fullGroupCStarToReduced_gen (g : G) :
    fullGroupCStarToReduced G (fullGroupCStarGen G g) = PaperLib.leftRegular G g :=
  fullGroupCStarLiftUnitary_apply_gen _ g

variable {G} in
/-- `fullGroupCStarToReduced G` intertwines `toFullGroupCStar G` with
`PaperLib.groupAlgebraToReducedGroupCStar G`. -/
@[simp, grind =] theorem fullGroupCStarToReduced_toFullGroupCStar (a : MonoidAlgebra ℂ G) :
    fullGroupCStarToReduced G (toFullGroupCStar G a) =
      PaperLib.groupAlgebraToReducedGroupCStar G a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g c =>
    rw [toFullGroupCStar_single, map_smul, fullGroupCStarToReduced_gen,
      PaperLib.groupAlgebraToReducedGroupCStar_single]

/-- The canonical complex group-algebra embedding `toFullGroupCStar G` is injective. -/
theorem injective_toFullGroupCStar : Function.Injective (toFullGroupCStar G) := fun _ _ hab ↦
  PaperLib.groupAlgebraToReducedGroupCStar_injective G (by
    rw [← fullGroupCStarToReduced_toFullGroupCStar, ← fullGroupCStarToReduced_toFullGroupCStar,
      hab])

/-- The canonical real group-algebra embedding `realToFullGroupCStar G` is injective. -/
theorem injective_realToFullGroupCStar : Function.Injective (realToFullGroupCStar G) := by
  intro a b hab
  have h1 : MonoidAlgebra.mapAlgHom (M := G) (Algebra.ofId ℝ ℂ) a =
      MonoidAlgebra.mapAlgHom (M := G) (Algebra.ofId ℝ ℂ) b :=
    injective_toFullGroupCStar G (by
      rw [← realToFullGroupCStar_eq_toFullGroupCStar, ← realToFullGroupCStar_eq_toFullGroupCStar,
        hab])
  ext g
  simpa [MonoidAlgebra.coeff_mapAlgHom] using congrArg (fun x : MonoidAlgebra ℂ G ↦ x.coeff g) h1

/-- The generating unitary homomorphism `fullGroupCStarGen G` is injective. -/
theorem injective_fullGroupCStarGen : Function.Injective (fullGroupCStarGen G) := by
  intro g k hgk
  apply PaperLib.leftRegularCLM_injective G
  have hred := congrArg (fun x : unitary (FullGroupCStar G) ↦
    (fullGroupCStarToReduced G x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) hgk
  simpa using hred

/-- `FullGroupCStar G` is nontrivial for every group `G`. -/
instance instNontrivialFullGroupCStar : Nontrivial (FullGroupCStar G) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun x ↦ PaperLib.canonicalGroupTrace G (fullGroupCStarToReduced G x)) h
  simp at h1

/-- **Surjectivity of the reduced quotient**: `fullGroupCStarToReduced G` is surjective onto
`PaperLib.ReducedGroupCStar G` for every discrete group `G`. -/
theorem surjective_fullGroupCStarToReduced : Function.Surjective (fullGroupCStarToReduced G) := by
  intro y
  let ι : PaperLib.ReducedGroupCStar G →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    (PaperLib.reducedGroupCStarSubalgebra G).subtype
  let Ψ : FullGroupCStar G →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    ι.comp (fullGroupCStarToReduced G)
  have hgen : Set.range (PaperLib.leftRegularCLM G) ⊆ (Ψ.range : Set _) := by
    rintro _ ⟨g, rfl⟩; exact ⟨fullGroupCStarGen G g, by simp [Ψ, ι]⟩
  have hle : PaperLib.reducedGroupCStarSubalgebra G ≤ Ψ.range := by
    rw [PaperLib.reducedGroupCStarSubalgebra_def]
    exact closure_minimal (StarAlgebra.adjoin_le hgen) Ψ.isClosed_range
  obtain ⟨x, hx⟩ := hle y.2
  exact ⟨x, Subtype.ext hx⟩
end ReducedQuotient

section Amenability
open scoped GroupStarAlgebra InnerProductSpace Pointwise symmDiff
private lemma foelner_filter_card_eq {G : Type u} [Group G] [DecidableEq G]
    (F : Finset G) (h : G) :
    (F.filter fun g ↦ h * g ∈ F).card = (F ∩ h • F).card := by
  refine Finset.card_bij (fun g _ ↦ h * g) ?_ (fun _ _ _ _ heq ↦ mul_left_cancel heq) ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    exact Finset.mem_inter.mpr ⟨hg.2, Finset.smul_mem_smul_finset hg.1⟩
  · intro x hx
    rw [Finset.mem_inter, Finset.mem_smul_finset] at hx
    obtain ⟨hxF, g, hgF, rfl⟩ := hx
    exact ⟨g, Finset.mem_filter.mpr ⟨hgF, hxF⟩, rfl⟩

private lemma one_sub_card_inter_div_le {G : Type u} [Group G] [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) (h : G) :
    0 ≤ 1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) ∧
      1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) ≤ (((h • F) ∆ F).card : ℝ) / (F.card : ℝ) := by
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsplit : (F ∩ h • F).card + (F \ (h • F)).card = F.card :=
    Finset.card_inter_add_card_sdiff F (h • F)
  have hsub : (F \ (h • F)).card ≤ ((h • F) ∆ F).card :=
    Finset.card_le_card fun _ hx ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
  have heq : 1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) =
      ((F \ (h • F)).card : ℝ) / (F.card : ℝ) := by
    have hsplitR : ((F ∩ h • F).card : ℝ) + ((F \ (h • F)).card : ℝ) = (F.card : ℝ) := by
      exact_mod_cast hsplit
    field_simp [hFpos.ne']; linarith
  rw [heq]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hFpos.le,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hFpos.le⟩

private lemma foelner_vectors_inner_sum {G : Type u} [Group G] [DecidableEq G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (ξ : H) (F : Finset G) :
    ∃ (m : ℕ) (f : Fin m → lp (fun _ : G ↦ ℂ) 2),
      ∀ h : G,
        ∑ k : Fin m, ⟪f k, PaperLib.leftRegularCLM G h (f k)⟫_ℂ =
          ((((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ := by
  classical
  let V : Submodule ℂ H := Submodule.span ℂ ((F.image fun g ↦ π g⁻¹ ξ) : Set H)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let m : ℕ := Module.finrank ℂ V
  let e : OrthonormalBasis (Fin m) ℂ V := stdOrthonormalBasis ℂ V
  let c : ℝ := (Real.sqrt (F.card : ℝ))⁻¹
  have hc2 : (c : ℂ) * (c : ℂ) = (((F.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    simp only [c, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hmemV : ∀ g ∈ F, π g⁻¹ ξ ∈ V := fun g hg ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
  let f : Fin m → lp (fun _ : G ↦ ℂ) 2 := fun k ↦
    ∑ g ∈ F, ((c : ℂ) * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) • PaperLib.ell2Basis G g
  refine ⟨m, f, fun h ↦ ?_⟩
  have hterm : ∀ k : Fin m, ⟪f k, PaperLib.leftRegularCLM G h (f k)⟫_ℂ =
      ∑ g ∈ F.filter (fun g ↦ h * g ∈ F), (((F.card : ℝ)⁻¹ : ℝ) : ℂ) *
        (⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) := fun k ↦ by
    have hmap : PaperLib.leftRegularCLM G h (f k) =
        ∑ g ∈ F, ((c : ℂ) * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) • PaperLib.ell2Basis G (h * g) := by
      simp only [f, map_sum, map_smul, PaperLib.leftRegularCLM_ell2Basis]
    rw [hmap]
    simp only [f, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
    have hinner : ∀ g ∈ F, ((c : ℂ) * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) *
          ∑ x ∈ F, (starRingEnd ℂ ((c : ℂ) * ⟪(e k : H), π x⁻¹ ξ⟫_ℂ)) *
            ⟪PaperLib.ell2Basis G x, PaperLib.ell2Basis G (h * g)⟫_ℂ =
        if h * g ∈ F then (((F.card : ℝ)⁻¹ : ℝ) : ℂ) *
          (⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) else 0 := fun g _ ↦ by
      rw [Finset.mul_sum]
      have hdelta : ∀ x ∈ F, ((c : ℂ) * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) *
            ((starRingEnd ℂ ((c : ℂ) * ⟪(e k : H), π x⁻¹ ξ⟫_ℂ)) *
              ⟪PaperLib.ell2Basis G x, PaperLib.ell2Basis G (h * g)⟫_ℂ) =
          if x = h * g then (((F.card : ℝ)⁻¹ : ℝ) : ℂ) *
            (⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) else 0 := fun x _ ↦ by
        by_cases hxeq : x = h * g
        · subst hxeq
          rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, PaperLib.norm_ell2Basis]
          simp only [map_mul, Complex.conj_ofReal, inner_conj_symm, RCLike.ofReal_one, one_pow,
            mul_one]
          rw [show (c : ℂ) * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ * ((c : ℂ) * ⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ) =
              ((c : ℂ) * (c : ℂ)) * (⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) by
              ring, hc2]
        · rw [ite_eq_right hxeq, PaperLib.inner_ell2Basis_of_ne (Ne.symm hxeq), mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hdelta, Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hparseval : ∀ g ∈ F.filter (fun g ↦ h * g ∈ F),
      ∑ k : Fin m, (((F.card : ℝ)⁻¹ : ℝ) : ℂ) *
          (⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) =
        (((F.card : ℝ)⁻¹ : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ := fun g hg ↦ by
    rw [Finset.mem_filter] at hg; rw [← Finset.mul_sum]; congr 1
    have hcoe : (∑ k : Fin m, ⟪π (h * g)⁻¹ ξ, (e k : H)⟫_ℂ * ⟪(e k : H), π g⁻¹ ξ⟫_ℂ) =
        ⟪π (h * g)⁻¹ ξ, π g⁻¹ ξ⟫_ℂ :=
      e.sum_inner_mul_inner ⟨π (h * g)⁻¹ ξ, hmemV (h * g) hg.2⟩ ⟨π g⁻¹ ξ, hmemV g hg.1⟩
    rw [hcoe, mul_inv_rev, map_mul, mul_apply_eq_comp, hπ.inner_map_map, hπ.inner_map_left, inv_inv]
  rw [Finset.sum_congr rfl hparseval, Finset.sum_const, nsmul_eq_mul, foelner_filter_card_eq,
    ← mul_assoc]
  congr 1; rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_eq_mul_inv]

private lemma norm_rep_toFullGroupCStar_le_reduced_of_amenable {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (a : MonoidAlgebra ℂ G) :
    ‖fullGroupCStarRep π hπ (toFullGroupCStar G a)‖ ≤
      ‖fullGroupCStarToReduced G (toFullGroupCStar G a)‖ := by
  classical
  let Trep : H →L[ℂ] H := fullGroupCStarRep π hπ (toFullGroupCStar G a)
  let Tred : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    (fullGroupCStarToReduced G (toFullGroupCStar G a) : _)
  change ‖Trep‖ ≤ ‖Tred‖
  refine Trep.opNorm_le_bound (norm_nonneg Tred) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ξ : H := (‖v‖⁻¹ : ℝ) • v
  have hξnorm : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvpos.le),
      inv_mul_cancel₀ hvpos.ne']
  suffices hξ : ‖Trep ξ‖ ≤ ‖Tred‖ by
    have hv_eq : v = (‖v‖ : ℝ) • ξ := by simp [ξ, smul_smul, mul_inv_cancel₀ hvpos.ne']
    have hmul : ‖Trep v‖ = ‖v‖ * ‖Trep ξ‖ := by
      conv_lhs => rw [hv_eq, ← Complex.coe_smul, map_smul, Complex.coe_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hvpos.le]
    rw [hmul, mul_comm]; exact mul_le_mul_of_nonneg_right hξ hvpos.le
  suffices hsq : ‖Trep ξ‖ ^ 2 ≤ ‖Tred‖ ^ 2 from
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg Tred) (by simpa only [sq] using hsq)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let b : MonoidAlgebra ℂ G := star a * a
  let M : ℝ := ∑ h ∈ b.coeff.support, ‖b.coeff h‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ : ℝ := ε / (M + 1)
  obtain ⟨F, hFne, hF⟩ := (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable G›)
    b.coeff.support δ (div_pos hε (by linarith))
  obtain ⟨m, f, hf⟩ := foelner_vectors_inner_sum π hπ ξ F
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
  have hsum_norm : ∑ k : Fin m, ‖f k‖ ^ 2 = 1 := by
    have h1 := hf 1
    simp only [PaperLib.leftRegularCLM_one, one_apply_eq_self, one_smul, Finset.inter_self,
      div_self hFpos.ne', Complex.ofReal_one, one_mul, map_one, inner_self_eq_norm_sq_to_K,
      hξnorm, one_pow] at h1
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using congrArg Complex.re h1
  have hinner_rep : ⟪ξ, fullGroupCStarRep π hπ (toFullGroupCStar G b) ξ⟫_ℂ =
      ((‖Trep ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [show fullGroupCStarRep π hπ (toFullGroupCStar G b) = star Trep * Trep by
      simp only [b, Trep, map_mul, StarHomClass.map_star], mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; norm_cast
  have hinner_red : ∑ k : Fin m, ⟪f k, (fullGroupCStarToReduced G (toFullGroupCStar G b) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (f k)⟫_ℂ =
      ((∑ k : Fin m, ‖Tred (f k)‖ ^ 2 : ℝ) : ℂ) := by
    have hTred_b : (fullGroupCStarToReduced G (toFullGroupCStar G b) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = star Tred * Tred := by
      have hsub : fullGroupCStarToReduced G (toFullGroupCStar G b) =
          star (fullGroupCStarToReduced G (toFullGroupCStar G a)) *
            fullGroupCStarToReduced G (toFullGroupCStar G a) := by
        simp only [b, map_mul, StarHomClass.map_star]
      rw [hsub]; rfl
    rw [hTred_b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hsum_red_le : ∑ k : Fin m, ‖Tred (f k)‖ ^ 2 ≤ ‖Tred‖ ^ 2 := calc
    ∑ k : Fin m, ‖Tred (f k)‖ ^ 2 ≤ ∑ k : Fin m, (‖Tred‖ * ‖f k‖) ^ 2 := Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Tred.le_opNorm (f k)) 2
    _ = ‖Tred‖ ^ 2 * ∑ k : Fin m, ‖f k‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
    _ = ‖Tred‖ ^ 2 := by rw [hsum_norm, mul_one]
  have hexpand_rep : ⟪ξ, fullGroupCStarRep π hπ (toFullGroupCStar G b) ξ⟫_ℂ =
      ∑ h ∈ b.coeff.support, b.coeff h * ⟪ξ, π h ξ⟫_ℂ := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single b, Finsupp.sum]
    simp [inner_sum, inner_smul_right]
  have hexpand_red : ∑ k : Fin m, ⟪f k, (fullGroupCStarToReduced G (toFullGroupCStar G b) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (f k)⟫_ℂ =
      ∑ h ∈ b.coeff.support,
        b.coeff h * ((((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ := by
    have hcoeff_red : (fullGroupCStarToReduced G (toFullGroupCStar G b) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
        ∑ h ∈ b.coeff.support, b.coeff h • PaperLib.leftRegularCLM G h := by
      rw [fullGroupCStarToReduced_toFullGroupCStar, PaperLib.coe_groupAlgebraToReducedGroupCStar]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single b, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun h _ ↦ PaperLib.groupAlgebraToLeftRegular_single h (b.coeff h)
    rw [hcoeff_red]; simp only [sum_apply, smul_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum, hf h, mul_assoc]
  have hdiff_norm : ‖((‖Trep ξ‖ ^ 2 - ∑ k : Fin m, ‖Tred (f k)‖ ^ 2 : ℝ) : ℂ)‖ ≤ ε := by
    rw [Complex.ofReal_sub, ← hinner_rep, ← hinner_red, hexpand_rep, hexpand_red,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun h _ ↦ (by push_cast; ring :
        b.coeff h * ⟪ξ, π h ξ⟫_ℂ -
            b.coeff h * ((((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ =
          b.coeff h * ((1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ)]
    calc ‖∑ h ∈ b.coeff.support,
            b.coeff h * ((1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ‖
        ≤ ∑ h ∈ b.coeff.support,
            ‖b.coeff h * ((1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ) : ℝ) : ℂ) * ⟪ξ, π h ξ⟫_ℂ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ b.coeff.support, ‖b.coeff h‖ * δ := Finset.sum_le_sum fun h hh ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real]
          have h1 := one_sub_card_inter_div_le F hFne h
          have h2 : ‖1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ)‖ ≤ δ := by
            rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
            exact h1.2.trans ((div_le_iff₀ hFpos).mpr (hF h hh).le)
          have h3 : ‖⟪ξ, π h ξ⟫_ℂ‖ ≤ 1 :=
            (norm_inner_le_norm _ _).trans_eq (by rw [hπ.norm_map, hξnorm, mul_one])
          exact (show ‖b.coeff h‖ * ‖1 - ((F ∩ h • F).card : ℝ) / (F.card : ℝ)‖ * ‖⟪ξ, π h ξ⟫_ℂ‖ ≤
            ‖b.coeff h‖ * δ * 1 by gcongr).trans_eq (mul_one _)
      _ = M * δ := by rw [← Finset.sum_mul]
      _ ≤ ε := by
          simp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < M + 1)]; nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs] at hdiff_norm
  linarith [(abs_le.mp hdiff_norm).2]

section AmenableAPI
variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
/-- **Amenability isometry**: for every amenable discrete group `G`, the canonical quotient
`fullGroupCStarToReduced G : FullGroupCStar G →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G` is an
isometry. -/
theorem isometry_fullGroupCStarToReduced : Isometry (fullGroupCStarToReduced G) := by
  refine AddMonoidHomClass.isometry_of_norm (fullGroupCStarToReduced G) fun x ↦ ?_
  have hdense : ∀ a : MonoidAlgebra ℂ G,
      ‖fullGroupCStarToReduced G (toFullGroupCStar G a)‖ = ‖toFullGroupCStar G a‖ := fun a ↦ by
    refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarToReduced G) _) ?_
    rw [← StarAlgebra.norm_universalGNSRepresentation_eq_norm (FullGroupCStar G),
      ← fullGroupCStarRep_unitaryRepOfStarAlgHom
        (StarAlgebra.universalGNSRepresentation (FullGroupCStar G))]
    exact norm_rep_toFullGroupCStar_le_reduced_of_amenable _ _ a
  have hcl : IsClosed {y : FullGroupCStar G | ‖fullGroupCStarToReduced G y‖ = ‖y‖} :=
    isClosed_eq ((map_continuous (fullGroupCStarToReduced G)).norm) continuous_norm
  exact (denseRange_toFullGroupCStar G).induction_on x hcl hdense

/-- For every amenable discrete group `G`, `fullGroupCStarToReduced G` is injective. -/
theorem injective_fullGroupCStarToReduced : Function.Injective (fullGroupCStarToReduced G) :=
  (isometry_fullGroupCStarToReduced G).injective

/-- **Amenability C⋆-isomorphism $C^*[G] \simeq C^*_r(G)$**: for every amenable discrete group `G`,
the canonical surjection `fullGroupCStarToReduced G` is a unital ⋆-algebra isomorphism. -/
def fullGroupCStarEquivReduced : FullGroupCStar G ≃⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G :=
  StarAlgEquiv.ofBijective (fullGroupCStarToReduced G)
    ⟨injective_fullGroupCStarToReduced G, surjective_fullGroupCStarToReduced G⟩

/-- Canonical faithful tracial state on `FullGroupCStar G` for an amenable discrete group `G`,
obtained by pulling back `PaperLib.canonicalGroupTrace G` along `fullGroupCStarEquivReduced G`. -/
def amenableCanonicalTrace : FullGroupCStar G →L[ℂ] ℂ :=
  (PaperLib.canonicalGroupTrace G).comp
    ((fullGroupCStarEquivReduced G).toStarAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le (fullGroupCStarEquivReduced G) x)

/-- Definitional formula unfolding `amenableCanonicalTrace G`. -/
theorem amenableCanonicalTrace_def :
    (amenableCanonicalTrace G : FullGroupCStar G → ℂ) =
      fun a ↦ PaperLib.canonicalGroupTrace G (fullGroupCStarToReduced G a) := rfl

/-- Normalization of `amenableCanonicalTrace G` at `1`. -/
@[simp, grind =] theorem amenableCanonicalTrace_one : amenableCanonicalTrace G 1 = 1 := by
  change PaperLib.canonicalGroupTrace G (fullGroupCStarToReduced G 1) = 1
  rw [map_one, PaperLib.canonicalGroupTrace_one]
end AmenableAPI

section AmenableLemmas
variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
/-- Definitional evaluation formula for `fullGroupCStarEquivReduced G`. -/
@[simp, grind =] theorem fullGroupCStarEquivReduced_apply (a : FullGroupCStar G) :
    fullGroupCStarEquivReduced G a = fullGroupCStarToReduced G a := rfl

/-- `fullGroupCStarEquivReduced G` sends `fullGroupCStarGen G g` to `PaperLib.leftRegular G g`. -/
@[grind =] theorem fullGroupCStarEquivReduced_gen (g : G) :
    fullGroupCStarEquivReduced G (fullGroupCStarGen G g) = PaperLib.leftRegular G g :=
  fullGroupCStarToReduced_gen g

/-- `(fullGroupCStarEquivReduced G).symm` sends `PaperLib.leftRegular G g` to
`fullGroupCStarGen G g`. -/
@[simp, grind =] theorem fullGroupCStarEquivReduced_symm_leftRegular (g : G) :
    (fullGroupCStarEquivReduced G).symm (PaperLib.leftRegular G g) =
      (fullGroupCStarGen G g : FullGroupCStar G) := by
  have h : (fullGroupCStarEquivReduced G).symm
      (fullGroupCStarEquivReduced G (fullGroupCStarGen G g)) =
      (fullGroupCStarGen G g : FullGroupCStar G) :=
    (fullGroupCStarEquivReduced G).symm_apply_apply _
  rwa [fullGroupCStarEquivReduced_gen] at h

/-- Pointwise evaluation of `amenableCanonicalTrace G`. -/
@[grind =] theorem amenableCanonicalTrace_apply (a : FullGroupCStar G) :
    amenableCanonicalTrace G a = PaperLib.canonicalGroupTrace G (fullGroupCStarToReduced G a) := rfl

/-- `amenableCanonicalTrace G` vanishes on every nontrivial generator `fullGroupCStarGen G g`. -/
theorem amenableCanonicalTrace_gen_of_ne {g : G} (hg : g ≠ 1) :
    amenableCanonicalTrace G (fullGroupCStarGen G g) = 0 := by
  rw [amenableCanonicalTrace_apply, fullGroupCStarToReduced_gen,
    PaperLib.canonicalGroupTrace_leftRegular_of_ne hg]

/-- `amenableCanonicalTrace G` extracts the identity coefficient on `MonoidAlgebra ℂ G`. -/
@[simp, grind =] theorem amenableCanonicalTrace_toFullGroupCStar (a : MonoidAlgebra ℂ G) :
    amenableCanonicalTrace G (toFullGroupCStar G a) = a.coeff 1 := by
  rw [amenableCanonicalTrace_apply, fullGroupCStarToReduced_toFullGroupCStar,
    PaperLib.canonicalGroupTrace_groupAlgebraToReducedGroupCStar]

/-- Traciality of `amenableCanonicalTrace G`: `τ (a * b) = τ (b * a)`. -/
theorem amenableCanonicalTrace_mul_comm (a b : FullGroupCStar G) :
    amenableCanonicalTrace G (a * b) = amenableCanonicalTrace G (b * a) := by
  rw [amenableCanonicalTrace_apply, amenableCanonicalTrace_apply,
    map_mul (fullGroupCStarToReduced G), map_mul (fullGroupCStarToReduced G)]
  exact PaperLib.canonicalGroupTrace_mul_comm _ _

/-- Nonnegativity of `(amenableCanonicalTrace G (star a * a)).re`. -/
theorem amenableCanonicalTrace_star_mul_self_nonneg (a : FullGroupCStar G) :
    0 ≤ (amenableCanonicalTrace G (star a * a)).re := by
  rw [amenableCanonicalTrace_apply, map_mul (fullGroupCStarToReduced G),
    map_star (fullGroupCStarToReduced G)]
  exact PaperLib.canonicalGroupTrace_star_mul_self_nonneg _

/-- Vanishing of `(amenableCanonicalTrace G (star a * a)).im`. -/
theorem amenableCanonicalTrace_star_mul_self_im (a : FullGroupCStar G) :
    (amenableCanonicalTrace G (star a * a)).im = 0 := by
  rw [amenableCanonicalTrace_apply, map_mul (fullGroupCStarToReduced G),
    map_star (fullGroupCStarToReduced G)]
  exact PaperLib.canonicalGroupTrace_star_mul_self_im _

/-- **Faithfulness of `amenableCanonicalTrace G`**: for every amenable discrete group `G`,
`amenableCanonicalTrace G (star a * a) = 0 ↔ a = 0`. -/
theorem amenableCanonicalTrace_star_mul_self_eq_zero_iff {a : FullGroupCStar G} :
    amenableCanonicalTrace G (star a * a) = 0 ↔ a = 0 := by
  rw [amenableCanonicalTrace_apply, map_mul (fullGroupCStarToReduced G),
    map_star (fullGroupCStarToReduced G), PaperLib.canonicalGroupTrace_star_mul_self_eq_zero_iff,
    map_eq_zero_iff _ (injective_fullGroupCStarToReduced G)]
end AmenableLemmas
end Amenability

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses
open scoped ComplexOrder
/-- Concrete nontrivial witness on `Multiplicative ℤ`: the generating unitary of `1 ∈ ℤ` is
distinct from `1` in `unitary (FullGroupCStar (Multiplicative ℤ))`. -/
theorem fullGroupCStarGen_multiplicative_int_ne_one :
    fullGroupCStarGen (Multiplicative ℤ) (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
    injective_fullGroupCStarGen (Multiplicative ℤ) (h.trans (map_one _).symm)
  exact one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) h1)

/-- Concrete amenability witness on `Multiplicative ℤ`: `fullGroupCStarEquivReduced` is bijective
and `amenableCanonicalTrace` separates `1` from the generator `ofAdd 1`. -/
theorem amenableCanonicalTrace_multiplicative_int_witness :
    Function.Bijective (fullGroupCStarEquivReduced (Multiplicative ℤ)) ∧
      amenableCanonicalTrace (Multiplicative ℤ)
        (fullGroupCStarGen (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = 0 ∧
      amenableCanonicalTrace (Multiplicative ℤ) 1 = 1 := by
  refine ⟨(fullGroupCStarEquivReduced (Multiplicative ℤ)).bijective, ?_,
    amenableCanonicalTrace_one (Multiplicative ℤ)⟩
  exact amenableCanonicalTrace_gen_of_ne fun h ↦
    one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) h)

/-- The self-adjoint generating unitary `u` of the nontrivial element `1 ∈ ZMod 2` in
`FullGroupCStar (Multiplicative (ZMod 2))`. -/
def zmodTwoSelfAdjointGen : FullGroupCStar (Multiplicative (ZMod 2)) :=
  (fullGroupCStarGen (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) : _)

/-- Definitional formula unfolding `zmodTwoSelfAdjointGen`. -/
theorem zmodTwoSelfAdjointGen_def :
    zmodTwoSelfAdjointGen =
      (fullGroupCStarGen (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) : _) := rfl

/-- The explicit nonzero positive element `1 + u` in `FullGroupCStar (Multiplicative (ZMod 2))`. -/
def zmodTwoPosElem : FullGroupCStar (Multiplicative (ZMod 2)) :=
  1 + zmodTwoSelfAdjointGen

/-- Definitional formula unfolding `zmodTwoPosElem`. -/
theorem zmodTwoPosElem_def : zmodTwoPosElem = 1 + zmodTwoSelfAdjointGen := rfl

private lemma zmodTwoSelfAdjointGen_isSelfAdjoint : IsSelfAdjoint zmodTwoSelfAdjointGen := by
  rw [IsSelfAdjoint, zmodTwoSelfAdjointGen_def, star_fullGroupCStarGen]
  have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) :=
    Multiplicative.toAdd.injective (by decide)
  rw [hinv]

private lemma zmodTwoSelfAdjointGen_mul_self :
    zmodTwoSelfAdjointGen * zmodTwoSelfAdjointGen = 1 := by
  rw [zmodTwoSelfAdjointGen_def, ← Submonoid.coe_mul, ← map_mul]
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    Multiplicative.toAdd.injective (by decide)
  rw [hsq, map_one, OneMemClass.coe_one]

/-- Positive nonzero witness in `FullGroupCStar (Multiplicative (ZMod 2))`:
`0 ≤ zmodTwoPosElem` and `zmodTwoPosElem ≠ 0`. -/
theorem zmodTwoPosElem_nonneg_and_ne_zero :
    0 ≤ zmodTwoPosElem ∧ zmodTwoPosElem ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hsq : star ((1 / √(2 : ℝ) : ℂ) • zmodTwoPosElem) *
        ((1 / √(2 : ℝ) : ℂ) • zmodTwoPosElem) = zmodTwoPosElem := by
      have hsa : star zmodTwoPosElem = zmodTwoPosElem := by
        rw [zmodTwoPosElem_def, star_add, star_one, zmodTwoSelfAdjointGen_isSelfAdjoint.star_eq]
      have hmul : zmodTwoPosElem * zmodTwoPosElem = (2 : ℂ) • zmodTwoPosElem := by
        simp only [zmodTwoPosElem_def, mul_add, add_mul, one_mul, mul_one,
          zmodTwoSelfAdjointGen_mul_self, two_smul]; abel
      rw [star_smul, hsa, smul_mul_smul_comm, hmul, smul_smul]
      have h2 : star (1 / (√(2 : ℝ) : ℂ)) * (1 / (√(2 : ℝ) : ℂ)) * (2 : ℂ) = 1 := by
        have hsqrt : (√(2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        have hsq2 : (√(2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        simp only [one_div, map_inv₀, Complex.star_def, Complex.conj_ofReal]
        field_simp [hsqrt]; exact hsq2.symm
      rw [h2, one_smul]
    rw [← hsq]; exact star_mul_self_nonneg _
  · intro h0
    let χ₁ : Multiplicative (ZMod 2) →* unitary ℂ :=
      { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
    have hval := congrArg (fullGroupCStarLiftUnitary χ₁) h0
    rw [zmodTwoPosElem_def, zmodTwoSelfAdjointGen_def, map_add, map_one,
      fullGroupCStarLiftUnitary_apply_gen, map_zero] at hval
    have htwo : (1 : ℂ) + 1 = 0 := by simp [χ₁] at hval
    norm_num at htwo

/-- Non-positive self-adjoint witness in `FullGroupCStar (Multiplicative (ZMod 2))`:
`zmodTwoSelfAdjointGen` is self-adjoint yet `¬ 0 ≤ zmodTwoSelfAdjointGen`. -/
theorem zmodTwoSelfAdjointGen_isSelfAdjoint_and_not_nonneg :
    IsSelfAdjoint zmodTwoSelfAdjointGen ∧ ¬ (0 ≤ zmodTwoSelfAdjointGen) := by
  refine ⟨zmodTwoSelfAdjointGen_isSelfAdjoint, fun hle ↦ ?_⟩
  have hneg_unitary : (-1 : ℂ) ∈ unitary ℂ := Unitary.mem_iff.mpr (by simp)
  let χ : Multiplicative (ZMod 2) →* unitary ℂ :=
    { toFun := fun g ↦ ⟨if g.toAdd = 0 then (1 : ℂ) else -1, by
        split_ifs
        · exact one_mem (unitary ℂ)
        · exact hneg_unitary⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (if a.toAdd + b.toAdd = 0 then (1 : ℂ) else -1) =
          (if a.toAdd = 0 then (1 : ℂ) else -1) * (if b.toAdd = 0 then (1 : ℂ) else -1)
        have hcase : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
          fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcase a.toAdd with ha | ha <;> rcases hcase b.toAdd with hb | hb <;>
          simp [ha, hb, (by decide : (1 : ZMod 2) ≠ 0), (by decide : (1 : ZMod 2) + 1 = 0)] }
  have hmap : 0 ≤ fullGroupCStarLiftUnitary χ zmodTwoSelfAdjointGen := by
    simpa only [map_zero] using OrderHomClass.mono (fullGroupCStarLiftUnitary χ) hle
  rw [zmodTwoSelfAdjointGen_def, fullGroupCStarLiftUnitary_apply_gen] at hmap
  have hre := (Complex.nonneg_iff.mp (by simpa [χ] using hmap : (0 : ℂ) ≤ -1)).1
  norm_num at hre
end Witnesses

end CStarAlgebra

end
