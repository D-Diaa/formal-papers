module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.InvariantForm.SumOfConjugates

import PaperLib.LinearAlgebra.BilinearMap.Quotient
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.RepresentationTheory.Quotient

/-!
# Radicals, Quotient Descent, Orthogonal Splittings, and Averaging of Invariant Forms

Given a bilinear form `B` invariant for a representation `ρ` of a group `G` on a `k`-module `V`,
this module develops four constructions complementing `TauCeti.RepresentationTheory.InvariantForm`
and `TauCeti.RepresentationTheory.InvariantForm.SumOfConjugates`, all proved under standard Lean
axioms:

1. **Quotient group invariance and radicals**:
   `PaperLib.Representation.isInvariantForm_ofQuotient_iff`,
   `PaperLib.Representation.IsInvariantForm.kerSubrepresentation`, and
   `PaperLib.Representation.IsInvariantForm.flipKerSubrepresentation`.
2. **Quotient descent modulo the radical**: `PaperLib.Subrepresentation.quotientForm` and, for
   reflexive `B`, `PaperLib.Representation.IsInvariantForm.quotientKerForm` yielding a
   nondegenerate invariant form on `V ⧸ ker B`.
3. **Orthogonal complements and anisotropic semisimplicity**:
   `PaperLib.Representation.IsInvariantForm.orthogonalSubrepresentation`,
   `PaperLib.Representation.IsInvariantForm.equivProdOrthogonal`,
   `PaperLib.Representation.IsInvariantForm.orthogonalProj`, and Maschke-free semisimplicity for
   anisotropic forms.
4. **Polarization and Reynolds averaging**: `PaperLib.Representation.invariantFormsPolarEquiv`
   (when `2` is invertible) and the idempotent Reynolds operator
   `PaperLib.Representation.averageForm` (when `|G|` is invertible).

## Main definitions

* `PaperLib.Representation.IsInvariantForm.kerSubrepresentation`,
  `PaperLib.Representation.IsInvariantForm.flipKerSubrepresentation`: left and right radical
  subrepresentations of an invariant bilinear form.
* `PaperLib.Subrepresentation.quotientForm`,
  `PaperLib.Representation.IsInvariantForm.quotientKerForm`: quotient descent of an invariant
  bilinear form along an invariant subkernel or modulo its radical.
* `PaperLib.Representation.IsInvariantForm.orthogonalSubrepresentation`,
  `PaperLib.Representation.IsInvariantForm.equivProdOrthogonal`,
  `PaperLib.Representation.IsInvariantForm.orthogonalProj`: orthogonal complement
  subrepresentation, equivariant direct-sum equivalence, and orthogonal intertwining projection.
* `PaperLib.Representation.symmetrizeForm`, `PaperLib.Representation.skewSymmetrizeForm`,
  `PaperLib.Representation.invariantFormsPolarEquiv`: symmetrization, skew-symmetrization, and
  polarization decomposition of invariant forms.
* `PaperLib.Representation.averageForm`: normalized Reynolds averaging operator on bilinear forms.

## Main results

* `PaperLib.Representation.isInvariantForm_ofQuotient_iff`,
  `PaperLib.Representation.IsInvariantForm.ker_mem_invtSubmodule`,
  `PaperLib.Representation.IsInvariantForm.kerSubrepresentation_eq_flipKerSubrepresentation`:
  quotient-group invariance criterion and coincidence of left and right radicals for reflexive
  forms.
* `PaperLib.Representation.IsInvariantForm.isInvariantForm_quotientForm`,
  `PaperLib.Representation.IsInvariantForm.isInvariantForm_quotientKerForm`,
  `PaperLib.Representation.IsInvariantForm.nondegenerate_quotientKerForm`,
  `PaperLib.Representation.IsInvariantForm.isSymm_quotientKerForm`,
  `PaperLib.Representation.IsInvariantForm.isAlt_quotientKerForm`: invariance, nondegeneracy,
  symmetry, and alternativity of the quotient-radical form.
* `PaperLib.Representation.IsInvariantForm.apply_orthogonalProj_left`,
  `PaperLib.Representation.IsInvariantForm.isCompl_orthogonalSubrepresentation_of_isPerfPair`,
  `IsInvariantForm.isCompl_orthogonalSubrepresentation_of_restrict_nondegenerate` (in
  `PaperLib.Representation`),
  `PaperLib.Representation.IsInvariantForm.isCompl_orthogonalSubrepresentation_of_anisotropic`,
  `PaperLib.Representation.IsInvariantForm.isSemisimpleRepresentation_of_anisotropic`,
  `PaperLib.Representation.IsInvariantForm.isSemisimpleModule_asModule_of_anisotropic`: orthogonal
  complement splitting and anisotropic Maschke-free semisimplicity.
* `PaperLib.Representation.disjoint_symmetricInvariantForms_alternatingInvariantForms`,
  `PaperLib.Representation.isInvariantForm_averageForm`,
  `PaperLib.Representation.averageForm_eq_self_iff`,
  `PaperLib.Representation.averageForm_idempotent`,
  `PaperLib.Representation.range_averageForm`: polarization direct sum and Reynolds idempotence.
* `PaperLib.Representation.exists_degenerate_isInvariantForm_nontrivial_kerSubrepresentation`,
  `PaperLib.Representation.exists_anisotropic_isInvariantForm_orthogonal_splitting`: active
  non-vacuity witnesses on `ℚ × ℚ`.

## References

* Winfried Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985,
  `doi:10.1007/978-3-642-69971-9`.
* Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN 978-3-540-35338-6.
* I. Martin Isaacs, *Character Theory of Finite Groups*, American Mathematical Society, 2006,
  `ISBN 9780821842294`, `doi:10.1090/chel/359`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, American Mathematical Society, 2004,
  `doi:10.1090/gsm/067`.
-/

public section

namespace PaperLib.Representation

open _root_.LinearMap (BilinForm)
open _root_.Representation
open TauCeti.Representation

/-! ### Quotient group invariance and invariant radicals -/

section Radicals

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- For a normal subgroup `N` of `G` on which `ρ` acts trivially, a bilinear form `B` is invariant
for `ρ.ofQuotient N` if and only if `B` is invariant for `ρ`. -/
@[scoped simp]
theorem isInvariantForm_ofQuotient_iff (N : Subgroup G) [N.Normal]
    [Representation.IsTrivial (ρ.comp N.subtype)] :
    IsInvariantForm (ρ.ofQuotient N) B ↔ IsInvariantForm ρ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ isInvariantForm_iff.mpr fun q x y ↦ ?_⟩
  · simpa only [Representation.ofQuotient_comp_mk'] using h.comp (QuotientGroup.mk' N)
  · induction q using QuotientGroup.induction_on with
    | H g => exact h.apply g x y

namespace IsInvariantForm

/-- The action of `ρ` preserves the left radical `LinearMap.ker B` of an invariant form `B`. -/
theorem apply_mem_ker (hB : IsInvariantForm ρ B) (g : G) {x : V} (hx : x ∈ LinearMap.ker B) :
    ρ g x ∈ LinearMap.ker B := by
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  rw [LinearMap.zero_apply, hB.apply_left g x y, hx, LinearMap.zero_apply]

/-- The left radical `LinearMap.ker B` of an invariant bilinear form `B` belongs to
`ρ.invtSubmodule`. -/
theorem ker_mem_invtSubmodule (hB : IsInvariantForm ρ B) :
    LinearMap.ker B ∈ ρ.invtSubmodule :=
  Representation.mem_invtSubmodule ρ |>.mpr fun g _ hx ↦ apply_mem_ker hB g hx

/-- The left radical `LinearMap.ker B` of an invariant bilinear form `B`, bundled as a
subrepresentation of `ρ`. -/
def kerSubrepresentation (hB : IsInvariantForm ρ B) : Subrepresentation ρ where
  toSubmodule := LinearMap.ker B
  apply_mem_toSubmodule g _ hx := apply_mem_ker hB g hx

/-- Unfolding formula for `kerSubrepresentation`. -/
theorem kerSubrepresentation_def (hB : IsInvariantForm ρ B) :
    kerSubrepresentation hB = ⟨LinearMap.ker B, fun g _ hx ↦ apply_mem_ker hB g hx⟩ := (rfl)

/-- The underlying submodule of `kerSubrepresentation hB` is `LinearMap.ker B`. -/
@[simp, grind =]
theorem toSubmodule_kerSubrepresentation (hB : IsInvariantForm ρ B) :
    (kerSubrepresentation hB).toSubmodule = LinearMap.ker B := (rfl)

/-- Membership criterion for `kerSubrepresentation hB`. -/
@[simp, grind =]
theorem mem_kerSubrepresentation (hB : IsInvariantForm ρ B) {x : V} :
    x ∈ kerSubrepresentation hB ↔ x ∈ LinearMap.ker B := (Iff.rfl)

/-- The right radical `LinearMap.ker B.flip` of an invariant bilinear form `B`, bundled as a
subrepresentation of `ρ` via `kerSubrepresentation hB.flip`. -/
def flipKerSubrepresentation (hB : IsInvariantForm ρ B) : Subrepresentation ρ :=
  kerSubrepresentation hB.flip

/-- Unfolding formula for `flipKerSubrepresentation`. -/
theorem flipKerSubrepresentation_def (hB : IsInvariantForm ρ B) :
    flipKerSubrepresentation hB = kerSubrepresentation hB.flip := (rfl)

/-- The underlying submodule of `flipKerSubrepresentation hB` is `LinearMap.ker B.flip`. -/
@[simp, grind =]
theorem toSubmodule_flipKerSubrepresentation (hB : IsInvariantForm ρ B) :
    (flipKerSubrepresentation hB).toSubmodule = LinearMap.ker B.flip := (rfl)

/-- Membership criterion for `flipKerSubrepresentation hB`. -/
@[simp, grind =]
theorem mem_flipKerSubrepresentation (hB : IsInvariantForm ρ B) {x : V} :
    x ∈ flipKerSubrepresentation hB ↔ x ∈ LinearMap.ker B.flip := (Iff.rfl)

/-- For a reflexive invariant bilinear form, the left and right radical subrepresentations
coincide. -/
theorem kerSubrepresentation_eq_flipKerSubrepresentation (hB : IsInvariantForm ρ B)
    (hRefl : B.IsRefl) :
    kerSubrepresentation hB = flipKerSubrepresentation hB :=
  Subrepresentation.toSubmodule_injective <|
    (toSubmodule_kerSubrepresentation hB).trans <|
      hRefl.ker_flip.symm.trans (toSubmodule_flipKerSubrepresentation hB).symm

end IsInvariantForm

end Radicals

/-! ### Nondegenerate quotient descent modulo the radical -/

end PaperLib.Representation

namespace PaperLib.Subrepresentation

open _root_.LinearMap (BilinForm)
open _root_.Representation
open _root_.Subrepresentation

section QuotientMonoid

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V}

/-- Descent of a bilinear form `B` to `V ⧸ S.toSubmodule` along a subrepresentation `S`
contained in both `LinearMap.ker B` and `LinearMap.ker B.flip`. -/
def quotientForm (S : _root_.Subrepresentation ρ) (B : BilinForm k V)
    (hL : S.toSubmodule ≤ LinearMap.ker B) (hR : S.toSubmodule ≤ LinearMap.ker B.flip) :
    BilinForm k (V ⧸ S.toSubmodule) :=
  B.liftQ₂ S.toSubmodule S.toSubmodule hL hR

/-- Unfolding formula for `PaperLib.Subrepresentation.quotientForm`. -/
theorem quotientForm_def (S : _root_.Subrepresentation ρ) (B : BilinForm k V)
    (hL : S.toSubmodule ≤ LinearMap.ker B) (hR : S.toSubmodule ≤ LinearMap.ker B.flip) :
    quotientForm S B hL hR = B.liftQ₂ S.toSubmodule S.toSubmodule hL hR := (rfl)

/-- Pointwise evaluation of `PaperLib.Subrepresentation.quotientForm` on quotient classes. -/
@[simp, grind =]
theorem quotientForm_mk (S : _root_.Subrepresentation ρ) (B : BilinForm k V)
    (hL : S.toSubmodule ≤ LinearMap.ker B) (hR : S.toSubmodule ≤ LinearMap.ker B.flip)
    (x y : V) :
    quotientForm S B hL hR (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := (rfl)

/-- Characterization of `PaperLib.Subrepresentation.quotientForm` by its values on quotient
classes. -/
theorem eq_quotientForm_iff (S : _root_.Subrepresentation ρ) (B : BilinForm k V)
    (hL : S.toSubmodule ≤ LinearMap.ker B) (hR : S.toSubmodule ≤ LinearMap.ker B.flip)
    {C : BilinForm k (V ⧸ S.toSubmodule)} :
    C = quotientForm S B hL hR ↔
      ∀ x y : V, C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  LinearMap.eq_liftQ₂_iff

/-- Uniqueness of the descended bilinear form `quotientForm S B hL hR` on `V ⧸ S.toSubmodule`. -/
theorem quotientForm_unique (S : _root_.Subrepresentation ρ) (B : BilinForm k V)
    (hL : S.toSubmodule ≤ LinearMap.ker B) (hR : S.toSubmodule ≤ LinearMap.ker B.flip)
    {C : BilinForm k (V ⧸ S.toSubmodule)}
    (hC : ∀ x y : V, C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y) :
    C = quotientForm S B hL hR :=
  (eq_quotientForm_iff S B hL hR).mpr hC

end QuotientMonoid

end PaperLib.Subrepresentation

namespace PaperLib.Representation

open _root_.LinearMap (BilinForm)
open _root_.Representation
open _root_.Subrepresentation
open TauCeti.Representation

section QuotientMonoid

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- The descended bilinear form `PaperLib.Subrepresentation.quotientForm S B hL hR` of a
`ρ`-invariant form `B` is invariant for `S.quotient`. -/
theorem IsInvariantForm.isInvariantForm_quotientForm (hB : IsInvariantForm ρ B)
    (S : _root_.Subrepresentation ρ) (hL : S.toSubmodule ≤ LinearMap.ker B)
    (hR : S.toSubmodule ≤ LinearMap.ker B.flip) :
    IsInvariantForm S.quotient (PaperLib.Subrepresentation.quotientForm S B hL hR) := by
  rw [isInvariantForm_iff]
  intro g x y
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  induction y using Submodule.Quotient.induction_on with
  | H v => exact hB.apply g u v

end QuotientMonoid

section Quotient

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

namespace IsInvariantForm

/-- Descent of a reflexive invariant bilinear form `B` modulo its radical subrepresentation
`kerSubrepresentation hB`. -/
def quotientKerForm (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) :
    BilinForm k (V ⧸ (kerSubrepresentation hB).toSubmodule) :=
  LinearMap.IsRefl.liftQ₂ B (kerSubrepresentation hB).toSubmodule hRefl
    (toSubmodule_kerSubrepresentation hB).le

/-- Unfolding formula for `quotientKerForm`. -/
theorem quotientKerForm_def (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) :
    quotientKerForm hB hRefl =
      LinearMap.IsRefl.liftQ₂ B (kerSubrepresentation hB).toSubmodule hRefl
        (toSubmodule_kerSubrepresentation hB).le := (rfl)

/-- Pointwise evaluation of `quotientKerForm` on quotient classes. -/
@[simp, grind =]
theorem quotientKerForm_mk (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) (x y : V) :
    quotientKerForm hB hRefl (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := (rfl)

/-- The descended form `quotientKerForm hB hRefl` modulo the radical is invariant for
`(kerSubrepresentation hB).quotient`. -/
theorem isInvariantForm_quotientKerForm (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) :
    IsInvariantForm (kerSubrepresentation hB).quotient (quotientKerForm hB hRefl) := by
  rw [quotientKerForm_def]
  exact isInvariantForm_quotientForm hB (kerSubrepresentation hB)
    (toSubmodule_kerSubrepresentation hB).le
    (hRefl.ker_flip ▸ (toSubmodule_kerSubrepresentation hB).le)

/-- The descended form `quotientKerForm hB hRefl` modulo the radical is reflexive. -/
theorem isRefl_quotientKerForm (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) :
    (quotientKerForm hB hRefl).IsRefl := by
  rw [quotientKerForm_def]
  exact LinearMap.IsRefl.isRefl_liftQ₂ hRefl (toSubmodule_kerSubrepresentation hB).le

/-- Descent of a reflexive invariant bilinear form modulo its radical yields a nondegenerate
bilinear form on `V ⧸ (kerSubrepresentation hB).toSubmodule`. -/
theorem nondegenerate_quotientKerForm (hB : IsInvariantForm ρ B) (hRefl : B.IsRefl) :
    (quotientKerForm hB hRefl).Nondegenerate := by
  rw [quotientKerForm_def]
  exact (LinearMap.IsRefl.nondegenerate_liftQ₂_iff hRefl
    (toSubmodule_kerSubrepresentation hB).le).mpr (toSubmodule_kerSubrepresentation hB)

/-- If an invariant bilinear form `B` is symmetric, its quotient modulo the radical is symmetric. -/
theorem isSymm_quotientKerForm (hB : IsInvariantForm ρ B) (hSymm : B.IsSymm) :
    (quotientKerForm hB hSymm.isRefl).IsSymm := by
  rw [quotientKerForm_def]
  exact LinearMap.BilinForm.isSymm_iff.mpr <|
    LinearMap.IsSymm.isSymm_liftQ₂ (LinearMap.BilinForm.isSymm_iff.mp hSymm)
      (toSubmodule_kerSubrepresentation hB).le

/-- If an invariant bilinear form `B` is alternating, its quotient modulo the radical is
alternating. -/
theorem isAlt_quotientKerForm (hB : IsInvariantForm ρ B) (hAlt : B.IsAlt) :
    (quotientKerForm hB hAlt.isRefl).IsAlt := by
  rw [quotientKerForm_def]
  exact LinearMap.IsAlt.isAlt_liftQ₂ hAlt (toSubmodule_kerSubrepresentation hB).le

end IsInvariantForm

end Quotient

/-! ### Orthogonal complement subrepresentations, equivariant projections, and semisimplicity -/

namespace IsInvariantForm

section OrthogonalSemiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- Without any reflexivity assumption on `B`, the right orthogonal complement
`B.orthogonal S.toSubmodule` of any subrepresentation `S` is preserved by `ρ g`. -/
theorem apply_mem_orthogonal (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (g : G) {w : V} (hw : w ∈ B.orthogonal S.toSubmodule) :
    ρ g w ∈ B.orthogonal S.toSubmodule := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
  intro x hx
  calc B x (ρ g w)
      = B (ρ g (ρ g⁻¹ x)) (ρ g w) := by rw [Representation.self_inv_apply]
    _ = B (ρ g⁻¹ x) w := hB.apply g (ρ g⁻¹ x) w
    _ = 0 := hw (ρ g⁻¹ x) (S.apply_mem_toSubmodule g⁻¹ hx)

/-- The right orthogonal complement `B.orthogonal S.toSubmodule` of a subrepresentation `S`
belongs to `ρ.invtSubmodule`. -/
theorem orthogonal_mem_invtSubmodule (hB : IsInvariantForm ρ B) (S : Subrepresentation ρ) :
    B.orthogonal S.toSubmodule ∈ ρ.invtSubmodule :=
  Representation.mem_invtSubmodule ρ |>.mpr fun g _ hw ↦ apply_mem_orthogonal hB g hw

/-- The right orthogonal complement `B.orthogonal S.toSubmodule` of a subrepresentation `S` with
respect to an invariant bilinear form `B`, bundled as a subrepresentation of `ρ`. -/
def orthogonalSubrepresentation (hB : IsInvariantForm ρ B) (S : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := B.orthogonal S.toSubmodule
  apply_mem_toSubmodule g _ hw := apply_mem_orthogonal hB g hw

/-- Unfolding formula for `orthogonalSubrepresentation`. -/
theorem orthogonalSubrepresentation_def (hB : IsInvariantForm ρ B) (S : Subrepresentation ρ) :
    orthogonalSubrepresentation hB S =
      ⟨B.orthogonal S.toSubmodule, fun g _ hw ↦ apply_mem_orthogonal hB g hw⟩ := (rfl)

/-- The underlying submodule of `orthogonalSubrepresentation hB S` is
`B.orthogonal S.toSubmodule`. -/
@[simp, grind =]
theorem toSubmodule_orthogonalSubrepresentation (hB : IsInvariantForm ρ B)
    (S : Subrepresentation ρ) :
    (orthogonalSubrepresentation hB S).toSubmodule = B.orthogonal S.toSubmodule := (rfl)

/-- Membership criterion for `orthogonalSubrepresentation hB S`. -/
@[simp, grind =]
theorem mem_orthogonalSubrepresentation (hB : IsInvariantForm ρ B)
    {S : Subrepresentation ρ} {w : V} :
    w ∈ orthogonalSubrepresentation hB S ↔ ∀ x ∈ S, B x w = 0 := (Iff.rfl)

/-- Inclusion of subrepresentations reverses inclusion of their orthogonal complements. -/
theorem orthogonalSubrepresentation_le (hB : IsInvariantForm ρ B)
    {S T : Subrepresentation ρ} (hST : S ≤ T) :
    orthogonalSubrepresentation hB T ≤ orthogonalSubrepresentation hB S := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation,
    toSubmodule_orthogonalSubrepresentation]
  exact LinearMap.BilinForm.orthogonal_le hST

/-- Taking the orthogonal complement subrepresentation with respect to `hB` is antitone. -/
theorem antitone_orthogonalSubrepresentation (hB : IsInvariantForm ρ B) :
    Antitone (orthogonalSubrepresentation hB) :=
  fun _ _ hST ↦ orthogonalSubrepresentation_le hB hST

/-- The orthogonal complement of the trivial subrepresentation `⊥` is `⊤`. -/
@[simp]
theorem orthogonalSubrepresentation_bot (hB : IsInvariantForm ρ B) :
    orthogonalSubrepresentation hB ⊥ = ⊤ :=
  Subrepresentation.toSubmodule_injective <|
    (toSubmodule_orthogonalSubrepresentation hB ⊥).trans B.orthogonal_bot

end OrthogonalSemiring

section OrthogonalSplitting

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- When `S` is complementary to `orthogonalSubrepresentation hB S`, `ρ` splits equivariantly as
the direct product of `S` and `orthogonalSubrepresentation hB S`. -/
noncomputable def equivProdOrthogonal (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    ρ.Equiv (S.toRepresentation.prod (orthogonalSubrepresentation hB S).toRepresentation) :=
  Subrepresentation.equivProdOfIsCompl hc

/-- Unfolding formula for `equivProdOrthogonal`. -/
theorem equivProdOrthogonal_def (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    equivProdOrthogonal hB hc = Subrepresentation.equivProdOfIsCompl hc := (rfl)

/-- Pointwise evaluation of `equivProdOrthogonal`. -/
@[simp, grind =]
theorem equivProdOrthogonal_apply (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) (v : V) :
    equivProdOrthogonal hB hc v =
      (Submodule.prodEquivOfIsCompl S.toSubmodule (orthogonalSubrepresentation hB S).toSubmodule
        (Subrepresentation.isCompl_toSubmodule.mpr hc)).symm v :=
  Subrepresentation.equivProdOfIsCompl_apply hc v

/-- Pointwise evaluation of `(equivProdOrthogonal hB hc).symm` as componentwise addition. -/
@[simp, grind =]
theorem equivProdOrthogonal_symm_apply (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S))
    (v : S.toSubmodule × (orthogonalSubrepresentation hB S).toSubmodule) :
    (equivProdOrthogonal hB hc).symm v = (v.1 : V) + (v.2 : V) :=
  Subrepresentation.equivProdOfIsCompl_symm_apply hc v

/-- The equivariant orthogonal projection endomorphism onto `S.toSubmodule` along
`(orthogonalSubrepresentation hB S).toSubmodule`, bundled as an intertwining map `ρ → ρ`. -/
noncomputable def orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    Representation.IntertwiningMap ρ ρ :=
  let hc_sub : IsCompl S.toSubmodule (orthogonalSubrepresentation hB S).toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hc
  let p := S.toSubmodule.projection (orthogonalSubrepresentation hB S).toSubmodule hc_sub
  p.intertwiningMap_of_isIntertwiningMap ρ ρ fun g v ↦ by
    have hidem : IsIdempotentElem p := Submodule.isIdempotentElem_projection hc_sub
    have hcomm : Commute p (ρ g) := by
      rw [LinearMap.IsIdempotentElem.commute_iff hidem, Submodule.range_projection,
        Submodule.ker_projection]
      exact ⟨fun x hx ↦ S.apply_mem_toSubmodule g hx,
        fun x hx ↦ (orthogonalSubrepresentation hB S).apply_mem_toSubmodule g hx⟩
    exact DFunLike.congr_fun hcomm.eq v

/-- The underlying linear map of `orthogonalProj hB hc` is `Submodule.projection`. -/
@[simp]
theorem toLinearMap_orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    (orthogonalProj hB hc).toLinearMap =
      S.toSubmodule.projection (orthogonalSubrepresentation hB S).toSubmodule
        (Subrepresentation.isCompl_toSubmodule.mpr hc) := (rfl)

/-- Pointwise unfolding formula for `orthogonalProj`. -/
theorem orthogonalProj_def (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) (x : V) :
    orthogonalProj hB hc x =
      S.toSubmodule.projection (orthogonalSubrepresentation hB S).toSubmodule
        (Subrepresentation.isCompl_toSubmodule.mpr hc) x := (rfl)

/-- The orthogonal projection fixes every element of `S.toSubmodule`. -/
@[simp]
theorem orthogonalProj_apply_coe_left (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) (x : S.toSubmodule) :
    orthogonalProj hB hc (x : V) = x := by
  change (orthogonalProj hB hc).toLinearMap (x : V) = x
  rw [toLinearMap_orthogonalProj]
  exact Submodule.projection_apply_left (Subrepresentation.isCompl_toSubmodule.mpr hc) x

/-- Evaluating `orthogonalProj hB hc` on an element of `S` fixes that element. -/
theorem orthogonalProj_apply_of_mem_left (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) {x : V} (hx : x ∈ S) :
    orthogonalProj hB hc x = x :=
  orthogonalProj_apply_coe_left hB hc ⟨x, hx⟩

/-- The orthogonal projection annihilates every element of
`(orthogonalSubrepresentation hB S).toSubmodule`. -/
@[simp]
theorem orthogonalProj_apply_coe_right (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S))
    (x : (orthogonalSubrepresentation hB S).toSubmodule) :
    orthogonalProj hB hc (x : V) = 0 := by
  change (orthogonalProj hB hc).toLinearMap (x : V) = 0
  rw [toLinearMap_orthogonalProj]
  exact Submodule.projection_apply_right (Subrepresentation.isCompl_toSubmodule.mpr hc) x

/-- Evaluating `orthogonalProj hB hc` on an element of `B.orthogonal S.toSubmodule` gives `0`. -/
theorem orthogonalProj_apply_of_mem_right (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) {x : V}
    (hx : x ∈ B.orthogonal S.toSubmodule) :
    orthogonalProj hB hc x = 0 :=
  orthogonalProj_apply_coe_right hB hc
    ⟨x, (toSubmodule_orthogonalSubrepresentation hB S).symm ▸ hx⟩

/-- The equivariant orthogonal projection is idempotent under composition. -/
@[simp]
theorem orthogonalProj_comp_self (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    (orthogonalProj hB hc).comp (orthogonalProj hB hc) = orthogonalProj hB hc := by
  apply Representation.IntertwiningMap.ext
  rw [Representation.IntertwiningMap.comp_toLinearMap, toLinearMap_orthogonalProj]
  exact Submodule.isIdempotentElem_projection (Subrepresentation.isCompl_toSubmodule.mpr hc)

/-- The equivariant orthogonal projection is an idempotent endomorphism of `ρ`. -/
@[simp]
theorem isIdempotentElem_orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    IsIdempotentElem (orthogonalProj hB hc) :=
  orthogonalProj_comp_self hB hc

/-- The range of `orthogonalProj hB hc` is `S`. -/
@[simp]
theorem range_orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    (orthogonalProj hB hc).range = S := by
  apply Subrepresentation.toSubmodule_injective
  rw [Representation.IntertwiningMap.range_toSubmodule, toLinearMap_orthogonalProj]
  exact Submodule.range_projection (Subrepresentation.isCompl_toSubmodule.mpr hc)

/-- The linear kernel of `orthogonalProj hB hc` is `B.orthogonal S.toSubmodule`. -/
theorem ker_toLinearMap_orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    LinearMap.ker (orthogonalProj hB hc).toLinearMap = B.orthogonal S.toSubmodule := by
  rw [toLinearMap_orthogonalProj, Submodule.ker_projection,
    toSubmodule_orthogonalSubrepresentation]

/-- The kernel subrepresentation of `orthogonalProj hB hc` is
`orthogonalSubrepresentation hB S`. -/
@[simp]
theorem ker_orthogonalProj (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) :
    (orthogonalProj hB hc).ker = orthogonalSubrepresentation hB S := by
  apply Subrepresentation.toSubmodule_injective
  rw [Representation.IntertwiningMap.ker_toSubmodule, ker_toLinearMap_orthogonalProj,
    toSubmodule_orthogonalSubrepresentation]

/-- When `B` is symmetric, the equivariant orthogonal projection `orthogonalProj hB hc` is
self-adjoint with respect to `B`. -/
theorem apply_orthogonalProj_left (hB : IsInvariantForm ρ B) {S : Subrepresentation ρ}
    (hc : IsCompl S (orthogonalSubrepresentation hB S)) (hSymm : B.IsSymm) (x y : V) :
    B (orthogonalProj hB hc x) y = B x (orthogonalProj hB hc y) := by
  let hc_sub : IsCompl S.toSubmodule (orthogonalSubrepresentation hB S).toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hc
  have hx_mem : orthogonalProj hB hc x ∈ S.toSubmodule := by
    rw [orthogonalProj_def]
    exact Submodule.projection_apply_mem hc_sub x
  have hy_mem : orthogonalProj hB hc y ∈ S.toSubmodule := by
    rw [orthogonalProj_def]
    exact Submodule.projection_apply_mem hc_sub y
  have hx_sub : x - orthogonalProj hB hc x ∈ B.orthogonal S.toSubmodule := by
    rw [← toSubmodule_orthogonalSubrepresentation hB S, orthogonalProj_def]
    exact Submodule.sub_projection_mem hc_sub x
  have hy_sub : y - orthogonalProj hB hc y ∈ B.orthogonal S.toSubmodule := by
    rw [← toSubmodule_orthogonalSubrepresentation hB S, orthogonalProj_def]
    exact Submodule.sub_projection_mem hc_sub y
  have h1 : B (orthogonalProj hB hc x) (y - orthogonalProj hB hc y) = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hy_sub) _ hx_mem
  have h2 : B (x - orthogonalProj hB hc x) (orthogonalProj hB hc y) = 0 := by
    rw [hSymm.eq]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx_sub) _ hy_mem
  rw [map_sub] at h1
  rw [LinearMap.map_sub₂] at h2
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm

/-- Over any commutative ring, if `B` is a symmetric invariant bilinear form whose restriction to
`S.toSubmodule` is a perfect pairing, then `S` and `orthogonalSubrepresentation hB S` are
complementary subrepresentations. -/
theorem isCompl_orthogonalSubrepresentation_of_isPerfPair (hB : IsInvariantForm ρ B)
    (hSymm : B.IsSymm) (S : Subrepresentation ρ) [(B.restrict S.toSubmodule).IsPerfPair] :
    IsCompl S (orthogonalSubrepresentation hB S) := by
  rw [← Subrepresentation.isCompl_toSubmodule, toSubmodule_orthogonalSubrepresentation]
  exact B.isCompl_orthogonal_of_restrict_bijective S.toSubmodule (hSymm.restrict S.toSubmodule)
    (LinearMap.IsPerfPair.bijective_left (B.restrict S.toSubmodule))

end OrthogonalSplitting

section OrthogonalField

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- Over a field, if `S` is a finite-dimensional subrepresentation on which the restriction of an
invariant bilinear form `B` is nondegenerate, then `S` is complementary to
`orthogonalSubrepresentation hB S` (even when `B` is non-reflexive and `V` is
infinite-dimensional). -/
theorem isCompl_orthogonalSubrepresentation_of_restrict_nondegenerate (hB : IsInvariantForm ρ B)
    (S : Subrepresentation ρ) [FiniteDimensional k S.toSubmodule]
    (hnd : (B.restrict S.toSubmodule).Nondegenerate) :
    IsCompl S (orthogonalSubrepresentation hB S) := by
  rw [← Subrepresentation.isCompl_toSubmodule, toSubmodule_orthogonalSubrepresentation]
  have hnd_flip : (B.flip.restrict S.toSubmodule).Nondegenerate := hnd.flip
  have hinj : Function.Injective (B.flip.restrict S.toSubmodule) :=
    LinearMap.ker_eq_bot.mp hnd_flip.ker_eq_bot
  exact B.isCompl_orthogonal_of_flip_restrict_bijective S.toSubmodule
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

section Anisotropic

variable [FiniteDimensional k V]

/-- For a reflexive invariant bilinear form `B` with anisotropic diagonal on a finite-dimensional
vector space, every subrepresentation `S` is complementary to `orthogonalSubrepresentation hB S`. -/
theorem isCompl_orthogonalSubrepresentation_of_anisotropic (hB : IsInvariantForm ρ B)
    (hRefl : B.IsRefl) (hani : B.toQuadraticMap.Anisotropic) (S : Subrepresentation ρ) :
    IsCompl S (orthogonalSubrepresentation hB S) := by
  rw [← Subrepresentation.isCompl_toSubmodule, toSubmodule_orthogonalSubrepresentation]
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hRefl ?_
  rw [B.restrict_eq_compl₁₂]
  exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
    (B.anisotropic_toQuadraticMap_compl₁₂ hani S.toSubmodule.subtype
      S.toSubmodule.injective_subtype)

/-- **Anisotropic Maschke-free semisimplicity**: a finite-dimensional representation over an
arbitrary field carrying a reflexive invariant bilinear form with anisotropic diagonal is
semisimple, with no finiteness or characteristic hypothesis on `G`. -/
theorem isSemisimpleRepresentation_of_anisotropic (hB : IsInvariantForm ρ B)
    (hRefl : B.IsRefl) (hani : B.toQuadraticMap.Anisotropic) :
    Representation.IsSemisimpleRepresentation ρ :=
  ⟨fun S ↦ ⟨orthogonalSubrepresentation hB S,
    isCompl_orthogonalSubrepresentation_of_anisotropic hB hRefl hani S⟩⟩

/-- If a finite-dimensional representation `ρ` carries a reflexive invariant bilinear form with
anisotropic diagonal, its associated `MonoidAlgebra k G`-module `ρ.asModule` is semisimple. -/
theorem isSemisimpleModule_asModule_of_anisotropic (hB : IsInvariantForm ρ B)
    (hRefl : B.IsRefl) (hani : B.toQuadraticMap.Anisotropic) :
    IsSemisimpleModule (MonoidAlgebra k G) ρ.asModule :=
  (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (isSemisimpleRepresentation_of_anisotropic hB hRefl hani)

end Anisotropic

end OrthogonalField

end IsInvariantForm

/-! ### Polarization decomposition of invariant forms -/

section Polarization

variable {k G V : Type*} [CommRing k] [Invertible (2 : k)] [Monoid G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- The `k`-linear symmetrization operator `B ↦ ⅟2 • (B + B.flip)` on bilinear forms. -/
def symmetrizeForm : BilinForm k V →ₗ[k] BilinForm k V where
  toFun B := ⅟(2 : k) • (B + B.flip)
  map_add' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.add_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul]; ring
  map_smul' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.add_apply, LinearMap.BilinForm.flip_apply,
      RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding formula for `symmetrizeForm`. -/
theorem symmetrizeForm_def (B : BilinForm k V) :
    symmetrizeForm B = ⅟(2 : k) • (B + B.flip) := (rfl)

/-- Pointwise evaluation of `symmetrizeForm`. -/
@[simp, grind =]
theorem symmetrizeForm_apply (B : BilinForm k V) (x y : V) :
    symmetrizeForm B x y = ⅟(2 : k) * (B x y + B y x) := by
  simp only [symmetrizeForm_def, LinearMap.smul_apply, LinearMap.BilinForm.add_apply,
    LinearMap.BilinForm.flip_apply, smul_eq_mul]

/-- The `k`-linear skew-symmetrization operator `B ↦ ⅟2 • (B - B.flip)` on bilinear forms. -/
def skewSymmetrizeForm : BilinForm k V →ₗ[k] BilinForm k V where
  toFun B := ⅟(2 : k) • (B - B.flip)
  map_add' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.sub_apply, LinearMap.BilinForm.add_apply,
      LinearMap.BilinForm.flip_apply, smul_eq_mul]; ring
  map_smul' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.BilinForm.sub_apply, LinearMap.BilinForm.flip_apply,
      RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding formula for `skewSymmetrizeForm`. -/
theorem skewSymmetrizeForm_def (B : BilinForm k V) :
    skewSymmetrizeForm B = ⅟(2 : k) • (B - B.flip) := (rfl)

/-- Pointwise evaluation of `skewSymmetrizeForm`. -/
@[simp, grind =]
theorem skewSymmetrizeForm_apply (B : BilinForm k V) (x y : V) :
    skewSymmetrizeForm B x y = ⅟(2 : k) * (B x y - B y x) := by
  simp only [skewSymmetrizeForm_def, LinearMap.smul_apply, LinearMap.BilinForm.sub_apply,
    LinearMap.BilinForm.flip_apply, smul_eq_mul]

/-- The symmetrization `symmetrizeForm B` of any bilinear form is symmetric. -/
theorem isSymm_symmetrizeForm (B : BilinForm k V) : (symmetrizeForm B).IsSymm :=
  ⟨fun x y ↦ by rw [symmetrizeForm_apply, symmetrizeForm_apply, add_comm]⟩

/-- The skew-symmetrization `skewSymmetrizeForm B` of any bilinear form is alternating. -/
theorem isAlt_skewSymmetrizeForm (B : BilinForm k V) : (skewSymmetrizeForm B).IsAlt :=
  fun x ↦ by rw [skewSymmetrizeForm_apply, sub_self, mul_zero]

/-- Any bilinear form splits as the sum of its symmetrization and skew-symmetrization. -/
@[simp]
theorem symmetrizeForm_add_skewSymmetrizeForm (B : BilinForm k V) :
    symmetrizeForm B + skewSymmetrizeForm B = B := by
  ext x y
  rw [LinearMap.BilinForm.add_apply, symmetrizeForm_apply, skewSymmetrizeForm_apply]
  calc ⅟(2 : k) * (B x y + B y x) + ⅟(2 : k) * (B x y - B y x)
      = (⅟(2 : k) * (2 : k)) * B x y := by ring
    _ = B x y := by rw [invOf_mul_self, one_mul]

/-- Symmetrization fixes every symmetric bilinear form. -/
@[simp]
theorem symmetrizeForm_eq_self_of_isSymm {B : BilinForm k V} (hB : B.IsSymm) :
    symmetrizeForm B = B := by
  ext x y
  rw [symmetrizeForm_apply, hB.eq y x, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]

/-- Skew-symmetrization annihilates every symmetric bilinear form. -/
@[simp]
theorem skewSymmetrizeForm_eq_zero_of_isSymm {B : BilinForm k V} (hB : B.IsSymm) :
    skewSymmetrizeForm B = 0 := by
  ext x y
  rw [skewSymmetrizeForm_apply, hB.eq y x, sub_self, mul_zero, LinearMap.BilinForm.zero_apply]

/-- Skew-symmetrization fixes every alternating bilinear form. -/
@[simp]
theorem skewSymmetrizeForm_eq_self_of_isAlt {B : BilinForm k V} (hB : B.IsAlt) :
    skewSymmetrizeForm B = B := by
  ext x y
  rw [skewSymmetrizeForm_apply, ← hB.neg_eq x y, sub_neg_eq_add, ← two_mul, ← mul_assoc,
    invOf_mul_self, one_mul]

/-- Symmetrization annihilates every alternating bilinear form. -/
@[simp]
theorem symmetrizeForm_eq_zero_of_isAlt {B : BilinForm k V} (hB : B.IsAlt) :
    symmetrizeForm B = 0 := by
  ext x y
  rw [symmetrizeForm_apply, ← hB.neg_eq x y, add_neg_cancel, mul_zero,
    LinearMap.BilinForm.zero_apply]

/-- Symmetrization preserves `ρ`-invariance of bilinear forms. -/
theorem IsInvariantForm.symmetrizeForm (hB : IsInvariantForm ρ B) :
    IsInvariantForm ρ (Representation.symmetrizeForm B) :=
  (hB.add hB.flip).smul ⅟(2 : k)

/-- Skew-symmetrization preserves `ρ`-invariance of bilinear forms. -/
theorem IsInvariantForm.skewSymmetrizeForm (hB : IsInvariantForm ρ B) :
    IsInvariantForm ρ (Representation.skewSymmetrizeForm B) :=
  isInvariantForm_iff.mpr fun g x y ↦ by simp [hB.apply g x y, hB.apply g y x]

/-- When `2` is invertible in `k`, the submodules of symmetric and alternating invariant bilinear
forms are disjoint. -/
theorem disjoint_symmetricInvariantForms_alternatingInvariantForms
    (ρ : Representation k G V) :
    Disjoint (symmetricInvariantForms ρ) (alternatingInvariantForms ρ) := by
  rw [disjoint_iff]
  exact symmetricInvariantForms_inf_alternatingInvariantForms
    (isUnit_of_invertible (2 : k)).isRegular.left ρ

/-- Canonical `k`-linear polarization equivalence decomposing `invariantForms ρ` into
`symmetricInvariantForms ρ × alternatingInvariantForms ρ` when `2` is invertible in `k`. -/
def invariantFormsPolarEquiv (ρ : Representation k G V) :
    invariantForms ρ ≃ₗ[k] symmetricInvariantForms ρ × alternatingInvariantForms ρ where
  toFun B :=
    (⟨symmetrizeForm B.1, mem_symmetricInvariantForms.mpr
      ⟨IsInvariantForm.symmetrizeForm (mem_invariantForms.mp B.2), isSymm_symmetrizeForm B.1⟩⟩,
     ⟨skewSymmetrizeForm B.1, mem_alternatingInvariantForms.mpr
      ⟨IsInvariantForm.skewSymmetrizeForm (mem_invariantForms.mp B.2),
        isAlt_skewSymmetrizeForm B.1⟩⟩)
  map_add' _ _ := by ext <;> simp [map_add]
  map_smul' _ _ := by ext <;> simp [map_smul]
  invFun P :=
    ⟨P.1.1 + P.2.1, mem_invariantForms.mpr
      ((mem_symmetricInvariantForms.mp P.1.2).1.add (mem_alternatingInvariantForms.mp P.2.2).1)⟩
  left_inv B := Subtype.ext (symmetrizeForm_add_skewSymmetrizeForm B.1)
  right_inv P := by
    have hP1 := (mem_symmetricInvariantForms.mp P.1.2).2
    have hP2 := (mem_alternatingInvariantForms.mp P.2.2).2
    ext x y
    · change (symmetrizeForm (P.1.1 + P.2.1)) x y = P.1.1 x y
      rw [map_add, symmetrizeForm_eq_self_of_isSymm hP1, symmetrizeForm_eq_zero_of_isAlt hP2,
        add_zero]
    · change (skewSymmetrizeForm (P.1.1 + P.2.1)) x y = P.2.1 x y
      rw [map_add, skewSymmetrizeForm_eq_zero_of_isSymm hP1,
        skewSymmetrizeForm_eq_self_of_isAlt hP2, zero_add]

/-- The first component of `invariantFormsPolarEquiv ρ B` has underlying form
`symmetrizeForm B`. -/
@[simp, grind =]
theorem coe_fst_invariantFormsPolarEquiv_apply (ρ : Representation k G V) (B : invariantForms ρ) :
    ((invariantFormsPolarEquiv ρ B).1 : BilinForm k V) = symmetrizeForm (B : BilinForm k V) :=
  (rfl)

/-- The second component of `invariantFormsPolarEquiv ρ B` has underlying form
`skewSymmetrizeForm B`. -/
@[simp, grind =]
theorem coe_snd_invariantFormsPolarEquiv_apply (ρ : Representation k G V) (B : invariantForms ρ) :
    ((invariantFormsPolarEquiv ρ B).2 : BilinForm k V) = skewSymmetrizeForm (B : BilinForm k V) :=
  (rfl)

/-- Explicit formula for `invariantFormsPolarEquiv ρ B`. -/
theorem invariantFormsPolarEquiv_apply (ρ : Representation k G V) (B : invariantForms ρ) :
    invariantFormsPolarEquiv ρ B =
      (⟨symmetrizeForm B.1, mem_symmetricInvariantForms.mpr
        ⟨IsInvariantForm.symmetrizeForm (mem_invariantForms.mp B.2), isSymm_symmetrizeForm B.1⟩⟩,
       ⟨skewSymmetrizeForm B.1, mem_alternatingInvariantForms.mpr
        ⟨IsInvariantForm.skewSymmetrizeForm (mem_invariantForms.mp B.2),
          isAlt_skewSymmetrizeForm B.1⟩⟩) :=
  (rfl)

/-- The underlying bilinear form of `(invariantFormsPolarEquiv ρ).symm P` is `P.1 + P.2`. -/
@[simp, grind =]
theorem coe_invariantFormsPolarEquiv_symm_apply (ρ : Representation k G V)
    (P : symmetricInvariantForms ρ × alternatingInvariantForms ρ) :
    (((invariantFormsPolarEquiv ρ).symm P : invariantForms ρ) : BilinForm k V) =
      (P.1 : BilinForm k V) + (P.2 : BilinForm k V) := (rfl)

/-- Explicit formula for `(invariantFormsPolarEquiv ρ).symm P`. -/
theorem invariantFormsPolarEquiv_symm_apply (ρ : Representation k G V)
    (P : symmetricInvariantForms ρ × alternatingInvariantForms ρ) :
    (invariantFormsPolarEquiv ρ).symm P =
      ⟨P.1.1 + P.2.1, mem_invariantForms.mpr
        ((mem_symmetricInvariantForms.mp P.1.2).1.add
          (mem_alternatingInvariantForms.mp P.2.2).1)⟩ := (rfl)

end Polarization

/-! ### Normalized Reynolds averaging on bilinear forms -/

section AverageForm

variable {k G V : Type*} [CommSemiring k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]
  [AddCommMonoid V] [Module k V]

/-- Normalized Reynolds averaging operator `B ↦ ⅟|G| • sumOfConjugatesForm ρ B` on bilinear
forms of a representation `ρ` of a finite group `G` of invertible order in `k`. -/
noncomputable def averageForm (ρ : Representation k G V) :
    BilinForm k V →ₗ[k] BilinForm k V where
  toFun B := ⅟(Nat.card G : k) • sumOfConjugatesForm ρ B
  map_add' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp [sumOfConjugatesForm_apply, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := LinearMap.BilinForm.ext fun _ _ ↦ by
    simp only [LinearMap.smul_apply, sumOfConjugatesForm_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Unfolding formula for `Representation.averageForm` in terms of `sumOfConjugatesForm`. -/
theorem averageForm_def (ρ : Representation k G V) (B : BilinForm k V) :
    averageForm ρ B = ⅟(Nat.card G : k) • sumOfConjugatesForm ρ B := (rfl)

/-- Pointwise evaluation of `Representation.averageForm`. -/
@[simp, grind =]
theorem averageForm_apply (ρ : Representation k G V) (B : BilinForm k V) (x y : V) :
    averageForm ρ B x y = ⅟(Nat.card G : k) * ∑ g : G, B (ρ g x) (ρ g y) := by
  simp [averageForm_def, smul_eq_mul]

/-- The Reynolds average `averageForm ρ B` of any bilinear form `B` is `ρ`-invariant. -/
@[simp]
theorem isInvariantForm_averageForm (ρ : Representation k G V) (B : BilinForm k V) :
    IsInvariantForm ρ (averageForm ρ B) :=
  (isInvariantForm_sumOfConjugatesForm ρ B).smul ⅟(Nat.card G : k)

/-- Reynolds averaging fixes every `ρ`-invariant bilinear form. -/
@[simp]
theorem averageForm_eq_self_of_isInvariantForm {ρ : Representation k G V} {B : BilinForm k V}
    (hB : IsInvariantForm ρ B) : averageForm ρ B = B := by
  ext x y
  simp only [averageForm_apply, hB.apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul, ← mul_assoc, invOf_mul_self, one_mul]

/-- A bilinear form `B` is fixed by `averageForm ρ` if and only if `B` is `ρ`-invariant. -/
theorem averageForm_eq_self_iff {ρ : Representation k G V} {B : BilinForm k V} :
    averageForm ρ B = B ↔ IsInvariantForm ρ B :=
  ⟨fun h ↦ h ▸ isInvariantForm_averageForm ρ B, averageForm_eq_self_of_isInvariantForm⟩

/-- The Reynolds averaging operator `averageForm ρ` is idempotent under composition. -/
@[simp]
theorem averageForm_idempotent (ρ : Representation k G V) :
    (averageForm ρ).comp (averageForm ρ) = averageForm ρ :=
  LinearMap.ext fun B ↦ averageForm_eq_self_of_isInvariantForm (isInvariantForm_averageForm ρ B)

/-- Applying `averageForm ρ` twice to a bilinear form `B` equals applying it once. -/
theorem averageForm_averageForm (ρ : Representation k G V) (B : BilinForm k V) :
    averageForm ρ (averageForm ρ B) = averageForm ρ B :=
  averageForm_eq_self_of_isInvariantForm (isInvariantForm_averageForm ρ B)

/-- The range of `averageForm ρ` is the submodule `invariantForms ρ` of `ρ`-invariant forms. -/
@[simp]
theorem range_averageForm (ρ : Representation k G V) :
    LinearMap.range (averageForm ρ) = invariantForms ρ := by
  refine le_antisymm ?_ fun B hB ↦
    ⟨B, averageForm_eq_self_of_isInvariantForm (mem_invariantForms.mp hB)⟩
  rintro - ⟨B, rfl⟩
  exact mem_invariantForms.mpr (isInvariantForm_averageForm ρ B)

/-- Reynolds averaging commutes with `LinearMap.BilinForm.flip`. -/
@[simp]
theorem averageForm_flip (ρ : Representation k G V) (B : BilinForm k V) :
    averageForm ρ B.flip = (averageForm ρ B).flip :=
  LinearMap.BilinForm.ext fun _ _ ↦ by simp [averageForm_apply]

/-- The Reynolds average of a symmetric bilinear form is symmetric. -/
theorem isSymm_averageForm {ρ : Representation k G V} {B : BilinForm k V} (hB : B.IsSymm) :
    (averageForm ρ B).IsSymm :=
  (isSymm_sumOfConjugatesForm hB).smul ⅟(Nat.card G : k)

/-- The Reynolds average of an alternating bilinear form is alternating. -/
theorem isAlt_averageForm {ρ : Representation k G V} {B : BilinForm k V} (hB : B.IsAlt) :
    (averageForm ρ B).IsAlt :=
  fun x ↦ by simp [averageForm_apply, hB.self_eq_zero]

end AverageForm

/-! ### Active non-vacuity witnesses on `ℚ × ℚ` -/

section Witnesses

private def intUnitsPlaneRep : Representation ℚ ℤˣ (ℚ × ℚ) where
  toFun u := LinearMap.id.prodMap ((u : ℤ) • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_smul]

private theorem intUnitsPlaneRep_apply (u : ℤˣ) (x : ℚ × ℚ) :
    intUnitsPlaneRep u x = (x.1, (u : ℤ) • x.2) := rfl

private theorem intUnitsPlaneRep_nontrivial :
    ∃ u : ℤˣ, intUnitsPlaneRep u ≠ LinearMap.id := by
  refine ⟨-1, fun h ↦ ?_⟩
  have h01 := congrArg (fun f : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ ↦ (f (0, 1)).2) h
  norm_num [intUnitsPlaneRep_apply] at h01

private theorem intUnits_smul_mul_smul (u : ℤˣ) (a b : ℚ) :
    ((u : ℤ) • a) * ((u : ℤ) • b) = a * b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private def fstMulForm : BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

private def dotForm : BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Active witness on `ℚ × ℚ` under the nontrivial `ℤˣ`-action `(x, y) ↦ (x, u • y)`:
the degenerate symmetric invariant form `(x₁, y₁), (x₂, y₂) ↦ x₁ * x₂` is nonzero,
has a proper nontrivial radical subrepresentation, and descends to a nondegenerate symmetric
invariant form on a nontrivial quotient representation. -/
theorem exists_degenerate_isInvariantForm_nontrivial_kerSubrepresentation :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)) (B : BilinForm ℚ (ℚ × ℚ))
      (hB : IsInvariantForm ρ B) (hSymm : B.IsSymm),
      (∃ u : ℤˣ, ρ u ≠ LinearMap.id) ∧ B ≠ 0 ∧ ¬ B.Nondegenerate ∧
      IsInvariantForm.kerSubrepresentation hB ≠ ⊥ ∧
      IsInvariantForm.kerSubrepresentation hB ≠ ⊤ ∧
      Nontrivial ((ℚ × ℚ) ⧸ (IsInvariantForm.kerSubrepresentation hB).toSubmodule) ∧
      (IsInvariantForm.quotientKerForm hB hSymm.isRefl).Nondegenerate := by
  have hInv : IsInvariantForm intUnitsPlaneRep fstMulForm :=
    isInvariantForm_iff.mpr fun _ _ _ ↦ rfl
  have hSymm : fstMulForm.IsSymm := ⟨fun x y ↦ mul_comm x.1 y.1⟩
  refine ⟨intUnitsPlaneRep, fstMulForm, hInv, hSymm, intUnitsPlaneRep_nontrivial,
    ?_, ?_, ?_, ?_, ?_, IsInvariantForm.nondegenerate_quotientKerForm hInv hSymm.isRefl⟩
  · intro h0
    have h10 := LinearMap.BilinForm.congr_fun h0 ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))
    norm_num [fstMulForm] at h10
  · intro hnd
    have h01 : ((0 : ℚ), (1 : ℚ)) = 0 :=
      hnd.1 ((0 : ℚ), (1 : ℚ)) fun y ↦ by simp [fstMulForm]
    exact one_ne_zero (congrArg Prod.snd h01)
  · intro hbot
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ IsInvariantForm.kerSubrepresentation hInv :=
      (IsInvariantForm.mem_kerSubrepresentation hInv).mpr
        (LinearMap.mem_ker.mpr (LinearMap.ext fun _ ↦ by simp [fstMulForm]))
    rw [hbot] at hmem
    exact one_ne_zero (congrArg Prod.snd ((Submodule.mem_bot ℚ).mp hmem))
  · intro htop
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ IsInvariantForm.kerSubrepresentation hInv := by
      rw [htop]; trivial
    rw [IsInvariantForm.mem_kerSubrepresentation, LinearMap.mem_ker] at hmem
    have h10 : fstMulForm ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)) = 0 := by rw [hmem]; rfl
    norm_num [fstMulForm] at h10
  · refine ⟨⟨Submodule.Quotient.mk ((1 : ℚ), (0 : ℚ)), 0, ?_⟩⟩
    rw [ne_eq, Submodule.Quotient.mk_eq_zero,
      IsInvariantForm.toSubmodule_kerSubrepresentation, LinearMap.mem_ker]
    intro hmem
    have h10 : fstMulForm ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)) = 0 := by rw [hmem]; rfl
    norm_num [fstMulForm] at h10

/-- Active witness on `ℚ × ℚ` under the nontrivial `ℤˣ`-action `(x, y) ↦ (x, u • y)`:
the anisotropic symmetric invariant form `(x₁, y₁), (x₂, y₂) ↦ x₁ * x₂ + y₁ * y₂`
splits a proper nontrivial subrepresentation and its proper nontrivial orthogonal complement. -/
theorem exists_anisotropic_isInvariantForm_orthogonal_splitting :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)) (B : BilinForm ℚ (ℚ × ℚ))
      (hB : IsInvariantForm ρ B) (S : Subrepresentation ρ),
      (∃ u : ℤˣ, ρ u ≠ LinearMap.id) ∧ B.IsSymm ∧ B.toQuadraticMap.Anisotropic ∧
      S ≠ ⊥ ∧ S ≠ ⊤ ∧
      IsInvariantForm.orthogonalSubrepresentation hB S ≠ ⊥ ∧
      IsInvariantForm.orthogonalSubrepresentation hB S ≠ ⊤ ∧
      IsCompl S (IsInvariantForm.orthogonalSubrepresentation hB S) := by
  have hInv : IsInvariantForm intUnitsPlaneRep dotForm :=
    isInvariantForm_iff.mpr fun u x y ↦ by
      simp only [dotForm, LinearMap.mk₂_apply, intUnitsPlaneRep_apply, intUnits_smul_mul_smul]
  have hSymm : dotForm.IsSymm :=
    ⟨fun x y ↦ by simp only [dotForm, LinearMap.mk₂_apply]; ring⟩
  have hAni : dotForm.toQuadraticMap.Anisotropic := by
    rw [LinearMap.BilinForm.anisotropic_toQuadraticMap_iff]
    intro x hx
    simp only [dotForm, LinearMap.mk₂_apply] at hx
    have hx1 : x.1 * x.1 = 0 :=
      le_antisymm (by linarith [mul_self_nonneg x.2]) (mul_self_nonneg x.1)
    exact Prod.ext (mul_self_eq_zero.mp hx1) (mul_self_eq_zero.mp (by linarith))
  let S : Subrepresentation intUnitsPlaneRep :=
    { toSubmodule := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
      apply_mem_toSubmodule := fun u v hv ↦ by
        rw [LinearMap.mem_ker, LinearMap.snd_apply] at hv ⊢
        simp [intUnitsPlaneRep_apply, hv] }
  refine ⟨intUnitsPlaneRep, dotForm, hInv, S, intUnitsPlaneRep_nontrivial, hSymm, hAni,
    ?_, ?_, ?_, ?_,
    IsInvariantForm.isCompl_orthogonalSubrepresentation_of_anisotropic hInv hSymm.isRefl hAni S⟩
  · intro hbot
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ S := show ((1 : ℚ), (0 : ℚ)).2 = 0 from rfl
    rw [hbot] at hmem
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).mp hmem))
  · intro htop
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ S := by rw [htop]; trivial
    exact one_ne_zero (show ((0 : ℚ), (1 : ℚ)).2 = 0 from hmem)
  · intro hbot
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ IsInvariantForm.orthogonalSubrepresentation hInv S :=
      (IsInvariantForm.mem_orthogonalSubrepresentation hInv).mpr
        fun x (hx : x.2 = 0) ↦ by simp [dotForm, hx]
    rw [hbot] at hmem
    exact one_ne_zero (congrArg Prod.snd ((Submodule.mem_bot ℚ).mp hmem))
  · intro htop
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ IsInvariantForm.orthogonalSubrepresentation hInv S := by
      rw [htop]; trivial
    have h10 : dotForm ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)) = 0 :=
      ((IsInvariantForm.mem_orthogonalSubrepresentation hInv).mp hmem) ((1 : ℚ), (0 : ℚ))
        (show ((1 : ℚ), (0 : ℚ)).2 = 0 from rfl)
    norm_num [dotForm] at h10

end Witnesses

end PaperLib.Representation
