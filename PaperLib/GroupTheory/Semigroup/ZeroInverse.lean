module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Zero-Simple Inverse Semigroups, Brandt–Rees Characterization, and $E^*$-Unitary Structure

This module develops the structure theory of inverse semigroups with an absorbing zero element
under standard Lean axioms, following Howie (1995, Chapters 3 and 5) and Lawson (1998, Chapters 3
and 9):

1. **$0$-simplicity, categoricality at zero, and $0$-primitive idempotents**
   (`Semigroup.IsZeroSimple`, `Semigroup.isZeroSimple_iff_forall_exists_mul_eq`,
   `Semigroup.IsCategoricalAtZero`, `Semigroup.IsZeroPrimitiveIdempotent`):
   two-sided ideal and principal-factor characterizations of $0$-simple inverse semigroups,
   categoricality at zero, $0$-primitivity of nonzero idempotents, and invariance under
   zero-preserving multiplicative equivalences.
2. **$E^*$-unitary and strongly $E^*$-unitary inverse semigroups**
   (`InverseSemigroup.IsEStarUnitary`, `InverseSemigroup.IsZeroHom`,
   `InverseSemigroup.IsIdempotentPure`, `InverseSemigroup.IsStronglyEStarUnitary`,
   `InverseSemigroup.IsStronglyEStarUnitary.isEStarUnitary`,
   `InverseSemigroup.isStronglyEStarUnitary_of_zeroHom`):
   $E^*$-unitarity in terms of the natural partial order and idempotent products, $0$-morphisms
   and idempotent-pure maps into groups with zero $G^0$, preservation of involution on nonzero
   elements, universe-lowering presentation of strongly $E^*$-unitary witnesses via free groups,
   and the implication from strong $E^*$-unitarity to $E^*$-unitarity.
3. **Brandt–Rees characterization and concrete witnesses**
   (`Semigroup.BrandtSemigroup.isZeroSimple`, `Semigroup.BrandtSemigroup.isCategoricalAtZero`,
   `Semigroup.BrandtSemigroup.isZeroPrimitiveIdempotent_idem`,
   `Semigroup.BrandtSemigroup.isStronglyEStarUnitary`,
   `InverseSemigroup.isBrandtChar_iff`,
   `Semigroup.BrandtSemigroup.zero_inverse_witness_brandt_int_fin2`,
   `InverseSemigroup.exists_finite_not_isEStarUnitary`):
   the Brandt–Rees theorem identifying $0$-simple inverse semigroups possessing a $0$-primitive
   idempotent with Brandt semigroups $\mathcal{B}^0(G, I)$, strong $E^*$-unitarity of every Brandt
   semigroup via $G \times F(I)$, a positive witness on
   `BrandtSemigroup (Multiplicative ℤ) (Fin 2)`, and a finite $4$-element Clifford inverse monoid
   with zero separating $E^*$-unitarity from general inverse semigroups with zero.

## Main declarations

- `Semigroup.IsZeroSimple`, `Semigroup.isZeroSimple_def`, `Semigroup.isZeroSimple_iff`,
  `Semigroup.IsZeroSimple.exists_mul_ne_zero`, `Semigroup.IsZeroSimple.twoSidedIdeal_eq`,
  `Semigroup.isZeroSimple_iff_forall_exists_mul_eq`, `MulEquiv.isZeroSimple_iff`.
- `Semigroup.IsCategoricalAtZero`, `Semigroup.isCategoricalAtZero_def`,
  `Semigroup.isCategoricalAtZero_iff`, `Semigroup.IsCategoricalAtZero.mul_mul_ne_zero`,
  `MulEquiv.isCategoricalAtZero_iff`.
- `Semigroup.IsZeroPrimitiveIdempotent`, `Semigroup.isZeroPrimitiveIdempotent_def`,
  `Semigroup.isZeroPrimitiveIdempotent_iff`, `Semigroup.IsZeroPrimitiveIdempotent.map_mulEquiv`.
- `InverseSemigroup.IsEStarUnitary`, `InverseSemigroup.isEStarUnitary_def`,
  `InverseSemigroup.isEStarUnitary_iff`,
  `InverseSemigroup.isEStarUnitary_iff_mul_mem_idempotents`, `MulEquiv.isEStarUnitary_iff`.
- `InverseSemigroup.IsZeroHom`, `InverseSemigroup.isZeroHom_def`, `InverseSemigroup.isZeroHom_iff`,
  `InverseSemigroup.IsZeroHom.map_zero`, `InverseSemigroup.IsZeroHom.eq_zero_of_map_eq_zero`,
  `InverseSemigroup.IsZeroHom.map_mul_of_ne_zero`, `InverseSemigroup.IsZeroHom.map_star_withZero`.
- `InverseSemigroup.IsIdempotentPure`, `InverseSemigroup.isIdempotentPure_def`,
  `InverseSemigroup.isIdempotentPure_iff`,
  `InverseSemigroup.isIdempotentPure_withZero_iff_forall_isIdempotentElem`.
- `InverseSemigroup.IsStronglyEStarUnitary`, `InverseSemigroup.isStronglyEStarUnitary_def`,
  `InverseSemigroup.isStronglyEStarUnitary_iff`, `MulEquiv.isStronglyEStarUnitary_iff`,
  `InverseSemigroup.IsStronglyEStarUnitary.isEStarUnitary`,
  `InverseSemigroup.isStronglyEStarUnitary_of_zeroHom`.
- `Semigroup.BrandtSemigroup.isZeroSimple`, `Semigroup.BrandtSemigroup.isCategoricalAtZero`,
  `Semigroup.BrandtSemigroup.isZeroPrimitiveIdempotent_idem`,
  `Semigroup.BrandtSemigroup.isStronglyEStarUnitary`,
  `Semigroup.BrandtSemigroup.isEStarUnitary`, `InverseSemigroup.isBrandtChar_iff`,
  `Semigroup.BrandtSemigroup.zero_inverse_witness_brandt_int_fin2`,
  `InverseSemigroup.exists_finite_not_isEStarUnitary`.
-/

public section

universe u v

/-! ### 1. Zero-Simple Semigroups, Categoricality at Zero, and Zero-Primitive Idempotents -/

namespace Semigroup

section ZeroSimpleAndCategoricalDefs

/-- A semigroup $S$ with zero $0$ is *$0$-simple* if $S^2 \ne \{0\}$ and $\{0\}$ and $S$ are its
only nonempty two-sided ideals. -/
def IsZeroSimple (S : Type*) [Semigroup S] [Zero S] : Prop :=
  (∃ a b : S, a * b ≠ 0) ∧
    ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I = {0} ∨ I = Set.univ

/-- Definitional unfolding of `Semigroup.IsZeroSimple`. -/
theorem isZeroSimple_def (S : Type*) [Semigroup S] [Zero S] :
    IsZeroSimple S =
      ((∃ a b : S, a * b ≠ 0) ∧
        ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I = {0} ∨ I = Set.univ) := by
  rfl

/-- Characterization of `Semigroup.IsZeroSimple`. -/
theorem isZeroSimple_iff {S : Type*} [Semigroup S] [Zero S] :
    IsZeroSimple S ↔
      (∃ a b : S, a * b ≠ 0) ∧
        ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I = {0} ∨ I = Set.univ := by
  rfl

/-- A $0$-simple semigroup has at least one nonzero product $a b \ne 0$. -/
theorem IsZeroSimple.exists_mul_ne_zero {S : Type*} [Semigroup S] [Zero S]
    (h : IsZeroSimple S) : ∃ a b : S, a * b ≠ 0 := h.1

/-- Every nonempty two-sided ideal of a $0$-simple semigroup equals `{0}` or `Set.univ`. -/
theorem IsZeroSimple.twoSidedIdeal_eq {S : Type*} [Semigroup S] [Zero S]
    (h : IsZeroSimple S) {I : Set S} (hI : IsTwoSidedIdeal I) (hne : I.Nonempty) :
    I = {0} ∨ I = Set.univ := h.2 I hI hne

/-- An inverse semigroup $S$ with absorbing zero $0$ is $0$-simple if and only if $S^2 \ne \{0\}$
and $S x S = S$ for every nonzero $x \in S$. -/
theorem isZeroSimple_iff_forall_exists_mul_eq {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : IsZeroElem (0 : S)) :
    IsZeroSimple S ↔
      (∃ a b : S, a * b ≠ 0) ∧ ∀ ⦃x : S⦄, x ≠ 0 → ∀ y : S, ∃ a b : S, a * x * b = y := by
  refine ⟨fun h ↦ ⟨h.1, fun {x} hx y ↦ ?_⟩, fun ⟨hne, hgen⟩ ↦ ⟨hne, fun I hI hIne ↦ ?_⟩⟩
  · let J : Set S := {z : S | ∃ a b : S, a * x * b = z}
    have hJ_ideal : IsTwoSidedIdeal J :=
      ⟨fun s _ ⟨a, b, hab⟩ ↦ ⟨s * a, b, by rw [← hab]; simp only [mul_assoc]⟩,
        fun _ s ⟨a, b, hab⟩ ↦ ⟨a, b * s, by rw [← hab]; simp only [mul_assoc]⟩⟩
    have hxJ : x ∈ J :=
      ⟨x * star x, star x * x, by
        rw [← mul_assoc, InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]⟩
    rcases h.twoSidedIdeal_eq hJ_ideal ⟨x, hxJ⟩ with hJ0 | hJuniv
    · exfalso
      have hx0 : x ∈ ({0} : Set S) := hJ0 ▸ hxJ
      exact hx (Set.mem_singleton_iff.mp hx0)
    · have hyJ : y ∈ J := hJuniv.symm ▸ Set.mem_univ y
      exact hyJ
  · obtain ⟨w, hw⟩ := hIne
    have h0I : (0 : S) ∈ I := by
      have hmul : 0 * w ∈ I := hI.mul_left 0 hw
      rwa [(h0 w).1] at hmul
    by_cases hex : ∃ x ∈ I, x ≠ 0
    · obtain ⟨x, hxI, hx0⟩ := hex
      refine Or.inr (Set.eq_univ_of_forall fun y ↦ ?_)
      obtain ⟨a, b, rfl⟩ := hgen hx0 y
      exact hI.mul_right (hI.mul_left a hxI) b
    · push Not at hex
      refine Or.inl (Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr (hex z hz)) ?_)
      exact Set.singleton_subset_iff.mpr h0I

/-- A magma $S$ with zero $0$ is *categorical at zero* if $x y z = 0$ implies $x y = 0$ or
$y z = 0$. -/
def IsCategoricalAtZero (S : Type*) [Mul S] [Zero S] : Prop :=
  ∀ ⦃x y z : S⦄, x * y * z = 0 → x * y = 0 ∨ y * z = 0

/-- Definitional unfolding of `Semigroup.IsCategoricalAtZero`. -/
theorem isCategoricalAtZero_def (S : Type*) [Mul S] [Zero S] :
    IsCategoricalAtZero S = ∀ ⦃x y z : S⦄, x * y * z = 0 → x * y = 0 ∨ y * z = 0 := by
  rfl

/-- Characterization of `Semigroup.IsCategoricalAtZero`. -/
theorem isCategoricalAtZero_iff {S : Type*} [Mul S] [Zero S] :
    IsCategoricalAtZero S ↔ ∀ ⦃x y z : S⦄, x * y * z = 0 → x * y = 0 ∨ y * z = 0 := by
  rfl

/-- Contrapositive form of categoricality at zero: if $x y \ne 0$ and $y z \ne 0$, then
$x y z \ne 0$. -/
theorem IsCategoricalAtZero.mul_mul_ne_zero {S : Type*} [Mul S] [Zero S]
    (h : IsCategoricalAtZero S) {x y z : S} (hxy : x * y ≠ 0) (hyz : y * z ≠ 0) :
    x * y * z ≠ 0 :=
  fun hxyz ↦ (h hxyz).elim hxy hyz

/-- An element $e \in S$ is a *$0$-primitive idempotent* if $e^2 = e$, $e \ne 0$, and $0$ and $e$
are the only idempotents $f \in S$ satisfying $e f = f$ and $f e = f$. -/
def IsZeroPrimitiveIdempotent {S : Type*} [Semigroup S] [Zero S] (e : S) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ f : S, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e

/-- Definitional unfolding of `Semigroup.IsZeroPrimitiveIdempotent`. -/
theorem isZeroPrimitiveIdempotent_def {S : Type*} [Semigroup S] [Zero S] (e : S) :
    IsZeroPrimitiveIdempotent e =
      (IsIdempotentElem e ∧ e ≠ 0 ∧
        ∀ f : S, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e) := by
  rfl

/-- Characterization of `Semigroup.IsZeroPrimitiveIdempotent`. -/
theorem isZeroPrimitiveIdempotent_iff {S : Type*} [Semigroup S] [Zero S] {e : S} :
    IsZeroPrimitiveIdempotent e ↔
      IsIdempotentElem e ∧ e ≠ 0 ∧
        ∀ f : S, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e := by
  rfl

/-- A $0$-primitive idempotent is idempotent. -/
theorem IsZeroPrimitiveIdempotent.isIdempotentElem {S : Type*} [Semigroup S] [Zero S] {e : S}
    (he : IsZeroPrimitiveIdempotent e) : IsIdempotentElem e := he.1

/-- A $0$-primitive idempotent is nonzero. -/
theorem IsZeroPrimitiveIdempotent.ne_zero {S : Type*} [Semigroup S] [Zero S] {e : S}
    (he : IsZeroPrimitiveIdempotent e) : e ≠ 0 := he.2.1

/-- Any idempotent below a $0$-primitive idempotent $e$ equals $0$ or $e$. -/
theorem IsZeroPrimitiveIdempotent.eq_zero_or_eq {S : Type*} [Semigroup S] [Zero S] {e : S}
    (he : IsZeroPrimitiveIdempotent e) {f : S} (hf : IsIdempotentElem f)
    (hef : e * f = f) (hfe : f * e = f) : f = 0 ∨ f = e := he.2.2 f hf hef hfe

/-- Zero-preserving multiplicative equivalences preserve $0$-primitive idempotents. -/
theorem IsZeroPrimitiveIdempotent.map_mulEquiv {S T : Type*} [Semigroup S] [Zero S]
    [Semigroup T] [Zero T] {e : S} (he : IsZeroPrimitiveIdempotent e) (φ : S ≃* T)
    (h0 : φ 0 = 0) : IsZeroPrimitiveIdempotent (φ e) := by
  refine ⟨?_, fun hφe ↦ he.2.1 (φ.injective (hφe.trans h0.symm)), fun f hf hef hfe ↦ ?_⟩
  · change φ e * φ e = φ e
    rw [← map_mul, he.1.eq]
  · have hsf : IsIdempotentElem (φ.symm f) := by
      change φ.symm f * φ.symm f = φ.symm f
      rw [← map_mul, hf.eq]
    have hsef : e * φ.symm f = φ.symm f := by
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, hef]
    have hsfe : φ.symm f * e = φ.symm f := by
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, hfe]
    rcases he.2.2 (φ.symm f) hsf hsef hsfe with hzero | heq
    · exact Or.inl (φ.symm.injective (hzero.trans (φ.symm_apply_eq.mpr h0.symm).symm))
    · exact Or.inr (φ.symm_apply_eq.mp heq)

/-- In any `SemigroupWithZero`, `0` satisfies `Semigroup.IsZeroElem`. -/
theorem isZeroElem_zero (S : Type*) [SemigroupWithZero S] : IsZeroElem (0 : S) :=
  fun x ↦ ⟨zero_mul x, mul_zero x⟩

end ZeroSimpleAndCategoricalDefs

end Semigroup

namespace MulEquiv

section ZeroInvariance

/-- A multiplicative equivalence between semigroups with absorbing zeros preserves `0`. -/
theorem map_zero_of_isZeroElem {S T : Type*} [Semigroup S] [Zero S] [Semigroup T] [Zero T]
    (h0S : Semigroup.IsZeroElem (0 : S)) (h0T : Semigroup.IsZeroElem (0 : T)) (e : S ≃* T) :
    e 0 = 0 := by
  have he0 : Semigroup.IsZeroElem (e 0) := fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨by rw [← map_mul, (h0S x).1], by rw [← map_mul, (h0S x).2]⟩
  exact Semigroup.IsZeroElem.unique he0 h0T

private lemma isZeroSimple_of_mulEquiv {S T : Type*} [Semigroup S] [Zero S] [Semigroup T] [Zero T]
    (e : S ≃* T) (h0 : e 0 = 0) (hS : Semigroup.IsZeroSimple S) : Semigroup.IsZeroSimple T := by
  have h0' : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  refine ⟨?_, fun J hJ hJne ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := hS.1
    refine ⟨e a, e b, fun h ↦ hab (e.injective ?_)⟩
    rw [map_mul, h, h0]
  · have hI : Semigroup.IsTwoSidedIdeal (e ⁻¹' J) := hJ.preimage e.toMulHom
    obtain ⟨y, hy⟩ := hJne
    have hIne : (e ⁻¹' J).Nonempty := ⟨e.symm y, by simpa only [Set.mem_preimage,
      MulEquiv.apply_symm_apply] using hy⟩
    rcases hS.2 (e ⁻¹' J) hI hIne with hI0 | hIuniv
    · refine Or.inl (Set.ext fun z ↦ ?_)
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hz
        have hsz : e.symm z ∈ e ⁻¹' J := by
          simpa only [Set.mem_preimage, MulEquiv.apply_symm_apply] using hz
        rw [hI0, Set.mem_singleton_iff] at hsz
        exact e.symm.injective (hsz.trans h0'.symm)
      · rintro rfl
        have h0J : e 0 ∈ J := Set.mem_preimage.mp (hI0.symm ▸ Set.mem_singleton (0 : S))
        rwa [h0] at h0J
    · refine Or.inr (Set.eq_univ_of_forall fun z ↦ ?_)
      have hsz : e.symm z ∈ e ⁻¹' J := hIuniv.symm ▸ Set.mem_univ _
      simpa only [Set.mem_preimage, MulEquiv.apply_symm_apply] using hsz

/-- Zero-preserving multiplicative equivalences preserve and reflect `Semigroup.IsZeroSimple`. -/
theorem isZeroSimple_iff {S T : Type*} [Semigroup S] [Zero S] [Semigroup T] [Zero T]
    (e : S ≃* T) (h0 : e 0 = 0) :
    Semigroup.IsZeroSimple S ↔ Semigroup.IsZeroSimple T :=
  ⟨isZeroSimple_of_mulEquiv e h0,
    isZeroSimple_of_mulEquiv e.symm (e.symm_apply_eq.mpr h0.symm)⟩

private lemma isCategoricalAtZero_of_mulEquiv {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T]
    (e : S ≃* T) (h0 : e 0 = 0) (hS : Semigroup.IsCategoricalAtZero S) :
    Semigroup.IsCategoricalAtZero T := by
  have h0' : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  intro x y z hxyz
  have hs : e.symm x * e.symm y * e.symm z = 0 := by
    rw [← map_mul, ← map_mul, hxyz, h0']
  rcases hS hs with hxy | hyz
  · left
    apply e.symm.injective
    rw [map_mul, hxy, h0']
  · right
    apply e.symm.injective
    rw [map_mul, hyz, h0']

/-- Zero-preserving multiplicative equivalences preserve and reflect
`Semigroup.IsCategoricalAtZero`. -/
theorem isCategoricalAtZero_iff {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T]
    (e : S ≃* T) (h0 : e 0 = 0) :
    Semigroup.IsCategoricalAtZero S ↔ Semigroup.IsCategoricalAtZero T :=
  ⟨isCategoricalAtZero_of_mulEquiv e h0,
    isCategoricalAtZero_of_mulEquiv e.symm (e.symm_apply_eq.mpr h0.symm)⟩

/-- Zero-preserving multiplicative equivalences preserve and reflect
`Semigroup.IsZeroPrimitiveIdempotent`. -/
theorem isZeroPrimitiveIdempotent_iff {S T : Type*} [Semigroup S] [Zero S] [Semigroup T] [Zero T]
    (φ : S ≃* T) (h0 : φ 0 = 0) {e : S} :
    Semigroup.IsZeroPrimitiveIdempotent (φ e) ↔ Semigroup.IsZeroPrimitiveIdempotent e :=
  ⟨fun h ↦ by
    simpa only [MulEquiv.symm_apply_apply] using
      h.map_mulEquiv φ.symm (φ.symm_apply_eq.mpr h0.symm),
    fun h ↦ h.map_mulEquiv φ h0⟩

end ZeroInvariance

end MulEquiv

/-! ### 2. $E^*$-Unitary and Strongly $E^*$-Unitary Inverse Semigroups -/

namespace InverseSemigroup

section EStarUnitaryAndZeroHom

/-- An inverse semigroup $S$ with zero $0$ is *$E^*$-unitary* if $e \in E(S) \setminus \{0\}$ and
$e \le x$ in the natural partial order imply $x \in E(S)$. -/
def IsEStarUnitary (S : Type*) [InverseSemigroup S] [Zero S] : Prop :=
  ∀ ⦃e x : S⦄, e ∈ idempotents S → e ≠ 0 → NaturalLE e x → x ∈ idempotents S

/-- Definitional unfolding of `InverseSemigroup.IsEStarUnitary`. -/
theorem isEStarUnitary_def (S : Type*) [InverseSemigroup S] [Zero S] :
    IsEStarUnitary S =
      ∀ ⦃e x : S⦄, e ∈ idempotents S → e ≠ 0 → NaturalLE e x → x ∈ idempotents S := by
  rfl

/-- Characterization of `InverseSemigroup.IsEStarUnitary`. -/
theorem isEStarUnitary_iff {S : Type*} [InverseSemigroup S] [Zero S] :
    IsEStarUnitary S ↔
      ∀ ⦃e x : S⦄, e ∈ idempotents S → e ≠ 0 → NaturalLE e x → x ∈ idempotents S := by
  rfl

/-- An inverse semigroup $S$ with zero is $E^*$-unitary if and only if $e \in E(S)$ and
$e x \in E(S) \setminus \{0\}$ imply $x \in E(S)$. -/
theorem isEStarUnitary_iff_mul_mem_idempotents {S : Type*} [InverseSemigroup S] [Zero S] :
    IsEStarUnitary S ↔
      ∀ ⦃e x : S⦄, e ∈ idempotents S → e * x ∈ idempotents S → e * x ≠ 0 → x ∈ idempotents S := by
  refine ⟨fun h {e x} he hex hne ↦ ?_, fun h {e x} he hne hle ↦ ?_⟩
  · exact h hex hne (naturalLE_iff.mpr ((exists_idempotent_mul_iff (e * x) x).mp ⟨e, he, rfl⟩))
  · obtain ⟨f, hf, rfl⟩ := (exists_idempotent_mul_iff e x).mpr (naturalLE_iff.mp hle)
    exact h hf he hne

/-- A map $\varphi : S \to T$ between magmas with zero is a *$0$-morphism* if $\varphi(0) = 0$,
$\varphi^{-1}(0) = \{0\}$, and $\varphi(x y) = \varphi(x) \varphi(y)$ whenever $x y \ne 0$. -/
def IsZeroHom {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T] (φ : S → T) : Prop :=
  φ 0 = 0 ∧ (∀ x : S, φ x = 0 → x = 0) ∧ ∀ ⦃x y : S⦄, x * y ≠ 0 → φ (x * y) = φ x * φ y

/-- Definitional unfolding of `InverseSemigroup.IsZeroHom`. -/
theorem isZeroHom_def {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T] (φ : S → T) :
    IsZeroHom φ =
      (φ 0 = 0 ∧ (∀ x : S, φ x = 0 → x = 0) ∧
        ∀ ⦃x y : S⦄, x * y ≠ 0 → φ (x * y) = φ x * φ y) := by
  rfl

/-- Characterization of `InverseSemigroup.IsZeroHom`. -/
theorem isZeroHom_iff {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T] {φ : S → T} :
    IsZeroHom φ ↔
      φ 0 = 0 ∧ (∀ x : S, φ x = 0 → x = 0) ∧ ∀ ⦃x y : S⦄, x * y ≠ 0 → φ (x * y) = φ x * φ y := by
  rfl

/-- A $0$-morphism maps `0` to `0`. -/
theorem IsZeroHom.map_zero {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T] {φ : S → T}
    (hφ : IsZeroHom φ) : φ 0 = 0 := hφ.1

/-- A $0$-morphism has trivial zero-fiber: $\varphi(x) = 0 \implies x = 0$. -/
theorem IsZeroHom.eq_zero_of_map_eq_zero {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T]
    {φ : S → T} (hφ : IsZeroHom φ) {x : S} (hx : φ x = 0) : x = 0 := hφ.2.1 x hx

/-- A $0$-morphism is nonzero on nonzero elements. -/
theorem IsZeroHom.map_ne_zero {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T]
    {φ : S → T} (hφ : IsZeroHom φ) {x : S} (hx : x ≠ 0) : φ x ≠ 0 :=
  fun h ↦ hx (hφ.eq_zero_of_map_eq_zero h)

/-- A $0$-morphism preserves multiplication on products with $x y \ne 0$. -/
theorem IsZeroHom.map_mul_of_ne_zero {S T : Type*} [Mul S] [Zero S] [Mul T] [Zero T]
    {φ : S → T} (hφ : IsZeroHom φ) {x y : S} (hxy : x * y ≠ 0) :
    φ (x * y) = φ x * φ y := hφ.2.2 hxy

private lemma star_zero_of_isZeroElem {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) : star (0 : S) = 0 := by
  have h1 := star_mul_self_mul_star (0 : S)
  rwa [(h0 (star 0)).2, (h0 (star 0)).1, eq_comm] at h1

private lemma mul_star_self_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) {x : S} (hx : x ≠ 0) : x * star x ≠ 0 :=
  fun h ↦ hx (by
    have h1 := InverseSemigroup.mul_star_mul_self x
    rwa [h, (h0 x).1, eq_comm] at h1)

private lemma star_mul_self_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) {x : S} (hx : x ≠ 0) : star x * x ≠ 0 :=
  fun h ↦ hx (by
    have h1 := InverseSemigroup.mul_star_mul_self x
    rwa [mul_assoc, h, (h0 x).2, eq_comm] at h1)

private lemma withZero_eq_one_of_mul_self {G : Type*} [Group G] {u : WithZero G}
    (hu0 : u ≠ 0) (hu : u * u = u) : u = 1 := by
  calc u = u * (u * u⁻¹) := by rw [mul_inv_cancel₀ hu0, mul_one]
    _ = (u * u) * u⁻¹ := by rw [mul_assoc]
    _ = u * u⁻¹ := by rw [hu]
    _ = 1 := mul_inv_cancel₀ hu0

/-- Any $0$-morphism $\varphi : S \to G^0$ into a group with zero sends nonzero idempotents of
$S$ to $1 \in G^0$. -/
theorem IsZeroHom.map_eq_one_of_mem_idempotents {S G : Type*} [Semigroup S] [Zero S] [Group G]
    {φ : S → WithZero G} (hφ : IsZeroHom φ) {e : S} (he : e ∈ idempotents S) (hne : e ≠ 0) :
    φ e = 1 := by
  have hee : e * e = e := mem_idempotents_iff.mp he
  have hne_mul : e * e ≠ 0 := hee.symm ▸ hne
  have hmul : φ e * φ e = φ e := by
    rw [← hφ.map_mul_of_ne_zero hne_mul, hee]
  exact withZero_eq_one_of_mul_self (hφ.map_ne_zero hne) hmul

/-- On nonzero elements of an inverse semigroup with absorbing zero, a $0$-morphism
$\varphi : S \to G^0$ satisfies $\varphi(x^*) = \varphi(x)^{-1}$. -/
theorem IsZeroHom.map_star_withZero {S G : Type*} [InverseSemigroup S] [Zero S] [Group G]
    (h0 : Semigroup.IsZeroElem (0 : S)) {φ : S → WithZero G} (hφ : IsZeroHom φ)
    {x : S} (hx : x ≠ 0) : φ (star x) = (φ x)⁻¹ := by
  have hxx_ne : x * star x ≠ 0 := mul_star_self_ne_zero h0 hx
  have hxx_one : φ (x * star x) = 1 :=
    hφ.map_eq_one_of_mem_idempotents (mul_star_self_mem_idempotents x) hxx_ne
  have hprod : φ x * φ (star x) = 1 := by
    rw [← hφ.map_mul_of_ne_zero hxx_ne, hxx_one]
  exact (inv_eq_of_mul_eq_one_right hprod).symm

/-- On any inverse semigroup with absorbing zero, a $0$-morphism $\varphi : S \to G^0$ satisfies
$\varphi(x^*) = \varphi(x)^{-1}$ for all $x \in S$. -/
theorem IsZeroHom.map_star_withZero_eq_inv {S G : Type*} [InverseSemigroup S] [Zero S] [Group G]
    (h0 : Semigroup.IsZeroElem (0 : S)) {φ : S → WithZero G} (hφ : IsZeroHom φ) (x : S) :
    φ (star x) = (φ x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [star_zero_of_isZeroElem h0, hφ.map_zero, WithZero.inv_zero]
  · exact hφ.map_star_withZero h0 hx

/-- A map $\varphi : S \to T$ into a pointed magma $T$ is *idempotent-pure* if every element
mapped to $1 \in T$ is idempotent in $S$. -/
def IsIdempotentPure {S T : Type*} [Semigroup S] [One T] (φ : S → T) : Prop :=
  ∀ ⦃x : S⦄, φ x = 1 → IsIdempotentElem x

/-- Definitional unfolding of `InverseSemigroup.IsIdempotentPure`. -/
theorem isIdempotentPure_def {S T : Type*} [Semigroup S] [One T] (φ : S → T) :
    IsIdempotentPure φ = ∀ ⦃x : S⦄, φ x = 1 → IsIdempotentElem x := by
  rfl

/-- Characterization of `InverseSemigroup.IsIdempotentPure`. -/
theorem isIdempotentPure_iff {S T : Type*} [Semigroup S] [One T] {φ : S → T} :
    IsIdempotentPure φ ↔ ∀ ⦃x : S⦄, φ x = 1 → IsIdempotentElem x := by
  rfl

/-- For a map $\varphi : S \to G^0$ with trivial zero-fiber on a semigroup with absorbing zero,
idempotent-purity is equivalent to reflecting all idempotents of $G^0$. -/
theorem isIdempotentPure_withZero_iff_forall_isIdempotentElem {S G : Type*}
    [Semigroup S] [Zero S] [Group G] (h0 : Semigroup.IsZeroElem (0 : S))
    {φ : S → WithZero G} (hker : ∀ x : S, φ x = 0 → x = 0) :
    IsIdempotentPure φ ↔ ∀ x : S, IsIdempotentElem (φ x) → IsIdempotentElem x := by
  refine ⟨fun hpure x hx ↦ ?_, fun hall x hx ↦ hall x (hx.symm ▸ IsIdempotentElem.one)⟩
  cases hφx : φ x with
  | zero =>
    rw [hker x hφx]
    exact (h0 0).1
  | coe g =>
    rw [hφx] at hx
    have hgg : (g : WithZero G) * (g : WithZero G) = (g : WithZero G) := hx.eq
    have hg1 : g = 1 :=
      mul_left_cancel ((WithZero.coe_inj.mp ((WithZero.coe_mul g g).symm.trans hgg)).trans
        (mul_one g).symm)
    subst hg1
    exact hpure hφx

/-- A $0$-morphism $\varphi : S \to G^0$ is idempotent-pure if and only if preimages of
idempotents in $G^0$ are idempotent in $S$. -/
theorem IsZeroHom.isIdempotentPure_iff_forall_isIdempotentElem {S G : Type*}
    [Semigroup S] [Zero S] [Group G] (h0 : Semigroup.IsZeroElem (0 : S))
    {φ : S → WithZero G} (hφ : IsZeroHom φ) :
    IsIdempotentPure φ ↔ ∀ x : S, IsIdempotentElem (φ x) → IsIdempotentElem x :=
  InverseSemigroup.isIdempotentPure_withZero_iff_forall_isIdempotentElem h0 hφ.2.1

/-- An inverse semigroup $S$ with zero $0$ is *strongly $E^*$-unitary* if there exists a group $G$
and an idempotent-pure $0$-morphism $\varphi : S \to G^0$. -/
def IsStronglyEStarUnitary (S : Type u) [InverseSemigroup S] [Zero S] : Prop :=
  ∃ (G : Type u) (_ : Group G) (φ : S → WithZero G), IsZeroHom φ ∧ IsIdempotentPure φ

/-- Definitional unfolding of `InverseSemigroup.IsStronglyEStarUnitary`. -/
theorem isStronglyEStarUnitary_def (S : Type u) [InverseSemigroup S] [Zero S] :
    IsStronglyEStarUnitary S =
      ∃ (G : Type u) (_ : Group G) (φ : S → WithZero G),
        IsZeroHom φ ∧ IsIdempotentPure φ := by
  rfl

/-- Characterization of `InverseSemigroup.IsStronglyEStarUnitary`. -/
theorem isStronglyEStarUnitary_iff {S : Type u} [InverseSemigroup S] [Zero S] :
    IsStronglyEStarUnitary S ↔
      ∃ (G : Type u) (_ : Group G) (φ : S → WithZero G),
        IsZeroHom φ ∧ IsIdempotentPure φ := by
  rfl

/-- Every strongly $E^*$-unitary inverse semigroup with absorbing zero is $E^*$-unitary. -/
theorem IsStronglyEStarUnitary.isEStarUnitary {S : Type u} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) (h : IsStronglyEStarUnitary S) : IsEStarUnitary S := by
  obtain ⟨G, hG, φ, hφ_hom, hφ_pure⟩ := h
  intro e x he hne hle
  obtain ⟨f, hf, rfl⟩ := (exists_idempotent_mul_iff e x).mpr (naturalLE_iff.mp hle)
  have hφfx : φ (f * x) = 1 := hφ_hom.map_eq_one_of_mem_idempotents he hne
  have hmul : φ f * φ x = 1 := (hφ_hom.map_mul_of_ne_zero hne).symm.trans hφfx
  have hf_ne : f ≠ 0 := fun hf0 ↦ hne (by rw [hf0, (h0 x).1])
  have hφf : φ f = 1 := hφ_hom.map_eq_one_of_mem_idempotents hf hf_ne
  rw [hφf, one_mul] at hmul
  exact mem_idempotents_iff_isIdempotentElem.mpr (hφ_pure hmul)

private def zeroHomRels (S : Type*) [Mul S] [Zero S] : Set (FreeGroup S) :=
  {w : FreeGroup S |
    ∃ x y : S, x * y ≠ 0 ∧ w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹}

/-- Universe-lowering criterion for strong $E^*$-unitarity: any idempotent-pure $0$-morphism
$\varphi : S \to G^0$ into a group $G$ in an arbitrary universe yields a witness in the universe
of $S$ via the universal group presentation on $S \setminus \{0\}$. -/
theorem isStronglyEStarUnitary_of_zeroHom {S : Type u} {G : Type v}
    [InverseSemigroup S] [Zero S] [Group G] (h0 : Semigroup.IsZeroElem (0 : S))
    (φ : S → WithZero G) (hφ_hom : IsZeroHom φ) (hφ_pure : IsIdempotentPure φ) :
    IsStronglyEStarUnitary S := by
  classical
  let H := PresentedGroup (zeroHomRels S)
  let ψ : S → WithZero H := fun s ↦
    if s = 0 then 0 else ((PresentedGroup.of (rels := zeroHomRels S) s : H) : WithZero H)
  refine ⟨H, inferInstance, ψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [ψ, ↓reduceIte]
  · intro x hx
    by_contra hx0
    simp only [ψ, hx0, ↓reduceIte, WithZero.coe_ne_zero] at hx
  · intro x y hxy
    have hx0 : x ≠ 0 := fun hx ↦ hxy (by rw [hx, (h0 y).1])
    have hy0 : y ≠ 0 := fun hy ↦ hxy (by rw [hy, (h0 x).2])
    simp only [ψ, hxy, hx0, hy0, ↓reduceIte, ← WithZero.coe_mul, WithZero.coe_inj]
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := zeroHomRels S)
      ⟨x, y, hxy, rfl⟩).symm
  · intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [ψ, ↓reduceIte, zero_ne_one] at hx
    simp only [ψ, hx0, ↓reduceIte] at hx
    have hofx : PresentedGroup.of (rels := zeroHomRels S) x = 1 :=
      WithZero.coe_inj.mp hx
    let f : S → G := fun s ↦
      if hs : s = 0 then 1 else WithZero.unzero (hφ_hom.map_ne_zero hs)
    have hf_coe : ∀ {s : S} (hs : s ≠ 0), (f s : WithZero G) = φ s := fun {s} hs ↦ by
      simp only [f, hs, ↓reduceDIte, WithZero.coe_unzero]
    have hrels : ∀ r ∈ zeroHomRels S, FreeGroup.lift f r = 1 := by
      rintro r ⟨a, b, hab, rfl⟩
      have ha0 : a ≠ 0 := fun ha ↦ hab (by rw [ha, (h0 b).1])
      have hb0 : b ≠ 0 := fun hb ↦ hab (by rw [hb, (h0 a).2])
      rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      have hfab : f a * f b = f (a * b) := by
        apply WithZero.coe_inj.mp
        rw [WithZero.coe_mul, hf_coe ha0, hf_coe hb0, hf_coe hab, hφ_hom.map_mul_of_ne_zero hab]
      rw [hfab, mul_inv_cancel]
    let π : H →* G := PresentedGroup.toGroup hrels
    have hfx1 : f x = 1 := by
      have h1 : π (PresentedGroup.of (rels := zeroHomRels S) x) = 1 := by rw [hofx, map_one]
      rwa [show π = PresentedGroup.toGroup hrels from rfl, PresentedGroup.toGroup.of] at h1
    have hφx1 : φ x = 1 := by
      rw [← hf_coe hx0, hfx1, WithZero.coe_one]
    exact hφ_pure hφx1

end EStarUnitaryAndZeroHom

end InverseSemigroup

namespace MulEquiv

section EStarInvariance

private lemma isEStarUnitary_of_mulEquiv {S T : Type*} [InverseSemigroup S] [Zero S]
    [InverseSemigroup T] [Zero T] (e : S ≃* T) (h0 : e 0 = 0)
    (hS : InverseSemigroup.IsEStarUnitary S) : InverseSemigroup.IsEStarUnitary T := by
  have h0' : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  intro f y hf hne hle
  have hsf : e.symm f ∈ InverseSemigroup.idempotents S := by
    rw [InverseSemigroup.mem_idempotents_iff, ← map_mul, InverseSemigroup.mem_idempotents_iff.mp hf]
  have hsne : e.symm f ≠ 0 := fun h ↦ hne (e.symm.injective (h.trans h0'.symm))
  have hsle : InverseSemigroup.NaturalLE (e.symm f) (e.symm y) := by
    have hle' := InverseSemigroup.naturalLE_iff.mp hle
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents hf] at hle'
    rw [InverseSemigroup.naturalLE_iff, InverseSemigroup.star_eq_self_of_mem_idempotents hsf]
    simpa only [map_mul] using congrArg e.symm hle'
  have hsy := hS hsf hsne hsle
  rw [InverseSemigroup.mem_idempotents_iff] at hsy ⊢
  simpa only [← map_mul, MulEquiv.apply_symm_apply] using congrArg e hsy

/-- Zero-preserving multiplicative equivalences preserve and reflect
`InverseSemigroup.IsEStarUnitary`. -/
theorem isEStarUnitary_iff {S T : Type*} [InverseSemigroup S] [Zero S]
    [InverseSemigroup T] [Zero T] (e : S ≃* T) (h0 : e 0 = 0) :
    InverseSemigroup.IsEStarUnitary S ↔ InverseSemigroup.IsEStarUnitary T :=
  ⟨isEStarUnitary_of_mulEquiv e h0,
    isEStarUnitary_of_mulEquiv e.symm (e.symm_apply_eq.mpr h0.symm)⟩

private lemma isStronglyEStarUnitary_of_mulEquiv {S T : Type u} [InverseSemigroup S] [Zero S]
    [InverseSemigroup T] [Zero T] (e : S ≃* T) (h0 : e 0 = 0)
    (hT : InverseSemigroup.IsStronglyEStarUnitary T) :
    InverseSemigroup.IsStronglyEStarUnitary S := by
  obtain ⟨G, hG, φ, hφ_hom, hφ_pure⟩ := hT
  refine ⟨G, hG, φ ∘ e, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Function.comp_apply, h0, hφ_hom.map_zero]
  · intro x hx
    have hex0 : e x = 0 := hφ_hom.eq_zero_of_map_eq_zero hx
    exact e.injective (hex0.trans h0.symm)
  · intro x y hxy
    have hexy : e x * e y ≠ 0 := by
      rw [← map_mul]
      exact fun h ↦ hxy (e.injective (h.trans h0.symm))
    simp only [Function.comp_apply, map_mul, hφ_hom.map_mul_of_ne_zero hexy]
  · intro x hx
    have hex : IsIdempotentElem (e x) := hφ_pure hx
    change x * x = x
    apply e.injective
    rw [map_mul, hex.eq]

/-- Zero-preserving multiplicative equivalences preserve and reflect
`InverseSemigroup.IsStronglyEStarUnitary`. -/
theorem isStronglyEStarUnitary_iff {S T : Type u} [InverseSemigroup S] [Zero S]
    [InverseSemigroup T] [Zero T] (e : S ≃* T) (h0 : e 0 = 0) :
    InverseSemigroup.IsStronglyEStarUnitary S ↔ InverseSemigroup.IsStronglyEStarUnitary T :=
  ⟨isStronglyEStarUnitary_of_mulEquiv e.symm (e.symm_apply_eq.mpr h0.symm),
    isStronglyEStarUnitary_of_mulEquiv e h0⟩

end EStarInvariance

end MulEquiv

/-! ### 3. Brandt–Rees Characterization and Concrete Witnesses -/

namespace Semigroup

namespace BrandtSemigroup

section BrandtProperties

variable {G I : Type*} [Group G]

/-- Every Brandt semigroup $\mathcal{B}^0(G, I)$ over a nonempty index set $I$ is $0$-simple. -/
theorem isZeroSimple [Nonempty I] : IsZeroSimple (BrandtSemigroup G I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⟨idem i, idem i, ?_⟩, fun K hK hKne ↦ ?_⟩
  · rw [idem_mul_idem_same]
    exact idem_ne_zero i
  · exact twoSidedIdeal_eq_singleton_zero_or_univ hKne (fun a ha s ↦ hK.1 s a ha)
      (fun a ha s ↦ hK.2 a s ha)

/-- Every Brandt semigroup $\mathcal{B}^0(G, I)$ is categorical at zero. -/
theorem isCategoricalAtZero : IsCategoricalAtZero (BrandtSemigroup G I) := by
  intro x y z hxyz
  by_contra! h
  exact mul_mul_ne_zero h.1 h.2 hxyz

/-- Every diagonal idempotent $e_i = (i, 1_G, i)$ in $\mathcal{B}^0(G, I)$ is $0$-primitive. -/
theorem isZeroPrimitiveIdempotent_idem (i : I) :
    IsZeroPrimitiveIdempotent (idem (G := G) i) :=
  ⟨isIdempotentElem_idem i, idem_ne_zero i, fun _ hf _ hfe ↦ isZeroPrimitive_idem i hf hfe⟩

/-- Every Brandt semigroup $\mathcal{B}^0(G, I)$ is strongly $E^*$-unitary, witnessed by the
$0$-morphism $(i, g, j) \mapsto (g, x_i x_j^{-1}) \in G \times F(I)$. -/
theorem isStronglyEStarUnitary :
    InverseSemigroup.IsStronglyEStarUnitary (BrandtSemigroup G I) := by
  let φ : BrandtSemigroup G I → WithZero (G × FreeGroup I) := fun
    | .zero => 0
    | .mk i g j => ((g, FreeGroup.of i * (FreeGroup.of j)⁻¹) : G × FreeGroup I)
  refine ⟨G × FreeGroup I, inferInstance, φ, ⟨rfl, ?_, ?_⟩, ?_⟩
  · intro x hx
    cases x with
    | zero => rfl
    | mk i g j => exact False.elim (WithZero.coe_ne_zero hx)
  · intro x y hxy
    cases x with
    | zero => exact False.elim (hxy (zero_mul y))
    | mk i g j =>
      cases y with
      | zero => exact False.elim (hxy (mul_zero _))
      | mk k h l =>
        have hjk : j = k := mk_mul_mk_ne_zero_iff.mp hxy
        subst hjk
        simp only [φ, mk_mul_mk_same, ← WithZero.coe_mul, Prod.mk_mul_mk,
          mul_assoc, inv_mul_cancel_left]
  · intro x hx
    cases x with
    | zero => exact False.elim (zero_ne_one hx)
    | mk i g j =>
      have hpair : (g, FreeGroup.of i * (FreeGroup.of j)⁻¹) = (1, 1) :=
        WithZero.coe_inj.mp hx
      rcases Prod.mk.injEq _ _ _ _ |>.mp hpair with ⟨rfl, hij⟩
      have hij_eq : i = j := FreeGroup.of_injective (mul_eq_one_iff_eq_inv.mp hij |>.trans
        (inv_inv (FreeGroup.of j)))
      subst hij_eq
      exact isIdempotentElem_idem i

/-- Every Brandt semigroup $\mathcal{B}^0(G, I)$ is $E^*$-unitary. -/
theorem isEStarUnitary : InverseSemigroup.IsEStarUnitary (BrandtSemigroup G I) :=
  isStronglyEStarUnitary.isEStarUnitary (isZeroElem_zero (BrandtSemigroup G I))

end BrandtProperties

end BrandtSemigroup

end Semigroup

namespace InverseSemigroup

section BrandtReesCharacterization

private lemma exists_conn_of_isIdempotentElem {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) (hSimple : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    {f : S} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    ∃ x : S, star x * x = e₀ ∧ x * star x = f := by
  obtain ⟨a, b, hab⟩ :=
    (Semigroup.isZeroSimple_iff_forall_exists_mul_eq h0).mp hSimple |>.2 he₀.ne_zero f
  let x : S := f * a * e₀
  have hfx : f * x = x := by
    calc f * (f * a * e₀) = (f * f) * a * e₀ := by simp only [mul_assoc]
      _ = f * a * e₀ := by rw [hf.eq]
  have hxe : x * e₀ = x := by
    calc f * a * e₀ * e₀ = f * a * (e₀ * e₀) := by simp only [mul_assoc]
      _ = f * a * e₀ := by rw [he₀.isIdempotentElem.eq]
  have hxb : x * b = f := by
    calc f * a * e₀ * b = f * (a * e₀ * b) := by simp only [mul_assoc]
      _ = f * f := by rw [hab]
      _ = f := hf.eq
  have hx0 : x ≠ 0 := fun h ↦ hf0 (by rw [← hxb, h, (h0 b).1])
  have hsx_idem : IsIdempotentElem (star x * x) :=
    mem_idempotents_iff_isIdempotentElem.mp (star_mul_self_mem_idempotents x)
  have hsx_ne : star x * x ≠ 0 := star_mul_self_ne_zero h0 hx0
  have hsx_right : (star x * x) * e₀ = star x * x := by rw [mul_assoc, hxe]
  have hsx_left : e₀ * (star x * x) = star x * x := by
    rw [InverseSemigroup.comm_of_idempotent he₀.isIdempotentElem hsx_idem, hsx_right]
  have hsx_eq : star x * x = e₀ :=
    (he₀.eq_zero_or_eq hsx_idem hsx_left hsx_right).resolve_left hsx_ne
  have hxx_idem : IsIdempotentElem (x * star x) :=
    mem_idempotents_iff_isIdempotentElem.mp (mul_star_self_mem_idempotents x)
  have hf_left : f * (x * star x) = x * star x := by rw [← mul_assoc, hfx]
  have hf_right : (x * star x) * f = f := by
    calc (x * star x) * f = (x * star x) * (x * b) := by rw [hxb]
      _ = (x * star x * x) * b := by simp only [mul_assoc]
      _ = x * b := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = f := hxb
  have hxx_eq : x * star x = f := by
    calc x * star x = f * (x * star x) := hf_left.symm
      _ = (x * star x) * f := InverseSemigroup.comm_of_idempotent hf hxx_idem
      _ = f := hf_right
  exact ⟨x, hsx_eq, hxx_eq⟩

private lemma isZeroPrimitiveIdempotent_of_ne_zero {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) (hSimple : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    {f : S} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    Semigroup.IsZeroPrimitiveIdempotent f := by
  obtain ⟨x, hx_left, hx_right⟩ := exists_conn_of_isIdempotentElem h0 hSimple he₀ hf hf0
  refine ⟨hf, hf0, fun g hg hfg hgf ↦ ?_⟩
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  · refine Or.inr ?_
    let h : S := star x * g * x
    have hh_idem : IsIdempotentElem h :=
      mem_idempotents_iff_isIdempotentElem.mp
        (conj_mem_idempotents x (mem_idempotents_iff_isIdempotentElem.mpr hg))
    have hh_right : h * e₀ = h := by
      calc (star x * g * x) * e₀ = star x * g * (x * e₀) := by simp only [mul_assoc]
        _ = star x * g * (x * (star x * x)) := by rw [hx_left]
        _ = star x * g * (x * star x * x) := by simp only [mul_assoc]
        _ = star x * g * x := by rw [InverseSemigroup.mul_star_mul_self x]
    have hh_left : e₀ * h = h := by
      rw [InverseSemigroup.comm_of_idempotent he₀.isIdempotentElem hh_idem, hh_right]
    have hxhx : x * h * star x = g := by
      calc x * (star x * g * x) * star x = (x * star x) * g * (x * star x) := by
            simp only [mul_assoc]
        _ = f * g * f := by rw [hx_right]
        _ = g * f := by rw [hfg]
        _ = g := hgf
    have hh0 : h ≠ 0 := fun h_eq ↦ hg0 (by rw [← hxhx, h_eq, (h0 x).2, (h0 (star x)).1])
    have hh_eq : h = e₀ := (he₀.eq_zero_or_eq hh_idem hh_left hh_right).resolve_left hh0
    calc g = x * h * star x := hxhx.symm
      _ = x * e₀ * star x := by rw [hh_eq]
      _ = x * (star x * x) * star x := by rw [hx_left]
      _ = (x * star x * x) * star x := by simp only [mul_assoc]
      _ = x * star x := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = f := hx_right

private lemma mul_eq_zero_of_ne_idempotent {S : Type*} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) (hSimple : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    {e f : S} (he : IsIdempotentElem e) (he0_ne : e ≠ 0)
    (hf : IsIdempotentElem f) (hf0_ne : f ≠ 0) (hne : e ≠ f) : e * f = 0 := by
  have he_prim := isZeroPrimitiveIdempotent_of_ne_zero h0 hSimple he₀ he he0_ne
  have hf_prim := isZeroPrimitiveIdempotent_of_ne_zero h0 hSimple he₀ hf hf0_ne
  have hef_idem : IsIdempotentElem (e * f) :=
    mem_idempotents_iff_isIdempotentElem.mp
      (mul_mem_idempotents (mem_idempotents_iff_isIdempotentElem.mpr he)
        (mem_idempotents_iff_isIdempotentElem.mpr hf))
  have he_ef : e * (e * f) = e * f := by rw [← mul_assoc, he.eq]
  have hef_e : (e * f) * e = e * f := by
    rw [InverseSemigroup.comm_of_idempotent he hf, mul_assoc, he.eq]
  have hef_f : (e * f) * f = e * f := by rw [mul_assoc, hf.eq]
  have hf_ef : f * (e * f) = e * f := by
    rw [InverseSemigroup.comm_of_idempotent hf hef_idem, hef_f]
  rcases he_prim.eq_zero_or_eq hef_idem he_ef hef_e with h1 | h1
  · exact h1
  · rcases hf_prim.eq_zero_or_eq hef_idem hf_ef hef_f with h2 | h2
    · exact h2
    · exact False.elim (hne (h1.symm.trans h2))

private noncomputable def brandtMulEquiv {S : Type u} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) (hSimple : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) :
    Semigroup.BrandtSemigroup (MaximalSubgroup (⟨e₀, he₀.isIdempotentElem⟩ :
      Semigroup.IdempotentPoset S)) {f : S // IsIdempotentElem f ∧ f ≠ 0} ≃* S := by
  classical
  let I := {f : S // IsIdempotentElem f ∧ f ≠ 0}
  let i₀ : I := ⟨e₀, he₀.isIdempotentElem, he₀.ne_zero⟩
  let e₀Poset : Semigroup.IdempotentPoset S := ⟨e₀, he₀.isIdempotentElem⟩
  let q : I → S := fun i ↦
    if i = i₀ then e₀
    else Classical.choose (exists_conn_of_isIdempotentElem h0 hSimple he₀ i.2.1 i.2.2)
  have hq_left : ∀ i : I, star (q i) * q i = e₀ := fun i ↦ by
    dsimp only [q]
    split_ifs with hi
    · rw [star_eq_self_of_mem_idempotents (mem_idempotents_iff_isIdempotentElem.mpr
        he₀.isIdempotentElem), he₀.isIdempotentElem.eq]
    · exact (Classical.choose_spec (exists_conn_of_isIdempotentElem h0 hSimple he₀ i.2.1 i.2.2)).1
  have hq_right : ∀ i : I, q i * star (q i) = i.1 := fun i ↦ by
    dsimp only [q]
    split_ifs with hi
    · subst hi
      rw [star_eq_self_of_mem_idempotents (mem_idempotents_iff_isIdempotentElem.mpr
        he₀.isIdempotentElem), he₀.isIdempotentElem.eq]
    · exact (Classical.choose_spec (exists_conn_of_isIdempotentElem h0 hSimple he₀ i.2.1 i.2.2)).2
  have hq_absorb_left : ∀ i : I, star (q i) * i.1 = star (q i) := fun i ↦ by
    rw [← hq_right i, ← mul_assoc, star_mul_self_mul_star]
  have hq_absorb_right : ∀ i : I, i.1 * q i = q i := fun i ↦ by
    rw [← hq_right i, InverseSemigroup.mul_star_mul_self]
  let ψ : Semigroup.BrandtSemigroup (MaximalSubgroup e₀Poset) I →ₙ* S :=
    { toFun := fun
        | .zero => 0
        | .mk i g j => q i * (g : S) * star (q j)
      map_mul' := fun u v ↦ by
        cases u with
        | zero => exact (h0 _).1.symm
        | mk i g j =>
          cases v with
          | zero => exact (h0 _).2.symm
          | mk k h l =>
            by_cases hjk : j = k
            · subst hjk
              simp only [Semigroup.BrandtSemigroup.mk_mul_mk_same]
              calc q i * (((g * h : MaximalSubgroup e₀Poset) : S)) * star (q l)
                  = q i * ((g : S) * (h : S)) * star (q l) := by
                      rw [MaximalSubgroup.coe_mul]
                _ = q i * ((g : S) * e₀ * (h : S)) * star (q l) := by
                      rw [MaximalSubgroup.coe_mul_idempotent g]
                _ = q i * ((g : S) * (star (q j) * q j) * (h : S)) * star (q l) := by
                      rw [hq_left j]
                _ = (q i * (g : S) * star (q j)) * (q j * (h : S) * star (q l)) := by
                      simp only [mul_assoc]
            · simp only [Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hjk]
              have hjk_val : j.1 ≠ k.1 := fun h_eq ↦ hjk (Subtype.ext h_eq)
              have hjk0 : j.1 * k.1 = 0 :=
                mul_eq_zero_of_ne_idempotent h0 hSimple he₀ j.2.1 j.2.2 k.2.1 k.2.2 hjk_val
              have hqjk : star (q j) * q k = 0 := by
                calc star (q j) * q k = (star (q j) * j.1) * (k.1 * q k) := by
                      rw [hq_absorb_left j, hq_absorb_right k]
                  _ = star (q j) * (j.1 * k.1) * q k := by simp only [mul_assoc]
                  _ = star (q j) * 0 * q k := by rw [hjk0]
                  _ = 0 := by rw [(h0 _).2, (h0 _).1]
              calc (0 : S) = q i * (g : S) * 0 * (h : S) * star (q l) := by
                    rw [(h0 _).2, (h0 _).1, (h0 _).1]
                _ = q i * (g : S) * (star (q j) * q k) * (h : S) * star (q l) := by rw [hqjk]
                _ = (q i * (g : S) * star (q j)) * (q k * (h : S) * star (q l)) := by
                    simp only [mul_assoc] }
  have hmid : ∀ (i j : I) (g : MaximalSubgroup e₀Poset),
      star (q i) * ψ (.mk i g j) * q j = (g : S) := fun i j g ↦ by
    change star (q i) * (q i * (g : S) * star (q j)) * q j = (g : S)
    calc star (q i) * (q i * (g : S) * star (q j)) * q j
        = (star (q i) * q i) * (g : S) * (star (q j) * q j) := by simp only [mul_assoc]
      _ = e₀ * (g : S) * e₀ := by rw [hq_left i, hq_left j]
      _ = (g : S) := by rw [MaximalSubgroup.idempotent_mul_coe g,
          MaximalSubgroup.coe_mul_idempotent g]
  have hmk_ne : ∀ (i j : I) (g : MaximalSubgroup e₀Poset), ψ (.mk i g j) ≠ 0 :=
    fun i j g hzero ↦ by
      have hg0 : (g : S) = 0 := by
        rw [← hmid i j g, hzero, (h0 _).2, (h0 _).1]
      have he0_zero : e₀ = 0 := by
        have hm := MaximalSubgroup.mul_star_coe g
        rwa [hg0, (h0 _).1, eq_comm] at hm
      exact he₀.ne_zero he0_zero
  have hmul_star_mk : ∀ (i j : I) (g : MaximalSubgroup e₀Poset),
      ψ (.mk i g j) * star (ψ (.mk i g j)) = i.1 := fun i j g ↦ by
    change (q i * (g : S) * star (q j)) * star (q i * (g : S) * star (q j)) = i.1
    simp only [star_mul, star_star, mul_assoc]
    calc q i * ((g : S) * (star (q j) * (q j * (star (g : S) * star (q i)))))
        = q i * (((g : S) * (star (q j) * q j)) * star (g : S)) * star (q i) := by
            simp only [mul_assoc]
      _ = q i * ((g : S) * e₀ * star (g : S)) * star (q i) := by rw [hq_left j]
      _ = q i * ((g : S) * star (g : S)) * star (q i) := by
            rw [MaximalSubgroup.coe_mul_idempotent g]
      _ = q i * e₀ * star (q i) := by rw [MaximalSubgroup.mul_star_coe g]
      _ = q i * (star (q i) * q i) * star (q i) := by rw [hq_left i]
      _ = (q i * star (q i) * q i) * star (q i) := by simp only [mul_assoc]
      _ = q i * star (q i) := by rw [InverseSemigroup.mul_star_mul_self (q i)]
      _ = i.1 := hq_right i
  have hstar_mul_mk : ∀ (i j : I) (g : MaximalSubgroup e₀Poset),
      star (ψ (.mk i g j)) * ψ (.mk i g j) = j.1 := fun i j g ↦ by
    change star (q i * (g : S) * star (q j)) * (q i * (g : S) * star (q j)) = j.1
    simp only [star_mul, star_star, mul_assoc]
    calc q j * (star (g : S) * (star (q i) * (q i * ((g : S) * star (q j)))))
        = q j * (star (g : S) * ((star (q i) * q i) * (g : S))) * star (q j) := by
            simp only [mul_assoc]
      _ = q j * (star (g : S) * (e₀ * (g : S))) * star (q j) := by rw [hq_left i]
      _ = q j * (star (g : S) * (g : S)) * star (q j) := by
            rw [MaximalSubgroup.idempotent_mul_coe g]
      _ = q j * e₀ * star (q j) := by rw [MaximalSubgroup.star_mul_coe g]
      _ = q j * (star (q j) * q j) * star (q j) := by rw [hq_left j]
      _ = (q j * star (q j) * q j) * star (q j) := by simp only [mul_assoc]
      _ = q j * star (q j) := by rw [InverseSemigroup.mul_star_mul_self (q j)]
      _ = j.1 := hq_right j
  have hinj : Function.Injective ψ := by
    intro u v huv
    cases u with
    | zero =>
      cases v with
      | zero => rfl
      | mk k h l => exact False.elim (hmk_ne k l h huv.symm)
    | mk i g j =>
      cases v with
      | zero => exact False.elim (hmk_ne i j g huv)
      | mk k h l =>
        have hik : i = k := Subtype.ext ((hmul_star_mk i j g).symm.trans
          (by rw [huv, hmul_star_mk k l h]))
        have hjl : j = l := Subtype.ext ((hstar_mul_mk i j g).symm.trans
          (by rw [huv, hstar_mul_mk k l h]))
        subst hik hjl
        have hgh : g = h := MaximalSubgroup.ext ((hmid i j g).symm.trans
          (by rw [huv, hmid i j h]))
        subst hgh
        rfl
  have hsurj : Function.Surjective ψ := by
    intro x
    by_cases hx : x = 0
    · exact ⟨.zero, hx.symm⟩
    · let i : I := ⟨x * star x,
        mem_idempotents_iff_isIdempotentElem.mp (mul_star_self_mem_idempotents x),
        mul_star_self_ne_zero h0 hx⟩
      let j : I := ⟨star x * x,
        mem_idempotents_iff_isIdempotentElem.mp (star_mul_self_mem_idempotents x),
        star_mul_self_ne_zero h0 hx⟩
      let y : S := star (q i) * x * q j
      have hy : Semigroup.GreenH y e₀ := by
        rw [mem_maximalSubgroup_iff (mem_idempotents_iff_isIdempotentElem.mpr he₀.isIdempotentElem)]
        refine ⟨?_, ?_⟩
        · simp only [y, star_mul, star_star]
          calc star (q i) * x * q j * (star (q j) * (star x * q i))
              = star (q i) * (x * (q j * star (q j))) * star x * q i := by simp only [mul_assoc]
            _ = star (q i) * (x * star x * x) * star x * q i := by
                rw [hq_right j]; simp only [j, mul_assoc]
            _ = star (q i) * x * star x * q i := by
                rw [InverseSemigroup.mul_star_mul_self x]
            _ = star (q i) * i.1 * q i := by simp only [i, mul_assoc]
            _ = star (q i) * (q i * star (q i)) * q i := by rw [hq_right i]
            _ = (star (q i) * q i) * (star (q i) * q i) := by simp only [mul_assoc]
            _ = e₀ * e₀ := by rw [hq_left i]
            _ = e₀ := he₀.isIdempotentElem.eq
        · simp only [y, star_mul, star_star]
          calc star (q j) * (star x * q i) * (star (q i) * x * q j)
              = star (q j) * (star x * (q i * star (q i))) * x * q j := by simp only [mul_assoc]
            _ = star (q j) * (star x * x * star x) * x * q j := by
                rw [hq_right i]; simp only [i, mul_assoc]
            _ = star (q j) * star x * x * q j := by
                rw [star_mul_self_mul_star x]
            _ = star (q j) * j.1 * q j := by simp only [j, mul_assoc]
            _ = star (q j) * (q j * star (q j)) * q j := by rw [hq_right j]
            _ = (star (q j) * q j) * (star (q j) * q j) := by simp only [mul_assoc]
            _ = e₀ * e₀ := by rw [hq_left j]
            _ = e₀ := he₀.isIdempotentElem.eq
      refine ⟨.mk i ⟨y, hy⟩ j, ?_⟩
      change q i * y * star (q j) = x
      calc q i * (star (q i) * x * q j) * star (q j)
          = (q i * star (q i)) * x * (q j * star (q j)) := by simp only [mul_assoc]
        _ = (x * star x) * x * (star x * x) := by rw [hq_right i, hq_right j]
        _ = (x * star x * x) * (star x * x) := by simp only [mul_assoc]
        _ = x * (star x * x) := by rw [InverseSemigroup.mul_star_mul_self x]
        _ = (x * star x) * x := (mul_assoc x (star x) x).symm
        _ = x := InverseSemigroup.mul_star_mul_self x
  exact MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩

/-- **Brandt–Rees Characterization Theorem**: an inverse semigroup $S$ with absorbing zero $0$
is $0$-simple and possesses a $0$-primitive idempotent if and only if $S$ is isomorphic to a
Brandt semigroup $\mathcal{B}^0(G, I)$ over a group $G$ and a nonempty index set $I$. -/
theorem isBrandtChar_iff {S : Type u} [InverseSemigroup S] [Zero S]
    (h0 : Semigroup.IsZeroElem (0 : S)) :
    (Semigroup.IsZeroSimple S ∧ ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e) ↔
      ∃ (G : Type u) (_ : Group G) (I : Type u) (_ : Nonempty I),
        Nonempty (S ≃* Semigroup.BrandtSemigroup G I) := by
  refine ⟨fun ⟨hSimple, e₀, he₀⟩ ↦ ?_, fun ⟨G, _, I, hI, ⟨φ⟩⟩ ↦ ?_⟩
  · exact ⟨MaximalSubgroup (⟨e₀, he₀.isIdempotentElem⟩ : Semigroup.IdempotentPoset S),
      inferInstance, {f : S // IsIdempotentElem f ∧ f ≠ 0},
      ⟨⟨e₀, he₀.isIdempotentElem, he₀.ne_zero⟩⟩, ⟨(brandtMulEquiv h0 hSimple he₀).symm⟩⟩
  · have hφ0 : φ 0 = 0 :=
      φ.map_zero_of_isZeroElem h0 (Semigroup.isZeroElem_zero (Semigroup.BrandtSemigroup G I))
    obtain ⟨i₀⟩ := hI
    have : Nonempty I := ⟨i₀⟩
    refine ⟨(φ.isZeroSimple_iff hφ0).mpr Semigroup.BrandtSemigroup.isZeroSimple,
      φ.symm (Semigroup.BrandtSemigroup.idem i₀), ?_⟩
    exact (Semigroup.BrandtSemigroup.isZeroPrimitiveIdempotent_idem i₀).map_mulEquiv
      φ.symm (φ.symm_apply_eq.mpr hφ0.symm)

end BrandtReesCharacterization

end InverseSemigroup

/-! ### 4. Standard-Axiom Nontrivial Witnesses and Counterexamples -/

namespace Semigroup

namespace BrandtSemigroup

section ConcreteWitness

/-- Concrete nontrivial witness on `BrandtSemigroup (Multiplicative ℤ) (Fin 2)` exhibiting
$0$-simplicity, categoricality at zero, $0$-primitivity of diagonal idempotents,
$E^*$-unitarity, and strong $E^*$-unitarity under standard Lean axioms. -/
theorem zero_inverse_witness_brandt_int_fin2 :
    Nontrivial (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      IsZeroSimple (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      IsCategoricalAtZero (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      (∃ e : BrandtSemigroup (Multiplicative ℤ) (Fin 2), IsZeroPrimitiveIdempotent e) ∧
      InverseSemigroup.IsEStarUnitary (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      InverseSemigroup.IsStronglyEStarUnitary (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) :=
  ⟨inferInstance, isZeroSimple, isCategoricalAtZero, ⟨idem 0, isZeroPrimitiveIdempotent_idem 0⟩,
    isEStarUnitary, isStronglyEStarUnitary⟩

end ConcreteWitness

end BrandtSemigroup

end Semigroup

namespace InverseSemigroup

section NegativeWitness

private inductive FourZeroClifford where
  | zero : FourZeroClifford
  | idem : FourZeroClifford
  | one : FourZeroClifford
  | gen : FourZeroClifford
  deriving DecidableEq

private def fourZeroCliffordMul : FourZeroClifford → FourZeroClifford → FourZeroClifford
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .idem, .idem => .idem
  | .idem, .gen => .idem
  | .gen, .idem => .idem
  | .gen, .gen => .one

private instance : Zero FourZeroClifford := ⟨.zero⟩

private instance : Mul FourZeroClifford := ⟨fourZeroCliffordMul⟩

private instance : Star FourZeroClifford := ⟨id⟩

private instance : InverseSemigroup FourZeroClifford where
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  star_involutive x := by cases x <;> rfl
  star_mul x y := by cases x <;> cases y <;> rfl
  mul_star_mul_self x := by cases x <;> rfl
  comm_of_idempotent {e f} _ _ := by cases e <;> cases f <;> rfl

private def fourZeroCliffordEquivFin4 : FourZeroClifford ≃ Fin 4 where
  toFun
    | .zero => 0
    | .idem => 1
    | .one => 2
    | .gen => 3
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .idem
    | ⟨2, _⟩ => .one
    | ⟨3, _⟩ => .gen
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

private instance : Finite FourZeroClifford :=
  Finite.of_equiv (Fin 4) fourZeroCliffordEquivFin4.symm

private instance : Nontrivial FourZeroClifford :=
  ⟨⟨.one, .zero, by decide⟩⟩

/-- Negative counterexample under standard Lean axioms: a finite $4$-element Clifford inverse
monoid with absorbing zero $\{0, e, 1, a\}$ ($e < 1$, $a^2 = 1$, $e a = a e = e$) that is not
$E^*$-unitary and therefore not strongly $E^*$-unitary. -/
theorem exists_finite_not_isEStarUnitary :
    ∃ (S : Type) (_ : InverseSemigroup S) (_ : Zero S) (_ : Finite S) (_ : Nontrivial S),
      Semigroup.IsZeroElem (0 : S) ∧
        ¬ IsEStarUnitary S ∧ ¬ IsStronglyEStarUnitary S := by
  refine ⟨FourZeroClifford, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x ↦ by cases x <;> exact ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro hE
    have hidem : FourZeroClifford.idem ∈ idempotents FourZeroClifford := rfl
    have hne : (FourZeroClifford.idem : FourZeroClifford) ≠ 0 := by decide
    have hle : NaturalLE FourZeroClifford.idem FourZeroClifford.gen := rfl
    have hgen_idem : FourZeroClifford.gen ∈ idempotents FourZeroClifford := hE hidem hne hle
    rw [mem_idempotents_iff] at hgen_idem
    exact absurd hgen_idem (by decide)
  · intro hS
    have hE := hS.isEStarUnitary (fun x ↦ by cases x <;> exact ⟨rfl, rfl⟩)
    have hidem : FourZeroClifford.idem ∈ idempotents FourZeroClifford := rfl
    have hne : (FourZeroClifford.idem : FourZeroClifford) ≠ 0 := by decide
    have hle : NaturalLE FourZeroClifford.idem FourZeroClifford.gen := rfl
    have hgen_idem := hE hidem hne hle
    rw [mem_idempotents_iff] at hgen_idem
    exact absurd hgen_idem (by decide)

end NegativeWitness

end InverseSemigroup
