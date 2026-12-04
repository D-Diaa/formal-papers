module

public import PaperLib.Algebra.Lie.HomLieSuperalgebra.Substructure

/-!
# Quotient and Direct-Sum Hom-Lie Superalgebras

This module develops quotient Hom-Lie superalgebras `(L ⧸ I, quotGrading ℒ I)` by Hom-ideals,
extending `PaperLib.Algebra.Lie.HomLieSuperalgebra.Substructure`, the universal property and
First Isomorphism Theorem `quotKerEquivRange`, binary direct sums
`(L₁ × L₂, prodGradingSum ℒ₁ ℒ₂)`, and splitting of centers and derived submodules under direct
sums.

## Main definitions

- `PaperLib.Superalgebra.HomLieSuperalgebra.quotGrading`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.decompositionQuotGrading`: canonical internal
  `ZMod 2`-superspace decomposition on `L ⧸ I` for a graded submodule `I ≤ L`.
- `PaperLib.Superalgebra.HomLieSuperalgebra.quotient`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.mkHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.liftHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotKerEquivRange`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotKerEquiv`: quotient Hom-Lie superalgebra structure
  on `L ⧸ I`, universal factorization, and the First Isomorphism Theorem.
- `PaperLib.Superalgebra.HomLieSuperalgebra.prodGradingSum`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.instDecompositionProdGradingSum`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.prod`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.inlHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.inrHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.fstHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.sndHom`: direct sums of Hom-Lie superalgebras and
  their structural morphisms.
- `PaperLib.Superalgebra.HomLieSuperalgebra.prodQuotCenterEquiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.prodDerivedEquiv`: splitting equivalences
  `(L₁ × L₂) / Z(L₁ × L₂) ≃ L₁ / Z(L₁)` and `(L₁ × L₂)' ≃ L₁'` when `L₂` is abelian.

## Main results

- `PaperLib.Superalgebra.HomLieSuperalgebra.proj_quotGrading`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotient_bracket_mk`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotient_twist_mk`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_quotient`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotient_isRegular_iff`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_quotient_center`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_quotient_derived`: quotient bracket/twist
  formulas and regularity criterion `Submodule.map (twist ℒ) I = I`.
- `PaperLib.Superalgebra.HomLieSuperalgebra.liftHom_comp_mkHom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.liftHom_unique`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.coe_quotKerEquivRange_mk`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.quotKerEquiv_mk`: universal property and isomorphism
  identities.
- `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_prod_iff`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_prod_iff`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isAbelian_prod_iff`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.centerSubmodule_prod`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.derivedSubmodule_prod`: transfer of structural
  properties and componentwise splitting of centers and derived ideals under direct sums.

## References

- F. Ammar, A. Makhlouf, and N. Saadaoui, *Cohomology of Hom-Lie superalgebras and q-deformed Witt
  superalgebra*, Czechoslovak Math. J. **63** (2013), 721–761, doi:10.1007/s10587-013-0049-6.
- V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8–96,
  doi:10.1016/0001-8708(77)90017-2.
- Y. Liu, L. Chen, and Y. Ma, *Hom-Nijienhuis operators and T*-extensions of hom-Lie superalgebras*,
  Linear Algebra Appl. **439** (2013), 2131–2144, doi:10.1016/j.laa.2013.06.006.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Math. 716, Springer, Berlin,
  1979, doi:10.1007/bfb0070929.
-/

public section

open _root_.Superalgebra

namespace PaperLib.Superalgebra.HomLieSuperalgebra

/-! ### Quotient superspace decomposition and quotient Hom-Lie superalgebra -/

section QuotientGrading

variable {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]

/-- The induced `ZMod 2`-grading `i ↦ (ℒ i).map I.mkQ` on the quotient module `L ⧸ I`. -/
@[expose]
def quotGrading (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L) (i : ZMod 2) :
    Submodule R (L ⧸ I) :=
  (ℒ i).map I.mkQ

theorem quotGrading_def (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L) (i : ZMod 2) :
    quotGrading ℒ I i = (ℒ i).map I.mkQ := rfl

@[grind =]
theorem mem_quotGrading_iff {ℒ : ZMod 2 → Submodule R L} {I : Submodule R L} {i : ZMod 2}
    {q : L ⧸ I} :
    q ∈ quotGrading ℒ I i ↔ ∃ x ∈ ℒ i, I.mkQ x = q := Iff.rfl

theorem mkQ_mem_quotGrading (ℒ : ZMod 2 → Submodule R L) (I : Submodule R L) {i : ZMod 2} {x : L}
    (hx : x ∈ ℒ i) :
    I.mkQ x ∈ quotGrading ℒ I i :=
  ⟨x, hx, rfl⟩

/-- Any graded submodule `I` of `(L, ℒ)` induces a computable internal `ZMod 2` direct-sum
decomposition on `L ⧸ I` via `quotGrading ℒ I`. -/
@[expose, instance_reducible]
def decompositionQuotGrading (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {I : Submodule R L} (hI : IsGradedSubmodule ℒ I) :
    DirectSum.Decomposition (quotGrading ℒ I) :=
  let qProj (i : ZMod 2) : (L ⧸ I) →ₗ[R] ↥(quotGrading ℒ I i) :=
    (I.liftQ (I.mkQ.comp (proj ℒ i)) fun x hx ↦
      (Submodule.Quotient.mk_eq_zero I).mpr (hI i x hx)).codRestrict
      (quotGrading ℒ I i) fun q ↦ by
        obtain ⟨x, rfl⟩ := I.mkQ_surjective q
        exact ⟨proj ℒ i x, proj_mem ℒ i x, rfl⟩
  DirectSum.Decomposition.ofLinearMap (quotGrading ℒ I)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ I i)) 0).comp (qProj 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ I i)) 1).comp (qProj 1))
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      have h0 : ((qProj 0 (I.mkQ x) : ↥(quotGrading ℒ I 0)) : L ⧸ I) = I.mkQ (proj ℒ 0 x) := rfl
      have h1 : ((qProj 1 (I.mkQ x) : ↥(quotGrading ℒ I 1)) : L ⧸ I) = I.mkQ (proj ℒ 1 x) := rfl
      rw [h0, h1, ← map_add, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      obtain ⟨x, hx, hxq⟩ := (mem_quotGrading_iff).mp y.2
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : qProj 0 (y : L ⧸ I) = y := Subtype.ext <| by
          rw [← hxq]
          change I.mkQ (proj ℒ 0 x) = I.mkQ x
          rw [proj_of_mem_same ℒ hx]
        have h1 : qProj 1 (y : L ⧸ I) = 0 := Subtype.ext <| by
          rw [← hxq]
          change I.mkQ (proj ℒ 1 x) = 0
          rw [proj_of_mem_ne ℒ hx (by decide), map_zero]
        rw [h0, h1, map_zero, add_zero]
      · have h0 : qProj 0 (y : L ⧸ I) = 0 := Subtype.ext <| by
          rw [← hxq]
          change I.mkQ (proj ℒ 0 x) = 0
          rw [proj_of_mem_ne ℒ hx (by decide), map_zero]
        have h1 : qProj 1 (y : L ⧸ I) = y := Subtype.ext <| by
          rw [← hxq]
          change I.mkQ (proj ℒ 1 x) = I.mkQ x
          rw [proj_of_mem_same ℒ hx]
        rw [h0, h1, map_zero, zero_add])

/-- Homogeneous projections on `quotGrading ℒ I` satisfy `proj _ i (I.mkQ x) = I.mkQ (proj ℒ i x)`.
-/
theorem proj_quotGrading (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {I : Submodule R L} (hI : IsGradedSubmodule ℒ I) (i : ZMod 2) (x : L) :
    let _ := decompositionQuotGrading ℒ hI
    proj (quotGrading ℒ I) i (I.mkQ x) = I.mkQ (proj ℒ i x) := by
  let _ := decompositionQuotGrading ℒ hI
  have hsum : I.mkQ (proj ℒ 0 x) + I.mkQ (proj ℒ 1 x) = I.mkQ x := by
    rw [← map_add, proj_zero_add_proj_one]
  have h0 : I.mkQ (proj ℒ 0 x) ∈ quotGrading ℒ I 0 := mkQ_mem_quotGrading ℒ I (proj_mem ℒ 0 x)
  have h1 : I.mkQ (proj ℒ 1 x) ∈ quotGrading ℒ I 1 := mkQ_mem_quotGrading ℒ I (proj_mem ℒ 1 x)
  dsimp only
  rw [← hsum, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end QuotientGrading

section QuotientAlgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]

private lemma coe_units_smul_quot {I : Submodule R L} (u : ℤˣ) (x : L) :
    I.mkQ (u • x) = u • I.mkQ x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Induced `HomLieSuperalgebra` structure on the quotient `L ⧸ I` by a Hom-ideal `I ≤ L`. -/
@[expose, instance_reducible]
def quotient {I : Submodule R L} (hI : IsHomIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.graded
    HomLieSuperalgebra R (quotGrading ℒ I) :=
  let _ := decompositionQuotGrading ℒ hI.graded
  let mkBrLeft (x : L) : (L ⧸ I) →ₗ[R] (L ⧸ I) :=
    I.liftQ (I.mkQ.comp (bracket ℒ x)) fun y hy ↦
      (Submodule.Quotient.mk_eq_zero I).mpr (hI.bracket_mem_right ℒ hy)
  let br : (L ⧸ I) →ₗ[R] (L ⧸ I) →ₗ[R] (L ⧸ I) :=
    I.liftQ
      ({ toFun := mkBrLeft
         map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
           obtain ⟨y, rfl⟩ := I.mkQ_surjective q
           change I.mkQ (bracket ℒ (x₁ + x₂) y) =
             I.mkQ (bracket ℒ x₁ y) + I.mkQ (bracket ℒ x₂ y)
           rw [← map_add, map_add, LinearMap.add_apply]
         map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
           obtain ⟨y, rfl⟩ := I.mkQ_surjective q
           change I.mkQ (bracket ℒ (r • x) y) = r • I.mkQ (bracket ℒ x y)
           rw [map_smul, LinearMap.smul_apply, map_smul] } :
        L →ₗ[R] (L ⧸ I) →ₗ[R] (L ⧸ I))
      fun x hx ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := I.mkQ_surjective q
        change I.mkQ (bracket ℒ x y) = 0
        exact (Submodule.Quotient.mk_eq_zero I).mpr (hI.bracket_mem_left (y := y) hx)
  let θbar : (L ⧸ I) →ₗ[R] (L ⧸ I) :=
    I.liftQ (I.mkQ.comp (twist ℒ)) fun x hx ↦
      (Submodule.Quotient.mk_eq_zero I).mpr (hI.twist_mem hx)
  { bracket := br
    twist := θbar
    bracket_mem_grading := fun {i j q₁ q₂} hq₁ hq₂ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_quotGrading_iff).mp hq₁
      obtain ⟨y, hy, rfl⟩ := (mem_quotGrading_iff).mp hq₂
      have hbr : br (I.mkQ x) (I.mkQ y) = I.mkQ (bracket ℒ x y) := rfl
      rw [hbr]
      exact mkQ_mem_quotGrading ℒ I (bracket_mem_grading hx hy)
    twist_mem_grading := fun {i q} hq ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_quotGrading_iff).mp hq
      have htw : θbar (I.mkQ x) = I.mkQ (twist ℒ x) := rfl
      rw [htw]
      exact mkQ_mem_quotGrading ℒ I (twist_mem_grading hx)
    bracket_skew := fun {i j q₁ q₂} hq₁ hq₂ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_quotGrading_iff).mp hq₁
      obtain ⟨y, hy, rfl⟩ := (mem_quotGrading_iff).mp hq₂
      have hbr₁ : br (I.mkQ x) (I.mkQ y) = I.mkQ (bracket ℒ x y) := rfl
      have hbr₂ : br (I.mkQ y) (I.mkQ x) = I.mkQ (bracket ℒ y x) := rfl
      rw [hbr₁, hbr₂, ← coe_units_smul_quot, ← map_neg, bracket_skew hx hy]
    bracket_homJacobi := fun {i j k q₁ q₂ q₃} hq₁ hq₂ hq₃ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_quotGrading_iff).mp hq₁
      obtain ⟨y, hy, rfl⟩ := (mem_quotGrading_iff).mp hq₂
      obtain ⟨z, hz, rfl⟩ := (mem_quotGrading_iff).mp hq₃
      have hterm : ∀ a b c : L, br (θbar (I.mkQ a)) (br (I.mkQ b) (I.mkQ c)) =
          I.mkQ (bracket ℒ (twist ℒ a) (bracket ℒ b c)) := fun _ _ _ ↦ rfl
      rw [hterm x y z, hterm z x y, hterm y z x,
        ← coe_units_smul_quot, ← coe_units_smul_quot, ← coe_units_smul_quot,
        ← map_add, ← map_add, bracket_homJacobi hx hy hz, map_zero] }

theorem quotient_bracket_mk {I : Submodule R L} (hI : IsHomIdeal ℒ I) (x y : L) :
    (quotient ℒ hI).bracket (I.mkQ x) (I.mkQ y) = I.mkQ (bracket ℒ x y) := rfl

theorem quotient_twist_mk {I : Submodule R L} (hI : IsHomIdeal ℒ I) (x : L) :
    (quotient ℒ hI).twist (I.mkQ x) = I.mkQ (twist ℒ x) := rfl

/-- The canonical quotient homomorphism `mkHom ℒ hI : Hom ℒ (quotGrading ℒ I)` given by `I.mkQ`.
-/
@[expose]
def mkHom {I : Submodule R L} (hI : IsHomIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    Hom ℒ (quotGrading ℒ I) :=
  let _ := decompositionQuotGrading ℒ hI.graded
  let _ := quotient ℒ hI
  { toLinearMap := I.mkQ
    map_mem_grading' := fun {_ _} hx ↦ mkQ_mem_quotGrading ℒ I hx
    map_bracket' := fun _ _ ↦ rfl
    map_twist' := fun _ ↦ rfl }

theorem mkHom_apply {I : Submodule R L} (hI : IsHomIdeal ℒ I) (x : L) :
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    mkHom ℒ hI x = I.mkQ x := rfl

theorem toLinearMap_mkHom {I : Submodule R L} (hI : IsHomIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    (mkHom ℒ hI : L →ₗ[R] (L ⧸ I)) = I.mkQ := rfl

theorem mkHom_surjective {I : Submodule R L} (hI : IsHomIdeal ℒ I) :
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    Function.Surjective (mkHom ℒ hI) :=
  I.mkQ_surjective

/-- Every quotient of a multiplicative Hom-Lie superalgebra by a Hom-ideal is multiplicative. -/
theorem isMultiplicative_quotient {I : Submodule R L} (hI : IsHomIdeal ℒ I)
    [IsMultiplicative R ℒ] :
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    IsMultiplicative R (quotGrading ℒ I) := by
  let _ := decompositionQuotGrading ℒ hI.graded
  let _ := quotient ℒ hI
  exact isMultiplicative_of_surjective (mkHom ℒ hI) (mkHom_surjective ℒ hI)

/-- A quotient `L ⧸ I` of a regular Hom-Lie superalgebra is regular if and only if
`Submodule.map (twist ℒ) I = I`. -/
theorem quotient_isRegular_iff {I : Submodule R L} (hI : IsHomIdeal ℒ I) [IsRegular R ℒ] :
    (let _ := decompositionQuotGrading ℒ hI.graded
     let _ := quotient ℒ hI
     IsRegular R (quotGrading ℒ I)) ↔ Submodule.map (twist ℒ) I = I := by
  let _ := decompositionQuotGrading ℒ hI.graded
  let _ := quotient ℒ hI
  have hmult : IsMultiplicative R (quotGrading ℒ I) := isMultiplicative_quotient ℒ hI
  have hsurj : Function.Surjective (quotient ℒ hI).twist := fun q ↦ by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    obtain ⟨y, rfl⟩ := twist_surjective ℒ x
    exact ⟨I.mkQ y, quotient_twist_mk ℒ hI y⟩
  rw [isRegular_iff]
  refine ⟨fun hreg ↦ le_antisymm (Submodule.map_le_iff_le_comap.mpr hI.twist_mem) fun x hx ↦ ?_,
    fun heq ↦ ⟨hmult, fun q₁ q₂ hq ↦ ?_, hsurj⟩⟩
  · obtain ⟨y, rfl⟩ := twist_surjective ℒ x
    have hq : (quotient ℒ hI).twist (I.mkQ y) = (quotient ℒ hI).twist 0 := by
      rw [quotient_twist_mk ℒ hI y, map_zero, I.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero I).mpr hx]
    have hy0 : I.mkQ y = 0 := hreg.2.injective hq
    exact Submodule.mem_map.mpr ⟨y, (Submodule.Quotient.mk_eq_zero I).mp hy0, rfl⟩
  · obtain ⟨x₁, rfl⟩ := I.mkQ_surjective q₁
    obtain ⟨x₂, rfl⟩ := I.mkQ_surjective q₂
    change (quotient ℒ hI).twist (I.mkQ x₁) = (quotient ℒ hI).twist (I.mkQ x₂) at hq
    rw [quotient_twist_mk ℒ hI x₁, quotient_twist_mk ℒ hI x₂] at hq
    change I.mkQ (twist ℒ x₁) = I.mkQ (twist ℒ x₂) at hq
    rw [I.mkQ_apply, I.mkQ_apply, Submodule.Quotient.eq] at hq
    rw [I.mkQ_apply, I.mkQ_apply, Submodule.Quotient.eq]
    rw [← map_sub] at hq
    have hmem : twist ℒ (x₁ - x₂) ∈ Submodule.map (twist ℒ) I := heq.symm ▸ hq
    rcases Submodule.mem_map.mp hmem with ⟨y, hyI, hy_eq⟩
    rwa [twist_injective ℒ hy_eq.symm]

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, the quotient `L ⧸ centerSubmodule ℒ` is regular.
-/
theorem isRegular_quotient_center [IsRegular R ℒ] :
    let hI := isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    IsRegular R (quotGrading ℒ (centerSubmodule ℒ)) := by
  let hI := isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)
  exact (quotient_isRegular_iff ℒ hI).mpr (map_twist_centerSubmodule ℒ)

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, the quotient `L ⧸ derivedSubmodule ℒ` is regular.
-/
theorem isRegular_quotient_derived [IsRegular R ℒ] :
    let hI : IsHomIdeal ℒ (derivedSubmodule ℒ) := isHomIdeal_derivedSubmodule ℒ
    let _ := decompositionQuotGrading ℒ hI.graded
    let _ := quotient ℒ hI
    IsRegular R (quotGrading ℒ (derivedSubmodule ℒ)) := by
  let hI : IsHomIdeal ℒ (derivedSubmodule ℒ) := isHomIdeal_derivedSubmodule ℒ
  exact (quotient_isRegular_iff ℒ hI).mpr (map_twist_derivedSubmodule ℒ (twist_surjective ℒ))

end QuotientAlgebra

section UniversalAndFirstIso

variable {R L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- Universal property of quotient Hom-Lie superalgebras: any morphism `f : Hom ℒ₁ ℒ₂` whose
kernel contains a Hom-ideal `I` factors uniquely through `L₁ ⧸ I`. -/
@[expose]
def liftHom (f : Hom ℒ₁ ℒ₂) {I : Submodule R L₁} (hI : IsHomIdeal ℒ₁ I)
    (hle : I ≤ LinearMap.ker (f : L₁ →ₗ[R] L₂)) :
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    Hom (quotGrading ℒ₁ I) ℒ₂ :=
  let _ := decompositionQuotGrading ℒ₁ hI.graded
  let _ := quotient ℒ₁ hI
  { toLinearMap := I.liftQ (f : L₁ →ₗ[R] L₂) hle
    map_mem_grading' := fun {i q} hq ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_quotGrading_iff).mp hq
      exact f.map_mem_grading hx
    map_bracket' := fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁
      obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
      rw [quotient_bracket_mk ℒ₁ hI x y]
      exact f.map_bracket x y
    map_twist' := fun q ↦ by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [quotient_twist_mk ℒ₁ hI x]
      exact f.map_twist x }

theorem liftHom_mk (f : Hom ℒ₁ ℒ₂) {I : Submodule R L₁} (hI : IsHomIdeal ℒ₁ I)
    (hle : I ≤ LinearMap.ker (f : L₁ →ₗ[R] L₂)) (x : L₁) :
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    liftHom f hI hle (I.mkQ x) = f x := rfl

theorem liftHom_comp_mkHom (f : Hom ℒ₁ ℒ₂) {I : Submodule R L₁} (hI : IsHomIdeal ℒ₁ I)
    (hle : I ≤ LinearMap.ker (f : L₁ →ₗ[R] L₂)) :
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    (liftHom f hI hle).comp (mkHom ℒ₁ hI) = f := by
  let _ := decompositionQuotGrading ℒ₁ hI.graded
  let _ := quotient ℒ₁ hI
  exact Hom.ext fun _ ↦ rfl

theorem liftHom_unique (f : Hom ℒ₁ ℒ₂) {I : Submodule R L₁} (hI : IsHomIdeal ℒ₁ I)
    (hle : I ≤ LinearMap.ker (f : L₁ →ₗ[R] L₂))
    (g : let _ := decompositionQuotGrading ℒ₁ hI.graded
         let _ := quotient ℒ₁ hI
         Hom (quotGrading ℒ₁ I) ℒ₂)
    (hg : let _ := decompositionQuotGrading ℒ₁ hI.graded
          let _ := quotient ℒ₁ hI
          g.comp (mkHom ℒ₁ hI) = f) :
    g = liftHom f hI hle := by
  let _ := decompositionQuotGrading ℒ₁ hI.graded
  let _ := quotient ℒ₁ hI
  refine Hom.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := I.mkQ_surjective q
  have hgx : g (mkHom ℒ₁ hI x) = f x := by
    rw [← Hom.comp_apply, hg]
  simpa only [mkHom_apply, liftHom_mk] using hgx

/-- First Isomorphism Theorem for Hom-Lie superalgebras: `L₁ ⧸ ker f ≃ im f`. -/
@[expose]
noncomputable def quotKerEquivRange (f : Hom ℒ₁ ℒ₂) :
    let hI := IsHomIdeal.ker f
    let hR := IsHomSubalgebra.range f
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    let _ := decompositionSubGrading ℒ₂ hR.graded
    let _ := subalgebra ℒ₂ hR
    Equiv (quotGrading ℒ₁ (LinearMap.ker (f : L₁ →ₗ[R] L₂)))
      (subGrading ℒ₂ (LinearMap.range (f : L₁ →ₗ[R] L₂))) :=
  let hI := IsHomIdeal.ker f
  let hR := IsHomSubalgebra.range f
  let _ := decompositionQuotGrading ℒ₁ hI.graded
  let _ := quotient ℒ₁ hI
  let _ := decompositionSubGrading ℒ₂ hR.graded
  let _ := subalgebra ℒ₂ hR
  let fRange : Hom ℒ₁ (subGrading ℒ₂ (LinearMap.range (f : L₁ →ₗ[R] L₂))) :=
    { toLinearMap := (f : L₁ →ₗ[R] L₂).rangeRestrict
      map_mem_grading' := fun {_ x} hx ↦ f.map_mem_grading hx
      map_bracket' := fun x y ↦ Subtype.ext (f.map_bracket x y)
      map_twist' := fun x ↦ Subtype.ext (f.map_twist x) }
  let bar : Hom (quotGrading ℒ₁ (LinearMap.ker (f : L₁ →ₗ[R] L₂)))
      (subGrading ℒ₂ (LinearMap.range (f : L₁ →ₗ[R] L₂))) :=
    liftHom fRange hI fun x hx ↦ LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx))
  Equiv.ofBijective bar
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := (LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ_surjective q₁
      obtain ⟨x₂, rfl⟩ := (LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ_surjective q₂
      have hbar : ∀ x : L₁, (bar ((LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ x) : L₂) = f x :=
        fun x ↦ congrArg Subtype.val (liftHom_mk fRange hI _ x)
      have hfx : f x₁ = f x₂ := by
        rw [← hbar x₁, ← hbar x₂]
        exact congrArg Subtype.val hq
      exact (Submodule.Quotient.eq _).mpr
        (LinearMap.mem_ker.mpr (by change f (x₁ - x₂) = 0; rw [map_sub, hfx, sub_self])),
     fun ⟨_, x, rfl⟩ ↦ ⟨(LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ x,
       Subtype.ext (congrArg Subtype.val (liftHom_mk fRange hI _ x))⟩⟩

theorem coe_quotKerEquivRange_mk (f : Hom ℒ₁ ℒ₂) (x : L₁) :
    let hI := IsHomIdeal.ker f
    let hR := IsHomSubalgebra.range f
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    let _ := decompositionSubGrading ℒ₂ hR.graded
    let _ := subalgebra ℒ₂ hR
    (quotKerEquivRange f ((LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ x) : L₂) = f x := rfl

/-- First Isomorphism Theorem for surjective morphisms: `L₁ ⧸ ker f ≃ L₂`. -/
@[expose]
noncomputable def quotKerEquiv (f : Hom ℒ₁ ℒ₂) (hf : Function.Surjective f) :
    let hI := IsHomIdeal.ker f
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    Equiv (quotGrading ℒ₁ (LinearMap.ker (f : L₁ →ₗ[R] L₂))) ℒ₂ :=
  let hI := IsHomIdeal.ker f
  let _ := decompositionQuotGrading ℒ₁ hI.graded
  let _ := quotient ℒ₁ hI
  Equiv.ofBijective (liftHom f hI (le_refl _))
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := (LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ_surjective q₁
      obtain ⟨x₂, rfl⟩ := (LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ_surjective q₂
      rw [liftHom_mk, liftHom_mk] at hq
      exact (Submodule.Quotient.eq _).mpr
        (LinearMap.mem_ker.mpr (by change f (x₁ - x₂) = 0; rw [map_sub, hq, sub_self])),
     fun y ↦ by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨(LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ x, liftHom_mk f hI _ x⟩⟩

theorem quotKerEquiv_mk (f : Hom ℒ₁ ℒ₂) (hf : Function.Surjective f) (x : L₁) :
    let hI := IsHomIdeal.ker f
    let _ := decompositionQuotGrading ℒ₁ hI.graded
    let _ := quotient ℒ₁ hI
    quotKerEquiv f hf ((LinearMap.ker (f : L₁ →ₗ[R] L₂)).mkQ x) = f x := rfl

end UniversalAndFirstIso

/-! ### Binary direct sums of Hom-Lie superalgebras -/

section DirectSum

variable {R L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)

/-- The canonical direct-sum `ZMod 2`-grading `i ↦ (ℒ₁ i).prod (ℒ₂ i)` on `L₁ × L₂`. -/
@[expose]
def prodGradingSum (i : ZMod 2) : Submodule R (L₁ × L₂) :=
  (ℒ₁ i).prod (ℒ₂ i)

theorem prodGradingSum_def (i : ZMod 2) : prodGradingSum ℒ₁ ℒ₂ i = (ℒ₁ i).prod (ℒ₂ i) := rfl

@[simp, grind =]
theorem mem_prodGradingSum_iff {i : ZMod 2} {x : L₁ × L₂} :
    x ∈ prodGradingSum ℒ₁ ℒ₂ i ↔ x.1 ∈ ℒ₁ i ∧ x.2 ∈ ℒ₂ i := Iff.rfl

/-- Computable internal `ZMod 2`-superspace decomposition on `L₁ × L₂` induced by `ℒ₁` and `ℒ₂`.
-/
instance instDecompositionProdGradingSum [DirectSum.Decomposition ℒ₁]
    [DirectSum.Decomposition ℒ₂] : DirectSum.Decomposition (prodGradingSum ℒ₁ ℒ₂) :=
  let p (i : ZMod 2) : (L₁ × L₂) →ₗ[R] ↥(prodGradingSum ℒ₁ ℒ₂ i) :=
    ((proj ℒ₁ i).prodMap (proj ℒ₂ i)).codRestrict (prodGradingSum ℒ₁ ℒ₂ i) fun _ ↦
      ⟨proj_mem ℒ₁ i _, proj_mem ℒ₂ i _⟩
  DirectSum.Decomposition.ofLinearMap (prodGradingSum ℒ₁ ℒ₂)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodGradingSum ℒ₁ ℒ₂ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodGradingSum ℒ₁ ℒ₂ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact Prod.ext (proj_zero_add_proj_one ℒ₁ x.1) (proj_zero_add_proj_one ℒ₂ x.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases (mem_prodGradingSum_iff ℒ₁ ℒ₂).mp y.2 with ⟨hy₁, hy₂⟩
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 (y : L₁ × L₂) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same ℒ₁ hy₁) (proj_of_mem_same ℒ₂ hy₂)
        have h1 : p 1 (y : L₁ × L₂) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne ℒ₁ hy₁ (by decide)) (proj_of_mem_ne ℒ₂ hy₂ (by decide))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 (y : L₁ × L₂) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne ℒ₁ hy₁ (by decide)) (proj_of_mem_ne ℒ₂ hy₂ (by decide))
        have h1 : p 1 (y : L₁ × L₂) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same ℒ₁ hy₁) (proj_of_mem_same ℒ₂ hy₂)
        rw [h0, h1, map_zero, zero_add])

@[simp, grind =]
theorem proj_prodGradingSum [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    (i : ZMod 2) (x : L₁ × L₂) :
    proj (prodGradingSum ℒ₁ ℒ₂) i x = (proj ℒ₁ i x.1, proj ℒ₂ i x.2) := by
  have hsum : (proj ℒ₁ 0 x.1, proj ℒ₂ 0 x.2) + (proj ℒ₁ 1 x.1, proj ℒ₂ 1 x.2) = x :=
    Prod.ext (proj_zero_add_proj_one ℒ₁ x.1) (proj_zero_add_proj_one ℒ₂ x.2)
  have h0 : (proj ℒ₁ 0 x.1, proj ℒ₂ 0 x.2) ∈ prodGradingSum ℒ₁ ℒ₂ 0 :=
    ⟨proj_mem ℒ₁ 0 x.1, proj_mem ℒ₂ 0 x.2⟩
  have h1 : (proj ℒ₁ 1 x.1, proj ℒ₂ 1 x.2) ∈ prodGradingSum ℒ₁ ℒ₂ 1 :=
    ⟨proj_mem ℒ₁ 1 x.1, proj_mem ℒ₂ 1 x.2⟩
  conv_lhs => rw [← hsum]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

private lemma coe_units_smul_prod {u : ℤˣ} (a : L₁) (b : L₂) :
    u • (a, b) = (u • a, u • b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Direct sum `L₁ × L₂` of two Hom-Lie superalgebras `(L₁, ℒ₁)` and `(L₂, ℒ₂)` over `R`. -/
@[expose, instance_reducible]
def prod [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] :
    HomLieSuperalgebra R (prodGradingSum ℒ₁ ℒ₂) where
  bracket := LinearMap.mk₂ R
    (fun x y ↦ (bracket ℒ₁ x.1 y.1, bracket ℒ₂ x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  twist := (twist ℒ₁).prodMap (twist ℒ₂)
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    ⟨bracket_mem_grading hx.1 hy.1, bracket_mem_grading hx.2 hy.2⟩
  twist_mem_grading := fun {_ _} hx ↦ ⟨twist_mem_grading hx.1, twist_mem_grading hx.2⟩
  bracket_skew := fun {i j x y} hx hy ↦ by
    change (bracket ℒ₁ x.1 y.1, bracket ℒ₂ x.2 y.2) =
      -(koszulSign i j • (bracket ℒ₁ y.1 x.1, bracket ℒ₂ y.2 x.2))
    rw [coe_units_smul_prod, Prod.neg_mk]
    exact Prod.ext (bracket_skew hx.1 hy.1) (bracket_skew hx.2 hy.2)
  bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ by
    change koszulSign i k • (bracket ℒ₁ (twist ℒ₁ x.1) (bracket ℒ₁ y.1 z.1),
          bracket ℒ₂ (twist ℒ₂ x.2) (bracket ℒ₂ y.2 z.2)) +
        koszulSign k j • (bracket ℒ₁ (twist ℒ₁ z.1) (bracket ℒ₁ x.1 y.1),
          bracket ℒ₂ (twist ℒ₂ z.2) (bracket ℒ₂ x.2 y.2)) +
        koszulSign j i • (bracket ℒ₁ (twist ℒ₁ y.1) (bracket ℒ₁ z.1 x.1),
          bracket ℒ₂ (twist ℒ₂ y.2) (bracket ℒ₂ z.2 x.2)) = 0
    rw [coe_units_smul_prod, coe_units_smul_prod, coe_units_smul_prod]
    exact Prod.ext (bracket_homJacobi hx.1 hy.1 hz.1) (bracket_homJacobi hx.2 hy.2 hz.2)

@[simp, grind =]
theorem prod_bracket_apply [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] (x y : L₁ × L₂) :
    (prod ℒ₁ ℒ₂).bracket x y = (bracket ℒ₁ x.1 y.1, bracket ℒ₂ x.2 y.2) := rfl

@[simp, grind =]
theorem prod_twist_apply [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] (x : L₁ × L₂) :
    (prod ℒ₁ ℒ₂).twist x = (twist ℒ₁ x.1, twist ℒ₂ x.2) := rfl

section DirectSumMorphisms

variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- Left canonical inclusion `L₁ → L₁ × L₂` as a Hom-Lie superalgebra morphism. -/
@[expose]
def inlHom : let _ := prod ℒ₁ ℒ₂; Hom ℒ₁ (prodGradingSum ℒ₁ ℒ₂) :=
  let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.inl R L₁ L₂
    map_mem_grading' := fun {_ _} hx ↦ ⟨hx, zero_mem _⟩
    map_bracket' := fun _ _ ↦ Prod.ext rfl (by simp)
    map_twist' := fun _ ↦ Prod.ext rfl (by simp) }

/-- Right canonical inclusion `L₂ → L₁ × L₂` as a Hom-Lie superalgebra morphism. -/
@[expose]
def inrHom : let _ := prod ℒ₁ ℒ₂; Hom ℒ₂ (prodGradingSum ℒ₁ ℒ₂) :=
  let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.inr R L₁ L₂
    map_mem_grading' := fun {_ _} hx ↦ ⟨zero_mem _, hx⟩
    map_bracket' := fun _ _ ↦ Prod.ext (by simp) rfl
    map_twist' := fun _ ↦ Prod.ext (by simp) rfl }

/-- First canonical projection `L₁ × L₂ → L₁` as a Hom-Lie superalgebra morphism. -/
@[expose]
def fstHom : let _ := prod ℒ₁ ℒ₂; Hom (prodGradingSum ℒ₁ ℒ₂) ℒ₁ :=
  let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.fst R L₁ L₂
    map_mem_grading' := fun {_ _} hx ↦ hx.1
    map_bracket' := fun _ _ ↦ rfl
    map_twist' := fun _ ↦ rfl }

/-- Second canonical projection `L₁ × L₂ → L₂` as a Hom-Lie superalgebra morphism. -/
@[expose]
def sndHom : let _ := prod ℒ₁ ℒ₂; Hom (prodGradingSum ℒ₁ ℒ₂) ℒ₂ :=
  let _ := prod ℒ₁ ℒ₂
  { toLinearMap := LinearMap.snd R L₁ L₂
    map_mem_grading' := fun {_ _} hx ↦ hx.2
    map_bracket' := fun _ _ ↦ rfl
    map_twist' := fun _ ↦ rfl }

@[simp, grind =]
theorem inlHom_apply (x : L₁) : inlHom ℒ₁ ℒ₂ x = (x, 0) := rfl

@[simp, grind =]
theorem inrHom_apply (y : L₂) : inrHom ℒ₁ ℒ₂ y = (0, y) := rfl

@[simp, grind =]
theorem fstHom_apply (x : L₁ × L₂) : fstHom ℒ₁ ℒ₂ x = x.1 := rfl

@[simp, grind =]
theorem sndHom_apply (x : L₁ × L₂) : sndHom ℒ₁ ℒ₂ x = x.2 := rfl

theorem isMultiplicative_prod_iff :
    (let _ := prod ℒ₁ ℒ₂; IsMultiplicative R (prodGradingSum ℒ₁ ℒ₂)) ↔
      IsMultiplicative R ℒ₁ ∧ IsMultiplicative R ℒ₂ := by
  let _ := prod ℒ₁ ℒ₂
  simp only [isMultiplicative_iff]
  refine ⟨fun h ↦ ⟨fun x₁ y₁ ↦ congrArg Prod.fst (h (x₁, 0) (y₁, 0)),
      fun x₂ y₂ ↦ congrArg Prod.snd (h (0, x₂) (0, y₂))⟩,
    fun ⟨h₁, h₂⟩ x y ↦ Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)⟩

theorem isRegular_prod_iff :
    (let _ := prod ℒ₁ ℒ₂; IsRegular R (prodGradingSum ℒ₁ ℒ₂)) ↔
      IsRegular R ℒ₁ ∧ IsRegular R ℒ₂ := by
  let _ := prod ℒ₁ ℒ₂
  rw [isRegular_iff, isMultiplicative_prod_iff, isRegular_iff, isRegular_iff]
  refine ⟨fun ⟨⟨hm₁, hm₂⟩, hinj, hsurj⟩ ↦ ⟨⟨hm₁, fun x₁ y₁ hxy ↦ ?_, fun y₁ ↦ ?_⟩,
      ⟨hm₂, fun x₂ y₂ hxy ↦ ?_, fun y₂ ↦ ?_⟩⟩,
    fun ⟨⟨hm₁, hinj₁, hsurj₁⟩, ⟨hm₂, hinj₂, hsurj₂⟩⟩ ↦ ⟨⟨hm₁, hm₂⟩,
      fun x y hxy ↦ Prod.ext (hinj₁ (congrArg Prod.fst hxy)) (hinj₂ (congrArg Prod.snd hxy)),
      fun y ↦ ?_⟩⟩
  · have hpair : twist (prodGradingSum ℒ₁ ℒ₂) (x₁, (0 : L₂)) =
        twist (prodGradingSum ℒ₁ ℒ₂) (y₁, (0 : L₂)) := by
      simpa only [prod_twist_apply, map_zero] using Prod.ext hxy (rfl : (0 : L₂) = 0)
    exact congrArg Prod.fst (hinj hpair)
  · obtain ⟨⟨x₁, _⟩, hx⟩ := hsurj (y₁, 0)
    exact ⟨x₁, congrArg Prod.fst hx⟩
  · have hpair : twist (prodGradingSum ℒ₁ ℒ₂) ((0 : L₁), x₂) =
        twist (prodGradingSum ℒ₁ ℒ₂) ((0 : L₁), y₂) := by
      simpa only [prod_twist_apply, map_zero] using Prod.ext (rfl : (0 : L₁) = 0) hxy
    exact congrArg Prod.snd (hinj hpair)
  · obtain ⟨⟨_, x₂⟩, hx⟩ := hsurj (0, y₂)
    exact ⟨x₂, congrArg Prod.snd hx⟩
  · obtain ⟨x₁, hx₁⟩ := hsurj₁ y.1
    obtain ⟨x₂, hx₂⟩ := hsurj₂ y.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

theorem isAbelian_prod_iff :
    (let _ := prod ℒ₁ ℒ₂; IsAbelian R (prodGradingSum ℒ₁ ℒ₂)) ↔
      IsAbelian R ℒ₁ ∧ IsAbelian R ℒ₂ := by
  let _ := prod ℒ₁ ℒ₂
  simp only [isAbelian_iff]
  refine ⟨fun h ↦ ⟨fun x₁ y₁ ↦ congrArg Prod.fst (h (x₁, 0) (y₁, 0)),
      fun x₂ y₂ ↦ congrArg Prod.snd (h (0, x₂) (0, y₂))⟩,
    fun ⟨h₁, h₂⟩ x y ↦ Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)⟩

/-- Center of a direct sum splits componentwise: `Z(L₁ × L₂) = Z(L₁) × Z(L₂)`. -/
theorem centerSubmodule_prod :
    let _ := prod ℒ₁ ℒ₂
    centerSubmodule (prodGradingSum ℒ₁ ℒ₂) =
      (centerSubmodule ℒ₁).prod (centerSubmodule ℒ₂) := by
  let _ := prod ℒ₁ ℒ₂
  ext ⟨x₁, x₂⟩
  simp only [mem_centerSubmodule_iff, Submodule.mem_prod, prod_bracket_apply, Prod.ext_iff]
  refine ⟨fun h ↦ ⟨fun y₁ ↦ (h (y₁, 0)).1, fun y₂ ↦ (h (0, y₂)).2⟩,
    fun ⟨h₁, h₂⟩ ⟨y₁, y₂⟩ ↦ ⟨h₁ y₁, h₂ y₂⟩⟩

/-- Derived submodule of a direct sum splits componentwise: `(L₁ × L₂)' = L₁' × L₂'`. -/
theorem derivedSubmodule_prod :
    let _ := prod ℒ₁ ℒ₂
    derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) =
      (derivedSubmodule ℒ₁).prod (derivedSubmodule ℒ₂) := by
  let _ := prod ℒ₁ ℒ₂
  refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun x y ↦
      ⟨bracket_mem_derivedSubmodule ℒ₁ x.1 y.1, bracket_mem_derivedSubmodule ℒ₂ x.2 y.2⟩) ?_
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  have hfst : (z₁, (0 : L₂)) ∈ derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) := by
    have hle : derivedSubmodule ℒ₁ ≤
        (derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)).comap (LinearMap.inl R L₁ L₂) := by
      rw [derivedSubmodule_le_iff]
      intro a b
      rw [Submodule.mem_comap, LinearMap.inl_apply]
      simpa only [prod_bracket_apply, map_zero, LinearMap.zero_apply] using
        bracket_mem_derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) (a, 0) (b, 0)
    exact hle hz₁
  have hsnd : ((0 : L₁), z₂) ∈ derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) := by
    have hle : derivedSubmodule ℒ₂ ≤
        (derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)).comap (LinearMap.inr R L₁ L₂) := by
      rw [derivedSubmodule_le_iff]
      intro a b
      rw [Submodule.mem_comap, LinearMap.inr_apply]
      simpa only [prod_bracket_apply, map_zero, LinearMap.zero_apply] using
        bracket_mem_derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) (0, a) (0, b)
    exact hle hz₂
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ hfst hsnd

/-- When `L₂` is abelian and both `L₁`, `L₂` are regular, the first projection induces an
isomorphism `(L₁ × L₂) ⧸ Z(L₁ × L₂) ≃ L₁ ⧸ Z(L₁)`. -/
@[expose]
noncomputable def prodQuotCenterEquiv [IsRegular R ℒ₁] [IsRegular R ℒ₂] [IsAbelian R ℒ₂] :
    let _ := prod ℒ₁ ℒ₂
    let _ := (isRegular_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
    let hZp := isHomIdeal_centerSubmodule (prodGradingSum ℒ₁ ℒ₂)
      (twist_surjective (prodGradingSum ℒ₁ ℒ₂))
    let hZ₁ := isHomIdeal_centerSubmodule ℒ₁ (twist_surjective ℒ₁)
    let _ := decompositionQuotGrading (prodGradingSum ℒ₁ ℒ₂) hZp.graded
    let _ := decompositionQuotGrading ℒ₁ hZ₁.graded
    let _ := quotient (prodGradingSum ℒ₁ ℒ₂) hZp
    let _ := quotient ℒ₁ hZ₁
    Equiv (quotGrading (prodGradingSum ℒ₁ ℒ₂) (centerSubmodule (prodGradingSum ℒ₁ ℒ₂)))
      (quotGrading ℒ₁ (centerSubmodule ℒ₁)) :=
  let _ := prod ℒ₁ ℒ₂
  let _ := (isRegular_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
  let hZp := isHomIdeal_centerSubmodule (prodGradingSum ℒ₁ ℒ₂)
    (twist_surjective (prodGradingSum ℒ₁ ℒ₂))
  let hZ₁ := isHomIdeal_centerSubmodule ℒ₁ (twist_surjective ℒ₁)
  let _ := decompositionQuotGrading (prodGradingSum ℒ₁ ℒ₂) hZp.graded
  let _ := decompositionQuotGrading ℒ₁ hZ₁.graded
  let _ := quotient (prodGradingSum ℒ₁ ℒ₂) hZp
  let _ := quotient ℒ₁ hZ₁
  let q₁ : Hom ℒ₁ (quotGrading ℒ₁ (centerSubmodule ℒ₁)) := mkHom ℒ₁ hZ₁
  let compHom : Hom (prodGradingSum ℒ₁ ℒ₂) (quotGrading ℒ₁ (centerSubmodule ℒ₁)) :=
    q₁.comp (fstHom ℒ₁ ℒ₂)
  have hker : LinearMap.ker (compHom : (L₁ × L₂) →ₗ[R] (L₁ ⧸ centerSubmodule ℒ₁)) =
      centerSubmodule (prodGradingSum ℒ₁ ℒ₂) := by
    rw [centerSubmodule_prod, (isAbelian_iff_centerSubmodule_eq_top ℒ₂).mp inferInstance]
    ext ⟨x₁, x₂⟩
    simp only [compHom, q₁, LinearMap.mem_ker, Hom.coe_toLinearMap, Hom.comp_apply,
      mkHom_apply, fstHom_apply, Submodule.mem_prod, Submodule.mem_top, and_true]
    exact Submodule.Quotient.mk_eq_zero _
  let bar : Hom (quotGrading (prodGradingSum ℒ₁ ℒ₂) (centerSubmodule (prodGradingSum ℒ₁ ℒ₂)))
      (quotGrading ℒ₁ (centerSubmodule ℒ₁)) :=
    liftHom compHom hZp (hker ▸ le_refl _)
  Equiv.ofBijective bar
    ⟨fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := (centerSubmodule (prodGradingSum ℒ₁ ℒ₂)).mkQ_surjective a
      obtain ⟨y, rfl⟩ := (centerSubmodule (prodGradingSum ℒ₁ ℒ₂)).mkQ_surjective b
      exact (Submodule.Quotient.eq _).mpr <| by
        rw [← hker, LinearMap.mem_ker]
        change compHom (x - y) = 0
        rw [map_sub]
        have hab' : compHom x = compHom y := by
          simpa only [bar, liftHom_mk] using hab
        exact sub_eq_zero.mpr hab',
     fun q ↦ by
      obtain ⟨x₁, rfl⟩ := (centerSubmodule ℒ₁).mkQ_surjective q
      exact ⟨(centerSubmodule (prodGradingSum ℒ₁ ℒ₂)).mkQ (x₁, 0),
        liftHom_mk compHom hZp _ (x₁, 0)⟩⟩

theorem prodQuotCenterEquiv_mk [IsRegular R ℒ₁] [IsRegular R ℒ₂] [IsAbelian R ℒ₂]
    (x : L₁ × L₂) :
    let _ := prod ℒ₁ ℒ₂
    let _ := (isRegular_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
    let hZp := isHomIdeal_centerSubmodule (prodGradingSum ℒ₁ ℒ₂)
      (twist_surjective (prodGradingSum ℒ₁ ℒ₂))
    let hZ₁ := isHomIdeal_centerSubmodule ℒ₁ (twist_surjective ℒ₁)
    let _ := decompositionQuotGrading (prodGradingSum ℒ₁ ℒ₂) hZp.graded
    let _ := decompositionQuotGrading ℒ₁ hZ₁.graded
    let _ := quotient (prodGradingSum ℒ₁ ℒ₂) hZp
    let _ := quotient ℒ₁ hZ₁
    prodQuotCenterEquiv ℒ₁ ℒ₂
      ((centerSubmodule (prodGradingSum ℒ₁ ℒ₂)).mkQ x) = (centerSubmodule ℒ₁).mkQ x.1 := rfl

/-- When `L₂` is abelian, the first projection induces `(L₁ × L₂)' ≃ L₁'` whenever both `L₁` and
`L₂` are multiplicative. -/
@[expose]
noncomputable def prodDerivedEquiv [IsMultiplicative R ℒ₁] [IsMultiplicative R ℒ₂]
    [IsAbelian R ℒ₂] :
    let _ := prod ℒ₁ ℒ₂
    let _ := (isMultiplicative_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
    let hDp := isHomIdeal_derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)
    let hD₁ := isHomIdeal_derivedSubmodule ℒ₁
    let _ := decompositionSubGrading (prodGradingSum ℒ₁ ℒ₂) hDp.graded
    let _ := decompositionSubGrading ℒ₁ hD₁.graded
    let _ := subalgebra (prodGradingSum ℒ₁ ℒ₂) hDp.isHomSubalgebra
    let _ := subalgebra ℒ₁ hD₁.isHomSubalgebra
    Equiv (subGrading (prodGradingSum ℒ₁ ℒ₂) (derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)))
      (subGrading ℒ₁ (derivedSubmodule ℒ₁)) :=
  let _ := prod ℒ₁ ℒ₂
  let _ := (isMultiplicative_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
  let hDp := isHomIdeal_derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)
  let hD₁ := isHomIdeal_derivedSubmodule ℒ₁
  let _ := decompositionSubGrading (prodGradingSum ℒ₁ ℒ₂) hDp.graded
  let _ := decompositionSubGrading ℒ₁ hD₁.graded
  let _ := subalgebra (prodGradingSum ℒ₁ ℒ₂) hDp.isHomSubalgebra
  let _ := subalgebra ℒ₁ hD₁.isHomSubalgebra
  have hD₂ : derivedSubmodule ℒ₂ = ⊥ := (isAbelian_iff_derivedSubmodule_eq_bot ℒ₂).mp inferInstance
  let f : Hom (subGrading (prodGradingSum ℒ₁ ℒ₂) (derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)))
      (subGrading ℒ₁ (derivedSubmodule ℒ₁)) :=
    { toLinearMap := (fstHom ℒ₁ ℒ₂ : (L₁ × L₂) →ₗ[R] L₁).restrict fun x hx ↦ by
        have hmem : x ∈ (derivedSubmodule ℒ₁).prod (derivedSubmodule ℒ₂) :=
          (derivedSubmodule_prod ℒ₁ ℒ₂) ▸ hx
        exact hmem.1
      map_mem_grading' := fun {_ x} hx ↦ hx.1
      map_bracket' := fun _ _ ↦ Subtype.ext rfl
      map_twist' := fun _ ↦ Subtype.ext rfl }
  Equiv.ofBijective f
    ⟨fun x y hxy ↦ by
      have hx_mem : (x : L₁ × L₂) ∈ (derivedSubmodule ℒ₁).prod ⊥ := by
        rw [← hD₂, ← derivedSubmodule_prod ℒ₁ ℒ₂]; exact x.2
      have hy_mem : (y : L₁ × L₂) ∈ (derivedSubmodule ℒ₁).prod ⊥ := by
        rw [← hD₂, ← derivedSubmodule_prod ℒ₁ ℒ₂]; exact y.2
      have hx2 : (x : L₁ × L₂).2 = 0 := hx_mem.2
      have hy2 : (y : L₁ × L₂).2 = 0 := hy_mem.2
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hxy) (hx2.trans hy2.symm)),
     fun ⟨x₁, hx₁⟩ ↦ by
      have hmem : (x₁, (0 : L₂)) ∈ derivedSubmodule (prodGradingSum ℒ₁ ℒ₂) := by
        rw [derivedSubmodule_prod]; exact ⟨hx₁, zero_mem _⟩
      exact ⟨⟨(x₁, 0), hmem⟩, Subtype.ext rfl⟩⟩

theorem coe_prodDerivedEquiv_apply [IsMultiplicative R ℒ₁] [IsMultiplicative R ℒ₂]
    [IsAbelian R ℒ₂] :
    let _ := prod ℒ₁ ℒ₂
    let _ := (isMultiplicative_prod_iff ℒ₁ ℒ₂).mpr ⟨inferInstance, inferInstance⟩
    ∀ x : ↥(derivedSubmodule (prodGradingSum ℒ₁ ℒ₂)),
      (prodDerivedEquiv ℒ₁ ℒ₂ x : L₁) = (x : L₁ × L₂).1 := fun _ ↦ rfl

end DirectSumMorphisms

end DirectSum

end PaperLib.Superalgebra.HomLieSuperalgebra
