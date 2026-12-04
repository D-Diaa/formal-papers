module

public import PaperLib.Algebra.Lie.HomLieSuperalgebra.Basic

/-!
# Hom-Lie Superalgebra Subalgebras, Ideals, Centralizers, Centers, and Derived Submodules

This module develops substructures of Hom-Lie superalgebras over commutative rings, extending
`PaperLib.Algebra.Lie.HomLieSuperalgebra.Basic`: Hom-subalgebras, Hom-ideals (kernels, ranges,
intersections, and finite sums), centralizers, centers, bracket submodules, derived submodules,
perfectness, and stem Hom-Lie superalgebras, together with twist-invariance and regularity
criteria, isomorphism transfer, and concrete witnesses.

## Main definitions

- `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomSubalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.subalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.subalgebraSubtypeHom`: Hom-subalgebras, their induced
  `HomLieSuperalgebra` structure, and the canonical inclusion morphism.
- `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomIdeal`: Hom-ideals of a Hom-Lie superalgebra.
- `PaperLib.Superalgebra.HomLieSuperalgebra.centralizerSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.centerSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracketSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.derivedSubmodule`: centralizers, center, bracket
  submodules, and derived submodule.
- `PaperLib.Superalgebra.HomLieSuperalgebra.IsPerfect`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsStem`: perfect and stem Hom-Lie superalgebras.
- `PaperLib.Superalgebra.HomLieSuperalgebra.derivedEquiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.centerEquiv`: equivalence transfer on derived ideals
  and centers.
- `PaperLib.Superalgebra.HomLieSuperalgebra.heisenbergOddHomLie`: the `(1 | 2)` odd Heisenberg
  stem Hom-Lie superalgebra witness.

## Main results

- `PaperLib.Superalgebra.HomLieSuperalgebra.isHomIdeal_iff_right`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomIdeal.isHomSubalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomIdeal.ker`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomSubalgebra.range`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomIdeal.iInf`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsHomIdeal.sup`: fundamental closure properties of
  Hom-ideals and Hom-subalgebras.
- `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_subalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_subalgebra`: multiplicativity and regularity
  for Hom-subalgebras.
- `PaperLib.Superalgebra.HomLieSuperalgebra.isHomIdeal_derivedSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.map_twist_derivedSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isHomIdeal_centerSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.map_twist_centerSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_centerSubmodule`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_derivedSubmodule`: twist-invariance and
  regularity of the center and derived ideal.
- `PaperLib.Superalgebra.HomLieSuperalgebra.isPerfect_iff_of_equiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isStem_iff_of_equiv`: equivalence invariance.
- `PaperLib.Superalgebra.HomLieSuperalgebra.heisenbergOddHomLie_props`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.nonSurjCenterNotInvariant`: properties of the odd
  Heisenberg witness and the `R^4` surjectivity-sharpness witness for center twist-invariance.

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

private lemma coe_units_smul {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) (z : ↥S) : ((u • z : ↥S) : L) = u • (z : L) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (S : Submodule R L) (u : ℤˣ) {z : L} (hz : z ∈ S) : u • z ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa
  · simpa using S.neg_mem hz

/-! ### Hom-subalgebras and Hom-ideals -/

section SubalgebraAndIdeal

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]

/-- A submodule `H ≤ L` is a Hom-subalgebra of `(L, ℒ, [·, ·], θ)` if it is graded, closed under
the superbracket, and invariant under the twist endomorphism `twist ℒ`. -/
structure IsHomSubalgebra (H : Submodule R L) : Prop where
  /-- `H` is a graded `R`-submodule of `(L, ℒ)`. -/
  graded : IsGradedSubmodule ℒ H
  /-- `H` is closed under the superbracket. -/
  bracket_mem : ∀ ⦃x y : L⦄, x ∈ H → y ∈ H → bracket ℒ x y ∈ H
  /-- `H` is invariant under the twist endomorphism `twist ℒ`. -/
  twist_mem : ∀ ⦃x : L⦄, x ∈ H → twist ℒ x ∈ H

theorem isHomSubalgebra_iff {H : Submodule R L} :
    IsHomSubalgebra ℒ H ↔
      IsGradedSubmodule ℒ H ∧
        (∀ ⦃x y : L⦄, x ∈ H → y ∈ H → bracket ℒ x y ∈ H) ∧
        (∀ ⦃x : L⦄, x ∈ H → twist ℒ x ∈ H) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A submodule `I ≤ L` is a Hom-ideal of `(L, ℒ, [·, ·], θ)` if it is graded, closed under
brackets against arbitrary elements of `L`, and invariant under `twist ℒ`. -/
structure IsHomIdeal (I : Submodule R L) : Prop where
  /-- `I` is a graded `R`-submodule of `(L, ℒ)`. -/
  graded : IsGradedSubmodule ℒ I
  /-- `[I, L] ⊆ I`. -/
  bracket_mem_left : ∀ ⦃x y : L⦄, x ∈ I → bracket ℒ x y ∈ I
  /-- `I` is invariant under the twist endomorphism `twist ℒ`. -/
  twist_mem : ∀ ⦃x : L⦄, x ∈ I → twist ℒ x ∈ I

theorem isHomIdeal_iff {I : Submodule R L} :
    IsHomIdeal ℒ I ↔
      IsGradedSubmodule ℒ I ∧
        (∀ ⦃x y : L⦄, x ∈ I → bracket ℒ x y ∈ I) ∧
        (∀ ⦃x : L⦄, x ∈ I → twist ℒ x ∈ I) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A graded submodule `I ≤ L` satisfies `[x, y] ∈ I` for all `x ∈ I, y ∈ L` if and only if
`[y, x] ∈ I` for all `y ∈ L, x ∈ I`. -/
theorem bracket_mem_left_iff_right {I : Submodule R L} (hI : IsGradedSubmodule ℒ I) :
    (∀ ⦃x y : L⦄, x ∈ I → bracket ℒ x y ∈ I) ↔
      (∀ ⦃x y : L⦄, y ∈ I → bracket ℒ x y ∈ I) := by
  refine ⟨fun hL x y hy ↦ ?_, fun hR x y hx ↦ ?_⟩
  · have hhom (i j : ZMod 2) :
        bracket ℒ (proj ℒ i x) (proj ℒ j y) ∈ I := by
      rw [bracket_skew (proj_mem ℒ i x) (proj_mem ℒ j y)]
      exact I.neg_mem (units_smul_mem I _ (hL (hI j y hy)))
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    exact I.add_mem (I.add_mem (hhom 0 0) (hhom 1 0)) (I.add_mem (hhom 0 1) (hhom 1 1))
  · have hhom (i j : ZMod 2) :
        bracket ℒ (proj ℒ i x) (proj ℒ j y) ∈ I := by
      rw [bracket_skew (proj_mem ℒ i x) (proj_mem ℒ j y)]
      exact I.neg_mem (units_smul_mem I _ (hR (hI i x hx)))
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    exact I.add_mem (I.add_mem (hhom 0 0) (hhom 1 0)) (I.add_mem (hhom 0 1) (hhom 1 1))

/-- Characterization of Hom-ideals via right-sided bracket absorption `[L, I] ⊆ I`. -/
theorem isHomIdeal_iff_right {I : Submodule R L} :
    IsHomIdeal ℒ I ↔
      IsGradedSubmodule ℒ I ∧
        (∀ ⦃x y : L⦄, y ∈ I → bracket ℒ x y ∈ I) ∧
        (∀ ⦃x : L⦄, x ∈ I → twist ℒ x ∈ I) :=
  ⟨fun h ↦ ⟨h.1, (bracket_mem_left_iff_right ℒ h.1).mp h.2, h.3⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, (bracket_mem_left_iff_right ℒ h₁).mpr h₂, h₃⟩⟩

/-- Right-sided bracket absorption `[x, y] ∈ I` for `y ∈ I` when `I` is a Hom-ideal. -/
theorem IsHomIdeal.bracket_mem_right {I : Submodule R L} (hI : IsHomIdeal ℒ I)
    {x y : L} (hy : y ∈ I) : bracket ℒ x y ∈ I :=
  (isHomIdeal_iff_right ℒ).mp hI |>.2.1 hy

/-- Every Hom-ideal of `L` is in particular a Hom-subalgebra of `L`. -/
theorem IsHomIdeal.isHomSubalgebra {I : Submodule R L} (hI : IsHomIdeal ℒ I) :
    IsHomSubalgebra ℒ I where
  graded := hI.graded
  bracket_mem := fun _ _ hx _ ↦ hI.bracket_mem_left hx
  twist_mem := hI.twist_mem

/-- The bottom submodule `⊥` is a Hom-ideal. -/
theorem isHomIdeal_bot : IsHomIdeal ℒ ⊥ where
  graded := fun _ _ hx ↦ by simp_all
  bracket_mem_left := fun x _ hx ↦ by simp only [Submodule.mem_bot] at hx ⊢; simp [hx]
  twist_mem := fun x hx ↦ by simp only [Submodule.mem_bot] at hx ⊢; simp [hx]

/-- The top submodule `⊤` is a Hom-ideal. -/
theorem isHomIdeal_top : IsHomIdeal ℒ ⊤ where
  graded := fun _ _ _ ↦ trivial
  bracket_mem_left := fun _ _ _ ↦ trivial
  twist_mem := fun _ _ ↦ trivial

/-- An arbitrary intersection of Hom-ideals is a Hom-ideal. -/
theorem IsHomIdeal.iInf {ι : Sort*} {I : ι → Submodule R L}
    (hI : ∀ a, IsHomIdeal ℒ (I a)) : IsHomIdeal ℒ (⨅ a, I a) where
  graded := fun i x hx ↦ (Submodule.mem_iInf I).mpr fun a ↦
    (hI a).graded i x ((Submodule.mem_iInf I).mp hx a)
  bracket_mem_left := fun _ _ hx ↦ (Submodule.mem_iInf I).mpr fun a ↦
    (hI a).bracket_mem_left ((Submodule.mem_iInf I).mp hx a)
  twist_mem := fun _ hx ↦ (Submodule.mem_iInf I).mpr fun a ↦
    (hI a).twist_mem ((Submodule.mem_iInf I).mp hx a)

/-- The sum `I ⊔ J` of two Hom-ideals is a Hom-ideal. -/
theorem IsHomIdeal.sup {I J : Submodule R L} (hI : IsHomIdeal ℒ I) (hJ : IsHomIdeal ℒ J) :
    IsHomIdeal ℒ (I ⊔ J) where
  graded := fun i x hx ↦ by
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨proj ℒ i a, hI.graded i a ha, proj ℒ i b, hJ.graded i b hb, (map_add _ _ _).symm⟩
  bracket_mem_left := fun x y hx ↦ by
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨bracket ℒ a y, hI.bracket_mem_left ha, bracket ℒ b y, hJ.bracket_mem_left hb,
      (LinearMap.add_apply (bracket ℒ a) (bracket ℒ b) y).symm.trans
        (congrArg (fun f ↦ f y) ((bracket ℒ).map_add a b).symm)⟩
  twist_mem := fun x hx ↦ by
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨twist ℒ a, hI.twist_mem ha, twist ℒ b, hJ.twist_mem hb, (map_add _ _ _).symm⟩

/-- Induced `HomLieSuperalgebra` structure on any Hom-subalgebra `H ≤ L` equipped with
`subGrading ℒ H`. -/
@[expose, instance_reducible]
def subalgebra {H : Submodule R L} (hH : IsHomSubalgebra ℒ H) :
    let _ := decompositionSubGrading ℒ hH.graded
    HomLieSuperalgebra R (subGrading ℒ H) :=
  let _ := decompositionSubGrading ℒ hH.graded
  { bracket := LinearMap.mk₂ R (fun x y ↦ ⟨bracket ℒ x y, hH.bracket_mem x.2 y.2⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
    twist := (twist ℒ).restrict hH.twist_mem
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ bracket_mem_grading (ℒ := ℒ) hx hy
    twist_mem_grading := fun {_ _} hx ↦ twist_mem_grading (ℒ := ℒ) hx
    bracket_skew := fun {i j x y} hx hy ↦ Subtype.ext <| by
      change bracket ℒ (x : L) (y : L) =
        -((koszulSign i j • (⟨bracket ℒ (y : L) (x : L),
            hH.bracket_mem y.2 x.2⟩ : ↥H) : ↥H) : L)
      rw [coe_units_smul]
      exact bracket_skew hx hy
    bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ Subtype.ext <| by
      change ((koszulSign i k •
            (⟨bracket ℒ (twist ℒ (x : L)) (bracket ℒ (y : L) (z : L)),
              hH.bracket_mem (hH.twist_mem x.2) (hH.bracket_mem y.2 z.2)⟩ : ↥H) : ↥H) : L) +
          ((koszulSign k j •
            (⟨bracket ℒ (twist ℒ (z : L)) (bracket ℒ (x : L) (y : L)),
              hH.bracket_mem (hH.twist_mem z.2) (hH.bracket_mem x.2 y.2)⟩ : ↥H) : ↥H) : L) +
          ((koszulSign j i •
            (⟨bracket ℒ (twist ℒ (y : L)) (bracket ℒ (z : L) (x : L)),
              hH.bracket_mem (hH.twist_mem y.2) (hH.bracket_mem z.2 x.2)⟩ : ↥H) : ↥H) : L) = 0
      rw [coe_units_smul, coe_units_smul, coe_units_smul]
      exact bracket_homJacobi hx hy hz }

@[simp, grind =]
theorem coe_subalgebra_bracket {H : Submodule R L} (hH : IsHomSubalgebra ℒ H) (x y : ↥H) :
    ((subalgebra ℒ hH).bracket x y : L) = bracket ℒ (x : L) (y : L) := rfl

@[simp, grind =]
theorem coe_subalgebra_twist {H : Submodule R L} (hH : IsHomSubalgebra ℒ H) (x : ↥H) :
    ((subalgebra ℒ hH).twist x : L) = twist ℒ (x : L) := rfl

/-- The canonical inclusion `H.subtype` viewed as a `Hom` from `subalgebra ℒ hH` into `ℒ`. -/
@[expose]
def subalgebraSubtypeHom {H : Submodule R L} (hH : IsHomSubalgebra ℒ H) :
    let _ := decompositionSubGrading ℒ hH.graded
    let _ := subalgebra ℒ hH
    Hom (subGrading ℒ H) ℒ :=
  let _ := decompositionSubGrading ℒ hH.graded
  let _ := subalgebra ℒ hH
  { toLinearMap := H.subtype
    map_mem_grading' := fun {_ _} hx ↦ hx
    map_bracket' := fun _ _ ↦ rfl
    map_twist' := fun _ ↦ rfl }

@[simp, grind =]
theorem subalgebraSubtypeHom_apply {H : Submodule R L} (hH : IsHomSubalgebra ℒ H) (x : ↥H) :
    subalgebraSubtypeHom ℒ hH x = (x : L) := rfl

/-- Every Hom-subalgebra of a multiplicative Hom-Lie superalgebra is multiplicative. -/
theorem isMultiplicative_subalgebra {H : Submodule R L} (hH : IsHomSubalgebra ℒ H)
    [IsMultiplicative R ℒ] :
    let _ := decompositionSubGrading ℒ hH.graded
    let _ := subalgebra ℒ hH
    IsMultiplicative R (subGrading ℒ H) := by
  let _ := decompositionSubGrading ℒ hH.graded
  let _ := subalgebra ℒ hH
  exact ⟨fun x y ↦ Subtype.ext (IsMultiplicative.map_bracket (x : L) (y : L))⟩

/-- A Hom-subalgebra `H` of a regular Hom-Lie superalgebra `L` is regular whenever
`Submodule.map (twist ℒ) H = H` (equivalently `H` is surjective under `(twist ℒ)|_H`). -/
theorem isRegular_subalgebra {H : Submodule R L} (hH : IsHomSubalgebra ℒ H)
    [IsRegular R ℒ] (hsurj : Submodule.map (twist ℒ) H = H) :
    let _ := decompositionSubGrading ℒ hH.graded
    let _ := subalgebra ℒ hH
    IsRegular R (subGrading ℒ H) := by
  let _ := decompositionSubGrading ℒ hH.graded
  let _ := subalgebra ℒ hH
  refine
    { toIsMultiplicative := isMultiplicative_subalgebra ℒ hH
      bijective_twist := ⟨fun x y hxy ↦ Subtype.ext (twist_injective ℒ (congrArg Subtype.val hxy)),
        fun ⟨y, hy⟩ ↦ ?_⟩ }
  have hy' : y ∈ Submodule.map (twist ℒ) H := hsurj.symm ▸ hy
  rcases Submodule.mem_map.mp hy' with ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

end SubalgebraAndIdeal

section MorphismSubstructures

variable {R L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- The kernel of any Hom-Lie superalgebra homomorphism is a Hom-ideal of the domain. -/
theorem IsHomIdeal.ker (f : Hom ℒ₁ ℒ₂) : IsHomIdeal ℒ₁ (LinearMap.ker (f : L₁ →ₗ[R] L₂)) where
  graded := fun i x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    change f (proj ℒ₁ i x) = 0
    have hfx : f x = 0 := hx
    rw [← f.map_proj i x, hfx, map_zero]
  bracket_mem_left := fun x y hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    change f (bracket ℒ₁ x y) = 0
    have hfx : f x = 0 := hx
    rw [f.map_bracket, hfx, map_zero, LinearMap.zero_apply]
  twist_mem := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    change f (twist ℒ₁ x) = 0
    have hfx : f x = 0 := hx
    rw [f.map_twist, hfx, map_zero]

/-- The range of any Hom-Lie superalgebra homomorphism is a Hom-subalgebra of the codomain. -/
theorem IsHomSubalgebra.range (f : Hom ℒ₁ ℒ₂) :
    IsHomSubalgebra ℒ₂ (LinearMap.range (f : L₁ →ₗ[R] L₂)) where
  graded := fun i _ ⟨x, hx⟩ ↦ ⟨proj ℒ₁ i x, by
    change f (proj ℒ₁ i x) = proj ℒ₂ i _
    rw [← f.map_proj i x, ← hx]; rfl⟩
  bracket_mem := fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨bracket ℒ₁ x y, by
    change f (bracket ℒ₁ x y) = bracket ℒ₂ _ _
    rw [f.map_bracket, ← hx, ← hy]; rfl⟩
  twist_mem := fun _ ⟨x, hx⟩ ↦ ⟨twist ℒ₁ x, by
    change f (twist ℒ₁ x) = twist ℒ₂ _
    rw [f.map_twist, ← hx]; rfl⟩

end MorphismSubstructures

/-! ### Centralizers, center, bracket submodule, derived submodule, perfect and stem algebras -/

section CenterAndDerived

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]

/-- The centralizer submodule `Z_L(S) = {x ∈ L | ∀ y ∈ S, [x, y] = 0}` of a subset `S ⊆ L`. -/
@[expose]
def centralizerSubmodule (S : Set L) : Submodule R L where
  carrier := {x : L | ∀ y ∈ S, bracket ℒ x y = 0}
  zero_mem' _ _ := by simp
  add_mem' hx₁ hx₂ y hy := by rw [map_add, LinearMap.add_apply, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' r _ hx y hy := by rw [map_smul, LinearMap.smul_apply, hx y hy, smul_zero]

theorem centralizerSubmodule_def (S : Set L) :
    centralizerSubmodule ℒ S =
      { carrier := {x : L | ∀ y ∈ S, bracket ℒ x y = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun hx₁ hx₂ y hy ↦ by
          rw [map_add, LinearMap.add_apply, hx₁ y hy, hx₂ y hy, add_zero]
        smul_mem' := fun r _ hx y hy ↦ by
          rw [map_smul, LinearMap.smul_apply, hx y hy, smul_zero] } := rfl

@[grind =]
theorem mem_centralizerSubmodule_iff {S : Set L} {x : L} :
    x ∈ centralizerSubmodule ℒ S ↔ ∀ y ∈ S, bracket ℒ x y = 0 := Iff.rfl

/-- The centralizer of any graded submodule `S` is a graded submodule of `(L, ℒ)`. -/
theorem isGradedSubmodule_centralizerSubmodule {S : Submodule R L} (hS : IsGradedSubmodule ℒ S) :
    IsGradedSubmodule ℒ (centralizerSubmodule ℒ (S : Set L)) := by
  intro i x hx y hy
  have hhom : ∀ {j : ZMod 2} {w : L}, w ∈ S → w ∈ ℒ j →
      bracket ℒ (proj ℒ i x) w = 0 := fun {j w} hwS hwj ↦ by
    have hsum : bracket ℒ (proj ℒ 0 x) w + bracket ℒ (proj ℒ 1 x) w = 0 := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hx w hwS]
    have h0 := bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 0 x) hwj
    have h1 := bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 1 x) hwj
    have hproj := congrArg (proj ℒ (i + j)) hsum
    rw [map_add, map_zero] at hproj
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hne : (1 : ZMod 2) + j ≠ 0 + j := by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [proj_of_mem_same ℒ h0, proj_of_mem_ne ℒ h1 hne, add_zero] at hproj
    · have hne : (0 : ZMod 2) + j ≠ 1 + j := by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
      rwa [proj_of_mem_ne ℒ h0 hne, proj_of_mem_same ℒ h1, zero_add] at hproj
  rw [← proj_zero_add_proj_one ℒ y, map_add,
    hhom (hS 0 y hy) (proj_mem ℒ 0 y), hhom (hS 1 y hy) (proj_mem ℒ 1 y), add_zero]

/-- The center `Z(L) = {x ∈ L | ∀ y : L, [x, y] = 0}` of a Hom-Lie superalgebra. -/
@[expose]
def centerSubmodule : Submodule R L := centralizerSubmodule ℒ Set.univ

theorem centerSubmodule_def : centerSubmodule ℒ = centralizerSubmodule ℒ Set.univ := rfl

@[grind =]
theorem mem_centerSubmodule_iff {x : L} :
    x ∈ centerSubmodule ℒ ↔ ∀ y : L, bracket ℒ x y = 0 :=
  ⟨fun hx y ↦ hx y trivial, fun hx y _ ↦ hx y⟩

/-- Characterization of `IsAbelian R ℒ` as `centerSubmodule ℒ = ⊤`. -/
theorem isAbelian_iff_centerSubmodule_eq_top : IsAbelian R ℒ ↔ centerSubmodule ℒ = ⊤ := by
  simp only [isAbelian_iff, eq_top_iff, IsConcreteLE.le_iff, Submodule.mem_top, forall_true_left,
    mem_centerSubmodule_iff]

/-- The center `centerSubmodule ℒ` is always a graded submodule. -/
theorem isGradedSubmodule_centerSubmodule : IsGradedSubmodule ℒ (centerSubmodule ℒ) := by
  have htop : IsGradedSubmodule ℒ (⊤ : Submodule R L) := fun _ _ _ ↦ trivial
  simpa only [Submodule.top_coe, ← centerSubmodule_def] using
    isGradedSubmodule_centralizerSubmodule ℒ htop

/-- The bracket submodule `[A, B]` spanned by `[a, b]` for `a ∈ A, b ∈ B`. -/
@[expose]
def bracketSubmodule (A B : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ a ∈ A, ∃ b ∈ B, bracket ℒ a b = z}

theorem bracketSubmodule_def (A B : Submodule R L) :
    bracketSubmodule ℒ A B = Submodule.span R {z | ∃ a ∈ A, ∃ b ∈ B, bracket ℒ a b = z} := rfl

@[grind =]
theorem bracketSubmodule_le_iff {A B T : Submodule R L} :
    bracketSubmodule ℒ A B ≤ T ↔ ∀ a ∈ A, ∀ b ∈ B, bracket ℒ a b ∈ T := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩,
    fun h _ ⟨a, ha, b, hb, hz⟩ ↦ hz ▸ h a ha b hb⟩

theorem bracket_mem_bracketSubmodule {A B : Submodule R L} {a b : L} (ha : a ∈ A) (hb : b ∈ B) :
    bracket ℒ a b ∈ bracketSubmodule ℒ A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- The bracket submodule of two graded submodules is graded. -/
theorem isGradedSubmodule_bracketSubmodule {A B : Submodule R L}
    (hA : IsGradedSubmodule ℒ A) (hB : IsGradedSubmodule ℒ B) :
    IsGradedSubmodule ℒ (bracketSubmodule ℒ A B) := by
  intro i
  change bracketSubmodule ℒ A B ≤ (bracketSubmodule ℒ A B).comap (proj ℒ i)
  rw [bracketSubmodule_le_iff]
  intro a ha b hb
  have hhom : ∀ {p q : ZMod 2} {u v : L}, u ∈ A → v ∈ B → u ∈ ℒ p → v ∈ ℒ q →
      proj ℒ i (bracket ℒ u v) ∈ bracketSubmodule ℒ A B := fun {p q u v} huA hvB hup hvq ↦ by
    by_cases h : p + q = i
    · rw [proj_of_mem_same ℒ (h ▸ bracket_mem_grading hup hvq)]
      exact bracket_mem_bracketSubmodule ℒ huA hvB
    · rw [proj_of_mem_ne ℒ (bracket_mem_grading hup hvq) h]
      exact zero_mem _
  change proj ℒ i (bracket ℒ a b) ∈ bracketSubmodule ℒ A B
  rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
    exact hhom (hA _ _ ha) (hB _ _ hb) (proj_mem ℒ _ _) (proj_mem ℒ _ _)

/-- The derived submodule `L' = [L, L]` spanned by all superbrackets `bracket ℒ x y`. -/
@[expose]
def derivedSubmodule : Submodule R L := bracketSubmodule ℒ ⊤ ⊤

theorem derivedSubmodule_def : derivedSubmodule ℒ = bracketSubmodule ℒ ⊤ ⊤ := rfl

@[grind =]
theorem derivedSubmodule_le_iff {T : Submodule R L} :
    derivedSubmodule ℒ ≤ T ↔ ∀ x y : L, bracket ℒ x y ∈ T := by
  rw [derivedSubmodule_def, bracketSubmodule_le_iff]
  exact ⟨fun h x y ↦ h x trivial y trivial, fun h x _ y _ ↦ h x y⟩

/-- Every superbracket `bracket ℒ x y` lies in `derivedSubmodule ℒ`. -/
theorem bracket_mem_derivedSubmodule (x y : L) : bracket ℒ x y ∈ derivedSubmodule ℒ :=
  bracket_mem_bracketSubmodule ℒ trivial trivial

/-- Characterization of `IsAbelian R ℒ` as `derivedSubmodule ℒ = ⊥`. -/
theorem isAbelian_iff_derivedSubmodule_eq_bot : IsAbelian R ℒ ↔ derivedSubmodule ℒ = ⊥ := by
  simp only [isAbelian_iff, eq_bot_iff, derivedSubmodule_le_iff, Submodule.mem_bot]

/-- The derived submodule `derivedSubmodule ℒ` is always a graded submodule. -/
theorem isGradedSubmodule_derivedSubmodule : IsGradedSubmodule ℒ (derivedSubmodule ℒ) :=
  isGradedSubmodule_bracketSubmodule ℒ (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)

/-- A Hom-Lie superalgebra `(L, ℒ)` is perfect if `L' = L` (`derivedSubmodule ℒ = ⊤`). -/
@[expose]
def IsPerfect : Prop := derivedSubmodule ℒ = ⊤

theorem isPerfect_def : IsPerfect ℒ = (derivedSubmodule ℒ = ⊤) := rfl

@[simp, grind =]
theorem isPerfect_iff : IsPerfect ℒ ↔ derivedSubmodule ℒ = ⊤ := Iff.rfl

/-- A Hom-Lie superalgebra `(L, ℒ)` is stem if `Z(L) ⊆ L'`
(`centerSubmodule ℒ ≤ derivedSubmodule ℒ`). -/
@[expose]
def IsStem : Prop := centerSubmodule ℒ ≤ derivedSubmodule ℒ

theorem isStem_def : IsStem ℒ = (centerSubmodule ℒ ≤ derivedSubmodule ℒ) := rfl

@[simp, grind =]
theorem isStem_iff : IsStem ℒ ↔ centerSubmodule ℒ ≤ derivedSubmodule ℒ := Iff.rfl

/-- If `(L, ℒ)` is multiplicative, `derivedSubmodule ℒ` is invariant under `twist ℒ` and hence is
a Hom-ideal of `L`. -/
theorem isHomIdeal_derivedSubmodule [IsMultiplicative R ℒ] :
    IsHomIdeal ℒ (derivedSubmodule ℒ) where
  graded := isGradedSubmodule_derivedSubmodule ℒ
  bracket_mem_left := fun _ y _ ↦ bracket_mem_derivedSubmodule ℒ _ y
  twist_mem := fun _ hx ↦ by
    have hle : derivedSubmodule ℒ ≤ (derivedSubmodule ℒ).comap (twist ℒ) := by
      rw [derivedSubmodule_le_iff]
      intro a b
      change twist ℒ (bracket ℒ a b) ∈ derivedSubmodule ℒ
      rw [IsMultiplicative.map_bracket]
      exact bracket_mem_derivedSubmodule ℒ (twist ℒ a) (twist ℒ b)
    exact hle hx

/-- If `(L, ℒ)` is multiplicative and `twist ℒ` is surjective, then
`Submodule.map (twist ℒ) (derivedSubmodule ℒ) = derivedSubmodule ℒ`. -/
theorem map_twist_derivedSubmodule [IsMultiplicative R ℒ] (hsurj : Function.Surjective (twist ℒ)) :
    Submodule.map (twist ℒ) (derivedSubmodule ℒ) = derivedSubmodule ℒ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) ?_
  · rw [derivedSubmodule_le_iff]
    intro x y
    change twist ℒ (bracket ℒ x y) ∈ derivedSubmodule ℒ
    rw [IsMultiplicative.map_bracket]
    exact bracket_mem_derivedSubmodule ℒ _ _
  · rw [derivedSubmodule_le_iff]
    intro x y
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    rw [← IsMultiplicative.map_bracket]
    exact Submodule.mem_map_of_mem (bracket_mem_derivedSubmodule ℒ u v)

/-- If `(L, ℒ)` is multiplicative and `twist ℒ` is surjective, then `centerSubmodule ℒ` is
invariant under `twist ℒ` and hence is a Hom-ideal of `L`. -/
theorem isHomIdeal_centerSubmodule [IsMultiplicative R ℒ] (hsurj : Function.Surjective (twist ℒ)) :
    IsHomIdeal ℒ (centerSubmodule ℒ) where
  graded := isGradedSubmodule_centerSubmodule ℒ
  bracket_mem_left := fun _ y hx ↦ by
    rw [(mem_centerSubmodule_iff ℒ).mp hx y]
    exact zero_mem _
  twist_mem := fun z hz ↦ by
    rw [mem_centerSubmodule_iff] at hz ⊢
    intro y
    obtain ⟨u, rfl⟩ := hsurj y
    rw [← IsMultiplicative.map_bracket, hz u, map_zero]

/-- If `(L, ℒ)` is regular, then `Submodule.map (twist ℒ) (centerSubmodule ℒ) = centerSubmodule ℒ`.
-/
theorem map_twist_centerSubmodule [IsRegular R ℒ] :
    Submodule.map (twist ℒ) (centerSubmodule ℒ) = centerSubmodule ℒ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun z hz ↦ ?_) fun z hz ↦ ?_
  · exact (isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)).twist_mem hz
  · refine Submodule.mem_map.mpr ⟨(twistEquiv ℒ).symm z, ?_, ?_⟩
    · rw [mem_centerSubmodule_iff] at hz ⊢
      intro y
      apply twist_injective ℒ
      rw [IsMultiplicative.map_bracket, ← twistEquiv_apply ℒ, (twistEquiv ℒ).apply_symm_apply,
        hz, map_zero]
    · rw [← twistEquiv_apply ℒ, (twistEquiv ℒ).apply_symm_apply]

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, `centerSubmodule ℒ` is a regular Hom-Lie
superalgebra under `subalgebra`. -/
theorem isRegular_centerSubmodule [IsRegular R ℒ] :
    let hI := isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)
    let _ := decompositionSubGrading ℒ hI.graded
    let _ := subalgebra ℒ hI.isHomSubalgebra
    IsRegular R (subGrading ℒ (centerSubmodule ℒ)) :=
  isRegular_subalgebra ℒ (isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)).isHomSubalgebra
    (map_twist_centerSubmodule ℒ)

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, `derivedSubmodule ℒ` is a regular Hom-Lie
superalgebra under `subalgebra`. -/
theorem isRegular_derivedSubmodule [IsRegular R ℒ] :
    let hI : IsHomIdeal ℒ (derivedSubmodule ℒ) := isHomIdeal_derivedSubmodule ℒ
    let _ := decompositionSubGrading ℒ hI.graded
    let _ := subalgebra ℒ hI.isHomSubalgebra
    IsRegular R (subGrading ℒ (derivedSubmodule ℒ)) :=
  isRegular_subalgebra ℒ (isHomIdeal_derivedSubmodule ℒ).isHomSubalgebra
    (map_twist_derivedSubmodule ℒ (twist_surjective ℒ))

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, `centerSubmodule ℒ` is an abelian subalgebra. -/
theorem isAbelian_centerSubmodule [IsRegular R ℒ] :
    let hI := isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)
    let _ := decompositionSubGrading ℒ hI.graded
    let _ := subalgebra ℒ hI.isHomSubalgebra
    IsAbelian R (subGrading ℒ (centerSubmodule ℒ)) := by
  let hI := isHomIdeal_centerSubmodule ℒ (twist_surjective ℒ)
  let _ := decompositionSubGrading ℒ hI.graded
  let _ := subalgebra ℒ hI.isHomSubalgebra
  exact ⟨fun x y ↦ Subtype.ext ((mem_centerSubmodule_iff ℒ).mp x.2 (y : L))⟩

end CenterAndDerived

/-! ### Equivalence transfer of center, derived submodule, stem, and perfectness -/

section EquivTransfer

variable {R L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- An equivalence `e : Equiv ℒ₁ ℒ₂` maps `centerSubmodule ℒ₁` onto `centerSubmodule ℒ₂`. -/
theorem map_centerSubmodule (e : Equiv ℒ₁ ℒ₂) :
    Submodule.map (e : L₁ →ₗ[R] L₂) (centerSubmodule ℒ₁) = centerSubmodule ℒ₂ := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_centerSubmodule_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ z ↦ ?_, fun hy ↦ ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩⟩
  · subst hxy
    rw [← e.apply_symm_apply z]
    change bracket ℒ₂ (e x) (e (e.symm z)) = 0
    rw [← e.map_bracket, hx, map_zero]
  · apply e.injective
    change e (bracket ℒ₁ (e.symm y) z) = e 0
    rw [e.map_bracket, e.apply_symm_apply, hy, map_zero]

/-- An equivalence `e : Equiv ℒ₁ ℒ₂` maps `derivedSubmodule ℒ₁` onto `derivedSubmodule ℒ₂`. -/
theorem map_derivedSubmodule (e : Equiv ℒ₁ ℒ₂) :
    Submodule.map (e : L₁ →ₗ[R] L₂) (derivedSubmodule ℒ₁) = derivedSubmodule ℒ₂ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) fun y hy ↦ ?_
  · rw [derivedSubmodule_le_iff]
    intro x₁ x₂
    change e (bracket ℒ₁ x₁ x₂) ∈ derivedSubmodule ℒ₂
    rw [e.map_bracket]
    exact bracket_mem_derivedSubmodule ℒ₂ _ _
  · refine Submodule.mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hle : derivedSubmodule ℒ₂ ≤
        Submodule.map (e : L₁ →ₗ[R] L₂) (derivedSubmodule ℒ₁) := by
      rw [derivedSubmodule_le_iff]
      intro y₁ y₂
      refine ⟨bracket ℒ₁ (e.symm y₁) (e.symm y₂), bracket_mem_derivedSubmodule ℒ₁ _ _, ?_⟩
      change e (bracket ℒ₁ (e.symm y₁) (e.symm y₂)) = bracket ℒ₂ y₁ y₂
      rw [e.map_bracket, e.apply_symm_apply, e.apply_symm_apply]
    rcases Submodule.mem_map.mp (hle hy) with ⟨x, hx, hxy⟩
    have hx' : x = e.symm y := e.injective (hxy.trans (e.apply_symm_apply y).symm)
    rwa [← hx']

/-- Derived submodule isomorphism induced by `e : Equiv ℒ₁ ℒ₂` when both algebras are
multiplicative. -/
@[expose]
noncomputable def derivedEquiv (e : Equiv ℒ₁ ℒ₂)
    [IsMultiplicative R ℒ₁] [IsMultiplicative R ℒ₂] :
    let hI₁ := isHomIdeal_derivedSubmodule ℒ₁
    let hI₂ := isHomIdeal_derivedSubmodule ℒ₂
    let _ := decompositionSubGrading ℒ₁ hI₁.graded
    let _ := decompositionSubGrading ℒ₂ hI₂.graded
    let _ := subalgebra ℒ₁ hI₁.isHomSubalgebra
    let _ := subalgebra ℒ₂ hI₂.isHomSubalgebra
    Equiv (subGrading ℒ₁ (derivedSubmodule ℒ₁)) (subGrading ℒ₂ (derivedSubmodule ℒ₂)) :=
  let hI₁ := isHomIdeal_derivedSubmodule ℒ₁
  let hI₂ := isHomIdeal_derivedSubmodule ℒ₂
  let _ := decompositionSubGrading ℒ₁ hI₁.graded
  let _ := decompositionSubGrading ℒ₂ hI₂.graded
  let _ := subalgebra ℒ₁ hI₁.isHomSubalgebra
  let _ := subalgebra ℒ₂ hI₂.isHomSubalgebra
  let f : Hom (subGrading ℒ₁ (derivedSubmodule ℒ₁)) (subGrading ℒ₂ (derivedSubmodule ℒ₂)) :=
    { toLinearMap := (e : L₁ →ₗ[R] L₂).restrict fun x hx ↦
        map_derivedSubmodule e ▸ Submodule.mem_map_of_mem hx
      map_mem_grading' := fun {_ x} hx ↦ e.map_mem_grading hx
      map_bracket' := fun x y ↦ Subtype.ext (e.map_bracket (x : L₁) (y : L₁))
      map_twist' := fun x ↦ Subtype.ext (e.map_twist (x : L₁)) }
  Equiv.ofBijective f
    ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
     fun ⟨y, hy⟩ ↦ by
      have hy' : y ∈ Submodule.map (e : L₁ →ₗ[R] L₂) (derivedSubmodule ℒ₁) :=
        (map_derivedSubmodule e).symm ▸ hy
      rcases Submodule.mem_map.mp hy' with ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp, grind =]
theorem coe_derivedEquiv_apply (e : Equiv ℒ₁ ℒ₂)
    [IsMultiplicative R ℒ₁] [IsMultiplicative R ℒ₂] (x : ↥(derivedSubmodule ℒ₁)) :
    (derivedEquiv e x : L₂) = e (x : L₁) := rfl

/-- Center isomorphism induced by `e : Equiv ℒ₁ ℒ₂` when both algebras are regular. -/
@[expose]
noncomputable def centerEquiv (e : Equiv ℒ₁ ℒ₂) [IsRegular R ℒ₁] [IsRegular R ℒ₂] :
    let hI₁ := isHomIdeal_centerSubmodule ℒ₁ (twist_surjective ℒ₁)
    let hI₂ := isHomIdeal_centerSubmodule ℒ₂ (twist_surjective ℒ₂)
    let _ := decompositionSubGrading ℒ₁ hI₁.graded
    let _ := decompositionSubGrading ℒ₂ hI₂.graded
    let _ := subalgebra ℒ₁ hI₁.isHomSubalgebra
    let _ := subalgebra ℒ₂ hI₂.isHomSubalgebra
    Equiv (subGrading ℒ₁ (centerSubmodule ℒ₁)) (subGrading ℒ₂ (centerSubmodule ℒ₂)) :=
  let hI₁ := isHomIdeal_centerSubmodule ℒ₁ (twist_surjective ℒ₁)
  let hI₂ := isHomIdeal_centerSubmodule ℒ₂ (twist_surjective ℒ₂)
  let _ := decompositionSubGrading ℒ₁ hI₁.graded
  let _ := decompositionSubGrading ℒ₂ hI₂.graded
  let _ := subalgebra ℒ₁ hI₁.isHomSubalgebra
  let _ := subalgebra ℒ₂ hI₂.isHomSubalgebra
  let f : Hom (subGrading ℒ₁ (centerSubmodule ℒ₁)) (subGrading ℒ₂ (centerSubmodule ℒ₂)) :=
    { toLinearMap := (e : L₁ →ₗ[R] L₂).restrict fun x hx ↦
        map_centerSubmodule e ▸ Submodule.mem_map_of_mem hx
      map_mem_grading' := fun {_ x} hx ↦ e.map_mem_grading hx
      map_bracket' := fun x y ↦ Subtype.ext (e.map_bracket (x : L₁) (y : L₁))
      map_twist' := fun x ↦ Subtype.ext (e.map_twist (x : L₁)) }
  Equiv.ofBijective f
    ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
     fun ⟨y, hy⟩ ↦ by
      have hy' : y ∈ Submodule.map (e : L₁ →ₗ[R] L₂) (centerSubmodule ℒ₁) :=
        (map_centerSubmodule e).symm ▸ hy
      rcases Submodule.mem_map.mp hy' with ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

@[simp, grind =]
theorem coe_centerEquiv_apply (e : Equiv ℒ₁ ℒ₂) [IsRegular R ℒ₁] [IsRegular R ℒ₂]
    (x : ↥(centerSubmodule ℒ₁)) :
    (centerEquiv e x : L₂) = e (x : L₁) := rfl

/-- Perfectness is invariant under Hom-Lie superalgebra equivalences. -/
theorem isPerfect_iff_of_equiv (e : Equiv ℒ₁ ℒ₂) : IsPerfect ℒ₁ ↔ IsPerfect ℒ₂ := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rw [isPerfect_iff] at h₁ ⊢
    rw [← map_derivedSubmodule e, h₁, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  · rw [isPerfect_iff] at h₂ ⊢
    rw [← map_derivedSubmodule e.symm, h₂, Submodule.map_top, LinearMap.range_eq_top]
    exact e.symm.surjective

/-- Being stem is invariant under Hom-Lie superalgebra equivalences. -/
theorem isStem_iff_of_equiv (e : Equiv ℒ₁ ℒ₂) : IsStem ℒ₁ ↔ IsStem ℒ₂ := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rw [isStem_iff, ← map_centerSubmodule e, ← map_derivedSubmodule e]
    exact Submodule.map_mono h₁
  · rw [isStem_iff, ← map_centerSubmodule e.symm, ← map_derivedSubmodule e.symm]
    exact Submodule.map_mono h₂

end EquivTransfer

/-! ### Witnesses: `(1 | 2)` odd Heisenberg stem algebra and `R^4` surjectivity sharpness -/

section Witnesses

/-- The `(1 | 2)`-dimensional odd Heisenberg Hom-Lie superalgebra on `R × (R × R)` (graded by
`prodGrading R R (R × R)`) parametrized by units `u, v : Rˣ`, with superbracket
`[(a₁, b₁, c₁), (a₂, b₂, c₂)] = (b₁ * c₂ + c₁ * b₂, 0, 0)` and twist
`θ(a, b, c) = ((u * v) * a, u * b, v * c)`. -/
@[expose, instance_reducible]
def heisenbergOddHomLie (R : Type*) [CommRing R] (u v : Rˣ) :
    HomLieSuperalgebra R (prodGrading R R (R × R)) :=
  let br : (R × (R × R)) →ₗ[R] (R × (R × R)) →ₗ[R] (R × (R × R)) :=
    LinearMap.mk₂ R (fun x y ↦ (x.2.1 * y.2.2 + x.2.2 * y.2.1, ((0 : R), (0 : R))))
      (fun x₁ x₂ y ↦ Prod.ext (by
        change (x₁ + x₂).2.1 * y.2.2 + (x₁ + x₂).2.2 * y.2.1 =
          ((x₁.2.1 * y.2.2 + x₁.2.2 * y.2.1, ((0 : R), (0 : R))) +
            (x₂.2.1 * y.2.2 + x₂.2.2 * y.2.1, ((0 : R), (0 : R)))).1
        simp only [Prod.fst_add, Prod.snd_add]; ring) (add_zero (0 : R × R)).symm)
      (fun r x y ↦ Prod.ext (by
        change (r • x).2.1 * y.2.2 + (r • x).2.2 * y.2.1 =
          (r • (x.2.1 * y.2.2 + x.2.2 * y.2.1, ((0 : R), (0 : R)))).1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) (smul_zero r).symm)
      (fun x y₁ y₂ ↦ Prod.ext (by
        change x.2.1 * (y₁ + y₂).2.2 + x.2.2 * (y₁ + y₂).2.1 =
          ((x.2.1 * y₁.2.2 + x.2.2 * y₁.2.1, ((0 : R), (0 : R))) +
            (x.2.1 * y₂.2.2 + x.2.2 * y₂.2.1, ((0 : R), (0 : R)))).1
        simp only [Prod.fst_add, Prod.snd_add]; ring) (add_zero (0 : R × R)).symm)
      (fun r x y ↦ Prod.ext (by
        change x.2.1 * (r • y).2.2 + x.2.2 * (r • y).2.1 =
          (r • (x.2.1 * y.2.2 + x.2.2 * y.2.1, ((0 : R), (0 : R)))).1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) (smul_zero r).symm)
  let θ : (R × (R × R)) →ₗ[R] (R × (R × R)) :=
    { toFun := fun x ↦ (((u : R) * (v : R)) * x.1, ((u : R) * x.2.1, (v : R) * x.2.2))
      map_add' := fun x y ↦ Prod.ext (by simp; ring)
        (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun r x ↦ Prod.ext
        (by simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring)
        (Prod.ext
          (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring)
          (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)) }
  { bracket := br
    twist := θ
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add, mem_prodGrading_zero_iff]; rfl
      · rw [zero_add, mem_prodGrading_one_iff]
        rw [mem_prodGrading_zero_iff] at hx
        change x.2.1 * y.2.2 + x.2.2 * y.2.1 = 0
        have hx1 : x.2.1 = 0 := congrArg Prod.fst hx
        have hx2 : x.2.2 = 0 := congrArg Prod.snd hx
        rw [hx1, hx2, zero_mul, zero_mul, add_zero]
      · rw [add_zero, mem_prodGrading_one_iff]
        rw [mem_prodGrading_zero_iff] at hy
        change x.2.1 * y.2.2 + x.2.2 * y.2.1 = 0
        have hy1 : y.2.1 = 0 := congrArg Prod.fst hy
        have hy2 : y.2.2 = 0 := congrArg Prod.snd hy
        rw [hy1, hy2, mul_zero, mul_zero, add_zero]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; rfl
    twist_mem_grading := fun {i x} hx ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [mem_prodGrading_zero_iff] at hx ⊢
        have hx1 : x.2.1 = 0 := congrArg Prod.fst hx
        have hx2 : x.2.2 = 0 := congrArg Prod.snd hx
        exact Prod.ext (by change (u : R) * x.2.1 = 0; rw [hx1, mul_zero])
          (by change (v : R) * x.2.2 = 0; rw [hx2, mul_zero])
      · rw [mem_prodGrading_one_iff] at hx ⊢
        change ((u : R) * (v : R)) * x.1 = 0
        rw [hx, mul_zero]
    bracket_skew := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [koszulSign_zero_left, one_smul]
        rw [mem_prodGrading_zero_iff] at hx hy
        have hx1 : x.2.1 = 0 := congrArg Prod.fst hx
        have hx2 : x.2.2 = 0 := congrArg Prod.snd hx
        have hy1 : y.2.1 = 0 := congrArg Prod.fst hy
        have hy2 : y.2.2 = 0 := congrArg Prod.snd hy
        exact Prod.ext (by change x.2.1 * y.2.2 + x.2.2 * y.2.1 =
          -(y.2.1 * x.2.2 + y.2.2 * x.2.1); rw [hx1, hx2, hy1, hy2]; ring) neg_zero.symm
      · rw [koszulSign_zero_left, one_smul]
        rw [mem_prodGrading_zero_iff] at hx
        have hx1 : x.2.1 = 0 := congrArg Prod.fst hx
        have hx2 : x.2.2 = 0 := congrArg Prod.snd hx
        exact Prod.ext (by change x.2.1 * y.2.2 + x.2.2 * y.2.1 =
          -(y.2.1 * x.2.2 + y.2.2 * x.2.1); rw [hx1, hx2]; ring) neg_zero.symm
      · rw [koszulSign_zero_right, one_smul]
        rw [mem_prodGrading_zero_iff] at hy
        have hy1 : y.2.1 = 0 := congrArg Prod.fst hy
        have hy2 : y.2.2 = 0 := congrArg Prod.snd hy
        exact Prod.ext (by change x.2.1 * y.2.2 + x.2.2 * y.2.1 =
          -(y.2.1 * x.2.2 + y.2.2 * x.2.1); rw [hy1, hy2]; ring) neg_zero.symm
      · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
        exact Prod.ext (by change x.2.1 * y.2.2 + x.2.2 * y.2.1 =
          y.2.1 * x.2.2 + y.2.2 * x.2.1; ring) rfl
    bracket_homJacobi := fun {i j k x y z} _ _ _ ↦ by
      have hkill : ∀ a b c : R × (R × R), br (θ a) (br b c) = 0 := fun a b c ↦
        Prod.ext (by simp [br]) rfl
      change koszulSign i k • br (θ x) (br y z) + koszulSign k j • br (θ z) (br x y) +
        koszulSign j i • br (θ y) (br z x) = 0
      rw [hkill, hkill, hkill, smul_zero, smul_zero, smul_zero, add_zero, add_zero] }

@[simp]
theorem heisenbergOddHomLie_bracket_apply (R : Type*) [CommRing R] (u v : Rˣ)
    (x y : R × (R × R)) :
    (heisenbergOddHomLie R u v).bracket x y = (x.2.1 * y.2.2 + x.2.2 * y.2.1, (0, 0)) := rfl

@[simp]
theorem heisenbergOddHomLie_twist_apply (R : Type*) [CommRing R] (u v : Rˣ)
    (x : R × (R × R)) :
    (heisenbergOddHomLie R u v).twist x =
      (((u : R) * (v : R)) * x.1, ((u : R) * x.2.1, (v : R) * x.2.2)) := rfl

/-- `heisenbergOddHomLie R u v` is a regular, stem, non-abelian Hom-Lie superalgebra with
`centerSubmodule = derivedSubmodule = prodGrading R R (R × R) 0`. -/
theorem heisenbergOddHomLie_props (R : Type*) [CommRing R] (u v : Rˣ) :
    let _ := heisenbergOddHomLie R u v
    IsRegular R (prodGrading R R (R × R)) ∧
      centerSubmodule (prodGrading R R (R × R)) = prodGrading R R (R × R) 0 ∧
      derivedSubmodule (prodGrading R R (R × R)) = prodGrading R R (R × R) 0 ∧
      IsStem (prodGrading R R (R × R)) := by
  let _ := heisenbergOddHomLie R u v
  have hZ : centerSubmodule (prodGrading R R (R × R)) = prodGrading R R (R × R) 0 := by
    ext x
    simp only [mem_centerSubmodule_iff, mem_prodGrading_zero_iff]
    change (∀ y : R × (R × R),
      (x.2.1 * y.2.2 + x.2.2 * y.2.1, ((0 : R), (0 : R))) = 0) ↔ x.2 = 0
    refine ⟨fun hx ↦ ?_, fun hx y ↦ by simp [hx]⟩
    have hy1 := congrArg Prod.fst (hx (0, (0, 1)))
    have hy2 := congrArg Prod.fst (hx (0, (1, 0)))
    simp only [mul_one, mul_zero, add_zero, zero_add] at hy1 hy2
    exact Prod.ext hy1 hy2
  have hD : derivedSubmodule (prodGrading R R (R × R)) = prodGrading R R (R × R) 0 := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun x y ↦ ?_) fun x hx ↦ ?_
    · change (heisenbergOddHomLie R u v).bracket x y ∈ prodGrading R R (R × R) 0
      rw [heisenbergOddHomLie_bracket_apply, mem_prodGrading_zero_iff]
      rfl
    · rw [mem_prodGrading_zero_iff] at hx
      have hpair : x = bracket (prodGrading R R (R × R)) (0, (x.1, 0)) (0, (0, 1)) := by
        change x = (heisenbergOddHomLie R u v).bracket (0, (x.1, 0)) (0, (0, 1))
        rw [heisenbergOddHomLie_bracket_apply]
        exact Prod.ext (by simp) hx
      rw [hpair]
      exact bracket_mem_derivedSubmodule _ _ _
  refine ⟨?_, hZ, hD, ?_⟩
  · refine
      { map_bracket := fun x y ↦ by
          simp only [heisenbergOddHomLie_bracket_apply, heisenbergOddHomLie_twist_apply]
          exact Prod.ext (by ring) (Prod.ext (mul_zero _) (mul_zero _))
        bijective_twist := ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩ }
    · change (heisenbergOddHomLie R u v).twist x = (heisenbergOddHomLie R u v).twist y at hxy
      simp only [heisenbergOddHomLie_twist_apply] at hxy
      have h1 : ((u : R) * (v : R)) * x.1 = ((u : R) * (v : R)) * y.1 := congrArg Prod.fst hxy
      have h21 : (u : R) * x.2.1 = (u : R) * y.2.1 := congrArg (fun t ↦ t.2.1) hxy
      have h22 : (v : R) * x.2.2 = (v : R) * y.2.2 := congrArg (fun t ↦ t.2.2) hxy
      have h1' : x.1 = y.1 := by
        have := congrArg (fun t ↦ (↑(u * v)⁻¹ : R) * t) h1
        simpa [← mul_assoc] using this
      have h21' : x.2.1 = y.2.1 := by
        have := congrArg (fun t ↦ (↑u⁻¹ : R) * t) h21
        simpa [← mul_assoc] using this
      have h22' : x.2.2 = y.2.2 := by
        have := congrArg (fun t ↦ (↑v⁻¹ : R) * t) h22
        simpa [← mul_assoc] using this
      exact Prod.ext h1' (Prod.ext h21' h22')
    · refine ⟨((↑(u * v)⁻¹ : R) * y.1, ((↑u⁻¹ : R) * y.2.1, (↑v⁻¹ : R) * y.2.2)), ?_⟩
      rw [heisenbergOddHomLie_twist_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change ((u : R) * (v : R)) * ((↑(u * v)⁻¹ : R) * y.1) = y.1
        rw [← mul_assoc, ← Units.val_mul, Units.mul_inv]
        simp
      · change (u : R) * ((↑u⁻¹ : R) * y.2.1) = y.2.1
        rw [← mul_assoc, Units.mul_inv, one_mul]
      · change (v : R) * ((↑v⁻¹ : R) * y.2.2) = y.2.2
        rw [← mul_assoc, Units.mul_inv, one_mul]
  · rw [isStem_iff, hZ, hD]

/-- Sharpness of surjectivity for twist-invariance of the center: on the purely even
`4`-dimensional module `R × R × R × R` with `[(a₁, a₂, a₃, a₄), (b₁, b₂, b₃, b₄)] =
(0, 0, a₁ b₂ - a₂ b₁, 0)` and `θ(a₁, a₂, a₃, a₄) = (a₄, 0, 0, 0)`, the Hom-Lie superalgebra is
multiplicative, yet over any nontrivial ring `R` the center is not `θ`-invariant. -/
theorem nonSurjCenterNotInvariant (R : Type*) [CommRing R] [Nontrivial R] :
    let V := R × R × R × R
    let br : V →ₗ[R] V →ₗ[R] V :=
      LinearMap.mk₂ R (fun a b ↦ ((0 : R), (0 : R), a.1 * b.2.1 - a.2.1 * b.1, (0 : R)))
        (fun a₁ a₂ b ↦ Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (Prod.ext (by
          change (a₁.1 + a₂.1) * b.2.1 - (a₁.2.1 + a₂.2.1) * b.1 =
            (a₁.1 * b.2.1 - a₁.2.1 * b.1) + (a₂.1 * b.2.1 - a₂.2.1 * b.1)
          ring) (add_zero 0).symm)))
        (fun r a b ↦ Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm (Prod.ext (by
          change (r * a.1) * b.2.1 - (r * a.2.1) * b.1 = r * (a.1 * b.2.1 - a.2.1 * b.1)
          ring) (smul_zero r).symm)))
        (fun a b₁ b₂ ↦ Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (Prod.ext (by
          change a.1 * (b₁.2.1 + b₂.2.1) - a.2.1 * (b₁.1 + b₂.1) =
            (a.1 * b₁.2.1 - a.2.1 * b₁.1) + (a.1 * b₂.2.1 - a.2.1 * b₂.1)
          ring) (add_zero 0).symm)))
        (fun r a b ↦ Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm (Prod.ext (by
          change a.1 * (r * b.2.1) - a.2.1 * (r * b.1) = r * (a.1 * b.2.1 - a.2.1 * b.1)
          ring) (smul_zero r).symm)))
    let θ : V →ₗ[R] V :=
      { toFun := fun a ↦ (a.2.2.2, 0, 0, 0)
        map_add' := fun a b ↦ Prod.ext rfl (Prod.ext (add_zero 0).symm
          (Prod.ext (add_zero 0).symm (add_zero 0).symm))
        map_smul' := fun r a ↦ Prod.ext rfl (Prod.ext (smul_zero r).symm
          (Prod.ext (smul_zero r).symm (smul_zero r).symm)) }
    let inst : HomLieSuperalgebra R (purelyEvenGrading R V) :=
      { bracket := br
        twist := θ
        bracket_mem_grading := fun {i j _ _} hx hy ↦ by
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl <;>
            simp_all
        twist_mem_grading := fun {i _} hx ↦ by
          rcases eq_zero_or_eq_one i with rfl | rfl <;> simp_all
        bracket_skew := fun {i j x y} hx hy ↦ by
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl
          · rw [koszulSign_zero_left, one_smul]
            exact Prod.ext (neg_zero.symm) (Prod.ext (neg_zero.symm) (Prod.ext (by
              change x.1 * y.2.1 - x.2.1 * y.1 = -(y.1 * x.2.1 - y.2.1 * x.1); ring) neg_zero.symm))
          all_goals simp_all
        bracket_homJacobi := fun {i j k x y z} _ _ _ ↦ by
          change koszulSign i k • br (θ x) (br y z) + koszulSign k j • br (θ z) (br x y) +
            koszulSign j i • br (θ y) (br z x) = 0
          have hkill : ∀ p q r : V, br (θ p) (br q r) = 0 := fun p q r ↦
            Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp [br, θ]) rfl))
          rw [hkill, hkill, hkill, smul_zero, smul_zero, smul_zero, add_zero, add_zero] }
    IsMultiplicative R (purelyEvenGrading R V) ∧
      ∃ z : V, z ∈ centerSubmodule (purelyEvenGrading R V) ∧
        twist (purelyEvenGrading R V) z ∉ centerSubmodule (purelyEvenGrading R V) := by
  intro V br θ inst
  refine ⟨⟨fun x y ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))⟩,
    (0, 0, 0, 1), fun y _ ↦ ?_, fun hz ↦ ?_⟩
  · change (0 : R) = ((θ x).1 * (θ y).2.1 - (θ x).2.1 * (θ y).1)
    simp [θ]
  · change ((0 : R), (0 : R), (0 : R) * y.2.1 - (0 : R) * y.1, (0 : R)) = 0
    simp
  · have hbad := congrArg (fun t : V ↦ t.2.2.1) (hz (0, 1, 0, 0) trivial)
    change (1 : R) * (1 : R) - (0 : R) * (0 : R) = 0 at hbad
    simp at hbad

end Witnesses

end PaperLib.Superalgebra.HomLieSuperalgebra
