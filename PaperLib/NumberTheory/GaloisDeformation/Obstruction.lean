module

public import PaperLib.NumberTheory.GaloisDeformation.SquareZero
public import PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial
public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-!
# Mazur Lifting Obstructions, Cohomological Torsor Fibers, and Small-Extension Invariance

Building on `PaperLib.NumberTheory.GaloisDeformation.SquareZero` and
`PaperLib.NumberTheory.Selmer.Cocycle`, this module develops Mazur's cohomological lifting
obstruction and torsor theory for monoid representations $\rho : G \to \mathrm{GL}_n(A)$ across
square-zero surjective ring homomorphisms $\pi : A' \twoheadrightarrow A$ ($\ker(\pi)^2 = 0$) and
across small extensions in `TauCeti.Deformation.ArtinLocalAlg Λ k`.

## Main declarations

* `GaloisDeformation.IsNormalizedGLSection`, `GaloisDeformation.exists_isNormalizedGLSection`,
  `GaloisDeformation.sectionObstructionCocycle`, `GaloisDeformation.liftingObstruction`,
  `GaloisDeformation.liftingObstruction_eq_zero_iff_exists_lift`: normalized sections, Mazur's
  2-cocycle lifting obstruction class, and the exact lifting criterion.
* `GaloisDeformation.HomLift`, `GaloisDeformation.twistHomLift`, `GaloisDeformation.diffHomLift`,
  `GaloisDeformation.homLiftAddAction`, `GaloisDeformation.homLiftEquivOneCocycle`,
  `GaloisDeformation.homLiftAddTorsor`: free and transitive $Z^1$-torsor structure on nonempty
  lifting fibers.
* `GaloisDeformation.AreKerGLConjugate`, `GaloisDeformation.HomLiftKerGLQuotient`,
  `GaloisDeformation.areKerGLConjugate_twistHomLift_iff`,
  `GaloisDeformation.homLiftKerGLQuotientAddAction`,
  `GaloisDeformation.homLiftKerGLQuotientEquivFirstCohomology`,
  `GaloisDeformation.homLiftKerGLQuotientAddTorsor`: $\ker(\mathrm{GL}_n(\pi))$-conjugacy and
  the induced free and transitive $H^1$-torsor structure.
* `GaloisDeformation.smallExtMatrixModule`, `GaloisDeformation.adjointSqZeroModuleSmallExtModule`,
  `GaloisDeformation.adjointSqZeroModuleSmallExtLinearEquiv`,
  `GaloisDeformation.liftingObstruction_smallExtension_conj_eq`,
  `GaloisDeformation.modTwoDualRep`, `GaloisDeformation.not_exists_lift_modTwoDualRep`,
  `GaloisDeformation.isEmpty_homLift_modTwoDualRep`,
  `GaloisDeformation.liftingObstruction_modTwoDualRep_ne_zero`: $k$-vector space structure,
  strict conjugation invariance, and explicit obstructed lifting witness over $\mathbb{F}_2$.
-/

@[expose] public section

open CategoryTheory TauCeti.Deformation
open Matrix (GeneralLinearGroup)

namespace GaloisDeformation

section LiftingObstructionAndTorsors

variable {A' A n G : Type*} [CommRing A'] [CommRing A] [Fintype n] [DecidableEq n] [Monoid G]
  {π : A' →+* A}

/-- A map `s : G → GL_n(A')` is a *normalized section* of `ρ : G →* GL_n(A)` along `π : A' →+* A`
if `s 1 = 1` and `GL_n(π)(s g) = ρ g` for all `g : G`. -/
def IsNormalizedGLSection (π : A' →+* A) (ρ : G →* GeneralLinearGroup n A)
    (s : G → GeneralLinearGroup n A') : Prop :=
  s 1 = 1 ∧ ∀ g : G, GeneralLinearGroup.map π (s g) = ρ g

/-- Unfolding characterization of `GaloisDeformation.IsNormalizedGLSection`. -/
@[grind =] theorem isNormalizedGLSection_iff {ρ : G →* GeneralLinearGroup n A}
    {s : G → GeneralLinearGroup n A'} :
    IsNormalizedGLSection π ρ s ↔ s 1 = 1 ∧ ∀ g, GeneralLinearGroup.map π (s g) = ρ g := Iff.rfl

/-- Every `ρ : G →* GL_n(A)` admits a normalized section across any square-zero extension `π`. -/
theorem exists_isNormalizedGLSection (hπ : IsSquareZeroExtension π)
    (ρ : G →* GeneralLinearGroup n A) :
    ∃ s : G → GeneralLinearGroup n A', IsNormalizedGLSection π ρ s := by
  classical
  refine ⟨fun g ↦ if g = 1 then 1
    else (gl_map_surjective_of_isSquareZeroExtension hπ (ρ g)).choose, by simp, fun g ↦ ?_⟩
  dsimp only; split_ifs with hg
  · rw [hg, map_one, map_one]
  · exact (gl_map_surjective_of_isSquareZeroExtension hπ (ρ g)).choose_spec

/-- Positive and negative witnesses for `IsNormalizedGLSection` on `Multiplicative ℤ`. -/
theorem exists_and_not_isNormalizedGLSection [Nontrivial A'] :
    IsNormalizedGLSection (RingHom.id A')
        (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) A') (fun _ ↦ 1) ∧
      ∃ s, ¬ IsNormalizedGLSection (RingHom.id A')
        (1 : Multiplicative ℤ →* GeneralLinearGroup (Fin 2) A') s := by
  refine ⟨⟨rfl, fun _ ↦ map_one _⟩,
    fun _ ↦ GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (1 : A'), fun hs ↦ ?_⟩
  simpa [Matrix.transvection, Matrix.single] using
    congrArg (fun w : GeneralLinearGroup (Fin 2) A' ↦ Units.val w 0 1) hs.1

private theorem mul_inv_mem_ker_of_map_eq {u v : GeneralLinearGroup n A'}
    (h : GeneralLinearGroup.map π u = GeneralLinearGroup.map π v) :
    u * v⁻¹ ∈ (GeneralLinearGroup.map (n := n) π).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

section SectionObstruction

variable (hπ : IsSquareZeroExtension π) {ρ : G →* GeneralLinearGroup n A}

/-- Inhomogeneous 2-cochain `c_s : G × G → AdjointSqZeroModule hπ ρ` of a normalized section `s`. -/
def sectionObstructionCocycle {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (p : G × G) : AdjointSqZeroModule hπ ρ :=
  ⟨Multiplicative.toAdd <| (idealMatrixMulEquivKerGL hπ).symm
    ⟨s p.1 * s p.2 * (s (p.1 * p.2))⁻¹, by
      exact mul_inv_mem_ker_of_map_eq (by rw [map_mul, hs.2, hs.2, hs.2, map_mul])⟩⟩

/-- Definitional unfolding of `GaloisDeformation.sectionObstructionCocycle`. -/
theorem sectionObstructionCocycle_def {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (p : G × G) :
    (sectionObstructionCocycle hπ hs p).val.1 =
      Units.val (s p.1 * s p.2 * (s (p.1 * p.2))⁻¹) - 1 := rfl

/-- Applying `oneAddSqZero` to `sectionObstructionCocycle hπ hs (g, h)` recovers the failure of
multiplicativity `s g * s h * (s (g * h))⁻¹`. -/
@[simp, grind =] theorem oneAddSqZero_sectionObstructionCocycle {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (g h : G) :
    oneAddSqZero hπ (sectionObstructionCocycle hπ hs (g, h)).val = s g * s h * (s (g * h))⁻¹ :=
  oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ _

/-- Multiplication law `s g * s h = U_I(c_s(g, h)) * s (g * h)` for a normalized section `s`. -/
theorem mul_eq_oneAddSqZero_sectionObstructionCocycle {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (g h : G) :
    s g * s h = oneAddSqZero hπ (sectionObstructionCocycle hπ hs (g, h)).val * s (g * h) := by
  rw [oneAddSqZero_sectionObstructionCocycle, inv_mul_cancel_right]

/-- A normalized section has vanishing obstruction 2-cocycle on `(1, g)`. -/
@[simp, grind =] theorem sectionObstructionCocycle_one_left {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (g : G) : sectionObstructionCocycle hπ hs (1, g) = 0 :=
  AdjointSqZeroModule.ext <| oneAddSqZero_injective hπ <| by
    simp [oneAddSqZero_sectionObstructionCocycle, hs.1]

/-- A normalized section has vanishing obstruction 2-cocycle on `(g, 1)`. -/
@[simp, grind =] theorem sectionObstructionCocycle_one_right {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (g : G) : sectionObstructionCocycle hπ hs (g, 1) = 0 :=
  AdjointSqZeroModule.ext <| oneAddSqZero_injective hπ <| by
    simp [oneAddSqZero_sectionObstructionCocycle, hs.1]

/-- `sectionObstructionCocycle hπ hs` is an inhomogeneous 2-cocycle for the `ρ`-adjoint action. -/
theorem isCocycle₂_sectionObstructionCocycle {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) :
    groupCohomology.IsCocycle₂ (sectionObstructionCocycle hπ hs) := by
  intro g h l; set c := sectionObstructionCocycle hπ hs
  have hL : (s g * s h) * s l = oneAddSqZero hπ (c (g, h) + c (g * h, l)).val * s (g * h * l) := by
    rw [mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs g h, mul_assoc,
      mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs (g * h) l, ← mul_assoc,
      ← oneAddSqZero_add, ← AdjointSqZeroModule.add_val]
  have hR : s g * (s h * s l) =
      oneAddSqZero hπ (g • c (h, l) + c (g, h * l)).val * s (g * h * l) := by
    rw [mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs h l, ← one_mul (s g),
      ← oneAddSqZero_zero hπ, oneAddSqZero_mul_mul hπ, zero_add, hs.2 g,
      mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs g (h * l), ← mul_assoc,
      ← oneAddSqZero_add, ← AdjointSqZeroModule.smul_val, ← AdjointSqZeroModule.add_val,
      mul_assoc g h l]
  have heq : c (g, h) + c (g * h, l) = g • c (h, l) + c (g, h * l) :=
    AdjointSqZeroModule.ext (oneAddSqZero_injective hπ
      (mul_right_cancel (hL.symm.trans ((mul_assoc (s g) (s h) (s l)).trans hR))))
  rwa [add_comm]

/-- The 1-cochain `b : G → AdjointSqZeroModule hπ ρ` measuring `s' g = U_I(b g) * s g`. -/
def sectionDiffCochain {s s' : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (hs' : IsNormalizedGLSection π ρ s') (g : G) :
    AdjointSqZeroModule hπ ρ :=
  ⟨Multiplicative.toAdd <| (idealMatrixMulEquivKerGL hπ).symm
    ⟨s' g * (s g)⁻¹, by exact mul_inv_mem_ker_of_map_eq ((hs'.2 g).trans (hs.2 g).symm)⟩⟩

/-- Applying `oneAddSqZero` to `sectionDiffCochain hπ hs hs' g` recovers `s' g * (s g)⁻¹`. -/
@[simp, grind =] theorem oneAddSqZero_sectionDiffCochain {s s' : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (hs' : IsNormalizedGLSection π ρ s') (g : G) :
    oneAddSqZero hπ (sectionDiffCochain hπ hs hs' g).val = s' g * (s g)⁻¹ :=
  oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ _

/-- Changing the normalized section shifts `sectionObstructionCocycle` by
`TauCeti.ContCohomology.d1`. -/
theorem sectionObstructionCocycle_sub_eq_d1 {s s' : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) (hs' : IsNormalizedGLSection π ρ s') :
    sectionObstructionCocycle hπ hs' - sectionObstructionCocycle hπ hs =
      TauCeti.ContCohomology.d1 G (AdjointSqZeroModule hπ ρ) (sectionDiffCochain hπ hs hs') := by
  ext ⟨g, h⟩ : 1
  set b := sectionDiffCochain hπ hs hs'
  set c := sectionObstructionCocycle hπ hs; set c' := sectionObstructionCocycle hπ hs'
  have hs'eq (x : G) : s' x = oneAddSqZero hπ (b x).val * s x := by
    rw [oneAddSqZero_sectionDiffCochain, inv_mul_cancel_right]
  have h1 : s' g * s' h = oneAddSqZero hπ (c' (g, h) + b (g * h)).val * s (g * h) := by
    rw [mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs' g h, hs'eq (g * h), ← mul_assoc,
      ← oneAddSqZero_add, ← AdjointSqZeroModule.add_val]
  have h2 : s' g * s' h = oneAddSqZero hπ (b g + g • b h + c (g, h)).val * s (g * h) := by
    rw [hs'eq g, hs'eq h, oneAddSqZero_mul_mul hπ, hs.2 g,
      mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs g h, ← mul_assoc, ← oneAddSqZero_add,
      ← AdjointSqZeroModule.smul_val, ← AdjointSqZeroModule.add_val, ← AdjointSqZeroModule.add_val]
  have heq : c' (g, h) + b (g * h) = b g + g • b h + c (g, h) :=
    AdjointSqZeroModule.ext (oneAddSqZero_injective hπ (mul_right_cancel (h1.symm.trans h2)))
  rw [Pi.sub_apply, TauCeti.ContCohomology.d1_apply]
  calc c' (g, h) - c (g, h) = (c' (g, h) + b (g * h)) - b (g * h) - c (g, h) := by abel
    _ = (b g + g • b h + c (g, h)) - b (g * h) - c (g, h) := by rw [heq]
    _ = g • b h - b (g * h) + b g := by abel

/-- Mazur's lifting obstruction class `ob_π(ρ) ∈ H²(G, M_n(ker π))`. -/
noncomputable def liftingObstruction (hπ : IsSquareZeroExtension π)
    (ρ : G →* GeneralLinearGroup n A) : SecondCohomology G (AdjointSqZeroModule hπ ρ) :=
  SecondCohomology.mk ⟨sectionObstructionCocycle hπ (exists_isNormalizedGLSection hπ ρ).choose_spec,
    AddMonoidHom.mem_ker.mpr <| TauCeti.ContCohomology.d2_apply_eq_zero_iff.mpr <|
      isCocycle₂_sectionObstructionCocycle hπ (exists_isNormalizedGLSection hπ ρ).choose_spec⟩

/-- Definitional unfolding of `GaloisDeformation.liftingObstruction`. -/
theorem liftingObstruction_def (ρ : G →* GeneralLinearGroup n A) :
    liftingObstruction hπ ρ =
      SecondCohomology.mk
        ⟨sectionObstructionCocycle hπ (exists_isNormalizedGLSection hπ ρ).choose_spec,
          AddMonoidHom.mem_ker.mpr <| TauCeti.ContCohomology.d2_apply_eq_zero_iff.mpr <|
            isCocycle₂_sectionObstructionCocycle hπ
              (exists_isNormalizedGLSection hπ ρ).choose_spec⟩ := rfl

/-- Any normalized section `s` of `ρ` computes `liftingObstruction hπ ρ`. -/
theorem liftingObstruction_eq_mk_of_isNormalizedGLSection {s : G → GeneralLinearGroup n A'}
    (hs : IsNormalizedGLSection π ρ s) :
    liftingObstruction hπ ρ = SecondCohomology.mk ⟨sectionObstructionCocycle hπ hs,
      AddMonoidHom.mem_ker.mpr <| TauCeti.ContCohomology.d2_apply_eq_zero_iff.mpr <|
        isCocycle₂_sectionObstructionCocycle hπ hs⟩ := by
  rw [liftingObstruction_def, SecondCohomology.mk_eq_iff]
  let hs₀ := (exists_isNormalizedGLSection hπ ρ).choose_spec
  refine ⟨sectionDiffCochain hπ hs hs₀, fun g h ↦ ?_⟩
  simpa [TauCeti.ContCohomology.d1_apply] using
    (congrFun (sectionObstructionCocycle_sub_eq_d1 hπ hs hs₀) (g, h)).symm

/-- Mazur's lifting obstruction theorem: `liftingObstruction hπ ρ = 0` iff `ρ` lifts across `π`. -/
theorem liftingObstruction_eq_zero_iff_exists_lift (ρ : G →* GeneralLinearGroup n A) :
    liftingObstruction hπ ρ = 0 ↔
      ∃ ρ' : G →* GeneralLinearGroup n A', ∀ g : G, GeneralLinearGroup.map π (ρ' g) = ρ g := by
  constructor
  · intro hob
    obtain ⟨s, hs⟩ := exists_isNormalizedGLSection hπ ρ
    rw [liftingObstruction_eq_mk_of_isNormalizedGLSection hπ hs,
      SecondCohomology.mk_eq_zero_iff] at hob
    obtain ⟨b, hb⟩ := hob
    dsimp only at hb
    have hb1 : b 1 = 0 := by simpa using hb 1 1
    let f : G → GeneralLinearGroup n A' := fun g ↦ oneAddSqZero hπ (-b g).val * s g
    refine ⟨⟨⟨f, by simp [f, hb1, hs.1]⟩, fun g h ↦ ?_⟩, fun g ↦ ?_⟩
    · have hsum : -b (g * h) = -b g + g • (-b h) + sectionObstructionCocycle hπ hs (g, h) := by
        rw [← hb g h, smul_neg]; abel
      dsimp only [f]
      rw [oneAddSqZero_mul_mul hπ, hs.2 g,
        mul_eq_oneAddSqZero_sectionObstructionCocycle hπ hs g h, ← mul_assoc, ← oneAddSqZero_add,
        ← AdjointSqZeroModule.smul_val, ← AdjointSqZeroModule.add_val,
        ← AdjointSqZeroModule.add_val, ← hsum]
    · change GeneralLinearGroup.map π (oneAddSqZero hπ (-b g).val * s g) = ρ g
      rw [map_mul, map_oneAddSqZero, one_mul, hs.2 g]
  · rintro ⟨ρ', hρ'⟩
    have hs : IsNormalizedGLSection π ρ ρ' := ⟨ρ'.map_one, hρ'⟩
    rw [liftingObstruction_eq_mk_of_isNormalizedGLSection hπ hs, SecondCohomology.mk_eq_zero_iff]
    refine ⟨0, fun g h ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, sub_self, add_zero]
    exact (AdjointSqZeroModule.ext <| oneAddSqZero_injective hπ <| by
      rw [oneAddSqZero_sectionObstructionCocycle, ← ρ'.map_mul, mul_inv_cancel,
        AdjointSqZeroModule.zero_val, oneAddSqZero_zero]).symm

end SectionObstruction

/-- The type `HomLift π ρ` of homomorphic liftings `ρ' : G →* GL_n(A')` of `ρ : G →* GL_n(A)`. -/
def HomLift (π : A' →+* A) (ρ : G →* GeneralLinearGroup n A) : Type _ :=
  { ρ' : G →* GeneralLinearGroup n A' // ∀ g : G, GeneralLinearGroup.map π (ρ' g) = ρ g }

/-- Underlying monoid homomorphism `G →* GL_n(A')` of a `HomLift`. -/
def HomLift.hom {ρ : G →* GeneralLinearGroup n A} (ρ' : HomLift π ρ) :
    G →* GeneralLinearGroup n A' := ρ'.1

/-- Two homomorphic lifts in `HomLift π ρ` are equal if they agree on all elements of `G`. -/
@[ext] theorem HomLift.ext {ρ : G →* GeneralLinearGroup n A} {ρ₁ ρ₂ : HomLift π ρ}
    (h : ∀ g : G, ρ₁.hom g = ρ₂.hom g) : ρ₁ = ρ₂ := Subtype.ext (MonoidHom.ext h)

/-- Pushing a homomorphic lift `ρ' : HomLift π ρ` forward along `GL_n(π)` recovers `ρ`. -/
@[simp, grind =]
theorem HomLift.map_eq {ρ : G →* GeneralLinearGroup n A} (ρ' : HomLift π ρ) (g : G) :
    GeneralLinearGroup.map π (ρ'.hom g) = ρ g := ρ'.2 g

/-- `HomLift π ρ` is nonempty if and only if `liftingObstruction hπ ρ = 0`. -/
theorem nonempty_homLift_iff_liftingObstruction_eq_zero (hπ : IsSquareZeroExtension π)
    (ρ : G →* GeneralLinearGroup n A) :
    Nonempty (HomLift π ρ) ↔ liftingObstruction hπ ρ = 0 :=
  ⟨fun ⟨⟨ρ', hρ'⟩⟩ ↦ (liftingObstruction_eq_zero_iff_exists_lift hπ ρ).mpr ⟨ρ', hρ'⟩,
    fun h ↦ let ⟨ρ', hρ'⟩ := (liftingObstruction_eq_zero_iff_exists_lift hπ ρ).mp h; ⟨⟨ρ', hρ'⟩⟩⟩

section WithSquareZero

variable (hπ : IsSquareZeroExtension π) {ρ : G →* GeneralLinearGroup n A}

/-- Twisting `ρ' : HomLift π ρ` by `z ∈ Z¹(G, AdjointSqZeroModule hπ ρ)`. -/
def twistHomLift (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ))
    (ρ' : HomLift π ρ) : HomLift π ρ :=
  ⟨{ toFun := fun g ↦ oneAddSqZero hπ (z.1 g).val * ρ'.hom g
     map_one' := by
       rw [(NumberTheory.mem_oneCocycleAddSubgroup_iff.mp z.2).map_one,
         AdjointSqZeroModule.zero_val, oneAddSqZero_zero, one_mul, map_one]
     map_mul' := fun g h ↦ by
       rw [NumberTheory.isOneCocycle_iff.mp (NumberTheory.mem_oneCocycleAddSubgroup_iff.mp z.2) g h,
         oneAddSqZero_mul_mul hπ, ρ'.map_eq g, ← AdjointSqZeroModule.smul_val,
         ← AdjointSqZeroModule.add_val, ρ'.hom.map_mul] },
   fun g ↦ by
     change GeneralLinearGroup.map π (oneAddSqZero hπ (z.1 g).val * ρ'.hom g) = ρ g
     rw [map_mul, map_oneAddSqZero, one_mul, ρ'.map_eq g]⟩

/-- Evaluating `twistHomLift hπ z ρ'` on `g : G` multiplies `ρ'.hom g` on the left by
`oneAddSqZero hπ (z.1 g).val`. -/
@[simp, grind =]
theorem twistHomLift_apply (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ))
    (ρ' : HomLift π ρ) (g : G) :
    (twistHomLift hπ z ρ').hom g = oneAddSqZero hπ (z.1 g).val * ρ'.hom g := rfl

/-- Twisting a homomorphic lift by the zero 1-cocycle leaves it unchanged. -/
@[simp, grind =]
theorem twistHomLift_zero (ρ' : HomLift π ρ) : twistHomLift hπ 0 ρ' = ρ' := by ext g; simp

/-- Twisting a homomorphic lift by a sum of 1-cocycles composes the twists. -/
@[simp, grind =]
theorem twistHomLift_add (z₁ z₂ : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ))
    (ρ' : HomLift π ρ) :
    twistHomLift hπ (z₁ + z₂) ρ' = twistHomLift hπ z₁ (twistHomLift hπ z₂ ρ') := by
  ext g; simp [mul_assoc]

/-- Difference 1-cocycle `diffHomLift hπ ρ₂ ρ₁ ∈ Z¹(G, AdjointSqZeroModule hπ ρ)`. -/
def diffHomLift (ρ₂ ρ₁ : HomLift π ρ) :
    NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ) :=
  let d : G → AdjointSqZeroModule hπ ρ := fun g ↦
    ⟨Multiplicative.toAdd <| (idealMatrixMulEquivKerGL hπ).symm ⟨ρ₂.hom g * (ρ₁.hom g)⁻¹,
      by exact mul_inv_mem_ker_of_map_eq ((ρ₂.map_eq g).trans (ρ₁.map_eq g).symm)⟩⟩
  ⟨d, by
    rw [NumberTheory.mem_oneCocycleAddSubgroup_iff, NumberTheory.isOneCocycle_iff]; intro g h
    have hval (x : G) : oneAddSqZero hπ (d x).val = ρ₂.hom x * (ρ₁.hom x)⁻¹ :=
      oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ _
    apply AdjointSqZeroModule.ext; apply oneAddSqZero_injective hπ
    rw [AdjointSqZeroModule.add_val, AdjointSqZeroModule.smul_val, oneAddSqZero_add, hval (g * h),
      hval g, ← ρ₁.map_eq g, ← conj_oneAddSqZero hπ, hval h, ρ₂.hom.map_mul, ρ₁.hom.map_mul]
    group⟩

/-- Definitional unfolding of `GaloisDeformation.diffHomLift`. -/
theorem diffHomLift_def (ρ₂ ρ₁ : HomLift π ρ) (g : G) :
    ((diffHomLift hπ ρ₂ ρ₁).1 g).val.1 = Units.val (ρ₂.hom g * (ρ₁.hom g)⁻¹) - 1 := rfl

/-- Applying `oneAddSqZero` to the difference 1-cocycle `diffHomLift hπ ρ₂ ρ₁` at `g` recovers
`ρ₂.hom g * (ρ₁.hom g)⁻¹`. -/
@[simp, grind =] theorem oneAddSqZero_diffHomLift (ρ₂ ρ₁ : HomLift π ρ) (g : G) :
    oneAddSqZero hπ ((diffHomLift hπ ρ₂ ρ₁).1 g).val = ρ₂.hom g * (ρ₁.hom g)⁻¹ :=
  oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ _

/-- Twisting `ρ₁` by the difference 1-cocycle `diffHomLift hπ ρ₂ ρ₁` recovers `ρ₂`. -/
@[simp, grind =] theorem twistHomLift_diffHomLift (ρ₂ ρ₁ : HomLift π ρ) :
    twistHomLift hπ (diffHomLift hπ ρ₂ ρ₁) ρ₁ = ρ₂ := by
  ext g; rw [twistHomLift_apply, oneAddSqZero_diffHomLift, inv_mul_cancel_right]

/-- Taking the difference 1-cocycle of `twistHomLift hπ z ρ'` and `ρ'` recovers `z`. -/
@[simp, grind =] theorem diffHomLift_twistHomLift
    (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) (ρ' : HomLift π ρ) :
    diffHomLift hπ (twistHomLift hπ z ρ') ρ' = z :=
  Subtype.ext <| funext fun g ↦ AdjointSqZeroModule.ext <| oneAddSqZero_injective hπ <| by
    rw [oneAddSqZero_diffHomLift, twistHomLift_apply, mul_inv_cancel_right]

/-- Additive action of `Z¹(G, AdjointSqZeroModule hπ ρ)` on `HomLift π ρ` via `twistHomLift`. -/
@[instance_reducible] def homLiftAddAction :
    AddAction (NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) (HomLift π ρ) :=
  { vadd := twistHomLift hπ, zero_vadd := twistHomLift_zero hπ, add_vadd := twistHomLift_add hπ }

/-- Free and transitive action of `Z¹(G, AdjointSqZeroModule hπ ρ)` on `HomLift π ρ`. -/
theorem exists_unique_twistHomLift (ρ₁ ρ₂ : HomLift π ρ) :
    ∃! z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ),
      twistHomLift hπ z ρ₁ = ρ₂ :=
  ⟨diffHomLift hπ ρ₂ ρ₁, twistHomLift_diffHomLift hπ ρ₂ ρ₁,
    fun _ hz ↦ by rw [← hz, diffHomLift_twistHomLift]⟩

/-- Explicit bijection `Z¹(G, AdjointSqZeroModule hπ ρ) ≃ HomLift π ρ` at basepoint `ρ'`. -/
def homLiftEquivOneCocycle (ρ' : HomLift π ρ) :
    NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ) ≃ HomLift π ρ :=
  ⟨fun z ↦ twistHomLift hπ z ρ', fun ρ'' ↦ diffHomLift hπ ρ'' ρ',
    fun z ↦ diffHomLift_twistHomLift hπ z ρ', fun ρ'' ↦ twistHomLift_diffHomLift hπ ρ'' ρ'⟩

/-- Applying `homLiftEquivOneCocycle hπ ρ'` to a 1-cocycle `z` gives `twistHomLift hπ z ρ'`. -/
@[simp, grind =] theorem homLiftEquivOneCocycle_apply (ρ' : HomLift π ρ)
    (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) :
    homLiftEquivOneCocycle hπ ρ' z = twistHomLift hπ z ρ' := rfl

/-- Applying `(homLiftEquivOneCocycle hπ ρ').symm` to `ρ''` gives `diffHomLift hπ ρ'' ρ'`. -/
@[simp, grind =] theorem homLiftEquivOneCocycle_symm_apply (ρ' ρ'' : HomLift π ρ) :
    (homLiftEquivOneCocycle hπ ρ').symm ρ'' = diffHomLift hπ ρ'' ρ' := rfl

/-- `AddTorsor` structure on nonempty lifting fibers `HomLift π ρ` over `Z¹`. -/
@[instance_reducible] def homLiftAddTorsor [Nonempty (HomLift π ρ)] :
    AddTorsor (NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) (HomLift π ρ) :=
  { toAddAction := homLiftAddAction hπ, vsub := diffHomLift hπ, nonempty := inferInstance,
    vsub_vadd' := twistHomLift_diffHomLift hπ, vadd_vsub' := diffHomLift_twistHomLift hπ }

end WithSquareZero

/-- Two homomorphic lifts `ρ₁, ρ₂ : HomLift π ρ` are `(GL_n(π)).ker`-conjugate if there exists
`u ∈ (GeneralLinearGroup.map π).ker` with `ρ₂ g = u * ρ₁ g * u⁻¹` for every `g : G`. -/
def AreKerGLConjugate {ρ : G →* GeneralLinearGroup n A} (ρ₁ ρ₂ : HomLift π ρ) : Prop :=
  ∃ u ∈ (GeneralLinearGroup.map (n := n) π).ker, ∀ g : G, ρ₂.hom g = u * ρ₁.hom g * u⁻¹

/-- Unfolding characterization of `GaloisDeformation.AreKerGLConjugate`. -/
@[grind =] theorem areKerGLConjugate_iff {ρ : G →* GeneralLinearGroup n A} {ρ₁ ρ₂ : HomLift π ρ} :
    AreKerGLConjugate ρ₁ ρ₂ ↔ ∃ u ∈ (GeneralLinearGroup.map (n := n) π).ker,
      ∀ g, ρ₂.hom g = u * ρ₁.hom g * u⁻¹ := Iff.rfl

/-- Setoid on `HomLift π ρ` given by `(GeneralLinearGroup.map π).ker`-conjugation. -/
def homLiftKerGLSetoid (π : A' →+* A) (ρ : G →* GeneralLinearGroup n A) : Setoid (HomLift π ρ) :=
  ⟨AreKerGLConjugate, fun _ ↦ ⟨1, Subgroup.one_mem _, fun _ ↦ by simp⟩,
    fun ⟨u, hu, hc⟩ ↦ ⟨u⁻¹, Subgroup.inv_mem _ hu, fun g ↦ by rw [hc g]; group⟩,
    fun ⟨u, hu, h1⟩ ⟨v, hv, h2⟩ ↦
      ⟨v * u, Subgroup.mul_mem _ hv hu, fun g ↦ by rw [h2 g, h1 g]; group⟩⟩

/-- The quotient of `HomLift π ρ` modulo `(GeneralLinearGroup.map π).ker`-conjugation. -/
def HomLiftKerGLQuotient (π : A' →+* A) (ρ : G →* GeneralLinearGroup n A) : Type _ :=
  Quotient (homLiftKerGLSetoid π ρ)

/-- Two twists `twistHomLift hπ z₁ ρ'` and `twistHomLift hπ z₂ ρ'` are `(GL_n(π)).ker`-conjugate
iff `z₂.1 - z₁.1 ∈ NumberTheory.oneCoboundaryAddSubgroup G (AdjointSqZeroModule hπ ρ)`. -/
theorem areKerGLConjugate_twistHomLift_iff (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A}
    (z₁ z₂ : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) (ρ' : HomLift π ρ) :
    AreKerGLConjugate (twistHomLift hπ z₁ ρ') (twistHomLift hπ z₂ ρ') ↔
      z₂.1 - z₁.1 ∈ NumberTheory.oneCoboundaryAddSubgroup G (AdjointSqZeroModule hπ ρ) := by
  rw [areKerGLConjugate_iff, NumberTheory.mem_oneCoboundaryAddSubgroup_iff]
  constructor
  · rintro ⟨u, hu, hconj⟩
    let Y : AdjointSqZeroModule hπ ρ :=
      ⟨Multiplicative.toAdd ((idealMatrixMulEquivKerGL hπ).symm ⟨u, hu⟩)⟩
    have huY : u = oneAddSqZero hπ Y.val :=
      (oneAddSqZero_toAdd_idealMatrixMulEquivKerGL_symm hπ ⟨u, hu⟩).symm
    refine ⟨-Y, funext fun g ↦ ?_⟩
    rw [NumberTheory.principalOneCoboundary_apply, Pi.sub_apply]
    have hg := hconj g; rw [twistHomLift_apply, twistHomLift_apply, huY, ← oneAddSqZero_neg] at hg
    have hg' : oneAddSqZero hπ (z₂.1 g).val * ρ'.hom g =
        oneAddSqZero hπ (Y + z₁.1 g + g • (-Y)).val * ρ'.hom g := by
      calc oneAddSqZero hπ (z₂.1 g).val * ρ'.hom g
          = oneAddSqZero hπ Y.val * (oneAddSqZero hπ (z₁.1 g).val * ρ'.hom g) *
              (oneAddSqZero hπ (-Y).val * 1) := by rw [mul_one]; exact hg
        _ = oneAddSqZero hπ (Y + z₁.1 g + g • (-Y)).val * ρ'.hom g := by
            rw [← mul_assoc (oneAddSqZero hπ Y.val), ← oneAddSqZero_add, oneAddSqZero_mul_mul hπ,
              ρ'.map_eq g, mul_one, ← AdjointSqZeroModule.smul_val, ← AdjointSqZeroModule.add_val,
              ← AdjointSqZeroModule.add_val]
    rw [AdjointSqZeroModule.ext (oneAddSqZero_injective hπ (mul_right_cancel hg'))]; abel
  · rintro ⟨X, hX⟩
    refine ⟨oneAddSqZero hπ (-X).val, oneAddSqZero_mem_ker hπ _, fun g ↦ ?_⟩
    have hg : g • X - X = z₂.1 g - z₁.1 g := by
      simpa [NumberTheory.principalOneCoboundary_apply] using congrFun hX g
    have hsum : z₂.1 g = (-X + z₁.1 g) + g • X := by
      calc z₂.1 g = (z₂.1 g - z₁.1 g) + z₁.1 g := by abel
        _ = (g • X - X) + z₁.1 g := by rw [hg]
        _ = (-X + z₁.1 g) + g • X := by abel
    rw [twistHomLift_apply, twistHomLift_apply, hsum, AdjointSqZeroModule.add_val,
      AdjointSqZeroModule.smul_val]
    calc oneAddSqZero hπ ((-X + z₁.1 g).val + ρ g • X.val) * ρ'.hom g
        = oneAddSqZero hπ ((-X + z₁.1 g).val +
            GeneralLinearGroup.map π (ρ'.hom g) • X.val) * (ρ'.hom g * 1) := by
          rw [ρ'.map_eq g, mul_one]
      _ = (oneAddSqZero hπ (-X + z₁.1 g).val * ρ'.hom g) * (oneAddSqZero hπ X.val * 1) :=
          (oneAddSqZero_mul_mul hπ _ _ _ _).symm
      _ = oneAddSqZero hπ (-X).val * (oneAddSqZero hπ (z₁.1 g).val * ρ'.hom g) *
          (oneAddSqZero hπ (-X).val)⁻¹ := by
          rw [AdjointSqZeroModule.add_val, oneAddSqZero_add, mul_one, ← oneAddSqZero_neg,
            AdjointSqZeroModule.neg_val, neg_neg]; group

/-- Non-tautology witness for `AreKerGLConjugate` on `ZMod 4 →+* ZMod 2`. -/
theorem exists_not_areKerGLConjugate_zmod_four :
    ∃ ρ₁ ρ₂ : HomLift (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
        (1 : Multiplicative (ZMod 2) →* GeneralLinearGroup (Fin 1) (ZMod 2)),
      ¬ AreKerGLConjugate ρ₁ ρ₂ := by
  let ρ₁ : HomLift (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (1 : Multiplicative (ZMod 2) →* GeneralLinearGroup (Fin 1) (ZMod 2)) := ⟨1, fun _ ↦ map_one _⟩
  let u₂ : GeneralLinearGroup (Fin 1) (ZMod 4) :=
    ⟨Matrix.of ![![3]], Matrix.of ![![3]], by decide, by decide⟩
  let ρ₂ : HomLift (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (1 : Multiplicative (ZMod 2) →* GeneralLinearGroup (Fin 1) (ZMod 2)) :=
    ⟨⟨⟨fun g ↦ if g = 1 then 1 else u₂, rfl⟩, fun g h ↦ by
      apply Units.ext; ext i j; fin_cases i; fin_cases j; revert g h; decide⟩,
      fun g ↦ by apply Units.ext; ext i j; fin_cases i; fin_cases j; revert g; decide⟩
  refine ⟨ρ₁, ρ₂, fun ⟨u, _, hc⟩ ↦ ?_⟩
  have h1 := hc (Multiplicative.ofAdd 1)
  have hcomm : u * ρ₁.hom (Multiplicative.ofAdd 1) * u⁻¹ = 1 := by change u * 1 * u⁻¹ = 1; group
  have h00 := congrArg (fun w : GeneralLinearGroup (Fin 1) (ZMod 4) ↦ Units.val w 0 0)
    (h1.trans hcomm)
  exact (by decide : (3 : ZMod 4) ≠ 1) h00

private theorem diffHomLift_mem_coboundary_of_conj (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} {ρ₁ ρ₂ : HomLift π ρ} (h12 : AreKerGLConjugate ρ₁ ρ₂) :
    (diffHomLift hπ ρ₂ ρ₁).1 ∈
      NumberTheory.oneCoboundaryAddSubgroup G (AdjointSqZeroModule hπ ρ) := by
  have hc : AreKerGLConjugate (twistHomLift hπ 0 ρ₁)
      (twistHomLift hπ (diffHomLift hπ ρ₂ ρ₁) ρ₁) := by
    rwa [twistHomLift_zero, twistHomLift_diffHomLift]
  simpa using (areKerGLConjugate_twistHomLift_iff hπ 0 (diffHomLift hπ ρ₂ ρ₁) ρ₁).mp hc

private theorem diffHomLift_add (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ₃ ρ₂ ρ₁ : HomLift π ρ) :
    diffHomLift hπ ρ₃ ρ₁ = diffHomLift hπ ρ₃ ρ₂ + diffHomLift hπ ρ₂ ρ₁ :=
  (homLiftEquivOneCocycle hπ ρ₁).injective <| by
    rw [homLiftEquivOneCocycle_apply, homLiftEquivOneCocycle_apply, twistHomLift_add,
      twistHomLift_diffHomLift, twistHomLift_diffHomLift, twistHomLift_diffHomLift]

/-- Twisting a class in `HomLiftKerGLQuotient π ρ` by `NumberTheory.FirstCohomology`. -/
noncomputable def twistHomLiftQuotient (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A}
    (c : NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ))
    (q : HomLiftKerGLQuotient π ρ) : HomLiftKerGLQuotient π ρ :=
  Quotient.liftOn₂ c q (fun z ρ' ↦ Quotient.mk (homLiftKerGLSetoid π ρ) (twistHomLift hπ z ρ'))
    fun z₁ ρ₁ z₂ ρ₂ hz hρ ↦ Quotient.sound <| by
      change AreKerGLConjugate (twistHomLift hπ z₁ ρ₁) (twistHomLift hπ z₂ ρ₂)
      have h2 : twistHomLift hπ z₂ ρ₂ = twistHomLift hπ (z₂ + diffHomLift hπ ρ₂ ρ₁) ρ₁ := by
        rw [twistHomLift_add, twistHomLift_diffHomLift]
      rw [h2, areKerGLConjugate_twistHomLift_iff]
      have hsub : (z₂ + diffHomLift hπ ρ₂ ρ₁).1 - z₁.1 =
          (diffHomLift hπ ρ₂ ρ₁).1 - (z₁ - z₂ : G → AdjointSqZeroModule hπ ρ) :=
        funext fun g ↦ (by abel : z₂.1 g + (diffHomLift hπ ρ₂ ρ₁).1 g - z₁.1 g =
          (diffHomLift hπ ρ₂ ρ₁).1 g - (z₁.1 g - z₂.1 g))
      rw [hsub]; exact (NumberTheory.oneCoboundaryAddSubgroup G _).sub_mem
        (diffHomLift_mem_coboundary_of_conj hπ hρ)
        (NumberTheory.firstCohomologyMk_eq_iff.mp (Quotient.sound hz))

/-- Twisting the quotient class of `ρ'` by the cohomology class of `z` agrees with the quotient
class of `twistHomLift hπ z ρ'`. -/
@[simp, grind =]
theorem twistHomLiftQuotient_mk (hπ : IsSquareZeroExtension π) {ρ : G →* GeneralLinearGroup n A}
    (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) (ρ' : HomLift π ρ) :
    twistHomLiftQuotient hπ (NumberTheory.firstCohomologyMk G (AdjointSqZeroModule hπ ρ) z)
        (Quotient.mk (homLiftKerGLSetoid π ρ) ρ') =
      Quotient.mk (homLiftKerGLSetoid π ρ) (twistHomLift hπ z ρ') := rfl

/-- Quotient difference `diffHomLiftQuotient hπ q₂ q₁ ∈ H¹(G, AdjointSqZeroModule hπ ρ)`
measuring the cohomology class sending `q₁` to `q₂`. -/
noncomputable def diffHomLiftQuotient (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (q₂ q₁ : HomLiftKerGLQuotient π ρ) :
    NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ) :=
  Quotient.liftOn₂ q₂ q₁
    (fun ρ₂ ρ₁ ↦ NumberTheory.firstCohomologyMk G _ (diffHomLift hπ ρ₂ ρ₁))
    fun ρ₂ ρ₁ ρ₂' ρ₁' h₂ h₁ ↦ by
      rw [NumberTheory.firstCohomologyMk_eq_iff]
      have heq := (diffHomLift_add hπ ρ₂' ρ₂ ρ₁).symm.trans (diffHomLift_add hπ ρ₂' ρ₁' ρ₁)
      have hsub : (diffHomLift hπ ρ₂ ρ₁ - diffHomLift hπ ρ₂' ρ₁' :
            G → AdjointSqZeroModule hπ ρ) =
          (diffHomLift hπ ρ₁' ρ₁).1 - (diffHomLift hπ ρ₂' ρ₂).1 := funext fun g ↦ by
        have hg : (diffHomLift hπ ρ₂' ρ₂).1 g + (diffHomLift hπ ρ₂ ρ₁).1 g =
            (diffHomLift hπ ρ₂' ρ₁').1 g + (diffHomLift hπ ρ₁' ρ₁).1 g :=
          congrFun (congrArg Subtype.val heq) g
        calc (diffHomLift hπ ρ₂ ρ₁).1 g - (diffHomLift hπ ρ₂' ρ₁').1 g
            = ((diffHomLift hπ ρ₂' ρ₂).1 g + (diffHomLift hπ ρ₂ ρ₁).1 g) -
                (diffHomLift hπ ρ₂' ρ₁').1 g - (diffHomLift hπ ρ₂' ρ₂).1 g := by abel
          _ = (diffHomLift hπ ρ₁' ρ₁).1 g - (diffHomLift hπ ρ₂' ρ₂).1 g := by rw [hg]; abel
      rw [hsub]; exact (NumberTheory.oneCoboundaryAddSubgroup G _).sub_mem
        (diffHomLift_mem_coboundary_of_conj hπ h₁) (diffHomLift_mem_coboundary_of_conj hπ h₂)

/-- Evaluating `diffHomLiftQuotient` on quotient classes returns the cohomology class of
`diffHomLift`. -/
@[simp, grind =] theorem diffHomLiftQuotient_mk (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ₂ ρ₁ : HomLift π ρ) :
    diffHomLiftQuotient hπ (Quotient.mk (homLiftKerGLSetoid π ρ) ρ₂)
        (Quotient.mk (homLiftKerGLSetoid π ρ) ρ₁) =
      NumberTheory.firstCohomologyMk G (AdjointSqZeroModule hπ ρ) (diffHomLift hπ ρ₂ ρ₁) := rfl

/-- Twisting `q₁` by `diffHomLiftQuotient hπ q₂ q₁` recovers `q₂`. -/
@[simp, grind =] theorem twistHomLiftQuotient_diffHomLiftQuotient (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (q₂ q₁ : HomLiftKerGLQuotient π ρ) :
    twistHomLiftQuotient hπ (diffHomLiftQuotient hπ q₂ q₁) q₁ = q₂ :=
  Quotient.inductionOn₂ q₂ q₁ fun _ _ ↦ by
    rw [diffHomLiftQuotient_mk, twistHomLiftQuotient_mk, twistHomLift_diffHomLift]

/-- Taking the quotient difference of `twistHomLiftQuotient hπ c q` and `q` recovers `c`. -/
@[simp, grind =] theorem diffHomLiftQuotient_twistHomLiftQuotient (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A}
    (c : NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ))
    (q : HomLiftKerGLQuotient π ρ) :
    diffHomLiftQuotient hπ (twistHomLiftQuotient hπ c q) q = c := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyMk_surjective c
  exact Quotient.inductionOn q fun _ ↦ by
    rw [twistHomLiftQuotient_mk, diffHomLiftQuotient_mk, diffHomLift_twistHomLift]

/-- Additive action of `NumberTheory.FirstCohomology` on `HomLiftKerGLQuotient π ρ`. -/
@[instance_reducible] noncomputable def homLiftKerGLQuotientAddAction (hπ : IsSquareZeroExtension π)
    (ρ : G →* GeneralLinearGroup n A) :
    AddAction (NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ))
      (HomLiftKerGLQuotient π ρ) where
  vadd := twistHomLiftQuotient hπ
  zero_vadd q := Quotient.inductionOn q fun ρ' ↦ by
    change twistHomLiftQuotient hπ 0 (Quotient.mk (homLiftKerGLSetoid π ρ) ρ') = _
    rw [← map_zero (NumberTheory.firstCohomologyMk G _), twistHomLiftQuotient_mk, twistHomLift_zero]
  add_vadd c₁ c₂ q := by
    obtain ⟨z₁, rfl⟩ := NumberTheory.firstCohomologyMk_surjective c₁
    obtain ⟨z₂, rfl⟩ := NumberTheory.firstCohomologyMk_surjective c₂
    exact Quotient.inductionOn q fun ρ' ↦ by
      change twistHomLiftQuotient hπ _ (Quotient.mk _ ρ') =
        twistHomLiftQuotient hπ _ (twistHomLiftQuotient hπ _ (Quotient.mk _ ρ'))
      rw [← map_add, twistHomLiftQuotient_mk, twistHomLiftQuotient_mk, twistHomLiftQuotient_mk,
        twistHomLift_add]

/-- Free and transitive action of `NumberTheory.FirstCohomology` on `HomLiftKerGLQuotient π ρ`. -/
theorem exists_unique_twistHomLiftQuotient (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (q₁ q₂ : HomLiftKerGLQuotient π ρ) :
    ∃! c : NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ),
      twistHomLiftQuotient hπ c q₁ = q₂ :=
  ⟨diffHomLiftQuotient hπ q₂ q₁, twistHomLiftQuotient_diffHomLiftQuotient hπ q₂ q₁,
    fun _ hc ↦ by rw [← hc, diffHomLiftQuotient_twistHomLiftQuotient]⟩

/-- Explicit bijection between `NumberTheory.FirstCohomology` and `HomLiftKerGLQuotient π ρ`. -/
noncomputable def homLiftKerGLQuotientEquivFirstCohomology (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ' : HomLift π ρ) :
    NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ) ≃ HomLiftKerGLQuotient π ρ :=
  ⟨fun c ↦ twistHomLiftQuotient hπ c (Quotient.mk (homLiftKerGLSetoid π ρ) ρ'),
    fun q ↦ diffHomLiftQuotient hπ q (Quotient.mk (homLiftKerGLSetoid π ρ) ρ'),
    fun c ↦ diffHomLiftQuotient_twistHomLiftQuotient hπ c _,
    fun q ↦ twistHomLiftQuotient_diffHomLiftQuotient hπ q _⟩

/-- Definitional unfolding of `GaloisDeformation.homLiftKerGLQuotientEquivFirstCohomology`. -/
theorem homLiftKerGLQuotientEquivFirstCohomology_def (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ' : HomLift π ρ)
    (c : NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ)) :
    homLiftKerGLQuotientEquivFirstCohomology hπ ρ' c =
      twistHomLiftQuotient hπ c (Quotient.mk (homLiftKerGLSetoid π ρ) ρ') := rfl

/-- Evaluating `homLiftKerGLQuotientEquivFirstCohomology` on the cohomology class of a 1-cocycle
`z` returns the quotient class of `twistHomLift hπ z ρ'`. -/
@[simp, grind =]
theorem homLiftKerGLQuotientEquivFirstCohomology_apply (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ' : HomLift π ρ)
    (z : NumberTheory.oneCocycleAddSubgroup G (AdjointSqZeroModule hπ ρ)) :
    homLiftKerGLQuotientEquivFirstCohomology hπ ρ'
        (NumberTheory.firstCohomologyMk G (AdjointSqZeroModule hπ ρ) z) =
      Quotient.mk (homLiftKerGLSetoid π ρ) (twistHomLift hπ z ρ') := rfl

/-- Evaluating `(homLiftKerGLQuotientEquivFirstCohomology hπ ρ').symm` on the quotient class of
`ρ''` returns the cohomology class of `diffHomLift hπ ρ'' ρ'`. -/
@[simp, grind =]
theorem homLiftKerGLQuotientEquivFirstCohomology_symm_apply (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} (ρ' ρ'' : HomLift π ρ) :
    (homLiftKerGLQuotientEquivFirstCohomology hπ ρ').symm
        (Quotient.mk (homLiftKerGLSetoid π ρ) ρ'') =
      NumberTheory.firstCohomologyMk G (AdjointSqZeroModule hπ ρ) (diffHomLift hπ ρ'' ρ') := rfl

/-- `AddTorsor` structure on nonempty `HomLiftKerGLQuotient π ρ` over `FirstCohomology`. -/
@[instance_reducible] noncomputable def homLiftKerGLQuotientAddTorsor (hπ : IsSquareZeroExtension π)
    {ρ : G →* GeneralLinearGroup n A} [Nonempty (HomLiftKerGLQuotient π ρ)] :
    AddTorsor (NumberTheory.FirstCohomology G (AdjointSqZeroModule hπ ρ))
      (HomLiftKerGLQuotient π ρ) :=
  { toAddAction := homLiftKerGLQuotientAddAction hπ ρ, vsub := diffHomLiftQuotient hπ,
    nonempty := inferInstance, vsub_vadd' := twistHomLiftQuotient_diffHomLiftQuotient hπ,
    vadd_vsub' := diffHomLiftQuotient_twistHomLiftQuotient hπ }

end LiftingObstructionAndTorsors

section General

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {A' A : ArtinLocalAlg Λ k} {f : A' ⟶ A}

/-- Canonical `k`-vector space structure on `M_n(ker f)` for a small extension `f : A' ⟶ A`. -/
@[instance_reducible] noncomputable def smallExtMatrixModule
    (hf : ArtinLocalAlg.IsSmallExtension f) (n : Type*) :
    Module k (idealMatrixAddSubgroup n
      (RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left))) where
  smul c X := ⟨(A'.augmentation_surjective c).choose • X.1,
    fun i j ↦ Ideal.mul_mem_left _ _ (X.2 i j)⟩
  one_smul X := Subtype.ext <| Matrix.ext fun i j ↦
    (smallExt_lift_mul_ker_eq hf (A'.augmentation_surjective 1).choose_spec
      (map_one A'.augmentation) (X.2 i j)).trans (one_mul (X.1 i j))
  mul_smul c d X := Subtype.ext <| Matrix.ext fun i j ↦
    (smallExt_lift_mul_ker_eq hf (A'.augmentation_surjective (c * d)).choose_spec
      (by rw [map_mul, (A'.augmentation_surjective c).choose_spec,
        (A'.augmentation_surjective d).choose_spec]) (X.2 i j)).trans (mul_assoc _ _ (X.1 i j))
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ X Y := Subtype.ext (smul_add _ X.1 Y.1)
  add_smul c d X := Subtype.ext <| Matrix.ext fun i j ↦
    (smallExt_lift_mul_ker_eq hf (A'.augmentation_surjective (c + d)).choose_spec
      (by rw [map_add, (A'.augmentation_surjective c).choose_spec,
        (A'.augmentation_surjective d).choose_spec]) (X.2 i j)).trans (add_mul _ _ (X.1 i j))
  zero_smul X := Subtype.ext <| Matrix.ext fun i j ↦
    (smallExt_lift_mul_ker_eq hf (A'.augmentation_surjective 0).choose_spec
      (map_zero A'.augmentation) (X.2 i j)).trans (zero_mul (X.1 i j))

/-- Scalar multiplication formula `(c • X)_{ij} = c' * X_{ij}` for `smallExtMatrixModule`. -/
theorem smallExtMatrixModule_smul_apply (hf : ArtinLocalAlg.IsSmallExtension f) {n : Type*}
    {c : k} {c' : A'.obj.left} (hc' : A'.augmentation c' = c)
    (X : idealMatrixAddSubgroup n (RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left)))
    (i j : n) : (let _ := smallExtMatrixModule hf n; (c • X).1 i j) = c' * X.1 i j :=
  smallExt_lift_mul_ker_eq hf (A'.augmentation_surjective c).choose_spec hc' (X.2 i j)

section WithFiniteIndex

variable {n G : Type*} [Fintype n] [DecidableEq n] [Monoid G]

/-- Along a small extension `f : A' ⟶ A`, `AdjointSqZeroModule` is a `k`-vector space. -/
@[instance_reducible] noncomputable def adjointSqZeroModuleSmallExtModule
    (hf : ArtinLocalAlg.IsSmallExtension f) (ρ : G →* GeneralLinearGroup n A.obj.left) :
    Module k (AdjointSqZeroModule hf.isSquareZeroExtension ρ) :=
  let _ := smallExtMatrixModule hf n
  { smul := fun c x ↦ ⟨c • x.val⟩, one_smul := fun x ↦ AdjointSqZeroModule.ext (one_smul k x.val),
    mul_smul := fun c d x ↦ AdjointSqZeroModule.ext (mul_smul c d x.val),
    smul_zero := fun c ↦ AdjointSqZeroModule.ext (smul_zero c),
    smul_add := fun c x y ↦ AdjointSqZeroModule.ext (smul_add c x.val y.val),
    add_smul := fun c d x ↦ AdjointSqZeroModule.ext (add_smul c d x.val),
    zero_smul := fun x ↦ AdjointSqZeroModule.ext (zero_smul k x.val) }

/-- Canonical additive equivalence between `AdjointSqZeroModule`s for `ρ₁, ρ₂` across `f`. -/
def adjointSqZeroModuleSmallExtCongr (hf : ArtinLocalAlg.IsSmallExtension f)
    (ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left) :
    AdjointSqZeroModule hf.isSquareZeroExtension ρ₁ ≃+
      AdjointSqZeroModule hf.isSquareZeroExtension ρ₂ :=
  { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Canonical `k`-linear equivalence between `AdjointSqZeroModule`s for `ρ₁, ρ₂` across `f`. -/
noncomputable def adjointSqZeroModuleSmallExtLinearEquiv (hf : ArtinLocalAlg.IsSmallExtension f)
    (ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left) :
    let _ := adjointSqZeroModuleSmallExtModule hf ρ₁
    let _ := adjointSqZeroModuleSmallExtModule hf ρ₂
    AdjointSqZeroModule hf.isSquareZeroExtension ρ₁ ≃ₗ[k]
      AdjointSqZeroModule hf.isSquareZeroExtension ρ₂ :=
  let _ := adjointSqZeroModuleSmallExtModule hf ρ₁
  let _ := adjointSqZeroModuleSmallExtModule hf ρ₂
  { adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂ with map_smul' := fun _ _ ↦ rfl }

/-- Applying `adjointSqZeroModuleSmallExtCongr` preserves the underlying matrix in `M_n(ker f)`. -/
@[simp, grind =] theorem adjointSqZeroModuleSmallExtCongr_val
    (hf : ArtinLocalAlg.IsSmallExtension f) (ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left)
    (x : AdjointSqZeroModule hf.isSquareZeroExtension ρ₁) :
    (adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂ x).val = x.val := rfl

/-- Applying `(adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂).symm` preserves the underlying matrix
in `M_n(ker f)`. -/
@[simp, grind =] theorem adjointSqZeroModuleSmallExtCongr_symm_val
    (hf : ArtinLocalAlg.IsSmallExtension f) (ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left)
    (y : AdjointSqZeroModule hf.isSquareZeroExtension ρ₂) :
    ((adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂).symm y).val = y.val := rfl

/-- `G`-equivariance of `adjointSqZeroModuleSmallExtCongr` when `ρ₁` and `ρ₂` have the same
residual representation `GL_n(π_A) ∘ ρ₁ = GL_n(π_A) ∘ ρ₂`. -/
theorem adjointSqZeroModuleSmallExtCongr_smul (hf : ArtinLocalAlg.IsSmallExtension f)
    {ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left}
    (hres : ∀ g : G, GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ₁ g) =
      GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ₂ g))
    (g : G) (x : AdjointSqZeroModule hf.isSquareZeroExtension ρ₁) :
    adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂ (g • x) =
      g • adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂ x :=
  AdjointSqZeroModule.ext (sqZeroAdjoint_eq_of_augmentation_eq hf (hres g) x.val)

/-- Strict conjugation invariance of Mazur's lifting obstruction along a small extension. -/
theorem liftingObstruction_smallExtension_conj_eq (hf : ArtinLocalAlg.IsSmallExtension f)
    {ρ₁ ρ₂ : G →* GeneralLinearGroup n A.obj.left} {u : GeneralLinearGroup n A.obj.left}
    (hu : GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) u = 1)
    (hconj : ∀ g : G, ρ₂ g = u * ρ₁ g * u⁻¹) :
    SecondCohomology.congr (adjointSqZeroModuleSmallExtCongr hf ρ₁ ρ₂)
        (adjointSqZeroModuleSmallExtCongr_smul hf fun g ↦ by
          rw [hconj g, map_mul, map_mul, map_inv, hu, one_mul, inv_one, mul_one])
        (liftingObstruction hf.isSquareZeroExtension ρ₁) =
      liftingObstruction hf.isSquareZeroExtension ρ₂ := by
  obtain ⟨u', hu'⟩ := gl_map_surjective_of_isSquareZeroExtension hf.isSquareZeroExtension u
  obtain ⟨s₁, hs₁⟩ := exists_isNormalizedGLSection hf.isSquareZeroExtension ρ₁
  let s₂ : G → GeneralLinearGroup n A'.obj.left := fun g ↦ u' * s₁ g * u'⁻¹
  have hs₂ : IsNormalizedGLSection (f.hom.left.hom : A'.obj.left →+* A.obj.left) ρ₂ s₂ :=
    ⟨by simp [s₂, hs₁.1], fun g ↦ by simp only [s₂, map_mul, map_inv, hu', hs₁.2 g, hconj g]⟩
  rw [liftingObstruction_eq_mk_of_isNormalizedGLSection hf.isSquareZeroExtension hs₁,
    liftingObstruction_eq_mk_of_isNormalizedGLSection hf.isSquareZeroExtension hs₂,
    SecondCohomology.congr_mk]
  congr 1; apply Subtype.ext; funext ⟨g, h⟩; apply AdjointSqZeroModule.ext
  apply oneAddSqZero_injective hf.isSquareZeroExtension
  change oneAddSqZero hf.isSquareZeroExtension
      (sectionObstructionCocycle hf.isSquareZeroExtension hs₁ (g, h)).val =
    oneAddSqZero hf.isSquareZeroExtension
      (sectionObstructionCocycle hf.isSquareZeroExtension hs₂ (g, h)).val
  rw [← sqZeroAdjoint_eq_self_of_augmentation_eq_one hf hu
    (sectionObstructionCocycle hf.isSquareZeroExtension hs₁ (g, h)).val, ← hu',
    ← conj_oneAddSqZero hf.isSquareZeroExtension, oneAddSqZero_sectionObstructionCocycle,
    oneAddSqZero_sectionObstructionCocycle]
  dsimp only [s₂]; group

end WithFiniteIndex

end General

section ModTwoWitness

open Polynomial

/-- Group homomorphism `Multiplicative (ZMod 2) →* (DualNumber (ZMod 2))ˣ`. -/
def modTwoDualUnitHom : Multiplicative (ZMod 2) →* (DualNumber (ZMod 2))ˣ where
  toFun g := { val := 1 + Multiplicative.toAdd g • DualNumber.eps
               inv := 1 + Multiplicative.toAdd g • DualNumber.eps
               val_inv := by ext <;> simp [CharTwo.add_self_eq_zero]
               inv_val := by ext <;> simp [CharTwo.add_self_eq_zero] }
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [add_comm]

/-- Representation `ρ : Multiplicative (ZMod 2) →* GL_1(DualNumber (ZMod 2))` sending the
non-identity element `Multiplicative.ofAdd 1` to `1 + ε`. -/
def modTwoDualRep :
    Multiplicative (ZMod 2) →*
      GeneralLinearGroup (Fin 1) (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)).obj.left :=
  (GeneralLinearGroup.scalar (Fin 1)).comp modTwoDualUnitHom

/-- Definitional unfolding of `GaloisDeformation.modTwoDualRep`. -/
theorem modTwoDualRep_def (g : Multiplicative (ZMod 2)) :
    Units.val (modTwoDualRep g) =
      (Matrix.scalar (Fin 1) (1 + Multiplicative.toAdd g • DualNumber.eps) :
        Matrix (Fin 1) (Fin 1) (DualNumber (ZMod 2))) := rfl

/-- The `(0, 0)` entry of `modTwoDualRep` on the generator `Multiplicative.ofAdd 1` is `1 + ε`. -/
@[simp, grind =] theorem modTwoDualRep_ofAdd_one_apply :
    (Units.val (modTwoDualRep (Multiplicative.ofAdd 1)) 0 0 : DualNumber (ZMod 2)) =
      (1 : DualNumber (ZMod 2)) + DualNumber.eps := by
  have h : (Units.val (modTwoDualRep (Multiplicative.ofAdd 1)) :
      Matrix (Fin 1) (Fin 1) (DualNumber (ZMod 2))) 0 0 =
      (1 : DualNumber (ZMod 2)) + DualNumber.eps := by rw [modTwoDualRep_def]; simp
  exact h

/-- Explicit obstructed lifting witness: `modTwoDualRep` admits no homomorphic lift across
`ArtinLocalAlg.truncatedPolyCubeToDualNumbers (ZMod 2)`. -/
theorem not_exists_lift_modTwoDualRep :
    ¬ ∃ ρ' : Multiplicative (ZMod 2) →*
        GeneralLinearGroup (Fin 1) (ArtinLocalAlg.truncatedPoly (ZMod 2) 3).obj.left,
      ∀ g : Multiplicative (ZMod 2),
        GeneralLinearGroup.map
          ((ArtinLocalAlg.truncatedPolyCubeToDualNumbers (ZMod 2)).hom.left.hom :
            (ArtinLocalAlg.truncatedPoly (ZMod 2) 3).obj.left →+*
              (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)).obj.left)
          (ρ' g) = modTwoDualRep g := by
  rintro ⟨ρ', hρ'⟩
  let A' := ArtinLocalAlg.truncatedPoly (ZMod 2) 3
  have hchar (z : AdjoinRoot (X ^ 3 : (ZMod 2)[X])) : z + z = 0 := by
    rw [← one_smul (ZMod 2) z, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hsq_gl : ρ' σ * ρ' σ = 1 := by
    rw [← map_mul]; exact (congrArg ρ' (by decide : σ * σ = 1)).trans (map_one ρ')
  let y : AdjoinRoot (X ^ 3 : (ZMod 2)[X]) :=
    (ρ' σ : Matrix (Fin 1) (Fin 1) A'.obj.left) 0 0
  have hyy : y * y = 1 := by
    have h00 := congrArg (fun u : GeneralLinearGroup (Fin 1) A'.obj.left ↦
      (u : Matrix (Fin 1) (Fin 1) A'.obj.left) 0 0) hsq_gl
    rwa [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq] at h00
  have hmap_y : ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom (ZMod 2) y =
      1 + DualNumber.eps :=
    ((GeneralLinearGroup.map_apply _ 0 0 (ρ' σ)).trans
      (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply (ρ' σ 0 0))).symm.trans
      ((congrArg (fun u : GeneralLinearGroup (Fin 1)
          (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)).obj.left ↦
        (Units.val u 0 0 : DualNumber (ZMod 2))) (hρ' σ)).trans modTwoDualRep_ofAdd_one_apply)
  obtain ⟨a₀, a₁, a₂, hy_eq⟩ := ArtinLocalAlg.adjoinRoot_X_cube_decompose y
  have ha₀ : a₀ = 1 := by
    simpa [hy_eq, ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq] using
      congrArg TrivSqZeroExt.fst hmap_y
  have ha₁ : a₁ = 1 := by
    simpa [hy_eq, ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq] using
      congrArg TrivSqZeroExt.snd hmap_y
  rw [ha₀, ha₁, map_one] at hy_eq
  set r := AdjoinRoot.root (X ^ 3 : (ZMod 2)[X])
  let u : AdjoinRoot (X ^ 3 : (ZMod 2)[X]) := r + AdjoinRoot.of _ a₂ * r ^ 2
  have huu : u * u = r ^ 2 := by
    calc (r + AdjoinRoot.of _ a₂ * r ^ 2) * (r + AdjoinRoot.of _ a₂ * r ^ 2)
        = r ^ 2 + (AdjoinRoot.of _ a₂ * r ^ 3 + AdjoinRoot.of _ a₂ * r ^ 3) +
            (AdjoinRoot.of _ a₂) ^ 2 * (r ^ 3 * r) := by ring
      _ = r ^ 2 := by
        rw [hchar, ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three, zero_mul, mul_zero,
          add_zero, add_zero]
  have hyy' : y * y = 1 + r ^ 2 := by
    calc y * y = (1 + u) * (1 + u) := by rw [(by rw [hy_eq]; ring : y = 1 + u)]
      _ = 1 + (u + u) + u * u := by ring
      _ = 1 + r ^ 2 := by rw [hchar u, add_zero, huu]
  exact ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero (ZMod 2)
    (by simpa using hyy'.symm.trans hyy)

/-- The lifting fiber `HomLift` of `modTwoDualRep` across
`ArtinLocalAlg.truncatedPolyCubeToDualNumbers (ZMod 2)` is empty. -/
theorem isEmpty_homLift_modTwoDualRep :
    IsEmpty (HomLift ((ArtinLocalAlg.truncatedPolyCubeToDualNumbers (ZMod 2)).hom.left.hom :
      (ArtinLocalAlg.truncatedPoly (ZMod 2) 3).obj.left →+* _) modTwoDualRep) :=
  ⟨fun ⟨ρ', hρ'⟩ ↦ not_exists_lift_modTwoDualRep ⟨ρ', hρ'⟩⟩

/-- The Mazur lifting obstruction of `modTwoDualRep` across
`ArtinLocalAlg.truncatedPolyCubeToDualNumbers (ZMod 2)` is nonzero. -/
theorem liftingObstruction_modTwoDualRep_ne_zero :
    liftingObstruction
      (ArtinLocalAlg.isSmallExtension_truncatedPolyCubeToDualNumbers
        (ZMod 2)).isSquareZeroExtension
      modTwoDualRep ≠ 0 := fun hob ↦
  not_exists_lift_modTwoDualRep ((liftingObstruction_eq_zero_iff_exists_lift _ _).mp hob)

end ModTwoWitness

end GaloisDeformation
