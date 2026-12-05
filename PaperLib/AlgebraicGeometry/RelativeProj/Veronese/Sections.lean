module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import PaperLib.AlgebraicGeometry.RelativeProj.Veronese.Algebra
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

/-!
# Veronese Graded Algebras: Graded Section-Ring Equivalences

For a scheme `X`, an `ℕ`-graded commutative `𝒪_X`-algebra `A`, `d : ℕ`, and an open `U ⊆ X`, this
module constructs the canonical degree-wise `Γ(X, U)`-linear identification
`Γ((A.veronese d).X n, U) ≃ₗ[Γ(X, U)] Γ(A.X (n * d), U)`, the canonical `Γ(X, U)`-algebra
homomorphism `(A.veronese d)(U) →ₐ[Γ(X, U)] A(U)^{(d)}` into the reindexed `d`-th Veronese
subalgebra, its compatibility with open restriction and graded algebra morphisms, and for
`[NeZero d]` (`d ≥ 1`) the canonical graded isomorphism
`(A.veronese d)(U) ≃ₐ[Γ(X, U)] A(U)^{(d)}` together with the corresponding graded ring
homomorphisms into `veroneseSubmodule` and `veroneseGrade`.

## Main declarations

* `CategoryTheory.CommMon.veroneseSectionCast`: degree-wise `Γ(X, U)`-linear equivalence
  `Γ((A.veronese d).X n, U) ≃ₗ[Γ(X, U)] Γ(A.X (n * d), U)`.
* `CategoryTheory.CommMon.veroneseSectionsToSubalgebra`, `veroneseSectionsAlgEquiv`: the
  canonical `Γ(X, U)`-algebra homomorphism `(A.veronese d)(U) →ₐ[Γ(X, U)] A(U)^{(d)}` and, for
  `[NeZero d]`, its `Γ(X, U)`-algebra equivalence.
* `CategoryTheory.CommMon.veroneseSectionsToSubalgebra_restrictGradedSections`,
  `veroneseSectionsToSubalgebra_gradedSectionsMap`: compatibility with open restriction and
  graded algebra morphisms.
* `CategoryTheory.CommMon.veroneseSectionsSubmoduleGradedHom`,
  `veroneseSectionsSubmoduleGradedHomInv`, `veroneseSectionsGradedHom`,
  `veroneseSectionsGradedHomInv`, `veroneseSectionsGradedHom_leftInv`,
  `veroneseSectionsGradedHom_rightInv`: mutually inverse graded ring homomorphisms between
  `(A.veronese d).gradedSectionsGrading U` and `veroneseSubmodule` / `veroneseGrade`.
-/

public section

open CategoryTheory MonoidalCategory DirectSum

universe u

namespace CategoryTheory.CommMon
open _root_.AlgebraicGeometry
noncomputable section VeroneseSections
variable {X : Scheme.{u}}
private lemma eqToHom_app_comp {M N P : X.Modules} (h1 : M = N) (h2 : N = P) (U : X.Opens)
    (x : Γ(M, U)) :
    (eqToHom h2).app U ((eqToHom h1).app U x) = (eqToHom (h1.trans h2)).app U x := by
  subst h1 h2; simp

private lemma eqToHom_map_apply {M N : X.Modules} (h : M = N) {U V : X.Opens} (i : V ⟶ U)
    (s : Γ(M, U)) :
    (eqToHom h).app V (M.val.map i.op s) = N.val.map i.op ((eqToHom h).app U s) := by
  subst h; simp; rfl

private lemma directSum_of_eqToHom_app {A : CommMon (GradedObject ℕ X.Modules)}
    (U : X.Opens) {a b : ℕ} (h : a = b) (x : Γ(A.X a, U)) :
    DirectSum.of (fun n ↦ Γ(A.X n, U)) b ((eqToHom (congrArg A.X h)).app U x) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) a x := by subst h; simp

/-- Canonical `Γ(X, U)`-linear identification `Γ((A.veronese d).X n, U) ≃ₗ[Γ(X, U)]
Γ(A.X (n * d), U)`. -/
def veroneseSectionCast (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) (U : X.Opens) (n : ℕ) :
    Γ((A.veronese d).X n, U) ≃ₗ[Γ(X, U)] Γ(A.X (n * d), U) where
  toFun s := (eqToHom (A.veronese_X d n)).app U s
  map_add' _ _ := map_add _ _ _
  map_smul' r s := (eqToHom (A.veronese_X d n)).app_smul r s
  invFun s := (eqToHom (A.veronese_X d n).symm).app U s
  left_inv s := (eqToHom_app_comp (A.veronese_X d n) (A.veronese_X d n).symm U s).trans <| by simp
  right_inv s := (eqToHom_app_comp (A.veronese_X d n).symm (A.veronese_X d n) U s).trans <| by simp

/-- Evaluation of `veroneseSectionCast A d U n` via the degreewise equality `A.veronese_X d n`. -/
@[simp]
theorem veroneseSectionCast_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (n : ℕ) (s : Γ((A.veronese d).X n, U)) :
    veroneseSectionCast A d U n s = (eqToHom (A.veronese_X d n)).app U s := by rfl

/-- Evaluation of `(veroneseSectionCast A d U n).symm` via `(A.veronese_X d n).symm`. -/
@[simp]
theorem veroneseSectionCast_symm_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (n : ℕ) (s : Γ(A.X (n * d), U)) :
    (veroneseSectionCast A d U n).symm s = (eqToHom (A.veronese_X d n).symm).app U s := by rfl

private def veroneseSectionsPieceLinearMap (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (n : ℕ) :
    Γ((A.veronese d).X n, U) →ₗ[Γ(X, U)]
      GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d where
  toFun x :=
    ⟨DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n x),
      GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul (A.gradedSectionsGrading U)
        (A.of_mem_gradedSectionsGrading (n * d) (veroneseSectionCast A d U n x))⟩
  map_add' x y := Subtype.ext (by
    change DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n (x + y)) =
      DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n x) +
        DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n y)
    rw [map_add, map_add])
  map_smul' r x := Subtype.ext (by
    change DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n (r • x)) =
      r • DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n x)
    rw [map_smul]
    exact DirectSum.of_smul (M := fun m ↦ Γ(A.X m, U)) _ (n * d) r
      (veroneseSectionCast A d U n x))

private lemma veroneseSectionsPieceLinearMap_one (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) :
    veroneseSectionsPieceLinearMap A d U 0
        (GradedMonoid.GOne.one (A := fun m ↦ Γ((A.veronese d).X m, U))) = 1 := by
  apply Subtype.ext
  change DirectSum.of (fun m ↦ Γ(A.X m, U)) (0 * d)
    (veroneseSectionCast A d U 0
      (GradedMonoid.GOne.one (A := fun m ↦ Γ((A.veronese d).X m, U)))) = 1
  rw [CommMon.sections_gOne_def]
  have h1 : veroneseSectionCast A d U 0
      ((A.veronese d).toMon.one.app U
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) 1)) =
      (eqToHom (congrArg A.X (Nat.zero_mul d).symm)).app U
        (A.toMon.one.app U (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) 1)) := by
    change ((A.veronese d).toMon.one ≫ eqToHom (A.veronese_toMon_X d 0)).app U _ = _
    rw [one_veronese, Category.assoc, eqToHom_trans]; rfl
  exact (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) (0 * d)) h1).trans <|
    (directSum_of_eqToHom_app U (Nat.zero_mul d).symm _).trans <|
      (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) 0) (CommMon.sections_gOne_def A U).symm).trans
        (DirectSum.of_zero_one (fun m ↦ Γ(A.X m, U)))

private lemma veroneseSectionsPieceLinearMap_mul (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) {i j : ℕ}
    (x : Γ((A.veronese d).X i, U)) (y : Γ((A.veronese d).X j, U)) :
    veroneseSectionsPieceLinearMap A d U (i + j)
        (GradedMonoid.GMul.mul (A := fun m ↦ Γ((A.veronese d).X m, U)) x y) =
      veroneseSectionsPieceLinearMap A d U i x * veroneseSectionsPieceLinearMap A d U j y := by
  apply Subtype.ext
  change DirectSum.of (fun m ↦ Γ(A.X m, U)) ((i + j) * d)
      (veroneseSectionCast A d U (i + j)
        (GradedMonoid.GMul.mul (A := fun m ↦ Γ((A.veronese d).X m, U)) x y)) =
    DirectSum.of (fun m ↦ Γ(A.X m, U)) (i * d) (veroneseSectionCast A d U i x) *
      DirectSum.of (fun m ↦ Γ(A.X m, U)) (j * d) (veroneseSectionCast A d U j y)
  rw [CommMon.sections_gMul_def]
  have h1 : veroneseSectionCast A d U (i + j)
      (((A.veronese d).toMon.mul i j).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y))) =
      (eqToHom (congrArg A.X (Nat.add_mul i j d).symm)).app U
        ((A.toMon.mul (i * d) (j * d)).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (A.X (i * d)) (A.X (j * d))
            (veroneseSectionCast A d U i x ⊗ₜ veroneseSectionCast A d U j y))) := by
    change ((A.veronese d).toMon.mul i j ≫ eqToHom (A.veronese_toMon_X d (i + j))).app U _ = _
    rw [mul_veronese]
    have haux : ∀ {M₁ M₂ M₃ : X.Modules} (h₁ : M₁ = A.toMon.X (i * d))
        (h₂ : M₂ = A.toMon.X (j * d)) (h₃ : M₃ = A.toMon.X ((i + j) * d))
        (h3' : A.toMon.X (i * d + j * d) = M₃) (a : Γ(M₁, U)) (b : Γ(M₂, U)),
        (((eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ A.toMon.mul (i * d) (j * d) ≫ eqToHom h3') ≫
            eqToHom h₃).app U
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M₁ M₂ (a ⊗ₜ b)) =
          (eqToHom (congrArg A.toMon.X (Nat.add_mul i j d).symm)).app U
            ((A.toMon.mul (i * d) (j * d)).app U
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
                (A.toMon.X (i * d)) (A.toMon.X (j * d))
                ((eqToHom h₁).app U a ⊗ₜ (eqToHom h₂).app U b))) := by
      intro _ _ _ h₁ h₂ h₃ _ a b; subst h₁ h₂ h₃
      simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]; rfl
    exact haux (A.veronese_toMon_X d i) (A.veronese_toMon_X d j)
      (A.veronese_toMon_X d (i + j)) _ x y
  exact (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) ((i + j) * d)) h1).trans <|
    (directSum_of_eqToHom_app U (Nat.add_mul i j d).symm _).trans <|
      (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) (i * d + j * d))
        (CommMon.sections_gMul_def A U _ _).symm).trans
        (DirectSum.of_mul_of (A := fun m ↦ Γ(A.X m, U))
          (veroneseSectionCast A d U i x) (veroneseSectionCast A d U j y)).symm

/-- Over every open `U ⊆ X`, the canonical `Γ(X, U)`-algebra homomorphism
`⨁ n, Γ((A.veronese d).X n, U) →ₐ[Γ(X, U)] A(U)^{(d)}`. -/
def veroneseSectionsToSubalgebra (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) :
    (⨁ n, Γ((A.veronese d).X n, U)) →ₐ[Γ(X, U)]
      GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d :=
  DirectSum.toAlgebra _ _ (veroneseSectionsPieceLinearMap A d U)
    (veroneseSectionsPieceLinearMap_one A d U)
    (fun {_ _} x y ↦ veroneseSectionsPieceLinearMap_mul A d U x y)

private theorem veroneseSectionsToSubalgebra_of (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (n : ℕ) (x : Γ((A.veronese d).X n, U)) :
    A.veroneseSectionsToSubalgebra d U (DirectSum.of _ n x) =
      veroneseSectionsPieceLinearMap A d U n x :=
  (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)

/-- Evaluating `veroneseSectionsToSubalgebra` on a degree-`n` section embeds it into degree `n * d`.
-/
@[simp] theorem coe_veroneseSectionsToSubalgebra_of (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (n : ℕ) (x : Γ((A.veronese d).X n, U)) :
    ((A.veroneseSectionsToSubalgebra d U (DirectSum.of _ n x) :
        GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
        ⨁ m, Γ(A.X m, U)) =
      DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d) (veroneseSectionCast A d U n x) :=
  congrArg Subtype.val (veroneseSectionsToSubalgebra_of A d U n x)

/-- For `[NeZero d]`, the degree-`(n * d)` component of `veroneseSectionsToSubalgebra A d U z` is
`veroneseSectionCast A d U n (z n)`. -/
@[simp] theorem coe_veroneseSectionsToSubalgebra_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) (z : ⨁ n, Γ((A.veronese d).X n, U)) (n : ℕ) :
    ((A.veroneseSectionsToSubalgebra d U z :
        GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
        ⨁ m, Γ(A.X m, U)) (n * d) =
      veroneseSectionCast A d U n (z n) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [coe_veroneseSectionsToSubalgebra_of]
    by_cases hkn : k = n
    · subst hkn
      rw [DirectSum.of_eq_same (β := fun m ↦ Γ(A.X m, U)),
        DirectSum.of_eq_same (β := fun m ↦ Γ((A.veronese d).X m, U))]
    · have hmul : n * d ≠ k * d := fun h ↦ hkn (Nat.eq_of_mul_eq_mul_right (NeZero.pos d) h.symm)
      rw [DirectSum.of_eq_of_ne (β := fun m ↦ Γ(A.X m, U)) _ _ _ hmul,
        DirectSum.of_eq_of_ne (β := fun m ↦ Γ((A.veronese d).X m, U)) _ _ _ (Ne.symm hkn), map_zero]
  | add _ _ hx hy => simp only [map_add, Subalgebra.coe_add, DirectSum.add_apply, hx, hy]

private lemma coe_decompose_gradedSectionsGrading (A : CommMon (GradedObject ℕ X.Modules))
    (U : X.Opens) (y : ⨁ k, Γ(A.X k, U)) (m : ℕ) :
    ((DirectSum.decompose (A.gradedSectionsGrading U) y m :
        A.gradedSectionsGrading U m) : ⨁ k, Γ(A.X k, U)) =
      DirectSum.of (fun k ↦ Γ(A.X k, U)) m (y m) := by
  classical
  have hdec := DirectSum.decompose_sum (A.gradedSectionsGrading U)
    (f := fun k ↦ DirectSum.of (fun l ↦ Γ(A.X l, U)) k (y k)) y.support
  rw [DirectSum.sum_support_of y] at hdec
  have hval := congrArg (fun f ↦ (f m : ⨁ l, Γ(A.X l, U))) hdec
  rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum] at hval; rw [hval]
  by_cases hm : m ∈ y.support
  · rw [Finset.sum_eq_single m]
    · exact DirectSum.decompose_of_mem_same _ (A.of_mem_gradedSectionsGrading m (y m))
    · intro b _ hbm
      exact DirectSum.decompose_of_mem_ne _ (A.of_mem_gradedSectionsGrading b (y b)) hbm
    · intro hm'; exact absurd hm hm'
  · rw [DFinsupp.notMem_support_iff.mp hm, map_zero]
    exact Finset.sum_eq_zero fun b hb ↦
      DirectSum.decompose_of_mem_ne _ (A.of_mem_gradedSectionsGrading b (y b)) (fun h ↦ hm (h ▸ hb))

/-- For `[NeZero d]`, the canonical `Γ(X, U)`-algebra isomorphism
`(⨁ n, Γ((A.veronese d).X n, U)) ≃ₐ[Γ(X, U)] A(U)^{(d)}`. -/
def veroneseSectionsAlgEquiv (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    (⨁ n, Γ((A.veronese d).X n, U)) ≃ₐ[Γ(X, U)]
      GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d :=
  AlgEquiv.ofBijective (A.veroneseSectionsToSubalgebra d U)
    ⟨fun x y hxy ↦ DFinsupp.ext fun n ↦ (veroneseSectionCast A d U n).injective <| by
      have h := congrArg (fun w : GradedAlgebra.veroneseSubalgebra
        (A.gradedSectionsGrading U) d ↦ (w : ⨁ m, Γ(A.X m, U)) (n * d)) hxy
      rwa [coe_veroneseSectionsToSubalgebra_apply, coe_veroneseSectionsToSubalgebra_apply] at h,
    fun ⟨y, hy⟩ ↦ by
      classical
      let z : ⨁ n, Γ((A.veronese d).X n, U) :=
        ∑ m ∈ y.support, if h : d ∣ m then
          DirectSum.of (fun n ↦ Γ((A.veronese d).X n, U)) (m / d)
            ((veroneseSectionCast A d U (m / d)).symm
              ((eqToHom (congrArg A.X (Nat.div_mul_cancel h).symm)).app U (y m)))
        else 0
      refine ⟨z, Subtype.ext ?_⟩
      change ((A.veroneseSectionsToSubalgebra d U z : _) : ⨁ m, Γ(A.X m, U)) = y
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      conv_rhs => rw [← DirectSum.sum_support_of y]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hdm
      · rw [coe_veroneseSectionsToSubalgebra_of, LinearEquiv.apply_symm_apply]
        exact directSum_of_eqToHom_app U (Nat.div_mul_cancel hdm).symm (y m)
      · rw [map_zero, ZeroMemClass.coe_zero, ← coe_decompose_gradedSectionsGrading A U y m]
        exact ((GradedAlgebra.mem_veroneseSubalgebra_iff _).mp hy m hdm).symm⟩

/-- Underlying map of `veroneseSectionsAlgEquiv` agrees with `veroneseSectionsToSubalgebra`. -/
@[simp]
theorem veroneseSectionsAlgEquiv_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) (z : ⨁ n, Γ((A.veronese d).X n, U)) :
    A.veroneseSectionsAlgEquiv d U z = A.veroneseSectionsToSubalgebra d U z := by rfl

/-- Compatibility of `veroneseSectionsToSubalgebra` with open restriction `i : V ⟶ U`. -/
theorem veroneseSectionsToSubalgebra_restrictGradedSections
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) {U V : X.Opens} (i : V ⟶ U)
    (x : ⨁ n, Γ((A.veronese d).X n, U)) :
    ((A.veroneseSectionsToSubalgebra d V ((A.veronese d).restrictGradedSections i x) :
        GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading V) d) :
        ⨁ m, Γ(A.X m, V)) =
      A.restrictGradedSections i
        ((A.veroneseSectionsToSubalgebra d U x :
          GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
          ⨁ m, Γ(A.X m, U)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n s =>
    rw [(A.veronese d).restrictGradedSections_of, coe_veroneseSectionsToSubalgebra_of,
      coe_veroneseSectionsToSubalgebra_of, A.restrictGradedSections_of]
    exact congrArg (DirectSum.of (fun m ↦ Γ(A.X m, V)) (n * d))
      (eqToHom_map_apply (A.veronese_X d n) i s)
  | add _ _ hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]

/-- Compatibility of `veroneseSectionsToSubalgebra` with graded algebra morphisms `φ : B ⟶ A`. -/
theorem veroneseSectionsToSubalgebra_gradedSectionsMap
    {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) (d : ℕ) (U : X.Opens)
    (x : ⨁ n, Γ((B.veronese d).X n, U)) :
    ((A.veroneseSectionsToSubalgebra d U (gradedSectionsMap (veroneseMap φ d) U x) :
        GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
        ⨁ m, Γ(A.X m, U)) =
      gradedSectionsMap φ U
        ((B.veroneseSectionsToSubalgebra d U x :
          GradedAlgebra.veroneseSubalgebra (B.gradedSectionsGrading U) d) :
          ⨁ m, Γ(B.X m, U)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n s =>
    have h1 := gradedSectionsMap_of (veroneseMap φ d) U n s
    have h2 : ((A.veroneseSectionsToSubalgebra d U
        (DirectSum.of (fun i ↦ Γ((A.veronese d).X i, U)) n
          ((veroneseMap φ d).hom.hom n |>.app U s)) : _) : ⨁ m, Γ(A.X m, U)) =
        DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d)
          (veroneseSectionCast A d U n (((veroneseMap φ d).hom.hom n).app U s)) :=
      coe_veroneseSectionsToSubalgebra_of A d U n _
    have h3 : veroneseSectionCast A d U n (((veroneseMap φ d).hom.hom n).app U s) =
        (φ.hom.hom (n * d)).app U (veroneseSectionCast B d U n s) := by
      change ((veroneseMap φ d).hom.hom n ≫ eqToHom (A.veronese_toMon_X d n)).app U s = _
      rw [veroneseMap_hom_hom, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]; rfl
    exact (congrArg (fun w ↦ ((A.veroneseSectionsToSubalgebra d U w : _) : ⨁ m, Γ(A.X m, U)))
      h1).trans <| h2.trans <| (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, U)) (n * d)) h3).trans <|
        (gradedSectionsMap_of φ U (n * d) (veroneseSectionCast B d U n s)).symm.trans <|
          congrArg (gradedSectionsMap φ U) (coe_veroneseSectionsToSubalgebra_of B d U n s).symm
  | add _ _ hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]

/-- Graded ring homomorphism `(A.veronese d)(U) →+*ᵍ veroneseSubmodule (A(U)) d`. -/
def veroneseSectionsSubmoduleGradedHom (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) :
    (A.veronese d).gradedSectionsGrading U →+*ᵍ
      GradedAlgebra.veroneseSubmodule (A.gradedSectionsGrading U) d where
  __ := (A.veroneseSectionsToSubalgebra d U).toRingHom
  map_mem {n _} hx := by
    obtain ⟨s, rfl⟩ := DirectSum.mem_summand.mp hx
    rw [GradedAlgebra.mem_veroneseSubmodule_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_veroneseSectionsToSubalgebra_of]
    exact A.of_mem_gradedSectionsGrading (n * d) (veroneseSectionCast A d U n s)

/-- Underlying evaluation of `veroneseSectionsSubmoduleGradedHom` agrees with
`veroneseSectionsToSubalgebra`. -/
@[simp]
theorem veroneseSectionsSubmoduleGradedHom_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (x : ⨁ n, Γ((A.veronese d).X n, U)) :
    A.veroneseSectionsSubmoduleGradedHom d U x = A.veroneseSectionsToSubalgebra d U x := by rfl

/-- Inverse graded ring homomorphism `veroneseSubmodule (A(U)) d →+*ᵍ (A.veronese d)(U)`. -/
def veroneseSectionsSubmoduleGradedHomInv (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    GradedAlgebra.veroneseSubmodule (A.gradedSectionsGrading U) d →+*ᵍ
      (A.veronese d).gradedSectionsGrading U where
  __ := (A.veroneseSectionsAlgEquiv d U).symm.toRingEquiv.toRingHom
  map_mem {n y} hy := by
    obtain ⟨s, hs⟩ := DirectSum.mem_summand.mp
      ((GradedAlgebra.mem_veroneseSubmodule_iff (A.gradedSectionsGrading U)).mp hy)
    have hval : (A.veroneseSectionsAlgEquiv d U).symm y =
        DirectSum.of (fun m ↦ Γ((A.veronese d).X m, U)) n
          ((veroneseSectionCast A d U n).symm s) :=
      (A.veroneseSectionsAlgEquiv d U).symm_apply_eq.mpr <| Subtype.ext <| by
        rw [veroneseSectionsAlgEquiv_apply, coe_veroneseSectionsToSubalgebra_of,
          LinearEquiv.apply_symm_apply, hs]
    exact hval ▸ (A.veronese d).of_mem_gradedSectionsGrading n
      ((veroneseSectionCast A d U n).symm s)

/-- Underlying evaluation of `veroneseSectionsSubmoduleGradedHomInv` agrees with
`(A.veroneseSectionsAlgEquiv d U).symm`. -/
@[simp]
theorem veroneseSectionsSubmoduleGradedHomInv_apply (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens)
    (y : GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
    A.veroneseSectionsSubmoduleGradedHomInv d U y =
      (A.veroneseSectionsAlgEquiv d U).symm y := by rfl

private def veroneseSubalgebraToSubring {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (d : ℕ) :
    GradedAlgebra.veroneseSubalgebra ℬ d ≃+* GradedRing.veroneseSubring ℬ d where
  toFun x := ⟨x.1, (GradedRing.mem_veroneseSubring_iff ℬ).mpr
    ((GradedAlgebra.mem_veroneseSubalgebra_iff ℬ).mp x.2)⟩
  invFun y := ⟨y.1, (GradedAlgebra.mem_veroneseSubalgebra_iff ℬ).mpr
    ((GradedRing.mem_veroneseSubring_iff ℬ).mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Graded ring homomorphism `(A.veronese d)(U) →+*ᵍ veroneseGrade (A(U)) d`. -/
def veroneseSectionsGradedHom (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) (U : X.Opens) :
    (A.veronese d).gradedSectionsGrading U →+*ᵍ
      GradedRing.veroneseGrade (A.gradedSectionsGrading U) d where
  __ := (veroneseSubalgebraToSubring (A.gradedSectionsGrading U) d).toRingHom.comp
    (A.veroneseSectionsToSubalgebra d U).toRingHom
  map_mem hx := (GradedRing.mem_veroneseGrade_iff _).mpr <|
    (GradedAlgebra.mem_veroneseSubmodule_iff _).mp
      ((A.veroneseSectionsSubmoduleGradedHom d U).map_mem hx)

/-- Inverse graded ring homomorphism `veroneseGrade (A(U)) d →+*ᵍ (A.veronese d)(U)`. -/
def veroneseSectionsGradedHomInv (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    GradedRing.veroneseGrade (A.gradedSectionsGrading U) d →+*ᵍ
      (A.veronese d).gradedSectionsGrading U where
  __ := (A.veroneseSectionsAlgEquiv d U).symm.toRingEquiv.toRingHom.comp
    (veroneseSubalgebraToSubring (A.gradedSectionsGrading U) d).symm.toRingHom
  map_mem hy := (A.veroneseSectionsSubmoduleGradedHomInv d U).map_mem
    ((GradedAlgebra.mem_veroneseSubmodule_iff _).mpr ((GradedRing.mem_veroneseGrade_iff _).mp hy))

/-- Underlying section in `⨁ m, Γ(A.X m, U)` of `veroneseSectionsGradedHom A d U x`. -/
@[simp]
theorem coe_veroneseSectionsGradedHom (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) (U : X.Opens) (x : ⨁ n, Γ((A.veronese d).X n, U)) :
    ((A.veroneseSectionsGradedHom d U x :
        GradedRing.veroneseSubring (A.gradedSectionsGrading U) d) : ⨁ m, Γ(A.X m, U)) =
      ((A.veroneseSectionsToSubalgebra d U x :
        GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading U) d) :
        ⨁ m, Γ(A.X m, U)) := by rfl

/-- For `[NeZero d]`, `veroneseSectionsGradedHomInv` is a left inverse to
`veroneseSectionsGradedHom`. -/
theorem veroneseSectionsGradedHom_leftInv (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    Function.LeftInverse (A.veroneseSectionsGradedHomInv d U)
      (A.veroneseSectionsGradedHom d U) := fun x ↦
  (congrArg (A.veroneseSectionsAlgEquiv d U).symm
    (((veroneseSubalgebraToSubring (A.gradedSectionsGrading U) d).symm_apply_apply _).trans
      (A.veroneseSectionsAlgEquiv_apply d U x).symm)).trans
    ((A.veroneseSectionsAlgEquiv d U).symm_apply_apply x)

/-- For `[NeZero d]`, `veroneseSectionsGradedHomInv` is a right inverse to
`veroneseSectionsGradedHom`. -/
theorem veroneseSectionsGradedHom_rightInv (A : CommMon (GradedObject ℕ X.Modules))
    (d : ℕ) [NeZero d] (U : X.Opens) :
    Function.RightInverse (A.veroneseSectionsGradedHomInv d U)
      (A.veroneseSectionsGradedHom d U) := fun y ↦
  (congrArg (veroneseSubalgebraToSubring (A.gradedSectionsGrading U) d)
    ((A.veroneseSectionsAlgEquiv_apply d U _).symm.trans
      ((A.veroneseSectionsAlgEquiv d U).apply_symm_apply _))).trans
    ((veroneseSubalgebraToSubring (A.gradedSectionsGrading U) d).apply_symm_apply y)

end VeroneseSections
end CategoryTheory.CommMon
