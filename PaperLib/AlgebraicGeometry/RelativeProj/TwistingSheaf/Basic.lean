module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward

/-!
# Invertible Twisting Sheaves, Picard Classes, and Tautological Evaluation on Relative `Proj`

For a graded quasi-coherent algebra `A` on a scheme `X`, this module packages the twisting sheaves
`𝒪_{Proj_X(A)}(n)` on `A.relativeProj` as bundled invertible sheaves and Picard classes, and
constructs the tautological evaluation morphisms `p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)`:

* When the degree-one standard opens `D_+(a)` (`a ∈ Γ(A₁, U)`) cover `Proj(⨁ k, Γ(A_k, U))` over
  every affine open `U ⊆ X` — and in particular whenever `A` is generated in degree one —
  `CategoryTheory.CommMon.relativeProjTwistingInvertibleSheafOfISup`,
  `CategoryTheory.CommMon.relativeProjTwistingInvertibleSheaf`,
  `CategoryTheory.CommMon.relativeProjTwistingClassOfISup`, and
  `CategoryTheory.CommMon.relativeProjTwistingClass` package `𝒪_{Proj_X(A)}(n)` as an invertible
  sheaf and a Picard class in `Pic(Proj_X(A))`, satisfying `[𝒪(n)] = [𝒪(1)] ^ n` and the resulting
  zero, addition, negation, and subtraction laws.
* For `j : ℕ` and `n : ℤ` with `(j : ℤ) = n`,
  `CategoryTheory.CommMon.pullbackToRelativeProjTwistingSheaf` defines the tautological evaluation
  morphism `p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)` adjoint to `A_j ⟶ (p_A)_* 𝒪_{Proj_X(A)}(n)`.

## Main declarations

* `CategoryTheory.CommMon.relativeProjTwistingInvertibleSheafOfISup`,
  `CategoryTheory.CommMon.relativeProjTwistingClassOfISup`,
  `CategoryTheory.CommMon.relativeProjTwistingInvertibleSheaf`,
  `CategoryTheory.CommMon.relativeProjTwistingClass`: bundled invertible twisting sheaves and
  Picard classes on `A.relativeProj`, with their `zpow`, zero, one, addition, negation, and
  subtraction laws.
* `CategoryTheory.CommMon.pullbackToRelativeProjTwistingSheaf`: tautological evaluation morphism
  `p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)` for `(j : ℤ) = n`, together with its adjunction characterization
  and affine-chart formula on pulled-back sections.
-/

public section

open CategoryTheory Limits AlgebraicGeometry DirectSum

universe u

namespace CategoryTheory.CommMon

section Definitions

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- Over a scheme `X`, when the degree-one standard opens `D_+(f)` (`f ∈ Γ(A₁, U)`) cover every
affine chart `Proj (⨁ k, Γ(A_k, U))`, the `n`-th twisting sheaf `𝒪_{Proj_X(A)}(n)` (`n : ℤ`)
bundled as an invertible sheaf on `A.relativeProj`. -/
@[expose]
noncomputable def relativeProjTwistingInvertibleSheafOfISup
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) : TauCeti.AlgebraicGeometry.InvertibleSheaf A.relativeProj :=
  ⟨A.relativeProjTwistingSheaf n, A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h n⟩

/-- Definitional expansion of `CommMon.relativeProjTwistingInvertibleSheafOfISup`. -/
theorem relativeProjTwistingInvertibleSheafOfISup_def
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    A.relativeProjTwistingInvertibleSheafOfISup h n =
      ⟨A.relativeProjTwistingSheaf n,
        A.isInvertible_relativeProjTwistingSheaf_of_iSup_eq_top h n⟩ := by
  rfl

/-- The underlying `𝒪_{Proj_X(A)}`-module of `relativeProjTwistingInvertibleSheafOfISup` is
`A.relativeProjTwistingSheaf n`. -/
@[simp, grind =]
theorem relativeProjTwistingInvertibleSheafOfISup_obj
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    (A.relativeProjTwistingInvertibleSheafOfISup h n).obj = A.relativeProjTwistingSheaf n := by
  rfl

/-- Picard isomorphism class `[𝒪_{Proj_X(A)}(n)] ∈ Pic(Proj_X(A))` (`n : ℤ`) when degree-one
standard opens cover every affine chart of `A`. -/
noncomputable def relativeProjTwistingClassOfISup
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) : TauCeti.AlgebraicGeometry.LineBundleClass A.relativeProj :=
  TauCeti.AlgebraicGeometry.LineBundleClass.mk (A.relativeProjTwistingInvertibleSheafOfISup h n)

/-- Definitional expansion of `CommMon.relativeProjTwistingClassOfISup`. -/
theorem relativeProjTwistingClassOfISup_def
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    A.relativeProjTwistingClassOfISup h n =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (A.relativeProjTwistingInvertibleSheafOfISup h n) := by
  rfl

/-- Integer power law `[𝒪(n)] = [𝒪(1)] ^ n` in `Pic(Proj_X(A))` under the chartwise degree-one
covering hypothesis. -/
theorem relativeProjTwistingClassOfISup_eq_zpow
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    A.relativeProjTwistingClassOfISup h n = A.relativeProjTwistingClassOfISup h 1 ^ n :=
  A.lineBundleClass_relativeProjTwistingSheaf_eq_zpow_of_iSup_eq_top h n

/-- `[𝒪_{Proj_X(A)}(0)] = 1` in `Pic(Proj_X(A))` under the chartwise covering hypothesis. -/
@[simp, grind =]
theorem relativeProjTwistingClassOfISup_zero
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤) :
    A.relativeProjTwistingClassOfISup h 0 = 1 := by
  rw [A.relativeProjTwistingClassOfISup_eq_zpow h 0, zpow_zero]

/-- Explicit characterization of `[𝒪_{Proj_X(A)}(1)]` under the chartwise covering hypothesis. -/
theorem relativeProjTwistingClassOfISup_one
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤) :
    A.relativeProjTwistingClassOfISup h 1 =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (A.relativeProjTwistingInvertibleSheafOfISup h 1) := by
  rfl

/-- Additivity of twisting degrees becomes multiplication in `Pic(Proj_X(A))` under the chartwise
covering hypothesis. -/
theorem relativeProjTwistingClassOfISup_add
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (m n : ℤ) :
    A.relativeProjTwistingClassOfISup h (m + n) =
      A.relativeProjTwistingClassOfISup h m * A.relativeProjTwistingClassOfISup h n := by
  rw [A.relativeProjTwistingClassOfISup_eq_zpow h (m + n),
    A.relativeProjTwistingClassOfISup_eq_zpow h m,
    A.relativeProjTwistingClassOfISup_eq_zpow h n, zpow_add]

/-- Negating the twisting degree inverts `[𝒪_{Proj_X(A)}(n)]` in `Pic(Proj_X(A))` under the
chartwise covering hypothesis. -/
@[simp, grind =]
theorem relativeProjTwistingClassOfISup_neg
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    A.relativeProjTwistingClassOfISup h (-n) = (A.relativeProjTwistingClassOfISup h n)⁻¹ := by
  rw [A.relativeProjTwistingClassOfISup_eq_zpow h (-n),
    A.relativeProjTwistingClassOfISup_eq_zpow h n, zpow_neg]

/-- Subtraction of twisting degrees becomes division in `Pic(Proj_X(A))` under the chartwise
covering hypothesis. -/
theorem relativeProjTwistingClassOfISup_sub
    (h : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (m n : ℤ) :
    A.relativeProjTwistingClassOfISup h (m - n) =
      A.relativeProjTwistingClassOfISup h m / A.relativeProjTwistingClassOfISup h n := by
  rw [A.relativeProjTwistingClassOfISup_eq_zpow h (m - n),
    A.relativeProjTwistingClassOfISup_eq_zpow h m,
    A.relativeProjTwistingClassOfISup_eq_zpow h n, zpow_sub, ← div_eq_mul_inv]

/-- When `A` is generated in degree one, the `n`-th twisting sheaf `𝒪_{Proj_X(A)}(n)` (`n : ℤ`)
bundled as an invertible sheaf on `A.relativeProj`. -/
@[expose]
noncomputable def relativeProjTwistingInvertibleSheaf (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf A.relativeProj :=
  ⟨A.relativeProjTwistingSheaf n, A.isInvertible_relativeProjTwistingSheaf h n⟩

/-- Definitional expansion of `CommMon.relativeProjTwistingInvertibleSheaf`. -/
theorem relativeProjTwistingInvertibleSheaf_def (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    A.relativeProjTwistingInvertibleSheaf h n =
      ⟨A.relativeProjTwistingSheaf n, A.isInvertible_relativeProjTwistingSheaf h n⟩ := by
  rfl

/-- The underlying `𝒪_{Proj_X(A)}`-module of `relativeProjTwistingInvertibleSheaf` is
`A.relativeProjTwistingSheaf n`. -/
@[simp, grind =]
theorem relativeProjTwistingInvertibleSheaf_obj (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    (A.relativeProjTwistingInvertibleSheaf h n).obj = A.relativeProjTwistingSheaf n := by
  rfl

/-- Picard isomorphism class `[𝒪_{Proj_X(A)}(n)] ∈ Pic(Proj_X(A))` (`n : ℤ`) for a graded
quasi-coherent algebra `A` generated in degree one. -/
noncomputable def relativeProjTwistingClass (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    TauCeti.AlgebraicGeometry.LineBundleClass A.relativeProj :=
  TauCeti.AlgebraicGeometry.LineBundleClass.mk (A.relativeProjTwistingInvertibleSheaf h n)

/-- Definitional expansion of `CommMon.relativeProjTwistingClass`. -/
theorem relativeProjTwistingClass_def (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    A.relativeProjTwistingClass h n =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (A.relativeProjTwistingInvertibleSheaf h n) := by
  rfl

/-- `relativeProjTwistingClass` agrees with `relativeProjTwistingClassOfISup` for any degree-one
standard open covering witness `hcov`. -/
theorem relativeProjTwistingClass_eq_ofISup (h : A.IsGeneratedInDegreeOne)
    (hcov : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)
    (n : ℤ) :
    A.relativeProjTwistingClass h n = A.relativeProjTwistingClassOfISup hcov n :=
  TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨Iso.refl _⟩

/-- For every integer `n : ℤ`, `[𝒪_{Proj_X(A)}(n)] = [𝒪_{Proj_X(A)}(1)] ^ n` in
`Pic(Proj_X(A))`. -/
theorem relativeProjTwistingClass_eq_zpow (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    A.relativeProjTwistingClass h n = A.relativeProjTwistingClass h 1 ^ n :=
  A.lineBundleClass_relativeProjTwistingSheaf_eq_zpow h n

/-- `[𝒪_{Proj_X(A)}(0)] = 1` in `Pic(Proj_X(A))`. -/
@[simp, grind =]
theorem relativeProjTwistingClass_zero (h : A.IsGeneratedInDegreeOne) :
    A.relativeProjTwistingClass h 0 = 1 := by
  rw [A.relativeProjTwistingClass_eq_zpow h 0, zpow_zero]

/-- Explicit characterization of the tautological Picard class `[𝒪_{Proj_X(A)}(1)]`. -/
theorem relativeProjTwistingClass_one (h : A.IsGeneratedInDegreeOne) :
    A.relativeProjTwistingClass h 1 =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (A.relativeProjTwistingInvertibleSheaf h 1) := by
  rfl

/-- Additivity of twisting degrees becomes multiplication in `Pic(Proj_X(A))`:
`[𝒪(m + n)] = [𝒪(m)] * [𝒪(n)]`. -/
theorem relativeProjTwistingClass_add (h : A.IsGeneratedInDegreeOne) (m n : ℤ) :
    A.relativeProjTwistingClass h (m + n) =
      A.relativeProjTwistingClass h m * A.relativeProjTwistingClass h n := by
  rw [A.relativeProjTwistingClass_eq_zpow h (m + n),
    A.relativeProjTwistingClass_eq_zpow h m,
    A.relativeProjTwistingClass_eq_zpow h n, zpow_add]

/-- Negating the twisting degree inverts the Picard class: `[𝒪(-n)] = [𝒪(n)]⁻¹`. -/
@[simp, grind =]
theorem relativeProjTwistingClass_neg (h : A.IsGeneratedInDegreeOne) (n : ℤ) :
    A.relativeProjTwistingClass h (-n) = (A.relativeProjTwistingClass h n)⁻¹ := by
  rw [A.relativeProjTwistingClass_eq_zpow h (-n),
    A.relativeProjTwistingClass_eq_zpow h n, zpow_neg]

/-- Subtraction of twisting degrees becomes division in `Pic(Proj_X(A))`. -/
theorem relativeProjTwistingClass_sub (h : A.IsGeneratedInDegreeOne) (m n : ℤ) :
    A.relativeProjTwistingClass h (m - n) =
      A.relativeProjTwistingClass h m / A.relativeProjTwistingClass h n := by
  rw [A.relativeProjTwistingClass_eq_zpow h (m - n),
    A.relativeProjTwistingClass_eq_zpow h m,
    A.relativeProjTwistingClass_eq_zpow h n, zpow_sub, ← div_eq_mul_inv]

/-- The **tautological evaluation morphism**
`ev_{A, j} : p_A^* A_j ⟶ 𝒪_{Proj_X(A)}(n)` (`(j : ℤ) = n`), defined as the `(p_A^*, (p_A)_*)`
adjoint transpose of the pushforward comparison morphism `A.relativeProjToTwistingSheaf h`. -/
noncomputable def pullbackToRelativeProjTwistingSheaf {j : ℕ} {n : ℤ} (h : (j : ℤ) = n) :
    (Scheme.Modules.pullback A.relativeProjToBase).obj (A.X j) ⟶
      A.relativeProjTwistingSheaf n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
    (A.X j) (A.relativeProjTwistingSheaf n)).symm (A.relativeProjToTwistingSheaf h)

/-- Definitional expansion of `CommMon.pullbackToRelativeProjTwistingSheaf`. -/
theorem pullbackToRelativeProjTwistingSheaf_def {j : ℕ} {n : ℤ} (h : (j : ℤ) = n) :
    A.pullbackToRelativeProjTwistingSheaf h =
      ((Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
        (A.X j) (A.relativeProjTwistingSheaf n)).symm (A.relativeProjToTwistingSheaf h) := by
  rfl

/-- Applying the `(p_A^*, (p_A)_*)` adjunction equivalence to
`pullbackToRelativeProjTwistingSheaf` recovers `A.relativeProjToTwistingSheaf h`. -/
@[simp, grind =]
theorem homEquiv_pullbackToRelativeProjTwistingSheaf {j : ℕ} {n : ℤ} (h : (j : ℤ) = n) :
    (Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
        (A.X j) (A.relativeProjTwistingSheaf n) (A.pullbackToRelativeProjTwistingSheaf h) =
      A.relativeProjToTwistingSheaf h :=
  Equiv.apply_symm_apply _ _

/-- The pushforward of `pullbackToRelativeProjTwistingSheaf` precomposed with the adjunction unit
recovers `A.relativeProjToTwistingSheaf h`. -/
@[reassoc]
theorem unit_app_comp_pushforward_map_pullbackToRelativeProjTwistingSheaf {j : ℕ} {n : ℤ}
    (h : (j : ℤ) = n) :
    (Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).unit.app (A.X j) ≫
        (Scheme.Modules.pushforward A.relativeProjToBase).map
          (A.pullbackToRelativeProjTwistingSheaf h) =
      A.relativeProjToTwistingSheaf h :=
  (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase)
    (A.X j) (A.relativeProjTwistingSheaf n) (A.pullbackToRelativeProjTwistingSheaf h)).symm.trans
    (A.homEquiv_pullbackToRelativeProjTwistingSheaf h)

/-- On pulled-back sections `p_A^*(a)` over `p_A⁻¹(V)`, `pullbackToRelativeProjTwistingSheaf`
evaluates to `(A.relativeProjToTwistingSheaf h).app V a`. -/
@[simp, grind =]
theorem pullbackToRelativeProjTwistingSheaf_app_pullbackSections {j : ℕ} {n : ℤ}
    (h : (j : ℤ) = n) (V : X.Opens) (a : Γ(A.X j, V)) :
    (A.pullbackToRelativeProjTwistingSheaf h).app (A.relativeProjToBase ⁻¹ᵁ V)
        (A.relativeProjToBase.pullbackSections (A.X j) V a) =
      (A.relativeProjToTwistingSheaf h).app V a := by
  have happ := congrArg (fun φ ↦ φ.app V a)
    (A.unit_app_comp_pushforward_map_pullbackToRelativeProjTwistingSheaf h)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at happ
  exact (congrArg ((A.pullbackToRelativeProjTwistingSheaf h).app (A.relativeProjToBase ⁻¹ᵁ V))
    (A.relativeProjToBase.pullbackSections_apply (A.X j) V a)).trans happ

/-- In the relative `Proj` chart over an affine open `U` of `X`, the tautological evaluation of a
pulled-back section `p_A^*(a)` (`a ∈ Γ(A_j, U)`) is the homogeneous fraction `a / 1`. -/
theorem π_app_pullbackToRelativeProjTwistingSheaf_app_pullbackSections {j : ℕ} {n : ℤ}
    (h : (j : ℤ) = n) (U : X.AffineZariskiSite) (a : Γ(A.X j, U.toOpens)) :
    ((A.relativeProjTwistingSheafGlueData n).π U).app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        ((A.pullbackToRelativeProjTwistingSheaf h).app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
          (A.relativeProjToBase.pullbackSections (A.X j) U.toOpens a)) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) h
        (colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens))
        ⟨DirectSum.of _ j a, A.of_mem_gradedSectionsGrading j a⟩ := by
  rw [A.pullbackToRelativeProjTwistingSheaf_app_pullbackSections h U.toOpens a]
  exact A.π_app_relativeProjToTwistingSheaf_app h U a

end Definitions

end CategoryTheory.CommMon
