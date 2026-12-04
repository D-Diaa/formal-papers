module

public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

import PaperLib.AlgebraicGeometry.Picard.Ample

import all PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle

/-!
# Grothendieck Projective Bundles, Twisting Sheaves, and Quotient Functoriality

Building on the relative projective bundle construction
`AlgebraicGeometry.Scheme.projectiveBundle` from
`PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle`, this module develops the invertible
twisting-sheaf and Picard-class calculus on $\mathbb{P}_X(\mathcal{E})$, the symmetric-power
pushforward comparison morphisms $\mathrm{Sym}^j_{\mathcal{O}_X}(\mathcal{E}) \to
(\pi_{\mathcal{E}})_* \mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(j)$, the general affine-base scheme
isomorphism, finiteness and properness bridges for finite locally free sheaves, and degreewise
epimorphism preservation together with contravariant functoriality of quotient closed immersions
$\mathbb{P}_X(\varphi)$.

## Main declarations

* `AlgebraicGeometry.Scheme.projectiveBundleTwistingInvertibleSheaf`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingClass`: bundled invertible twisting sheaves
  $\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)$ and their Picard classes in
  $\mathrm{Pic}(\mathbb{P}_X(\mathcal{E}))$.
* `AlgebraicGeometry.Scheme.projectiveBundleTwistingSheafMul`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingSheafTensorProductIso`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingClass_eq_zpow`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingClass_zero`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingClass_add`: chartwise section multiplication,
  tensor-product isomorphisms $\mathcal{O}(m) \otimes \mathcal{O}(n) \cong \mathcal{O}(m + n)$,
  and integer power laws $[\mathcal{O}(n)] = [\mathcal{O}(1)]^n$.
* `AlgebraicGeometry.Scheme.projectiveBundleSymToTwistingSheaf`,
  `AlgebraicGeometry.Scheme.π_app_projectiveBundleSymToTwistingSheaf_app`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingSheafMul_symToTwistingSheaf_app`: the
  symmetric-power pushforward comparison morphism $\mathrm{Sym}^j_{\mathcal{O}_X}(\mathcal{E}) \to
  (\pi_{\mathcal{E}})_* \mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(j)$, its affine-chart fraction
  description $a \mapsto a / 1$, and its compatibility with symmetric-power multiplication.
* `AlgebraicGeometry.Scheme.projectiveBundleAffineIso`,
  `AlgebraicGeometry.Scheme.quasiCompact_projectiveBundleToBase`,
  `AlgebraicGeometry.Scheme.locallyOfFiniteType_projectiveBundleToBase`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isFiniteType_toQuasicoherent_obj`,
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree`: general
  affine-base comparison with $\mathrm{Proj}$ and properness/projectivity bridges for finite
  locally free sheaves.
* `AlgebraicGeometry.Scheme.epi_symmetricPower_map_of_epi`,
  `AlgebraicGeometry.Scheme.epi_gradedSymmetricAlgebra_map_hom`,
  `AlgebraicGeometry.Scheme.projectiveBundleMapOfEpi_id`,
  `AlgebraicGeometry.Scheme.projectiveBundleMapOfEpi_comp`: epimorphism preservation in all
  symmetric degrees and contravariant functoriality of $\mathbb{P}_X(\varphi)$.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Invertible twisting sheaves, tensor powers, and symmetric-power pushforwards -/

section TwistingAndPushforward

variable (X : Scheme.{u}) (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X)

/-- The `n`-th twisting sheaf $\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)$ (`n : ℤ`) bundled as an
invertible sheaf on `X.projectiveBundle E`. -/
@[expose]
noncomputable def projectiveBundleTwistingInvertibleSheaf (n : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (X.projectiveBundle E) :=
  ⟨X.projectiveBundleTwistingSheaf E n, inferInstance⟩

/-- Definitional expansion of `Scheme.projectiveBundleTwistingInvertibleSheaf`. -/
theorem projectiveBundleTwistingInvertibleSheaf_def (n : ℤ) :
    X.projectiveBundleTwistingInvertibleSheaf E n =
      ⟨X.projectiveBundleTwistingSheaf E n, X.isInvertible_projectiveBundleTwistingSheaf E n⟩ := by
  rfl

/-- The underlying $\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}$-module of
`X.projectiveBundleTwistingInvertibleSheaf E n` is `X.projectiveBundleTwistingSheaf E n`. -/
@[simp, grind =]
theorem projectiveBundleTwistingInvertibleSheaf_obj (n : ℤ) :
    (X.projectiveBundleTwistingInvertibleSheaf E n).obj = X.projectiveBundleTwistingSheaf E n := by
  rfl

/-- The Picard isomorphism class $[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)] \in
\mathrm{Pic}(\mathbb{P}_X(\mathcal{E}))$ of the `n`-th twisting sheaf (`n : ℤ`). -/
noncomputable def projectiveBundleTwistingClass (n : ℤ) :
    TauCeti.AlgebraicGeometry.LineBundleClass (X.projectiveBundle E) :=
  TauCeti.AlgebraicGeometry.LineBundleClass.mk (X.projectiveBundleTwistingInvertibleSheaf E n)

/-- Definitional expansion of `Scheme.projectiveBundleTwistingClass`. -/
theorem projectiveBundleTwistingClass_def (n : ℤ) :
    X.projectiveBundleTwistingClass E n =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (X.projectiveBundleTwistingInvertibleSheaf E n) := by
  rfl

/-- Over every affine open `U` of `X`, the standard homogeneous opens `D_+(f)` of degree-one
sections `f` cover the chart `Proj (⨁ k, Γ(Sym^k E, U))`. -/
theorem iSup_basicOpen_gradedSymmetricAlgebra_eq_top (U : X.Opens) (hU : IsAffineOpen U) :
    ⨆ f : (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj).gradedSectionsGrading
        U 1,
      Proj.basicOpen
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj).gradedSectionsGrading U)
        f = ⊤ :=
  Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
    (CommMon.isGeneratedInDegreeOne_iff.mp
      (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) U hU)

/-- Chartwise multiplication of sections of twisting sheaves on `X.projectiveBundle E`, giving a
`Γ(X.projectiveBundle E, W)`-bilinear map
`Γ(W, 𝒪(m)) →ₗ Γ(W, 𝒪(n)) →ₗ Γ(W, 𝒪(m + n))`. -/
noncomputable def projectiveBundleTwistingSheafMul (W : (X.projectiveBundle E).Opens) (m n : ℤ) :
    Γ(X.projectiveBundleTwistingSheaf E m, W) →ₗ[Γ(X.projectiveBundle E, W)]
      Γ(X.projectiveBundleTwistingSheaf E n, W) →ₗ[Γ(X.projectiveBundle E, W)]
        Γ(X.projectiveBundleTwistingSheaf E (m + n), W) :=
  (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj).relativeProjTwistingSheafMul
    W m n

/-- Definitional expansion of `Scheme.projectiveBundleTwistingSheafMul`. -/
theorem projectiveBundleTwistingSheafMul_def (W : (X.projectiveBundle E).Opens) (m n : ℤ) :
    X.projectiveBundleTwistingSheafMul E W m n =
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
        ).relativeProjTwistingSheafMul W m n := by
  rfl

/-- In the relative `Proj` chart over an affine open `U` of `X`, `projectiveBundleTwistingSheafMul`
acts as chartwise section multiplication on `Proj (⨁ k, Γ(Sym^k E, U))`. -/
@[simp]
theorem π_app_projectiveBundleTwistingSheafMul {W : (X.projectiveBundle E).Opens} {m n : ℤ}
    (U : X.AffineZariskiSite) (s : Γ(X.projectiveBundleTwistingSheaf E m, W))
    (t : Γ(X.projectiveBundleTwistingSheaf E n, W)) :
    (((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
        ).relativeProjTwistingSheafGlueData (m + n)).π U).app W
        (X.projectiveBundleTwistingSheafMul E W m n s t) =
      Proj.twistingSheaf.mul
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj).gradedSectionsGrading
          U.toOpens)
        (colimit.ι
          ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
            ).relativeProjGluingData.functor) U ⁻¹ᵁ W)
        m n
        (((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
          ).relativeProjTwistingSheafGlueData m).π U |>.app W s)
        (((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
          ).relativeProjTwistingSheafGlueData n).π U |>.app W t) :=
  CommMon.π_app_relativeProjTwistingSheafMul U s t

/-- Section multiplication `projectiveBundleTwistingSheafMul` commutes with restriction along open
inclusions on `X.projectiveBundle E`. -/
@[simp]
theorem res_projectiveBundleTwistingSheafMul {W W' : (X.projectiveBundle E).Opens} (i : W' ⟶ W)
    {m n : ℤ} (s : Γ(X.projectiveBundleTwistingSheaf E m, W))
    (t : Γ(X.projectiveBundleTwistingSheaf E n, W)) :
    (X.projectiveBundleTwistingSheaf E (m + n)).presheaf.map i.op
        (X.projectiveBundleTwistingSheafMul E W m n s t) =
      X.projectiveBundleTwistingSheafMul E W' m n
        ((X.projectiveBundleTwistingSheaf E m).presheaf.map i.op s)
        ((X.projectiveBundleTwistingSheaf E n).presheaf.map i.op t) :=
  CommMon.res_relativeProjTwistingSheafMul i s t

/-- Canonical tensor-product isomorphism
$\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(m) \otimes_{\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}}
\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n) \cong \mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(m + n)$
induced by chartwise multiplication of sections. -/
noncomputable def projectiveBundleTwistingSheafTensorProductIso (m n : ℤ) :
    TauCeti.SheafOfModules.tensorProduct (X.projectiveBundle E).sheaf
      (X.projectiveBundleTwistingSheaf E m) (X.projectiveBundleTwistingSheaf E n) ≅
      X.projectiveBundleTwistingSheaf E (m + n) :=
  (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
    ).relativeProjTwistingSheafTensorProductIso m n
    (X.iSup_basicOpen_gradedSymmetricAlgebra_eq_top E)

/-- Definitional expansion of `Scheme.projectiveBundleTwistingSheafTensorProductIso`. -/
theorem projectiveBundleTwistingSheafTensorProductIso_def (m n : ℤ) :
    X.projectiveBundleTwistingSheafTensorProductIso E m n =
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
        ).relativeProjTwistingSheafTensorProductIso m n
        (X.iSup_basicOpen_gradedSymmetricAlgebra_eq_top E) := by
  rfl

/-- On pure tensors `s ⊗ₜ t` of sections over `W`, `projectiveBundleTwistingSheafTensorProductIso`
agrees with `projectiveBundleTwistingSheafMul`. -/
@[simp]
theorem projectiveBundleTwistingSheafTensorProductIso_hom_tmul (m n : ℤ)
    (W : (X.projectiveBundle E).Opens) (s : Γ(X.projectiveBundleTwistingSheaf E m, W))
    (t : Γ(X.projectiveBundleTwistingSheaf E n, W)) :
    Scheme.Modules.Hom.app
      ((TauCeti.SheafOfModules.tensorProductIso (X.projectiveBundle E).sheaf
        (X.projectiveBundleTwistingSheaf E m) (X.projectiveBundleTwistingSheaf E n)).inv ≫
          (X.projectiveBundleTwistingSheafTensorProductIso E m n).hom) W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (X.projectiveBundle E).ringCatSheaf.obj)
        ).unit.app
          (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := (X.projectiveBundle E).sheaf.obj)
            (X.projectiveBundleTwistingSheaf E m).val
            (X.projectiveBundleTwistingSheaf E n).val)).app (op W) (s ⊗ₜ t)) =
      X.projectiveBundleTwistingSheafMul E W m n s t :=
  CommMon.relativeProjTwistingSheafTensorProductIso_hom_tmul
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj) m n
    (X.iSup_basicOpen_gradedSymmetricAlgebra_eq_top E) W s t

/-- For every integer `n : ℤ`, the Picard class of $\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)$ is
the `n`-th power of $[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(1)]$. -/
theorem projectiveBundleTwistingClass_eq_zpow (n : ℤ) :
    X.projectiveBundleTwistingClass E n = X.projectiveBundleTwistingClass E 1 ^ n :=
  CommMon.lineBundleClass_relativeProjTwistingSheaf_eq_zpow
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj)
    (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) n

/-- The `0`-th twisting sheaf class $[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(0)]$ is the identity
in $\mathrm{Pic}(\mathbb{P}_X(\mathcal{E}))$. -/
@[simp, grind =]
theorem projectiveBundleTwistingClass_zero :
    X.projectiveBundleTwistingClass E 0 = 1 := by
  rw [X.projectiveBundleTwistingClass_eq_zpow E 0, zpow_zero]

/-- Explicit characterization of the tautological class
$[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(1)]$. -/
theorem projectiveBundleTwistingClass_one :
    X.projectiveBundleTwistingClass E 1 =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (X.projectiveBundleTwistingInvertibleSheaf E 1) := by
  rfl

/-- Additivity of twisting degrees becomes multiplication in
$\mathrm{Pic}(\mathbb{P}_X(\mathcal{E}))$: $[\mathcal{O}(m + n)] = [\mathcal{O}(m)] \cdot
[\mathcal{O}(n)]$. -/
theorem projectiveBundleTwistingClass_add (m n : ℤ) :
    X.projectiveBundleTwistingClass E (m + n) =
      X.projectiveBundleTwistingClass E m * X.projectiveBundleTwistingClass E n := by
  rw [X.projectiveBundleTwistingClass_eq_zpow E (m + n),
    X.projectiveBundleTwistingClass_eq_zpow E m,
    X.projectiveBundleTwistingClass_eq_zpow E n, zpow_add]

/-- Negating the twisting degree inverts the Picard class:
$[\mathcal{O}(-n)] = [\mathcal{O}(n)]^{-1}$. -/
@[simp, grind =]
theorem projectiveBundleTwistingClass_neg (n : ℤ) :
    X.projectiveBundleTwistingClass E (-n) = (X.projectiveBundleTwistingClass E n)⁻¹ := by
  rw [X.projectiveBundleTwistingClass_eq_zpow E (-n),
    X.projectiveBundleTwistingClass_eq_zpow E n, zpow_neg]

/-- Subtraction of twisting degrees becomes division in
$\mathrm{Pic}(\mathbb{P}_X(\mathcal{E}))$. -/
theorem projectiveBundleTwistingClass_sub (m n : ℤ) :
    X.projectiveBundleTwistingClass E (m - n) =
      X.projectiveBundleTwistingClass E m / X.projectiveBundleTwistingClass E n := by
  rw [X.projectiveBundleTwistingClass_eq_zpow E (m - n),
    X.projectiveBundleTwistingClass_eq_zpow E m,
    X.projectiveBundleTwistingClass_eq_zpow E n, zpow_sub, ← div_eq_mul_inv]

/-- The symmetric-power pushforward comparison morphism
$\eta_{\mathcal{E}, j} \colon \mathrm{Sym}^j_{\mathcal{O}_X}(\mathcal{E}) \to
(\pi_{\mathcal{E}})_* \mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(j)$ (`j : ℕ`). -/
noncomputable def projectiveBundleSymToTwistingSheaf (j : ℕ) :
    (SheafOfModules.symmetricPower X.sheaf j).obj E.obj ⟶
      (Scheme.Modules.pushforward (X.projectiveBundleToBase E)).obj
        (X.projectiveBundleTwistingSheaf E j) :=
  eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E j).symm ≫
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj).relativeProjToTwistingSheaf
      rfl

/-- Definitional expansion of `Scheme.projectiveBundleSymToTwistingSheaf`. -/
theorem projectiveBundleSymToTwistingSheaf_def (j : ℕ) :
    X.projectiveBundleSymToTwistingSheaf E j =
      eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E j).symm ≫
        (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
          ).relativeProjToTwistingSheaf rfl := by
  rfl

/-- Over an affine open `U` of `X`, `projectiveBundleSymToTwistingSheaf` sends a homogeneous
symmetric-power section `a ∈ Γ(U, Sym^j E)` to the twisting-sheaf section represented on the chart
over `U` by the homogeneous fraction `a / 1`. -/
theorem π_app_projectiveBundleSymToTwistingSheaf_app (j : ℕ) (U : X.AffineZariskiSite)
    (a : Γ((SheafOfModules.symmetricPower X.sheaf j).obj E.obj, U.toOpens)) :
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
    let a' : Γ(A.X j, U.toOpens) :=
      Scheme.Modules.Hom.app
        (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E j).symm)
        U.toOpens a
    ((A.relativeProjTwistingSheafGlueData (j : ℤ)).π U).app
        (X.projectiveBundleToBase E ⁻¹ᵁ U.toOpens)
        (Scheme.Modules.Hom.app (X.projectiveBundleSymToTwistingSheaf E j) U.toOpens a) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : (j : ℤ) = (j : ℤ))
        (colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens))
        ⟨DirectSum.of _ j a', A.of_mem_gradedSectionsGrading j a'⟩ :=
  CommMon.π_app_relativeProjToTwistingSheaf_app
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj) rfl U _

private lemma laxMonoidal_μ_eqToHom_cancel {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {A₁ A₂ B₁ B₂ : C} (e₁ : A₁ = B₁) (e₂ : A₂ = B₂) (e₁₂ : A₁ ⊗ A₂ = B₁ ⊗ B₂) :
    (F.map (eqToHom e₁.symm) ⊗ₘ F.map (eqToHom e₂.symm)) ≫
      Functor.LaxMonoidal.μ F A₁ A₂ ≫ F.map (eqToHom e₁₂) =
      Functor.LaxMonoidal.μ F B₁ B₂ := by
  subst e₁; subst e₂; simp

/-- Multiplicative compatibility of `projectiveBundleSymToTwistingSheaf`: over every open `V` of
`X`, multiplying the images of `a ∈ Γ(V, Sym^i E)` and `b ∈ Γ(V, Sym^j E)` via
`projectiveBundleTwistingSheafMul` agrees with applying `projectiveBundleSymToTwistingSheaf` to
their symmetric-power product in `Γ(V, Sym^{i + j} E)`. -/
theorem projectiveBundleTwistingSheafMul_symToTwistingSheaf_app (i j : ℕ) (V : X.Opens)
    (a : Γ((SheafOfModules.symmetricPower X.sheaf i).obj E.obj, V))
    (b : Γ((SheafOfModules.symmetricPower X.sheaf j).obj E.obj, V)) :
    X.projectiveBundleTwistingSheafMul E (X.projectiveBundleToBase E ⁻¹ᵁ V) i j
        (Scheme.Modules.Hom.app (X.projectiveBundleSymToTwistingSheaf E i) V a)
        (Scheme.Modules.Hom.app (X.projectiveBundleSymToTwistingSheaf E j) V b) =
      Scheme.Modules.Hom.app (X.projectiveBundleSymToTwistingSheaf E (i + j)) V
        (Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul E.obj i j) V
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) _ _ (a ⊗ₜ b))) := by
  let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj
  have ei : A.X i = ((SheafOfModules.symmetricPower X.sheaf i).obj E.obj : X.Modules) :=
    TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E i
  have ej : A.X j = ((SheafOfModules.symmetricPower X.sheaf j).obj E.obj : X.Modules) :=
    TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E j
  have eij : A.X (i + j) =
      ((SheafOfModules.symmetricPower X.sheaf (i + j)).obj E.obj : X.Modules) :=
    TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E (i + j)
  have e_ten : A.X i ⊗ A.X j =
      (((SheafOfModules.symmetricPower X.sheaf i).obj E.obj : X.Modules) ⊗
        ((SheafOfModules.symmetricPower X.sheaf j).obj E.obj : X.Modules)) := by
    rw [ei, ej]; rfl
  let a' : Γ(A.X i, V) := Scheme.Modules.Hom.app (eqToHom ei.symm) V a
  let b' : Γ(A.X j, V) := Scheme.Modules.Hom.app (eqToHom ej.symm) V b
  refine (CommMon.relativeProjTwistingSheafMul_relativeProjToTwistingSheaf_app
    A rfl rfl V a' b').trans ?_
  change (A.relativeProjToTwistingSheaf rfl).app V
      (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, V)) a' b') =
    (A.relativeProjToTwistingSheaf rfl).app V
      (Scheme.Modules.Hom.app (eqToHom eij.symm) V
        (Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul E.obj i j) V
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) _ _ (a ⊗ₜ b))))
  congr 1
  rw [CommMon.sections_gMul_def]
  have hmul : A.toMon.mul i j =
      eqToHom e_ten ≫ SheafOfModules.symmetricPowerMul E.obj i j ≫ eqToHom eij.symm :=
    TauCeti.AlgebraicGeometry.mul_gradedSymmetricAlgebra E i j
  refine (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ V
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) _ _ (a' ⊗ₜ b'))) hmul).trans ?_
  change Scheme.Modules.Hom.app (eqToHom eij.symm) V
      (Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul E.obj i j) V
        (Scheme.Modules.Hom.app (eqToHom e_ten) V
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) _ _ (a' ⊗ₜ b')))) = _
  congr 2
  exact congr($(laxMonoidal_μ_eqToHom_cancel (Scheme.Modules.sectionsFunctor V) ei ej e_ten)
    (a ⊗ₜ b))

end TwistingAndPushforward

/-! ### General affine-base comparison and finite-locally-free properness -/

section AffineBaseComparison

variable (X : Scheme.{u}) [IsAffine X] (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X)

/-- Over an arbitrary affine base scheme `X`, the global chart `U = ⊤` induces a canonical scheme
isomorphism `X.projectiveBundle E ≅ Proj (Sym_{Γ(X, ⊤)} Γ(X, E))`. -/
noncomputable def projectiveBundleAffineIso :
    X.projectiveBundle E ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj (E.obj : X.Modules))) :=
  have : IsIso (Scheme.Opens.ι (⊤ : X.Opens)) := inferInstanceAs (IsIso X.topIso.hom)
  have : IsIso (X.projectiveBundleChart E (isAffineOpen_top X)) :=
    (X.isPullback_projectiveBundleChart E (isAffineOpen_top X)).isIso_snd_of_isIso
  (asIso (X.projectiveBundleChart E (isAffineOpen_top X))).symm

/-- Definitional expansion of `Scheme.projectiveBundleAffineIso`. -/
theorem projectiveBundleAffineIso_def :
    X.projectiveBundleAffineIso E =
      (have : IsIso (Scheme.Opens.ι (⊤ : X.Opens)) := inferInstanceAs (IsIso X.topIso.hom)
       have : IsIso (X.projectiveBundleChart E (isAffineOpen_top X)) :=
         (X.isPullback_projectiveBundleChart E (isAffineOpen_top X)).isIso_snd_of_isIso
       (asIso (X.projectiveBundleChart E (isAffineOpen_top X))).symm) := by
  rfl

/-- The inverse of `projectiveBundleAffineIso` is the global affine chart
`X.projectiveBundleChart E (isAffineOpen_top X)`. -/
theorem projectiveBundleAffineIso_inv :
    (X.projectiveBundleAffineIso E).inv = X.projectiveBundleChart E (isAffineOpen_top X) := by
  rfl

/-- The inverse of `projectiveBundleAffineIso` intertwines `projectiveBundleToBase` with the
projection `projToSpec` followed by `X.isoSpec.inv : Spec Γ(X, ⊤) ⟶ X`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleAffineIso_inv_toBase :
    (X.projectiveBundleAffineIso E).inv ≫ X.projectiveBundleToBase E =
      TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj (E.obj : X.Modules)) ≫ X.isoSpec.inv := by
  rw [projectiveBundleAffineIso_inv, X.projectiveBundleChart_toBase E (isAffineOpen_top X),
    IsAffineOpen.fromSpec_top]

/-- The forward morphism of `projectiveBundleAffineIso` intertwines `projToSpec` with
`X.projectiveBundleToBase E ≫ X.isoSpec.hom`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleAffineIso_hom_projToSpec :
    (X.projectiveBundleAffineIso E).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj (E.obj : X.Modules)) =
      X.projectiveBundleToBase E ≫ X.isoSpec.hom :=
  (X.isoSpec.comp_inv_eq).mp <| (Category.assoc _ _ _).trans <|
    (congrArg ((X.projectiveBundleAffineIso E).hom ≫ ·)
      (X.projectiveBundleAffineIso_inv_toBase E).symm).trans (Iso.hom_inv_id_assoc _ _)

end AffineBaseComparison

section FiniteTypeAndVectorBundles

/-- Whenever `E` is a finite-type quasi-coherent $\mathcal{O}_X$-module, the structure morphism
`X.projectiveBundleToBase E : X.projectiveBundle E ⟶ X` is quasi-compact. -/
theorem quasiCompact_projectiveBundleToBase (X : Scheme.{u})
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X) [E.obj.IsFiniteType] :
    QuasiCompact (X.projectiveBundleToBase E) :=
  inferInstance

/-- Whenever `E` is a finite-type quasi-coherent $\mathcal{O}_X$-module, the structure morphism
`X.projectiveBundleToBase E : X.projectiveBundle E ⟶ X` is locally of finite type. -/
theorem locallyOfFiniteType_projectiveBundleToBase (X : Scheme.{u})
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X) [E.obj.IsFiniteType] :
    LocallyOfFiniteType (X.projectiveBundleToBase E) :=
  inferInstance

/-- Viewing a finite locally free sheaf `E : FiniteLocallyFreeSheaf X` as a quasi-coherent sheaf
via `FiniteLocallyFreeSheaf.toQuasicoherent` preserves finite type of the underlying module sheaf,
enabling automatic synthesis of `IsProper`, `QuasiCompact`, `LocallyOfFiniteType`, and
`IsProjective` on `X.projectiveBundleToBase ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)`. -/
instance _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isFiniteType_toQuasicoherent_obj
    (X : Scheme.{u}) (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) :
    (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).obj
      ).IsFiniteType :=
  inferInstanceAs E.obj.IsFiniteType

/-- Every quasi-coherent sheaf satisfying `QuasicoherentSheaf.isFiniteLocallyFree` is of finite
type as an $\mathcal{O}_X$-module. -/
theorem _root_.TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree
    {X : Scheme.{u}} {E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (hE : TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree X E) :
    E.obj.IsFiniteType :=
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨E.obj, hE⟩
  inferInstanceAs F.obj.IsFiniteType

/-- For any finite locally free quasi-coherent sheaf `E` on `X`, the projective bundle projection
`X.projectiveBundleToBase E` is proper. -/
theorem isProper_projectiveBundleToBase_of_finiteLocallyFree {X : Scheme.{u}}
    {E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (hE : TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree X E) :
    IsProper (X.projectiveBundleToBase E) :=
  have := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree hE
  inferInstance

/-- For any finite locally free quasi-coherent sheaf `E` on `X`, the projective bundle projection
`X.projectiveBundleToBase E` is quasi-compact. -/
theorem quasiCompact_projectiveBundleToBase_of_finiteLocallyFree {X : Scheme.{u}}
    {E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (hE : TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree X E) :
    QuasiCompact (X.projectiveBundleToBase E) :=
  have := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree hE
  inferInstance

/-- For any finite locally free quasi-coherent sheaf `E` on `X`, the projective bundle projection
`X.projectiveBundleToBase E` is locally of finite type. -/
theorem locallyOfFiniteType_projectiveBundleToBase_of_finiteLocallyFree {X : Scheme.{u}}
    {E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (hE : TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree X E) :
    LocallyOfFiniteType (X.projectiveBundleToBase E) :=
  have := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree hE
  inferInstance

/-- For any finite locally free quasi-coherent sheaf `E` on `X`, the projective bundle projection
`X.projectiveBundleToBase E` is projective. -/
theorem isProjective_projectiveBundleToBase_of_finiteLocallyFree {X : Scheme.{u}}
    {E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (hE : TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteLocallyFree X E) :
    IsProjective (X.projectiveBundleToBase E) :=
  have := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isFiniteType_of_isFiniteLocallyFree hE
  inferInstance

/-- Non-vacuity witness: over `Spec K` for any field `K`, the Picard group of the rank-two trivial
projective bundle `(Spec (.of K)).projectiveBundle ⟨tilde (Fin 2 → K), _⟩` is nontrivial. -/
scoped instance instNontrivialLineBundleClassProjectiveBundleSpecRankTwo (K : Type u) [Field K] :
    Nontrivial (TauCeti.AlgebraicGeometry.LineBundleClass
      ((Spec (.of K)).projectiveBundle
        ⟨tilde (R := .of K) (ModuleCat.of K (Fin 2 → K)), inferInstance⟩)) :=
  (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackMulEquiv
    (Scheme.projectiveBundleSpecModuleIso K (Fin 2 → K))).symm.toEquiv.nontrivial

end FiniteTypeAndVectorBundles

/-! ### Functoriality and symmetric-power epimorphisms for sheaf quotients -/

section QuotientFunctoriality

variable {X : Scheme.{u}}

private lemma eqToHom_comp_middle_comp_eqToHom {C : Type*} [Category C] {A A' B B' : C}
    (eA : A = A') (eB : B = B') (f : A' ⟶ B') :
    eqToHom eA.symm ≫ (eqToHom eA ≫ f ≫ eqToHom eB.symm) ≫ eqToHom eB = f := by
  subst eA; subst eB; simp

/-- Every epimorphism `φ : F ⟶ E` of quasi-coherent $\mathcal{O}_X$-modules induces an epimorphism
`Sym^n(φ) : Sym^n(F) ⟶ Sym^n(E)` in every degree `n : ℕ`. -/
instance epi_symmetricPower_map_of_epi {F E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (φ : F ⟶ E) [Epi φ.hom] (n : ℕ) :
    Epi ((SheafOfModules.symmetricPower X.sheaf n).map φ.hom) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hnat := (SheafOfModules.symmetricPowerZeroIso X.sheaf).hom.naturality φ.hom
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hnat
    have h0 : (SheafOfModules.symmetricPower X.sheaf 0).map φ.hom =
        (SheafOfModules.symmetricPowerZeroIso X.sheaf).hom.app F.obj ≫
          (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app E.obj := by
      rw [← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [h0]
    exact epi_comp _ _
  · have := Scheme.epi_gradedSymmetricAlgebra_map_one φ
    have hepi :
        Epi ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map φ).hom).hom.hom n) :=
      CommMon.epi_hom_hom_of_epi_one _ (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) n hn
    have hEq {A B : X.Modules} (p : A = B) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
    have hfac : eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X F n).symm ≫
        ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map φ).hom).hom.hom n) ≫
        eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E n) =
        (SheafOfModules.symmetricPower X.sheaf n).map φ.hom := by
      rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_map_hom_hom_hom]
      exact eqToHom_comp_middle_comp_eqToHom
        (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X F n)
        (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E n)
        ((SheafOfModules.symmetricPower X.sheaf n).map φ.hom)
    rw [← hfac]
    exact epi_comp' (hEq _) (epi_comp' hepi (hEq _))

/-- Every epimorphism `φ : F ⟶ E` of quasi-coherent $\mathcal{O}_X$-modules induces an epimorphism
on the `n`-th graded piece of `gradedSymmetricAlgebra` for every `n : ℕ`. -/
instance epi_gradedSymmetricAlgebra_map_hom {F E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (φ : F ⟶ E) [Epi φ.hom] (n : ℕ) :
    Epi ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map φ).hom).hom.hom n) := by
  have hepi := epi_symmetricPower_map_of_epi φ n
  have hEq {A B : X.Modules} (p : A = B) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
  rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_map_hom_hom_hom]
  exact epi_comp' (hEq _) (epi_comp' hepi (hEq _))

private lemma relativeProjMap_congr_hom {A B : CommMon (GradedObject ℕ X.Modules)}
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    {φ₁ φ₂ : B ⟶ A} (h : φ₁ = φ₂)
    (h₁ : ∀ U : X.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ₁ U))
    (h₂ : ∀ U : X.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ₂ U)) :
    CommMon.relativeProjMap φ₁ h₁ = CommMon.relativeProjMap φ₂ h₂ := by
  subst h; rfl

/-- The projective-bundle morphism induced by the identity of `E` is the identity of
`X.projectiveBundle E`. -/
@[simp, grind =]
theorem projectiveBundleMapOfEpi_id (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X) :
    Scheme.projectiveBundleMapOfEpi (𝟙 E) = 𝟙 (X.projectiveBundle E) := by
  have hid : (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map (𝟙 E)).hom) =
      𝟙 (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E).obj) := by
    rw [CategoryTheory.Functor.map_id]; rfl
  have hdef : Scheme.projectiveBundleMapOfEpi (𝟙 E) =
      CommMon.relativeProjMap
        (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map (𝟙 E)).hom) _ := rfl
  refine hdef.trans ((relativeProjMap_congr_hom hid _ fun U _ ↦ ?_).trans
    (CommMon.relativeProjMap_id _))
  rw [CommMon.gradedSectionsGradedHom_id]
  exact HomogeneousIdeal.map_id.ge

/-- Contravariant functoriality of `projectiveBundleMapOfEpi` under composition of epimorphisms
`G ⟶ F ⟶ E` of quasi-coherent $\mathcal{O}_X$-modules. -/
theorem projectiveBundleMapOfEpi_comp {G F E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X}
    (ψ : G ⟶ F) (φ : F ⟶ E) [Epi ψ.hom] [Epi φ.hom] :
    have : Epi (ψ ≫ φ).hom := epi_comp ψ.hom φ.hom
    Scheme.projectiveBundleMapOfEpi (ψ ≫ φ) =
      Scheme.projectiveBundleMapOfEpi φ ≫ Scheme.projectiveBundleMapOfEpi ψ := by
  have : Epi (ψ ≫ φ).hom := epi_comp ψ.hom φ.hom
  have hcomp : (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map (ψ ≫ φ)).hom) =
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map ψ).hom) ≫
        (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map φ).hom) := by
    rw [CategoryTheory.Functor.map_comp]; rfl
  have hdef : Scheme.projectiveBundleMapOfEpi (ψ ≫ φ) =
      CommMon.relativeProjMap
        (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).map (ψ ≫ φ)).hom) _ := rfl
  refine hdef.trans ((relativeProjMap_congr_hom hcomp _ fun U hU ↦ ?_).trans
    (CommMon.relativeProjMap_comp _ _ _ _ _))
  have := Scheme.epi_gradedSymmetricAlgebra_map_one (ψ ≫ φ)
  rw [← hcomp]
  exact HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
    (CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi_one _ U hU
      (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
        (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) U hU))

end QuotientFunctoriality

end AlgebraicGeometry.Scheme
