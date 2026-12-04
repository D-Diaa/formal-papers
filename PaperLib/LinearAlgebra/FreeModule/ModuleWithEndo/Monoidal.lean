/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.InvariantSubmodule
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.SplitSpectrum
public import Mathlib.CategoryTheory.Monoidal.Category

import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The Leibniz Derivation Monoidal Structure and Spectral Additivity

This module formalizes the additive Leibniz derivation monoidal structure on modules equipped with
a linear endomorphism and its spectral additivity properties:

1. The Leibniz derivation tensor product `PaperLib.ModuleWithEndo.tensorObj` equipping
   $M_X \otimes_R M_Y$ with $f_X \otimes \mathrm{id}_{M_Y} + \mathrm{id}_{M_X} \otimes f_Y$,
   preservation of freeness and finite generation (`PaperLib.ModuleWithEndo.tensorObj_free`,
   `PaperLib.ModuleWithEndo.tensorObj_finite`), tensor products of morphisms and isomorphisms
   (`PaperLib.ModuleWithEndo.tensorHom`, `PaperLib.ModuleWithEndo.whiskerLeft`,
   `PaperLib.ModuleWithEndo.whiskerRight`, `PaperLib.ModuleWithEndo.tensorObjIso`), and
   distributive compatibility with scalar extension (`PaperLib.ModuleWithEndo.baseChangeTensorIso`).
2. Non-vanishing of pure tensors of nonzero vectors
   (`PaperLib.ModuleWithEndo.tensorObj_tmul_ne_zero`),
   additivity of eigenvalues (`PaperLib.ModuleWithEndo.hasEigenvalue_tmul_of_hasEigenvalue`), and
   preservation of `HasSplitSpectrum` with exact additive eigenvalue characterization
   (`PaperLib.ModuleWithEndo.hasSplitSpectrum_tensorObj`,
   `PaperLib.ModuleWithEndo.exists_add_hasEigenvalue_of_hasEigenvalue_tensorObj`,
   `PaperLib.ModuleWithEndo.hasEigenvalue_tensorObj_iff`) via lexicographically ordered tensor
   product bases.
3. The `MonoidalCategory` structure on `ModuleWithEndo R` with monoidal unit `zeroEndo R`,
   compatibility with scalar rescaling (`PaperLib.ModuleWithEndo.rescaling_tensor_comm`), and
   non-monoidality of nonzero additive shifts
   (`PaperLib.ModuleWithEndo.not_nonempty_shiftEndoFunctor_tensorObj_iso`).
4. The full monoidal subcategory `PaperLib.FinModuleWithEndo` of finitely generated modules with
   endomorphism, together with its full and faithful forgetful functor
   `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ModuleWithEndo.tensorObj`, `PaperLib.ModuleWithEndo.tensorHom`,
  `PaperLib.ModuleWithEndo.whiskerLeft`, `PaperLib.ModuleWithEndo.whiskerRight`,
  `PaperLib.ModuleWithEndo.tensorObjIso`, `PaperLib.ModuleWithEndo.baseChangeTensorIso`: Leibniz
  derivation tensor product of objects, morphisms, whiskerings, and isomorphisms, and distributive
  base-change isomorphism.
- `PaperLib.ModuleWithEndo.associator`, `PaperLib.ModuleWithEndo.leftUnitor`,
  `PaperLib.ModuleWithEndo.rightUnitor`, `PaperLib.ModuleWithEndo.instMonoidalCategoryStruct`,
  `PaperLib.ModuleWithEndo.instMonoidalCategory`: monoidal category structure on
  `ModuleWithEndo R`.
- `PaperLib.FinModuleWithEndo`, `PaperLib.FinModuleWithEndo.instCategory`,
  `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo`, `PaperLib.FinModuleWithEndo.finZeroEndo`,
  `PaperLib.FinModuleWithEndo.finTensorObj`,
  `PaperLib.FinModuleWithEndo.instMonoidalCategoryStruct`,
  `PaperLib.FinModuleWithEndo.instMonoidalCategory`: full monoidal subcategory of finitely
  generated modules with endomorphism.

## Main results

- `PaperLib.ModuleWithEndo.tensorObj_free`, `PaperLib.ModuleWithEndo.tensorObj_finite`,
  `PaperLib.ModuleWithEndo.tensorObj_endo_eq_zero`: permanence of freeness, finite generation, and
  vanishing endomorphisms under derivation tensor products.
- `PaperLib.ModuleWithEndo.tensorObj_tmul_ne_zero`,
  `PaperLib.ModuleWithEndo.hasEigenvalue_tmul_of_hasEigenvalue`,
  `PaperLib.ModuleWithEndo.hasSplitSpectrum_tensorObj`,
  `PaperLib.ModuleWithEndo.exists_add_hasEigenvalue_of_hasEigenvalue_tensorObj`,
  `PaperLib.ModuleWithEndo.hasEigenvalue_tensorObj_iff`: eigenvalue additivity and preservation of
  upper-triangular split spectrum under derivation tensor products.
- `PaperLib.ModuleWithEndo.rescaling_tensor_comm`,
  `PaperLib.ModuleWithEndo.not_nonempty_shiftEndoFunctor_tensorObj_iso`: scalar rescaling
  compatibility and non-monoidality of nonzero additive shifts.
- `PaperLib.FinModuleWithEndo.instFullForgetToModuleWithEndo`,
  `PaperLib.FinModuleWithEndo.instFaithfulForgetToModuleWithEndo`: fullness and faithfulness of the
  forgetful functor from finitely generated modules with endomorphism.

## References

- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Ch. II, §3 & Ch. III, §10, ISBN 3-540-64243-9.
- [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015),
  American Mathematical Society, Providence, RI, Ch. 2, ISBN 978-1-4704-3441-0.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY,
  Ch. XIV, §2 & Ch. XVI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

module with endomorphism, Leibniz derivation, monoidal category, split spectrum, eigenvalue
-/

public section

open CategoryTheory TensorProduct

namespace PaperLib

section ModuleWithEndoMonoidal

/- `ModuleWithEndo.{u} R` and `PaperLib.FinModuleWithEndo.{u} R` bundle `Type u` modules over
`R : Type u`. -/
universe u

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- Tensor product of two objects $X, Y \in \mathrm{Mod}_R^{\mathrm{end}}$, with underlying module
$X.M \otimes_R Y.M$ and Leibniz derivation endomorphism
$f_X \otimes \mathrm{id}_{Y.M} + \mathrm{id}_{X.M} \otimes f_Y$. -/
noncomputable abbrev tensorObj (X Y : ModuleWithEndo.{u} R) :
    ModuleWithEndo.{u} R where
  M := X.M ⊗[R] Y.M
  endo := LinearMap.rTensor Y.M X.endo + LinearMap.lTensor X.M Y.endo

/-- Underlying carrier of `PaperLib.ModuleWithEndo.tensorObj X Y`. -/
lemma tensorObj_M (X Y : ModuleWithEndo.{u} R) :
    (tensorObj X Y).M = (X.M ⊗[R] Y.M) :=
  rfl

/-- Distinguished endomorphism of `PaperLib.ModuleWithEndo.tensorObj X Y`. -/
lemma tensorObj_endo (X Y : ModuleWithEndo.{u} R) :
    (tensorObj X Y).endo = LinearMap.rTensor Y.M X.endo + LinearMap.lTensor X.M Y.endo :=
  rfl

/-- Action of `(PaperLib.ModuleWithEndo.tensorObj X Y).endo` on a pure tensor $x \otimes y$:
$f_{X \otimes Y}(x \otimes y) = f_X(x) \otimes y + x \otimes f_Y(y)$. -/
lemma tensorObj_endo_tmul (X Y : ModuleWithEndo.{u} R) (x : X.M) (y : Y.M) :
    (tensorObj X Y).endo (x ⊗ₜ[R] y) = X.endo x ⊗ₜ[R] y + x ⊗ₜ[R] Y.endo y :=
  rfl

/-- If $X.M$ and $Y.M$ are free $R$-modules, then `(tensorObj X Y).M` is a free $R$-module. -/
lemma tensorObj_free (X Y : ModuleWithEndo.{u} R) [Module.Free R X.M] [Module.Free R Y.M] :
    Module.Free R (tensorObj X Y).M :=
  inferInstance

/-- If $X.M$ and $Y.M$ are finitely generated $R$-modules, then `(tensorObj X Y).M` is a finitely
generated $R$-module. -/
lemma tensorObj_finite (X Y : ModuleWithEndo.{u} R)
    [Module.Finite R X.M] [Module.Finite R Y.M] :
    Module.Finite R (tensorObj X Y).M :=
  inferInstance

/-- When both $X$ and $Y$ have zero endomorphism, `tensorObj X Y` also has zero endomorphism. -/
lemma tensorObj_endo_eq_zero {X Y : ModuleWithEndo.{u} R}
    (hX : X.endo = 0) (hY : Y.endo = 0) :
    (tensorObj X Y).endo = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp [hX, hY]

/-- Tensor product of morphisms $f : X_1 \to Y_1$ and $g : X_2 \to Y_2$ in `ModuleWithEndo R`,
given by $f \otimes g : X_1.M \otimes_R X_2.M \to Y_1.M \otimes_R Y_2.M$. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ where
  hom := TensorProduct.map f.hom g.hom
  comm := TensorProduct.ext' fun x y ↦ by simp [f.comm_apply, g.comm_apply]

/-- Underlying $R$-linear map of `PaperLib.ModuleWithEndo.tensorHom f g`. -/
@[simp, grind =]
lemma tensorHom_hom {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (tensorHom f g).hom = TensorProduct.map f.hom g.hom := by
  simp only [tensorHom]

/-- Evaluation of `(PaperLib.ModuleWithEndo.tensorHom f g).hom` on a pure tensor $x \otimes y$. -/
lemma tensorHom_hom_tmul {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (x : X₁.M) (y : X₂.M) :
    (tensorHom f g).hom (x ⊗ₜ[R] y) = f.hom x ⊗ₜ[R] g.hom y := by
  simp only [tensorHom_hom, TensorProduct.map_tmul]

/-- `PaperLib.ModuleWithEndo.tensorHom` sends a pair of identity morphisms to the identity morphism
on `tensorObj X Y`. -/
@[simp, grind =]
lemma tensorHom_id (X Y : ModuleWithEndo.{u} R) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Hom.ext <| TensorProduct.ext' fun _ _ ↦ by simp

/-- `PaperLib.ModuleWithEndo.tensorHom` commutes with composition of morphisms in
`ModuleWithEndo R`. -/
@[simp, grind =]
lemma tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ModuleWithEndo.{u} R}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  Hom.ext <| TensorProduct.ext' fun _ _ ↦ by simp

/-- Left whiskering of a morphism $g : Y_1 \to Y_2$ by an object
$X \in \mathrm{Mod}_R^{\mathrm{end}}$. -/
noncomputable abbrev whiskerLeft (X : ModuleWithEndo.{u} R)
    {Y₁ Y₂ : ModuleWithEndo.{u} R} (g : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  tensorHom (𝟙 X) g

/-- Right whiskering of a morphism $f : X_1 \to X_2$ by an object
$Y \in \mathrm{Mod}_R^{\mathrm{end}}$. -/
noncomputable abbrev whiskerRight {X₁ X₂ : ModuleWithEndo.{u} R} (f : X₁ ⟶ X₂)
    (Y : ModuleWithEndo.{u} R) : tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  tensorHom f (𝟙 Y)

/-- Functoriality of `tensorObj` with respect to isomorphisms in `ModuleWithEndo R`. -/
noncomputable def tensorObjIso {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    tensorObj X₁ Y₁ ≅ tensorObj X₂ Y₂ where
  hom := tensorHom eX.hom eY.hom
  inv := tensorHom eX.inv eY.inv
  hom_inv_id := by rw [tensorHom_comp, eX.hom_inv_id, eY.hom_inv_id, tensorHom_id]
  inv_hom_id := by rw [tensorHom_comp, eX.inv_hom_id, eY.inv_hom_id, tensorHom_id]

/-- Forward morphism of `PaperLib.ModuleWithEndo.tensorObjIso eX eY`. -/
@[simp, grind =]
lemma tensorObjIso_hom {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    (tensorObjIso eX eY).hom = tensorHom eX.hom eY.hom := by
  simp only [tensorObjIso]

/-- Inverse morphism of `PaperLib.ModuleWithEndo.tensorObjIso eX eY`. -/
@[simp, grind =]
lemma tensorObjIso_inv {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    (tensorObjIso eX eY).inv = tensorHom eX.inv eY.inv := by
  simp only [tensorObjIso]

/-- Canonical isomorphism
$S \otimes_R (X \otimes_R Y) \cong (S \otimes_R X) \otimes_S (S \otimes_R Y)$
in `ModuleWithEndo S` induced by `TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
noncomputable def baseChangeTensorIso (S : Type u) [CommRing S] [Algebra R S]
    (X Y : ModuleWithEndo.{u} R) :
    baseChangeObj S (tensorObj X Y) ≅ tensorObj (baseChangeObj S X) (baseChangeObj S Y) :=
  isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.distribBaseChange R S X.M Y.M)
    (LinearMap.restrictScalars_injective R <| by
      ext s x y
      simp [TensorProduct.tmul_add])

/-- Underlying $S$-linear map of `(PaperLib.ModuleWithEndo.baseChangeTensorIso S X Y).hom`. -/
lemma baseChangeTensorIso_hom_hom (S : Type u) [CommRing S] [Algebra R S]
    (X Y : ModuleWithEndo.{u} R) :
    (baseChangeTensorIso S X Y).hom.hom =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S X.M Y.M).toLinearMap := by
  simp only [baseChangeTensorIso, isoOfLinearEquiv_hom_hom]

/-- Underlying $S$-linear map of `(PaperLib.ModuleWithEndo.baseChangeTensorIso S X Y).inv`. -/
lemma baseChangeTensorIso_inv_hom (S : Type u) [CommRing S] [Algebra R S]
    (X Y : ModuleWithEndo.{u} R) :
    (baseChangeTensorIso S X Y).inv.hom =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S X.M Y.M).symm.toLinearMap := by
  simp only [baseChangeTensorIso, isoOfLinearEquiv_inv_hom]

/-- Forward action of `baseChangeTensorIso` on a pure tensor $s \otimes (x \otimes y)$. -/
@[simp, grind =]
lemma baseChangeTensorIso_hom_tmul (S : Type u) [CommRing S] [Algebra R S]
    (X Y : ModuleWithEndo.{u} R) (s : S) (x : X.M) (y : Y.M) :
    (baseChangeTensorIso S X Y).hom.hom (s ⊗ₜ[R] (x ⊗ₜ[R] y)) =
      (s ⊗ₜ[R] x) ⊗ₜ[S] (1 ⊗ₜ[R] y) := by
  simp only [baseChangeTensorIso_hom_hom, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

/-- Inverse action of `baseChangeTensorIso` on a pure tensor
$(s_1 \otimes x) \otimes (s_2 \otimes y)$. -/
@[simp, grind =]
lemma baseChangeTensorIso_inv_tmul (S : Type u) [CommRing S] [Algebra R S]
    (X Y : ModuleWithEndo.{u} R) (s₁ s₂ : S) (x : X.M) (y : Y.M) :
    (baseChangeTensorIso S X Y).inv.hom ((s₁ ⊗ₜ[R] x) ⊗ₜ[S] (s₂ ⊗ₜ[R] y)) =
      (s₁ * s₂) ⊗ₜ[R] (x ⊗ₜ[R] y) := by
  simp [baseChangeTensorIso]

/-- Over a commutative ring without zero divisors, the pure tensor $v_1 \otimes v_2$ in
`(tensorObj X Y).M` of two nonzero vectors $v_1 \in X.M$ and $v_2 \in Y.M$ in projective
$R$-modules (in particular, over any field) is nonzero. -/
lemma tensorObj_tmul_ne_zero [NoZeroDivisors R] {X Y : ModuleWithEndo.{u} R}
    [Module.Projective R X.M] [Module.Projective R Y.M]
    {v₁ : X.M} {v₂ : Y.M} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (v₁ ⊗ₜ[R] v₂ : (tensorObj X Y).M) ≠ 0 :=
  TauCeti.tmul_ne_zero hv₁ hv₂

/-- Over a commutative ring without zero divisors, if $U.M$ and $W.M$ are projective $R$-modules
(in particular, over any field), $\mu_1$ is an eigenvalue of $U.\mathrm{endo}$, and $\mu_2$ is an
eigenvalue of $W.\mathrm{endo}$, then $\mu_1 + \mu_2$ is an eigenvalue of
`(tensorObj U W).endo`. -/
lemma hasEigenvalue_tmul_of_hasEigenvalue [NoZeroDivisors R]
    {U W : ModuleWithEndo.{u} R} [Module.Projective R U.M] [Module.Projective R W.M]
    {μ₁ μ₂ : R} (h₁ : HasEigenvalue U.endo μ₁) (h₂ : HasEigenvalue W.endo μ₂) :
    HasEigenvalue (tensorObj U W).endo (μ₁ + μ₂) := by
  rw [hasEigenvalue_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨v₁, hv₁, hfv₁⟩
  rcases h₂ with ⟨v₂, hv₂, hfv₂⟩
  refine ⟨v₁ ⊗ₜ[R] v₂, tensorObj_tmul_ne_zero hv₁ hv₂, ?_⟩
  rw [tensorObj_endo_tmul, hfv₁, hfv₂, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← add_smul]

/-- Matrix entries of `(tensorObj U W).endo` with respect to the lexicographically reindexed tensor
product basis `(b₁.tensorProduct b₂).reindex ofLex.symm` over a commutative ring $R$. -/
lemma tensorProduct_reindex_ofLex_repr_endo
    {U W : ModuleWithEndo.{u} R} {ι₁ ι₂ : Type*}
    (b₁ : Module.Basis ι₁ R U.M) (b₂ : Module.Basis ι₂ R W.M)
    (j i : Lex (ι₁ × ι₂)) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((tensorObj U W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) i =
      b₂.repr (b₂ (ofLex j).2) (ofLex i).2 * b₁.repr (U.endo (b₁ (ofLex j).1)) (ofLex i).1 +
        b₂.repr (W.endo (b₂ (ofLex j).2)) (ofLex i).2 * b₁.repr (b₁ (ofLex j).1) (ofLex i).1 := by
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := toLex.surjective j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := toLex.surjective i
  simp

/-- Upper-triangularity of `(tensorObj U W).endo` with respect to the lexicographically ordered
tensor product basis `(b₁.tensorProduct b₂).reindex ofLex.symm` over a commutative ring $R$. -/
lemma tensorProduct_reindex_ofLex_upperTriangular
    {U W : ModuleWithEndo.{u} R} {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    (b₁ : Module.Basis ι₁ R U.M) (b₂ : Module.Basis ι₂ R W.M)
    (hU_up : ∀ j₁ i₁ : ι₁, j₁ < i₁ → b₁.repr (U.endo (b₁ j₁)) i₁ = 0)
    (hW_up : ∀ j₂ i₂ : ι₂, j₂ < i₂ → b₂.repr (W.endo (b₂ j₂)) i₂ = 0)
    {j i : Lex (ι₁ × ι₂)} (hji : j < i) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((tensorObj U W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) i = 0 := by
  rw [tensorProduct_reindex_ofLex_repr_endo]
  rcases Prod.Lex.lt_iff.mp hji with h1 | ⟨_, h2⟩
  · have hne1 : (ofLex j).1 ≠ (ofLex i).1 := ne_of_lt h1
    simp [hU_up _ _ h1, Module.Basis.repr_self, Finsupp.single_apply, hne1]
  · have hne2 : (ofLex j).2 ≠ (ofLex i).2 := ne_of_lt h2
    simp [hW_up _ _ h2, Module.Basis.repr_self, Finsupp.single_apply, hne2]

/-- Diagonal entries of `(tensorObj U W).endo` with respect to the lexicographically ordered tensor
product basis `(b₁.tensorProduct b₂).reindex ofLex.symm` over a commutative ring $R$. -/
lemma tensorProduct_reindex_ofLex_diag
    {U W : ModuleWithEndo.{u} R} {ι₁ ι₂ : Type*}
    (b₁ : Module.Basis ι₁ R U.M) (b₂ : Module.Basis ι₂ R W.M)
    (diag₁ : ι₁ → R) (diag₂ : ι₂ → R)
    (hU_diag : ∀ j₁ : ι₁, b₁.repr (U.endo (b₁ j₁)) j₁ = diag₁ j₁)
    (hW_diag : ∀ j₂ : ι₂, b₂.repr (W.endo (b₂ j₂)) j₂ = diag₂ j₂)
    (j : Lex (ι₁ × ι₂)) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((tensorObj U W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) j =
      diag₁ (ofLex j).1 + diag₂ (ofLex j).2 := by
  rw [tensorProduct_reindex_ofLex_repr_endo]
  simp [hU_diag, hW_diag, Module.Basis.repr_self]

/-- Over a field $\overline{K}$, the tensor product `tensorObj U W` of two objects with split
spectrum again has split spectrum. -/
theorem hasSplitSpectrum_tensorObj {Kbar : Type u} [Field Kbar]
    {U W : ModuleWithEndo.{u} Kbar}
    (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W) :
    HasSplitSpectrum (tensorObj U W) := by
  rw [hasSplitSpectrum_iff] at hU hW ⊢
  rcases hU with ⟨ι₁, hfin₁, hord₁, b₁, diag₁, hU_up, hU_diag, hU_eig⟩
  rcases hW with ⟨ι₂, hfin₂, hord₂, b₂, diag₂, hW_up, hW_diag, hW_eig⟩
  refine ⟨Lex (ι₁ × ι₂), Fintype.ofEquiv (ι₁ × ι₂) toLex, inferInstance,
    (b₁.tensorProduct b₂).reindex ofLex.symm, fun p ↦ diag₁ (ofLex p).1 + diag₂ (ofLex p).2,
    fun j i hji ↦ tensorProduct_reindex_ofLex_upperTriangular b₁ b₂ hU_up hW_up hji,
    fun j ↦ tensorProduct_reindex_ofLex_diag b₁ b₂ diag₁ diag₂ hU_diag hW_diag j,
    fun i ↦ hasEigenvalue_tmul_of_hasEigenvalue (hU_eig (ofLex i).1) (hW_eig (ofLex i).2)⟩

/-- If $U$ and $W$ have split spectrum over a field $\overline{K}$, then every eigenvalue $\mu$ of
`(tensorObj U W).endo` decomposes as $\mu = \mu_1 + \mu_2$ for some eigenvalue $\mu_1$ of
`U.endo` and some eigenvalue $\mu_2$ of `W.endo`. -/
theorem exists_add_hasEigenvalue_of_hasEigenvalue_tensorObj {Kbar : Type u} [Field Kbar]
    {U W : ModuleWithEndo.{u} Kbar}
    (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W)
    {μ : Kbar} (hμ : HasEigenvalue (tensorObj U W).endo μ) :
    ∃ μ₁ μ₂ : Kbar, HasEigenvalue U.endo μ₁ ∧ HasEigenvalue W.endo μ₂ ∧ μ = μ₁ + μ₂ := by
  rw [hasSplitSpectrum_iff] at hU hW
  rcases hU with ⟨ι₁, hfin₁, hord₁, b₁, diag₁, hU_up, hU_diag, hU_eig⟩
  rcases hW with ⟨ι₂, hfin₂, hord₂, b₂, diag₂, hW_up, hW_diag, hW_eig⟩
  have : Finite (Lex (ι₁ × ι₂)) := Finite.of_equiv (ι₁ × ι₂) toLex
  obtain ⟨p, hp⟩ := hasEigenvalue_imp_eq_diag_of_hasSplitSpectrum
    ((b₁.tensorProduct b₂).reindex ofLex.symm)
    (fun p ↦ diag₁ (ofLex p).1 + diag₂ (ofLex p).2)
    (fun j i hji ↦ tensorProduct_reindex_ofLex_upperTriangular b₁ b₂ hU_up hW_up hji)
    (fun j ↦ tensorProduct_reindex_ofLex_diag b₁ b₂ diag₁ diag₂ hU_diag hW_diag j) hμ
  exact ⟨diag₁ (ofLex p).1, diag₂ (ofLex p).2, hU_eig (ofLex p).1, hW_eig (ofLex p).2, hp⟩

/-- Over a field $\overline{K}$, if $U$ and $W$ have split spectrum, then $\mu \in \overline{K}$
is an eigenvalue of `(tensorObj U W).endo` if and only if $\mu = \mu_1 + \mu_2$ for some
eigenvalues $\mu_1$ of `U.endo` and $\mu_2$ of `W.endo`. -/
theorem hasEigenvalue_tensorObj_iff {Kbar : Type u} [Field Kbar]
    {U W : ModuleWithEndo.{u} Kbar}
    (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W) (μ : Kbar) :
    HasEigenvalue (tensorObj U W).endo μ ↔
      ∃ μ₁ μ₂ : Kbar, HasEigenvalue U.endo μ₁ ∧ HasEigenvalue W.endo μ₂ ∧ μ = μ₁ + μ₂ :=
  ⟨exists_add_hasEigenvalue_of_hasEigenvalue_tensorObj hU hW,
    fun ⟨_, _, h₁, h₂, hμ⟩ ↦ hμ ▸ hasEigenvalue_tmul_of_hasEigenvalue h₁ h₂⟩

/-- Associativity isomorphism $(X \otimes Y) \otimes Z \cong X \otimes (Y \otimes Z)$ in
`ModuleWithEndo R`. -/
noncomputable def associator (X Y Z : ModuleWithEndo.{u} R) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfLinearEquiv (TensorProduct.assoc R X.M Y.M Z.M)
    (TensorProduct.ext_threefold fun _ _ _ ↦ by simp [add_assoc])

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.associator X Y Z).hom`. -/
@[simp, grind =]
lemma associator_hom_hom (X Y Z : ModuleWithEndo.{u} R) :
    (associator X Y Z).hom.hom = (TensorProduct.assoc R X.M Y.M Z.M).toLinearMap := by
  simp only [associator, isoOfLinearEquiv_hom_hom]

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.associator X Y Z).inv`. -/
@[simp, grind =]
lemma associator_inv_hom (X Y Z : ModuleWithEndo.{u} R) :
    (associator X Y Z).inv.hom = (TensorProduct.assoc R X.M Y.M Z.M).symm.toLinearMap := by
  simp only [associator, isoOfLinearEquiv_inv_hom]

/-- Left unitor isomorphism $(R, 0) \otimes X \cong X$ in `ModuleWithEndo R`. -/
noncomputable def leftUnitor (X : ModuleWithEndo.{u} R) :
    tensorObj (zeroEndo R) X ≅ X :=
  isoOfLinearEquiv (TensorProduct.lid R X.M) (TensorProduct.ext' fun _ _ ↦ by simp)

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.leftUnitor X).hom`. -/
@[simp, grind =]
lemma leftUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (leftUnitor X).hom.hom = (TensorProduct.lid R X.M).toLinearMap := by
  simp only [leftUnitor, isoOfLinearEquiv_hom_hom]

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.leftUnitor X).inv`. -/
@[simp, grind =]
lemma leftUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (leftUnitor X).inv.hom = (TensorProduct.lid R X.M).symm.toLinearMap := by
  simp only [leftUnitor, isoOfLinearEquiv_inv_hom]

/-- Right unitor isomorphism $X \otimes (R, 0) \cong X$ in `ModuleWithEndo R`. -/
noncomputable def rightUnitor (X : ModuleWithEndo.{u} R) :
    tensorObj X (zeroEndo R) ≅ X :=
  isoOfLinearEquiv (TensorProduct.rid R X.M) (TensorProduct.ext' fun _ _ ↦ by simp)

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.rightUnitor X).hom`. -/
@[simp, grind =]
lemma rightUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (rightUnitor X).hom.hom = (TensorProduct.rid R X.M).toLinearMap := by
  simp only [rightUnitor, isoOfLinearEquiv_hom_hom]

/-- Underlying linear map of `(PaperLib.ModuleWithEndo.rightUnitor X).inv`. -/
@[simp, grind =]
lemma rightUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (rightUnitor X).inv.hom = (TensorProduct.rid R X.M).symm.toLinearMap := by
  simp only [rightUnitor, isoOfLinearEquiv_inv_hom]

/-- Monoidal category data on `ModuleWithEndo.{u} R` with tensor product `tensorObj` and monoidal
unit `zeroEndo R`. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (ModuleWithEndo.{u} R) where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom := tensorHom
  tensorUnit := zeroEndo R
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- Underlying linear map of `MonoidalCategoryStruct.tensorHom f g` on `ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_tensorHom_hom {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (MonoidalCategoryStruct.tensorHom f g).hom = TensorProduct.map f.hom g.hom :=
  tensorHom_hom f g

/-- Underlying linear map of `(MonoidalCategoryStruct.associator X Y Z).hom` on
`ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_associator_hom_hom (X Y Z : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.associator X Y Z).hom.hom =
      (TensorProduct.assoc R X.M Y.M Z.M).toLinearMap :=
  associator_hom_hom X Y Z

/-- Underlying linear map of `(MonoidalCategoryStruct.associator X Y Z).inv` on
`ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_associator_inv_hom (X Y Z : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.associator X Y Z).inv.hom =
      (TensorProduct.assoc R X.M Y.M Z.M).symm.toLinearMap :=
  associator_inv_hom X Y Z

/-- Underlying linear map of `(MonoidalCategoryStruct.leftUnitor X).hom` on `ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_leftUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.leftUnitor X).hom.hom =
      (TensorProduct.lid R X.M).toLinearMap :=
  leftUnitor_hom_hom X

/-- Underlying linear map of `(MonoidalCategoryStruct.leftUnitor X).inv` on `ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_leftUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.leftUnitor X).inv.hom =
      (TensorProduct.lid R X.M).symm.toLinearMap :=
  leftUnitor_inv_hom X

/-- Underlying linear map of `(MonoidalCategoryStruct.rightUnitor X).hom` on
`ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_rightUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.rightUnitor X).hom.hom =
      (TensorProduct.rid R X.M).toLinearMap :=
  rightUnitor_hom_hom X

/-- Underlying linear map of `(MonoidalCategoryStruct.rightUnitor X).inv` on
`ModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_rightUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.rightUnitor X).inv.hom =
      (TensorProduct.rid R X.M).symm.toLinearMap :=
  rightUnitor_inv_hom X

/-- `MonoidalCategory` structure on `ModuleWithEndo.{u} R` under the Leibniz derivation tensor
product $(M_1 \otimes_R M_2, f_1 \otimes \mathrm{id} + \mathrm{id} \otimes f_2)$ and unit
$(R, 0)$. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (ModuleWithEndo.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ tensorHom_comp f₁ g₁ f₂ g₂)
    (associator_naturality := fun _ _ _ ↦ by
      apply Hom.ext
      dsimp only [MonoidalCategoryStruct.tensorObj]
      exact TensorProduct.ext_threefold fun _ _ _ ↦ by simp)
    (leftUnitor_naturality := fun _ ↦ by
      apply Hom.ext
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit]
      exact TensorProduct.ext' fun _ _ ↦ by simp)
    (rightUnitor_naturality := fun _ ↦ by
      apply Hom.ext
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit]
      exact TensorProduct.ext' fun _ _ ↦ by simp)
    (pentagon := fun _ _ _ _ ↦ by
      apply Hom.ext
      dsimp only [MonoidalCategoryStruct.tensorObj]
      exact TensorProduct.ext_fourfold fun _ _ _ _ ↦ by simp)
    (triangle := fun _ _ ↦ by
      apply Hom.ext
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit]
      exact TensorProduct.ext_threefold fun _ _ _ ↦ by simp [TensorProduct.smul_tmul'])

/-- For any nonzero shift parameter $\delta \ne 0$ in a commutative ring $R$, the
endomorphism-shift autoequivalence `shiftEndoFunctor δ` is not monoidal with respect to
`tensorObj`: shifting two copies of `zeroEndo R` by $\delta$ and tensoring produces endomorphism
$(\delta + \delta) \cdot \mathrm{id}$, whereas shifting their tensor product produces
$\delta \cdot \mathrm{id}$. -/
theorem not_nonempty_shiftEndoFunctor_tensorObj_iso {δ : R} (hδ : δ ≠ 0) :
    ¬ Nonempty
      ((shiftEndoFunctor δ).obj (tensorObj (zeroEndo R) (zeroEndo R)) ≅
        tensorObj ((shiftEndoFunctor δ).obj (zeroEndo R))
          ((shiftEndoFunctor δ).obj (zeroEndo R))) := by
  rintro ⟨e⟩
  let e' :
      shiftEndoObj δ (tensorObj (zeroEndo R) (zeroEndo R)) ≅
        tensorObj (shiftEndoObj δ (zeroEndo R)) (shiftEndoObj δ (zeroEndo R)) := e
  let v := e'.inv.hom ((1 : R) ⊗ₜ[R] (1 : R))
  have hv : e'.hom.hom v = (1 : R) ⊗ₜ[R] (1 : R) := (isoToLinearEquiv e').apply_symm_apply _
  have hcomm := e'.hom.comm_apply v
  rw [shiftEndoObj_endo_apply, tensorObj_endo_eq_zero (zeroEndo_endo R) (zeroEndo_endo R),
    LinearMap.zero_apply, zero_add, map_smul, hv, TensorProduct.smul_tmul',
    tensorObj_endo_tmul, shiftEndoObj_endo_apply, zeroEndo_endo, LinearMap.zero_apply, zero_add,
    ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← add_smul] at hcomm
  have hlid := congr_arg (TensorProduct.lid R R) hcomm
  simp only [TensorProduct.lid_tmul, smul_eq_mul, mul_one] at hlid
  exact hδ (left_eq_add.mp hlid)

open MonoidalCategory in
/-- Scalar rescaling $(M, f_M) \mapsto (M, c \cdot f_M)$ commutes with the Leibniz derivation
tensor product of endomorphisms:
$c \cdot (f_X \otimes \mathrm{id} + \mathrm{id} \otimes f_Y) =
(c \cdot f_X) \otimes \mathrm{id} + \mathrm{id} \otimes (c \cdot f_Y)$. -/
lemma rescaling_tensor_comm (c : R) (X Y : ModuleWithEndo.{u} R) :
    c • (X ⊗ Y).endo =
      (({ M := X.M, endo := c • X.endo } : ModuleWithEndo.{u} R) ⊗
        ({ M := Y.M, endo := c • Y.endo } : ModuleWithEndo.{u} R)).endo := by
  dsimp only [MonoidalCategoryStruct.tensorObj]
  exact TensorProduct.ext' fun _ _ ↦ by simp [smul_add, TensorProduct.smul_tmul']

end ModuleWithEndo

/- An object of `PaperLib.FinModuleWithEndo R` bundles a `Type u` finitely generated module over
`R : Type u`, so the structure lives in `Type (u + 1)`. -/
/-- The category $\mathrm{Mod}_R^{\mathrm{end,fg}}$ of finitely generated $R$-modules equipped
with an $R$-linear endomorphism, forming a full monoidal subcategory of `ModuleWithEndo R`. -/
structure FinModuleWithEndo (R : Type u) [CommRing R] : Type (u + 1)
    extends ModuleWithEndo.{u} R where
  /-- Finiteness of the underlying $R$-module `M`. -/
  [finite : Module.Finite R M]

attribute [instance] FinModuleWithEndo.finite

namespace FinModuleWithEndo

variable {R : Type u} [CommRing R]

/-- Category structure on `PaperLib.FinModuleWithEndo R` as a full subcategory of
`ModuleWithEndo R`. -/
instance instCategory : Category (FinModuleWithEndo.{u} R) where
  Hom X Y := X.toModuleWithEndo ⟶ Y.toModuleWithEndo
  id X := 𝟙 X.toModuleWithEndo
  comp f g := f ≫ g

/-- Extensionality of morphisms in `PaperLib.FinModuleWithEndo R` via their underlying linear
maps. -/
@[ext]
lemma hom_ext {X Y : FinModuleWithEndo.{u} R} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ModuleWithEndo.Hom.ext h

variable (R) in
/-- The full and faithful forgetful functor
$\mathrm{Mod}_R^{\mathrm{end,fg}} \hookrightarrow \mathrm{Mod}_R^{\mathrm{end}}$. -/
@[expose]
def forgetToModuleWithEndo :
    FinModuleWithEndo.{u} R ⥤ ModuleWithEndo.{u} R where
  obj X := X.toModuleWithEndo
  map f := f

/-- Action of `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo R` on objects. -/
@[simp, grind =]
lemma forgetToModuleWithEndo_obj (X : FinModuleWithEndo.{u} R) :
    (forgetToModuleWithEndo R).obj X = X.toModuleWithEndo :=
  rfl

/-- Action of `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo R` on morphisms. -/
@[simp, grind =]
lemma forgetToModuleWithEndo_map {X Y : FinModuleWithEndo.{u} R} (f : X ⟶ Y) :
    (forgetToModuleWithEndo R).map f = f :=
  rfl

/-- The forgetful functor `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo R` is full. -/
instance instFullForgetToModuleWithEndo : (forgetToModuleWithEndo R).Full where
  map_surjective f := ⟨f, rfl⟩

/-- The forgetful functor `PaperLib.FinModuleWithEndo.forgetToModuleWithEndo R` is faithful. -/
instance instFaithfulForgetToModuleWithEndo : (forgetToModuleWithEndo R).Faithful where
  map_injective h := h

variable (R) in
/-- The rank-$1$ free $R$-module $(R, 0)$ as an object of `PaperLib.FinModuleWithEndo R`. -/
abbrev finZeroEndo : FinModuleWithEndo.{u} R where
  toModuleWithEndo := ModuleWithEndo.zeroEndo R
  finite := Module.Finite.self R

variable (R) in
/-- `PaperLib.FinModuleWithEndo R` is inhabited by `finZeroEndo R`. -/
instance instInhabited : Inhabited (FinModuleWithEndo.{u} R) :=
  ⟨finZeroEndo R⟩

variable (R) in
/-- Underlying `ModuleWithEndo R` object of `PaperLib.FinModuleWithEndo.finZeroEndo R`. -/
lemma finZeroEndo_toModuleWithEndo :
    (finZeroEndo R).toModuleWithEndo = ModuleWithEndo.zeroEndo R :=
  rfl

/-- Tensor product of finitely generated modules with endomorphism. -/
noncomputable abbrev finTensorObj (X Y : FinModuleWithEndo.{u} R) :
    FinModuleWithEndo.{u} R where
  toModuleWithEndo := ModuleWithEndo.tensorObj X.toModuleWithEndo Y.toModuleWithEndo
  finite := ModuleWithEndo.tensorObj_finite X.toModuleWithEndo Y.toModuleWithEndo

/-- Underlying `ModuleWithEndo R` object of `PaperLib.FinModuleWithEndo.finTensorObj X Y`. -/
lemma finTensorObj_toModuleWithEndo (X Y : FinModuleWithEndo.{u} R) :
    (finTensorObj X Y).toModuleWithEndo =
      ModuleWithEndo.tensorObj X.toModuleWithEndo Y.toModuleWithEndo :=
  rfl

/-- Monoidal category data on `PaperLib.FinModuleWithEndo.{u} R` inherited from
`ModuleWithEndo.{u} R`. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (FinModuleWithEndo.{u} R) where
  tensorObj := finTensorObj
  whiskerLeft X _ _ g := ModuleWithEndo.whiskerLeft X.toModuleWithEndo g
  whiskerRight f Y := ModuleWithEndo.whiskerRight f Y.toModuleWithEndo
  tensorHom f g := ModuleWithEndo.tensorHom f g
  tensorUnit := finZeroEndo R
  associator X Y Z :=
    let e := ModuleWithEndo.associator X.toModuleWithEndo Y.toModuleWithEndo Z.toModuleWithEndo
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  leftUnitor X :=
    let e := ModuleWithEndo.leftUnitor X.toModuleWithEndo
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  rightUnitor X :=
    let e := ModuleWithEndo.rightUnitor X.toModuleWithEndo
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- `MonoidalCategoryStruct.tensorHom` on `PaperLib.FinModuleWithEndo R` agrees with
`PaperLib.ModuleWithEndo.tensorHom`. -/
@[simp, grind =]
lemma monoidal_tensorHom {X₁ Y₁ X₂ Y₂ : FinModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MonoidalCategoryStruct.tensorHom f g = ModuleWithEndo.tensorHom f g :=
  rfl

/-- Forward morphism of `MonoidalCategoryStruct.associator` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_associator_hom (X Y Z : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.associator X Y Z).hom =
      (ModuleWithEndo.associator X.toModuleWithEndo Y.toModuleWithEndo Z.toModuleWithEndo).hom :=
  rfl

/-- Inverse morphism of `MonoidalCategoryStruct.associator` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_associator_inv (X Y Z : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.associator X Y Z).inv =
      (ModuleWithEndo.associator X.toModuleWithEndo Y.toModuleWithEndo Z.toModuleWithEndo).inv :=
  rfl

/-- Forward morphism of `MonoidalCategoryStruct.leftUnitor` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_leftUnitor_hom (X : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.leftUnitor X).hom =
      (ModuleWithEndo.leftUnitor X.toModuleWithEndo).hom :=
  rfl

/-- Inverse morphism of `MonoidalCategoryStruct.leftUnitor` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_leftUnitor_inv (X : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.leftUnitor X).inv =
      (ModuleWithEndo.leftUnitor X.toModuleWithEndo).inv :=
  rfl

/-- Forward morphism of `MonoidalCategoryStruct.rightUnitor` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_rightUnitor_hom (X : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.rightUnitor X).hom =
      (ModuleWithEndo.rightUnitor X.toModuleWithEndo).hom :=
  rfl

/-- Inverse morphism of `MonoidalCategoryStruct.rightUnitor` on
`PaperLib.FinModuleWithEndo R`. -/
@[simp, grind =]
lemma monoidal_rightUnitor_inv (X : FinModuleWithEndo.{u} R) :
    (MonoidalCategoryStruct.rightUnitor X).inv =
      (ModuleWithEndo.rightUnitor X.toModuleWithEndo).inv :=
  rfl

/-- `MonoidalCategory` structure on `PaperLib.FinModuleWithEndo.{u} R` inherited from
`ModuleWithEndo.{u} R`. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (FinModuleWithEndo.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦
      MonoidalCategory.id_tensorHom_id (C := ModuleWithEndo R)
        X.toModuleWithEndo Y.toModuleWithEndo)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      MonoidalCategory.tensorHom_comp_tensorHom (C := ModuleWithEndo R) f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ ↦
      MonoidalCategory.associator_naturality (C := ModuleWithEndo R) f₁ f₂ f₃)
    (leftUnitor_naturality := fun f ↦
      MonoidalCategory.leftUnitor_naturality (C := ModuleWithEndo R) f)
    (rightUnitor_naturality := fun f ↦
      MonoidalCategory.rightUnitor_naturality (C := ModuleWithEndo R) f)
    (pentagon := fun W X Y Z ↦
      MonoidalCategory.pentagon (C := ModuleWithEndo R)
        W.toModuleWithEndo X.toModuleWithEndo Y.toModuleWithEndo Z.toModuleWithEndo)
    (triangle := fun X Y ↦
      MonoidalCategory.triangle (C := ModuleWithEndo R)
        X.toModuleWithEndo Y.toModuleWithEndo)

end FinModuleWithEndo

section Examples

open ModuleWithEndo
open scoped MonoidalCategory

-- Non-degeneracy check: `FinModuleWithEndo` contains distinct non-scalar and non-semisimple
-- objects whose monoidal product in `FinModuleWithEndo` has split spectrum.
example :
    ∃ X Y : FinModuleWithEndo.{0} ℚ,
      X ≠ Y ∧ HasSplitSpectrum (X ⊗ Y).toModuleWithEndo := by
  refine ⟨{ toModuleWithEndo := diagZeroOneFinTwo ℚ, finite := inferInstance },
    { toModuleWithEndo := nilpotentTwoByTwo ℚ, finite := inferInstance }, ?_,
    ModuleWithEndo.hasSplitSpectrum_tensorObj
      (hasSplitSpectrum_diagZeroOneFinTwo ℚ) (hasSplitSpectrum_nilpotentTwoByTwo ℚ)⟩
  intro h
  have heq : diagZeroOneFinTwo ℚ = nilpotentTwoByTwo ℚ :=
    congrArg FinModuleWithEndo.toModuleWithEndo h
  have h1 : HasEigenvalue (diagZeroOneFinTwo ℚ).endo (1 : ℚ) := by
    refine ⟨Pi.single 1 1, fun hz ↦ one_ne_zero (Pi.single_eq_zero_iff.mp hz), ?_⟩
    ext j
    fin_cases j <;> simp
  have h1' : HasEigenvalue (nilpotentTwoByTwo ℚ).endo (1 : ℚ) :=
    (hasEigenvalue_iff_of_iso (eqToIso heq) (1 : ℚ)).mp h1
  rcases h1' with ⟨⟨x, y⟩, hne, heig⟩
  have hx : y = (1 : ℚ) * x := congr_arg Prod.fst heig
  have hy : (0 : ℚ) = (1 : ℚ) * y := congr_arg Prod.snd heig
  have hy0 : y = 0 := by simpa using hy.symm
  have hx0 : x = 0 := by simpa [hy0] using hx.symm
  exact hne (Prod.ext hx0 hy0)

-- Spectral additivity check: `diagZeroOneFinTwo ℚ ⊗ nilpotentTwoByTwo ℚ` has eigenvalue `1`
-- and does not have eigenvalue `2`.
example :
    HasEigenvalue
      (ModuleWithEndo.tensorObj (diagZeroOneFinTwo ℚ) (nilpotentTwoByTwo ℚ)).endo (1 : ℚ) ∧
      ¬ HasEigenvalue
        (ModuleWithEndo.tensorObj (diagZeroOneFinTwo ℚ) (nilpotentTwoByTwo ℚ)).endo (2 : ℚ) := by
  have hU : HasSplitSpectrum (diagZeroOneFinTwo ℚ) := hasSplitSpectrum_diagZeroOneFinTwo ℚ
  have hW : HasSplitSpectrum (nilpotentTwoByTwo ℚ) := hasSplitSpectrum_nilpotentTwoByTwo ℚ
  refine ⟨?_, ?_⟩
  · have h1 : HasEigenvalue (diagZeroOneFinTwo ℚ).endo (1 : ℚ) := by
      refine ⟨Pi.single 1 1, fun h ↦ one_ne_zero (Pi.single_eq_zero_iff.mp h), ?_⟩
      ext j
      fin_cases j <;> simp
    have h0 : HasEigenvalue (nilpotentTwoByTwo ℚ).endo (0 : ℚ) :=
      ⟨(1, 0), fun h ↦ one_ne_zero (congr_arg Prod.fst h), by simp⟩
    simpa only [add_zero] using ModuleWithEndo.hasEigenvalue_tmul_of_hasEigenvalue h1 h0
  · intro h2
    obtain ⟨μ₁, μ₂, hμ₁, hμ₂, heq⟩ :=
      (ModuleWithEndo.hasEigenvalue_tensorObj_iff hU hW (2 : ℚ)).mp h2
    have hμ₂0 : μ₂ = 0 := by
      rcases hμ₂ with ⟨⟨x, y⟩, hne, heig⟩
      have hx : y = μ₂ * x := congr_arg Prod.fst heig
      have hy : (0 : ℚ) = μ₂ * y := congr_arg Prod.snd heig
      by_contra hne0
      have hy0 : y = 0 := (mul_eq_zero.mp hy.symm).resolve_left hne0
      have hx0 : x = 0 := (mul_eq_zero.mp (hy0 ▸ hx).symm).resolve_left hne0
      exact hne (Prod.ext hx0 hy0)
    have hμ₁_eq : μ₁ = 2 := by simpa [hμ₂0] using heq.symm
    rcases hμ₁ with ⟨v, hv, heig⟩
    have hv0 : (0 : ℚ) = μ₁ * v 0 := congr_fun heig 0
    have hv1 : v 1 = μ₁ * v 1 := congr_fun heig 1
    have h0 : v 0 = 0 := (mul_eq_zero.mp (hμ₁_eq ▸ hv0.symm)).resolve_left two_ne_zero
    have h1 : v 1 = 0 := by
      have : (2 : ℚ) * v 1 = v 1 := (hμ₁_eq ▸ hv1).symm
      linarith
    exact hv (funext fun j ↦ by fin_cases j <;> assumption)

end Examples

end ModuleWithEndoMonoidal

end PaperLib
