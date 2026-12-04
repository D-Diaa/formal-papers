/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BousfieldClass
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Data.Int.GCD

/-!
# Mapping-Object Locality, $\mathbb{Z}_{(p)}$-Locality, $p$-Completion, and Split Triangles

Under standard Lean axioms, triangulated locality, completion, and split-triangle foundations in
`CategoryTheory` and
`CategoryTheory.Triangulated`:

1. **Mapping-object locality in closed monoidal categories**: internal mapping-object locality
   `IsMappingObjectLocal` and its equivalence with Hom-vanishing out of `tensorAcyclic E` and right
   orthogonality `(tensorAcyclic E).rightOrthogonal`, plus limit closure and `[Nontrivial]`
   witnesses on `ModuleCat ℤ`.
2. **Bézout prime invertibility, $\mathbb{Z}_{(p)}$-locality, and $p$-completeness**:
   `IsZLocalizedAtPrime`, inverse-limit $p$-completeness `IsPComplete`, Bézout prime-invertibility
   on mod-$m$ cofibers (`isIso_nsmul_cofiber_of_coprime`), $p$-complete $\Rightarrow$
   $\mathbb{Z}_{(p)}$-local, vanishing under invertible $\ell$-multiplication, and $p$-completeness
   of $p$-torsion objects, with `[Nontrivial]` witnesses on `PeriodicVectorCat (ZMod p)` and
   `PeriodicVectorCat ℚ`.
3. **Split distinguished triangles**: `Triangulated.distTriangSectionRetraction` and the canonical
   fiber–kernel additive equivalence `Triangulated.distTriangFiberKerAddEquiv`.

## Main declarations

* `CategoryTheory.IsMappingObjectLocal`,
  `CategoryTheory.isMappingObjectLocal_iff_subsingleton_hom`,
  `CategoryTheory.isMappingObjectLocal_iff_rightOrthogonal`,
  `CategoryTheory.isMappingObjectLocal_of_isLimit`.
* `CategoryTheory.IsZLocalizedAtPrime`, `CategoryTheory.IsPComplete`,
  `CategoryTheory.isIso_nsmul_cofiber_of_coprime`,
  `CategoryTheory.isZLocalizedAtPrime_of_isPComplete`,
  `CategoryTheory.isZero_of_isIso_nsmul_of_isPComplete`,
  `CategoryTheory.isPComplete_of_nsmul_id_eq_zero`.
* `CategoryTheory.Triangulated.exists_retraction_of_distTriang_of_section`,
  `CategoryTheory.Triangulated.distTriangSectionRetraction`,
  `CategoryTheory.Triangulated.distTriangSectionRetraction_comp_mor₁_add`,
  `CategoryTheory.Triangulated.distTriangFiberKerAddEquiv`.
-/

public section

universe w v u

namespace CategoryTheory

open Category Limits MonoidalCategory Pretriangulated ZeroObject

/-! ### 1. Mapping-object locality in closed monoidal categories -/

section MappingObjectLocality
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Mapping-object formulation of `E`-locality in a monoidal closed category `C`:
`W` is mapping-object `E`-local if `(ihom Z).obj W` is zero for every `E`-acyclic `Z`. -/
def IsMappingObjectLocal (E W : C) : Prop :=
  ∀ Z : C, tensorAcyclic E Z → IsZero ((ihom Z).obj W)

/-- Unfolding characterization of `IsMappingObjectLocal E W`. -/
@[grind =] lemma isMappingObjectLocal_iff (E W : C) :
    IsMappingObjectLocal E W ↔ ∀ Z : C, tensorAcyclic E Z → IsZero ((ihom Z).obj W) := Iff.rfl

/-- Isomorphism invariance of `IsMappingObjectLocal` in the target object `W`. -/
theorem IsMappingObjectLocal.of_iso {E W₁ W₂ : C} (e : W₁ ≅ W₂)
    (h : IsMappingObjectLocal E W₁) : IsMappingObjectLocal E W₂ :=
  fun Z hZ ↦ (h Z hZ).of_iso ((ihom Z).mapIso e).symm

/-- Isomorphism invariance equivalence for `IsMappingObjectLocal` in the target object. -/
theorem isMappingObjectLocal_iff_of_iso {E W₁ W₂ : C} (e : W₁ ≅ W₂) :
    IsMappingObjectLocal E W₁ ↔ IsMappingObjectLocal E W₂ :=
  ⟨IsMappingObjectLocal.of_iso e, IsMappingObjectLocal.of_iso e.symm⟩

/-- Equivalence between internal mapping-object `E`-locality and vanishing of Hom-sets out of
every `E`-acyclic object in a preadditive monoidal closed category. -/
theorem isMappingObjectLocal_iff_subsingleton_hom [Preadditive C] [MonoidalPreadditive C]
    (E W : C) :
    IsMappingObjectLocal E W ↔ ∀ Z : C, tensorAcyclic E Z → Subsingleton (Z ⟶ W) := by
  constructor
  · intro h Z hZ
    have hZ0 : IsZero ((ihom Z).obj W) := h Z hZ
    refine ⟨fun f g ↦ ?_⟩
    have h1 : (ihom.adjunction Z).homEquiv (𝟙_ C) W ((ρ_ Z).hom ≫ f) =
        (ihom.adjunction Z).homEquiv (𝟙_ C) W ((ρ_ Z).hom ≫ g) := hZ0.eq_of_tgt _ _
    exact (Iso.cancel_iso_hom_left (ρ_ Z) f g).1
      (((ihom.adjunction Z).homEquiv (𝟙_ C) W).injective h1)
  · intro hW Z hZ
    rw [IsZero.iff_id_eq_zero]
    have hsrc : tensorAcyclic E (Z ⊗ (ihom Z).obj W) :=
      (tensorAcyclic E).prop_tensor_right hZ ((ihom Z).obj W)
    apply ((ihom.adjunction Z).homEquiv ((ihom Z).obj W) W).symm.injective
    exact (hW _ hsrc).elim _ _

/-- Equivalence between `IsMappingObjectLocal E W` and `(tensorAcyclic E).rightOrthogonal W`. -/
theorem isMappingObjectLocal_iff_rightOrthogonal [Preadditive C] [MonoidalPreadditive C]
    (E W : C) : IsMappingObjectLocal E W ↔ (tensorAcyclic E).rightOrthogonal W := by
  rw [isMappingObjectLocal_iff_subsingleton_hom]
  exact ⟨fun h Z f hZ ↦ (h Z hZ).elim f 0, fun h Z hZ ↦ ⟨fun f g ↦ (h f hZ).trans (h g hZ).symm⟩⟩

/-- Every zero object is mapping-object `E`-local in a preadditive monoidal closed category. -/
theorem isMappingObjectLocal_of_isZero [Preadditive C] [MonoidalPreadditive C] (E : C) {W : C}
    (hW : IsZero W) : IsMappingObjectLocal E W :=
  (isMappingObjectLocal_iff_subsingleton_hom E W).2 fun _ _ ↦ ⟨fun f g ↦ hW.eq_of_tgt f g⟩

/-- The chosen zero object `0 : C` is mapping-object `E`-local in a preadditive monoidal closed
category. -/
lemma isMappingObjectLocal_zero [HasZeroObject C] [Preadditive C] [MonoidalPreadditive C]
    (E : C) : IsMappingObjectLocal E (0 : C) :=
  isMappingObjectLocal_of_isZero E (isZero_zero C)

/-- Mapping-object `E`-local objects are closed under arbitrary categorical limits. -/
theorem isMappingObjectLocal_of_isLimit [Preadditive C] [MonoidalPreadditive C] (E : C)
    {J : Type*} [Category* J] {F : J ⥤ C} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j : J, IsMappingObjectLocal E (F.obj j)) : IsMappingObjectLocal E c.pt := by
  rw [isMappingObjectLocal_iff_subsingleton_hom]
  intro Z hZ
  refine ⟨fun f g ↦ hc.hom_ext fun j ↦ ?_⟩
  exact ((isMappingObjectLocal_iff_subsingleton_hom E (F.obj j)).1 (hF j) Z hZ).elim _ _
end MappingObjectLocality

section MappingObjectLocalityWitnesses
/-- Positive `[Nontrivial]` witness for `IsMappingObjectLocal` in `ModuleCat ℤ`:
`ZMod 2` is nonzero and mapping-object `𝟙_`-local. -/
theorem isMappingObjectLocal_unit_zmodTwo_moduleCat_int :
    ¬ IsZero (ModuleCat.of ℤ (ZMod 2)) ∧
      IsMappingObjectLocal (𝟙_ (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ (ZMod 2)) := by
  refine ⟨fun hZ ↦ not_subsingleton (ZMod 2) (ModuleCat.isZero_of_iff_subsingleton.1 hZ),
    (isMappingObjectLocal_iff_rightOrthogonal _ _).2 ?_⟩
  intro Z f hZ
  exact ((tensorAcyclic_iff _ _).1 hZ |>.of_iso (λ_ Z).symm).eq_of_src f 0

/-- Negative `[Nontrivial]` witness for `IsMappingObjectLocal` in `ModuleCat ℤ`:
`ℤ` is not mapping-object `0`-local. -/
theorem not_isMappingObjectLocal_zero_int_moduleCat_int :
    ¬ IsMappingObjectLocal (0 : ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) := by
  rw [isMappingObjectLocal_iff_rightOrthogonal]
  intro hloc
  have h0Z : tensorAcyclic (0 : ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) := by
    rw [tensorAcyclic_zero]; trivial
  exact not_subsingleton ℤ <|
    ModuleCat.isZero_of_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 (hloc (𝟙 _) h0Z))
end MappingObjectLocalityWitnesses

/-! ### 2. Bézout prime invertibility, $\mathbb{Z}_{(p)}$-locality, and $p$-completeness -/

section ZLocalizedAndPComplete
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object `X` in a preadditive category is *$\mathbb{Z}_{(p)}$-local* if multiplication by
every prime `ℓ ≠ p` on `X` is an isomorphism. -/
def IsZLocalizedAtPrime (p : ℕ) (X : C) : Prop :=
  ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ p → IsIso (ℓ • 𝟙 X)

/-- Unfolding characterization of `IsZLocalizedAtPrime p X`. -/
@[grind =] lemma isZLocalizedAtPrime_iff (p : ℕ) (X : C) :
    IsZLocalizedAtPrime p X ↔ ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ p → IsIso (ℓ • 𝟙 X) := Iff.rfl

/-- Isomorphism invariance of `IsZLocalizedAtPrime`. -/
theorem IsZLocalizedAtPrime.of_iso {p : ℕ} {X Y : C} (e : X ≅ Y)
    (hX : IsZLocalizedAtPrime p X) : IsZLocalizedAtPrime p Y := fun ℓ hℓ hne ↦ by
  have : IsIso (ℓ • 𝟙 X) := hX ℓ hℓ hne
  have heq : ℓ • 𝟙 Y = e.inv ≫ (ℓ • 𝟙 X) ≫ e.hom := by
    symm; rw [Preadditive.nsmul_comp, id_comp, Preadditive.comp_nsmul, Iso.inv_hom_id]
  rw [heq]; infer_instance

/-- Isomorphism invariance equivalence for `IsZLocalizedAtPrime`. -/
theorem isZLocalizedAtPrime_iff_of_iso {p : ℕ} {X Y : C} (e : X ≅ Y) :
    IsZLocalizedAtPrime p X ↔ IsZLocalizedAtPrime p Y :=
  ⟨IsZLocalizedAtPrime.of_iso e, IsZLocalizedAtPrime.of_iso e.symm⟩

/-- Every zero object is $\mathbb{Z}_{(p)}$-local. -/
theorem isZLocalizedAtPrime_of_isZero (p : ℕ) {X : C} (hX : IsZero X) :
    IsZLocalizedAtPrime p X := fun _ _ _ ↦ ⟨⟨0, hX.eq_of_src _ _, hX.eq_of_src _ _⟩⟩

/-- The chosen zero object `0 : C` is $\mathbb{Z}_{(p)}$-local. -/
lemma isZLocalizedAtPrime_zero [HasZeroObject C] (p : ℕ) :
    IsZLocalizedAtPrime p (0 : C) := isZLocalizedAtPrime_of_isZero p (isZero_zero C)

/-- If multiplication by `ℓ` is an isomorphism on every diagram object `F.obj j`, then it is an
isomorphism on the vertex of any limit cone of `F`. -/
theorem isIso_nsmul_conePt_of_isLimit {J : Type*} [Category* J] {F : J ⥤ C} {c : Cone F}
    (hc : IsLimit c) (ℓ : ℕ) (hiso : ∀ j : J, IsIso (ℓ • 𝟙 (F.obj j))) :
    IsIso (ℓ • 𝟙 c.pt) := by
  let invCone : Cone F :=
    { pt := c.pt
      π :=
        { app := fun j ↦ c.π.app j ≫ inv (ℓ • 𝟙 (F.obj j))
          naturality := fun i j f ↦ by
            dsimp; rw [id_comp]
            have hcomm : (ℓ • 𝟙 (F.obj i)) ≫ F.map f = F.map f ≫ (ℓ • 𝟙 (F.obj j)) := by
              rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, comp_id]
            have hinv : inv (ℓ • 𝟙 (F.obj i)) ≫ F.map f = F.map f ≫ inv (ℓ • 𝟙 (F.obj j)) := by
              rw [IsIso.inv_comp_eq, ← assoc, hcomm, assoc, IsIso.hom_inv_id, comp_id]
            rw [← c.w f, assoc, ← hinv, assoc] } }
  have hinv_smul (j : J) : ℓ • inv (ℓ • 𝟙 (F.obj j)) = 𝟙 (F.obj j) := by
    rw [← id_comp (inv (ℓ • 𝟙 (F.obj j))), ← Preadditive.nsmul_comp, IsIso.hom_inv_id]
  refine ⟨⟨hc.lift invCone, hc.hom_ext fun j ↦ ?_, hc.hom_ext fun j ↦ ?_⟩⟩
  · rw [assoc, hc.fac invCone j, id_comp]; dsimp [invCone]
    rw [Preadditive.nsmul_comp, id_comp, ← Preadditive.comp_nsmul, hinv_smul, comp_id]
  · rw [assoc, Preadditive.nsmul_comp, id_comp, Preadditive.comp_nsmul, hc.fac invCone j]
    dsimp [invCone]; rw [← Preadditive.comp_nsmul, hinv_smul, comp_id]

/-- $\mathbb{Z}_{(p)}$-local objects are closed under arbitrary categorical limits. -/
theorem isZLocalizedAtPrime_of_isLimit {p : ℕ} {J : Type*} [Category* J] {F : J ⥤ C}
    {c : Cone F} (hc : IsLimit c) (hF : ∀ j : J, IsZLocalizedAtPrime p (F.obj j)) :
    IsZLocalizedAtPrime p c.pt :=
  fun ℓ hℓ hne ↦ isIso_nsmul_conePt_of_isLimit hc ℓ fun j ↦ hF j ℓ hℓ hne

/-- If multiplication by `ℓ` on `X` is an isomorphism, then so is multiplication by `ℓ ^ r`. -/
theorem isIso_pow_nsmul_id {X : C} {ℓ : ℕ} (h : IsIso (ℓ • 𝟙 X)) :
    ∀ r : ℕ, IsIso ((ℓ ^ r) • 𝟙 X)
  | 0 => by simpa using (inferInstance : IsIso (𝟙 X))
  | r + 1 => by
    have : IsIso ((ℓ ^ r) • 𝟙 X) := isIso_pow_nsmul_id h r
    have heq : (ℓ ^ (r + 1)) • 𝟙 X = ((ℓ ^ r) • 𝟙 X) ≫ (ℓ • 𝟙 X) := by
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, ← mul_smul, pow_succ]
    rw [heq]; infer_instance

/-- If multiplication by `ℓ` is invertible on `X` while `(ℓ ^ r) • 𝟙 X = 0`, then `X` is zero. -/
theorem isZero_of_isIso_nsmul_of_pow_nsmul_id_eq_zero {X : C} {ℓ r : ℕ} (hiso : IsIso (ℓ • 𝟙 X))
    (htors : (ℓ ^ r) • 𝟙 X = 0) : IsZero X := by
  have : IsIso ((ℓ ^ r) • 𝟙 X) := isIso_pow_nsmul_id hiso r
  exact (IsZero.iff_id_eq_zero X).2 <|
    (IsIso.inv_hom_id _).symm.trans <| (congrArg (inv ((ℓ ^ r) • 𝟙 X) ≫ ·) htors).trans comp_zero

private lemma zsmul_bezout_decomp {ℓ m : ℕ} (hcop : Nat.Coprime ℓ m) {M : Type*} [AddCommGroup M]
    (x : M) : x = Int.gcdA ℓ m • (ℓ • x) + Int.gcdB ℓ m • (m • x) := by
  have hbez : (ℓ : ℤ) * Int.gcdA ℓ m + (m : ℤ) * Int.gcdB ℓ m = 1 := by
    simpa [Int.gcd_natCast_natCast, hcop.gcd_eq_one] using (Int.gcd_eq_gcd_ab (ℓ : ℤ) (m : ℤ)).symm
  calc x = (1 : ℤ) • x := (one_smul _ _).symm
    _ = ((ℓ : ℤ) * Int.gcdA ℓ m + (m : ℤ) * Int.gcdB ℓ m) • x := by rw [hbez]
    _ = Int.gcdA ℓ m • (ℓ • x) + Int.gcdB ℓ m • (m • x) := by
      rw [add_smul, mul_comm (ℓ : ℤ), mul_smul, mul_comm (m : ℤ), mul_smul,
        natCast_zsmul, natCast_zsmul]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- An object `X` in a pretriangulated category is *$p$-complete* ($X \simeq \lim_{r \ge 1}
X / p^r$) if `X` is isomorphic to the limit of an `ℕᵒᵖ`-tower `F` whose `r`-th stage fits into a
distinguished mod-$p^{r+1}$ cofiber triangle `X ⟶[p^(r+1) • 𝟙 X] X ⟶ F(r) ⟶ X⟦1⟧`. -/
def IsPComplete (p : ℕ) (X : C) : Prop :=
  ∃ (F : ℕᵒᵖ ⥤ C) (c : Cone F) (e : X ≅ c.pt),
    Nonempty (IsLimit c) ∧
      ∀ r : ℕ, ∃ δ : F.obj (Opposite.op r) ⟶ X⟦(1 : ℤ)⟧,
        Triangle.mk ((p ^ (r + 1)) • 𝟙 X) (e.hom ≫ c.π.app (Opposite.op r)) δ ∈ distTriang C

/-- Unfolding characterization of `IsPComplete p X`. -/
@[grind =] lemma isPComplete_iff (p : ℕ) (X : C) :
    IsPComplete p X ↔
      ∃ (F : ℕᵒᵖ ⥤ C) (c : Cone F) (e : X ≅ c.pt),
        Nonempty (IsLimit c) ∧
          ∀ r : ℕ, ∃ δ : F.obj (Opposite.op r) ⟶ X⟦(1 : ℤ)⟧,
            Triangle.mk ((p ^ (r + 1)) • 𝟙 X) (e.hom ≫ c.π.app (Opposite.op r)) δ ∈ distTriang C :=
  Iff.rfl

/-- Isomorphism invariance of `IsPComplete`. -/
theorem IsPComplete.of_iso {p : ℕ} {X Y : C} (eXY : X ≅ Y) (hX : IsPComplete p X) :
    IsPComplete p Y := by
  obtain ⟨F, c, e, ⟨hc⟩, htri⟩ := hX
  refine ⟨F, c, eXY.symm ≪≫ e, ⟨hc⟩, fun r ↦ ?_⟩
  obtain ⟨δ, hr⟩ := htri r
  refine ⟨δ ≫ (shiftFunctor C (1 : ℤ)).map eXY.hom,
    isomorphic_distinguished _ hr _ (Triangle.isoMk _ _ eXY.symm eXY.symm (Iso.refl _) ?_ ?_ ?_)⟩
  · dsimp; rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, comp_id]
  · dsimp; rw [comp_id, assoc]
  · dsimp; rw [id_comp, assoc, ← Functor.map_comp, eXY.hom_inv_id, Functor.map_id, comp_id]

/-- Isomorphism invariance equivalence for `IsPComplete`. -/
theorem isPComplete_iff_of_iso {p : ℕ} {X Y : C} (e : X ≅ Y) :
    IsPComplete p X ↔ IsPComplete p Y := ⟨IsPComplete.of_iso e, IsPComplete.of_iso e.symm⟩

/-- **Bézout cofiber prime-invertibility**: on any distinguished cofiber
`E ⟶[m • 𝟙 E] E ⟶[q] X ⟶[δ] E⟦1⟧`, multiplication by `ℓ` on `X` is an isomorphism whenever
`Nat.Coprime ℓ m`. -/
theorem isIso_nsmul_cofiber_of_coprime {E X : C} {q : E ⟶ X} {δ : X ⟶ E⟦(1 : ℤ)⟧} {ℓ m : ℕ}
    (hcop : Nat.Coprime ℓ m) (htri : Triangle.mk (m • 𝟙 E) q δ ∈ distTriang C) :
    IsIso (ℓ • 𝟙 X) := by
  let a : ℤ := Int.gcdA ℓ m
  let b : ℤ := Int.gcdB ℓ m
  have hm_q : ∀ {A : C} (g : A ⟶ E), (m • g) ≫ q = 0 := fun g ↦ by
    have h12 : (m • 𝟙 E) ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ htri
    rw [← comp_id g, ← Preadditive.comp_nsmul, assoc, h12, comp_zero]
  have hm_δ : ∀ {A : C} (y : A ⟶ X), m • (y ≫ δ) = 0 := fun y ↦ by
    have h31 : δ ≫ (m • 𝟙 E)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ htri
    rw [Functor.map_nsmul, Functor.map_id] at h31
    rw [← comp_id (y ≫ δ), ← Preadditive.comp_nsmul, assoc, h31, comp_zero]
  refine isIso_of_yoneda_map_bijective (ℓ • 𝟙 X) fun A ↦ ⟨fun f₁ f₂ hf ↦ ?_, fun y ↦ ?_⟩
  · apply sub_eq_zero.mp
    set f : A ⟶ X := f₁ - f₂
    have hlf : ℓ • f = 0 := by
      have hf' : f ≫ (ℓ • 𝟙 X) = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact hf
      simpa [Preadditive.comp_nsmul] using hf'
    have hfδ : f ≫ δ = 0 := by
      rw [zsmul_bezout_decomp hcop (f ≫ δ), ← Preadditive.nsmul_comp, hlf, zero_comp, hm_δ f,
        smul_zero, smul_zero, add_zero]
    obtain ⟨g, hf_q⟩ := Triangle.coyoneda_exact₃ _ htri f hfδ
    dsimp at g hf_q
    have hlgq : (ℓ • g) ≫ q = 0 := by rw [Preadditive.nsmul_comp, ← hf_q]; exact hlf
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ _ htri (ℓ • g) hlgq
    dsimp at h hh
    have hlg : ℓ • g = m • h := by simpa [Preadditive.comp_nsmul] using hh
    rw [hf_q, zsmul_bezout_decomp hcop g, Preadditive.add_comp, hlg, Preadditive.zsmul_comp,
      Preadditive.zsmul_comp, hm_q h, hm_q g, smul_zero, smul_zero, add_zero]
  · have hyδ : (y - a • (ℓ • y)) ≫ δ = 0 := by
      have heq : y - a • (ℓ • y) = b • (m • y) :=
        sub_eq_of_eq_add' (zsmul_bezout_decomp hcop y)
      rw [heq, Preadditive.zsmul_comp, Preadditive.nsmul_comp, hm_δ y, smul_zero]
    obtain ⟨g, hg_q⟩ := Triangle.coyoneda_exact₃ _ htri (y - a • (ℓ • y)) hyδ
    dsimp at g hg_q
    have hgq : g ≫ q = (a • (ℓ • g)) ≫ q := by
      conv_lhs => rw [zsmul_bezout_decomp hcop g]
      rw [Preadditive.add_comp, Preadditive.zsmul_comp (m • g) q b, hm_q g, smul_zero, add_zero]
    refine ⟨a • y + (a • g) ≫ q, ?_⟩
    dsimp
    rw [Preadditive.comp_nsmul, comp_id, smul_add, smul_comm (ℓ : ℕ) a y,
      ← Preadditive.nsmul_comp, smul_comm (ℓ : ℕ) a g, ← hgq, ← hg_q, add_sub_cancel]

/-- Every $p$-complete object at a prime `p` is $\mathbb{Z}_{(p)}$-local. -/
theorem isZLocalizedAtPrime_of_isPComplete {p : ℕ} [Fact p.Prime] {X : C}
    (hX : IsPComplete p X) : IsZLocalizedAtPrime p X := by
  obtain ⟨F, c, e, ⟨hc⟩, htri⟩ := hX
  refine IsZLocalizedAtPrime.of_iso e.symm fun ℓ hℓ hne ↦ ?_
  have hp : Nat.Prime p := Fact.out
  exact isIso_nsmul_conePt_of_isLimit hc ℓ fun ⟨r⟩ ↦ by
    obtain ⟨δ, hr⟩ := htri r
    exact isIso_nsmul_cofiber_of_coprime
      ((Nat.Coprime.pow_right (r + 1)) ((hℓ.coprime_iff_not_dvd).2 fun hdvd ↦
        hne ((hp.dvd_iff_eq hℓ.ne_one).1 hdvd).symm)) hr

/-- If multiplication by `ℓ` is invertible on an `ℓ`-complete object `X`, then `X` is zero. -/
theorem isZero_of_isIso_nsmul_of_isPComplete {X : C} {ℓ : ℕ} (hiso : IsIso (ℓ • 𝟙 X))
    (hcomp : IsPComplete ℓ X) : IsZero X := by
  obtain ⟨F, c, e, ⟨hc⟩, htri⟩ := hcomp
  have hXc : IsZero c.pt := (IsZero.iff_id_eq_zero c.pt).2 <| hc.hom_ext fun ⟨r⟩ ↦ by
    obtain ⟨δ, hr⟩ := htri r
    exact (Triangle.isZero₃_of_isIso₁ _ hr (isIso_pow_nsmul_id hiso (r + 1))).eq_of_tgt _ _
  exact hXc.of_iso e

/-- The split zero-map triangle `X ⟶[0] X ⟶[inl] X ⊞ X⟦1⟧ ⟶[snd] X⟦1⟧` is distinguished. -/
theorem zero_inl_snd_distinguished [HasBinaryBiproducts C] (X : C) :
    Triangle.mk (0 : X ⟶ X) (biprod.inl : X ⟶ X ⊞ X⟦(1 : ℤ)⟧) biprod.snd ∈ distTriang C := by
  have hrot := inv_rot_of_distTriang _ (binaryBiproductTriangle_distinguished X (X⟦(1 : ℤ)⟧))
  refine isomorphic_distinguished _ hrot _
    (Triangle.isoMk _ _ ((shiftEquiv C (1 : ℤ)).unitIso.app X)
      (Iso.refl X) (Iso.refl (X ⊞ X⟦(1 : ℤ)⟧)) ?_
      (by simp [Triangle.invRotate, binaryBiproductTriangle]) ?_)
  · simp [Triangle.invRotate, binaryBiproductTriangle]
  · dsimp [Triangle.invRotate, binaryBiproductTriangle]
    rw [id_comp]; congr 1
    exact ((Iso.eq_comp_inv ((shiftEquiv C (1 : ℤ)).counitIso.app (X⟦(1 : ℤ)⟧))).2
      ((shiftEquiv C (1 : ℤ)).functor_unit_comp X)).trans (id_comp _)

/-- Every object `X` with `p • 𝟙 X = 0` in a pretriangulated category with binary biproducts is
`p`-complete (witnessed by the idempotent projection tower on `X ⊞ X⟦1⟧`). -/
theorem isPComplete_of_nsmul_id_eq_zero [HasBinaryBiproducts C] {p : ℕ} {X : C}
    (hp : p • 𝟙 X = 0) : IsPComplete p X := by
  classical
  let proj : X ⊞ X⟦(1 : ℤ)⟧ ⟶ X ⊞ X⟦(1 : ℤ)⟧ := biprod.fst ≫ biprod.inl
  have hproj_idem : proj ≫ proj = proj := by simp [proj]
  let F : ℕᵒᵖ ⥤ C :=
    { obj := fun _ ↦ X ⊞ X⟦(1 : ℤ)⟧
      map := fun {a b} _ ↦ if a.unop = b.unop then 𝟙 (X ⊞ X⟦(1 : ℤ)⟧) else proj
      map_id := fun _ ↦ by simp
      map_comp := fun {a b c} f g ↦ by
        have hba : b.unop ≤ a.unop := leOfHom f.unop
        have hcb : c.unop ≤ b.unop := leOfHom g.unop
        by_cases hab : a.unop = b.unop
        · by_cases hbc : b.unop = c.unop
          · simp [hab, hbc]
          · simp [hab, hbc]
        · by_cases hbc : b.unop = c.unop
          · have hac : a.unop ≠ c.unop := hbc ▸ hab; simp [hbc, hac]
          · have hac : a.unop ≠ c.unop := by omega
            simp [hab, hbc, hac, hproj_idem] }
  let c : Cone F :=
    { pt := X
      π :=
        { app := fun _ ↦ biprod.inl
          naturality := fun {a b} f ↦ by dsimp [F]; split_ifs <;> simp [proj] } }
  have hπ_eq (s : Cone F) (r : ℕ) : s.π.app (Opposite.op r) = s.π.app (Opposite.op 0) := by
    have hr : s.π.app (Opposite.op (r + 1)) ≫ proj = s.π.app (Opposite.op r) := by
      have hw := s.w (homOfLE (Nat.le_succ r)).op
      dsimp [F] at hw; simpa [Nat.succ_ne_self] using hw
    have h0 : s.π.app (Opposite.op (r + 1)) ≫ proj = s.π.app (Opposite.op 0) := by
      have hw := s.w (homOfLE (Nat.zero_le (r + 1))).op
      dsimp [F] at hw; exact hw
    exact hr.symm.trans h0
  let hc : IsLimit c :=
    { lift := fun s ↦ s.π.app (Opposite.op 0) ≫ biprod.fst
      fac := fun s ⟨r⟩ ↦ by
        change (s.π.app (Opposite.op 0) ≫ biprod.fst) ≫ biprod.inl = s.π.app (Opposite.op r)
        rw [assoc]
        have h1 : s.π.app (Opposite.op 1) ≫ proj = s.π.app (Opposite.op 0) := by
          have hw := s.w (homOfLE (Nat.zero_le 1)).op; dsimp [F] at hw; simpa using hw
        calc s.π.app (Opposite.op 0) ≫ proj
            = (s.π.app (Opposite.op 1) ≫ proj) ≫ proj := by rw [h1]
          _ = s.π.app (Opposite.op 1) ≫ proj := by rw [assoc, hproj_idem]
          _ = s.π.app (Opposite.op 0) := h1
          _ = s.π.app (Opposite.op r) := (hπ_eq s r).symm
      uniq := fun s m hm ↦ by
        have h0 := hm (Opposite.op 0); dsimp [c] at h0
        calc m = m ≫ (biprod.inl ≫ biprod.fst) := by simp
          _ = (m ≫ biprod.inl) ≫ biprod.fst := (assoc _ _ _).symm
          _ = s.π.app (Opposite.op 0) ≫ biprod.fst := by rw [h0] }
  refine ⟨F, c, Iso.refl X, ⟨hc⟩, fun r ↦ ⟨biprod.snd, ?_⟩⟩
  have hpow : (p ^ (r + 1)) • 𝟙 X = 0 := by rw [pow_succ, mul_smul, hp, smul_zero]
  simpa [c, F, hpow] using zero_inl_snd_distinguished X
end ZLocalizedAndPComplete

section CompletionWitnesses
private lemma char_nsmul_id_periodicVectorCat_zmod (p : ℕ) [Fact p.Prime] :
    p • 𝟙 (𝟙_ (PeriodicVectorCat (ZMod p))) = 0 := by
  let _ : Linear (ZMod p) (PeriodicVectorCat (ZMod p)) :=
    inferInstanceAs (Linear (ZMod p) (FGModuleCat.{0} (ZMod p)))
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- Multiplication by any `n : ℕ` with `(n : K) ≠ 0` is an isomorphism on every object of
`PeriodicVectorCat K`. -/
theorem isIso_nsmul_id_periodicVectorCat_of_ne_zero (K : Type) [Field K] {n : ℕ}
    (hn : (n : K) ≠ 0) (X : PeriodicVectorCat K) : IsIso (n • 𝟙 X) := by
  let _ : Linear K (PeriodicVectorCat K) := inferInstanceAs (Linear K (FGModuleCat.{0} K))
  refine ⟨⟨(n : K)⁻¹ • 𝟙 X, ?_, ?_⟩⟩ <;>
  · rw [← Nat.cast_smul_eq_nsmul K, Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul]
    simp [hn]

/-- Positive `[Nontrivial]` witness for `IsPComplete` on `PeriodicVectorCat (ZMod p)`. -/
theorem isPComplete_unit_periodicVectorCat_zmod (p : ℕ) [Fact p.Prime] :
    IsPComplete p (𝟙_ (PeriodicVectorCat (ZMod p))) :=
  isPComplete_of_nsmul_id_eq_zero (char_nsmul_id_periodicVectorCat_zmod p)

/-- Negative `[Nontrivial]` witness for `IsPComplete` on `PeriodicVectorCat ℚ`. -/
theorem not_isPComplete_unit_periodicVectorCat_rat (p : ℕ) [Fact p.Prime] :
    ¬ IsPComplete p (𝟙_ (PeriodicVectorCat ℚ)) := fun hcomp ↦
  PeriodicVectorCat.not_isZero_unit ℚ <|
    isZero_of_isIso_nsmul_of_isPComplete
      (isIso_nsmul_id_periodicVectorCat_of_ne_zero ℚ
        (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) _) hcomp

/-- Positive `[Nontrivial]` witness for `IsZLocalizedAtPrime` on `PeriodicVectorCat (ZMod p)`. -/
theorem isZLocalizedAtPrime_unit_periodicVectorCat_zmod (p : ℕ) [Fact p.Prime] :
    IsZLocalizedAtPrime p (𝟙_ (PeriodicVectorCat (ZMod p))) :=
  isZLocalizedAtPrime_of_isPComplete (isPComplete_unit_periodicVectorCat_zmod p)

/-- Negative `[Nontrivial]` witness for `IsZLocalizedAtPrime` on `PeriodicVectorCat (ZMod p)`
at any prime `q ≠ p`. -/
theorem not_isZLocalizedAtPrime_unit_periodicVectorCat_zmod_ne {p q : ℕ} [Fact p.Prime]
    (hpq : p ≠ q) :
    ¬ IsZLocalizedAtPrime q (𝟙_ (PeriodicVectorCat (ZMod p))) := fun hloc ↦
  PeriodicVectorCat.not_isZero_unit (ZMod p) <|
    isZero_of_isIso_nsmul_of_pow_nsmul_id_eq_zero (ℓ := p) (r := 1)
      (hloc p Fact.out hpq) (by simpa using char_nsmul_id_periodicVectorCat_zmod p)
end CompletionWitnesses

/-! ### 3. Split distinguished triangles and fiber–kernel equivalences -/

namespace Triangulated
section SplitTriangles
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Any distinguished triangle `F ⟶[i] X ⟶[p] Y ⟶[δ] F⟦1⟧` with a section `s : Y ⟶ X`
(`s ≫ p = 𝟙 Y`) admits a retraction `r : X ⟶ F` with `i ≫ r = 𝟙 F` and `r ≫ i + p ≫ s = 𝟙 X`. -/
theorem exists_retraction_of_distTriang_of_section {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y}
    {δ : Y ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X}
    (hs : s ≫ p = 𝟙 Y) : ∃ r : X ⟶ F, i ≫ r = 𝟙 F ∧ r ≫ i + p ≫ s = 𝟙 X := by
  have hip : i ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hpδ : p ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hδ : δ = 0 := by rw [← id_comp δ, ← hs, assoc, hpδ, comp_zero]
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X - p ≫ s)
    (by dsimp; rw [Preadditive.sub_comp, id_comp, assoc, hs, comp_id, sub_self])
  dsimp at r hr
  refine ⟨r, ?_, by rw [← hr, sub_add_cancel]⟩
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (i ≫ r - 𝟙 F) (by
    dsimp [Triangle.invRotate]
    rw [Preadditive.sub_comp, id_comp, assoc, ← hr, Preadditive.comp_sub, comp_id,
      reassoc_of% hip, zero_comp, sub_zero, sub_self]; rfl)
  have hm1 : (Triangle.mk i p δ).invRotate.mor₁ = 0 := by
    simp [Triangle.invRotate, hδ]; rfl
  rw [hm1, comp_zero] at hq
  exact sub_eq_zero.mp hq

/-- Retraction morphism `r : X ⟶ F` extracted from a distinguished triangle
`F ⟶[i] X ⟶[p] Y ⟶[δ] F⟦1⟧` with section `s : Y ⟶ X` (`s ≫ p = 𝟙 Y`). -/
noncomputable def distTriangSectionRetraction {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y}
    {δ : Y ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X}
    (hs : s ≫ p = 𝟙 Y) : X ⟶ F :=
  (exists_retraction_of_distTriang_of_section hT hs).choose

/-- The morphism `i : F ⟶ X` composed with the chosen retraction `distTriangSectionRetraction`
is the identity on `F`. -/
@[simp, reassoc] lemma mor₁_comp_distTriangSectionRetraction {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y}
    {δ : Y ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X}
    (hs : s ≫ p = 𝟙 Y) : i ≫ distTriangSectionRetraction hT hs = 𝟙 F :=
  (exists_retraction_of_distTriang_of_section hT hs).choose_spec.1

/-- Complementary idempotent splitting identity `r ≫ i + p ≫ s = 𝟙 X`. -/
theorem distTriangSectionRetraction_comp_mor₁_add {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y}
    {δ : Y ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X}
    (hs : s ≫ p = 𝟙 Y) : distTriangSectionRetraction hT hs ≫ i + p ≫ s = 𝟙 X :=
  (exists_retraction_of_distTriang_of_section hT hs).choose_spec.2

/-- Canonical additive equivalence `G.obj F ≃+ ker (G.map p)` for any additive functor
`G : C ⥤ AddCommGrpCat` applied to a distinguished triangle with a section `s : Y ⟶ X`. -/
noncomputable def distTriangFiberKerAddEquiv (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y} {δ : Y ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X} (hs : s ≫ p = 𝟙 Y) :
    G.obj F ≃+ (G.map p).hom.ker where
  toFun z := ⟨(G.map i).hom z, by
    have hip : i ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← G.map_comp,
      hip, Functor.map_zero, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]⟩
  invFun x := (G.map (distTriangSectionRetraction hT hs)).hom x.1
  left_inv z := by
    dsimp; rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← G.map_comp,
      mor₁_comp_distTriangSectionRetraction hT hs, G.map_id]; rfl
  right_inv x := Subtype.ext <| by
    dsimp; have hx0 : (G.map p).hom x.1 = 0 := x.2
    have hsum : (G.map (distTriangSectionRetraction hT hs ≫ i)).hom x.1 +
        (G.map (p ≫ s)).hom x.1 = x.1 := by
      simpa [Functor.map_add] using
        congrArg (fun u ↦ (G.map u).hom x.1) (distTriangSectionRetraction_comp_mor₁_add hT hs)
    rw [G.map_comp, G.map_comp, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hx0, map_zero, add_zero] at hsum
    exact hsum
  map_add' a b := Subtype.ext (map_add (G.map i).hom a b)

/-- Underlying element in `G.obj X` of `distTriangFiberKerAddEquiv G hT hs z`. -/
@[simp] lemma distTriangFiberKerAddEquiv_apply_coe (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y} {δ : Y ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X} (hs : s ≫ p = 𝟙 Y) (z : G.obj F) :
    (distTriangFiberKerAddEquiv G hT hs z).1 = (G.map i).hom z := by
  unfold distTriangFiberKerAddEquiv; rfl

/-- Evaluation of the inverse equivalence `(distTriangFiberKerAddEquiv G hT hs).symm`. -/
@[simp] lemma distTriangFiberKerAddEquiv_symm_apply (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    {F X Y : C} {i : F ⟶ X} {p : X ⟶ Y} {δ : Y ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang C) {s : Y ⟶ X} (hs : s ≫ p = 𝟙 Y)
    (x : (G.map p).hom.ker) :
    (distTriangFiberKerAddEquiv G hT hs).symm x =
      (G.map (distTriangSectionRetraction hT hs)).hom x.1 := by
  unfold distTriangFiberKerAddEquiv; rfl
end SplitTriangles
end Triangulated

end CategoryTheory
