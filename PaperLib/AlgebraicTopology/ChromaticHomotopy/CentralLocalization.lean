module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BalmerSupport
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Graded Endomorphism Rings, Cone Nilpotence, and Balmer Prime Detection

Categorical and graded-ring foundations for central localization and comparison maps on Balmer's
prime spectrum of a symmetric tensor-triangulated category:
1. **Shifted graded endomorphism rings** (`EndGradedPiece`, `EndGradedRing`, `NatEndGradedPiece`,
   `NatEndGradedRing`, `natEndGradedRingInclusion`): `ℤ`- and `ℕ`-graded endomorphism rings of
   `𝟙_ C` under shift composition, with injective `ℕ ↪ ℤ` inclusion.
2. **Braided twisted section rings** (`TwistedSectionPiece`, `TwistedSectionRing`,
   `TwistedSectionRing.map`): graded commutative section rings attached to lax monoidal/braided
   functors `τ : Discrete (Multiplicative M) ⥤ C`, with covariant functoriality.
3. **Graded polynomial models on `PeriodicVectorCat K`**: graded commutativity and graded ring
   isomorphisms `natEndGradedRingEquivPolynomial` (`≃+* K[X]`) and
   `endGradedRingEquivLaurentPolynomial` (`≃+* LaurentPolynomial K`).
4. **Mapping-cone calculus and Balmer prime detection** (`coneObj`, `balmerSupportCone`,
   `balmerOpenCone`, `IsBifunctorialTensorShift`, `sq_tensor_cone_eq_zero`, `balmerOpenCone_tensor`,
   `balmerOpenCone_add_subset`, `balmerPrimeSectionSubgroup`).
5. **Concrete `[Nontrivial]` witnesses**: explicit evaluation on `PeriodicVectorCat ℚ`, prime
   separation on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`, and sharpness of
   `IsBifunctorialTensorShift`.
-/

@[expose] public section

open scoped DirectSum BigOperators Polynomial

namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory Pretriangulated Triangulated ZeroObject
universe v v₁ v₂ v₃ u u₁ u₂ u₃ w

private lemma unit_coherence_inv {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by
  rw [← leftUnitor_tensor_inv, ← leftUnitor_inv_naturality]

/-- Extensionality for `GradedMonoid` elements valued in a hom-family `k ↦ (X ⟶ Y k)`. -/
lemma gradedMonoid_hom_ext {ι : Type w} {C : Type u} [Category.{v} C]
    (X : C) (Y : ι → C) {i j : ι} (hij : i = j)
    {f : X ⟶ Y i} {g : X ⟶ Y j} (h : f ≫ eqToHom (congrArg Y hij) = g) :
    (⟨i, f⟩ : GradedMonoid (fun k ↦ X ⟶ Y k)) = ⟨j, g⟩ := by
  subst hij; simp only [eqToHom_refl, Category.comp_id] at h; subst h; rfl

/-! ### 1. Graded Endomorphism Rings of the Monoidal Unit -/

section EndGradedRing

private lemma shiftFunctorAdd'_inv_comp_eqToHom (C : Type u) [Category.{v} C] [HasShift C ℤ]
    {a b c c' : ℤ} (h : a + b = c) (hcc' : c = c') (X : C) :
    (shiftFunctorAdd' C a b c h).inv.app X ≫ eqToHom (by rw [hcc']) =
      (shiftFunctorAdd' C a b c' (h.trans hcc')).inv.app X := by subst hcc'; simp

section EndGradedDefs
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- Degree-`d` homogeneous piece `𝟙_ C ⟶ (𝟙_ C)⟦d⟧` of the `ℤ`-graded unit endomorphism ring. -/
abbrev EndGradedPiece (d : ℤ) : Type v := 𝟙_ C ⟶ (𝟙_ C)⟦d⟧

/-- Definitional unfolding of `EndGradedPiece C d`. -/
lemma endGradedPiece_def (d : ℤ) : EndGradedPiece C d = (𝟙_ C ⟶ (𝟙_ C)⟦d⟧) := rfl

/-- Degree-`n` homogeneous piece `𝟙_ C ⟶ (𝟙_ C)⟦(n : ℤ)⟧` of the `ℕ`-graded unit
endomorphism ring. -/
abbrev NatEndGradedPiece (n : ℕ) : Type v := 𝟙_ C ⟶ (𝟙_ C)⟦(n : ℤ)⟧

/-- Definitional unfolding of `NatEndGradedPiece C n`. -/
lemma natEndGradedPiece_def (n : ℕ) : NatEndGradedPiece C n = (𝟙_ C ⟶ (𝟙_ C)⟦(n : ℤ)⟧) := rfl

private lemma endGradedMul_one_mul (j : ℤ) (g : 𝟙_ C ⟶ (𝟙_ C)⟦j⟧) :
    ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ g⟦(0 : ℤ)⟧' ≫
        (shiftFunctorAdd' C j 0 (0 + j) (add_comm j 0)).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [zero_add]) = g := by
  rw [Category.assoc, Category.assoc, shiftFunctorAdd'_inv_comp_eqToHom C _ (zero_add j),
    shiftFunctorAdd'_add_zero_inv_app, ← Category.assoc,
    ← NatTrans.naturality (shiftFunctorZero C ℤ).inv g, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]; rfl

private lemma endGradedMul_mul_one (i : ℤ) (f : 𝟙_ C ⟶ (𝟙_ C)⟦i⟧) :
    (f ≫ ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))⟦i⟧' ≫
        (shiftFunctorAdd' C 0 i (i + 0) (add_comm 0 i)).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [add_zero]) = f := by
  rw [Category.assoc, Category.assoc, shiftFunctorAdd'_inv_comp_eqToHom C _ (add_zero i),
    shiftFunctorAdd'_zero_add_inv_app, ← Functor.map_comp, Iso.inv_hom_id_app]
  change f ≫ (shiftFunctor C i).map (𝟙 (𝟙_ C)) = f; rw [Functor.map_id, Category.comp_id]

private lemma endGradedMul_assoc (i j k : ℤ)
    (f : 𝟙_ C ⟶ (𝟙_ C)⟦i⟧) (g : 𝟙_ C ⟶ (𝟙_ C)⟦j⟧) (h : 𝟙_ C ⟶ (𝟙_ C)⟦k⟧) :
    (((f ≫ g⟦i⟧' ≫ (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.app (𝟙_ C)) ≫
        h⟦i + j⟧' ≫
          (shiftFunctorAdd' C k (i + j) (i + j + k) (add_comm k (i + j))).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [add_assoc])) =
      f ≫ (g ≫ h⟦j⟧' ≫ (shiftFunctorAdd' C k j (j + k) (add_comm k j)).inv.app (𝟙_ C))⟦i⟧' ≫
        (shiftFunctorAdd' C (j + k) i (i + (j + k)) (add_comm (j + k) i)).inv.app (𝟙_ C) := by
  have hnat := (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.naturality h
  dsimp at hnat; simp only [Functor.map_comp, Category.assoc]
  rw [shiftFunctorAdd'_inv_comp_eqToHom C _ (add_assoc i j k)]
  have hswap : h⟦j⟧'⟦i⟧' ≫
      (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.app ((𝟙_ C)⟦k⟧) ≫
      (shiftFunctorAdd' C k (i + j) (i + (j + k))
        ((add_comm k (i + j)).trans (add_assoc i j k))).inv.app (𝟙_ C) =
      (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.app (𝟙_ C) ≫ h⟦i + j⟧' ≫
        (shiftFunctorAdd' C k (i + j) (i + (j + k))
          ((add_comm k (i + j)).trans (add_assoc i j k))).inv.app (𝟙_ C) := by
    rw [← Category.assoc _ (h⟦i + j⟧'), ← hnat, Category.assoc]
  rw [← hswap]; congr 1; congr 1; congr 1
  exact (shiftFunctorAdd'_assoc_inv_app (C := C) k j i (j + k) (i + j) (i + (j + k))
    (add_comm k j) (add_comm j i) (by ring) (𝟙_ C)).symm

/-- Graded unit `GradedMonoid.GOne` on `EndGradedPiece C`. -/
noncomputable instance instGOneEndGradedPiece : GradedMonoid.GOne (EndGradedPiece C) where
  one := (shiftFunctorZero C ℤ).inv.app (𝟙_ C)

/-- Graded multiplication `GradedMonoid.GMul` on `EndGradedPiece C`. -/
noncomputable instance instGMulEndGradedPiece : GradedMonoid.GMul (EndGradedPiece C) where
  mul {i j} f g :=
    f ≫ g⟦i⟧' ≫ (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.app (𝟙_ C)

/-- Graded monoid `GradedMonoid.GMonoid` on `EndGradedPiece C`. -/
noncomputable instance instGMonoidEndGradedPiece : GradedMonoid.GMonoid (EndGradedPiece C) where
  one_mul := fun ⟨j, g⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C) (fun d : ℤ ↦ (𝟙_ C)⟦d⟧) (zero_add j)
      (endGradedMul_one_mul C j g)
  mul_one := fun ⟨i, f⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C) (fun d : ℤ ↦ (𝟙_ C)⟦d⟧) (add_zero i)
      (endGradedMul_mul_one C i f)
  mul_assoc := fun ⟨i, f⟩ ⟨j, g⟩ ⟨k, h⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C) (fun d : ℤ ↦ (𝟙_ C)⟦d⟧)
      (add_assoc i j k) (endGradedMul_assoc C i j k f g h)

/-- Graded unit `GradedMonoid.GOne` on `NatEndGradedPiece C`. -/
noncomputable instance instGOneNatEndGradedPiece : GradedMonoid.GOne (NatEndGradedPiece C) where
  one := (shiftFunctorZero C ℤ).inv.app (𝟙_ C)

/-- Graded multiplication `GradedMonoid.GMul` on `NatEndGradedPiece C`. -/
noncomputable instance instGMulNatEndGradedPiece : GradedMonoid.GMul (NatEndGradedPiece C) where
  mul {m n} f g :=
    f ≫ g⟦(m : ℤ)⟧' ≫
      (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ) (by push_cast; ring)).inv.app (𝟙_ C)

/-- Graded monoid `GradedMonoid.GMonoid` on `NatEndGradedPiece C`. -/
noncomputable instance instGMonoidNatEndGradedPiece :
    GradedMonoid.GMonoid (NatEndGradedPiece C) where
  one_mul := fun ⟨n, g⟩ ↦ by
    refine gradedMonoid_hom_ext (𝟙_ C) (fun k : ℕ ↦ (𝟙_ C)⟦(k : ℤ)⟧) (zero_add n) ?_
    change ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ g⟦(0 : ℤ)⟧' ≫
        (shiftFunctorAdd' C (n : ℤ) (0 : ℤ) ((0 + n : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [zero_add]) = g
    rw [Category.assoc, Category.assoc,
      shiftFunctorAdd'_inv_comp_eqToHom C _ (by simp : ((0 + n : ℕ) : ℤ) = (n : ℤ)),
      shiftFunctorAdd'_add_zero_inv_app, ← Category.assoc,
      ← NatTrans.naturality (shiftFunctorZero C ℤ).inv g, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]; rfl
  mul_one := fun ⟨m, f⟩ ↦ by
    refine gradedMonoid_hom_ext (𝟙_ C) (fun k : ℕ ↦ (𝟙_ C)⟦(k : ℤ)⟧) (add_zero m) ?_
    change (f ≫ ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' C (0 : ℤ) (m : ℤ) ((m + 0 : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [add_zero]) = f
    rw [Category.assoc, Category.assoc,
      shiftFunctorAdd'_inv_comp_eqToHom C _ (by simp : ((m + 0 : ℕ) : ℤ) = (m : ℤ)),
      shiftFunctorAdd'_zero_add_inv_app, ← Functor.map_comp, Iso.inv_hom_id_app]
    change f ≫ (shiftFunctor C (m : ℤ)).map (𝟙 (𝟙_ C)) = f
    rw [Functor.map_id, Category.comp_id]
  mul_assoc := fun ⟨m, f⟩ ⟨n, g⟩ ⟨p, h⟩ ↦ by
    refine gradedMonoid_hom_ext (𝟙_ C) (fun k : ℕ ↦ (𝟙_ C)⟦(k : ℤ)⟧) (add_assoc m n p) ?_
    change (((f ≫ g⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C)) ≫
        h⟦((m + n : ℕ) : ℤ)⟧' ≫
          (shiftFunctorAdd' C (p : ℤ) ((m + n : ℕ) : ℤ) (((m + n) + p : ℕ) : ℤ)
            (by push_cast; ring)).inv.app (𝟙_ C)) ≫
      eqToHom (by rw [add_assoc])) =
      f ≫ (g ≫ h⟦(n : ℤ)⟧' ≫
        (shiftFunctorAdd' C (p : ℤ) (n : ℤ) ((n + p : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C))⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' C ((n + p : ℕ) : ℤ) (m : ℤ) ((m + (n + p) : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C)
    have hnat := (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ)
      (by push_cast; ring)).inv.naturality h
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    simp only [Functor.map_comp, Category.assoc]
    rw [shiftFunctorAdd'_inv_comp_eqToHom C _ (by push_cast; ring :
      (((m + n) + p : ℕ) : ℤ) = ((m + (n + p) : ℕ) : ℤ))]
    have hswap : h⟦(n : ℤ)⟧'⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ)
          (by push_cast; ring)).inv.app ((𝟙_ C)⟦(p : ℤ)⟧) ≫
        (shiftFunctorAdd' C (p : ℤ) ((m + n : ℕ) : ℤ) ((m + (n + p) : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C) =
        (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C) ≫ h⟦((m + n : ℕ) : ℤ)⟧' ≫
          (shiftFunctorAdd' C (p : ℤ) ((m + n : ℕ) : ℤ) ((m + (n + p) : ℕ) : ℤ)
            (by push_cast; ring)).inv.app (𝟙_ C) := by
      rw [← Category.assoc _ (h⟦((m + n : ℕ) : ℤ)⟧'), ← hnat, Category.assoc]
    rw [← hswap]; congr 1; congr 1; congr 1
    exact (shiftFunctorAdd'_assoc_inv_app (C := C) (p : ℤ) (n : ℤ) (m : ℤ)
      ((n + p : ℕ) : ℤ) ((m + n : ℕ) : ℤ) ((m + (n + p) : ℕ) : ℤ)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (𝟙_ C)).symm

@[simp] lemma endGradedPiece_mul {i j : ℤ} (f : EndGradedPiece C i) (g : EndGradedPiece C j) :
    GradedMonoid.GMul.mul f g =
      f ≫ g⟦i⟧' ≫ (shiftFunctorAdd' C j i (i + j) (add_comm j i)).inv.app (𝟙_ C) := rfl

@[simp] lemma endGradedPiece_one :
    (GradedMonoid.GOne.one : EndGradedPiece C 0) = (shiftFunctorZero C ℤ).inv.app (𝟙_ C) := rfl

@[simp] lemma natEndGradedPiece_mul {m n : ℕ}
    (f : NatEndGradedPiece C m) (g : NatEndGradedPiece C n) :
    GradedMonoid.GMul.mul f g =
      f ≫ g⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' C (n : ℤ) (m : ℤ) ((m + n : ℕ) : ℤ)
          (by push_cast; ring)).inv.app (𝟙_ C) := rfl

@[simp] lemma natEndGradedPiece_one :
    (GradedMonoid.GOne.one : NatEndGradedPiece C 0) = (shiftFunctorZero C ℤ).inv.app (𝟙_ C) := rfl

end EndGradedDefs

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ] [Preadditive C]

/-- The `ℤ`-graded endomorphism ring `⨁ d : ℤ, EndGradedPiece C d` of `𝟙_ C`. -/
abbrev EndGradedRing : Type v := ⨁ d : ℤ, EndGradedPiece C d

/-- Definitional unfolding of `EndGradedRing C`. -/
lemma endGradedRing_def : EndGradedRing C = (⨁ d : ℤ, EndGradedPiece C d) := rfl

/-- The `ℕ`-graded endomorphism ring `⨁ n : ℕ, NatEndGradedPiece C n` of `𝟙_ C`. -/
abbrev NatEndGradedRing : Type v := ⨁ n : ℕ, NatEndGradedPiece C n

/-- Definitional unfolding of `NatEndGradedRing C`. -/
lemma natEndGradedRing_def : NatEndGradedRing C = (⨁ n : ℕ, NatEndGradedPiece C n) := rfl

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- `DirectSum.GRing` structure on `EndGradedPiece C` (yielding `Ring (EndGradedRing C)`). -/
noncomputable instance instGRingEndGradedPiece : DirectSum.GRing (EndGradedPiece C) where
  mul_zero _ := by simp only [endGradedPiece_mul, Functor.map_zero, Limits.zero_comp,
    Limits.comp_zero]
  zero_mul _ := by simp only [endGradedPiece_mul, Limits.zero_comp]
  mul_add _ _ _ := by simp only [endGradedPiece_mul, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]
  add_mul _ _ _ := by simp only [endGradedPiece_mul, Preadditive.add_comp]
  natCast n := n • ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- `DirectSum.GRing` structure on `NatEndGradedPiece C` (yielding `Ring (NatEndGradedRing C)`). -/
noncomputable instance instGRingNatEndGradedPiece : DirectSum.GRing (NatEndGradedPiece C) where
  mul_zero _ := by simp only [natEndGradedPiece_mul, Functor.map_zero, Limits.zero_comp,
    Limits.comp_zero]
  zero_mul _ := by simp only [natEndGradedPiece_mul, Limits.zero_comp]
  mul_add _ _ _ := by simp only [natEndGradedPiece_mul, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]
  add_mul _ _ _ := by simp only [natEndGradedPiece_mul, Preadditive.add_comp]
  natCast n := n • ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- Homogeneous ring inclusion `NatEndGradedRing C →+* EndGradedRing C` (`n ↦ (n : ℤ)`). -/
noncomputable def natEndGradedRingInclusion : NatEndGradedRing C →+* EndGradedRing C :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (EndGradedPiece C) (n : ℤ)).comp (AddMonoidHom.id _)) rfl
    (fun {m n} f g ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq <|
        gradedMonoid_hom_ext (𝟙_ C) (fun d : ℤ ↦ (𝟙_ C)⟦d⟧) (Nat.cast_add m n) (by
          simp only [natEndGradedPiece_mul, endGradedPiece_mul, Category.assoc]
          congr 2; exact shiftFunctorAdd'_inv_comp_eqToHom C _ (Nat.cast_add m n) (𝟙_ C)))

@[simp, grind =] lemma natEndGradedRingInclusion_of (n : ℕ) (f : NatEndGradedPiece C n) :
    natEndGradedRingInclusion C (DirectSum.of (NatEndGradedPiece C) n f) =
      DirectSum.of (EndGradedPiece C) (n : ℤ) f := by simp [natEndGradedRingInclusion]

@[simp, grind =] lemma natEndGradedRingInclusion_apply_natCast (x : NatEndGradedRing C) (n : ℕ) :
    (natEndGradedRingInclusion C x) (n : ℤ) = x n := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [natEndGradedRingInclusion_of, DirectSum.of_apply, DirectSum.of_apply]
    by_cases h : m = n
    · subst h; simp
    · have h' : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast h
      simp [h, h']
  | add x y ihx ihy => simp [ihx, ihy]

/-- `natEndGradedRingInclusion C : NatEndGradedRing C →+* EndGradedRing C` is injective. -/
theorem natEndGradedRingInclusion_injective :
    Function.Injective (natEndGradedRingInclusion C) := fun x y hxy ↦ by
  ext n
  have h := congrArg (fun z : EndGradedRing C ↦ z (n : ℤ)) hxy
  rwa [natEndGradedRingInclusion_apply_natCast, natEndGradedRingInclusion_apply_natCast] at h

end EndGradedRing

/-! ### 2. Braided Twisted Section Rings -/

section TwistedSectionRing

private lemma discrete_map_eqToHom {M : Type w} {C : Type u} [Category.{v} C]
    (τ : Discrete (Multiplicative M) ⥤ C) {a b : M} (h : a = b)
    (φ : (⟨Multiplicative.ofAdd a⟩ : Discrete (Multiplicative M)) ⟶ ⟨Multiplicative.ofAdd b⟩) :
    τ.map φ = eqToHom (congrArg (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) h) := by
  have h1 : φ = eqToHom (congrArg (fun k : M ↦
      (⟨Multiplicative.ofAdd k⟩ : Discrete (Multiplicative M))) h) := Subsingleton.elim _ _
  rw [h1, eqToHom_map]

section TwistedPieceBasic
variable {M : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Degree-`m` homogeneous piece `𝟙_ C ⟶ τ.obj ⟨Multiplicative.ofAdd m⟩` of the twisted section
ring attached to `τ : Discrete (Multiplicative M) ⥤ C`. -/
abbrev TwistedSectionPiece (τ : Discrete (Multiplicative M) ⥤ C) (m : M) : Type v :=
  𝟙_ C ⟶ τ.obj ⟨Multiplicative.ofAdd m⟩

/-- Definitional unfolding of `TwistedSectionPiece τ m`. -/
lemma twistedSectionPiece_def (τ : Discrete (Multiplicative M) ⥤ C) (m : M) :
    TwistedSectionPiece τ m = (𝟙_ C ⟶ τ.obj ⟨Multiplicative.ofAdd m⟩) := rfl

variable [Preadditive C]

/-- The `M`-graded twisted section ring `⨁ m : M, TwistedSectionPiece τ m`. -/
abbrev TwistedSectionRing (τ : Discrete (Multiplicative M) ⥤ C) :
    Type (max v w) :=
  ⨁ m : M, TwistedSectionPiece τ m

/-- Definitional unfolding of `TwistedSectionRing τ`. -/
lemma twistedSectionRing_def (τ : Discrete (Multiplicative M) ⥤ C) :
    TwistedSectionRing τ = (⨁ m : M, TwistedSectionPiece τ m) := rfl

end TwistedPieceBasic

section TwistedMonoid
variable {M : Type w} [AddCommMonoid M] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxMonoidal]

private lemma twistedMul_one_mul (m : M) (g : TwistedSectionPiece τ m) :
    ((λ_ (𝟙_ C)).inv ≫ (Functor.LaxMonoidal.ε τ ⊗ₘ g) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd 0⟩ ⟨Multiplicative.ofAdd m⟩) ≫
      eqToHom (congrArg (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (zero_add m)) = g := by
  let a : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m⟩
  rw [← discrete_map_eqToHom τ (zero_add m) (λ_ a).hom, tensorHom_def', Category.assoc,
    Category.assoc, Category.assoc, ← Category.assoc (λ_ (𝟙_ C)).inv, ← leftUnitor_inv_naturality,
    Category.assoc]
  change g ≫ (λ_ (τ.obj a)).inv ≫ Functor.LaxMonoidal.ε τ ▷ τ.obj a ≫
      Functor.LaxMonoidal.μ τ (𝟙_ _) a ≫ τ.map (λ_ a).hom = g
  rw [← Functor.LaxMonoidal.left_unitality τ a, Iso.inv_hom_id, Category.comp_id]

private lemma twistedMul_mul_one (m : M) (f : TwistedSectionPiece τ m) :
    ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ Functor.LaxMonoidal.ε τ) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m⟩ ⟨Multiplicative.ofAdd 0⟩) ≫
      eqToHom (congrArg (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (add_zero m)) = f := by
  let a : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m⟩
  rw [← discrete_map_eqToHom τ (add_zero m) (ρ_ a).hom, tensorHom_def, unitors_inv_equal,
    Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (ρ_ (𝟙_ C)).inv,
    ← rightUnitor_inv_naturality, Category.assoc]
  change f ≫ (ρ_ (τ.obj a)).inv ≫ τ.obj a ◁ Functor.LaxMonoidal.ε τ ≫
      Functor.LaxMonoidal.μ τ a (𝟙_ _) ≫ τ.map (ρ_ a).hom = f
  rw [← Functor.LaxMonoidal.right_unitality τ a, Iso.inv_hom_id, Category.comp_id]

private lemma twistedMul_assoc (m₁ m₂ m₃ : M) (f : TwistedSectionPiece τ m₁)
    (g : TwistedSectionPiece τ m₂) (h : TwistedSectionPiece τ m₃) :
    ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩) ⊗ₘ h) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd (m₁ + m₂)⟩ ⟨Multiplicative.ofAdd m₃⟩) ≫
      eqToHom (congrArg (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (add_assoc m₁ m₂ m₃)) =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m₂⟩ ⟨Multiplicative.ofAdd m₃⟩)) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd (m₂ + m₃)⟩ := by
  let a₁ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₁⟩
  let a₂ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₂⟩
  let a₃ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₃⟩
  rw [← discrete_map_eqToHom τ (add_assoc m₁ m₂ m₃) (α_ a₁ a₂ a₃).hom]
  have h1 : (((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ Functor.LaxMonoidal.μ τ a₁ a₂) ⊗ₘ h) =
      ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (Functor.LaxMonoidal.μ τ a₁ a₂ ▷ τ.obj a₃) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have h2 : (f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) ≫ Functor.LaxMonoidal.μ τ a₂ a₃)) =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (τ.obj a₁ ◁ Functor.LaxMonoidal.μ τ a₂ a₃) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  change ((λ_ (𝟙_ C)).inv ≫ _ ≫ Functor.LaxMonoidal.μ τ (a₁ ⊗ a₂) a₃) ≫ τ.map (α_ a₁ a₂ a₃).hom =
    (λ_ (𝟙_ C)).inv ≫ _ ≫ Functor.LaxMonoidal.μ τ a₁ (a₂ ⊗ a₃)
  rw [h1, h2]; simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity τ a₁ a₂ a₃, associator_naturality_assoc,
    ← Category.assoc ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C), ← Category.assoc (λ_ (𝟙_ C)).inv,
    unit_coherence_inv, Category.assoc]

/-- Graded unit `GradedMonoid.GOne` on `TwistedSectionPiece τ`. -/
noncomputable instance instGOneTwistedSectionPiece : GradedMonoid.GOne (TwistedSectionPiece τ) where
  one := Functor.LaxMonoidal.ε τ

/-- Graded multiplication `GradedMonoid.GMul` on `TwistedSectionPiece τ`. -/
noncomputable instance instGMulTwistedSectionPiece : GradedMonoid.GMul (TwistedSectionPiece τ) where
  mul {m₁ m₂} f g :=
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫
      Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩

/-- Graded monoid `GradedMonoid.GMonoid` on `TwistedSectionPiece τ`. -/
noncomputable instance instGMonoidTwistedSectionPiece :
    GradedMonoid.GMonoid (TwistedSectionPiece τ) where
  one_mul := fun ⟨m, g⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C)
      (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (zero_add m) (twistedMul_one_mul τ m g)
  mul_one := fun ⟨m, f⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C)
      (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (add_zero m) (twistedMul_mul_one τ m f)
  mul_assoc := fun ⟨m₁, f⟩ ⟨m₂, g⟩ ⟨m₃, h⟩ ↦ by
    exact gradedMonoid_hom_ext (𝟙_ C)
      (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (add_assoc m₁ m₂ m₃)
      (twistedMul_assoc τ m₁ m₂ m₃ f g h)

@[simp] lemma twistedSectionPiece_mul {m₁ m₂ : M}
    (f : TwistedSectionPiece τ m₁) (g : TwistedSectionPiece τ m₂) :
    GradedMonoid.GMul.mul f g =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫
        Functor.LaxMonoidal.μ τ ⟨Multiplicative.ofAdd m₁⟩ ⟨Multiplicative.ofAdd m₂⟩ := rfl

@[simp] lemma twistedSectionPiece_one :
    (GradedMonoid.GOne.one : TwistedSectionPiece τ 0) = Functor.LaxMonoidal.ε τ := rfl

end TwistedMonoid

variable {M : Type w} [AddCommMonoid M] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- `DirectSum.GRing` structure on `TwistedSectionPiece τ`. -/
noncomputable instance instGRingTwistedSectionPiece (τ : Discrete (Multiplicative M) ⥤ C)
    [τ.LaxMonoidal] : DirectSum.GRing (TwistedSectionPiece τ) where
  mul_zero _ := by rw [twistedSectionPiece_mul, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero,
    Limits.comp_zero, Limits.zero_comp, Limits.comp_zero]
  zero_mul _ := by rw [twistedSectionPiece_mul, tensorHom_def,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]
  mul_add _ _ _ := by simp only [twistedSectionPiece_mul, tensorHom_def,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp]
  add_mul _ _ _ := by simp only [twistedSectionPiece_mul, tensorHom_def,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
  natCast n := n • Functor.LaxMonoidal.ε τ
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • Functor.LaxMonoidal.ε τ
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- When `C` is braided and `τ` is lax braided, `TwistedSectionPiece τ` is a graded commutative
ring `DirectSum.GCommRing` (yielding `CommRing (TwistedSectionRing τ)`). -/
noncomputable instance instGCommRingTwistedSectionPiece [BraidedCategory C]
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxBraided] :
    DirectSum.GCommRing (TwistedSectionPiece τ) where
  mul_comm := fun ⟨m₁, f⟩ ⟨m₂, g⟩ ↦ gradedMonoid_hom_ext (𝟙_ C)
    (fun k : M ↦ τ.obj ⟨Multiplicative.ofAdd k⟩) (add_comm m₁ m₂) (by
      let a₁ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₁⟩
      let a₂ : Discrete (Multiplicative M) := ⟨Multiplicative.ofAdd m₂⟩
      change ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ Functor.LaxMonoidal.μ τ a₁ a₂) ≫ _ =
        (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ f) ≫ Functor.LaxMonoidal.μ τ a₂ a₁
      rw [← discrete_map_eqToHom τ (add_comm m₁ m₂) (β_ a₁ a₂).hom, Category.assoc, Category.assoc,
        Functor.LaxBraided.braided (F := τ) a₁ a₂, braiding_naturality_assoc]
      have hunit : (λ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv := by
        rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]
      rw [← Category.assoc, hunit])

namespace TwistedSectionRing
variable [DecidableEq M]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [MonoidalCategory E] [MonoidalPreadditive E]

/-- Covariant graded ring homomorphism `TwistedSectionRing τ →+* TwistedSectionRing (τ ⋙ F)`
induced by an additive lax monoidal functor `F : C ⥤ D`. -/
noncomputable def map (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxMonoidal]
    (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] :
    TwistedSectionRing τ →+* TwistedSectionRing (τ ⋙ F) :=
  DirectSum.toSemiring
    (fun m ↦
      { toFun := fun f ↦
          DirectSum.of (TwistedSectionPiece (τ ⋙ F)) m (Functor.LaxMonoidal.ε F ≫ F.map f)
        map_zero' := by rw [Functor.map_zero, Limits.comp_zero, map_zero]
        map_add' := fun f g ↦ by rw [Functor.map_add, Preadditive.comp_add, map_add] })
    (by
      change DirectSum.of (TwistedSectionPiece (τ ⋙ F)) 0
        (Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε τ)) = 1
      rw [DirectSum.one_def, twistedSectionPiece_one, ← Functor.LaxMonoidal.comp_ε])
    (fun {m₁ m₂} f g ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.of_mul_of]; congr 1
      rw [twistedSectionPiece_mul, twistedSectionPiece_mul, ← tensorHom_comp_tensorHom,
        Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc]
      have hlu : (λ_ (𝟙_ D)).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) =
          Functor.LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
        rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
          ← cancel_mono (F.map (λ_ (𝟙_ C)).hom), Category.assoc, Category.assoc, Category.assoc,
          Category.assoc (Functor.LaxMonoidal.ε F) (F.map (λ_ (𝟙_ C)).inv),
          ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id,
          ← Functor.LaxMonoidal.left_unitality F (𝟙_ C), Iso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F),
        ← Category.assoc (λ_ (𝟙_ D)).inv, hlu, Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp])

@[simp, grind =] lemma map_of (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxMonoidal]
    (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] (m : M) (f : TwistedSectionPiece τ m) :
    map τ F (DirectSum.of (TwistedSectionPiece τ) m f) =
      DirectSum.of (TwistedSectionPiece (τ ⋙ F)) m (Functor.LaxMonoidal.ε F ≫ F.map f) := by
  simp [map]

/-- Functoriality on the identity functor. -/
@[simp] theorem map_id (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxMonoidal]
    (x : TwistedSectionRing τ) : map τ (𝟭 C) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of m f => simp; rfl
  | add x y ihx ihy => rw [map_add, ihx, ihy]

/-- Functoriality on composition of additive lax monoidal functors. -/
theorem map_comp (τ : Discrete (Multiplicative M) ⥤ C) [τ.LaxMonoidal]
    (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] (G : D ⥤ E) [G.Additive] [G.LaxMonoidal]
    (x : TwistedSectionRing τ) :
    map τ (F ⋙ G) x = map (τ ⋙ F) G (map τ F x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f => simp [Functor.LaxMonoidal.comp_ε, Category.assoc]; rfl
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

end TwistedSectionRing
end TwistedSectionRing

/-! ### 3. Graded Endomorphism Rings of `PeriodicVectorCat K` -/

namespace PeriodicVectorCat
variable (K : Type) [Field K]

/-- Ring isomorphism identifying `End (𝟙_ (PeriodicVectorCat K))` with `K` via evaluation at `1`. -/
noncomputable def unitEndEquiv : End (𝟙_ (PeriodicVectorCat K)) ≃+* K where
  toFun f := ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map f.asHom).hom (1 : K)
  invFun c := End.of (FGModuleCat.ofHom (LinearMap.mulLeft K c))
  left_inv f := by
    apply (End.homEquiv (X := 𝟙_ (PeriodicVectorCat K))).injective
    refine FGModuleCat.hom_ext (LinearMap.ext fun (x : K) ↦ ?_)
    let φ : K →ₗ[K] K := ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map f.asHom).hom
    change φ 1 * x = φ x
    simpa [smul_eq_mul, mul_comm] using (LinearMap.map_smul φ x (1 : K)).symm
  right_inv c := by change (LinearMap.mulLeft K c) 1 = c; simp
  map_mul' f g := by
    let φ : K →ₗ[K] K := ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map f.asHom).hom
    let ψ : K →ₗ[K] K := ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map g.asHom).hom
    change φ (ψ 1) = φ 1 * ψ 1; simp
  map_add' _ _ := rfl

@[grind =] lemma unitEndEquiv_apply (f : End (𝟙_ (PeriodicVectorCat K))) :
    unitEndEquiv K f =
      ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map f.asHom).hom (1 : K) := rfl

@[simp, grind =] lemma unitEndEquiv_symm_apply (c : K) :
    (unitEndEquiv K).symm c = End.of (FGModuleCat.ofHom (LinearMap.mulLeft K c)) := rfl

lemma unitEndEquiv_of_id :
    unitEndEquiv K (End.of (𝟙 (𝟙_ (PeriodicVectorCat K)))) = 1 := (unitEndEquiv K).map_one

private lemma unitEnd_comp_eq (f g : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) :
    unitEndEquiv K (End.of (f ≫ g)) =
      unitEndEquiv K (End.of f) * unitEndEquiv K (End.of g) := by
  have h := (unitEndEquiv K).map_mul (End.of g) (End.of f); rw [mul_comm] at h; exact h

private lemma unitEnd_comp_comm (f g : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) :
    f ≫ g = g ≫ f :=
  congrArg End.asHom
    ((unitEndEquiv K).injective (by rw [unitEnd_comp_eq, unitEnd_comp_eq, mul_comm]))

private lemma shiftFunctorAdd'_inv_app_periodic (a b c : ℤ) (h : a + b = c)
    (X : PeriodicVectorCat K) :
    (shiftFunctorAdd' (PeriodicVectorCat K) a b c h).inv.app X = 𝟙 X := by
  subst h; rw [shiftFunctorAdd'_eq_shiftFunctorAdd]; rfl

private lemma endPiece_mul_eq {i j : ℤ}
    (f : EndGradedPiece (PeriodicVectorCat K) i) (g : EndGradedPiece (PeriodicVectorCat K) j) :
    (GradedMonoid.GMul.mul f g : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) =
      (f : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) ≫ g := by
  rw [endGradedPiece_mul, shift_map, shiftFunctorAdd'_inv_app_periodic]
  exact congrArg (f ≫ ·) (Category.comp_id g)

private lemma natEndPiece_mul_eq {m n : ℕ}
    (f : NatEndGradedPiece (PeriodicVectorCat K) m)
    (g : NatEndGradedPiece (PeriodicVectorCat K) n) :
    (GradedMonoid.GMul.mul f g : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) =
      (f : 𝟙_ (PeriodicVectorCat K) ⟶ 𝟙_ (PeriodicVectorCat K)) ≫ g := by
  rw [natEndGradedPiece_mul, shift_map, shiftFunctorAdd'_inv_app_periodic]
  exact congrArg (f ≫ ·) (Category.comp_id g)

/-- Graded commutativity of `EndGradedPiece (PeriodicVectorCat K)`. -/
noncomputable instance instGCommRingEndGradedPiece :
    DirectSum.GCommRing (EndGradedPiece (PeriodicVectorCat K)) where
  mul_comm := fun ⟨i, f⟩ ⟨j, g⟩ ↦ Sigma.ext (add_comm i j) (heq_of_eq <| by
    change (GradedMonoid.GMul.mul f g : 𝟙_ _ ⟶ 𝟙_ _) = GradedMonoid.GMul.mul g f
    rw [endPiece_mul_eq, endPiece_mul_eq]; exact unitEnd_comp_comm K f g)

/-- Graded commutativity of `NatEndGradedPiece (PeriodicVectorCat K)`. -/
noncomputable instance instGCommRingNatEndGradedPiece :
    DirectSum.GCommRing (NatEndGradedPiece (PeriodicVectorCat K)) where
  mul_comm := fun ⟨m, f⟩ ⟨n, g⟩ ↦ Sigma.ext (add_comm m n) (heq_of_eq <| by
    change (GradedMonoid.GMul.mul f g : 𝟙_ _ ⟶ 𝟙_ _) = GradedMonoid.GMul.mul g f
    rw [natEndPiece_mul_eq, natEndPiece_mul_eq]; exact unitEnd_comp_comm K f g)

private lemma natEnd_of_pow_one (n : ℕ) :
    (DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) 1 (𝟙 (𝟙_ (PeriodicVectorCat K)))) ^ n =
      DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) n (𝟙 (𝟙_ (PeriodicVectorCat K))) := by
  induction n with
  | zero => rw [pow_zero, DirectSum.one_def, natEndGradedPiece_one]; rfl
  | succ k ih =>
    rw [pow_succ, ih, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq <| Sigma.ext rfl (heq_of_eq <| by
      rw [natEndPiece_mul_eq]; exact Category.comp_id _)

/-- Graded ring isomorphism `NatEndGradedRing (PeriodicVectorCat K) ≃+* Polynomial K`. -/
noncomputable def natEndGradedRingEquivPolynomial :
    NatEndGradedRing (PeriodicVectorCat K) ≃+* K[X] :=
  let toPoly : NatEndGradedRing (PeriodicVectorCat K) →+* K[X] :=
    DirectSum.toSemiring
      (fun n ↦
        { toFun := fun f ↦ Polynomial.monomial n (unitEndEquiv K (End.of f))
          map_zero' := by
            have hz : unitEndEquiv K (End.of (0 : 𝟙_ (PeriodicVectorCat K) ⟶ _)) = 0 := map_zero _
            simp [hz]
          map_add' := fun f g ↦ by
            have ha : unitEndEquiv K (End.of (f + g)) =
                unitEndEquiv K (End.of f) + unitEndEquiv K (End.of g) :=
              map_add (unitEndEquiv K) (End.of f) (End.of g)
            rw [ha, map_add] })
      (by change Polynomial.monomial 0 (unitEndEquiv K (End.of (𝟙 _))) = 1
          rw [unitEndEquiv_of_id, Polynomial.monomial_zero_left, map_one])
      (fun {m n} f g ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.monomial_mul_monomial]
        congr 1; rw [natEndPiece_mul_eq]; exact unitEnd_comp_eq K f g)
  let baseHom : K →+* NatEndGradedRing (PeriodicVectorCat K) :=
    { toFun := fun c ↦ DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) 0
        ((unitEndEquiv K).symm c).asHom
      map_one' := by rw [map_one, DirectSum.one_def, natEndGradedPiece_one]; rfl
      map_mul' := fun a b ↦ by
        rw [DirectSum.of_mul_of]; congr 1
        rw [natEndPiece_mul_eq, unitEnd_comp_comm, ← End.mul_asHom, ← map_mul, mul_comm]
      map_zero' := by rw [map_zero]; exact map_zero _
      map_add' := fun a b ↦ by rw [map_add]; exact map_add _ _ _ }
  let fromPoly : K[X] →+* NatEndGradedRing (PeriodicVectorCat K) :=
    Polynomial.eval₂RingHom baseHom
      (DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) 1 (𝟙 (𝟙_ (PeriodicVectorCat K))))
  RingEquiv.ofRingHom toPoly fromPoly
    (by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, fromPoly, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, baseHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPoly,
          DirectSum.toSemiring_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change Polynomial.monomial 0 (unitEndEquiv K ((unitEndEquiv K).symm c)) = Polynomial.C c
        rw [RingEquiv.apply_symm_apply, Polynomial.monomial_zero_left]
      · simp only [RingHom.comp_apply, RingHom.id_apply, fromPoly, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, toPoly, DirectSum.toSemiring_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [unitEndEquiv_of_id, Polynomial.monomial_one_one_eq_X])
    (by
      apply DirectSum.ringHom_ext; intro n f
      simp only [RingHom.comp_apply, RingHom.id_apply, toPoly, DirectSum.toSemiring_of,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, fromPoly, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial, baseHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        natEnd_of_pow_one, DirectSum.of_mul_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (zero_add n) (heq_of_eq ?_))
      change GradedMonoid.GMul.mul (A := NatEndGradedPiece (PeriodicVectorCat K))
        ((unitEndEquiv K).symm (unitEndEquiv K (End.of f))).asHom
        (𝟙 (𝟙_ (PeriodicVectorCat K))) = f
      rw [natEndPiece_mul_eq]
      exact (Category.comp_id _).trans (congrArg End.asHom (RingEquiv.symm_apply_apply _ _)))

@[simp, grind =] lemma natEndGradedRingEquivPolynomial_of (n : ℕ)
    (f : NatEndGradedPiece (PeriodicVectorCat K) n) :
    natEndGradedRingEquivPolynomial K
        (DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) n f) =
      Polynomial.monomial n (unitEndEquiv K (End.of f)) := by simp [natEndGradedRingEquivPolynomial]

@[simp, grind =] lemma natEndGradedRingEquivPolynomial_symm_monomial (n : ℕ) (c : K) :
    (natEndGradedRingEquivPolynomial K).symm (Polynomial.monomial n c) =
      DirectSum.of (NatEndGradedPiece (PeriodicVectorCat K)) n ((unitEndEquiv K).symm c).asHom := by
  apply (natEndGradedRingEquivPolynomial K).injective
  rw [RingEquiv.apply_symm_apply, natEndGradedRingEquivPolynomial_of]
  change Polynomial.monomial n c = Polynomial.monomial n (unitEndEquiv K ((unitEndEquiv K).symm c))
  rw [RingEquiv.apply_symm_apply]

/-- Graded ring isomorphism `EndGradedRing (PeriodicVectorCat K) ≃+* LaurentPolynomial K`. -/
noncomputable def endGradedRingEquivLaurentPolynomial :
    EndGradedRing (PeriodicVectorCat K) ≃+* LaurentPolynomial K :=
  let toLaurent : EndGradedRing (PeriodicVectorCat K) →+* LaurentPolynomial K :=
    DirectSum.toSemiring
      (fun d ↦
        { toFun := fun f ↦ LaurentPolynomial.C (unitEndEquiv K (End.of f)) * LaurentPolynomial.T d
          map_zero' := by
            have hz : unitEndEquiv K (End.of (0 : 𝟙_ (PeriodicVectorCat K) ⟶ _)) = 0 := map_zero _
            simp [hz]
          map_add' := fun f g ↦ by
            have ha : unitEndEquiv K (End.of (f + g)) =
                unitEndEquiv K (End.of f) + unitEndEquiv K (End.of g) :=
              map_add (unitEndEquiv K) (End.of f) (End.of g)
            rw [ha, map_add, add_mul] })
      (by change LaurentPolynomial.C (unitEndEquiv K (End.of (𝟙 _))) * LaurentPolynomial.T 0 = 1
          rw [unitEndEquiv_of_id, map_one, LaurentPolynomial.T_zero, mul_one])
      (fun {i j} f g ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [endPiece_mul_eq, unitEnd_comp_eq, map_mul, LaurentPolynomial.T_add]; ring)
  let baseHom : K →+* EndGradedRing (PeriodicVectorCat K) :=
    { toFun := fun c ↦ DirectSum.of (EndGradedPiece (PeriodicVectorCat K)) 0
        ((unitEndEquiv K).symm c).asHom
      map_one' := by rw [map_one, DirectSum.one_def, endGradedPiece_one]; rfl
      map_mul' := fun a b ↦ by
        rw [DirectSum.of_mul_of]; congr 1
        rw [endPiece_mul_eq, unitEnd_comp_comm, ← End.mul_asHom, ← map_mul, mul_comm]
      map_zero' := by rw [map_zero]; exact map_zero _
      map_add' := fun a b ↦ by rw [map_add]; exact map_add _ _ _ }
  let degHom : Multiplicative ℤ →* EndGradedRing (PeriodicVectorCat K) :=
    { toFun := fun d ↦ DirectSum.of (EndGradedPiece (PeriodicVectorCat K)) (Multiplicative.toAdd d)
        (𝟙 (𝟙_ (PeriodicVectorCat K)))
      map_one' := by rw [toAdd_one, DirectSum.one_def, endGradedPiece_one]; rfl
      map_mul' := fun d₁ d₂ ↦ by
        rw [toAdd_mul, DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext rfl (heq_of_eq ?_))
        change (𝟙 (𝟙_ (PeriodicVectorCat K)) : 𝟙_ _ ⟶ 𝟙_ _) =
          GradedMonoid.GMul.mul (A := EndGradedPiece (PeriodicVectorCat K))
            (i := Multiplicative.toAdd d₁) (j := Multiplicative.toAdd d₂)
            (𝟙 (𝟙_ (PeriodicVectorCat K))) (𝟙 (𝟙_ (PeriodicVectorCat K)))
        rw [endPiece_mul_eq]; exact (Category.comp_id _).symm }
  let fromLaurent : LaurentPolynomial K →+* EndGradedRing (PeriodicVectorCat K) :=
    AddMonoidAlgebra.liftNCRingHom baseHom degHom (fun _ _ ↦ Commute.all _ _)
  RingEquiv.ofRingHom toLaurent fromLaurent
    (by
      apply AddMonoidAlgebra.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, fromLaurent,
          AddMonoidAlgebra.liftNCRingHom_single]
        change toLaurent (baseHom c * degHom 1) = AddMonoidAlgebra.single 0 c
        rw [map_one, mul_one]
        simp only [baseHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toLaurent,
          DirectSum.toSemiring_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          LaurentPolynomial.T_zero, mul_one]
        change LaurentPolynomial.C (unitEndEquiv K ((unitEndEquiv K).symm c)) =
          AddMonoidAlgebra.single 0 c
        rw [RingEquiv.apply_symm_apply]; rfl
      · intro d
        simp only [RingHom.comp_apply, RingHom.id_apply, fromLaurent,
          AddMonoidAlgebra.liftNCRingHom_single]
        change toLaurent (baseHom 1 * degHom (Multiplicative.ofAdd d)) =
          AddMonoidAlgebra.single d 1
        rw [map_one, one_mul]
        simp only [degHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toLaurent,
          DirectSum.toSemiring_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          unitEndEquiv_of_id, map_one, one_mul]; rfl)
    (by
      apply DirectSum.ringHom_ext; intro d f
      simp only [RingHom.comp_apply, RingHom.id_apply, toLaurent, DirectSum.toSemiring_of,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← LaurentPolynomial.single_eq_C_mul_T, fromLaurent,
        AddMonoidAlgebra.liftNCRingHom_single, baseHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, degHom, toAdd_ofAdd, DirectSum.of_mul_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (zero_add d) (heq_of_eq ?_))
      change GradedMonoid.GMul.mul (A := EndGradedPiece (PeriodicVectorCat K))
        ((unitEndEquiv K).symm (unitEndEquiv K (End.of f))).asHom
        (𝟙 (𝟙_ (PeriodicVectorCat K))) = f
      rw [endPiece_mul_eq]
      exact (Category.comp_id _).trans (congrArg End.asHom (RingEquiv.symm_apply_apply _ _)))

@[simp, grind =] lemma endGradedRingEquivLaurentPolynomial_of (d : ℤ)
    (f : EndGradedPiece (PeriodicVectorCat K) d) :
    endGradedRingEquivLaurentPolynomial K
        (DirectSum.of (EndGradedPiece (PeriodicVectorCat K)) d f) =
      LaurentPolynomial.C (unitEndEquiv K (End.of f)) * LaurentPolynomial.T d := by
  simp [endGradedRingEquivLaurentPolynomial]

@[simp, grind =] lemma endGradedRingEquivLaurentPolynomial_symm_C_mul_T (d : ℤ) (c : K) :
    (endGradedRingEquivLaurentPolynomial K).symm (LaurentPolynomial.C c * LaurentPolynomial.T d) =
      DirectSum.of (EndGradedPiece (PeriodicVectorCat K)) d ((unitEndEquiv K).symm c).asHom := by
  apply (endGradedRingEquivLaurentPolynomial K).injective
  rw [RingEquiv.apply_symm_apply, endGradedRingEquivLaurentPolynomial_of]
  change LaurentPolynomial.C c * LaurentPolynomial.T d =
    LaurentPolynomial.C (unitEndEquiv K ((unitEndEquiv K).symm c)) * LaurentPolynomial.T d
  rw [RingEquiv.apply_symm_apply]

end PeriodicVectorCat

/-! ### 4. Mapping Cones and Balmer Cone Open/Support Loci -/

section ConeBasics
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Chosen mapping cone `coneObj f` completing `f : X ⟶ Y` to a distinguished triangle. -/
noncomputable def coneObj {X Y : C} (f : X ⟶ Y) : C := (distinguished_cocone_triangle f).choose

/-- Canonical inclusion `Y ⟶ coneObj f`. -/
noncomputable def coneIn {X Y : C} (f : X ⟶ Y) : Y ⟶ coneObj f :=
  (distinguished_cocone_triangle f).choose_spec.choose

/-- Canonical connecting morphism `coneObj f ⟶ X⟦1⟧`. -/
noncomputable def coneOut {X Y : C} (f : X ⟶ Y) : coneObj f ⟶ X⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose

/-- Chosen distinguished triangle `X —f→ Y —coneIn f→ coneObj f —coneOut f→ X⟦1⟧`. -/
noncomputable def coneTriangle {X Y : C} (f : X ⟶ Y) : Triangle C :=
  Triangle.mk f (coneIn f) (coneOut f)

/-- `coneTriangle f` is distinguished in `C`. -/
lemma coneDistTriang {X Y : C} (f : X ⟶ Y) : coneTriangle f ∈ distTriang C :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose_spec

@[simp] lemma coneTriangle_obj₁ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).obj₁ = X := rfl

@[simp] lemma coneTriangle_obj₂ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).obj₂ = Y := rfl

@[simp] lemma coneTriangle_obj₃ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).obj₃ = coneObj f := rfl

@[simp] lemma coneTriangle_mor₁ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).mor₁ = f := rfl

@[simp] lemma coneTriangle_mor₂ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).mor₂ = coneIn f := rfl

@[simp] lemma coneTriangle_mor₃ {X Y : C} (f : X ⟶ Y) : (coneTriangle f).mor₃ = coneOut f := rfl

/-- Any distinguished triangle with first morphism isomorphic to `f` satisfies
`T.obj₃ ≅ coneObj f`. -/
theorem coneObj_iso_of_arrow_iso {X Y : C} (f : X ⟶ Y) (T : Triangle C) (hT : T ∈ distTriang C)
    (e₁ : T.obj₁ ≅ X) (e₂ : T.obj₂ ≅ Y) (comm : T.mor₁ ≫ e₂.hom = e₁.hom ≫ f) :
    Nonempty (T.obj₃ ≅ coneObj f) :=
  ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T (coneTriangle f) hT (coneDistTriang f) e₁ e₂ comm)⟩

/-- Any distinguished triangle `X —f→ Y —g→ Z —h→ X⟦1⟧` on `f` satisfies `Z ≅ coneObj f`. -/
theorem coneObj_iso_of_distTriang {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) : Nonempty (Z ≅ coneObj f) :=
  coneObj_iso_of_arrow_iso f (Triangle.mk f g h) hT (Iso.refl X) (Iso.refl Y) (by simp)

/-- Negating a morphism preserves its mapping cone up to isomorphism. -/
theorem coneObj_neg_iso {X Y : C} (f : X ⟶ Y) : Nonempty (coneObj (-f) ≅ coneObj f) :=
  coneObj_iso_of_arrow_iso f (coneTriangle (-f)) (coneDistTriang (-f))
    { hom := -𝟙 X, inv := -𝟙 X, hom_inv_id := by simp, inv_hom_id := by simp }
    (Iso.refl Y) (by simp)

/-- The cone of an isomorphism is a zero object. -/
theorem isZero_coneObj_of_isIso {X Y : C} (f : X ⟶ Y) [hf : IsIso f] : IsZero (coneObj f) :=
  (coneTriangle f).isZero₃_of_isIso₁ (coneDistTriang f) hf

/-- The cone of `0 : X ⟶ Y` is isomorphic to `Y ⊞ X⟦(1 : ℤ)⟧`. -/
theorem coneObj_zero_iso (X Y : C) [HasBinaryBiproduct Y (X⟦(1 : ℤ)⟧)] :
    Nonempty (coneObj (0 : X ⟶ Y) ≅ Y ⊞ X⟦(1 : ℤ)⟧) := by
  have hmor₃ : (coneTriangle (0 : X ⟶ Y)).rotate.mor₃ = 0 := by
    change -(0 : X ⟶ Y)⟦(1 : ℤ)⟧' = 0; rw [Functor.map_zero, neg_zero]
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _
    (rot_of_distTriang _ (coneDistTriang (0 : X ⟶ Y))) hmor₃
  exact ⟨e⟩

end ConeBasics

section BalmerConeLoci
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The **Balmer cone support** $\mathrm{supp}(\mathrm{cone}(f))$ of `f : X ⟶ Y`. -/
noncomputable def balmerSupportCone {X Y : C} (f : X ⟶ Y) : Set (BalmerSpectrum C) :=
  balmerSupport (coneObj f)

/-- Definitional unfolding of `balmerSupportCone f`. -/
lemma balmerSupportCone_def {X Y : C} (f : X ⟶ Y) :
    balmerSupportCone f = balmerSupport (coneObj f) := rfl

@[simp, grind =] lemma mem_balmerSupportCone_iff {X Y : C} (P : BalmerSpectrum C) (f : X ⟶ Y) :
    P ∈ balmerSupportCone f ↔ ¬ P.carrier (coneObj f) := Iff.rfl

/-- The **Balmer cone open locus** $U(\mathrm{cone}(f))$ of `f : X ⟶ Y`. -/
noncomputable def balmerOpenCone {X Y : C} (f : X ⟶ Y) : Set (BalmerSpectrum C) :=
  balmerOpen (coneObj f)

/-- Definitional unfolding of `balmerOpenCone f`. -/
lemma balmerOpenCone_def {X Y : C} (f : X ⟶ Y) :
    balmerOpenCone f = balmerOpen (coneObj f) := rfl

@[simp, grind =] lemma mem_balmerOpenCone_iff {X Y : C} (P : BalmerSpectrum C) (f : X ⟶ Y) :
    P ∈ balmerOpenCone f ↔ P.carrier (coneObj f) := Iff.rfl

lemma balmerOpenCone_eq_compl_balmerSupportCone {X Y : C} (f : X ⟶ Y) :
    balmerOpenCone f = (balmerSupportCone f)ᶜ := balmerOpen_eq_compl_balmerSupport (coneObj f)

lemma balmerSupportCone_eq_compl_balmerOpenCone {X Y : C} (f : X ⟶ Y) :
    balmerSupportCone f = (balmerOpenCone f)ᶜ := balmerSupport_eq_compl_balmerOpen (coneObj f)

/-- Every `balmerOpenCone f` is open in `BalmerSpectrum C`. -/
theorem isOpen_balmerOpenCone {X Y : C} (f : X ⟶ Y) : IsOpen (balmerOpenCone f) :=
  isOpen_balmerOpen (coneObj f)

/-- Every `balmerSupportCone f` is closed in `BalmerSpectrum C`. -/
theorem isClosed_balmerSupportCone {X Y : C} (f : X ⟶ Y) : IsClosed (balmerSupportCone f) :=
  isClosed_balmerSupport (coneObj f)

/-- Any distinguished triangle on `f` computes `balmerOpenCone f` as `balmerOpen Z`. -/
theorem balmerOpenCone_eq_balmerOpen_of_distTriang {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    balmerOpenCone f = balmerOpen Z := by
  obtain ⟨e⟩ := coneObj_iso_of_distTriang hT; exact balmerOpen_iso e.symm

/-- Arrow-isomorphic morphisms have equal `balmerOpenCone` sets. -/
theorem balmerOpenCone_of_arrow_iso {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e₁ : X ≅ X') (e₂ : Y ≅ Y') (comm : f ≫ e₂.hom = e₁.hom ≫ f') :
    balmerOpenCone f = balmerOpenCone f' := by
  obtain ⟨e⟩ := coneObj_iso_of_arrow_iso f' (coneTriangle f) (coneDistTriang f) e₁ e₂ comm
  exact balmerOpen_iso e

@[simp, grind =] theorem balmerOpenCone_neg {X Y : C} (f : X ⟶ Y) :
    balmerOpenCone (-f) = balmerOpenCone f := by
  obtain ⟨e⟩ := coneObj_neg_iso f; exact balmerOpen_iso e

/-- If `f : X ⟶ Y` is an isomorphism, then `balmerOpenCone f = Set.univ`. -/
theorem balmerOpenCone_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    balmerOpenCone f = Set.univ := balmerOpen_of_isZero (isZero_coneObj_of_isIso f)

/-- For the zero global section `0 : 𝟙_ C ⟶ L`, `balmerOpenCone (0 : 𝟙_ C ⟶ L) = ∅`. -/
@[simp, grind =] theorem balmerOpenCone_zero (L : C) : balmerOpenCone (0 : 𝟙_ C ⟶ L) = ∅ := by
  obtain ⟨e⟩ := coneObj_zero_iso (𝟙_ C) L
  rw [balmerOpenCone_def, balmerOpen_iso e, balmerOpen_biprod, balmerOpen_shift, balmerOpen_unit,
    Set.inter_empty]

/-- **Octahedral composition law**:
`balmerOpenCone f ∩ balmerOpenCone g ⊆ balmerOpenCone (f ≫ g)`. -/
theorem balmerOpenCone_comp_superset [IsTriangulated C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    balmerOpenCone f ∩ balmerOpenCone g ⊆ balmerOpenCone (f ≫ g) := fun P ⟨hPf, hPg⟩ ↦ by
  let o := someOctahedron (rfl : f ≫ g = f ≫ g)
    (coneDistTriang f) (coneDistTriang g) (coneDistTriang (f ≫ g))
  exact P.carrier.ext_of_isTriangulatedClosed₂ _ o.mem hPf hPg

/-- **Contravariant functoriality on cone opens**: for any strong monoidal triangulated functor
`F : C ⥤ D`, `BalmerSpectrum.comap F ⁻¹' balmerOpenCone f = balmerOpenCone (F.map f)`. -/
theorem balmerOpenCone_map {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] {X Y : C} (f : X ⟶ Y) :
    BalmerSpectrum.comap F ⁻¹' balmerOpenCone f = balmerOpenCone (F.map f) := by
  rw [balmerOpenCone_def, BalmerSpectrum.preimage_balmerOpen]
  obtain ⟨e⟩ := coneObj_iso_of_arrow_iso (F.map f) (F.mapTriangle.obj (coneTriangle f))
    (F.map_distinguished (coneTriangle f) (coneDistTriang f))
    (Iso.refl (F.obj X)) (Iso.refl (F.obj Y)) (by simp)
  exact balmerOpen_iso e

end BalmerConeLoci

/-! ### 5. Bifunctorial Tensor-Shift Compatibility, Square-Zero Nilpotence, and Prime Detection -/

section BifunctorialTensorShift
variable (C : Type u) [Category.{v} C] [HasShift C ℤ] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ]

/-- Compatibility of the left tensor shift-commutation isomorphisms `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧`
with morphisms `f : X₁ ⟶ X₂` in the first tensor variable. -/
class IsBifunctorialTensorShift : Prop where
  /-- Naturality of `((tensorLeft X).commShiftIso n).hom.app Y` in `X`. -/
  commShiftIso_tensorLeft_naturality {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) (n : ℤ) :
    (f ▷ Y⟦n⟧) ≫ ((tensorLeft X₂).commShiftIso n).hom.app Y =
      ((tensorLeft X₁).commShiftIso n).hom.app Y ≫ (f ▷ Y)⟦n⟧'

@[simp, grind =] lemma isBifunctorialTensorShift_iff :
    IsBifunctorialTensorShift C ↔
      ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) (n : ℤ),
        (f ▷ Y⟦n⟧) ≫ ((tensorLeft X₂).commShiftIso n).hom.app Y =
          ((tensorLeft X₁).commShiftIso n).hom.app Y ≫ (f ▷ Y)⟦n⟧' :=
  ⟨fun h ↦ h.commShiftIso_tensorLeft_naturality,
    fun h ↦ { commShiftIso_tensorLeft_naturality := h }⟩

/-- Componentwise bifunctorial tensor-shift compatibility on `C₁ × C₂`. -/
instance instIsBifunctorialTensorShiftProd
    {C₁ : Type u₁} [Category.{v₁} C₁] [HasShift C₁ ℤ] [MonoidalCategory C₁]
    [∀ X₁ : C₁, (tensorLeft X₁).CommShift ℤ] [IsBifunctorialTensorShift C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [HasShift C₂ ℤ] [MonoidalCategory C₂]
    [∀ X₂ : C₂, (tensorLeft X₂).CommShift ℤ] [IsBifunctorialTensorShift C₂] :
    IsBifunctorialTensorShift (C₁ × C₂) where
  commShiftIso_tensorLeft_naturality f Y n := Prod.hom_ext
    (IsBifunctorialTensorShift.commShiftIso_tensorLeft_naturality f.1 Y.1 n)
    (IsBifunctorialTensorShift.commShiftIso_tensorLeft_naturality f.2 Y.2 n)

/-- `PeriodicVectorCat K` satisfies `IsBifunctorialTensorShift`. -/
instance PeriodicVectorCat.instIsBifunctorialTensorShift (K : Type) [Field K] :
    IsBifunctorialTensorShift (PeriodicVectorCat K) where
  commShiftIso_tensorLeft_naturality _ _ _ := by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp

end BifunctorialTensorShift

section ConeNilpotenceAndPrimeDetection

section SectionTensorAlgebra
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor product `(λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) : 𝟙_ C ⟶ L₁ ⊗ L₂` of two global sections. -/
def sectionTensor {L₁ L₂ : C} (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) : 𝟙_ C ⟶ L₁ ⊗ L₂ :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)

/-- Definitional unfolding of `sectionTensor f g`. -/
lemma sectionTensor_def {L₁ L₂ : C} (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    sectionTensor f g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) := rfl

private lemma scalar_unit_eq (ε : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (ε ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = ε := by
  rw [unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma scalar_naturality (ε : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (k : X ⟶ Y) :
    ((λ_ X).inv ≫ (ε ▷ X) ≫ (λ_ X).hom) ≫ k = k ≫ ((λ_ Y).inv ≫ (ε ▷ Y) ≫ (λ_ Y).hom) := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← Category.assoc (ε ▷ X),
    ← whisker_exchange, Category.assoc, leftUnitor_inv_naturality_assoc]

private lemma unitEnd_comp_eq (ε : 𝟙_ C ⟶ 𝟙_ C) {X : C} (f : 𝟙_ C ⟶ X) :
    ε ≫ f = f ≫ (λ_ X).inv ≫ (ε ▷ X) ≫ (λ_ X).hom := by
  conv_lhs => rw [← scalar_unit_eq ε]
  exact scalar_naturality ε f

private lemma sectionTensor_whiskerRight {L₁ L₂ Y : C} (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    (sectionTensor f g) ▷ Y =
      (g ▷ Y) ≫ (λ_ (L₂ ⊗ Y)).inv ≫ (f ▷ (L₂ ⊗ Y)) ≫ (α_ L₁ L₂ Y).inv := by
  symm
  rw [leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ C ◁ (g ▷ Y)), whisker_exchange,
    Category.assoc, associator_inv_naturality_middle, associator_inv_naturality_left_assoc,
    ← Category.assoc ((λ_ (𝟙_ C ⊗ Y)).inv), leftUnitor_tensor_inv, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc ((λ_ (𝟙_ C)).inv ▷ Y),
    ← comp_whiskerRight, ← comp_whiskerRight, Category.assoc, ← tensorHom_def, ← sectionTensor_def]

private lemma sectionTensor_assoc {L₁ L₂ L₃ : C}
    (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) (h : 𝟙_ C ⟶ L₃) :
    sectionTensor (sectionTensor f g) h ≫ (α_ L₁ L₂ L₃).hom =
      sectionTensor f (sectionTensor g h) := by
  have h1 : (((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ⊗ₘ h) =
      ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h))) =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [sectionTensor_def, sectionTensor_def, sectionTensor_def, sectionTensor_def, h1, h2,
    Category.assoc, Category.assoc, associator_naturality,
    ← Category.assoc ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C), ← Category.assoc (λ_ (𝟙_ C)).inv,
    unit_coherence_inv, Category.assoc]

private lemma sectionTensor_comm [BraidedCategory C] {L₁ L₂ : C}
    (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    sectionTensor f g ≫ (β_ L₁ L₂).hom = sectionTensor g f := by
  rw [sectionTensor_def, sectionTensor_def, Category.assoc, braiding_naturality,
    ← Category.assoc, braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]

private lemma sectionTensor_interchange [BraidedCategory C] {L₁ L₂ L₃ L₄ : C}
    (f₁ : 𝟙_ C ⟶ L₁) (f₂ : 𝟙_ C ⟶ L₂) (g₁ : 𝟙_ C ⟶ L₃) (g₂ : 𝟙_ C ⟶ L₄) :
    sectionTensor (sectionTensor f₁ f₂) (sectionTensor g₁ g₂) ≫ tensorμ L₁ L₂ L₃ L₄ =
      sectionTensor (sectionTensor f₁ g₁) (sectionTensor f₂ g₂) := by
  have h1 : (((λ_ (𝟙_ C)).inv ≫ (f₁ ⊗ₘ f₂)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ g₂))) =
      ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) := by
    rw [← tensorHom_comp_tensorHom]
  have h2 : (((λ_ (𝟙_ C)).inv ≫ (f₁ ⊗ₘ g₁)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (f₂ ⊗ₘ g₂))) =
      ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) := by
    rw [← tensorHom_comp_tensorHom]
  have hu : ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) =
      ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) := by simp [tensorμ, ← unitors_equal]
  rw [sectionTensor_def, sectionTensor_def, sectionTensor_def, sectionTensor_def,
    sectionTensor_def, sectionTensor_def, h1, h2, Category.assoc, Category.assoc,
    tensorμ_natural f₁ f₂ g₁ g₂, ← Category.assoc ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv), hu]

private lemma whiskerRight_faithful_of_invertible [BraidedCategory C]
    {M M' : C} (eM : M ⊗ M' ≅ 𝟙_ C) {X Y : C} {φ ψ : X ⟶ Y} (h : φ ▷ M' = ψ ▷ M') :
    φ = ψ := by
  let η (Z : C) : (Z ⊗ M') ⊗ M ≅ Z := α_ Z M' M ≪≫ whiskerLeftIso Z (β_ M' M ≪≫ eM) ≪≫ ρ_ Z
  have hnat (k : X ⟶ Y) : ((k ▷ M') ▷ M) ≫ (η Y).hom = (η X).hom ≫ k := by
    simp only [η, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  exact (cancel_epi (η X).hom).mp (by rw [← hnat φ, h, hnat ψ])

/-- Every endomorphism of an invertible object `M` (`M ⊗ M' ≅ 𝟙_ C`) in a braided monoidal
category acts as scalar multiplication by an endomorphism `ε : 𝟙_ C ⟶ 𝟙_ C`. -/
theorem end_eq_scalar_of_invertible [BraidedCategory C]
    {M M' : C} (eM : M ⊗ M' ≅ 𝟙_ C) (φ : M ⟶ M) :
    ∃ ε : 𝟙_ C ⟶ 𝟙_ C, φ = (λ_ M).inv ≫ (ε ▷ M) ≫ (λ_ M).hom := by
  let ε : 𝟙_ C ⟶ 𝟙_ C := eM.inv ≫ (φ ▷ M') ≫ eM.hom
  refine ⟨ε, whiskerRight_faithful_of_invertible eM ?_⟩
  have hleft : ((λ_ M).inv ≫ (ε ▷ M) ≫ (λ_ M).hom) ▷ M' =
      (λ_ (M ⊗ M')).inv ≫ (ε ▷ (M ⊗ M')) ≫ (λ_ (M ⊗ M')).hom := by
    simp only [comp_whiskerRight, leftUnitor_tensor_inv, leftUnitor_tensor_hom, Category.assoc]
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]
  rw [hleft, ← cancel_mono eM.hom, scalar_naturality ε eM.hom, scalar_unit_eq ε]; simp [ε]

/-- In a braided monoidal category, the self-braiding `(β_ L L).hom` of an invertible object `L`
is scalar multiplication by some `ε : 𝟙_ C ⟶ 𝟙_ C`. -/
theorem braiding_self_eq_scalar_of_invertible [BraidedCategory C] {L : C}
    (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    ∃ ε : 𝟙_ C ⟶ 𝟙_ C,
      (β_ L L).hom = (λ_ (L ⊗ L)).inv ≫ (ε ▷ (L ⊗ L)) ≫ (λ_ (L ⊗ L)).hom := by
  obtain ⟨L', ⟨eL⟩⟩ := hL
  let eμ : (L ⊗ L) ⊗ (L' ⊗ L') ≅ (L ⊗ L') ⊗ (L ⊗ L') :=
    { hom := tensorμ L L L' L', inv := tensorδ L L L' L'
      hom_inv_id := tensorμ_tensorδ L L L' L', inv_hom_id := tensorδ_tensorμ L L L' L' }
  exact end_eq_scalar_of_invertible (eμ ≪≫ tensorIso eL eL ≪≫ λ_ (𝟙_ C)) (β_ L L).hom

section ZeroWhiskerHelpers
variable [Preadditive C]

private lemma whiskerRight_eq_zero_of_iso {L X Y : C} {k : 𝟙_ C ⟶ L} (e : X ≅ Y)
    (hk : k ▷ X = 0) : k ▷ Y = 0 := by
  rw [← cancel_epi (𝟙_ C ◁ e.hom), Limits.comp_zero, whisker_exchange, hk, Limits.zero_comp]

private lemma whiskerRight_eq_zero_of_comp_iso {L L' Y : C} {k : 𝟙_ C ⟶ L} (e : L ≅ L')
    (hk : (k ≫ e.hom) ▷ Y = 0) : k ▷ Y = 0 := by
  rw [← cancel_mono (e.hom ▷ Y), Limits.zero_comp, ← comp_whiskerRight, hk]

private lemma sectionTensor_whiskerRight_eq_zero_of_right {L₁ L₂ Y : C}
    (f : 𝟙_ C ⟶ L₁) {g : 𝟙_ C ⟶ L₂} (hg : g ▷ Y = 0) : (sectionTensor f g) ▷ Y = 0 := by
  rw [sectionTensor_whiskerRight, hg, Limits.zero_comp]

private lemma sectionTensor_whiskerRight_eq_zero_of_left [BraidedCategory C] {L₁ L₂ Y : C}
    {f : 𝟙_ C ⟶ L₁} (g : 𝟙_ C ⟶ L₂) (hf : f ▷ Y = 0) : (sectionTensor f g) ▷ Y = 0 :=
  whiskerRight_eq_zero_of_comp_iso (β_ L₁ L₂)
    (by rw [sectionTensor_comm]; exact sectionTensor_whiskerRight_eq_zero_of_right g hf)

private lemma triple_sectionTensor_eq_zero_of_bc {L Y : C}
    (a : 𝟙_ C ⟶ L) {b c : 𝟙_ C ⟶ L} (hbc : (sectionTensor b c) ▷ Y = 0) :
    (sectionTensor (sectionTensor a b) c) ▷ Y = 0 :=
  whiskerRight_eq_zero_of_comp_iso (α_ L L L)
    (by rw [sectionTensor_assoc]; exact sectionTensor_whiskerRight_eq_zero_of_right a hbc)

private lemma triple_sectionTensor_eq_zero_of_ac [BraidedCategory C] {L Y : C}
    {a c : 𝟙_ C ⟶ L} (b : 𝟙_ C ⟶ L) (hac : (sectionTensor a c) ▷ Y = 0) :
    (sectionTensor (sectionTensor a b) c) ▷ Y = 0 :=
  whiskerRight_eq_zero_of_comp_iso (whiskerRightIso (β_ L L) L) <| by
    have heq : sectionTensor (sectionTensor a b) c ≫ ((β_ L L).hom ▷ L) =
        sectionTensor (sectionTensor b a) c := by
      rw [sectionTensor_def, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
        sectionTensor_comm, Category.comp_id, ← sectionTensor_def]
    rw [whiskerRightIso_hom, heq]; exact triple_sectionTensor_eq_zero_of_bc b hac

variable [MonoidalPreadditive C]

private lemma whiskerRight_eq_zero_of_whiskerRight_left {L X Y : C} {k : 𝟙_ C ⟶ L}
    (hk : k ▷ X = 0) : k ▷ (X ⊗ Y) = 0 := by
  rw [← cancel_mono (α_ L X Y).inv, Limits.zero_comp, associator_inv_naturality_left,
    hk, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

private lemma sectionTensor_add_left {L₁ L₂ : C} (f₁ f₂ : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    sectionTensor (f₁ + f₂) g = sectionTensor f₁ g + sectionTensor f₂ g := by
  simp only [sectionTensor_def, tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

private lemma sectionTensor_add_right {L₁ L₂ : C} (f : 𝟙_ C ⟶ L₁) (g₁ g₂ : 𝟙_ C ⟶ L₂) :
    sectionTensor f (g₁ + g₂) = sectionTensor f g₁ + sectionTensor f g₂ := by
  simp only [sectionTensor_def, tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.comp_add]

end ZeroWhiskerHelpers
end SectionTensorAlgebra

section SquareZeroNilpotence
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

private lemma coneOut_comp_whiskerRight_shift_eq_zero [∀ X : C, (tensorLeft X).CommShift ℤ]
    [IsBifunctorialTensorShift C] {L : C} (h : 𝟙_ C ⟶ L) :
    coneOut h ≫ (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ (h ▷ (𝟙_ C)⟦(1 : ℤ)⟧) = 0 := by
  let c₁ := ((tensorLeft (𝟙_ C)).commShiftIso (1 : ℤ)).hom.app (𝟙_ C)
  let cL := ((tensorLeft L).commShiftIso (1 : ℤ)).hom.app (𝟙_ C)
  let isoR : L ⊗ (𝟙_ C)⟦(1 : ℤ)⟧ ≅ L⟦(1 : ℤ)⟧ :=
    ((tensorLeft L).commShiftIso (1 : ℤ)).app (𝟙_ C) ≪≫ (shiftFunctor C (1 : ℤ)).mapIso (ρ_ L)
  let θ : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧ :=
    (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ c₁ ≫ (ρ_ (𝟙_ C)).hom⟦(1 : ℤ)⟧'
  have : (shiftFunctor C (1 : ℤ)).Full := (shiftEquiv C (1 : ℤ)).isEquivalence_functor.full
  obtain ⟨ε, hε⟩ := (shiftFunctor C (1 : ℤ)).map_surjective θ
  have hnat : (h ▷ (𝟙_ C)⟦(1 : ℤ)⟧) ≫ cL = c₁ ≫ (h ▷ 𝟙_ C)⟦(1 : ℤ)⟧' :=
    IsBifunctorialTensorShift.commShiftIso_tensorLeft_naturality h (𝟙_ C) 1
  have h31 : coneOut h ≫ h⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ (coneTriangle h) (coneDistTriang h)
  rw [← cancel_mono isoR.hom, Limits.zero_comp]
  calc (coneOut h ≫ (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ (h ▷ (𝟙_ C)⟦(1 : ℤ)⟧)) ≫ isoR.hom
      = coneOut h ≫ (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ ((h ▷ (𝟙_ C)⟦(1 : ℤ)⟧) ≫ cL) ≫
          (ρ_ L).hom⟦(1 : ℤ)⟧' := by simp [isoR, cL, Category.assoc]
    _ = coneOut h ≫ (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ c₁ ≫
          ((h ▷ 𝟙_ C) ≫ (ρ_ L).hom)⟦(1 : ℤ)⟧' := by rw [hnat, Functor.map_comp, Category.assoc]
    _ = coneOut h ≫ θ ≫ h⟦(1 : ℤ)⟧' := by
          rw [rightUnitor_naturality, Functor.map_comp]; simp [θ, Category.assoc]
    _ = coneOut h ≫ (ε ≫ h)⟦(1 : ℤ)⟧' := by rw [← hε, Functor.map_comp]
    _ = (coneOut h ≫ h⟦(1 : ℤ)⟧') ≫
          ((λ_ L).inv ≫ (ε ▷ L) ≫ (λ_ L).hom)⟦(1 : ℤ)⟧' := by
          rw [unitEnd_comp_eq ε h, Functor.map_comp, Category.assoc]
    _ = 0 := by rw [h31, Limits.zero_comp]

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated C]

/-- If `f : 𝟙_ C ⟶ L` acts as zero on `X` (`f ▷ X = 0`), then `X⟦1⟧` is a retract of
`coneObj f ⊗ X`, so `balmerOpenCone f ⊆ balmerOpen X`. -/
theorem balmerOpenCone_subset_balmerOpen_of_whiskerRight_eq_zero
    {L X : C} {f : 𝟙_ C ⟶ L} (hfX : f ▷ X = 0) : balmerOpenCone f ⊆ balmerOpen X := by
  intro P hPf
  have hT := (tensorRight X).map_distinguished (coneTriangle f) (coneDistTriang f)
  have hmor₃ : ((tensorRight X).mapTriangle.obj (coneTriangle f)).rotate.mor₃ = 0 := by
    change -((f ▷ X)⟦(1 : ℤ)⟧') = 0; rw [hfX, Functor.map_zero, neg_zero]
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ hT) hmor₃
  have hP3 : P.carrier ((𝟙_ C ⊗ X)⟦(1 : ℤ)⟧) :=
    (P.carrier.prop_biprod_iff.mp (P.carrier.prop_of_iso e (P.carrier.prop_tensor_right hPf X))).2
  exact P.carrier.prop_of_iso (λ_ X)
    ((P.carrier.prop_shift_iff_of_isStableUnderShift _ (1 : ℤ)).mp hP3)

variable [SymmetricCategory C]

private lemma whiskerRight_comp_whiskerLeft_coneIn_eq_zero {L : C}
    (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (h : 𝟙_ C ⟶ L) :
    (h ▷ L) ≫ (L ◁ coneIn h) = 0 := by
  obtain ⟨ε, hε⟩ := braiding_self_eq_scalar_of_invertible hL
  have h12 : h ≫ coneIn h = 0 := comp_distTriang_mor_zero₁₂ (coneTriangle h) (coneDistTriang h)
  calc (h ▷ L) ≫ (L ◁ coneIn h)
      = (h ▷ L) ≫ ((β_ L L).hom ≫ (β_ L L).hom) ≫ (L ◁ coneIn h) := by
          rw [SymmetricCategory.symmetry, Category.id_comp]
    _ = ((h ▷ L) ≫ (β_ L L).hom) ≫ ((λ_ (L ⊗ L)).inv ≫ (ε ▷ (L ⊗ L)) ≫ (λ_ (L ⊗ L)).hom) ≫
          (L ◁ coneIn h) := by rw [← hε, Category.assoc, Category.assoc]
    _ = ((β_ (𝟙_ C) L).hom ≫ (L ◁ h)) ≫ (L ◁ coneIn h) ≫
          ((λ_ (L ⊗ coneObj h)).inv ≫ (ε ▷ (L ⊗ coneObj h)) ≫ (λ_ (L ⊗ coneObj h)).hom) := by
          rw [braiding_naturality_left, scalar_naturality ε (L ◁ coneIn h)]
    _ = (β_ (𝟙_ C) L).hom ≫ (L ◁ (h ≫ coneIn h)) ≫
          ((λ_ (L ⊗ coneObj h)).inv ≫ (ε ▷ (L ⊗ coneObj h)) ≫ (λ_ (L ⊗ coneObj h)).hom) := by
          simp only [Category.assoc, whiskerLeft_comp]
    _ = 0 := by rw [h12, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- **Square-zero nilpotence on cones**: for any invertible object `L` and global section
`h : 𝟙_ C ⟶ L`, the squared tensor action `((λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ h)) ▷ coneObj h` vanishes. -/
theorem sq_tensor_cone_eq_zero [IsBifunctorialTensorShift C] {L : C}
    (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (h : 𝟙_ C ⟶ L) :
    ((λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ h)) ▷ coneObj h = 0 := by
  let Z := coneObj h
  let α : Z ⟶ L ⊗ Z := (λ_ Z).inv ≫ (h ▷ Z)
  have huα : (coneTriangle h).mor₂ ≫ α = 0 := by
    change coneIn h ≫ (λ_ (coneObj h)).inv ≫ (h ▷ coneObj h) = 0
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange,
      whiskerRight_comp_whiskerLeft_coneIn_eq_zero hL h, Limits.comp_zero]
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ (coneTriangle h) (coneDistTriang h) α huα
  let w' : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ L ⊗ Z := w
  have hw' : α = coneOut h ≫ w' := hw
  have hα2 : α ≫ (λ_ (L ⊗ Z)).inv ≫ (h ▷ (L ⊗ Z)) = 0 := by
    rw [hw', Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange]
    have hz : (coneOut h ≫ (λ_ ((𝟙_ C)⟦(1 : ℤ)⟧)).inv ≫ (h ▷ (𝟙_ C)⟦(1 : ℤ)⟧)) ≫
        (L ◁ w') = 0 := by rw [coneOut_comp_whiskerRight_shift_eq_zero h, Limits.zero_comp]
    simpa only [Category.assoc] using hz
  have hlink : ((λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ h)) ▷ Z =
      (λ_ Z).hom ≫ (α ≫ (λ_ (L ⊗ Z)).inv ≫ (h ▷ (L ⊗ Z))) ≫ (α_ L L Z).inv := by
    rw [← sectionTensor_def, sectionTensor_whiskerRight]
    simp only [α, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hlink, hα2, Limits.zero_comp, Limits.comp_zero]

end SquareZeroNilpotence

section BalmerPrimeDetection
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C]

/-- For arbitrary `L₁, L₂ : C` and `f : 𝟙_ C ⟶ L₁`, `g : 𝟙_ C ⟶ L₂`,
`balmerOpenCone f ∩ balmerOpenCone g ⊆ balmerOpenCone (sectionTensor f g)`. -/
theorem balmerOpenCone_sectionTensor_superset {L₁ L₂ : C} (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    balmerOpenCone f ∩ balmerOpenCone g ⊆ balmerOpenCone (sectionTensor f g) := by
  have hfact : sectionTensor f g = f ≫ (ρ_ L₁).inv ≫ (L₁ ◁ g) := by
    rw [sectionTensor_def, tensorHom_def, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  rw [hfact]
  have hsub : balmerOpenCone g ⊆ balmerOpenCone ((ρ_ L₁).inv ≫ (L₁ ◁ g)) := by
    obtain ⟨e⟩ := coneObj_iso_of_arrow_iso ((ρ_ L₁).inv ≫ (L₁ ◁ g))
      ((tensorLeft L₁).mapTriangle.obj (coneTriangle g))
      ((tensorLeft L₁).map_distinguished (coneTriangle g) (coneDistTriang g))
      (ρ_ L₁) (Iso.refl (L₁ ⊗ L₂)) (by simp)
    exact fun P hPg ↦ P.carrier.prop_of_iso e (P.carrier.prop_tensor_left L₁ hPg)
  exact (Set.inter_subset_inter_right _ hsub).trans (balmerOpenCone_comp_superset f _)

private lemma balmerOpenCone_sectionTensor_subset_left [IsBifunctorialTensorShift C]
    {L₁ L₂ : C} (hL₁ : ∃ L₁' : C, Nonempty (L₁ ⊗ L₁' ≅ 𝟙_ C))
    (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    balmerOpenCone (sectionTensor f g) ⊆ balmerOpenCone f := by
  have hsq : (sectionTensor (sectionTensor f g) (sectionTensor f g)) ▷ coneObj f = 0 := by
    let eμ : (L₁ ⊗ L₂) ⊗ (L₁ ⊗ L₂) ≅ (L₁ ⊗ L₁) ⊗ (L₂ ⊗ L₂) :=
      { hom := tensorμ L₁ L₂ L₁ L₂, inv := tensorδ L₁ L₂ L₁ L₂
        hom_inv_id := tensorμ_tensorδ L₁ L₂ L₁ L₂, inv_hom_id := tensorδ_tensorμ L₁ L₂ L₁ L₂ }
    refine whiskerRight_eq_zero_of_comp_iso eμ ?_
    change (sectionTensor (sectionTensor f g) (sectionTensor f g) ≫
        tensorμ L₁ L₂ L₁ L₂) ▷ coneObj f = 0
    rw [sectionTensor_interchange]
    exact sectionTensor_whiskerRight_eq_zero_of_left (sectionTensor g g)
      (sq_tensor_cone_eq_zero hL₁ f)
  exact fun P hP ↦ balmerOpenCone_subset_balmerOpen_of_whiskerRight_eq_zero hsq
    (balmerOpenCone_sectionTensor_superset _ _ ⟨hP, hP⟩)

/-- **Tensor-product prime property for cone opens**: for invertible objects `L₁, L₂` and global
sections `f : 𝟙_ C ⟶ L₁`, `g : 𝟙_ C ⟶ L₂`,
`balmerOpenCone ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) = balmerOpenCone f ∩ balmerOpenCone g`. -/
theorem balmerOpenCone_tensor [IsBifunctorialTensorShift C] {L₁ L₂ : C}
    (hL₁ : ∃ L₁' : C, Nonempty (L₁ ⊗ L₁' ≅ 𝟙_ C))
    (hL₂ : ∃ L₂' : C, Nonempty (L₂ ⊗ L₂' ≅ 𝟙_ C))
    (f : 𝟙_ C ⟶ L₁) (g : 𝟙_ C ⟶ L₂) :
    balmerOpenCone ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) = balmerOpenCone f ∩ balmerOpenCone g := by
  change balmerOpenCone (sectionTensor f g) = balmerOpenCone f ∩ balmerOpenCone g
  refine Set.Subset.antisymm ?_ (balmerOpenCone_sectionTensor_superset f g)
  refine Set.subset_inter (balmerOpenCone_sectionTensor_subset_left hL₁ f g) ?_
  have hcomm : balmerOpenCone (sectionTensor f g) = balmerOpenCone (sectionTensor g f) :=
    balmerOpenCone_of_arrow_iso (Iso.refl (𝟙_ C)) (β_ L₁ L₂) (by simp [sectionTensor_comm])
  rw [hcomm]; exact balmerOpenCone_sectionTensor_subset_left hL₂ g f

/-- **Additive prime-avoidance for cone opens**: for an invertible object `L` and global sections
`f, g : 𝟙_ C ⟶ L`, `balmerOpenCone (f + g) ⊆ balmerOpenCone f ∪ balmerOpenCone g`. -/
theorem balmerOpenCone_add_subset [IsBifunctorialTensorShift C] {L : C}
    (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (f g : 𝟙_ C ⟶ L) :
    balmerOpenCone (f + g) ⊆ balmerOpenCone f ∪ balmerOpenCone g := by
  let X := coneObj f ⊗ coneObj g
  have hff : (sectionTensor f f) ▷ X = 0 :=
    whiskerRight_eq_zero_of_whiskerRight_left (sq_tensor_cone_eq_zero hL f)
  have hgg : (sectionTensor g g) ▷ X = 0 :=
    whiskerRight_eq_zero_of_iso (β_ (coneObj g) (coneObj f))
      (whiskerRight_eq_zero_of_whiskerRight_left (sq_tensor_cone_eq_zero hL g))
  have hcube : (sectionTensor (sectionTensor (f + g) (f + g)) (f + g)) ▷ X = 0 := by
    simp only [sectionTensor_add_left, sectionTensor_add_right,
      MonoidalPreadditive.add_whiskerRight]
    rw [sectionTensor_whiskerRight_eq_zero_of_left f hff,
      sectionTensor_whiskerRight_eq_zero_of_left g hff,
      triple_sectionTensor_eq_zero_of_ac g hff, triple_sectionTensor_eq_zero_of_bc f hgg,
      triple_sectionTensor_eq_zero_of_bc g hff, triple_sectionTensor_eq_zero_of_ac f hgg,
      sectionTensor_whiskerRight_eq_zero_of_left f hgg,
      sectionTensor_whiskerRight_eq_zero_of_left g hgg]; simp
  intro P hP
  have h2 := balmerOpenCone_sectionTensor_superset (f + g) (f + g) ⟨hP, hP⟩
  have h3 := balmerOpenCone_sectionTensor_superset (sectionTensor (f + g) (f + g)) (f + g) ⟨h2, hP⟩
  have hX := balmerOpenCone_subset_balmerOpen_of_whiskerRight_eq_zero hcube h3
  rwa [balmerOpen_tensor] at hX

/-- For every prime `P : BalmerSpectrum C` and invertible object `L`, the set of global sections
`{f : 𝟙_ C ⟶ L | ¬ P.carrier (coneObj f)}` forms an additive subgroup of `𝟙_ C ⟶ L`. -/
noncomputable def balmerPrimeSectionSubgroup [IsBifunctorialTensorShift C]
    (P : BalmerSpectrum C) {L : C} (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    AddSubgroup (𝟙_ C ⟶ L) where
  carrier := {f : 𝟙_ C ⟶ L | ¬ P.carrier (coneObj f)}
  zero_mem' := fun h0 ↦ by have h : P ∈ balmerOpenCone (0 : 𝟙_ C ⟶ L) := h0; simp at h
  add_mem' := fun {f g} hf hg hfg ↦ (balmerOpenCone_add_subset hL f g hfg).elim hf hg
  neg_mem' := fun {f} hf hnf ↦ by
    have h : P ∈ balmerOpenCone (-f) := hnf; rw [balmerOpenCone_neg] at h; exact hf h

@[simp, grind =] lemma mem_balmerPrimeSectionSubgroup_iff [IsBifunctorialTensorShift C]
    (P : BalmerSpectrum C) {L : C} (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (f : 𝟙_ C ⟶ L) :
    f ∈ balmerPrimeSectionSubgroup P hL ↔ ¬ P.carrier (coneObj f) := Iff.rfl

end BalmerPrimeDetection
end ConeNilpotenceAndPrimeDetection

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

namespace PeriodicVectorCat

/-- On `PeriodicVectorCat ℚ`, `natEndGradedRingEquivPolynomial ℚ` sends the degree-`1` identity
generator to `Polynomial.X`. -/
theorem natEndGradedRingEquivPolynomial_of_id_one_rat :
    natEndGradedRingEquivPolynomial ℚ
        (DirectSum.of (NatEndGradedPiece (PeriodicVectorCat ℚ)) 1
          (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))) = Polynomial.X := by
  rw [natEndGradedRingEquivPolynomial_of, unitEndEquiv_of_id, Polynomial.monomial_one_one_eq_X]

/-- On `PeriodicVectorCat ℚ`, `endGradedRingEquivLaurentPolynomial ℚ` sends the degree-`1` identity
generator to `LaurentPolynomial.T 1`. -/
theorem endGradedRingEquivLaurentPolynomial_of_id_one_rat :
    endGradedRingEquivLaurentPolynomial ℚ
        (DirectSum.of (EndGradedPiece (PeriodicVectorCat ℚ)) 1
          (𝟙 (𝟙_ (PeriodicVectorCat ℚ)))) = LaurentPolynomial.T 1 := by
  rw [endGradedRingEquivLaurentPolynomial_of, unitEndEquiv_of_id, map_one, one_mul]

/-- The idempotent endomorphism `(𝟙, 0)` of the monoidal unit in
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
noncomputable def prodUnitFstIdMor :
    𝟙_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) ⟶
      𝟙_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) :=
  (𝟙 (𝟙_ (PeriodicVectorCat ℚ)), (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)))

/-- `fstZeroPrime ℚ` lies in `balmerOpenCone prodUnitFstIdMor`. -/
theorem fstZeroPrime_mem_balmerOpenCone_id_zero_ratProd :
    fstZeroPrime ℚ ∈ balmerOpenCone prodUnitFstIdMor := by
  have hT := (coneDistTriang prodUnitFstIdMor).1
  have : IsIso ((CategoryTheory.Prod.fst _ _).mapTriangle.obj
      (coneTriangle prodUnitFstIdMor)).mor₁ :=
    inferInstanceAs (IsIso (𝟙 (𝟙_ (PeriodicVectorCat ℚ))))
  exact Triangle.isZero₃_of_isIso₁ _ hT inferInstance

/-- `sndZeroPrime ℚ` does not lie in `balmerOpenCone prodUnitFstIdMor`. -/
theorem sndZeroPrime_notMem_balmerOpenCone_id_zero_ratProd :
    sndZeroPrime ℚ ∉ balmerOpenCone prodUnitFstIdMor := by
  intro hmem
  obtain ⟨e₁⟩ := coneObj_iso_of_arrow_iso
    (0 : 𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ))
    ((CategoryTheory.Prod.snd _ _).mapTriangle.obj (coneTriangle prodUnitFstIdMor))
    (coneDistTriang prodUnitFstIdMor).2 (Iso.refl _) (Iso.refl _) (by simp [prodUnitFstIdMor])
  obtain ⟨e₂⟩ := coneObj_zero_iso (𝟙_ (PeriodicVectorCat ℚ)) (𝟙_ (PeriodicVectorCat ℚ))
  have hz : IsZero ((𝟙_ (PeriodicVectorCat ℚ)) ⊞ (𝟙_ (PeriodicVectorCat ℚ))⟦(1 : ℤ)⟧) :=
    IsZero.of_iso hmem (e₁ ≪≫ e₂).symm
  exact not_isZero_unit ℚ
    (IsZero.of_mono (biprod.inl : 𝟙_ (PeriodicVectorCat ℚ) ⟶
      (𝟙_ (PeriodicVectorCat ℚ)) ⊞ (𝟙_ (PeriodicVectorCat ℚ))⟦(1 : ℤ)⟧) hz)

/-- Negative `[Nontrivial]` witness for `IsBifunctorialTensorShift`: on `PeriodicVectorCat ℚ`,
there exists a valid family of `(tensorLeft X).CommShift ℤ` instances (negating odd shifts on
`𝟙_ ⊞ 𝟙_`) that fails `IsBifunctorialTensorShift`. -/
theorem exists_not_isBifunctorialTensorShift_rat :
    ∃ inst : ∀ X : PeriodicVectorCat ℚ, (tensorLeft X).CommShift ℤ,
      ¬ @IsBifunctorialTensorShift (PeriodicVectorCat ℚ) _ _ _ inst := by
  classical
  let sgn (n : ℤ) : ℤ := if Even n then 1 else -1
  have hsgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
    simp only [sgn, Int.even_add]; by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]
  have hsgn_sq (n : ℤ) : sgn n * sgn n = 1 := by by_cases hn : Even n <;> simp [sgn, hn]
  let twist (X : PeriodicVectorCat ℚ) : (tensorLeft X).CommShift ℤ :=
    { commShiftIso := fun n ↦ NatIso.ofComponents (fun Y ↦
        { hom := sgn n • 𝟙 (X ⊗ Y), inv := sgn n • 𝟙 (X ⊗ Y)
          hom_inv_id := by
            rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← mul_zsmul, hsgn_sq, one_zsmul]
            exact Category.comp_id _
          inv_hom_id := by
            rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← mul_zsmul, hsgn_sq, one_zsmul]
            exact Category.comp_id _ })
        (fun g ↦ by
          change (X ◁ g) ≫ (sgn n • 𝟙 (X ⊗ _)) = (sgn n • 𝟙 (X ⊗ _)) ≫ (X ◁ g)
          rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp])
      commShiftIso_zero := by
        ext Y; rw [Functor.CommShift.isoZero_hom_app]; simp [sgn]
      commShiftIso_add := fun a b ↦ by
        ext Y; rw [Functor.CommShift.isoAdd_hom_app]
        change sgn (a + b) • 𝟙 (X ⊗ Y) =
          (X ◁ 𝟙 Y) ≫ (sgn b • 𝟙 (X ⊗ Y)) ≫ (sgn a • 𝟙 (X ⊗ Y)) ≫ 𝟙 (X ⊗ Y)
        rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Preadditive.zsmul_comp,
          Preadditive.comp_zsmul, Category.comp_id, ← mul_zsmul, mul_comm, hsgn_add] }
  let U : PeriodicVectorCat ℚ := 𝟙_ (PeriodicVectorCat ℚ)
  let W : PeriodicVectorCat ℚ := U ⊞ U
  let fam : ∀ X : PeriodicVectorCat ℚ, (tensorLeft X).CommShift ℤ :=
    fun X ↦ if X = W then twist X else instCommShiftTensorLeft ℚ X
  refine ⟨fam, fun h ↦ ?_⟩
  have hne : U ≠ W := fun heq ↦ by
    have hip : (biprod.inl ≫ eqToHom heq.symm : U ⟶ U) ≫ (eqToHom heq ≫ biprod.snd) = 0 := by simp
    have hmul := congrArg (fun f : U ⟶ U ↦ unitEndEquiv ℚ (End.of f)) hip
    rw [unitEnd_comp_eq, show unitEndEquiv ℚ (End.of (0 : U ⟶ U)) = 0 from map_zero _] at hmul
    rcases mul_eq_zero.mp hmul with hi | hp
    · have hi0 : (biprod.inl ≫ eqToHom heq.symm : U ⟶ U) = 0 := congrArg End.asHom
        ((unitEndEquiv ℚ).injective (hi.trans (map_zero (unitEndEquiv ℚ)).symm))
      have h1 : 𝟙 U = (0 : U ⟶ U) := by
        rw [← biprod.inl_fst (X := U) (Y := U)]
        simpa [Category.assoc] using congrArg (· ≫ eqToHom heq ≫ biprod.fst) hi0
      exact not_isZero_unit ℚ ((IsZero.iff_id_eq_zero U).mpr h1)
    · have hp0 : (eqToHom heq ≫ biprod.snd : U ⟶ U) = 0 := congrArg End.asHom
        ((unitEndEquiv ℚ).injective (hp.trans (map_zero (unitEndEquiv ℚ)).symm))
      have h2 : 𝟙 U = (0 : U ⟶ U) := by
        rw [← biprod.inr_snd (X := U) (Y := U)]
        simpa [Category.assoc] using congrArg ((biprod.inr ≫ eqToHom heq.symm) ≫ ·) hp0
      exact not_isZero_unit ℚ ((IsZero.iff_id_eq_zero U).mpr h2)
  have hnat : (biprod.inl ▷ U) ≫ ((fam W).commShiftIso 1).hom.app U =
      ((fam U).commShiftIso 1).hom.app U ≫ (biprod.inl ▷ U) :=
    @IsBifunctorialTensorShift.commShiftIso_tensorLeft_naturality
      (PeriodicVectorCat ℚ) _ _ _ fam h U W (biprod.inl : U ⟶ W) U 1
  have hW : fam W = twist W := by dsimp only [fam]; simp
  have hU : fam U = instCommShiftTensorLeft ℚ U := by dsimp only [fam]; simp [hne]
  rw [hW, hU] at hnat
  have hs1 : sgn 1 = -1 := by simp [sgn]
  change (biprod.inl ▷ U) ≫ (sgn 1 • 𝟙 (W ⊗ U)) = 𝟙 (U ⊗ U) ≫ (biprod.inl ▷ U) at hnat
  rw [hs1, Preadditive.comp_zsmul, Category.comp_id, neg_smul, one_zsmul, Category.id_comp] at hnat
  have h2 : ((biprod.inl : U ⟶ W) ▷ U) + ((biprod.inl : U ⟶ W) ▷ U) = 0 := by
    simpa [neg_add_cancel] using (congrArg (· + ((biprod.inl : U ⟶ W) ▷ U)) hnat).symm
  have h2id : 𝟙 U + 𝟙 U = (0 : U ⟶ U) := by
    have := congrArg (fun f ↦ (ρ_ U).inv ≫ f ≫ (biprod.fst ▷ U) ≫ (ρ_ U).hom) h2
    simpa [Preadditive.add_comp, Preadditive.comp_add, ← comp_whiskerRight_assoc] using this
  have hq : (1 : ℚ) + 1 = 0 := by
    have h : unitEndEquiv ℚ (End.of (𝟙 U) + End.of (𝟙 U)) = unitEndEquiv ℚ 0 :=
      congrArg (fun f : U ⟶ U ↦ unitEndEquiv ℚ (End.of f)) h2id
    rwa [map_add, unitEndEquiv_of_id, map_zero] at h
  norm_num at hq

end PeriodicVectorCat
end CategoryTheory
