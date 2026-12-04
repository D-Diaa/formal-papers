module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Biproduct
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic

import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Equivalence

/-!
# Homotopy Annihilator Ideals and Contractibility Criteria for Matrix Factorizations

This module provides the shared chapter foundation for Layer 3 matrix factorizations over a
commutative ring `S`, developing the homotopy annihilator ideal `homotopyAnnihilator X` of a
finite-projective matrix factorization `X : MatrixFactorization S w`, its permanence properties
under homotopy equivalence, parity shift, duality, biproducts, and tensor products, shared
contractibility transport lemmas, and the exact rank-one formula `(a, b)` together with the
coprimality contractibility criteria.

## Main declarations

* `TauCeti.MatrixFactorization.homotopyAnnihilator`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_def`,
  `TauCeti.MatrixFactorization.mem_homotopyAnnihilator_iff`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_eq_ker_quotientFunctor`,
  `TauCeti.MatrixFactorization.mem_homotopyAnnihilator_iff_quotientFunctor_map_eq_zero`: homotopy
  annihilator ideal and kernel characterization.
* `TauCeti.MatrixFactorization.potential_mem_homotopyAnnihilator`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_eq_top_iff_isZero`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_eq_of_homotopyIso`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_parityShift`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_dual`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_biprod`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_sup_le_tensorObj`,
  `TauCeti.MatrixFactorization.homotopyAnnihilator_disk`: ideal invariance and permanence laws.
* `TauCeti.MatrixFactorization.id_mem_nullHomotopic_iff_of_iso`,
  `TauCeti.MatrixFactorization.id_mem_nullHomotopic_of_iso`,
  `TauCeti.MatrixFactorization.id_parityShift_mem_nullHomotopic_iff`,
  `TauCeti.MatrixFactorization.id_mem_nullHomotopic_of_parityShift`: contractibility transport
  across isomorphisms and parity shift.
* `TauCeti.MatrixFactorization.homotopyAnnihilator_rankOne`,
  `TauCeti.MatrixFactorization.id_rankOne_mem_nullHomotopic_iff`,
  `TauCeti.MatrixFactorization.id_rankOne_mem_nullHomotopic_iff_isCoprime`: exact `(a, b)`
  formula and rank-one contractibility criteria, with witnesses on `ℤ`.
-/

public section

universe u

namespace TauCeti.MatrixFactorization

open CategoryTheory CategoryTheory.Limits

/-! ### Homotopy Annihilator Ideal and Permanence Properties -/

section HomotopyAnnihilator

variable {S : Type u} [CommRing S] {v w : S}

/-- The **homotopy annihilator ideal** `Ann_HMF(X)` of a finite-projective matrix factorization
`X : MatrixFactorization S w`, consisting of all scalars `r : S` such that `r • 𝟙 X` is
null-homotopic in `MatrixFactorization S w`. -/
def homotopyAnnihilator (X : MatrixFactorization S w) : Ideal S :=
  ((nullHomotopic (S := S) (w := w)).homSubmodule S X X).comap
    (LinearMap.toSpanSingleton S (X ⟶ X) (𝟙 X))

/-- Definitional characterization of `homotopyAnnihilator X` as the comap of the submodule of
null-homotopic endomorphisms along `r ↦ r • 𝟙 X`. -/
theorem homotopyAnnihilator_def (X : MatrixFactorization S w) :
    homotopyAnnihilator X =
      ((nullHomotopic (S := S) (w := w)).homSubmodule S X X).comap
        (LinearMap.toSpanSingleton S (X ⟶ X) (𝟙 X)) := by
  unfold homotopyAnnihilator; rfl

/-- A scalar `r : S` lies in `homotopyAnnihilator X` if and only if `r • 𝟙 X` is
null-homotopic. -/
@[simp, grind =] theorem mem_homotopyAnnihilator_iff {X : MatrixFactorization S w} {r : S} :
    r ∈ homotopyAnnihilator X ↔ r • 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
  rw [homotopyAnnihilator_def, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
    MorphismIdeal.mem_homSubmodule]

/-- Characterization of `homotopyAnnihilator X` as the kernel of the `S`-linear map sending `r : S`
to the homotopy class of `r • 𝟙 X` in `HomotopyCategory`. -/
theorem homotopyAnnihilator_eq_ker_quotientFunctor (X : MatrixFactorization S w) :
    homotopyAnnihilator X =
      LinearMap.ker (((nullHomotopic (S := S) (w := w)).quotientFunctor.mapLinearMap S
        (X := X) (Y := X)).comp (LinearMap.toSpanSingleton S (X ⟶ X) (𝟙 X))) := by
  rw [LinearMap.ker_comp, MorphismIdeal.ker_quotientFunctor_mapLinearMap, homotopyAnnihilator_def]

/-- A scalar `r : S` belongs to `homotopyAnnihilator X` if and only if `r • 𝟙 X` vanishes in the
homotopy category `HMF(S, w)`. -/
theorem mem_homotopyAnnihilator_iff_quotientFunctor_map_eq_zero
    {X : MatrixFactorization S w} {r : S} :
    r ∈ homotopyAnnihilator X ↔
      (nullHomotopic (S := S) (w := w)).quotientFunctor.map (r • 𝟙 X) = 0 := by
  rw [mem_homotopyAnnihilator_iff, MorphismIdeal.quotientFunctor_map_eq_zero_iff]

/-- The potential `w` always annihilates every `X : MatrixFactorization S w` up to homotopy,
witnessed by the odd cochain `(0, d₁)`. -/
theorem potential_mem_homotopyAnnihilator (X : MatrixFactorization S w) :
    w ∈ homotopyAnnihilator X := by
  rw [mem_homotopyAnnihilator_iff, mem_nullHomotopic_iff]
  exact ⟨0, X.obj.d₁, by ext <;> simp⟩

/-- `1 ∈ homotopyAnnihilator X` if and only if the identity morphism `𝟙 X` is null-homotopic. -/
theorem one_mem_homotopyAnnihilator_iff (X : MatrixFactorization S w) :
    (1 : S) ∈ homotopyAnnihilator X ↔ 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by simp

/-- `homotopyAnnihilator X = ⊤` if and only if `1 ∈ homotopyAnnihilator X`. -/
theorem homotopyAnnihilator_eq_top_iff (X : MatrixFactorization S w) :
    homotopyAnnihilator X = ⊤ ↔ (1 : S) ∈ homotopyAnnihilator X :=
  Ideal.eq_top_iff_one _

/-- `homotopyAnnihilator X = ⊤` if and only if `𝟙 X` is null-homotopic. -/
theorem homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic (X : MatrixFactorization S w) :
    homotopyAnnihilator X = ⊤ ↔ 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
  rw [homotopyAnnihilator_eq_top_iff, one_mem_homotopyAnnihilator_iff]

/-- `homotopyAnnihilator X = ⊤` if and only if `X` becomes a zero object in `HMF(S, w)`. -/
theorem homotopyAnnihilator_eq_top_iff_isZero (X : MatrixFactorization S w) :
    homotopyAnnihilator X = ⊤ ↔
      IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X) := by
  rw [homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic,
    MorphismIdeal.isZero_quotientFunctor_obj_iff]

/-- If `X` is a retract of `Y` in `HMF(S, w)` (`i ≫ p - 𝟙 X ∈ nullHomotopic`), then
`homotopyAnnihilator Y ≤ homotopyAnnihilator X`. -/
theorem homotopyAnnihilator_le_of_homotopyRetract {X Y : MatrixFactorization S w}
    (i : X ⟶ Y) (p : Y ⟶ X)
    (hip : i ≫ p - 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X) :
    homotopyAnnihilator Y ≤ homotopyAnnihilator X := by
  intro r hr
  rw [mem_homotopyAnnihilator_iff] at hr ⊢
  have hcomp : i ≫ (r • 𝟙 Y) ≫ p ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
    (nullHomotopic (S := S) (w := w)).comp_mem_left i
      ((nullHomotopic (S := S) (w := w)).comp_mem_right p hr)
  have hdiff : r • (i ≫ p - 𝟙 X) ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
    (nullHomotopic (S := S) (w := w)).smul_mem r hip
  have heq : r • 𝟙 X = i ≫ (r • 𝟙 Y) ≫ p - r • (i ≫ p - 𝟙 X) := by simp [smul_sub]
  rw [heq]; exact sub_mem hcomp hdiff

/-- Matrix factorizations that become isomorphic in `HMF(S, w)` have equal homotopy annihilator
ideals. -/
theorem homotopyAnnihilator_eq_of_homotopyIso {X Y : MatrixFactorization S w}
    (e : (nullHomotopic (S := S) (w := w)).quotientFunctor.obj X ≅
      (nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y) :
    homotopyAnnihilator X = homotopyAnnihilator Y := by
  let Q := (nullHomotopic (S := S) (w := w)).quotientFunctor
  obtain ⟨f, hf⟩ := Q.map_surjective e.hom
  obtain ⟨g, hg⟩ := Q.map_surjective e.inv
  have hfg : f ≫ g - 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
    rw [← (nullHomotopic (S := S) (w := w)).quotientFunctor_map_eq_iff, Q.map_comp, Q.map_id,
      hf, hg, e.hom_inv_id]
  have hgf : g ≫ f - 𝟙 Y ∈ (nullHomotopic (S := S) (w := w)).hom Y Y := by
    rw [← (nullHomotopic (S := S) (w := w)).quotientFunctor_map_eq_iff, Q.map_comp, Q.map_id,
      hg, hf, e.inv_hom_id]
  exact le_antisymm (homotopyAnnihilator_le_of_homotopyRetract g f hgf)
    (homotopyAnnihilator_le_of_homotopyRetract f g hfg)

/-- Isomorphic matrix factorizations in `MatrixFactorization S w` have equal homotopy annihilator
ideals. -/
theorem homotopyAnnihilator_eq_of_iso {X Y : MatrixFactorization S w} (e : X ≅ Y) :
    homotopyAnnihilator X = homotopyAnnihilator Y :=
  homotopyAnnihilator_eq_of_homotopyIso
    ((nullHomotopic (S := S) (w := w)).quotientFunctor.mapIso e)

/-- Parity shift preserves the homotopy annihilator ideal. -/
@[simp] theorem homotopyAnnihilator_parityShift (X : MatrixFactorization S w) :
    homotopyAnnihilator (parityShift.obj X) = homotopyAnnihilator X := by
  ext r
  have hsmul : (parityShift (S := S) (w := w)).map (r • 𝟙 X) = r • 𝟙 (parityShift.obj X) := by
    apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> simp
  rw [mem_homotopyAnnihilator_iff, mem_homotopyAnnihilator_iff, ← hsmul,
    ← MorphismIdeal.mem_comap_hom, comap_parityShift_nullHomotopic]

/-- Contravariant signed transpose duality preserves the homotopy annihilator ideal. -/
@[simp] theorem homotopyAnnihilator_dual (X : MatrixFactorization S w) :
    homotopyAnnihilator (dual X) = homotopyAnnihilator X := by
  ext r
  have hsmul : dualMap (r • 𝟙 X) = r • 𝟙 (dual X) := by
    apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
    · rw [dualMap_f₀, ObjectProperty.smul_hom, CurvedDuplex.smul_f₀,
        ObjectProperty.FullSubcategory.id_hom, CurvedDuplex.id_f₀, FGModuleCat.dualMap_smul,
        FGModuleCat.dualMap_id]; rfl
    · rw [dualMap_f₁, ObjectProperty.smul_hom, CurvedDuplex.smul_f₁,
        ObjectProperty.FullSubcategory.id_hom, CurvedDuplex.id_f₁, FGModuleCat.dualMap_smul,
        FGModuleCat.dualMap_id]; rfl
  rw [mem_homotopyAnnihilator_iff, mem_homotopyAnnihilator_iff, ← hsmul,
    dualMap_mem_nullHomotopic_iff]

/-- The homotopy annihilator of a componentwise direct sum `biprod X Y` is the intersection of the
homotopy annihilators of `X` and `Y`. -/
@[simp] theorem homotopyAnnihilator_biprod (X Y : MatrixFactorization S w) :
    homotopyAnnihilator (MatrixFactorization.biprod X Y) =
      homotopyAnnihilator X ⊓ homotopyAnnihilator Y := by
  ext r
  simp only [mem_homotopyAnnihilator_iff, Ideal.mem_inf]
  refine ⟨fun hr ↦ ⟨?_, ?_⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  · simpa using (nullHomotopic (S := S) (w := w)).comp_mem_left (biprodInl X Y)
      ((nullHomotopic (S := S) (w := w)).comp_mem_right (biprodFst X Y) hr)
  · simpa using (nullHomotopic (S := S) (w := w)).comp_mem_left (biprodInr X Y)
      ((nullHomotopic (S := S) (w := w)).comp_mem_right (biprodSnd X Y) hr)
  · have hsum : r • 𝟙 (MatrixFactorization.biprod X Y) =
        biprodFst X Y ≫ (r • 𝟙 X) ≫ biprodInl X Y +
          biprodSnd X Y ≫ (r • 𝟙 Y) ≫ biprodInr X Y := by
      apply biprod_hom_ext <;> simp
    rw [hsum]
    exact add_mem
      ((nullHomotopic (S := S) (w := w)).comp_mem_left _
        ((nullHomotopic (S := S) (w := w)).comp_mem_right _ hX))
      ((nullHomotopic (S := S) (w := w)).comp_mem_left _
        ((nullHomotopic (S := S) (w := w)).comp_mem_right _ hY))

/-- The homotopy annihilator of a tensor product `tensorObj Z X` contains the sum of the homotopy
annihilators of both factors. -/
theorem homotopyAnnihilator_sup_le_tensorObj (Z : MatrixFactorization S v)
    (X : MatrixFactorization S w) :
    homotopyAnnihilator Z ⊔ homotopyAnnihilator X ≤ homotopyAnnihilator (tensorObj Z X) := by
  rw [sup_le_iff]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [mem_homotopyAnnihilator_iff] at hr ⊢
    rw [← id_tensorHom_id Z X, ← MatrixFactorization.smul_tensorHom]
    exact tensorHom_mem_nullHomotopic_left hr (𝟙 X)
  · rw [mem_homotopyAnnihilator_iff] at hr ⊢
    rw [← id_tensorHom_id Z X, ← MatrixFactorization.tensorHom_smul]
    exact tensorHom_mem_nullHomotopic_right (𝟙 Z) hr

/-- The homotopy annihilator ideal of an elementary disk factorization `disk (w := w) P` is the
whole ring `⊤`. -/
@[simp] theorem homotopyAnnihilator_disk (P : FGModuleCat.{u} S) [Module.Projective S P] :
    homotopyAnnihilator (disk (w := w) P) = ⊤ :=
  (homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic _).mpr (id_disk_mem_nullHomotopic P)

/-- Contractibility (`𝟙 X ∈ nullHomotopic`) transfers across any isomorphism `X ≅ Y` in
`MatrixFactorization S w`. -/
theorem id_mem_nullHomotopic_iff_of_iso {X Y : MatrixFactorization S w} (e : X ≅ Y) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X ↔
      𝟙 Y ∈ (nullHomotopic (S := S) (w := w)).hom Y Y := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic,
    ← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_eq_of_iso e]

/-- Contractibility (`𝟙 X ∈ nullHomotopic`) transfers backwards along any isomorphism `X ≅ Y` in
`MatrixFactorization S w`. -/
theorem id_mem_nullHomotopic_of_iso {X Y : MatrixFactorization S w} (e : X ≅ Y)
    (hY : 𝟙 Y ∈ (nullHomotopic (S := S) (w := w)).hom Y Y) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X :=
  (id_mem_nullHomotopic_iff_of_iso e).mpr hY

/-- Parity shift preserves and reflects contractibility: `parityShift.obj X` is contractible if and
only if `X` is contractible. -/
theorem id_parityShift_mem_nullHomotopic_iff (X : MatrixFactorization S w) :
    𝟙 (parityShift.obj X) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ ↔
      𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic,
    ← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_parityShift]

/-- Contractibility reflects across parity shift: if `parityShift.obj X` is contractible, then so is
`X`. -/
theorem id_mem_nullHomotopic_of_parityShift {X : MatrixFactorization S w}
    (hX : 𝟙 (parityShift.obj X) ∈ (nullHomotopic (S := S) (w := w)).hom _ _) :
    𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom _ _ :=
  (id_parityShift_mem_nullHomotopic_iff X).mp hX

/-- **Exact rank-one homotopy annihilator formula**: without any domain or regularity assumption on
`S`, the homotopy annihilator of `rankOne a b h` is the two-generator ideal `(a, b)`. -/
@[simp] theorem homotopyAnnihilator_rankOne (a b : S) (h : a * b = w) :
    homotopyAnnihilator (rankOne a b h) = Ideal.span {a, b} := by
  ext r
  rw [mem_homotopyAnnihilator_iff, mem_nullHomotopic_iff, Ideal.mem_span_pair]
  constructor
  · rintro ⟨h₀, h₁, hh⟩
    have h0 := congrArg CurvedDuplex.Hom.f₀ hh
    rw [CurvedDuplex.nullHomotopicMap_f₀, ObjectProperty.smul_hom,
      ObjectProperty.FullSubcategory.id_hom, CurvedDuplex.smul_f₀, CurvedDuplex.id_f₀] at h0
    let k₀ : FGModuleCat.of S S ⟶ FGModuleCat.of S S := h₀
    let k₁ : FGModuleCat.of S S ⟶ FGModuleCat.of S S := h₁
    have h0' : (a • 𝟙 (FGModuleCat.of S S)) ≫ k₁ + k₀ ≫ (b • 𝟙 (FGModuleCat.of S S)) =
        r • 𝟙 (FGModuleCat.of S S) := h0
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id] at h0'
    have hval := congrArg (fun k : FGModuleCat.of S S ⟶ FGModuleCat.of S S ↦
      k.hom.hom (1 : S)) h0'
    change a * k₁.hom.hom (1 : S) + b * k₀.hom.hom (1 : S) = r * 1 at hval
    exact ⟨k₁.hom.hom (1 : S), k₀.hom.hom (1 : S), by linear_combination hval⟩
  · rintro ⟨u, v, huv⟩
    let h0 : (rankOne a b h).obj.X₀ ⟶ (rankOne a b h).obj.X₁ := v • 𝟙 (FGModuleCat.of S S)
    let h1 : (rankOne a b h).obj.X₁ ⟶ (rankOne a b h).obj.X₀ := u • 𝟙 (FGModuleCat.of S S)
    have hcomm0 :
        (a • 𝟙 (FGModuleCat.of S S)) ≫ (u • 𝟙 (FGModuleCat.of S S)) +
          (v • 𝟙 (FGModuleCat.of S S)) ≫ (b • 𝟙 (FGModuleCat.of S S)) =
        r • 𝟙 (FGModuleCat.of S S) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul, ← mul_smul, ← add_smul]
      exact congrArg (· • 𝟙 (FGModuleCat.of S S)) (by linear_combination huv)
    have hcomm1 :
        (b • 𝟙 (FGModuleCat.of S S)) ≫ (v • 𝟙 (FGModuleCat.of S S)) +
          (u • 𝟙 (FGModuleCat.of S S)) ≫ (a • 𝟙 (FGModuleCat.of S S)) =
        r • 𝟙 (FGModuleCat.of S S) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul, ← mul_smul, ← add_smul]
      exact congrArg (· • 𝟙 (FGModuleCat.of S S)) (by linear_combination huv)
    refine ⟨h0, h1, CurvedDuplex.hom_ext ?_ ?_⟩
    · rw [CurvedDuplex.nullHomotopicMap_f₀, ObjectProperty.smul_hom,
        ObjectProperty.FullSubcategory.id_hom, CurvedDuplex.smul_f₀, CurvedDuplex.id_f₀]
      exact hcomm0
    · rw [CurvedDuplex.nullHomotopicMap_f₁, ObjectProperty.smul_hom,
        ObjectProperty.FullSubcategory.id_hom, CurvedDuplex.smul_f₁, CurvedDuplex.id_f₁]
      exact hcomm1

/-- **Rank-one contractibility criterion (ideal form)**: `rankOne a b hab` is contractible if and
only if `(1 : S) ∈ Ideal.span {a, b}`. -/
theorem id_rankOne_mem_nullHomotopic_iff {a b : S} (hab : a * b = w) :
    𝟙 (rankOne a b hab) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ ↔
      (1 : S) ∈ Ideal.span {a, b} := by
  rw [← one_mem_homotopyAnnihilator_iff, homotopyAnnihilator_rankOne]

/-- **Coprimality contractibility criterion**: the rank-one matrix factorization `rankOne a b h` is
contractible (`𝟙 (rankOne a b h) ∈ nullHomotopic`) if and only if `IsCoprime a b`. -/
theorem id_rankOne_mem_nullHomotopic_iff_isCoprime (a b : S) (h : a * b = w) :
    𝟙 (rankOne a b h) ∈ (nullHomotopic (S := S) (w := w)).hom _ _ ↔ IsCoprime a b := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_rankOne,
    Ideal.span_insert, Ideal.sup_eq_top_iff_isCoprime]

/-- Positive non-vacuity witness over `ℤ`: `rankOne (2 : ℤ) 3 _` of potential `6` is contractible
because `2` and `3` are coprime in `ℤ`. -/
theorem id_rankOne_two_three_int_mem_nullHomotopic :
    𝟙 (rankOne (2 : ℤ) 3 (by ring : (2 : ℤ) * 3 = 6)) ∈
      (nullHomotopic (S := ℤ) (w := 6)).hom _ _ :=
  (id_rankOne_mem_nullHomotopic_iff_isCoprime 2 3 _).mpr ⟨-1, 1, by ring⟩

/-- Negative non-tautology witness over `ℤ`: `rankOne (2 : ℤ) 2 _` of potential `4` has homotopy
annihilator `Ideal.span {2} ≠ ⊤` and is not contractible. -/
theorem homotopyAnnihilator_rankOne_two_two_int :
    homotopyAnnihilator (rankOne (2 : ℤ) 2 (by ring : (2 : ℤ) * 2 = 4)) =
      Ideal.span {(2 : ℤ)} ∧
    ¬𝟙 (rankOne (2 : ℤ) 2 (by ring : (2 : ℤ) * 2 = 4)) ∈
      (nullHomotopic (S := ℤ) (w := 4)).hom _ _ := by
  have hspan : Ideal.span {(2 : ℤ), (2 : ℤ)} = Ideal.span {(2 : ℤ)} := by simp
  refine ⟨by rw [homotopyAnnihilator_rankOne, hspan], ?_⟩
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_rankOne, hspan,
    Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  norm_num

end HomotopyAnnihilator

end TauCeti.MatrixFactorization
