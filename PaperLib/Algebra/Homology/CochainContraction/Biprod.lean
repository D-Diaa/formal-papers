module

public import PaperLib.Algebra.Homology.CochainContraction.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Binary Biproducts of Cochain Contractions

This module constructs binary biproducts of weak cochain contractions (`TauCeti.Contraction.biprod`)
and special cochain contractions (`TauCeti.SpecialContraction.biprod`) on `K ⊞ K'` and `L ⊞ L'` in
any preadditive category with binary biproducts, together with idempotent, projection, injection,
and identity intertwining laws.

## Main declarations

- `TauCeti.Contraction.biprod`, `TauCeti.SpecialContraction.biprod`: diagonal binary biproducts of
  weak and special cochain contractions on `K ⊞ K'` and `L ⊞ L'`.
- `TauCeti.Contraction.idem_biprod`, `TauCeti.Contraction.idemCompl_biprod`: idempotent and
  complementary-idempotent compatibility with binary biproducts.
- `TauCeti.Contraction.inl_comp_biprod_homotopy`, `TauCeti.Contraction.inr_comp_biprod_homotopy`,
  `TauCeti.Contraction.biprod_homotopy_comp_fst`, `TauCeti.Contraction.biprod_homotopy_comp_snd`:
  injection and projection intertwining identities for the biproduct homotopy.
- `TauCeti.Contraction.biprod_refl`, `TauCeti.SpecialContraction.biprod_refl`,
  `TauCeti.SpecialContraction.toContraction_biprod`: identity compatibility and underlying weak
  contraction of `SpecialContraction.biprod`.
-/

public section

open CategoryTheory Category Limits Preadditive CochainComplex CochainComplex.HomComplex

universe v u

namespace TauCeti

section Calculus

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Contraction

section Biprod

variable [HasBinaryBiproducts C]
variable {K L K' L' : CochainComplex C ℤ}

/-- Binary biproduct of cochain contractions: given `c : Contraction K L` and
`c' : Contraction K' L'`, the biproduct complex `K ⊞ K'` contracts onto `L ⊞ L'` via diagonal
inclusion, diagonal projection, and diagonal degree-`(-1)` homotopy. -/
noncomputable def biprod (c : Contraction K L) (c' : Contraction K' L') :
    Contraction (K ⊞ K') (L ⊞ L') where
  incl := Limits.biprod.map c.incl c'.incl
  proj := Limits.biprod.map c.proj c'.proj
  homotopy :=
    (Cochain.ofHom Limits.biprod.fst).comp
        (c.homotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)))
        (zero_add (-1)) +
      (Cochain.ofHom Limits.biprod.snd).comp
        (c'.homotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)))
        (zero_add (-1))
  incl_comp_proj := by
    apply Limits.biprod.hom_ext' <;>
      simp [reassoc_of% c.incl_comp_proj, reassoc_of% c'.incl_comp_proj]
  δ_homotopy := by
    rw [δ_add, δ_ofHom_comp, δ_comp_ofHom, δ_ofHom_comp, δ_comp_ofHom,
      c.δ_homotopy, c'.δ_homotopy, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_add]
    congr 1
    apply Limits.biprod.hom_ext' <;> simp [comp_sub, sub_comp]

/-- The inclusion of the binary biproduct `c.biprod c'` is `biprod.map c.incl c'.incl`. -/
@[simp, grind =]
theorem biprod_incl (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').incl = Limits.biprod.map c.incl c'.incl :=
  (rfl)

/-- The projection of the binary biproduct `c.biprod c'` is `biprod.map c.proj c'.proj`. -/
@[simp, grind =]
theorem biprod_proj (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').proj = Limits.biprod.map c.proj c'.proj :=
  (rfl)

/-- The degree-`(-1)` diagonal homotopy of the binary biproduct `c.biprod c'`. -/
@[simp, grind =]
theorem biprod_homotopy (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').homotopy =
      (Cochain.ofHom Limits.biprod.fst).comp
          (c.homotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)))
          (zero_add (-1)) +
        (Cochain.ofHom Limits.biprod.snd).comp
          (c'.homotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)))
          (zero_add (-1)) :=
  (rfl)

/-- The idempotent of the binary biproduct `c.biprod c'` is `biprod.map c.idem c'.idem`. -/
@[simp, grind =]
theorem idem_biprod (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').idem = Limits.biprod.map c.idem c'.idem := by
  rw [idem_def, biprod_proj, biprod_incl]
  apply Limits.biprod.hom_ext' <;> simp [idem_def, Category.assoc]

/-- The complementary idempotent of `c.biprod c'` is `biprod.map c.idemCompl c'.idemCompl`. -/
@[simp, grind =]
theorem idemCompl_biprod (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').idemCompl = Limits.biprod.map c.idemCompl c'.idemCompl := by
  rw [idemCompl_def, idem_biprod]
  apply Limits.biprod.hom_ext' <;> simp [idemCompl_def, comp_sub]

/-- Left composition of the biproduct homotopy `(c.biprod c').homotopy` with `biprod.inl`
intertwines with `c.homotopy`. -/
@[grind =]
theorem inl_comp_biprod_homotopy (c : Contraction K L) (c' : Contraction K' L') :
    (Cochain.ofHom (Limits.biprod.inl : K ⟶ K ⊞ K')).comp (c.biprod c').homotopy
      (zero_add (-1)) =
      c.homotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)) := by
  rw [biprod_homotopy, Cochain.comp_add,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    Limits.biprod.inl_fst, Cochain.id_comp,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    Limits.biprod.inl_snd, Cochain.ofHom_zero, Cochain.zero_comp, add_zero]

/-- Left composition of the biproduct homotopy `(c.biprod c').homotopy` with `biprod.inr`
intertwines with `c'.homotopy`. -/
@[grind =]
theorem inr_comp_biprod_homotopy (c : Contraction K L) (c' : Contraction K' L') :
    (Cochain.ofHom (Limits.biprod.inr : K' ⟶ K ⊞ K')).comp (c.biprod c').homotopy
      (zero_add (-1)) =
      c'.homotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)) := by
  rw [biprod_homotopy, Cochain.comp_add,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    Limits.biprod.inr_fst, Cochain.ofHom_zero, Cochain.zero_comp, zero_add,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    Limits.biprod.inr_snd, Cochain.id_comp]

/-- Right composition of the biproduct homotopy `(c.biprod c').homotopy` with `biprod.fst`
intertwines with `c.homotopy`. -/
@[grind =]
theorem biprod_homotopy_comp_fst (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').homotopy.comp (Cochain.ofHom (Limits.biprod.fst : K ⊞ K' ⟶ K))
      (add_zero (-1)) =
      (Cochain.ofHom Limits.biprod.fst).comp c.homotopy (zero_add (-1)) := by
  rw [biprod_homotopy, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain c.homotopy,
    ← Cochain.ofHom_comp, Limits.biprod.inl_fst, Cochain.comp_id,
    Cochain.comp_assoc_of_third_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain c'.homotopy,
    ← Cochain.ofHom_comp, Limits.biprod.inr_fst, Cochain.ofHom_zero,
    Cochain.comp_zero, Cochain.comp_zero, add_zero]

/-- Right composition of the biproduct homotopy `(c.biprod c').homotopy` with `biprod.snd`
intertwines with `c'.homotopy`. -/
@[grind =]
theorem biprod_homotopy_comp_snd (c : Contraction K L) (c' : Contraction K' L') :
    (c.biprod c').homotopy.comp (Cochain.ofHom (Limits.biprod.snd : K ⊞ K' ⟶ K'))
      (add_zero (-1)) =
      (Cochain.ofHom Limits.biprod.snd).comp c'.homotopy (zero_add (-1)) := by
  rw [biprod_homotopy, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain c.homotopy,
    ← Cochain.ofHom_comp, Limits.biprod.inl_snd, Cochain.ofHom_zero,
    Cochain.comp_zero, Cochain.comp_zero, zero_add,
    Cochain.comp_assoc_of_third_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain c'.homotopy,
    ← Cochain.ofHom_comp, Limits.biprod.inr_snd, Cochain.comp_id]

/-- The binary biproduct of identity weak cochain contractions is the identity contraction on
`K ⊞ K'`. -/
@[simp, grind =]
theorem biprod_refl (K K' : CochainComplex C ℤ) :
    (refl K).biprod (refl K') = refl (K ⊞ K') := by
  apply Contraction.ext
  · apply Limits.biprod.hom_ext' <;> simp
  · apply Limits.biprod.hom_ext' <;> simp
  · simp

end Biprod

end Contraction

namespace SpecialContraction

section Biprod

variable [HasBinaryBiproducts C]
variable {K L K' L' : CochainComplex C ℤ}

private theorem biprod_map_eq_sum {W X Y Z : CochainComplex C ℤ} (f : W ⟶ Y) (g : X ⟶ Z) :
    Limits.biprod.map f g =
      (Limits.biprod.fst : W ⊞ X ⟶ W) ≫ f ≫ (Limits.biprod.inl : Y ⟶ Y ⊞ Z) +
        (Limits.biprod.snd : W ⊞ X ⟶ X) ≫ g ≫ (Limits.biprod.inr : Z ⟶ Y ⊞ Z) := by
  apply Limits.biprod.hom_ext' <;> simp

/-- Binary biproduct of special cochain contractions: the diagonal biproduct of two special cochain
contractions is directly a special cochain contraction on `K ⊞ K'` and `L ⊞ L'`. -/
noncomputable def biprod (s : SpecialContraction K L) (s' : SpecialContraction K' L') :
    SpecialContraction (K ⊞ K') (L ⊞ L') where
  __ := s.toContraction.biprod s'.toContraction
  incl_comp_homotopy := by
    let p₁ : L ⊞ L' ⟶ L := Limits.biprod.fst
    let p₂ : L ⊞ L' ⟶ L' := Limits.biprod.snd
    let i₁ : K ⟶ K ⊞ K' := Limits.biprod.inl
    let i₂ : K' ⟶ K ⊞ K' := Limits.biprod.inr
    change (Cochain.ofHom (Limits.biprod.map s.incl s'.incl)).comp
      (s.toContraction.biprod s'.toContraction).homotopy (zero_add (-1)) = 0
    rw [biprod_map_eq_sum s.incl s'.incl, Cochain.ofHom_add, Cochain.add_comp]
    have h1 : (Cochain.ofHom (p₁ ≫ s.incl ≫ i₁)).comp
        (s.toContraction.biprod s'.toContraction).homotopy (zero_add (-1)) = 0 := by
      dsimp only [p₁, i₁]
      rw [Cochain.ofHom_comp, Cochain.ofHom_comp,
        Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s.incl),
        Contraction.inl_comp_biprod_homotopy,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s.incl),
        s.incl_comp_homotopy, Cochain.zero_comp, Cochain.comp_zero]
    have h2 : (Cochain.ofHom (p₂ ≫ s'.incl ≫ i₂)).comp
        (s.toContraction.biprod s'.toContraction).homotopy (zero_add (-1)) = 0 := by
      dsimp only [p₂, i₂]
      rw [Cochain.ofHom_comp, Cochain.ofHom_comp,
        Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s'.incl),
        Contraction.inr_comp_biprod_homotopy,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s'.incl),
        s'.incl_comp_homotopy, Cochain.zero_comp, Cochain.comp_zero]
    exact by rw [h1, h2, add_zero]
  homotopy_comp_proj := by
    let p₁ : K ⊞ K' ⟶ K := Limits.biprod.fst
    let p₂ : K ⊞ K' ⟶ K' := Limits.biprod.snd
    let i₁ : L ⟶ L ⊞ L' := Limits.biprod.inl
    let i₂ : L' ⟶ L ⊞ L' := Limits.biprod.inr
    change (s.toContraction.biprod s'.toContraction).homotopy.comp
      (Cochain.ofHom (Limits.biprod.map s.proj s'.proj)) (add_zero (-1)) = 0
    rw [biprod_map_eq_sum s.proj s'.proj, Cochain.ofHom_add, Cochain.comp_add]
    have h1 : (s.toContraction.biprod s'.toContraction).homotopy.comp
        (Cochain.ofHom (p₁ ≫ s.proj ≫ i₁)) (add_zero (-1)) = 0 := by
      dsimp only [p₁, i₁]
      rw [Cochain.ofHom_comp, Cochain.ofHom_comp,
        ← Cochain.comp_assoc_of_second_is_zero_cochain,
        Contraction.biprod_homotopy_comp_fst,
        Cochain.comp_assoc_of_first_is_zero_cochain,
        ← Cochain.comp_assoc_of_third_is_zero_cochain s.homotopy,
        s.homotopy_comp_proj, Cochain.zero_comp, Cochain.comp_zero]
    have h2 : (s.toContraction.biprod s'.toContraction).homotopy.comp
        (Cochain.ofHom (p₂ ≫ s'.proj ≫ i₂)) (add_zero (-1)) = 0 := by
      dsimp only [p₂, i₂]
      rw [Cochain.ofHom_comp, Cochain.ofHom_comp,
        ← Cochain.comp_assoc_of_second_is_zero_cochain,
        Contraction.biprod_homotopy_comp_snd,
        Cochain.comp_assoc_of_first_is_zero_cochain,
        ← Cochain.comp_assoc_of_third_is_zero_cochain s'.homotopy,
        s'.homotopy_comp_proj, Cochain.zero_comp, Cochain.comp_zero]
    exact by rw [h1, h2, add_zero]
  homotopy_comp_homotopy := by
    let u : Cochain (K ⊞ K') (K ⊞ K') (-1) :=
      (Cochain.ofHom Limits.biprod.fst).comp
        (s.homotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)))
        (zero_add (-1))
    let v : Cochain (K ⊞ K') (K ⊞ K') (-1) :=
      (Cochain.ofHom Limits.biprod.snd).comp
        (s'.homotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)))
        (zero_add (-1))
    change (u + v).comp (u + v) (by lia : (-1 : ℤ) + (-1) = -2) = 0
    have huu : u.comp u (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [u]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom Limits.biprod.inl),
        ← Cochain.ofHom_comp, Limits.biprod.inl_fst, Cochain.id_comp,
        ← Cochain.comp_assoc s.homotopy s.homotopy (Cochain.ofHom Limits.biprod.inl)
          (by lia : (-1 : ℤ) + (-1) = -2) (add_zero (-1)) (by lia),
        s.homotopy_comp_homotopy, Cochain.zero_comp, Cochain.comp_zero]
    have huv : u.comp v (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [u, v]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom Limits.biprod.inl),
        ← Cochain.ofHom_comp, Limits.biprod.inl_snd, Cochain.ofHom_zero,
        Cochain.zero_comp, Cochain.comp_zero, Cochain.comp_zero]
    have hvu : v.comp u (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [u, v]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom Limits.biprod.inr),
        ← Cochain.ofHom_comp, Limits.biprod.inr_fst, Cochain.ofHom_zero,
        Cochain.zero_comp, Cochain.comp_zero, Cochain.comp_zero]
    have hvv : v.comp v (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [v]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom Limits.biprod.inr),
        ← Cochain.ofHom_comp, Limits.biprod.inr_snd, Cochain.id_comp,
        ← Cochain.comp_assoc s'.homotopy s'.homotopy (Cochain.ofHom Limits.biprod.inr)
          (by lia : (-1 : ℤ) + (-1) = -2) (add_zero (-1)) (by lia),
        s'.homotopy_comp_homotopy, Cochain.zero_comp, Cochain.comp_zero]
    rw [Cochain.add_comp, Cochain.comp_add, Cochain.comp_add,
      huu, huv, hvu, hvv, add_zero, add_zero]

/-- The underlying weak contraction of `SpecialContraction.biprod s s'` is
`s.toContraction.biprod s'.toContraction`. -/
@[simp, grind =]
theorem toContraction_biprod (s : SpecialContraction K L) (s' : SpecialContraction K' L') :
    (s.biprod s').toContraction = s.toContraction.biprod s'.toContraction :=
  (rfl)

/-- The inclusion of `SpecialContraction.biprod s s'` is `biprod.map s.incl s'.incl`. -/
@[grind =]
theorem biprod_incl (s : SpecialContraction K L) (s' : SpecialContraction K' L') :
    (s.biprod s').incl = Limits.biprod.map s.incl s'.incl :=
  (rfl)

/-- The projection of `SpecialContraction.biprod s s'` is `biprod.map s.proj s'.proj`. -/
@[grind =]
theorem biprod_proj (s : SpecialContraction K L) (s' : SpecialContraction K' L') :
    (s.biprod s').proj = Limits.biprod.map s.proj s'.proj :=
  (rfl)

/-- The degree-`(-1)` diagonal homotopy of `SpecialContraction.biprod s s'`. -/
@[grind =]
theorem biprod_homotopy (s : SpecialContraction K L) (s' : SpecialContraction K' L') :
    (s.biprod s').homotopy =
      (Cochain.ofHom Limits.biprod.fst).comp
          (s.homotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)))
          (zero_add (-1)) +
        (Cochain.ofHom Limits.biprod.snd).comp
          (s'.homotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)))
          (zero_add (-1)) :=
  (rfl)

/-- The binary biproduct of identity special cochain contractions is the identity special
contraction on `K ⊞ K'`. -/
@[simp, grind =]
theorem biprod_refl (K K' : CochainComplex C ℤ) :
    (refl K).biprod (refl K') = refl (K ⊞ K') := by
  apply ext_toContraction
  simpa only [toContraction_biprod, toContraction_refl] using Contraction.biprod_refl K K'

end Biprod

end SpecialContraction

end Calculus

end TauCeti
