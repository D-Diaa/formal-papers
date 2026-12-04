module

public import TauCeti.Algebra.Homology.Contraction.Basic

/-!
# Identity, Vertical Composition, and Isomorphism Contractions of Cochain Complexes

This module develops the foundational categorical calculus of weak cochain contractions
(`TauCeti.Contraction`) and special cochain contractions (`TauCeti.SpecialContraction`, i.e.,
strong deformation retracts) on `ℤ`-indexed cochain complexes in preadditive categories, extending
`TauCeti.Algebra.Homology.Contraction.Basic`:

1. **Identity and vertical composition** (`TauCeti.Contraction.refl`, `TauCeti.Contraction.trans`,
   `TauCeti.SpecialContraction.trans`): identity contractions, vertical composition of weak
   contractions with homotopy `h₁ + ofHom(p₁) · h₂ · ofHom(i₁)`, direct closure of special
   contractions under vertical composition without re-normalization, associativity, two-sided unit
   laws, and compatibility with idempotents and underlying homotopy equivalences.
2. **Special contractions from complex isomorphisms** (`TauCeti.SpecialContraction.ofIso`,
   `TauCeti.Contraction.ofIso`): every isomorphism `e : K ≅ L` induces the special contraction
   `(e.inv, e.hom, 0)` functorially with respect to `Iso.refl` and `Iso.trans`.

## Main declarations

- `TauCeti.SpecialContraction.ext_toContraction`: extensionality for special contractions via their
  underlying weak contractions.
- `TauCeti.Contraction.refl`, `TauCeti.Contraction.trans`, `TauCeti.SpecialContraction.trans`:
  identity and vertical composition of weak and special cochain contractions, with
  `TauCeti.Contraction.trans_assoc`, `TauCeti.Contraction.refl_trans`,
  `TauCeti.Contraction.trans_refl`, `TauCeti.SpecialContraction.trans_assoc`,
  `TauCeti.SpecialContraction.refl_trans`, `TauCeti.SpecialContraction.trans_refl`.
- `TauCeti.SpecialContraction.ofIso`, `TauCeti.Contraction.ofIso`,
  `TauCeti.SpecialContraction.ofIso_refl`, `TauCeti.SpecialContraction.ofIso_trans`,
  `TauCeti.Contraction.normalize_ofIso`: contractions induced by isomorphisms of cochain complexes.
-/

public section

open CategoryTheory Category Preadditive CochainComplex CochainComplex.HomComplex

universe v u

namespace TauCeti

section Calculus

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Two special cochain contractions are equal whenever their underlying weak contractions agree. -/
theorem SpecialContraction.ext_toContraction {K L : CochainComplex C ℤ}
    {s₁ s₂ : SpecialContraction K L} (h : s₁.toContraction = s₂.toContraction) : s₁ = s₂ :=
  SpecialContraction.ext (congrArg Contraction.incl h) (congrArg Contraction.proj h)
    (congrArg Contraction.homotopy h)

/-! ### Part 1: Identity and vertical composition of cochain contractions -/

namespace Contraction

/-- The identity cochain contraction of a cochain complex `K` onto itself, with identity inclusion
and projection and zero degree-`(-1)` homotopy. -/
def refl (K : CochainComplex C ℤ) : Contraction K K :=
  (SpecialContraction.refl K).toContraction

/-- Defining equation for `Contraction.refl`. -/
theorem refl_def (K : CochainComplex C ℤ) :
    refl K = (SpecialContraction.refl K).toContraction :=
  (rfl)

/-- The inclusion of the identity cochain contraction on `K` is `𝟙 K`. -/
@[simp, grind =]
theorem refl_incl (K : CochainComplex C ℤ) : (refl K).incl = 𝟙 K := by
  simp [refl]

/-- The projection of the identity cochain contraction on `K` is `𝟙 K`. -/
@[simp, grind =]
theorem refl_proj (K : CochainComplex C ℤ) : (refl K).proj = 𝟙 K := by
  simp [refl]

/-- The homotopy of the identity cochain contraction on `K` is `0`. -/
@[simp, grind =]
theorem refl_homotopy (K : CochainComplex C ℤ) : (refl K).homotopy = 0 := by
  simp [refl]

/-- The idempotent of the identity cochain contraction on `K` is `𝟙 K`. -/
@[simp, grind =]
theorem idem_refl (K : CochainComplex C ℤ) : (refl K).idem = 𝟙 K := by
  rw [idem_def, refl_proj, refl_incl, id_comp]

/-- The complementary idempotent of the identity cochain contraction on `K` is `0`. -/
@[simp, grind =]
theorem idemCompl_refl (K : CochainComplex C ℤ) : (refl K).idemCompl = 0 := by
  rw [idemCompl_def, idem_refl, sub_self]

/-- Normalizing the identity weak cochain contraction yields the identity special contraction. -/
@[simp, grind =]
theorem normalize_refl (K : CochainComplex C ℤ) :
    (refl K).normalize = SpecialContraction.refl K :=
  (SpecialContraction.refl K).normalize_toContraction

section Trans

variable {K L M N : CochainComplex C ℤ}

/-- Vertical composition of cochain contractions: given `c₁ : Contraction K L` and
`c₂ : Contraction L M`, the composite contraction of `K` onto `M` has inclusion
`c₂.incl ≫ c₁.incl`, projection `c₁.proj ≫ c₂.proj`, and degree-`(-1)` homotopy
`c₁.homotopy + ofHom(c₁.proj) · c₂.homotopy · ofHom(c₁.incl)`. -/
def trans (c₁ : Contraction K L) (c₂ : Contraction L M) : Contraction K M where
  incl := c₂.incl ≫ c₁.incl
  proj := c₁.proj ≫ c₂.proj
  homotopy :=
    c₁.homotopy +
      (Cochain.ofHom c₁.proj).comp
        (c₂.homotopy.comp (Cochain.ofHom c₁.incl) (add_zero (-1)))
        (zero_add (-1))
  incl_comp_proj := by
    rw [assoc, ← assoc c₁.incl, c₁.incl_comp_proj, id_comp, c₂.incl_comp_proj]
  δ_homotopy := by
    rw [δ_add, δ_ofHom_comp, δ_comp_ofHom, c₁.δ_homotopy, c₂.δ_homotopy,
      Cochain.ofHom_sub, Cochain.ofHom_sub, Cochain.sub_comp, Cochain.comp_sub,
      Cochain.id_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp,
      Cochain.ofHom_sub, assoc, assoc]
    abel

/-- The inclusion of the vertical composite `c₁.trans c₂` is `c₂.incl ≫ c₁.incl`. -/
@[simp, grind =]
theorem trans_incl (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).incl = c₂.incl ≫ c₁.incl :=
  (rfl)

/-- The projection of the vertical composite `c₁.trans c₂` is `c₁.proj ≫ c₂.proj`. -/
@[simp, grind =]
theorem trans_proj (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).proj = c₁.proj ≫ c₂.proj :=
  (rfl)

/-- The degree-`(-1)` homotopy of the vertical composite `c₁.trans c₂`. -/
@[simp, grind =]
theorem trans_homotopy (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).homotopy =
      c₁.homotopy +
        (Cochain.ofHom c₁.proj).comp
          (c₂.homotopy.comp (Cochain.ofHom c₁.incl) (add_zero (-1)))
          (zero_add (-1)) :=
  (rfl)

/-- The idempotent of the vertical composite `c₁.trans c₂` is `c₁.proj ≫ c₂.idem ≫ c₁.incl`. -/
@[simp, grind =]
theorem idem_trans (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).idem = c₁.proj ≫ c₂.idem ≫ c₁.incl := by
  rw [idem_def, idem_def, trans_proj, trans_incl, assoc, assoc]

/-- The complementary idempotent of the vertical composite `c₁.trans c₂` decomposes as
`c₁.idemCompl + c₁.proj ≫ c₂.idemCompl ≫ c₁.incl`. -/
theorem idemCompl_trans (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).idemCompl = c₁.idemCompl + c₁.proj ≫ c₂.idemCompl ≫ c₁.incl := by
  simp only [idemCompl_def, idem_def, trans_proj, trans_incl, sub_comp, comp_sub, id_comp, assoc]
  abel

/-- Vertical composition of cochain contractions is associative. -/
@[simp, grind =]
theorem trans_assoc (c₁ : Contraction K L) (c₂ : Contraction L M) (c₃ : Contraction M N) :
    (c₁.trans c₂).trans c₃ = c₁.trans (c₂.trans c₃) := by
  apply Contraction.ext
  · exact (assoc c₃.incl c₂.incl c₁.incl).symm
  · exact assoc c₁.proj c₂.proj c₃.proj
  · simp only [trans_homotopy, trans_proj, trans_incl, Cochain.ofHom_comp, Cochain.comp_add,
      Cochain.add_comp, Cochain.comp_assoc_of_first_is_zero_cochain,
      Cochain.comp_assoc_of_third_is_zero_cochain, add_assoc]

/-- Left identity law for vertical composition of cochain contractions. -/
@[simp, grind =]
theorem refl_trans (c : Contraction K L) : (refl K).trans c = c := by
  apply Contraction.ext <;> simp

/-- Right identity law for vertical composition of cochain contractions. -/
@[simp, grind =]
theorem trans_refl (c : Contraction K L) : c.trans (refl L) = c := by
  apply Contraction.ext <;> simp

/-- Forward morphism of the homotopy equivalence associated to the vertical composite
`c₁.trans c₂`. -/
@[grind =]
theorem homotopyEquiv_trans_hom (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).homotopyEquiv.hom = c₂.homotopyEquiv.hom ≫ c₁.homotopyEquiv.hom := by
  simp

/-- Inverse morphism of the homotopy equivalence associated to the vertical composite
`c₁.trans c₂`. -/
@[grind =]
theorem homotopyEquiv_trans_inv (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).homotopyEquiv.inv = c₁.homotopyEquiv.inv ≫ c₂.homotopyEquiv.inv := by
  simp

end Trans

end Contraction

namespace SpecialContraction

/-- The underlying weak contraction of `SpecialContraction.refl K` is `Contraction.refl K`. -/
@[simp, grind =]
theorem toContraction_refl (K : CochainComplex C ℤ) :
    (refl K).toContraction = Contraction.refl K :=
  (rfl)

section Trans

variable {K L M N : CochainComplex C ℤ}

/-- Vertical composition of special cochain contractions: the composite weak contraction of two
special cochain contractions satisfies all three annihilation side conditions directly, without
re-normalization. -/
def trans (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    SpecialContraction K M where
  __ := s₁.toContraction.trans s₂.toContraction
  incl_comp_homotopy := by
    change (Cochain.ofHom (s₂.incl ≫ s₁.incl)).comp
      (s₁.homotopy +
        (Cochain.ofHom s₁.proj).comp
          (s₂.homotopy.comp (Cochain.ofHom s₁.incl) (add_zero (-1)))
          (zero_add (-1)))
      (zero_add (-1)) = 0
    rw [Cochain.comp_add, Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain,
      s₁.incl_comp_homotopy, Cochain.comp_zero, zero_add,
      Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s₁.incl),
      ← Cochain.ofHom_comp, s₁.incl_comp_proj, Cochain.id_comp,
      ← Cochain.comp_assoc_of_first_is_zero_cochain, s₂.incl_comp_homotopy, Cochain.zero_comp]
  homotopy_comp_proj := by
    change (s₁.homotopy +
        (Cochain.ofHom s₁.proj).comp
          (s₂.homotopy.comp (Cochain.ofHom s₁.incl) (add_zero (-1)))
          (zero_add (-1))).comp
      (Cochain.ofHom (s₁.proj ≫ s₂.proj)) (add_zero (-1)) = 0
    rw [Cochain.add_comp, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain,
      s₁.homotopy_comp_proj, Cochain.zero_comp, zero_add,
      Cochain.comp_assoc_of_first_is_zero_cochain,
      Cochain.comp_assoc_of_third_is_zero_cochain s₂.homotopy,
      ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s₁.incl),
      ← Cochain.ofHom_comp, s₁.incl_comp_proj, Cochain.id_comp,
      s₂.homotopy_comp_proj, Cochain.comp_zero]
  homotopy_comp_homotopy := by
    let t : Cochain K K (-1) :=
      (Cochain.ofHom s₁.proj).comp
        (s₂.homotopy.comp (Cochain.ofHom s₁.incl) (add_zero (-1)))
        (zero_add (-1))
    change (s₁.homotopy + t).comp (s₁.homotopy + t) (by lia : (-1 : ℤ) + (-1) = -2) = 0
    have ht1 : s₁.homotopy.comp t (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [t]
      rw [← Cochain.comp_assoc_of_second_is_zero_cochain, s₁.homotopy_comp_proj,
        Cochain.zero_comp]
    have ht2 : t.comp s₁.homotopy (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [t]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain, s₁.incl_comp_homotopy,
        Cochain.comp_zero, Cochain.comp_zero]
    have htt : t.comp t (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
      dsimp only [t]
      rw [Cochain.comp_assoc_of_first_is_zero_cochain,
        Cochain.comp_assoc_of_second_is_zero_cochain,
        ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom s₁.incl),
        ← Cochain.ofHom_comp, s₁.incl_comp_proj, Cochain.id_comp,
        ← Cochain.comp_assoc s₂.homotopy s₂.homotopy (Cochain.ofHom s₁.incl)
          (by lia : (-1 : ℤ) + (-1) = -2) (add_zero (-1)) (by lia),
        s₂.homotopy_comp_homotopy, Cochain.zero_comp, Cochain.comp_zero]
    rw [Cochain.add_comp, Cochain.comp_add, Cochain.comp_add,
      s₁.homotopy_comp_homotopy, ht1, ht2, htt, add_zero, add_zero]

/-- Underlying weak contraction of `SpecialContraction.trans`. -/
@[simp, grind =]
theorem toContraction_trans (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    (s₁.trans s₂).toContraction = s₁.toContraction.trans s₂.toContraction :=
  (rfl)

/-- The inclusion of the vertical composite `s₁.trans s₂` is `s₂.incl ≫ s₁.incl`. -/
@[grind =]
theorem trans_incl (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    (s₁.trans s₂).incl = s₂.incl ≫ s₁.incl :=
  (rfl)

/-- The projection of the vertical composite `s₁.trans s₂` is `s₁.proj ≫ s₂.proj`. -/
@[grind =]
theorem trans_proj (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    (s₁.trans s₂).proj = s₁.proj ≫ s₂.proj :=
  (rfl)

/-- The degree-`(-1)` homotopy of the vertical composite `s₁.trans s₂`. -/
@[grind =]
theorem trans_homotopy (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    (s₁.trans s₂).homotopy =
      s₁.homotopy +
        (Cochain.ofHom s₁.proj).comp
          (s₂.homotopy.comp (Cochain.ofHom s₁.incl) (add_zero (-1)))
          (zero_add (-1)) :=
  (rfl)

/-- Vertical composition of special cochain contractions is associative. -/
@[simp, grind =]
theorem trans_assoc (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M)
    (s₃ : SpecialContraction M N) :
    (s₁.trans s₂).trans s₃ = s₁.trans (s₂.trans s₃) :=
  ext_toContraction (Contraction.trans_assoc s₁.toContraction s₂.toContraction s₃.toContraction)

/-- Left identity law for vertical composition of special cochain contractions. -/
@[simp, grind =]
theorem refl_trans (s : SpecialContraction K L) : (refl K).trans s = s :=
  ext_toContraction (Contraction.refl_trans s.toContraction)

/-- Right identity law for vertical composition of special cochain contractions. -/
@[simp, grind =]
theorem trans_refl (s : SpecialContraction K L) : s.trans (refl L) = s :=
  ext_toContraction (Contraction.trans_refl s.toContraction)

end Trans

/-! ### Part 2: Special contractions from isomorphisms -/

section Iso

variable {K L M : CochainComplex C ℤ}

/-- Every isomorphism `e : K ≅ L` of cochain complexes induces a special cochain contraction of `K`
onto `L` with inclusion `e.inv`, projection `e.hom`, and zero homotopy. -/
def ofIso (e : K ≅ L) : SpecialContraction K L where
  incl := e.inv
  proj := e.hom
  homotopy := 0
  incl_comp_proj := e.inv_hom_id
  δ_homotopy := by simp [e.hom_inv_id]
  incl_comp_homotopy := by simp
  homotopy_comp_proj := by simp
  homotopy_comp_homotopy := by simp

/-- The inclusion of `SpecialContraction.ofIso e` is `e.inv`. -/
@[simp, grind =]
theorem ofIso_incl (e : K ≅ L) : (ofIso e).incl = e.inv :=
  (rfl)

/-- The projection of `SpecialContraction.ofIso e` is `e.hom`. -/
@[simp, grind =]
theorem ofIso_proj (e : K ≅ L) : (ofIso e).proj = e.hom :=
  (rfl)

/-- The homotopy of `SpecialContraction.ofIso e` is `0`. -/
@[simp, grind =]
theorem ofIso_homotopy (e : K ≅ L) : (ofIso e).homotopy = 0 :=
  (rfl)

/-- The identity isomorphism induces the identity special contraction. -/
@[simp, grind =]
theorem ofIso_refl (K : CochainComplex C ℤ) : ofIso (Iso.refl K) = refl K := by
  apply SpecialContraction.ext <;> simp

/-- Composition of complex isomorphisms corresponds to vertical composition of special cochain
contractions. -/
@[simp, grind =]
theorem ofIso_trans (e₁ : K ≅ L) (e₂ : L ≅ M) :
    ofIso (e₁ ≪≫ e₂) = (ofIso e₁).trans (ofIso e₂) := by
  apply SpecialContraction.ext <;> simp

end Iso

end SpecialContraction

namespace Contraction

section Iso

variable {K L M : CochainComplex C ℤ}

/-- The cochain contraction of `K` onto `L` induced by an isomorphism `e : K ≅ L`. -/
def ofIso (e : K ≅ L) : Contraction K L :=
  (SpecialContraction.ofIso e).toContraction

/-- Defining equation for `Contraction.ofIso`. -/
theorem ofIso_def (e : K ≅ L) : ofIso e = (SpecialContraction.ofIso e).toContraction :=
  (rfl)

/-- The inclusion of `Contraction.ofIso e` is `e.inv`. -/
@[simp, grind =]
theorem ofIso_incl (e : K ≅ L) : (ofIso e).incl = e.inv :=
  (rfl)

/-- The projection of `Contraction.ofIso e` is `e.hom`. -/
@[simp, grind =]
theorem ofIso_proj (e : K ≅ L) : (ofIso e).proj = e.hom :=
  (rfl)

/-- The homotopy of `Contraction.ofIso e` is `0`. -/
@[simp, grind =]
theorem ofIso_homotopy (e : K ≅ L) : (ofIso e).homotopy = 0 :=
  (rfl)

/-- The identity isomorphism induces the identity weak cochain contraction. -/
@[simp, grind =]
theorem ofIso_refl (K : CochainComplex C ℤ) : ofIso (Iso.refl K) = refl K := by
  apply Contraction.ext <;> simp

/-- Composition of complex isomorphisms corresponds to vertical composition of weak cochain
contractions. -/
@[simp, grind =]
theorem ofIso_trans (e₁ : K ≅ L) (e₂ : L ≅ M) :
    ofIso (e₁ ≪≫ e₂) = (ofIso e₁).trans (ofIso e₂) := by
  apply Contraction.ext <;> simp

/-- Normalizing `Contraction.ofIso e` recovers `SpecialContraction.ofIso e`. -/
@[simp, grind =]
theorem normalize_ofIso (e : K ≅ L) :
    (ofIso e).normalize = SpecialContraction.ofIso e :=
  (SpecialContraction.ofIso e).normalize_toContraction

end Iso

end Contraction

end Calculus

end TauCeti
