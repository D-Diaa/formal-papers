module

public import PaperLib.Algebra.Homology.CochainContraction.Basic

/-!
# Explicit GLS Normalization, Additive Functoriality, and Witnesses for Cochain Contractions

This module develops explicit closed-form Gugenheim–Lambe–Stasheff (GLS) normalization, degreewise
additive functoriality, and concrete `[Nontrivial]` separation witnesses for weak and special
cochain contractions on `ℤ`-indexed cochain complexes:

1. **Explicit Gugenheim–Lambe–Stasheff normalization** (`TauCeti.Contraction.reducedHomotopy`,
   `TauCeti.Contraction.normalizedHomotopy`, `TauCeti.Contraction.normalizedHomotopy_eq_sub`,
   `TauCeti.Contraction.glsNormalize`, `TauCeti.SpecialContraction.glsNormalize_toContraction`):
   `TauCeti.Contraction.normalize` keeps its internal two-stage homotopy formulas `private`,
   preventing external functoriality proofs; we expose the closed-form two-stage normalization
   `h₁ = ofHom(𝟙 - p ≫ i) · h · ofHom(𝟙 - p ≫ i)`, `h₂ = h₁ · d · h₁ = h₁ - d · (h₁ · h₁)` and
   prove idempotence on special contractions via `h · d · h = h`.
2. **Additive functoriality** (`TauCeti.Contraction.map`, `TauCeti.SpecialContraction.map`,
   `TauCeti.Contraction.glsNormalize_map`): prolongation of weak and special contractions along any
   additive functor `F : C ⥤ D`, preservation of identities, isomorphisms, and vertical
   compositions, and exact commutation `(c.map F).glsNormalize = c.glsNormalize.map F`.
3. **Concrete `[Nontrivial]` separation witnesses** (`TauCeti.Contraction.intTwoTermSpecial`,
   `TauCeti.Contraction.intFourTermWeak`): explicit cochain complexes over `ModuleCat ℤ` with
   `[Nontrivial]` terms exhibiting a special contraction with nonzero homotopy (`h ≠ 0`) and a weak
   contraction whose homotopy violates the square-zero side condition (`h · h ≠ 0`) before
   normalization.

## Main declarations

- `TauCeti.SpecialContraction.homotopy_comp_diff_comp_homotopy`: identity `h · d · h = h` for
  special cochain contractions.
- `TauCeti.Contraction.reducedHomotopy`, `TauCeti.Contraction.normalizedHomotopy`,
  `TauCeti.Contraction.normalizedHomotopy_eq_sub`, `TauCeti.Contraction.glsNormalize`,
  `TauCeti.SpecialContraction.glsNormalize_toContraction`: explicit closed-form Gugenheim–Lambe–
  Stasheff normalization `h₂ = h₁ · d · h₁ = h₁ - d · (h₁ · h₁)` and its retraction law on
  special contractions.
- `TauCeti.Contraction.map`, `TauCeti.SpecialContraction.map`,
  `TauCeti.Contraction.map_refl`, `TauCeti.Contraction.map_ofIso`,
  `TauCeti.Contraction.map_trans`, `TauCeti.SpecialContraction.map_refl`,
  `TauCeti.SpecialContraction.map_ofIso`, `TauCeti.SpecialContraction.map_trans`,
  `TauCeti.Contraction.reducedHomotopy_map`, `TauCeti.Contraction.normalizedHomotopy_map`,
  `TauCeti.Contraction.glsNormalize_map`, `TauCeti.SpecialContraction.normalize_map_toContraction`:
  additive functoriality and commutation with normalization.
- `TauCeti.Contraction.intTwoTermComplex`, `TauCeti.Contraction.intZeroComplex`,
  `TauCeti.Contraction.intTwoTermSpecial`, `TauCeti.Contraction.intFourTermComplex`,
  `TauCeti.Contraction.intFourTermWeak`,
  `TauCeti.Contraction.exists_nontrivial_specialContraction_homotopy_ne_zero`,
  `TauCeti.Contraction.exists_nontrivial_contraction_homotopy_sq_ne_zero`: concrete `[Nontrivial]`
  witnesses over `ModuleCat ℤ`.
-/

public section

open CategoryTheory Category Limits Preadditive CochainComplex CochainComplex.HomComplex

universe v v' u u'

namespace TauCeti

section Calculus

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### Explicit Gugenheim–Lambe–Stasheff normalization and additive functoriality -/

namespace SpecialContraction

variable {K L : CochainComplex C ℤ}

/-- In any special cochain contraction, composing the homotopy with the differential cochain and the
homotopy again recovers the homotopy: `h · d · h = h`. -/
@[simp, grind =]
theorem homotopy_comp_diff_comp_homotopy (s : SpecialContraction K L) :
    s.homotopy.comp
      ((Cochain.diff K).comp s.homotopy (by lia : (1 : ℤ) + (-1) = 0))
      (add_zero (-1)) = s.homotopy := by
  have hd := s.δ_homotopy
  rw [δ_eq_comp_diff_add_diff_comp (-1) 0 (by lia)] at hd
  simp only [Int.negOnePow_zero, one_smul] at hd
  have hmul := congrArg
    (fun z : Cochain K K 0 ↦ s.homotopy.comp z (add_zero (-1))) hd
  rw [Cochain.comp_add, Cochain.ofHom_sub, Cochain.comp_sub, Cochain.comp_id,
    Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
    s.homotopy_comp_proj, Cochain.zero_comp, sub_zero] at hmul
  have hfirst : s.homotopy.comp
      (s.homotopy.comp (Cochain.diff K) (by lia : (-1 : ℤ) + 1 = 0))
      (add_zero (-1)) = 0 := by
    rw [← Cochain.comp_assoc s.homotopy s.homotopy (Cochain.diff K)
        (by lia : (-1 : ℤ) + (-1) = -2) (by lia : (-1 : ℤ) + 1 = 0) (by lia),
      s.homotopy_comp_homotopy, Cochain.zero_comp]
  simpa only [hfirst, zero_add] using hmul

end SpecialContraction

namespace Contraction

section ExplicitNormalization

variable {K L : CochainComplex C ℤ} (c : Contraction K L)

/-- First-stage reduced homotopy
`h₁ = ofHom(𝟙 K - c.proj ≫ c.incl) · h · ofHom(𝟙 K - c.proj ≫ c.incl)`
of a cochain contraction `c`, satisfying left and right annihilation against `c.incl` and
`c.proj`. -/
def reducedHomotopy : Cochain K K (-1) :=
  (Cochain.ofHom c.idemCompl).comp
    (c.homotopy.comp (Cochain.ofHom c.idemCompl) (add_zero (-1)))
    (zero_add (-1))

/-- Defining formula for `Contraction.reducedHomotopy`. -/
theorem reducedHomotopy_def :
    c.reducedHomotopy =
      (Cochain.ofHom c.idemCompl).comp
        (c.homotopy.comp (Cochain.ofHom c.idemCompl) (add_zero (-1)))
        (zero_add (-1)) :=
  (rfl)

/-- The explicit Gugenheim–Lambe–Stasheff normalized degree-`(-1)` homotopy `(Ψ · h · Ψ) · d ·
(Ψ · h · Ψ)` of a cochain contraction `c`, where `Ψ = c.idemCompl = 𝟙 K - c.proj ≫ c.incl` and `d`
is `Cochain.diff K`. -/
def normalizedHomotopy : Cochain K K (-1) :=
  c.reducedHomotopy.comp
    ((Cochain.diff K).comp c.reducedHomotopy (by lia : (1 : ℤ) + (-1) = 0))
    (add_zero (-1))

/-- Defining formula for `Contraction.normalizedHomotopy`. -/
theorem normalizedHomotopy_def :
    c.normalizedHomotopy =
      let h₁ : Cochain K K (-1) :=
        (Cochain.ofHom c.idemCompl).comp
          (c.homotopy.comp (Cochain.ofHom c.idemCompl) (add_zero (-1)))
          (zero_add (-1))
      h₁.comp ((Cochain.diff K).comp h₁ (by lia : (1 : ℤ) + (-1) = 0)) (add_zero (-1)) :=
  (rfl)

private theorem idemCompl_comp_reducedHomotopy :
    (Cochain.ofHom c.idemCompl).comp c.reducedHomotopy (zero_add (-1)) = c.reducedHomotopy := by
  dsimp only [reducedHomotopy]
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    c.idemCompl_comp_idemCompl]

private theorem reducedHomotopy_comp_idemCompl :
    c.reducedHomotopy.comp (Cochain.ofHom c.idemCompl) (add_zero (-1)) = c.reducedHomotopy := by
  dsimp only [reducedHomotopy]
  rw [Cochain.comp_assoc_of_first_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp,
    c.idemCompl_comp_idemCompl]

private theorem incl_comp_reducedHomotopy :
    (Cochain.ofHom c.incl).comp c.reducedHomotopy (zero_add (-1)) = 0 := by
  dsimp only [reducedHomotopy]
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
    c.incl_comp_idemCompl, Cochain.ofHom_zero, Cochain.zero_comp]

private theorem reducedHomotopy_comp_proj :
    c.reducedHomotopy.comp (Cochain.ofHom c.proj) (add_zero (-1)) = 0 := by
  dsimp only [reducedHomotopy]
  rw [Cochain.comp_assoc_of_first_is_zero_cochain,
    Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp,
    c.idemCompl_comp_proj, Cochain.ofHom_zero, Cochain.comp_zero, Cochain.comp_zero]

private theorem δ_reducedHomotopy : δ (-1) 0 c.reducedHomotopy = Cochain.ofHom c.idemCompl := by
  dsimp only [reducedHomotopy]
  rw [δ_ofHom_comp, δ_comp_ofHom, c.δ_homotopy, ← idem_def, ← idemCompl_def,
    ← Cochain.ofHom_comp, c.idemCompl_comp_idemCompl,
    ← Cochain.ofHom_comp, c.idemCompl_comp_idemCompl]

/-- Equivalent cocycle-perturbation form `h₂ = h₁ - d_K · (h₁ · h₁)` of the second-stage
normalized homotopy `h₂ = h₁ · d_K · h₁`. -/
theorem normalizedHomotopy_eq_sub :
    c.normalizedHomotopy =
      c.reducedHomotopy -
        (Cochain.diff K).comp
          (c.reducedHomotopy.comp c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2))
          (by lia : (1 : ℤ) + (-2) = -1) := by
  have h₁_diff : c.reducedHomotopy.comp (Cochain.diff K) (by lia : (-1 : ℤ) + 1 = 0) =
      Cochain.ofHom c.idemCompl -
        (Cochain.diff K).comp c.reducedHomotopy (by lia : (1 : ℤ) + (-1) = 0) := by
    have hd := c.δ_reducedHomotopy
    rw [δ_eq_comp_diff_add_diff_comp (-1) 0 (by lia)] at hd
    simp only [Int.negOnePow_zero, one_smul] at hd
    rw [← hd]
    abel
  dsimp only [normalizedHomotopy]
  rw [← Cochain.comp_assoc c.reducedHomotopy (Cochain.diff K) c.reducedHomotopy
      (by lia : (-1 : ℤ) + 1 = 0) (by lia : (1 : ℤ) + (-1) = 0) (by lia),
    h₁_diff, Cochain.sub_comp, c.idemCompl_comp_reducedHomotopy,
    Cochain.comp_assoc (Cochain.diff K) c.reducedHomotopy c.reducedHomotopy
      (by lia : (1 : ℤ) + (-1) = 0) (by lia : (-1 : ℤ) + (-1) = -2) (by lia)]

private theorem δ_reducedHomotopy_sq :
    δ (-2) (-1) (c.reducedHomotopy.comp c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2)) = 0 := by
  rw [δ_comp c.reducedHomotopy c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2)
      0 0 (-1) (by lia) (by lia) (by lia),
    c.δ_reducedHomotopy, c.reducedHomotopy_comp_idemCompl, c.idemCompl_comp_reducedHomotopy]
  simp

/-- Explicit Gugenheim–Lambe–Stasheff normalization of a weak cochain contraction into a special
cochain contraction, retaining `c.incl` and `c.proj` and installing `c.normalizedHomotopy`. -/
def glsNormalize : SpecialContraction K L where
  incl := c.incl
  proj := c.proj
  homotopy := c.normalizedHomotopy
  incl_comp_proj := c.incl_comp_proj
  δ_homotopy := by
    have hd : δ 1 2 (Cochain.diff K) = 0 := by simpa using (Cocycle.diff K).δ_eq_zero 2
    rw [c.normalizedHomotopy_eq_sub, δ_sub,
      δ_comp (Cochain.diff K)
        (c.reducedHomotopy.comp c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2))
        (by lia : (1 : ℤ) + (-2) = -1) 2 (-1) 0 (by lia) (by lia) (by lia),
      c.δ_reducedHomotopy_sq, hd, Cochain.comp_zero, Cochain.zero_comp, smul_zero,
      add_zero, sub_zero, c.δ_reducedHomotopy, idemCompl_def, idem_def]
  incl_comp_homotopy := by
    dsimp only [normalizedHomotopy]
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain, c.incl_comp_reducedHomotopy,
      Cochain.zero_comp]
  homotopy_comp_proj := by
    dsimp only [normalizedHomotopy]
    rw [Cochain.comp_assoc_of_third_is_zero_cochain,
      Cochain.comp_assoc_of_third_is_zero_cochain, c.reducedHomotopy_comp_proj,
      Cochain.comp_zero, Cochain.comp_zero]
  homotopy_comp_homotopy := by
    let sq := c.reducedHomotopy.comp c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2)
    have hsq_diff : sq.comp (Cochain.diff K) (by lia : (-2 : ℤ) + 1 = -1) =
        (Cochain.diff K).comp sq (by lia : (1 : ℤ) + (-2) = -1) := by
      have hd := c.δ_reducedHomotopy_sq
      rw [δ_eq_comp_diff_add_diff_comp (-2) (-1) (by lia)] at hd
      simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] at hd
      rwa [← sub_eq_add_neg, sub_eq_zero] at hd
    have key : (Cochain.diff K).comp
        (sq.comp (Cochain.diff K) (by lia : (-2 : ℤ) + 1 = -1))
        (by lia : (1 : ℤ) + (-1) = 0) = 0 := by
      rw [hsq_diff,
        ← Cochain.comp_assoc (Cochain.diff K) (Cochain.diff K) sq
          (by lia : (1 : ℤ) + 1 = 2) (by lia : (1 : ℤ) + (-2) = -1) (by lia),
        diff_comp_diff, Cochain.zero_comp]
    have step : c.reducedHomotopy.comp c.normalizedHomotopy (by lia : (-1 : ℤ) + (-1) = -2) =
        (sq.comp (Cochain.diff K) (by lia : (-2 : ℤ) + 1 = -1)).comp
          c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2) := by
      dsimp only [normalizedHomotopy, sq]
      rw [← Cochain.comp_assoc c.reducedHomotopy c.reducedHomotopy
          ((Cochain.diff K).comp c.reducedHomotopy (by lia : (1 : ℤ) + (-1) = 0))
          (by lia : (-1 : ℤ) + (-1) = -2) (add_zero (-1)) (by lia),
        ← Cochain.comp_assoc
          (c.reducedHomotopy.comp c.reducedHomotopy (by lia : (-1 : ℤ) + (-1) = -2))
          (Cochain.diff K) c.reducedHomotopy
          (by lia : (-2 : ℤ) + 1 = -1) (by lia : (1 : ℤ) + (-1) = 0) (by lia)]
    nth_rewrite 1 [normalizedHomotopy]
    rw [Cochain.comp_assoc c.reducedHomotopy
        ((Cochain.diff K).comp c.reducedHomotopy (by lia : (1 : ℤ) + (-1) = 0))
        c.normalizedHomotopy (add_zero (-1)) (zero_add (-1)) (by lia),
      Cochain.comp_assoc (Cochain.diff K) c.reducedHomotopy c.normalizedHomotopy
        (by lia : (1 : ℤ) + (-1) = 0) (by lia : (-1 : ℤ) + (-1) = -2) (by lia),
      step,
      ← Cochain.comp_assoc (Cochain.diff K)
        (sq.comp (Cochain.diff K) (by lia : (-2 : ℤ) + 1 = -1)) c.reducedHomotopy
        (by lia : (1 : ℤ) + (-1) = 0) (by lia : (-1 : ℤ) + (-1) = -2) (by lia),
      key, Cochain.zero_comp, Cochain.comp_zero]

/-- The inclusion of `c.glsNormalize` is `c.incl`. -/
@[simp, grind =]
theorem glsNormalize_incl : c.glsNormalize.incl = c.incl :=
  (rfl)

/-- The projection of `c.glsNormalize` is `c.proj`. -/
@[simp, grind =]
theorem glsNormalize_proj : c.glsNormalize.proj = c.proj :=
  (rfl)

/-- The homotopy of `c.glsNormalize` is `c.normalizedHomotopy`. -/
@[simp, grind =]
theorem glsNormalize_homotopy : c.glsNormalize.homotopy = c.normalizedHomotopy :=
  (rfl)

end ExplicitNormalization

end Contraction

namespace SpecialContraction

variable {K L : CochainComplex C ℤ}

/-- Explicit Gugenheim–Lambe–Stasheff normalization acts as the identity on any already special
cochain contraction. -/
@[simp, grind =]
theorem glsNormalize_toContraction (s : SpecialContraction K L) :
    s.toContraction.glsNormalize = s := by
  apply SpecialContraction.ext
  · rfl
  · rfl
  · simp only [Contraction.glsNormalize_homotopy, Contraction.normalizedHomotopy_def,
      s.homotopy_comp_idemCompl, s.idemCompl_comp_homotopy,
      s.homotopy_comp_diff_comp_homotopy]

end SpecialContraction

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

private theorem map_diff (K : CochainComplex C ℤ) :
    (Cochain.diff K).map F = Cochain.diff ((F.mapHomologicalComplex _).obj K) := by
  ext p q hpq
  simp

namespace Contraction

variable {K L M : CochainComplex C ℤ}

/-- Prolongation of a cochain contraction along an additive functor `F : C ⥤ D`. -/
def map (c : Contraction K L) :
    Contraction ((F.mapHomologicalComplex _).obj K) ((F.mapHomologicalComplex _).obj L) where
  incl := (F.mapHomologicalComplex _).map c.incl
  proj := (F.mapHomologicalComplex _).map c.proj
  homotopy := c.homotopy.map F
  incl_comp_proj := by
    rw [← (F.mapHomologicalComplex _).map_comp, c.incl_comp_proj,
      (F.mapHomologicalComplex _).map_id]
  δ_homotopy := by
    rw [δ_map, c.δ_homotopy, Cochain.map_ofHom, Functor.map_sub,
      (F.mapHomologicalComplex _).map_id, (F.mapHomologicalComplex _).map_comp]

/-- The inclusion of `c.map F` is the image of `c.incl` under `F.mapHomologicalComplex`. -/
@[simp, grind =]
theorem map_incl (c : Contraction K L) :
    (c.map F).incl = (F.mapHomologicalComplex _).map c.incl :=
  (rfl)

/-- The projection of `c.map F` is the image of `c.proj` under `F.mapHomologicalComplex`. -/
@[simp, grind =]
theorem map_proj (c : Contraction K L) :
    (c.map F).proj = (F.mapHomologicalComplex _).map c.proj :=
  (rfl)

/-- The homotopy of `c.map F` is `c.homotopy.map F`. -/
@[simp, grind =]
theorem map_homotopy (c : Contraction K L) :
    (c.map F).homotopy = c.homotopy.map F :=
  (rfl)

/-- Mapping a weak contraction along `F` commutes with its idempotent. -/
@[simp, grind =]
theorem idem_map (c : Contraction K L) :
    (c.map F).idem = (F.mapHomologicalComplex _).map c.idem := by
  rw [idem_def, idem_def, map_proj, map_incl, (F.mapHomologicalComplex _).map_comp]

/-- Mapping a weak contraction along `F` commutes with its complementary idempotent. -/
@[simp, grind =]
theorem idemCompl_map (c : Contraction K L) :
    (c.map F).idemCompl = (F.mapHomologicalComplex _).map c.idemCompl := by
  rw [idemCompl_def, idemCompl_def, idem_map, Functor.map_sub,
    (F.mapHomologicalComplex _).map_id]

/-- Additive functors preserve identity cochain contractions. -/
@[simp, grind =]
theorem map_refl (K : CochainComplex C ℤ) :
    (refl K).map F = refl ((F.mapHomologicalComplex _).obj K) := by
  apply Contraction.ext <;> simp

/-- Additive functors preserve isomorphism-induced cochain contractions. -/
@[simp, grind =]
theorem map_ofIso (e : K ≅ L) :
    (ofIso e).map F = ofIso ((F.mapHomologicalComplex _).mapIso e) := by
  apply Contraction.ext <;> simp

/-- Additive functors preserve vertical composition of cochain contractions. -/
@[simp, grind =]
theorem map_trans (c₁ : Contraction K L) (c₂ : Contraction L M) :
    (c₁.trans c₂).map F = (c₁.map F).trans (c₂.map F) := by
  apply Contraction.ext <;> simp

/-- Additive functors commute with the first-stage reduced homotopy formula. -/
@[simp, grind =]
theorem reducedHomotopy_map (c : Contraction K L) :
    (c.map F).reducedHomotopy = c.reducedHomotopy.map F := by
  simp only [reducedHomotopy_def, Cochain.map_comp, Cochain.map_ofHom, idemCompl_map, map_homotopy]

/-- Additive functors commute with the two-stage normalized homotopy formula. -/
@[simp, grind =]
theorem normalizedHomotopy_map (c : Contraction K L) :
    (c.map F).normalizedHomotopy = c.normalizedHomotopy.map F := by
  simp only [normalizedHomotopy_def, Cochain.map_comp, Cochain.map_ofHom,
    idemCompl_map, map_homotopy, map_diff]

end Contraction

namespace SpecialContraction

variable {K L M : CochainComplex C ℤ}

/-- Prolongation of a special cochain contraction along an additive functor `F : C ⥤ D`. -/
def map (s : SpecialContraction K L) :
    SpecialContraction
      ((F.mapHomologicalComplex _).obj K)
      ((F.mapHomologicalComplex _).obj L) where
  __ := s.toContraction.map F
  incl_comp_homotopy := by
    change (Cochain.ofHom ((F.mapHomologicalComplex _).map s.incl)).comp
      (s.homotopy.map F) (zero_add (-1)) = 0
    rw [← Cochain.map_ofHom, ← Cochain.map_comp, s.incl_comp_homotopy, Cochain.map_zero]
  homotopy_comp_proj := by
    change (s.homotopy.map F).comp
      (Cochain.ofHom ((F.mapHomologicalComplex _).map s.proj)) (add_zero (-1)) = 0
    rw [← Cochain.map_ofHom, ← Cochain.map_comp, s.homotopy_comp_proj, Cochain.map_zero]
  homotopy_comp_homotopy := by
    change (s.homotopy.map F).comp (s.homotopy.map F) (by lia : (-1 : ℤ) + (-1) = -2) = 0
    rw [← Cochain.map_comp, s.homotopy_comp_homotopy, Cochain.map_zero]

/-- The underlying weak contraction of `SpecialContraction.map F s` is
`s.toContraction.map F`. -/
@[simp, grind =]
theorem toContraction_map (s : SpecialContraction K L) :
    (s.map F).toContraction = s.toContraction.map F :=
  (rfl)

/-- The inclusion of `SpecialContraction.map F s` is `(F.mapHomologicalComplex _).map s.incl`. -/
@[grind =]
theorem map_incl (s : SpecialContraction K L) :
    (s.map F).incl = (F.mapHomologicalComplex _).map s.incl :=
  (rfl)

/-- The projection of `SpecialContraction.map F s` is `(F.mapHomologicalComplex _).map s.proj`. -/
@[grind =]
theorem map_proj (s : SpecialContraction K L) :
    (s.map F).proj = (F.mapHomologicalComplex _).map s.proj :=
  (rfl)

/-- The homotopy of `SpecialContraction.map F s` is `s.homotopy.map F`. -/
@[grind =]
theorem map_homotopy (s : SpecialContraction K L) :
    (s.map F).homotopy = s.homotopy.map F :=
  (rfl)

/-- Additive functors preserve identity special cochain contractions. -/
@[simp, grind =]
theorem map_refl (K : CochainComplex C ℤ) :
    (refl K).map F = refl ((F.mapHomologicalComplex _).obj K) := by
  apply ext_toContraction
  simpa only [toContraction_map, toContraction_refl] using Contraction.map_refl F K

/-- Additive functors preserve isomorphism-induced special cochain contractions. -/
@[simp, grind =]
theorem map_ofIso (e : K ≅ L) :
    (ofIso e).map F = ofIso ((F.mapHomologicalComplex _).mapIso e) := by
  apply ext_toContraction
  simpa only [toContraction_map, ← Contraction.ofIso_def] using Contraction.map_ofIso F e

/-- Additive functors preserve vertical composition of special cochain contractions. -/
@[simp, grind =]
theorem map_trans (s₁ : SpecialContraction K L) (s₂ : SpecialContraction L M) :
    (s₁.trans s₂).map F = (s₁.map F).trans (s₂.map F) := by
  apply ext_toContraction
  simpa only [toContraction_map, toContraction_trans] using
    Contraction.map_trans F s₁.toContraction s₂.toContraction

/-- On any special contraction, mapping along an additive functor commutes with
`TauCeti.Contraction.normalize`. -/
@[simp, grind =]
theorem normalize_map_toContraction (s : SpecialContraction K L) :
    (s.toContraction.map F).normalize = s.toContraction.normalize.map F := by
  rw [← toContraction_map, normalize_toContraction, normalize_toContraction]

end SpecialContraction

namespace Contraction

variable {K L : CochainComplex C ℤ}

/-- Explicit Gugenheim–Lambe–Stasheff normalization commutes with every additive functor:
`(c.map F).glsNormalize = c.glsNormalize.map F`. -/
@[simp, grind =]
theorem glsNormalize_map (c : Contraction K L) :
    (c.map F).glsNormalize = c.glsNormalize.map F := by
  apply SpecialContraction.ext <;> simp

end Contraction

end Functoriality

end Calculus

/-! ### Concrete `[Nontrivial]` separation witnesses over `ModuleCat ℤ` -/

namespace Contraction

section Witnesses

private def twoTermX : ℤ → ModuleCat.{0} ℤ
  | Int.negSucc 0 => ModuleCat.of ℤ ℤ
  | Int.ofNat 0 => ModuleCat.of ℤ ℤ
  | _ => ModuleCat.of ℤ PUnit

private def twoTermD : ∀ i j : ℤ, twoTermX i ⟶ twoTermX j
  | Int.negSucc 0, Int.ofNat 0 => 𝟙 (ModuleCat.of ℤ ℤ)
  | _, _ => 0

/-- Concrete two-term cochain complex `ℤ --𝟙--> ℤ` in degrees `-1` and `0` in `ModuleCat ℤ`. -/
def intTwoTermComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := twoTermX
  d := twoTermD
  shape i j hij := by
    rw [ComplexShape.up_Rel] at hij
    match i, j with
    | Int.negSucc 0, Int.ofNat 0 => exact absurd rfl hij
    | Int.negSucc 0, Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0, Int.negSucc _ => rfl
    | Int.ofNat 0, _ => rfl
    | Int.ofNat (_ + 1), _ => rfl
    | Int.negSucc (_ + 1), _ => rfl
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    match i, j, k with
    | Int.negSucc 0, Int.ofNat 0, Int.ofNat 1 => exact comp_zero
    | Int.negSucc 0, Int.ofNat 0, Int.ofNat 0 =>
      simp only [Int.ofNat_eq_natCast] at hjk; omega
    | Int.negSucc 0, Int.ofNat 0, Int.ofNat (_ + 2) =>
      simp only [Int.ofNat_eq_natCast] at hjk; omega
    | Int.negSucc 0, Int.ofNat 0, Int.negSucc _ =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hjk; omega
    | Int.negSucc 0, Int.ofNat (_ + 1), _ =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hij; omega
    | Int.negSucc 0, Int.negSucc _, _ =>
      simp only [Int.negSucc_eq] at hij; omega
    | Int.ofNat 0, _, _ => exact zero_comp
    | Int.ofNat (_ + 1), _, _ => exact zero_comp
    | Int.negSucc (_ + 1), _, _ => exact zero_comp

/-- The zero cochain complex of `ℤ`-modules with `PUnit` in every degree. -/
def intZeroComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ PUnit
  d _ _ := 0

/-- Degree `0` of `intTwoTermComplex` is the nontrivial `ℤ`-module `ℤ`. -/
instance nontrivial_intTwoTermComplex_zero : Nontrivial (intTwoTermComplex.X 0) :=
  inferInstanceAs (Nontrivial (ModuleCat.of ℤ ℤ))

private def twoTermHomotopyFun : ∀ p q : ℤ, intTwoTermComplex.X p ⟶ intTwoTermComplex.X q
  | Int.ofNat 0, Int.negSucc 0 => 𝟙 (ModuleCat.of ℤ ℤ)
  | _, _ => 0

private def twoTermHomotopy : Cochain intTwoTermComplex intTwoTermComplex (-1) :=
  Cochain.mk fun p q _ ↦ twoTermHomotopyFun p q

/-- Explicit special contraction of `intTwoTermComplex` (`ℤ --𝟙--> ℤ` in degrees `-1, 0`) onto
`intZeroComplex` with nonzero degree-`(-1)` homotopy. -/
def intTwoTermSpecial : SpecialContraction intTwoTermComplex intZeroComplex where
  incl := 0
  proj := 0
  homotopy := twoTermHomotopy
  incl_comp_proj := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
  δ_homotopy := by
    apply Cochain.ext₀
    intro p
    rw [δ_v (-1) 0 (by lia) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl, Cochain.ofHom_v]
    simp only [zero_comp, sub_zero, HomologicalComplex.id_f, Int.negOnePow_zero, one_smul]
    match p with
    | Int.negSucc 0 => exact zero_add (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.ofNat 0 => exact add_zero (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.ofNat (_ + 1) =>
      exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
    | Int.negSucc (_ + 1) =>
      exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
  incl_comp_homotopy := by simp
  homotopy_comp_proj := by simp
  homotopy_comp_homotopy := by
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) p (p - 1) q (by lia) (by lia),
      Cochain.zero_v]
    match p, q with
    | Int.ofNat 0, Int.negSucc 1 => exact comp_zero
    | Int.ofNat 0, Int.ofNat _ =>
      simp only [Int.ofNat_eq_natCast] at hpq; omega
    | Int.ofNat 0, Int.negSucc 0 =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hpq; omega
    | Int.ofNat 0, Int.negSucc (_ + 2) =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hpq; omega
    | Int.ofNat (_ + 1), _ => exact zero_comp
    | Int.negSucc _, _ => exact zero_comp

/-- The homotopy of `intTwoTermSpecial` is nonzero. -/
theorem intTwoTermSpecial_homotopy_ne_zero : intTwoTermSpecial.homotopy ≠ 0 := by
  intro hzero
  have hv := Cochain.congr_v hzero 0 (-1) (by lia)
  change (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 at hv
  have h10 : (1 : ℤ) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hv) (1 : ℤ)
  omega

private def fourTermX : ℤ → ModuleCat.{0} ℤ
  | Int.negSucc 1 => ModuleCat.of ℤ ℤ
  | Int.negSucc 0 => ModuleCat.of ℤ ℤ
  | Int.ofNat 0 => ModuleCat.of ℤ ℤ
  | Int.ofNat 1 => ModuleCat.of ℤ ℤ
  | _ => ModuleCat.of ℤ PUnit

private def fourTermD : ∀ i j : ℤ, fourTermX i ⟶ fourTermX j
  | Int.negSucc 1, Int.negSucc 0 => 𝟙 (ModuleCat.of ℤ ℤ)
  | Int.ofNat 0, Int.ofNat 1 => 𝟙 (ModuleCat.of ℤ ℤ)
  | _, _ => 0

/-- Concrete four-term acyclic cochain complex `ℤ --𝟙--> ℤ --0--> ℤ --𝟙--> ℤ` supported in degrees
`-2, -1, 0, 1` over `ModuleCat ℤ`. -/
def intFourTermComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := fourTermX
  d := fourTermD
  shape i j hij := by
    rw [ComplexShape.up_Rel] at hij
    match i, j with
    | Int.negSucc 1, Int.negSucc 0 => exact absurd rfl hij
    | Int.negSucc 1, Int.ofNat _ => rfl
    | Int.negSucc 1, Int.negSucc (_ + 1) => rfl
    | Int.ofNat 0, Int.ofNat 1 => exact absurd rfl hij
    | Int.ofNat 0, Int.ofNat 0 => rfl
    | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
    | Int.ofNat 0, Int.negSucc _ => rfl
    | Int.negSucc 0, _ => rfl
    | Int.ofNat 1, _ => rfl
    | Int.ofNat (_ + 2), _ => rfl
    | Int.negSucc (_ + 2), _ => rfl
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.up_Rel] at hij hjk
    match i, j, k with
    | Int.negSucc 1, Int.negSucc 0, Int.ofNat 0 => exact comp_zero
    | Int.negSucc 1, Int.negSucc 0, Int.ofNat (_ + 1) =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hjk; omega
    | Int.negSucc 1, Int.negSucc 0, Int.negSucc _ =>
      simp only [Int.negSucc_eq] at hjk; omega
    | Int.negSucc 1, Int.ofNat _, _ =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hij; omega
    | Int.negSucc 1, Int.negSucc (_ + 1), _ =>
      simp only [Int.negSucc_eq] at hij; omega
    | Int.ofNat 0, Int.ofNat 1, Int.ofNat 2 => exact comp_zero
    | Int.ofNat 0, Int.ofNat 1, Int.ofNat 0 =>
      simp only [Int.ofNat_eq_natCast] at hjk; omega
    | Int.ofNat 0, Int.ofNat 1, Int.ofNat 1 =>
      simp only [Int.ofNat_eq_natCast] at hjk; omega
    | Int.ofNat 0, Int.ofNat 1, Int.ofNat (_ + 3) =>
      simp only [Int.ofNat_eq_natCast] at hjk; omega
    | Int.ofNat 0, Int.ofNat 1, Int.negSucc _ =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hjk; omega
    | Int.ofNat 0, Int.ofNat 0, _ =>
      simp only [Int.ofNat_eq_natCast] at hij; omega
    | Int.ofNat 0, Int.ofNat (_ + 2), _ =>
      simp only [Int.ofNat_eq_natCast] at hij; omega
    | Int.ofNat 0, Int.negSucc _, _ =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hij; omega
    | Int.negSucc 0, _, _ => exact zero_comp
    | Int.ofNat 1, _, _ => exact zero_comp
    | Int.ofNat (_ + 2), _, _ => exact zero_comp
    | Int.negSucc (_ + 2), _, _ => exact zero_comp

/-- Degree `0` of `intFourTermComplex` is the nontrivial `ℤ`-module `ℤ`. -/
instance nontrivial_intFourTermComplex_zero : Nontrivial (intFourTermComplex.X 0) :=
  inferInstanceAs (Nontrivial (ModuleCat.of ℤ ℤ))

private def fourTermHomotopyFun : ∀ p q : ℤ, intFourTermComplex.X p ⟶ intFourTermComplex.X q
  | Int.negSucc 0, Int.negSucc 1 => 𝟙 (ModuleCat.of ℤ ℤ)
  | Int.ofNat 0, Int.negSucc 0 => 𝟙 (ModuleCat.of ℤ ℤ)
  | Int.ofNat 1, Int.ofNat 0 => 𝟙 (ModuleCat.of ℤ ℤ)
  | _, _ => 0

private def fourTermHomotopy : Cochain intFourTermComplex intFourTermComplex (-1) :=
  Cochain.mk fun p q _ ↦ fourTermHomotopyFun p q

/-- Weak contraction of `intFourTermComplex` onto `intZeroComplex` with identity maps in degrees
`-1 → -2`, `0 → -1`, and `1 → 0`; the extra middle component `h_{0,-1} = 𝟙` is annihilated by
`d_{-1,0} = 0` on both sides, preserving `δ h = 𝟙`, while making `(h · h)_{0,-2} = 𝟙 ≠ 0`. -/
def intFourTermWeak : Contraction intFourTermComplex intZeroComplex where
  incl := 0
  proj := 0
  homotopy := fourTermHomotopy
  incl_comp_proj := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
  δ_homotopy := by
    apply Cochain.ext₀
    intro p
    rw [δ_v (-1) 0 (by lia) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl, Cochain.ofHom_v]
    simp only [zero_comp, sub_zero, HomologicalComplex.id_f, Int.negOnePow_zero, one_smul]
    match p with
    | Int.negSucc 1 => exact zero_add (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.negSucc 0 => exact add_zero (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.ofNat 0 => exact zero_add (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.ofNat 1 => exact add_zero (𝟙 (ModuleCat.of ℤ ℤ))
    | Int.ofNat (_ + 2) =>
      exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _
    | Int.negSucc (_ + 2) =>
      exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _

/-- Negative witness: the homotopy of `intFourTermWeak` does NOT square to zero (`h · h ≠ 0`),
separating weak `Contraction`s from `SpecialContraction`s. -/
theorem intFourTermWeak_homotopy_sq_ne_zero :
    intFourTermWeak.homotopy.comp intFourTermWeak.homotopy
      (by lia : (-1 : ℤ) + (-1) = -2) ≠ 0 := by
  intro hsq
  have hv := Cochain.congr_v hsq 0 (-2) (by lia)
  rw [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) 0 (-1) (-2) (by lia) (by lia),
    Cochain.zero_v] at hv
  have hv' : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ≫
      𝟙 (ModuleCat.of ℤ ℤ) = 0 := hv
  rw [id_comp] at hv'
  have h10 : (1 : ℤ) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hv') (1 : ℤ)
  omega

/-- Positive witness: there exist nontrivial cochain complexes in `ModuleCat ℤ` admitting a special
cochain contraction with nonzero homotopy. -/
theorem exists_nontrivial_specialContraction_homotopy_ne_zero :
    ∃ (K L : CochainComplex (ModuleCat.{0} ℤ) ℤ) (s : SpecialContraction K L),
      Nontrivial (K.X 0) ∧ s.homotopy ≠ 0 :=
  ⟨intTwoTermComplex, intZeroComplex, intTwoTermSpecial, inferInstance,
    intTwoTermSpecial_homotopy_ne_zero⟩

/-- Separation witness: there exist nontrivial cochain complexes in `ModuleCat ℤ` and a weak
contraction `c` whose homotopy fails `c.homotopy · c.homotopy = 0` while `c.glsNormalize` restores
all three special side conditions. -/
theorem exists_nontrivial_contraction_homotopy_sq_ne_zero :
    ∃ (K L : CochainComplex (ModuleCat.{0} ℤ) ℤ) (c : Contraction K L),
      Nontrivial (K.X 0) ∧
      c.homotopy.comp c.homotopy (by lia : (-1 : ℤ) + (-1) = -2) ≠ 0 ∧
      c.glsNormalize.homotopy.comp c.glsNormalize.homotopy
        (by lia : (-1 : ℤ) + (-1) = -2) = 0 :=
  ⟨intFourTermComplex, intZeroComplex, intFourTermWeak, inferInstance,
    intFourTermWeak_homotopy_sq_ne_zero, intFourTermWeak.glsNormalize.homotopy_comp_homotopy⟩

end Witnesses

end Contraction

end TauCeti
