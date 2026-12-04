module

public import PaperLib.LinearAlgebra.Submodule.Relation
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Goursat Presentation and Intersection of Submodules in Products

A submodule `L : Submodule R (M × N)` is classified by Goursat's lemma via a pair of ambient
submodules `E_X ≤ M` and `E_Z ≤ N`, normal-like kernel/indeterminacy submodules `N_X ≤ E_X` and
`N_Z ≤ E_Z`, and a linear isomorphism
`φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)`.

This module provides:
1. The bundled presentation `Submodule.GoursatPresentation` together with the explicit equivalence
   `Submodule.goursatEquiv : Submodule R (M × N) ≃ GoursatPresentation R M N` between submodules
   of a product and Goursat presentations.
2. The relational predicate `Submodule.HasGoursat`, its membership and equality characterizations
   (`Submodule.hasGoursat_iff_mem`, `Submodule.hasGoursat_iff_eq`), uniqueness, and the
   factorization equivalence `Submodule.hasGoursat_tfae_eq_prod`.
3. Basis expansion (`Submodule.mem_iff_exists_sum_of_hasGoursat`) and coset-block decomposition
   (`Submodule.coe_eq_biUnion_blocks_of_hasGoursat`,
   `Submodule.pairwise_disjoint_blocks_of_hasGoursat`).
4. Generator/linear-map presentations (`Submodule.map_eq_map_iff_inf_ker_sup`,
   `Submodule.hasGoursat_range_prod`, `Submodule.range_prod_eq_prod_iff_ker_sup_eq_top`).
5. Intersection of two Goursat submodules via the diagonal quotient embeddings
   `Submodule.diagQuotLeft` and `Submodule.diagQuotRight`, yielding `Submodule.hasGoursat_inf`.
6. Positive and negative witnesses on `(Fin 2 → ℚ) × (Fin 2 → ℚ)`.

## Main declarations
- `Submodule.GoursatPresentation`: bundled Goursat data `(fstSup, sndSup, fstSub, sndSub, equiv)`.
- `Submodule.goursatSubmodule`, `Submodule.toGoursatPresentation`, `Submodule.goursatEquiv`:
  bijective correspondence between `Submodule R (M × N)` and `GoursatPresentation R M N`.
- `Submodule.HasGoursat`: unbundled relational Goursat predicate.
- `Submodule.hasGoursat_tfae_eq_prod`, `Submodule.exists_eq_prod_iff_of_hasGoursat`:
  characterization of Cartesian product submodules `A ×ˢ B`.
- `Submodule.mem_iff_exists_sum_of_hasGoursat`: basis expansion of elements of `L`.
- `Submodule.coe_eq_biUnion_blocks_of_hasGoursat`,
  `Submodule.pairwise_disjoint_blocks_of_hasGoursat`: coset-block partition of `L`.
- `Submodule.map_eq_map_iff_inf_ker_sup`, `Submodule.hasGoursat_range_prod`,
  `Submodule.range_prod_eq_prod_iff_ker_sup_eq_top`: Goursat structure of `range (πX.prod πZ)`.
- `Submodule.diagQuotLeft`, `Submodule.diagQuotRight`, `Submodule.hasGoursat_inf`: Goursat
  presentation of the intersection `L₁ ⊓ L₂` of two Goursat submodules.
-/

public section

namespace Submodule

section GoursatPresentation

/-- A Goursat presentation of a submodule of `M × N` consists of ambient submodules
`fstSup ≤ M` and `sndSup ≤ N`, inner submodules `fstSub ≤ fstSup` and `sndSub ≤ sndSup`, and
a linear equivalence between the resulting subquotients `(fstSup ⧸ fstSub) ≃ₗ[R] (sndSup ⧸ sndSub)`.
-/
structure GoursatPresentation (R M N : Type*) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  /-- Ambient submodule in the first factor `M`. -/
  fstSup : Submodule R M
  /-- Ambient submodule in the second factor `N`. -/
  sndSup : Submodule R N
  /-- Kernel submodule inside `fstSup`. -/
  fstSub : Submodule R fstSup
  /-- Indeterminacy submodule inside `sndSup`. -/
  sndSub : Submodule R sndSup
  /-- Subquotient isomorphism between `fstSup ⧸ fstSub` and `sndSup ⧸ sndSub`. -/
  equiv : (fstSup ⧸ fstSub) ≃ₗ[R] (sndSup ⧸ sndSub)

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace GoursatPresentation

/-- The image of `g.fstSub` in the ambient module `M`. -/
@[expose]
def fstInf (g : GoursatPresentation R M N) : Submodule R M :=
  g.fstSub.map g.fstSup.subtype

/-- Explicit definition of `GoursatPresentation.fstInf`. -/
theorem fstInf_def (g : GoursatPresentation R M N) :
    g.fstInf = g.fstSub.map g.fstSup.subtype :=
  rfl

/-- The image of `g.sndSub` in the ambient module `N`. -/
@[expose]
def sndInf (g : GoursatPresentation R M N) : Submodule R N :=
  g.sndSub.map g.sndSup.subtype

/-- Explicit definition of `GoursatPresentation.sndInf`. -/
theorem sndInf_def (g : GoursatPresentation R M N) :
    g.sndInf = g.sndSub.map g.sndSup.subtype :=
  rfl

/-- The ambient kernel `g.fstInf` is contained in `g.fstSup`. -/
theorem fstInf_le (g : GoursatPresentation R M N) : g.fstInf ≤ g.fstSup :=
  Submodule.map_subtype_le g.fstSup g.fstSub

/-- The ambient indeterminacy `g.sndInf` is contained in `g.sndSup`. -/
theorem sndInf_le (g : GoursatPresentation R M N) : g.sndInf ≤ g.sndSup :=
  Submodule.map_subtype_le g.sndSup g.sndSub

@[simp]
theorem mem_fstInf {g : GoursatPresentation R M N} {x : M} :
    x ∈ g.fstInf ↔ ∃ hx : x ∈ g.fstSup, (⟨x, hx⟩ : g.fstSup) ∈ g.fstSub := by
  simp only [fstInf, Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]

@[simp]
theorem mem_sndInf {g : GoursatPresentation R M N} {z : N} :
    z ∈ g.sndInf ↔ ∃ hz : z ∈ g.sndSup, (⟨z, hz⟩ : g.sndSup) ∈ g.sndSub := by
  simp only [sndInf, Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]

/-- Extensionality for `GoursatPresentation` in terms of the ambient submodules `fstSup`,
`sndSup`, `fstInf`, `sndInf` and agreement of `equiv` on quotient classes. -/
theorem ext' {g₁ g₂ : GoursatPresentation R M N}
    (hFstSup : g₁.fstSup = g₂.fstSup)
    (hSndSup : g₁.sndSup = g₂.sndSup)
    (hFstInf : g₁.fstInf = g₂.fstInf)
    (hSndInf : g₁.sndInf = g₂.sndInf)
    (hEquiv : ∀ (x : M) (hx₁ : x ∈ g₁.fstSup) (hx₂ : x ∈ g₂.fstSup)
      (z : N) (hz₁ : z ∈ g₁.sndSup) (hz₂ : z ∈ g₂.sndSup),
      g₁.equiv (Submodule.Quotient.mk ⟨x, hx₁⟩) = Submodule.Quotient.mk ⟨z, hz₁⟩ →
        g₂.equiv (Submodule.Quotient.mk ⟨x, hx₂⟩) = Submodule.Quotient.mk ⟨z, hz₂⟩) :
    g₁ = g₂ := by
  rcases g₁ with ⟨F₁, S₁, f₁, s₁, e₁⟩
  rcases g₂ with ⟨F₂, S₂, f₂, s₂, e₂⟩
  dsimp only at hFstSup hSndSup
  subst hFstSup hSndSup
  have hf : f₁ = f₂ :=
    Submodule.map_injective_of_injective (Submodule.subtype_injective F₁) hFstInf
  have hs : s₁ = s₂ :=
    Submodule.map_injective_of_injective (Submodule.subtype_injective S₁) hSndInf
  subst hf hs
  congr 1
  ext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨z, hz⟩, hxz⟩ :=
    Submodule.Quotient.mk_surjective _ (e₁ (Submodule.Quotient.mk ⟨x, hx⟩))
  exact hxz.symm.trans (hEquiv x hx hx z hz hz hxz.symm).symm

end GoursatPresentation

/-- The submodule of `M × N` associated with a `GoursatPresentation`. -/
@[expose]
def goursatSubmodule (g : GoursatPresentation R M N) : Submodule R (M × N) where
  carrier := {p : M × N | ∃ (hx : p.1 ∈ g.fstSup) (hz : p.2 ∈ g.sndSup),
    g.equiv (Submodule.Quotient.mk ⟨p.1, hx⟩) = Submodule.Quotient.mk ⟨p.2, hz⟩}
  zero_mem' := by
    refine ⟨g.fstSup.zero_mem, g.sndSup.zero_mem, ?_⟩
    change g.equiv (Submodule.Quotient.mk (0 : g.fstSup)) = Submodule.Quotient.mk (0 : g.sndSup)
    simp
  add_mem' := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨hx₁, hz₁, h₁⟩ ⟨hx₂, hz₂, h₂⟩
    refine ⟨g.fstSup.add_mem hx₁ hx₂, g.sndSup.add_mem hz₁ hz₂, ?_⟩
    change g.equiv (Submodule.Quotient.mk (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)) =
      Submodule.Quotient.mk (⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩)
    rw [Submodule.Quotient.mk_add, map_add, h₁, h₂, ← Submodule.Quotient.mk_add]
  smul_mem' := by
    rintro c ⟨x, z⟩ ⟨hx, hz, h⟩
    refine ⟨g.fstSup.smul_mem c hx, g.sndSup.smul_mem c hz, ?_⟩
    change g.equiv (Submodule.Quotient.mk (c • ⟨x, hx⟩)) =
      Submodule.Quotient.mk (c • ⟨z, hz⟩)
    rw [Submodule.Quotient.mk_smul, map_smul, h, ← Submodule.Quotient.mk_smul]

@[simp, grind =]
theorem mem_goursatSubmodule {g : GoursatPresentation R M N} {p : M × N} :
    p ∈ goursatSubmodule g ↔
      ∃ (hx : p.1 ∈ g.fstSup) (hz : p.2 ∈ g.sndSup),
        g.equiv (Submodule.Quotient.mk ⟨p.1, hx⟩) = Submodule.Quotient.mk ⟨p.2, hz⟩ :=
  Iff.rfl

@[simp]
theorem relDom_goursatSubmodule (g : GoursatPresentation R M N) :
    (goursatSubmodule g).relDom = g.fstSup := by
  ext x
  rw [mem_relDom]
  constructor
  · rintro ⟨z, hxz⟩
    exact (mem_goursatSubmodule.mp hxz).1
  · intro hx
    obtain ⟨⟨z, hz⟩, hqz⟩ :=
      Submodule.Quotient.mk_surjective _ (g.equiv (Submodule.Quotient.mk ⟨x, hx⟩))
    exact ⟨z, mem_goursatSubmodule.mpr ⟨hx, hz, hqz.symm⟩⟩

@[simp]
theorem relRange_goursatSubmodule (g : GoursatPresentation R M N) :
    (goursatSubmodule g).relRange = g.sndSup := by
  ext z
  rw [mem_relRange]
  constructor
  · rintro ⟨x, hxz⟩
    exact (mem_goursatSubmodule.mp hxz).2.1
  · intro hz
    obtain ⟨⟨x, hx⟩, hqx⟩ :=
      Submodule.Quotient.mk_surjective _ (g.equiv.symm (Submodule.Quotient.mk ⟨z, hz⟩))
    refine ⟨x, mem_goursatSubmodule.mpr ⟨hx, hz, ?_⟩⟩
    rw [hqx, LinearEquiv.apply_symm_apply]

@[simp]
theorem relKer_goursatSubmodule (g : GoursatPresentation R M N) :
    (goursatSubmodule g).relKer = g.fstInf := by
  ext x
  rw [mem_relKer, mem_goursatSubmodule, GoursatPresentation.mem_fstInf]
  constructor
  · rintro ⟨hx, hz, h⟩
    have hz0 : (Submodule.Quotient.mk ⟨(0 : N), hz⟩ : g.sndSup ⧸ g.sndSub) = 0 := rfl
    rw [hz0, map_eq_zero_iff g.equiv g.equiv.injective, Submodule.Quotient.mk_eq_zero] at h
    exact ⟨hx, h⟩
  · rintro ⟨hx, hxSub⟩
    refine ⟨hx, g.sndSup.zero_mem, ?_⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hxSub, map_zero]
    rfl

@[simp]
theorem relIndet_goursatSubmodule (g : GoursatPresentation R M N) :
    (goursatSubmodule g).relIndet = g.sndInf := by
  ext z
  rw [mem_relIndet, mem_goursatSubmodule, GoursatPresentation.mem_sndInf]
  constructor
  · rintro ⟨hx, hz, h⟩
    have hx0 : (Submodule.Quotient.mk ⟨(0 : M), hx⟩ : g.fstSup ⧸ g.fstSub) = 0 := rfl
    rw [hx0, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at h
    exact ⟨hz, h⟩
  · rintro ⟨hz, hzSub⟩
    refine ⟨g.fstSup.zero_mem, hz, ?_⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hzSub]
    have hx0 : (Submodule.Quotient.mk ⟨(0 : M), g.fstSup.zero_mem⟩ :
        g.fstSup ⧸ g.fstSub) = 0 := rfl
    rw [hx0, map_zero]

/-- The canonical `GoursatPresentation` of a submodule `L : Submodule R (M × N)`. -/
@[expose]
noncomputable def toGoursatPresentation (L : Submodule R (M × N)) :
    GoursatPresentation R M N where
  fstSup := L.relDom
  sndSup := L.relRange
  fstSub := L.relKer.submoduleOf L.relDom
  sndSub := L.relIndet.submoduleOf L.relRange
  equiv := L.relSubquotientEquiv

@[simp]
theorem fstSup_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).fstSup = L.relDom :=
  rfl

@[simp]
theorem sndSup_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).sndSup = L.relRange :=
  rfl

@[simp]
theorem fstSub_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).fstSub = L.relKer.submoduleOf L.relDom :=
  rfl

@[simp]
theorem sndSub_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).sndSub = L.relIndet.submoduleOf L.relRange :=
  rfl

@[simp]
theorem equiv_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).equiv = L.relSubquotientEquiv :=
  rfl

@[simp]
theorem fstInf_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).fstInf = L.relKer := by
  ext x
  simp only [GoursatPresentation.mem_fstInf, fstSup_toGoursatPresentation,
    fstSub_toGoursatPresentation, Submodule.submoduleOf]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨relKer_le_relDom L hx, hx⟩⟩

@[simp]
theorem sndInf_toGoursatPresentation (L : Submodule R (M × N)) :
    (toGoursatPresentation L).sndInf = L.relIndet := by
  ext z
  simp only [GoursatPresentation.mem_sndInf, sndSup_toGoursatPresentation,
    sndSub_toGoursatPresentation, Submodule.submoduleOf]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨relIndet_le_relRange L hz, hz⟩⟩

/-- Recovering a submodule `L : Submodule R (M × N)` from `toGoursatPresentation L`. -/
@[simp]
theorem goursatSubmodule_toGoursatPresentation (L : Submodule R (M × N)) :
    goursatSubmodule (toGoursatPresentation L) = L := by
  ext ⟨x, z⟩
  simp only [mem_goursatSubmodule, fstSup_toGoursatPresentation, sndSup_toGoursatPresentation,
    equiv_toGoursatPresentation]
  constructor
  · rintro ⟨hx, hz, h⟩
    obtain ⟨z', hxz'⟩ := mem_relDom.mp hx
    have hmk : L.relSubquotientEquiv (Submodule.Quotient.mk ⟨x, hx⟩) =
        Submodule.Quotient.mk ⟨z', mem_relRange.mpr ⟨x, hxz'⟩⟩ :=
      relSubquotientEquiv_mk_of_mem hxz'
    have hsub : (⟨z, hz⟩ : L.relRange) - ⟨z', mem_relRange.mpr ⟨x, hxz'⟩⟩ ∈
        L.relIndet.submoduleOf L.relRange :=
      (Submodule.Quotient.eq _).mp (h.symm.trans hmk)
    have hind : ((0 : M), z - z') ∈ L := mem_relIndet.mp hsub
    simpa using L.add_mem hxz' hind
  · intro hxz
    exact ⟨mem_relDom.mpr ⟨z, hxz⟩, mem_relRange.mpr ⟨x, hxz⟩,
      relSubquotientEquiv_mk_of_mem hxz⟩

/-- Recovering a `GoursatPresentation` from `goursatSubmodule g`. -/
@[simp]
theorem toGoursatPresentation_goursatSubmodule (g : GoursatPresentation R M N) :
    toGoursatPresentation (goursatSubmodule g) = g := by
  apply GoursatPresentation.ext'
  · exact relDom_goursatSubmodule g
  · exact relRange_goursatSubmodule g
  · exact (fstInf_toGoursatPresentation _).trans (relKer_goursatSubmodule g)
  · exact (sndInf_toGoursatPresentation _).trans (relIndet_goursatSubmodule g)
  · intro x hx₁ _ z hz₁ _ h
    have hmem : (x, z) ∈ goursatSubmodule (toGoursatPresentation (goursatSubmodule g)) :=
      mem_goursatSubmodule.mpr ⟨hx₁, hz₁, h⟩
    rw [goursatSubmodule_toGoursatPresentation] at hmem
    obtain ⟨_, _, h'⟩ := mem_goursatSubmodule.mp hmem
    exact h'

/-- Bijective correspondence between submodules of `M × N` and `GoursatPresentation R M N`. -/
@[expose]
noncomputable def goursatEquiv : Submodule R (M × N) ≃ GoursatPresentation R M N where
  toFun := toGoursatPresentation
  invFun := goursatSubmodule
  left_inv := goursatSubmodule_toGoursatPresentation
  right_inv := toGoursatPresentation_goursatSubmodule

@[simp]
theorem goursatEquiv_apply (L : Submodule R (M × N)) :
    goursatEquiv L = toGoursatPresentation L :=
  rfl

@[simp]
theorem goursatEquiv_symm_apply (g : GoursatPresentation R M N) :
    goursatEquiv.symm g = goursatSubmodule g :=
  rfl

end GoursatPresentation

section HasGoursat

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Relational predicate expressing that `L : Submodule R (M × N)` has Goursat decomposition
`(E_X, N_X, E_Z, N_Z, φ)`. -/
@[expose]
def HasGoursat (L : Submodule R (M × N))
    (E_X N_X : Submodule R M) (E_Z N_Z : Submodule R N)
    (_hNX : N_X ≤ E_X) (_hNZ : N_Z ≤ E_Z)
    (φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)) : Prop :=
  L.relDom = E_X ∧ L.relRange = E_Z ∧ L.relKer = N_X ∧ L.relIndet = N_Z ∧
    ∀ (eX : M) (eZ : N), (eX, eZ) ∈ L →
      ∃ (hx : eX ∈ E_X) (hz : eZ ∈ E_Z),
        φ (Submodule.Quotient.mk ⟨eX, hx⟩) = Submodule.Quotient.mk ⟨eZ, hz⟩

/-- Explicit definition of `Submodule.HasGoursat`. -/
theorem hasGoursat_def {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)} :
    HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ ↔
      L.relDom = E_X ∧ L.relRange = E_Z ∧ L.relKer = N_X ∧ L.relIndet = N_Z ∧
        ∀ (eX : M) (eZ : N), (eX, eZ) ∈ L →
          ∃ (hx : eX ∈ E_X) (hz : eZ ∈ E_Z),
            φ (Submodule.Quotient.mk ⟨eX, hx⟩) = Submodule.Quotient.mk ⟨eZ, hz⟩ :=
  Iff.rfl

/-- Characterization of `HasGoursat` in terms of elementwise membership in `L`. -/
theorem hasGoursat_iff_mem {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)} :
    HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ ↔
      ∀ (eX : M) (eZ : N), (eX, eZ) ∈ L ↔
        ∃ (hx : eX ∈ E_X) (hz : eZ ∈ E_Z),
          φ (Submodule.Quotient.mk ⟨eX, hx⟩) = Submodule.Quotient.mk ⟨eZ, hz⟩ := by
  constructor
  · rintro ⟨hDom, _, _, hInd, hMem⟩ eX eZ
    refine ⟨hMem eX eZ, ?_⟩
    rintro ⟨hx, hz, hφ⟩
    have hxDom : eX ∈ L.relDom := hDom ▸ hx
    obtain ⟨eZ', heZ'⟩ := mem_relDom.mp hxDom
    obtain ⟨_, hz', hφ'⟩ := hMem eX eZ' heZ'
    have hsub : (⟨eZ, hz⟩ : E_Z) - ⟨eZ', hz'⟩ ∈ N_Z.submoduleOf E_Z :=
      (Submodule.Quotient.eq _).mp (hφ.symm.trans hφ')
    have hind : ((0 : M), eZ - eZ') ∈ L := mem_relIndet.mp (hInd ▸ hsub)
    simpa using L.add_mem heZ' hind
  · intro hAll
    let g : GoursatPresentation R M N :=
      ⟨E_X, E_Z, N_X.submoduleOf E_X, N_Z.submoduleOf E_Z, φ⟩
    have hL : L = goursatSubmodule g := by
      ext ⟨eX, eZ⟩
      rw [hAll eX eZ, ← mem_goursatSubmodule (g := g) (p := (eX, eZ))]
    subst hL
    refine ⟨relDom_goursatSubmodule g, relRange_goursatSubmodule g, ?_, ?_, ?_⟩
    · rw [relKer_goursatSubmodule]
      ext x
      simp only [GoursatPresentation.mem_fstInf, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype, g]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hNX hx, hx⟩⟩
    · rw [relIndet_goursatSubmodule]
      ext z
      simp only [GoursatPresentation.mem_sndInf, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype, g]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hNZ hz, hz⟩⟩
    · exact fun eX eZ h ↦ mem_goursatSubmodule.mp h

/-- Characterization of `HasGoursat` as equality with `goursatSubmodule`. -/
theorem hasGoursat_iff_eq {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)} :
    HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ ↔
      L = goursatSubmodule ⟨E_X, E_Z, N_X.submoduleOf E_X, N_Z.submoduleOf E_Z, φ⟩ := by
  rw [hasGoursat_iff_mem, SetLike.ext_iff, Prod.forall]
  simp only [mem_goursatSubmodule]

/-- Every submodule `L : Submodule R (M × N)` satisfies `HasGoursat` with its canonical
structural submodules and `L.relSubquotientEquiv`. -/
theorem hasGoursat_relSubquotientEquiv (L : Submodule R (M × N)) :
    HasGoursat L L.relDom L.relKer L.relRange L.relIndet
      (relKer_le_relDom L) (relIndet_le_relRange L) L.relSubquotientEquiv :=
  ⟨rfl, rfl, rfl, rfl, fun eX eZ h ↦
    ⟨mem_relDom.mpr ⟨eZ, h⟩, mem_relRange.mpr ⟨eX, h⟩, relSubquotientEquiv_mk_of_mem h⟩⟩

/-- Uniqueness of the Goursat decomposition of `L : Submodule R (M × N)`. -/
theorem hasGoursat_unique {L : Submodule R (M × N)}
    {E_X₁ N_X₁ : Submodule R M} {E_Z₁ N_Z₁ : Submodule R N}
    {hNX₁ : N_X₁ ≤ E_X₁} {hNZ₁ : N_Z₁ ≤ E_Z₁}
    {φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁)}
    {E_X₂ N_X₂ : Submodule R M} {E_Z₂ N_Z₂ : Submodule R N}
    {hNX₂ : N_X₂ ≤ E_X₂} {hNZ₂ : N_Z₂ ≤ E_Z₂}
    {φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)}
    (h₁ : HasGoursat L E_X₁ N_X₁ E_Z₁ N_Z₁ hNX₁ hNZ₁ φ₁)
    (h₂ : HasGoursat L E_X₂ N_X₂ E_Z₂ N_Z₂ hNX₂ hNZ₂ φ₂) :
    E_X₁ = E_X₂ ∧ E_Z₁ = E_Z₂ ∧ N_X₁ = N_X₂ ∧ N_Z₁ = N_Z₂ ∧
      ∀ (x : M) (hx₁ : x ∈ E_X₁) (hx₂ : x ∈ E_X₂)
        (z : N) (hz₁ : z ∈ E_Z₁) (hz₂ : z ∈ E_Z₂),
        φ₁ (Submodule.Quotient.mk ⟨x, hx₁⟩) = Submodule.Quotient.mk ⟨z, hz₁⟩ ↔
          φ₂ (Submodule.Quotient.mk ⟨x, hx₂⟩) = Submodule.Quotient.mk ⟨z, hz₂⟩ := by
  refine ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1,
    h₁.2.2.1.symm.trans h₂.2.2.1, h₁.2.2.2.1.symm.trans h₂.2.2.2.1, ?_⟩
  intro x hx₁ hx₂ z hz₁ hz₂
  constructor
  · intro hφ₁
    have hmem : (x, z) ∈ L := (hasGoursat_iff_mem.mp h₁ x z).mpr ⟨hx₁, hz₁, hφ₁⟩
    obtain ⟨_, _, hφ₂⟩ := (hasGoursat_iff_mem.mp h₂ x z).mp hmem
    exact hφ₂
  · intro hφ₂
    have hmem : (x, z) ∈ L := (hasGoursat_iff_mem.mp h₂ x z).mpr ⟨hx₂, hz₂, hφ₂⟩
    obtain ⟨_, _, hφ₁⟩ := (hasGoursat_iff_mem.mp h₁ x z).mp hmem
    exact hφ₁

/-- When the ambient and kernel/indeterminacy submodules coincide, the Goursat equivalence is
uniquely determined. -/
theorem hasGoursat_equiv_eq {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ₁ φ₂ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)}
    (h₁ : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ₁)
    (h₂ : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ₂) :
    φ₁ = φ₂ := by
  ext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨z, hz⟩, hxz⟩ :=
    Submodule.Quotient.mk_surjective _ (φ₁ (Submodule.Quotient.mk ⟨x, hx⟩))
  have huniq := (hasGoursat_unique h₁ h₂).2.2.2.2 x hx hx z hz hz
  exact hxz.symm.trans (huniq.mp hxz.symm).symm

@[simp]
private theorem relDom_prod_submodules (A : Submodule R M) (B : Submodule R N) :
    (A.prod B).relDom = A := by
  ext x
  rw [mem_relDom]
  exact ⟨fun ⟨_, h⟩ ↦ h.1, fun hx ↦ ⟨0, hx, B.zero_mem⟩⟩

@[simp]
private theorem relRange_prod_submodules (A : Submodule R M) (B : Submodule R N) :
    (A.prod B).relRange = B := by
  ext z
  rw [mem_relRange]
  exact ⟨fun ⟨_, h⟩ ↦ h.2, fun hz ↦ ⟨0, A.zero_mem, hz⟩⟩

@[simp]
private theorem relKer_prod_submodules (A : Submodule R M) (B : Submodule R N) :
    (A.prod B).relKer = A := by
  ext x
  rw [mem_relKer, Submodule.mem_prod]
  exact and_iff_left B.zero_mem

@[simp]
private theorem relIndet_prod_submodules (A : Submodule R M) (B : Submodule R N) :
    (A.prod B).relIndet = B := by
  ext z
  rw [mem_relIndet, Submodule.mem_prod]
  exact and_iff_right A.zero_mem

/-- For a submodule `L` with Goursat decomposition `(E_X, N_X, E_Z, N_Z, φ)`, the conditions
`L = E_X.prod E_Z`, `E_X = N_X`, and `E_Z = N_Z` are equivalent. -/
theorem hasGoursat_tfae_eq_prod {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)}
    (h : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ) :
    List.TFAE [L = E_X.prod E_Z, E_X = N_X, E_Z = N_Z] := by
  tfae_have 1 → 2 := by
    rintro rfl
    exact (relKer_prod_submodules E_X E_Z).symm.trans h.2.2.1
  tfae_have 2 → 3 := by
    intro hEX
    apply le_antisymm _ hNZ
    intro z hz
    have hsub : Subsingleton (E_X ⧸ N_X.submoduleOf E_X) := by
      rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
      exact hEX.le
    have hq : (Submodule.Quotient.mk ⟨z, hz⟩ : E_Z ⧸ N_Z.submoduleOf E_Z) = 0 := by
      have h0 : φ.symm (Submodule.Quotient.mk ⟨z, hz⟩) = 0 := Subsingleton.elim _ _
      simpa using congrArg φ h0
    exact (Submodule.Quotient.mk_eq_zero (N_Z.submoduleOf E_Z)).mp hq
  tfae_have 3 → 1 := by
    intro hEZ
    have hEX : E_X = N_X := by
      apply le_antisymm _ hNX
      intro x hx
      have hsub : Subsingleton (E_Z ⧸ N_Z.submoduleOf E_Z) := by
        rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
        exact hEZ.le
      have hq : (Submodule.Quotient.mk ⟨x, hx⟩ : E_X ⧸ N_X.submoduleOf E_X) = 0 := by
        have h0 : φ (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := Subsingleton.elim _ _
        simpa using congrArg φ.symm h0
      exact (Submodule.Quotient.mk_eq_zero (N_X.submoduleOf E_X)).mp hq
    ext ⟨x, z⟩
    rw [hasGoursat_iff_mem.mp h x z, Submodule.mem_prod]
    constructor
    · rintro ⟨hx, hz, _⟩
      exact ⟨hx, hz⟩
    · rintro ⟨hx, hz⟩
      refine ⟨hx, hz, ?_⟩
      have hx0 : (Submodule.Quotient.mk ⟨x, hx⟩ : E_X ⧸ N_X.submoduleOf E_X) = 0 :=
        (Submodule.Quotient.mk_eq_zero (N_X.submoduleOf E_X)).mpr (hEX ▸ hx)
      have hz0 : (Submodule.Quotient.mk ⟨z, hz⟩ : E_Z ⧸ N_Z.submoduleOf E_Z) = 0 :=
        (Submodule.Quotient.mk_eq_zero (N_Z.submoduleOf E_Z)).mpr (hEZ ▸ hz)
      rw [hx0, hz0, map_zero]
  tfae_finish

/-- A submodule `L` with Goursat decomposition `(E_X, N_X, E_Z, N_Z, φ)` splits as a Cartesian
product `A.prod B` if and only if `E_X = N_X`. -/
theorem exists_eq_prod_iff_of_hasGoursat {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)}
    (h : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ) :
    (∃ (A : Submodule R M) (B : Submodule R N), L = A.prod B) ↔ E_X = N_X := by
  constructor
  · rintro ⟨A, B, rfl⟩
    have hA : E_X = A := h.1.symm.trans (relDom_prod_submodules A B)
    have hB : E_Z = B := h.2.1.symm.trans (relRange_prod_submodules A B)
    subst hA hB
    have h12 : (E_X.prod E_Z = E_X.prod E_Z) ↔ E_X = N_X := (hasGoursat_tfae_eq_prod h).out 1 2
    exact h12.mp rfl
  · intro hEX
    have h21 : E_X = N_X ↔ L = E_X.prod E_Z := (hasGoursat_tfae_eq_prod h).out 2 1
    exact ⟨E_X, E_Z, h21.mp hEX⟩

end HasGoursat

section BasisAndBlocks

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Basis expansion for elements of a submodule `L` with Goursat decomposition
`(E_X, N_X, E_Z, N_Z, φ)`. -/
theorem mem_iff_exists_sum_of_hasGoursat {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)}
    (h : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ)
    {ι : Type*} [Fintype ι] (bX : Module.Basis ι R (E_X ⧸ N_X.submoduleOf E_X))
    (eX : ι → M) (heX_mem : ∀ j, eX j ∈ E_X)
    (heX_mk : ∀ j, Submodule.Quotient.mk ⟨eX j, heX_mem j⟩ = bX j)
    (eZ : ι → N) (heZ_mem : ∀ j, eZ j ∈ E_Z)
    (heZ_mk : ∀ j, Submodule.Quotient.mk ⟨eZ j, heZ_mem j⟩ = φ (bX j))
    (x : M) (z : N) :
    (x, z) ∈ L ↔
      ∃ (c : ι → R) (nX : M) (_ : nX ∈ N_X) (nZ : N) (_ : nZ ∈ N_Z),
        x = ∑ j, c j • eX j + nX ∧ z = ∑ j, c j • eZ j + nZ := by
  constructor
  · intro hxz
    obtain ⟨hx, hz, hφ⟩ := (hasGoursat_iff_mem.mp h x z).mp hxz
    let c : ι → R := fun j ↦ bX.equivFun (Submodule.Quotient.mk ⟨x, hx⟩) j
    have hsX : (∑ j, c j • eX j) ∈ E_X :=
      E_X.sum_mem fun j _ ↦ E_X.smul_mem _ (heX_mem j)
    have hsZ : (∑ j, c j • eZ j) ∈ E_Z :=
      E_Z.sum_mem fun j _ ↦ E_Z.smul_mem _ (heZ_mem j)
    have hqX : (Submodule.Quotient.mk ⟨∑ j, c j • eX j, hsX⟩ : E_X ⧸ N_X.submoduleOf E_X) =
        Submodule.Quotient.mk ⟨x, hx⟩ := by
      have hsum : (⟨∑ j, c j • eX j, hsX⟩ : E_X) = ∑ j, c j • ⟨eX j, heX_mem j⟩ := by
        ext
        simp
      rw [hsum, ← Submodule.mkQ_apply, map_sum]
      simp_rw [map_smul, Submodule.mkQ_apply, heX_mk]
      exact bX.sum_equivFun _
    have hqZ : (Submodule.Quotient.mk ⟨∑ j, c j • eZ j, hsZ⟩ : E_Z ⧸ N_Z.submoduleOf E_Z) =
        Submodule.Quotient.mk ⟨z, hz⟩ := by
      have hsum : (⟨∑ j, c j • eZ j, hsZ⟩ : E_Z) = ∑ j, c j • ⟨eZ j, heZ_mem j⟩ := by
        ext
        simp
      rw [hsum, ← Submodule.mkQ_apply, map_sum]
      simp_rw [map_smul, Submodule.mkQ_apply, heZ_mk, ← map_smul, ← map_sum]
      rw [bX.sum_equivFun, hφ]
    have hnX : x - ∑ j, c j • eX j ∈ N_X :=
      (Submodule.Quotient.eq (N_X.submoduleOf E_X)).mp hqX.symm
    have hnZ : z - ∑ j, c j • eZ j ∈ N_Z :=
      (Submodule.Quotient.eq (N_Z.submoduleOf E_Z)).mp hqZ.symm
    exact ⟨c, x - ∑ j, c j • eX j, hnX, z - ∑ j, c j • eZ j, hnZ,
      (add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩
  · rintro ⟨c, nX, hnX, nZ, hnZ, rfl, rfl⟩
    have hj : ∀ j, (eX j, eZ j) ∈ L := fun j ↦
      (hasGoursat_iff_mem.mp h (eX j) (eZ j)).mpr
        ⟨heX_mem j, heZ_mem j, (heX_mk j).symm ▸ (heZ_mk j).symm⟩
    have hnXL : (nX, (0 : N)) ∈ L := mem_relKer.mp (h.2.2.1 ▸ hnX)
    have hnZL : ((0 : M), nZ) ∈ L := mem_relIndet.mp (h.2.2.2.1 ▸ hnZ)
    have hsumL : (∑ j, c j • eX j, ∑ j, c j • eZ j) ∈ L := by
      have hpair : (∑ j, c j • eX j, ∑ j, c j • eZ j) = ∑ j, c j • (eX j, eZ j) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair]
      exact L.sum_mem fun j _ ↦ L.smul_mem _ (hj j)
    simpa using L.add_mem (L.add_mem hsumL hnXL) hnZL

/-- Coset-block union decomposition of a submodule `L` with Goursat decomposition
`(E_X, N_X, E_Z, N_Z, φ)`. -/
theorem coe_eq_biUnion_blocks_of_hasGoursat {L : Submodule R (M × N)}
    {E_X N_X : Submodule R M} {E_Z N_Z : Submodule R N}
    {hNX : N_X ≤ E_X} {hNZ : N_Z ≤ E_Z}
    {φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)}
    (h : HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ) :
    (L : Set (M × N)) =
      ⋃ q : (E_X ⧸ N_X.submoduleOf E_X),
        {x : M | ∃ hx : x ∈ E_X, Submodule.Quotient.mk ⟨x, hx⟩ = q} ×ˢ
          {z : N | ∃ hz : z ∈ E_Z, Submodule.Quotient.mk ⟨z, hz⟩ = φ q} := by
  ext ⟨x, z⟩
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
  rw [hasGoursat_iff_mem.mp h x z]
  constructor
  · rintro ⟨hx, hz, hφ⟩
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, ⟨hx, rfl⟩, ⟨hz, hφ.symm⟩⟩
  · rintro ⟨q, ⟨hx, rfl⟩, ⟨hz, hqz⟩⟩
    exact ⟨hx, hz, hqz.symm⟩

/-- Distinct coset blocks in the Goursat decomposition are pairwise disjoint. -/
theorem pairwise_disjoint_blocks_of_hasGoursat
    (E_X N_X : Submodule R M) (E_Z N_Z : Submodule R N)
    (φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[R] (E_Z ⧸ N_Z.submoduleOf E_Z)) :
    Pairwise (Function.onFun Disjoint fun q : (E_X ⧸ N_X.submoduleOf E_X) ↦
      {x : M | ∃ hx : x ∈ E_X, Submodule.Quotient.mk ⟨x, hx⟩ = q} ×ˢ
        {z : N | ∃ hz : z ∈ E_Z, Submodule.Quotient.mk ⟨z, hz⟩ = φ q}) := by
  intro q₁ q₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro ⟨x, z⟩ ⟨⟨hx₁, hqx₁⟩, _⟩ ⟨⟨hx₂, hqx₂⟩, _⟩
  exact hne (hqx₁.symm.trans hqx₂)

end BasisAndBlocks

section GeneratorPresentation

variable {R M N U X : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]

/-- For nested submodules `W ≤ V ≤ U` and a linear map `π : U →ₗ[R] X`, the images `W.map π`
and `V.map π` coincide if and only if `(V ⊓ LinearMap.ker π) ⊔ W = V`. -/
theorem map_eq_map_iff_inf_ker_sup {W V : Submodule R U} (hWV : W ≤ V) (π : U →ₗ[R] X) :
    W.map π = V.map π ↔ (V ⊓ LinearMap.ker π) ⊔ W = V := by
  constructor
  · intro hmap
    apply le_antisymm (sup_le inf_le_left hWV)
    intro v hv
    have hvmap : π v ∈ W.map π := hmap ▸ mem_map_of_mem hv
    obtain ⟨w, hw, hpw⟩ := mem_map.mp hvmap
    have hvk : v - w ∈ V ⊓ LinearMap.ker π := by
      refine ⟨V.sub_mem hv (hWV hw), ?_⟩
      change π (v - w) = 0
      rw [map_sub, hpw, sub_self]
    have hv_eq : v = (v - w) + w := (sub_add_cancel v w).symm
    rw [hv_eq]
    exact Submodule.add_mem_sup hvk hw
  · intro hsup
    apply le_antisymm (Submodule.map_mono hWV)
    rintro x ⟨v, hv, rfl⟩
    rw [← hsup] at hv
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.mem_ker.mp hk.2, zero_add]
    exact mem_map_of_mem hw

@[simp]
theorem relDom_range_prod (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    (LinearMap.range (πX.prod πZ)).relDom = LinearMap.range πX := by
  ext x
  simp only [mem_relDom, LinearMap.mem_range, LinearMap.prod_apply, Prod.ext_iff]
  exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨πZ u, u, hu, rfl⟩⟩

@[simp]
theorem relRange_range_prod (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    (LinearMap.range (πX.prod πZ)).relRange = LinearMap.range πZ := by
  ext z
  simp only [mem_relRange, LinearMap.mem_range, LinearMap.prod_apply, Prod.ext_iff]
  exact ⟨fun ⟨_, u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨πX u, u, rfl, hu⟩⟩

@[simp]
theorem relKer_range_prod (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    (LinearMap.range (πX.prod πZ)).relKer = (LinearMap.ker πZ).map πX := by
  ext x
  simp only [mem_relKer, LinearMap.mem_range, LinearMap.prod_apply, Prod.ext_iff,
    Submodule.mem_map, LinearMap.mem_ker]
  exact ⟨fun ⟨u, hx, hz⟩ ↦ ⟨u, hz, hx⟩, fun ⟨u, hz, hx⟩ ↦ ⟨u, hx, hz⟩⟩

@[simp]
theorem relIndet_range_prod (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    (LinearMap.range (πX.prod πZ)).relIndet = (LinearMap.ker πX).map πZ := by
  ext z
  simp only [mem_relIndet, LinearMap.mem_range, LinearMap.prod_apply, Prod.ext_iff,
    Submodule.mem_map, LinearMap.mem_ker]
  exact ⟨fun ⟨u, hx, hz⟩ ↦ ⟨u, hx, hz⟩, fun ⟨u, hx, hz⟩ ↦ ⟨u, hx, hz⟩⟩

private def rangeProdLeftProj (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    U →ₗ[R] (LinearMap.range πX ⧸ ((LinearMap.ker πZ).map πX).submoduleOf (LinearMap.range πX)) :=
  (((LinearMap.ker πZ).map πX).submoduleOf (LinearMap.range πX)).mkQ.comp πX.rangeRestrict

private def rangeProdRightProj (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    U →ₗ[R] (LinearMap.range πZ ⧸ ((LinearMap.ker πX).map πZ).submoduleOf (LinearMap.range πZ)) :=
  (((LinearMap.ker πX).map πZ).submoduleOf (LinearMap.range πZ)).mkQ.comp πZ.rangeRestrict

private lemma ker_rangeProdLeftProj (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    LinearMap.ker (rangeProdLeftProj πX πZ) = LinearMap.ker πX ⊔ LinearMap.ker πZ := by
  ext u
  rw [LinearMap.mem_ker, rangeProdLeftProj, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_sup]
  change (∃ k, πZ k = 0 ∧ πX k = πX u) ↔ ∃ k₁, πX k₁ = 0 ∧ ∃ k₂, πZ k₂ = 0 ∧ k₁ + k₂ = u
  constructor
  · rintro ⟨k, hk, hkx⟩
    refine ⟨u - k, ?_, k, hk, sub_add_cancel u k⟩
    rw [map_sub, hkx, sub_self]
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    refine ⟨k₂, hk₂, ?_⟩
    rw [map_add, hk₁, zero_add]

private lemma ker_rangeProdRightProj (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    LinearMap.ker (rangeProdRightProj πX πZ) = LinearMap.ker πX ⊔ LinearMap.ker πZ := by
  ext u
  rw [LinearMap.mem_ker, rangeProdRightProj, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_sup]
  change (∃ k, πX k = 0 ∧ πZ k = πZ u) ↔ ∃ k₁, πX k₁ = 0 ∧ ∃ k₂, πZ k₂ = 0 ∧ k₁ + k₂ = u
  constructor
  · rintro ⟨k, hk, hkz⟩
    refine ⟨k, hk, u - k, ?_, add_sub_cancel k u⟩
    rw [map_sub, hkz, sub_self]
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    refine ⟨k₁, hk₁, ?_⟩
    rw [map_add, hk₂, add_zero]

/-- Canonical subquotient isomorphism for `LinearMap.range (πX.prod πZ)`. -/
noncomputable def rangeProdEquiv (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    (LinearMap.range πX ⧸ ((LinearMap.ker πZ).map πX).submoduleOf (LinearMap.range πX)) ≃ₗ[R]
      (LinearMap.range πZ ⧸ ((LinearMap.ker πX).map πZ).submoduleOf (LinearMap.range πZ)) :=
  LinearMap.equivOfSurjectiveOfKerEq
    (rangeProdLeftProj πX πZ) (rangeProdRightProj πX πZ)
    (fun q ↦ by
      obtain ⟨⟨_, u, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨u, rfl⟩)
    (fun q ↦ by
      obtain ⟨⟨_, u, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨u, rfl⟩)
    ((ker_rangeProdLeftProj πX πZ).trans (ker_rangeProdRightProj πX πZ).symm)

@[simp]
theorem rangeProdEquiv_mk (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) (u : U) :
    rangeProdEquiv πX πZ (Submodule.Quotient.mk ⟨πX u, ⟨u, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨πZ u, ⟨u, rfl⟩⟩ :=
  LinearMap.equivOfSurjectiveOfKerEq_apply (rangeProdLeftProj πX πZ) (rangeProdRightProj πX πZ)
    _ _ _ u

/-- The range `LinearMap.range (πX.prod πZ)` satisfies `HasGoursat` with ambient submodules
`LinearMap.range πX`, `LinearMap.range πZ` and kernel/indeterminacy `(LinearMap.ker πZ).map πX`,
`(LinearMap.ker πX).map πZ`. -/
theorem hasGoursat_range_prod (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    HasGoursat (LinearMap.range (πX.prod πZ))
      (LinearMap.range πX) ((LinearMap.ker πZ).map πX)
      (LinearMap.range πZ) ((LinearMap.ker πX).map πZ)
      LinearMap.map_le_range LinearMap.map_le_range
      (rangeProdEquiv πX πZ) := by
  refine ⟨relDom_range_prod πX πZ, relRange_range_prod πX πZ,
    relKer_range_prod πX πZ, relIndet_range_prod πX πZ, ?_⟩
  rintro x z ⟨u, huxz⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huxz
  exact ⟨⟨u, rfl⟩, ⟨u, rfl⟩, rangeProdEquiv_mk πX πZ u⟩

/-- The joint range `LinearMap.range (πX.prod πZ)` splits as the Cartesian product
`(LinearMap.range πX).prod (LinearMap.range πZ)` if and only if
`LinearMap.ker πX ⊔ LinearMap.ker πZ = ⊤`. -/
theorem range_prod_eq_prod_iff_ker_sup_eq_top (πX : U →ₗ[R] M) (πZ : U →ₗ[R] N) :
    LinearMap.range (πX.prod πZ) = (LinearMap.range πX).prod (LinearMap.range πZ) ↔
      LinearMap.ker πX ⊔ LinearMap.ker πZ = ⊤ := by
  have hiff :
      LinearMap.range (πX.prod πZ) = (LinearMap.range πX).prod (LinearMap.range πZ) ↔
        LinearMap.range πX = (LinearMap.ker πZ).map πX :=
    (hasGoursat_tfae_eq_prod (hasGoursat_range_prod πX πZ)).out 1 2
  rw [hiff, eq_comm, ← Submodule.map_top πX, map_eq_map_iff_inf_ker_sup le_top πX, top_inf_eq]

end GeneratorPresentation

section Intersection

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Diagonal quotient embedding of `(E₁ ⊓ E₂) ⧸ (N₁ ⊓ N₂).submoduleOf (E₁ ⊓ E₂)` into the
product `(E₁ ⧸ N₁.submoduleOf E₁) × (E₂ ⧸ N₂.submoduleOf E₂)`. -/
@[expose]
def diagQuotLeft (E₁ N₁ E₂ N₂ : Submodule R M) :
    ((E₁ ⊓ E₂ : Submodule R M) ⧸ (N₁ ⊓ N₂).submoduleOf (E₁ ⊓ E₂)) →ₗ[R]
      (E₁ ⧸ N₁.submoduleOf E₁) × (E₂ ⧸ N₂.submoduleOf E₂) :=
  ((N₁ ⊓ N₂).submoduleOf (E₁ ⊓ E₂)).liftQ
    (((N₁.submoduleOf E₁).mkQ.comp (Submodule.inclusion inf_le_left)).prod
      ((N₂.submoduleOf E₂).mkQ.comp (Submodule.inclusion inf_le_right)))
    (fun _ hx ↦ by
      rw [LinearMap.mem_ker, Prod.ext_iff]
      exact ⟨(Submodule.Quotient.mk_eq_zero _).mpr hx.1,
        (Submodule.Quotient.mk_eq_zero _).mpr hx.2⟩)

@[simp]
theorem diagQuotLeft_mk (E₁ N₁ E₂ N₂ : Submodule R M) (x : (E₁ ⊓ E₂ : Submodule R M)) :
    diagQuotLeft E₁ N₁ E₂ N₂ (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ⟨x.1, x.2.1⟩, Submodule.Quotient.mk ⟨x.1, x.2.2⟩) :=
  rfl

/-- `Submodule.diagQuotLeft` is injective. -/
theorem diagQuotLeft_injective (E₁ N₁ E₂ N₂ : Submodule R M) :
    Function.Injective (diagQuotLeft E₁ N₁ E₂ N₂) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [diagQuotLeft_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hq.1, hq.2⟩

/-- Right-hand diagonal quotient embedding of `(E₁ ⊓ E₂) ⧸ (N₁ ⊓ N₂).submoduleOf (E₁ ⊓ E₂)` into
`(E₁ ⧸ N₁.submoduleOf E₁) × (E₂ ⧸ N₂.submoduleOf E₂)`. -/
@[expose]
def diagQuotRight (E₁ N₁ E₂ N₂ : Submodule R N) :
    ((E₁ ⊓ E₂ : Submodule R N) ⧸ (N₁ ⊓ N₂).submoduleOf (E₁ ⊓ E₂)) →ₗ[R]
      (E₁ ⧸ N₁.submoduleOf E₁) × (E₂ ⧸ N₂.submoduleOf E₂) :=
  diagQuotLeft E₁ N₁ E₂ N₂

@[simp]
theorem diagQuotRight_mk (E₁ N₁ E₂ N₂ : Submodule R N) (z : (E₁ ⊓ E₂ : Submodule R N)) :
    diagQuotRight E₁ N₁ E₂ N₂ (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk ⟨z.1, z.2.1⟩, Submodule.Quotient.mk ⟨z.1, z.2.2⟩) :=
  rfl

/-- `Submodule.diagQuotRight` is injective. -/
theorem diagQuotRight_injective (E₁ N₁ E₂ N₂ : Submodule R N) :
    Function.Injective (diagQuotRight E₁ N₁ E₂ N₂) :=
  diagQuotLeft_injective E₁ N₁ E₂ N₂

/-- Intermediate left subquotient submodule `U_sub` for the intersection of two Goursat
relations. -/
abbrev goursatInfLeftSub
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    Submodule R ((E_X₁ ⊓ E_X₂ : Submodule R M) ⧸ (N_X₁ ⊓ N_X₂).submoduleOf (E_X₁ ⊓ E_X₂)) :=
  (LinearMap.range (diagQuotRight E_Z₁ N_Z₁ E_Z₂ N_Z₂)).comap
    ((φ₁.prodCongr φ₂).toLinearMap.comp (diagQuotLeft E_X₁ N_X₁ E_X₂ N_X₂))

/-- Intermediate right subquotient submodule `V_sub` for the intersection of two Goursat
relations. -/
abbrev goursatInfRightSub
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    Submodule R ((E_Z₁ ⊓ E_Z₂ : Submodule R N) ⧸ (N_Z₁ ⊓ N_Z₂).submoduleOf (E_Z₁ ⊓ E_Z₂)) :=
  (LinearMap.range ((φ₁.prodCongr φ₂).toLinearMap.comp
    (diagQuotLeft E_X₁ N_X₁ E_X₂ N_X₂))).comap (diagQuotRight E_Z₁ N_Z₁ E_Z₂ N_Z₂)

/-- Intermediate domain submodule `T` for the intersection of two Goursat relations. -/
@[expose]
def goursatInfDom
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    Submodule R M :=
  ((goursatInfLeftSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂).comap
    ((N_X₁ ⊓ N_X₂).submoduleOf (E_X₁ ⊓ E_X₂)).mkQ).map (E_X₁ ⊓ E_X₂).subtype

/-- Intermediate range submodule `W` for the intersection of two Goursat relations. -/
@[expose]
def goursatInfRange
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    Submodule R N :=
  ((goursatInfRightSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂).comap
    ((N_Z₁ ⊓ N_Z₂).submoduleOf (E_Z₁ ⊓ E_Z₂)).mkQ).map (E_Z₁ ⊓ E_Z₂).subtype

/-- The intermediate domain `goursatInfDom` is contained in `E_X₁ ⊓ E_X₂`. -/
theorem goursatInfDom_le_inf
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ ≤ E_X₁ ⊓ E_X₂ :=
  Submodule.map_subtype_le (E_X₁ ⊓ E_X₂) _

/-- The intersection `N_X₁ ⊓ N_X₂` is contained in `goursatInfDom`. -/
theorem inf_le_goursatInfDom
    {E_X₁ N_X₁ : Submodule R M} (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    {E_X₂ N_X₂ : Submodule R M} (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂))
    (hNX₁ : N_X₁ ≤ E_X₁) (hNX₂ : N_X₂ ≤ E_X₂) :
    N_X₁ ⊓ N_X₂ ≤ goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ := by
  intro x hx
  have hxE : x ∈ E_X₁ ⊓ E_X₂ := ⟨hNX₁ hx.1, hNX₂ hx.2⟩
  refine Submodule.mem_map.mpr ⟨(⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M)), ?_, rfl⟩
  have hmk : (Submodule.Quotient.mk (⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M)) :
      (E_X₁ ⊓ E_X₂ : Submodule R M) ⧸ (N_X₁ ⊓ N_X₂).submoduleOf (E_X₁ ⊓ E_X₂)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [Submodule.mem_comap, Submodule.mkQ_apply, hmk]
  exact Submodule.zero_mem _

/-- The intermediate range `goursatInfRange` is contained in `E_Z₁ ⊓ E_Z₂`. -/
theorem goursatInfRange_le_inf
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ ≤ E_Z₁ ⊓ E_Z₂ :=
  Submodule.map_subtype_le (E_Z₁ ⊓ E_Z₂) _

/-- The intersection `N_Z₁ ⊓ N_Z₂` is contained in `goursatInfRange`. -/
theorem inf_le_goursatInfRange
    (E_X₁ N_X₁ : Submodule R M) {E_Z₁ N_Z₁ : Submodule R N}
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) {E_Z₂ N_Z₂ : Submodule R N}
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂))
    (hNZ₁ : N_Z₁ ≤ E_Z₁) (hNZ₂ : N_Z₂ ≤ E_Z₂) :
    N_Z₁ ⊓ N_Z₂ ≤ goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ := by
  intro z hz
  have hzE : z ∈ E_Z₁ ⊓ E_Z₂ := ⟨hNZ₁ hz.1, hNZ₂ hz.2⟩
  refine Submodule.mem_map.mpr ⟨(⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N)), ?_, rfl⟩
  have hmk : (Submodule.Quotient.mk (⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N)) :
      (E_Z₁ ⊓ E_Z₂ : Submodule R N) ⧸ (N_Z₁ ⊓ N_Z₂).submoduleOf (E_Z₁ ⊓ E_Z₂)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  rw [Submodule.mem_comap, Submodule.mkQ_apply, hmk]
  exact Submodule.zero_mem _

private noncomputable def quotSubmoduleOfComapEquiv {X : Type*} [AddCommGroup X] [Module R X]
    (B K : Submodule R X) (U : Submodule R (B ⧸ K.submoduleOf B))
    (T : Submodule R X) (hT : T = (U.comap (K.submoduleOf B).mkQ).map B.subtype) :
    (T ⧸ K.submoduleOf T) ≃ₗ[R] U := by
  subst hT
  have hTB : (U.comap (K.submoduleOf B).mkQ).map B.subtype ≤ B := Submodule.map_subtype_le B _
  let ψ : (U.comap (K.submoduleOf B).mkQ).map B.subtype →ₗ[R] U :=
    ((K.submoduleOf B).mkQ.comp (Submodule.inclusion hTB)).codRestrict U fun x ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp x.2
      have hy_eq : y = ⟨x.1, hTB x.2⟩ := Subtype.ext hyx
      change (K.submoduleOf B).mkQ ⟨x.1, hTB x.2⟩ ∈ U
      rw [← hy_eq]
      exact hy
  have hker : K.submoduleOf ((U.comap (K.submoduleOf B).mkQ).map B.subtype) = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change x.1 ∈ K ↔ (Submodule.Quotient.mk ⟨x.1, hTB x.2⟩ : B ⧸ K.submoduleOf B) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hxT : x ∈ (U.comap (K.submoduleOf B).mkQ).map B.subtype :=
      Submodule.mem_map.mpr ⟨⟨x, hx⟩, hq, rfl⟩
    exact ⟨⟨x, hxT⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hsurj)

private lemma quotSubmoduleOfComapEquiv_mk {X : Type*} [AddCommGroup X] [Module R X]
    (B K : Submodule R X) (U : Submodule R (B ⧸ K.submoduleOf B))
    (T : Submodule R X) (hT : T = (U.comap (K.submoduleOf B).mkQ).map B.subtype)
    (x : X) (hxT : x ∈ T) (hxB : x ∈ B) :
    (quotSubmoduleOfComapEquiv B K U T hT (Submodule.Quotient.mk ⟨x, hxT⟩) :
      B ⧸ K.submoduleOf B) = Submodule.Quotient.mk ⟨x, hxB⟩ := by
  subst hT
  rfl

private noncomputable def quotComapRangeEquiv {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] C) (g : B →ₗ[R] C) (hf : Function.Injective f) (hg : Function.Injective g) :
    (LinearMap.range g).comap f ≃ₗ[R] (LinearMap.range f).comap g :=
  let eL : (LinearMap.range g).comap f ≃ₗ[R]
      ((LinearMap.range f ⊓ LinearMap.range g : Submodule R C)) :=
    LinearEquiv.ofBijective
      ((f.comp ((LinearMap.range g).comap f).subtype).codRestrict
        (LinearMap.range f ⊓ LinearMap.range g) fun a ↦ ⟨⟨a.1, rfl⟩, a.2⟩)
      ⟨fun a₁ a₂ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
       fun y ↦ by
         rcases y with ⟨c, ⟨a, ha⟩, ⟨b, hb⟩⟩
         exact ⟨⟨a, ⟨b, hb.trans ha.symm⟩⟩, Subtype.ext ha⟩⟩
  let eR : (LinearMap.range f).comap g ≃ₗ[R]
      ((LinearMap.range f ⊓ LinearMap.range g : Submodule R C)) :=
    LinearEquiv.ofBijective
      ((g.comp ((LinearMap.range f).comap g).subtype).codRestrict
        (LinearMap.range f ⊓ LinearMap.range g) fun b ↦ ⟨b.2, ⟨b.1, rfl⟩⟩)
      ⟨fun b₁ b₂ h ↦ Subtype.ext (hg (congrArg Subtype.val h)),
       fun y ↦ by
         rcases y with ⟨c, ⟨a, ha⟩, ⟨b, hb⟩⟩
         exact ⟨⟨b, ⟨a, ha.trans hb.symm⟩⟩, Subtype.ext hb⟩⟩
  eL.trans eR.symm

private lemma quotComapRangeEquiv_eq_iff {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] C) (g : B →ₗ[R] C) (hf : Function.Injective f) (hg : Function.Injective g)
    (a : (LinearMap.range g).comap f) (b : (LinearMap.range f).comap g) :
    quotComapRangeEquiv f g hf hg a = b ↔ f a.1 = g b.1 := by
  dsimp only [quotComapRangeEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  exact Subtype.ext_iff

/-- Subquotient equivalence `φ_inf` for the intersection of two Goursat relations. -/
noncomputable def goursatInfEquiv
    (E_X₁ N_X₁ : Submodule R M) (E_Z₁ N_Z₁ : Submodule R N)
    (φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁))
    (E_X₂ N_X₂ : Submodule R M) (E_Z₂ N_Z₂ : Submodule R N)
    (φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)) :
    (goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ ⧸
      (N_X₁ ⊓ N_X₂).submoduleOf
        (goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂)) ≃ₗ[R]
      (goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ ⧸
        (N_Z₁ ⊓ N_Z₂).submoduleOf
          (goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂)) :=
  let U_sub := goursatInfLeftSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂
  let V_sub := goursatInfRightSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂
  let eL := quotSubmoduleOfComapEquiv (E_X₁ ⊓ E_X₂) (N_X₁ ⊓ N_X₂) U_sub
    (goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂) rfl
  let eM := quotComapRangeEquiv
    ((φ₁.prodCongr φ₂).toLinearMap.comp (diagQuotLeft E_X₁ N_X₁ E_X₂ N_X₂))
    (diagQuotRight E_Z₁ N_Z₁ E_Z₂ N_Z₂)
    ((φ₁.prodCongr φ₂).injective.comp (diagQuotLeft_injective E_X₁ N_X₁ E_X₂ N_X₂))
    (diagQuotRight_injective E_Z₁ N_Z₁ E_Z₂ N_Z₂)
  let eR := quotSubmoduleOfComapEquiv (E_Z₁ ⊓ E_Z₂) (N_Z₁ ⊓ N_Z₂) V_sub
    (goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂) rfl
  (eL.trans eM).trans eR.symm

/-- Goursat decomposition of the intersection `L₁ ⊓ L₂` of two Goursat submodules. -/
theorem hasGoursat_inf {L₁ L₂ : Submodule R (M × N)}
    {E_X₁ N_X₁ E_X₂ N_X₂ : Submodule R M} {E_Z₁ N_Z₁ E_Z₂ N_Z₂ : Submodule R N}
    {hNX₁ : N_X₁ ≤ E_X₁} {hNZ₁ : N_Z₁ ≤ E_Z₁}
    {φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁)}
    {hNX₂ : N_X₂ ≤ E_X₂} {hNZ₂ : N_Z₂ ≤ E_Z₂}
    {φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)}
    (h₁ : HasGoursat L₁ E_X₁ N_X₁ E_Z₁ N_Z₁ hNX₁ hNZ₁ φ₁)
    (h₂ : HasGoursat L₂ E_X₂ N_X₂ E_Z₂ N_Z₂ hNX₂ hNZ₂ φ₂) :
    HasGoursat (L₁ ⊓ L₂)
      (goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂)
      (N_X₁ ⊓ N_X₂)
      (goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂)
      (N_Z₁ ⊓ N_Z₂)
      (inf_le_goursatInfDom E_Z₁ N_Z₁ φ₁ E_Z₂ N_Z₂ φ₂ hNX₁ hNX₂)
      (inf_le_goursatInfRange E_X₁ N_X₁ φ₁ E_X₂ N_X₂ φ₂ hNZ₁ hNZ₂)
      (goursatInfEquiv E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂) := by
  rw [hasGoursat_iff_mem]
  intro x z
  rw [Submodule.mem_inf, hasGoursat_iff_mem.mp h₁ x z, hasGoursat_iff_mem.mp h₂ x z]
  constructor
  · rintro ⟨⟨hx₁, hz₁, hφ₁⟩, ⟨hx₂, hz₂, hφ₂⟩⟩
    have hxE : x ∈ E_X₁ ⊓ E_X₂ := ⟨hx₁, hx₂⟩
    have hzE : z ∈ E_Z₁ ⊓ E_Z₂ := ⟨hz₁, hz₂⟩
    have hdiag :
        ((φ₁.prodCongr φ₂).toLinearMap.comp (diagQuotLeft E_X₁ N_X₁ E_X₂ N_X₂))
          (Submodule.Quotient.mk (⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M))) =
        diagQuotRight E_Z₁ N_Z₁ E_Z₂ N_Z₂
          (Submodule.Quotient.mk (⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N))) := by
      simp [hφ₁, hφ₂]
    have hxU : Submodule.Quotient.mk (⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M)) ∈
        goursatInfLeftSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ :=
      ⟨Submodule.Quotient.mk ⟨z, hzE⟩, hdiag.symm⟩
    have hzV : Submodule.Quotient.mk (⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N)) ∈
        goursatInfRightSub E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ :=
      ⟨Submodule.Quotient.mk ⟨x, hxE⟩, hdiag⟩
    have hxT : x ∈ goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ :=
      Submodule.mem_map.mpr ⟨(⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M)), hxU, rfl⟩
    have hzW : z ∈ goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ :=
      Submodule.mem_map.mpr ⟨(⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N)), hzV, rfl⟩
    refine ⟨hxT, hzW, ?_⟩
    dsimp only [goursatInfEquiv]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
      quotComapRangeEquiv_eq_iff]
    exact hdiag
  · rintro ⟨hxT, hzW, hφ⟩
    have hxE : x ∈ E_X₁ ⊓ E_X₂ :=
      goursatInfDom_le_inf E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ hxT
    have hzE : z ∈ E_Z₁ ⊓ E_Z₂ :=
      goursatInfRange_le_inf E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂ hzW
    dsimp only [goursatInfEquiv] at hφ
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
      quotComapRangeEquiv_eq_iff] at hφ
    have hdiag :
        ((φ₁.prodCongr φ₂).toLinearMap.comp (diagQuotLeft E_X₁ N_X₁ E_X₂ N_X₂))
          (Submodule.Quotient.mk (⟨x, hxE⟩ : (E_X₁ ⊓ E_X₂ : Submodule R M))) =
        diagQuotRight E_Z₁ N_Z₁ E_Z₂ N_Z₂
          (Submodule.Quotient.mk (⟨z, hzE⟩ : (E_Z₁ ⊓ E_Z₂ : Submodule R N))) :=
      hφ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, diagQuotLeft_mk,
      LinearEquiv.prodCongr_apply, diagQuotRight_mk, Prod.ext_iff] at hdiag
    exact ⟨⟨hxE.1, hzE.1, hdiag.1⟩, ⟨hxE.2, hzE.2, hdiag.2⟩⟩

/-- Existential formulation of `Submodule.hasGoursat_inf` providing intermediate submodules
`N_X₁ ⊓ N_X₂ ≤ T ≤ E_X₁ ⊓ E_X₂` and `N_Z₁ ⊓ N_Z₂ ≤ W ≤ E_Z₁ ⊓ E_Z₂`. -/
theorem exists_hasGoursat_inf {L₁ L₂ : Submodule R (M × N)}
    {E_X₁ N_X₁ E_X₂ N_X₂ : Submodule R M} {E_Z₁ N_Z₁ E_Z₂ N_Z₂ : Submodule R N}
    {hNX₁ : N_X₁ ≤ E_X₁} {hNZ₁ : N_Z₁ ≤ E_Z₁}
    {φ₁ : (E_X₁ ⧸ N_X₁.submoduleOf E_X₁) ≃ₗ[R] (E_Z₁ ⧸ N_Z₁.submoduleOf E_Z₁)}
    {hNX₂ : N_X₂ ≤ E_X₂} {hNZ₂ : N_Z₂ ≤ E_Z₂}
    {φ₂ : (E_X₂ ⧸ N_X₂.submoduleOf E_X₂) ≃ₗ[R] (E_Z₂ ⧸ N_Z₂.submoduleOf E_Z₂)}
    (h₁ : HasGoursat L₁ E_X₁ N_X₁ E_Z₁ N_Z₁ hNX₁ hNZ₁ φ₁)
    (h₂ : HasGoursat L₂ E_X₂ N_X₂ E_Z₂ N_Z₂ hNX₂ hNZ₂ φ₂) :
    ∃ (T : Submodule R M) (W : Submodule R N)
      (hNT : N_X₁ ⊓ N_X₂ ≤ T) (_ : T ≤ E_X₁ ⊓ E_X₂)
      (hNW : N_Z₁ ⊓ N_Z₂ ≤ W) (_ : W ≤ E_Z₁ ⊓ E_Z₂)
      (φ_inf : (T ⧸ (N_X₁ ⊓ N_X₂).submoduleOf T) ≃ₗ[R]
        (W ⧸ (N_Z₁ ⊓ N_Z₂).submoduleOf W)),
      HasGoursat (L₁ ⊓ L₂) T (N_X₁ ⊓ N_X₂) W (N_Z₁ ⊓ N_Z₂) hNT hNW φ_inf :=
  ⟨goursatInfDom E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂,
    goursatInfRange E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂,
    inf_le_goursatInfDom E_Z₁ N_Z₁ φ₁ E_Z₂ N_Z₂ φ₂ hNX₁ hNX₂,
    goursatInfDom_le_inf E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂,
    inf_le_goursatInfRange E_X₁ N_X₁ φ₁ E_X₂ N_X₂ φ₂ hNZ₁ hNZ₂,
    goursatInfRange_le_inf E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂,
    goursatInfEquiv E_X₁ N_X₁ E_Z₁ N_Z₁ φ₁ E_X₂ N_X₂ E_Z₂ N_Z₂ φ₂,
    hasGoursat_inf h₁ h₂⟩

end Intersection

section Witnesses

private def ratRelOne : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)) where
  carrier := {p | p.1 0 = p.2 1}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ (h₁ : x₁ 0 = z₁ 1) (h₂ : x₂ 0 = z₂ 1)
    change x₁ 0 + x₂ 0 = z₁ 1 + z₂ 1
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨x, z⟩ (h : x 0 = z 1)
    change c * x 0 = c * z 1
    rw [h]

private def ratRelTwo : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)) where
  carrier := {p | p.1 1 = p.2 1}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ (h₁ : x₁ 1 = z₁ 1) (h₂ : x₂ 1 = z₂ 1)
    change x₁ 1 + x₂ 1 = z₁ 1 + z₂ 1
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨x, z⟩ (h : x 1 = z 1)
    change c * x 1 = c * z 1
    rw [h]

private def ratKerOne : Submodule ℚ (Fin 2 → ℚ) where
  carrier := {x | x 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    rintro x₁ x₂ (h₁ : x₁ 0 = 0) (h₂ : x₂ 0 = 0)
    change x₁ 0 + x₂ 0 = 0
    rw [h₁, h₂, add_zero]
  smul_mem' := by
    rintro c x (h : x 0 = 0)
    change c * x 0 = 0
    rw [h, mul_zero]

private def ratIndetOne : Submodule ℚ (Fin 2 → ℚ) where
  carrier := {z | z 1 = 0}
  zero_mem' := rfl
  add_mem' := by
    rintro z₁ z₂ (h₁ : z₁ 1 = 0) (h₂ : z₂ 1 = 0)
    change z₁ 1 + z₂ 1 = 0
    rw [h₁, h₂, add_zero]
  smul_mem' := by
    rintro c z (h : z 1 = 0)
    change c * z 1 = 0
    rw [h, mul_zero]

private noncomputable def ratEquivLeft :
    ((⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸ ratKerOne.submoduleOf ⊤) ≃ₗ[ℚ] ℚ :=
  let pL : (⊤ : Submodule ℚ (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (Submodule.quotEquivOfEq _ _ (by ext ⟨x, _⟩; rfl)).trans
    (pL.quotKerEquivOfSurjective fun q ↦ ⟨⟨![q, 0], trivial⟩, rfl⟩)

private noncomputable def ratEquivRight :
    ((⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸ ratIndetOne.submoduleOf ⊤) ≃ₗ[ℚ] ℚ :=
  let pR : (⊤ : Submodule ℚ (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
    { toFun := fun z ↦ z.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (Submodule.quotEquivOfEq _ _ (by ext ⟨z, _⟩; rfl)).trans
    (pR.quotKerEquivOfSurjective fun q ↦ ⟨⟨![0, q], trivial⟩, rfl⟩)

private noncomputable def ratEquivOne :
    ((⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸ ratKerOne.submoduleOf ⊤) ≃ₗ[ℚ]
      ((⊤ : Submodule ℚ (Fin 2 → ℚ)) ⧸ ratIndetOne.submoduleOf ⊤) :=
  ratEquivLeft.trans ratEquivRight.symm

private lemma hasGoursat_ratRelOne :
    HasGoursat ratRelOne ⊤ ratKerOne ⊤ ratIndetOne le_top le_top ratEquivOne := by
  rw [hasGoursat_iff_mem]
  intro x z
  have hiff : ratEquivOne (Submodule.Quotient.mk ⟨x, trivial⟩) =
      Submodule.Quotient.mk ⟨z, trivial⟩ ↔ x 0 = z 1 := by
    rw [← ratEquivRight.injective.eq_iff]
    simp only [ratEquivOne, LinearEquiv.trans_apply, ratEquivRight.apply_symm_apply]
    rfl
  refine ⟨fun h ↦ ⟨trivial, trivial, hiff.mpr h⟩, fun ⟨_, _, h⟩ ↦ hiff.mp h⟩

/-- Positive witness on `(Fin 2 → ℚ) × (Fin 2 → ℚ)`: there exists a nontrivial Goursat
submodule `L` with proper nonzero kernel `⊥ < N_X < E_X` and proper nonzero indeterminacy
`⊥ < N_Z < E_Z`. -/
theorem exists_nontrivial_hasGoursat_rat :
    ∃ (L : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
      (E_X N_X E_Z N_Z : Submodule ℚ (Fin 2 → ℚ))
      (hNX : N_X ≤ E_X) (hNZ : N_Z ≤ E_Z)
      (φ : (E_X ⧸ N_X.submoduleOf E_X) ≃ₗ[ℚ] (E_Z ⧸ N_Z.submoduleOf E_Z)),
      HasGoursat L E_X N_X E_Z N_Z hNX hNZ φ ∧
        ⊥ < N_X ∧ N_X < E_X ∧ ⊥ < N_Z ∧ N_Z < E_Z := by
  have hKerBot : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < ratKerOne := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈ ratKerOne := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 : (![0, 1] : Fin 2 → ℚ) 1 = (0 : Fin 2 → ℚ) 1 := congrFun hmem 1
    simp at h1
  have hKerTop : ratKerOne < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ ratKerOne := htop ▸ trivial
    change (![1, 0] : Fin 2 → ℚ) 0 = 0 at hmem
    simp at hmem
  have hIndBot : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < ratIndetOne := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ ratIndetOne := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : (![1, 0] : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0 := congrFun hmem 0
    simp at h0
  have hIndTop : ratIndetOne < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈ ratIndetOne := htop ▸ trivial
    change (![0, 1] : Fin 2 → ℚ) 1 = 0 at hmem
    simp at hmem
  exact ⟨ratRelOne, ⊤, ratKerOne, ⊤, ratIndetOne, le_top, le_top, ratEquivOne,
    hasGoursat_ratRelOne, hKerBot, hKerTop, hIndBot, hIndTop⟩

/-- Negative witness on `(Fin 2 → ℚ) × (Fin 2 → ℚ)`: there exist Goursat submodules `L₁, L₂`
such that `L₁` is neither a Cartesian product `A.prod B` nor a graph `f.graph`, and the
intersection `(L₁ ⊓ L₂).relDom` is strictly smaller than `L₁.relDom ⊓ L₂.relDom`. -/
theorem exists_not_eq_prod_and_strict_inf_dom_rat :
    ∃ (L₁ L₂ : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))),
      (¬ ∃ A B : Submodule ℚ (Fin 2 → ℚ), L₁ = A.prod B) ∧
      (¬ ∃ f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), L₁ = f.graph) ∧
      (L₁ ⊓ L₂).relDom < L₁.relDom ⊓ L₂.relDom := by
  refine ⟨ratRelOne, ratRelTwo, ?_, ?_, ?_⟩
  · rw [exists_eq_prod_iff_of_hasGoursat hasGoursat_ratRelOne]
    intro htop
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ ratKerOne := htop ▸ trivial
    change (![1, 0] : Fin 2 → ℚ) 0 = 0 at hmem
    simp at hmem
  · rw [exists_eq_graph_iff]
    rintro ⟨_, hind⟩
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ ratRelOne.relIndet := mem_relIndet.mpr rfl
    rw [hind, Submodule.mem_bot] at hmem
    have h0 : (![1, 0] : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0 := congrFun hmem 0
    simp at h0
  · refine lt_of_le_of_ne (le_inf (relDom_mono inf_le_left) (relDom_mono inf_le_right)) ?_
    intro heq
    have hdom₁ : (![1, 0] : Fin 2 → ℚ) ∈ ratRelOne.relDom :=
      mem_relDom.mpr ⟨![0, 1], rfl⟩
    have hdom₂ : (![1, 0] : Fin 2 → ℚ) ∈ ratRelTwo.relDom :=
      mem_relDom.mpr ⟨![0, 0], rfl⟩
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ (ratRelOne ⊓ ratRelTwo).relDom :=
      heq ▸ ⟨hdom₁, hdom₂⟩
    obtain ⟨z, hz₁, hz₂⟩ := mem_relDom.mp hmem
    change (1 : ℚ) = z 1 at hz₁
    change (0 : ℚ) = z 1 at hz₂
    exact one_ne_zero (hz₁.trans hz₂.symm)

end Witnesses

end Submodule
