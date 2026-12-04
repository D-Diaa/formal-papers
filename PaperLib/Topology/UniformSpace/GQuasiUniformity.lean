/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.UniformCharacter

/-!
# Generalized Quasi-Uniformities ($g$-Quasi-Uniformities) and Their Bases

Under standard Lean axioms, this module develops generalized quasi-uniformities
(`PaperLib.QuasiUniformity.IsGQuasiUniformity`, introduced by Deb Ray and Bhowmick) and
generalized quasi-uniformity bases (`PaperLib.QuasiUniformity.IsGQuasiUniformityBase`) on top of
`IsEntourage`, `entourageComp`, `IsQuasiUniformity`, `QuasiUniformity.preUniformityOfBase`, and
`QuasiUniformity.IsQuasiUniformityBase`:

1. **Generalized quasi-uniformities**: `PaperLib.QuasiUniformity.IsGQuasiUniformity 𝒰` requiring
   `𝒰.Nonempty`, every `U ∈ 𝒰` is an entourage ($\Delta_X \subseteq U$), upward closure under
   supersets, and composition halving ($\forall U \in \mathcal{U},\ \exists V \in \mathcal{U},\
   V \circ V \subseteq U$), omitting binary intersection closure. Includes comparison with
   quasi-uniformities (`PaperLib.QuasiUniformity.isGQuasiUniformity_of_isQuasiUniformity`,
   `PaperLib.QuasiUniformity.isQuasiUniformity_iff_isGQuasiUniformity_and_inter`) and closure
   under relational inversion, pullback, and subspace restriction.
2. **Base characterization**: `PaperLib.QuasiUniformity.IsGQuasiUniformityBase ℬ` ($\mathcal{B}$ is
   nonempty, consists of entourages, and satisfies composition halving on $\mathcal{B}$) generates
   the unique generalized quasi-uniformity `QuasiUniformity.preUniformityOfBase ℬ` having
   $\mathcal{B}$ as a base (`PaperLib.QuasiUniformity.existsUnique_isGQuasiUniformity_of_base`).
3. **Strict separation from quasi-uniformities**: a concrete `Fin 3` witness
   (`PaperLib.QuasiUniformity.fin3GQuasiUniformity`) whose generated family is a generalized
   quasi-uniformity failing binary intersection closure.

## Main definitions

Inside `namespace PaperLib.QuasiUniformity`:

- `IsGQuasiUniformity`: generalized quasi-uniformities on a type `X`.
- `IsGQuasiUniformityBase`: generalized quasi-uniformity bases on a type `X`.
- `fin3RelA`, `fin3RelB`, `fin3GQuasiUniformity`: concrete `Fin 3` relations and generated family
  separating generalized quasi-uniformities from quasi-uniformities.

## Main results

Inside `namespace PaperLib.QuasiUniformity`:

- `isGQuasiUniformity_of_isQuasiUniformity`, `isQuasiUniformity_iff_isGQuasiUniformity_and_inter`:
  every quasi-uniformity is a generalized quasi-uniformity, and a generalized quasi-uniformity is a
  quasi-uniformity if and only if it is closed under binary intersections.
- `IsGQuasiUniformity.image_entourageSymm`, `isGQuasiUniformity_image_entourageSymm_iff`,
  `IsGQuasiUniformity.comap`, `IsGQuasiUniformity.subspace`: closure of generalized
  quasi-uniformities under conjugate inversion, pullback, and subspace restriction.
- `isGQuasiUniformity_preUniformityOfBase`, `IsGQuasiUniformity.preUniformityOfBase_eq`,
  `isGQuasiUniformityBase_iff_base`, `existsUnique_isGQuasiUniformity_of_base`: base
  characterization and unique generation via `QuasiUniformity.preUniformityOfBase`.
- `isGQuasiUniformity_fin3GQuasiUniformity`, `not_isQuasiUniformity_fin3GQuasiUniformity`,
  `exists_isGQuasiUniformity_and_not_isQuasiUniformity`: strict separation between generalized
  quasi-uniformities and quasi-uniformities on `Fin 3`.

## Implementation notes

All public declarations live under `namespace PaperLib.QuasiUniformity` inside a plain
`public section`, with targeted `@[expose]` applied only to definitions whose unfolding is part of
the public API. All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

- P. Fletcher and W. F. Lindgren, *Quasi-uniform spaces*, Marcel Dekker, 1982.

## Tags

generalized quasi-uniformity, g-quasi uniformity, entourage, quasi-uniformity base
-/

public section

open Set QuasiUniformity

namespace PaperLib.QuasiUniformity

section GQuasiUniformity

variable {X : Type*}

/-- A collection `𝒰 : Set (Set (X × X))` is a *generalized quasi-uniformity* (or
$g$-quasi uniformity, Deb Ray--Bhowmick) if `𝒰` is nonempty, every $U \in \mathcal{U}$ contains
the diagonal (`IsEntourage U`), `𝒰` is upward closed under supersets, and every $U \in \mathcal{U}$
admits $V \in \mathcal{U}$ with $V \circ V \subseteq U$. -/
@[expose] def IsGQuasiUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  𝒰.Nonempty ∧
    (∀ U ∈ 𝒰, IsEntourage U) ∧
    (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
    (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsGQuasiUniformity`. -/
lemma isGQuasiUniformity_def (𝒰 : Set (Set (X × X))) :
    IsGQuasiUniformity 𝒰 =
      (𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsEntourage U) ∧
        (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
        (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U)) := rfl

/-- Characterization of `PaperLib.QuasiUniformity.IsGQuasiUniformity`. -/
@[grind =]
lemma isGQuasiUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsGQuasiUniformity 𝒰 ↔
      𝒰.Nonempty ∧ (∀ U ∈ 𝒰, IsEntourage U) ∧
        (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
        (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U) := Iff.rfl

/-- Every generalized quasi-uniformity is nonempty. -/
lemma IsGQuasiUniformity.nonempty {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰) :
    𝒰.Nonempty := h𝒰.1

/-- Every member of a generalized quasi-uniformity is an entourage on `X`. -/
lemma IsGQuasiUniformity.isEntourage {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : IsEntourage U := h𝒰.2.1 U hU

/-- Every member of a generalized quasi-uniformity contains the diagonal pointwise. -/
lemma IsGQuasiUniformity.refl_of_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) (x : X) : (x, x) ∈ U := (h𝒰.isEntourage hU).refl x

/-- Generalized quasi-uniformities are upward closed under supersets. -/
lemma IsGQuasiUniformity.mem_of_superset {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰)
    {U V : Set (X × X)} (hU : U ∈ 𝒰) (hUV : U ⊆ V) : V ∈ 𝒰 := h𝒰.2.2.1 U hU V hUV

/-- The universal relation `Set.univ` belongs to every generalized quasi-uniformity. -/
lemma IsGQuasiUniformity.univ_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰) :
    Set.univ ∈ 𝒰 :=
  let ⟨U, hU⟩ := h𝒰.nonempty
  h𝒰.mem_of_superset hU (Set.subset_univ U)

/-- Every member `U` of a generalized quasi-uniformity admits `V ∈ 𝒰` with `V ∘ V ⊆ U`. -/
lemma IsGQuasiUniformity.exists_comp_subset {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : ∃ V ∈ 𝒰, entourageComp V V ⊆ U := h𝒰.2.2.2 U hU

/-- Every quasi-uniformity is a generalized quasi-uniformity. -/
theorem isGQuasiUniformity_of_isQuasiUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) :
    IsGQuasiUniformity 𝒰 :=
  ⟨h𝒰.isPreUniformity.nonempty, fun _ hU ↦ h𝒰.isPreUniformity.isEntourage hU,
    fun _ hU _ hUV ↦ h𝒰.isPreUniformity.mem_of_superset hU hUV, fun _ hU ↦ h𝒰.exists_comp_subset hU⟩

/-- A quasi-uniformity is a generalized quasi-uniformity that is closed under binary
intersections. -/
theorem isQuasiUniformity_iff_isGQuasiUniformity_and_inter {𝒰 : Set (Set (X × X))} :
    IsQuasiUniformity 𝒰 ↔ IsGQuasiUniformity 𝒰 ∧ ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰 := by
  refine ⟨fun h ↦ ⟨isGQuasiUniformity_of_isQuasiUniformity h,
      fun _ hU _ hV ↦ h.isPreUniformity.inter_mem hU hV⟩,
    fun ⟨h, hinter⟩ ↦ ?_⟩
  exact ⟨⟨h.univ_mem, fun U hU ↦ h.isEntourage hU, hinter,
    fun U hU V hUV ↦ h.mem_of_superset hU hUV⟩, fun U hU ↦ h.exists_comp_subset hU⟩

/-- If `𝒰` is a generalized quasi-uniformity on `X`, then its conjugate family under
`entourageSymm` is also a generalized quasi-uniformity on `X`. -/
theorem IsGQuasiUniformity.image_entourageSymm {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsGQuasiUniformity 𝒰) : IsGQuasiUniformity (entourageSymm '' 𝒰) := by
  refine isGQuasiUniformity_iff.mpr ⟨h𝒰.nonempty.image _, ?_, ?_, ?_⟩
  · intro U hU
    exact isEntourage_entourageSymm_iff.mp (h𝒰.isEntourage (mem_image_entourageSymm_iff.mp hU))
  · intro U hU V hUV
    rw [mem_image_entourageSymm_iff]
    exact h𝒰.mem_of_superset (mem_image_entourageSymm_iff.mp hU) (entourageSymm_mono hUV)
  · intro U hU
    obtain ⟨V, hV, hVV⟩ := h𝒰.exists_comp_subset (mem_image_entourageSymm_iff.mp hU)
    refine ⟨entourageSymm V, mem_image_entourageSymm_iff.mpr (by rwa [entourageSymm_symm]), ?_⟩
    have hmono := entourageSymm_mono hVV
    rwa [entourageSymm_entourageComp] at hmono

/-- The conjugate family `entourageSymm '' 𝒰` is a generalized quasi-uniformity on `X` if and
only if `𝒰` is a generalized quasi-uniformity on `X`. -/
theorem isGQuasiUniformity_image_entourageSymm_iff {𝒰 : Set (Set (X × X))} :
    IsGQuasiUniformity (entourageSymm '' 𝒰) ↔ IsGQuasiUniformity 𝒰 :=
  ⟨fun h ↦ image_entourageSymm_image_entourageSymm 𝒰 ▸ h.image_entourageSymm,
    fun h ↦ h.image_entourageSymm⟩

section Comap

variable {Y : Type*}

/-- The pullback `comapPreUniformity f 𝒱` of a generalized quasi-uniformity `𝒱` on `Y` along any
map `f : X → Y` is a generalized quasi-uniformity on `X`. -/
theorem IsGQuasiUniformity.comap {𝒱 : Set (Set (Y × Y))} (h𝒱 : IsGQuasiUniformity 𝒱)
    (f : X → Y) : IsGQuasiUniformity (comapPreUniformity f 𝒱) := by
  refine isGQuasiUniformity_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨V, hV⟩ := h𝒱.nonempty
    exact ⟨entouragePreimage f V, V, hV, Set.Subset.rfl⟩
  · rintro U ⟨V, hV, hVU⟩
    exact ((h𝒱.isEntourage hV).entouragePreimage f).mono hVU
  · rintro U ⟨V, hV, hVU⟩ W hUW
    exact ⟨V, hV, hVU.trans hUW⟩
  · rintro U ⟨V, hV, hVU⟩
    obtain ⟨W, hW, hWV⟩ := h𝒱.exists_comp_subset hV
    exact ⟨entouragePreimage f W, ⟨W, hW, Set.Subset.rfl⟩,
      (entourageComp_entouragePreimage_subset f W W).trans
        ((entouragePreimage_mono f hWV).trans hVU)⟩

/-- The subspace family `subspacePreUniformity S 𝒰` induced on a subset `S : Set X` by a
generalized quasi-uniformity `𝒰` on `X` is a generalized quasi-uniformity on `S`. -/
theorem IsGQuasiUniformity.subspace {𝒰 : Set (Set (X × X))} (h𝒰 : IsGQuasiUniformity 𝒰)
    (S : Set X) : IsGQuasiUniformity (subspacePreUniformity S 𝒰) :=
  h𝒰.comap (Subtype.val : S → X)

end Comap

/-- A family `ℬ : Set (Set (X × X))` satisfies the base axioms for a generalized quasi-uniformity
(`IsGQuasiUniformityBase ℬ`) if `ℬ` is nonempty, every $B \in \mathcal{B}$ contains $\Delta_X$,
and for every $B \in \mathcal{B}$ there exists $V \in \mathcal{B}$ with $V \circ V \subseteq B$. -/
@[expose] def IsGQuasiUniformityBase (ℬ : Set (Set (X × X))) : Prop :=
  ℬ.Nonempty ∧ (∀ B ∈ ℬ, IsEntourage B) ∧ (∀ B ∈ ℬ, ∃ V ∈ ℬ, entourageComp V V ⊆ B)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsGQuasiUniformityBase`. -/
lemma isGQuasiUniformityBase_def (ℬ : Set (Set (X × X))) :
    IsGQuasiUniformityBase ℬ =
      (ℬ.Nonempty ∧ (∀ B ∈ ℬ, IsEntourage B) ∧
        (∀ B ∈ ℬ, ∃ V ∈ ℬ, entourageComp V V ⊆ B)) := rfl

/-- Characterization of `PaperLib.QuasiUniformity.IsGQuasiUniformityBase`. -/
@[grind =]
lemma isGQuasiUniformityBase_iff {ℬ : Set (Set (X × X))} :
    IsGQuasiUniformityBase ℬ ↔
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, IsEntourage B) ∧
        (∀ B ∈ ℬ, ∃ V ∈ ℬ, entourageComp V V ⊆ B) := Iff.rfl

/-- Every generalized quasi-uniformity base is nonempty. -/
lemma IsGQuasiUniformityBase.nonempty {ℬ : Set (Set (X × X))} (hℬ : IsGQuasiUniformityBase ℬ) :
    ℬ.Nonempty := hℬ.1

/-- Every member of a generalized quasi-uniformity base is an entourage on `X`. -/
lemma IsGQuasiUniformityBase.isEntourage {ℬ : Set (Set (X × X))} (hℬ : IsGQuasiUniformityBase ℬ)
    {B : Set (X × X)} (hB : B ∈ ℬ) : IsEntourage B := hℬ.2.1 B hB

/-- Every member `B` of a generalized quasi-uniformity base admits `V ∈ ℬ` with `V ∘ V ⊆ B`. -/
lemma IsGQuasiUniformityBase.exists_comp_subset {ℬ : Set (Set (X × X))}
    (hℬ : IsGQuasiUniformityBase ℬ) {B : Set (X × X)} (hB : B ∈ ℬ) :
    ∃ V ∈ ℬ, entourageComp V V ⊆ B := hℬ.2.2 B hB

/-- Upward closure of a `IsGQuasiUniformityBase` generates a generalized quasi-uniformity. -/
theorem isGQuasiUniformity_preUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsGQuasiUniformityBase ℬ) :
    IsGQuasiUniformity (preUniformityOfBase ℬ) := by
  refine isGQuasiUniformity_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hℬ.nonempty
    exact ⟨B, subset_preUniformityOfBase ℬ hB⟩
  · rintro U ⟨B, hB, hBU⟩
    exact (hℬ.isEntourage hB).mono hBU
  · rintro U ⟨B, hB, hBU⟩ V hUV
    exact ⟨B, hB, hBU.trans hUV⟩
  · rintro U ⟨B, hB, hBU⟩
    obtain ⟨V, hV, hVV⟩ := hℬ.exists_comp_subset hB
    exact ⟨V, subset_preUniformityOfBase ℬ hV, hVV.trans hBU⟩

/-- If `ℬ` is a base of a generalized quasi-uniformity `𝒰`, then `preUniformityOfBase ℬ = 𝒰`. -/
theorem IsGQuasiUniformity.preUniformityOfBase_eq {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsGQuasiUniformity 𝒰) (hℬ : IsQuasiUniformityBase 𝒰 ℬ) :
    preUniformityOfBase ℬ = 𝒰 := by
  ext U
  rw [mem_preUniformityOfBase_iff]
  exact ⟨fun ⟨B, hB, hBU⟩ ↦ h𝒰.mem_of_superset (hℬ.subset hB) hBU,
    fun hU ↦ hℬ.exists_subset hU⟩

/-- Every base `ℬ` of a generalized quasi-uniformity `𝒰` satisfies `IsGQuasiUniformityBase ℬ`
and generates `𝒰` via `QuasiUniformity.preUniformityOfBase`. -/
theorem isGQuasiUniformityBase_iff_base {ℬ : Set (Set (X × X))} :
    IsGQuasiUniformityBase ℬ ↔
      ∃ 𝒰 : Set (Set (X × X)),
        IsGQuasiUniformity 𝒰 ∧ IsQuasiUniformityBase 𝒰 ℬ := by
  constructor
  · intro hℬ
    exact ⟨preUniformityOfBase ℬ, isGQuasiUniformity_preUniformityOfBase hℬ,
      isQuasiUniformityBase_preUniformityOfBase ℬ⟩
  · rintro ⟨𝒰, h𝒰, hℬ𝒰⟩
    refine ⟨?_, fun B hB ↦ h𝒰.isEntourage (hℬ𝒰.subset hB), fun B hB ↦ ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.nonempty
      obtain ⟨B, hB, _⟩ := hℬ𝒰.exists_subset hU
      exact ⟨B, hB⟩
    · obtain ⟨V, hV, hVV⟩ := h𝒰.exists_comp_subset (hℬ𝒰.subset hB)
      obtain ⟨W, hW, hWV⟩ := hℬ𝒰.exists_subset hV
      exact ⟨W, hW, (entourageComp_mono hWV hWV).trans hVV⟩

/-- Uniqueness of the generated generalized quasi-uniformity: if `IsGQuasiUniformityBase ℬ`, there
is a unique generalized quasi-uniformity `𝒰` having `ℬ` as a base, namely
`QuasiUniformity.preUniformityOfBase ℬ`. -/
theorem existsUnique_isGQuasiUniformity_of_base {ℬ : Set (Set (X × X))}
    (hℬ : IsGQuasiUniformityBase ℬ) :
    ∃! 𝒰 : Set (Set (X × X)),
      IsGQuasiUniformity 𝒰 ∧ IsQuasiUniformityBase 𝒰 ℬ :=
  ⟨preUniformityOfBase ℬ,
    ⟨isGQuasiUniformity_preUniformityOfBase hℬ,
      isQuasiUniformityBase_preUniformityOfBase ℬ⟩,
    fun _ ⟨h𝒰, hℬ𝒰⟩ ↦ (h𝒰.preUniformityOfBase_eq hℬ𝒰).symm⟩

end GQuasiUniformity

section Witnesses

/-- Base entourage $A = \Delta \cup \{(0, 1)\}$ on `Fin 3`. -/
@[expose] def fin3RelA : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 1)}

/-- Base entourage $B = \Delta \cup \{(0, 2)\}$ on `Fin 3`. -/
@[expose] def fin3RelB : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 2)}

/-- A generalized quasi-uniformity on `Fin 3` generated by the two two-point-offset reflexive
relations `{Δ ∪ {(0, 1)}, Δ ∪ {(0, 2)}}`, separating `IsGQuasiUniformity` from
`IsQuasiUniformity`. -/
@[expose] def fin3GQuasiUniformity : Set (Set (Fin 3 × Fin 3)) :=
  preUniformityOfBase {fin3RelA, fin3RelB}

private lemma entourageComp_diagUnionPair_self {α : Type*} (a b : α) (hab : a ≠ b) :
    let R : Set (α × α) := {p | p.1 = p.2 ∨ (p.1 = a ∧ p.2 = b)}
    entourageComp R R ⊆ R := by
  intro R ⟨x, z⟩ ⟨y, hxy, hyz⟩
  rcases hxy with (rfl : x = y) | ⟨rfl, rfl⟩
  · exact hyz
  · rcases hyz with (rfl : y = z) | ⟨hba, _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hba.symm hab

/-- `fin3GQuasiUniformity` is a generalized quasi-uniformity on `Fin 3`. -/
theorem isGQuasiUniformity_fin3GQuasiUniformity :
    IsGQuasiUniformity fin3GQuasiUniformity := by
  refine isGQuasiUniformity_preUniformityOfBase ⟨⟨fin3RelA, Set.mem_insert _ _⟩, ?_, ?_⟩
  · intro B hB
    exact isEntourage_of_forall_refl fun x ↦ by
      rcases hB with rfl | rfl <;> exact Or.inl rfl
  · intro B hB
    refine ⟨B, hB, ?_⟩
    rcases hB with rfl | rfl
    · exact entourageComp_diagUnionPair_self (0 : Fin 3) 1 (by decide)
    · exact entourageComp_diagUnionPair_self (0 : Fin 3) 2 (by decide)

/-- `fin3GQuasiUniformity` fails binary intersection closure and therefore is not a
quasi-uniformity on `Fin 3`. -/
theorem not_isQuasiUniformity_fin3GQuasiUniformity :
    ¬ IsQuasiUniformity fin3GQuasiUniformity := by
  intro hq
  have hA : fin3RelA ∈ fin3GQuasiUniformity :=
    subset_preUniformityOfBase _ (Set.mem_insert _ _)
  have hB : fin3RelB ∈ fin3GQuasiUniformity :=
    subset_preUniformityOfBase _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨W, hW, hWsub⟩ := mem_preUniformityOfBase_iff.mp
    (hq.isPreUniformity.inter_mem hA hB)
  rcases hW with rfl | rfl
  · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ fin3RelA ∩ fin3RelB := hWsub (Or.inr ⟨rfl, rfl⟩)
    rcases h01.2 with h | ⟨_, h⟩ <;> exact absurd h (by decide)
  · have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ fin3RelA ∩ fin3RelB := hWsub (Or.inr ⟨rfl, rfl⟩)
    rcases h02.1 with h | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- Strict separation on `Fin 3`: there exists a generalized quasi-uniformity that is not a
quasi-uniformity. -/
theorem exists_isGQuasiUniformity_and_not_isQuasiUniformity :
    ∃ 𝒰 : Set (Set (Fin 3 × Fin 3)), IsGQuasiUniformity 𝒰 ∧ ¬ IsQuasiUniformity 𝒰 :=
  ⟨fin3GQuasiUniformity, isGQuasiUniformity_fin3GQuasiUniformity,
    not_isQuasiUniformity_fin3GQuasiUniformity⟩

end Witnesses

end PaperLib.QuasiUniformity
