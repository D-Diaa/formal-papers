module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Defs
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.LinearAlgebra.Prod

/-!
# Invariant Submodules and Endomorphism-Shift Autoequivalences

This module formalizes endomorphism-invariant submodules and additive scalar-shift autoequivalences
on the category of modules with endomorphism over a commutative ring:
1. The invariant-submodule predicate `IsInvariantSubmodule`, bridges to `Submodule.map` and
   `Module.End.invtSubmodule` (`isInvariantSubmodule_iff_map_le`,
   `isInvariantSubmodule_iff_mem_invtSubmodule`), non-vacuity and non-tautology witnesses
   (`isInvariantSubmodule_bot`, `isInvariantSubmodule_top`, `isInvariantSubmodule_kerSubmodule`,
   `swapProdEndo`, `diagSubmodule`, `isInvariantSubmodule_diagSubmodule_swapProdEndo`,
   `diagSubmodule_ne_bot`, `diagSubmodule_ne_top`,
   `not_isInvariantSubmodule_ker_snd_swapProdEndo`), the restricted object
   `restrictToInvariantSubmodule`, and the canonical inclusion morphism `subtypeHom` with
   injectivity (`subtypeHom_hom_injective`).
2. Additive scalar-shift functors `shiftEndoFunctor c` sending
   $(M, f) \mapsto (M, f + c \cdot \mathrm{id}_M)$ and the induced categorical self-equivalence
   `shiftEndoEquiv c` with inverse `shiftEndoFunctor (-c)`.

## Main declarations

- `ModuleWithEndo.IsInvariantSubmodule`, `ModuleWithEndo.isInvariantSubmodule_iff`,
  `ModuleWithEndo.isInvariantSubmodule_iff_map_le`,
  `ModuleWithEndo.isInvariantSubmodule_iff_mem_invtSubmodule`: invariance of a submodule under the
  distinguished endomorphism and bridges to `Submodule.map` and `Module.End.invtSubmodule`.
- `ModuleWithEndo.diagSubmodule`, `ModuleWithEndo.restrictToInvariantSubmodule`,
  `ModuleWithEndo.subtypeHom`: proper nonzero diagonal invariant submodule, restriction to an
  invariant submodule, and its canonical inclusion morphism.
- `ModuleWithEndo.shiftEndoObj`, `ModuleWithEndo.shiftEndoFunctor`,
  `ModuleWithEndo.shiftEndoEquiv`: additive scalar-shift functor and categorical autoequivalence on
  `ModuleWithEndo R`.
-/

public section

namespace PaperLib

section EndoInvariantSubmodule

/- `ModuleWithEndo.{u} R` bundles a `Type u` module over `R : Type u`. -/
universe u

open CategoryTheory

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- A submodule $N \subseteq X.M$ of $X \in \mathrm{Mod}_R^{\mathrm{end}}$ is invariant under the
distinguished endomorphism $f_X$ if $f_X(x) \in N$ for all $x \in N$. -/
@[expose]
def IsInvariantSubmodule (X : ModuleWithEndo.{u} R) (N : Submodule R X.M) : Prop :=
  ∀ x ∈ N, X.endo x ∈ N

/-- Equational unfolding of `IsInvariantSubmodule`. -/
lemma isInvariantSubmodule_def (X : ModuleWithEndo.{u} R) (N : Submodule R X.M) :
    X.IsInvariantSubmodule N = (∀ x ∈ N, X.endo x ∈ N) :=
  rfl

/-- Unfolding characterization of `IsInvariantSubmodule`. -/
@[grind =]
lemma isInvariantSubmodule_iff (X : ModuleWithEndo.{u} R) (N : Submodule R X.M) :
    X.IsInvariantSubmodule N ↔ ∀ x ∈ N, X.endo x ∈ N :=
  Iff.rfl

/-- A submodule $N \subseteq X.M$ satisfies `X.IsInvariantSubmodule N` if and only if
`Submodule.map X.endo N ≤ N`. -/
lemma isInvariantSubmodule_iff_map_le (X : ModuleWithEndo.{u} R) (N : Submodule R X.M) :
    X.IsInvariantSubmodule N ↔ Submodule.map X.endo N ≤ N :=
  Submodule.map_le_iff_le_comap.symm

/-- `ModuleWithEndo.IsInvariantSubmodule` agrees with membership in Mathlib's lattice
`Module.End.invtSubmodule X.endo` of `X.endo`-invariant submodules. -/
lemma isInvariantSubmodule_iff_mem_invtSubmodule (X : ModuleWithEndo.{u} R)
    (N : Submodule R X.M) :
    X.IsInvariantSubmodule N ↔ N ∈ Module.End.invtSubmodule X.endo :=
  Iff.rfl

/-- The bottom submodule $\bot = \{0\} \subseteq X.M$ is invariant under `X.endo`. -/
lemma isInvariantSubmodule_bot (X : ModuleWithEndo.{u} R) :
    X.IsInvariantSubmodule ⊥ := by
  rw [isInvariantSubmodule_iff]
  simp

/-- The top submodule $\top \subseteq X.M$ is invariant under `X.endo`. -/
lemma isInvariantSubmodule_top (X : ModuleWithEndo.{u} R) :
    X.IsInvariantSubmodule ⊤ :=
  fun _ _ ↦ Submodule.mem_top

/-- The kernel submodule $\ker(f_X) \subseteq X.M$ is invariant under `X.endo`. -/
lemma isInvariantSubmodule_kerSubmodule (X : ModuleWithEndo.{u} R) :
    X.IsInvariantSubmodule X.kerSubmodule := by
  intro x hx
  rw [mem_kerSubmodule_iff] at hx ⊢
  rw [hx, map_zero]

/-- The supremum $N_1 \sqcup N_2$ of two `X.endo`-invariant submodules is `X.endo`-invariant. -/
lemma IsInvariantSubmodule.sup {X : ModuleWithEndo.{u} R} {N₁ N₂ : Submodule R X.M}
    (h₁ : X.IsInvariantSubmodule N₁) (h₂ : X.IsInvariantSubmodule N₂) :
    X.IsInvariantSubmodule (N₁ ⊔ N₂) := by
  rw [isInvariantSubmodule_iff_map_le] at h₁ h₂ ⊢
  rw [Submodule.map_sup]
  exact sup_le (h₁.trans le_sup_left) (h₂.trans le_sup_right)

/-- The infimum $N_1 \sqcap N_2$ of two `X.endo`-invariant submodules is `X.endo`-invariant. -/
lemma IsInvariantSubmodule.inf {X : ModuleWithEndo.{u} R} {N₁ N₂ : Submodule R X.M}
    (h₁ : X.IsInvariantSubmodule N₁) (h₂ : X.IsInvariantSubmodule N₂) :
    X.IsInvariantSubmodule (N₁ ⊓ N₂) :=
  fun x hx ↦ ⟨h₁ x hx.1, h₂ x hx.2⟩

variable (R) in
/-- Concrete rank-$2$ module $R \times R$ with the coordinate-swap endomorphism
$(x, y) \mapsto (y, x)$. -/
abbrev swapProdEndo : ModuleWithEndo.{u} R where
  M := R × R
  endo := LinearMap.prod (LinearMap.snd R R R) (LinearMap.fst R R R)

variable (R) in
/-- Equational unfolding of `swapProdEndo R`. -/
lemma swapProdEndo_def :
    swapProdEndo R =
      { M := R × R
        endo := LinearMap.prod (LinearMap.snd R R R) (LinearMap.fst R R R) } :=
  rfl

variable (R) in
/-- Underlying carrier of `swapProdEndo R`. -/
lemma swapProdEndo_M : (swapProdEndo R).M = (R × R) :=
  rfl

/-- Action of the coordinate-swap endomorphism `(swapProdEndo R).endo`. -/
lemma swapProdEndo_endo_apply (p : R × R) :
    (swapProdEndo R).endo p = (p.2, p.1) :=
  rfl

variable (R) in
/-- The diagonal $R$-submodule $\Delta_R = \{(r, r) \mid r \in R\} \subseteq R \times R$, defined
as the range of $r \mapsto (r, r)$. -/
@[expose]
def diagSubmodule : Submodule R (R × R) :=
  LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id)

variable (R) in
/-- Equational unfolding of `diagSubmodule R`. -/
lemma diagSubmodule_def :
    diagSubmodule R = LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id) :=
  rfl

/-- Membership in `diagSubmodule R` holds if and only if the two coordinates are equal. -/
@[simp, grind =]
lemma mem_diagSubmodule_iff (p : R × R) :
    p ∈ diagSubmodule R ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨r, hr⟩
    exact (congr_arg Prod.fst hr).symm.trans (congr_arg Prod.snd hr)
  · intro h
    refine ⟨p.1, ?_⟩
    ext <;> simp [h]

variable (R) in
/-- The diagonal submodule `diagSubmodule R` is invariant under `swapProdEndo R`. -/
lemma isInvariantSubmodule_diagSubmodule_swapProdEndo :
    (swapProdEndo R).IsInvariantSubmodule (diagSubmodule R) := by
  intro p hp
  rw [mem_diagSubmodule_iff] at hp ⊢
  exact hp.symm

/-- Over any nontrivial commutative ring $R$, the diagonal submodule `diagSubmodule R` is
nonzero. -/
lemma diagSubmodule_ne_bot [Nontrivial R] :
    diagSubmodule R ≠ ⊥ := by
  intro h
  have hmem : ((1 : R), (1 : R)) ∈ diagSubmodule R := by simp
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congr_arg Prod.fst hmem)

/-- Over any nontrivial commutative ring $R$, the diagonal submodule `diagSubmodule R` is a proper
submodule of $R \times R$. -/
lemma diagSubmodule_ne_top [Nontrivial R] :
    diagSubmodule R ≠ ⊤ := by
  intro h
  have hmem : ((1 : R), (0 : R)) ∈ (⊤ : Submodule R (R × R)) := Submodule.mem_top
  rw [← h, mem_diagSubmodule_iff] at hmem
  exact one_ne_zero hmem

/-- Non-tautology of `IsInvariantSubmodule`: over any nontrivial commutative ring $R$, the first
coordinate axis $R \times \{0\} = \ker(\mathrm{snd})$ is not invariant under `swapProdEndo R`. -/
lemma not_isInvariantSubmodule_ker_snd_swapProdEndo [Nontrivial R] :
    ¬ (swapProdEndo R).IsInvariantSubmodule (LinearMap.ker (LinearMap.snd R R R)) :=
  fun h ↦ one_ne_zero (h (1, 0) rfl)

/-- Restriction of $X \in \mathrm{Mod}_R^{\mathrm{end}}$ to an `X.endo`-invariant submodule
$N \subseteq X.M$, yielding $(N, f_X|_N) \in \mathrm{Mod}_R^{\mathrm{end}}$. -/
abbrev restrictToInvariantSubmodule (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) : ModuleWithEndo.{u} R where
  M := N
  endo := X.endo.restrict hN

/-- Equational unfolding of `restrictToInvariantSubmodule`. -/
lemma restrictToInvariantSubmodule_def (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    X.restrictToInvariantSubmodule N hN = { M := N, endo := X.endo.restrict hN } :=
  rfl

/-- Underlying carrier of `X.restrictToInvariantSubmodule N hN`. -/
lemma restrictToInvariantSubmodule_M (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.restrictToInvariantSubmodule N hN).M = N :=
  rfl

/-- Distinguished endomorphism of `X.restrictToInvariantSubmodule N hN`. -/
lemma restrictToInvariantSubmodule_endo (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.restrictToInvariantSubmodule N hN).endo = X.endo.restrict hN :=
  rfl

/-- Coercion of `(X.restrictToInvariantSubmodule N hN).endo x` to `X.M` agrees with `X.endo x`. -/
lemma restrictToInvariantSubmodule_endo_coe (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) (x : N) :
    ((X.restrictToInvariantSubmodule N hN).endo x : X.M) = X.endo x :=
  rfl

/-- The canonical inclusion morphism $(N, f_X|_N) \to (X.M, f_X)$ in `ModuleWithEndo R` for an
invariant submodule $N \subseteq X.M$. -/
@[expose]
def subtypeHom (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    X.restrictToInvariantSubmodule N hN ⟶ X where
  hom := N.subtype
  comm := by
    ext x
    rfl

/-- Equational unfolding of `subtypeHom`. -/
lemma subtypeHom_def (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    X.subtypeHom N hN = { hom := N.subtype, comm := LinearMap.ext fun _ ↦ rfl } :=
  rfl

/-- Underlying $R$-linear map of `X.subtypeHom N hN`. -/
@[simp, grind =]
lemma subtypeHom_hom (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.subtypeHom N hN).hom = N.subtype :=
  rfl

/-- The underlying $R$-linear map of `X.subtypeHom N hN` is injective. -/
lemma subtypeHom_hom_injective (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    Function.Injective (X.subtypeHom N hN).hom :=
  Submodule.injective_subtype N

/-- Shifting the endomorphism of $X \in \mathrm{Mod}_R^{\mathrm{end}}$ by scalar multiplication by
$c \in R$, sending $(M, f) \mapsto (M, f + c \cdot \mathrm{id}_M)$. -/
abbrev shiftEndoObj (c : R) (X : ModuleWithEndo.{u} R) : ModuleWithEndo.{u} R where
  M := X.M
  endo := X.endo + c • LinearMap.id

/-- Equational unfolding of `shiftEndoObj`. -/
lemma shiftEndoObj_def (c : R) (X : ModuleWithEndo.{u} R) :
    X.shiftEndoObj c = { M := X.M, endo := X.endo + c • LinearMap.id } :=
  rfl

/-- Underlying carrier of `X.shiftEndoObj c`. -/
lemma shiftEndoObj_M (c : R) (X : ModuleWithEndo.{u} R) :
    (X.shiftEndoObj c).M = X.M :=
  rfl

/-- Distinguished endomorphism of `X.shiftEndoObj c`. -/
lemma shiftEndoObj_endo (c : R) (X : ModuleWithEndo.{u} R) :
    (X.shiftEndoObj c).endo = X.endo + c • LinearMap.id :=
  rfl

/-- Action of the shifted endomorphism `(X.shiftEndoObj c).endo`. -/
lemma shiftEndoObj_endo_apply (c : R) (X : ModuleWithEndo.{u} R) (x : X.M) :
    (X.shiftEndoObj c).endo x = X.endo x + c • x :=
  rfl

/-- Functoriality of the endomorphism shift $(M, f) \mapsto (M, f + c \cdot \mathrm{id}_M)$ on
$\mathrm{Mod}_R^{\mathrm{end}}$. -/
@[expose]
def shiftEndoFunctor (c : R) : ModuleWithEndo.{u} R ⥤ ModuleWithEndo.{u} R where
  obj X := X.shiftEndoObj c
  map {X Y} f :=
    { hom := f.hom
      comm := by
        ext x
        have h := LinearMap.congr_fun f.comm x
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply, map_add, map_smul] at h ⊢
        rw [h] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Equational unfolding of `shiftEndoFunctor`. -/
lemma shiftEndoFunctor_def (c : R) :
    (shiftEndoFunctor c : ModuleWithEndo.{u} R ⥤ ModuleWithEndo.{u} R) =
      { obj := fun X ↦ X.shiftEndoObj c
        map := fun f ↦
          { hom := f.hom
            comm := by
              ext x
              have h := LinearMap.congr_fun f.comm x
              simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
                LinearMap.id_apply, map_add, map_smul] at h ⊢
              rw [h] }
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } :=
  rfl

/-- Action of `shiftEndoFunctor c` on objects. -/
@[simp, grind =]
lemma shiftEndoFunctor_obj (c : R) (X : ModuleWithEndo.{u} R) :
    (shiftEndoFunctor c).obj X = X.shiftEndoObj c :=
  rfl

/-- Underlying linear map of `(shiftEndoFunctor c).map f`. -/
@[simp, grind =]
lemma shiftEndoFunctor_map_hom (c : R) {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) :
    ((shiftEndoFunctor c).map f).hom = f.hom :=
  rfl

/-- Canonical isomorphism `(X.shiftEndoObj c₁).shiftEndoObj c₂ ≅ X` when $c_1 + c_2 = 0$, acting as
the identity on the underlying $R$-module. -/
@[expose]
def shiftEndoAddZeroIso {c₁ c₂ : R} (hc : c₁ + c₂ = 0) (X : ModuleWithEndo.{u} R) :
    (X.shiftEndoObj c₁).shiftEndoObj c₂ ≅ X where
  hom :=
    { hom := LinearMap.id
      comm := LinearMap.ext fun x ↦ by simp [add_assoc, ← add_smul, hc] }
  inv :=
    { hom := LinearMap.id
      comm := LinearMap.ext fun x ↦ by simp [add_assoc, ← add_smul, hc] }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Equational unfolding of `shiftEndoAddZeroIso`. -/
lemma shiftEndoAddZeroIso_def {c₁ c₂ : R} (hc : c₁ + c₂ = 0) (X : ModuleWithEndo.{u} R) :
    shiftEndoAddZeroIso hc X =
      { hom :=
          { hom := LinearMap.id
            comm := LinearMap.ext fun x ↦ by simp [add_assoc, ← add_smul, hc] }
        inv :=
          { hom := LinearMap.id
            comm := LinearMap.ext fun x ↦ by simp [add_assoc, ← add_smul, hc] }
        hom_inv_id := rfl
        inv_hom_id := rfl } :=
  rfl

/-- Underlying forward linear map of `shiftEndoAddZeroIso hc X`. -/
@[simp, grind =]
lemma shiftEndoAddZeroIso_hom_hom {c₁ c₂ : R} (hc : c₁ + c₂ = 0) (X : ModuleWithEndo.{u} R) :
    (shiftEndoAddZeroIso hc X).hom.hom = LinearMap.id :=
  rfl

/-- Underlying inverse linear map of `shiftEndoAddZeroIso hc X`. -/
@[simp, grind =]
lemma shiftEndoAddZeroIso_inv_hom {c₁ c₂ : R} (hc : c₁ + c₂ = 0) (X : ModuleWithEndo.{u} R) :
    (shiftEndoAddZeroIso hc X).inv.hom = LinearMap.id :=
  rfl

/-- Shifting the endomorphism by $c \in R$ and by $-c \in R$ defines a self-equivalence of the
category $\mathrm{Mod}_R^{\mathrm{end}}$ (`ModuleWithEndo R`). -/
@[expose]
def shiftEndoEquiv (c : R) : ModuleWithEndo.{u} R ≌ ModuleWithEndo.{u} R where
  functor := shiftEndoFunctor c
  inverse := shiftEndoFunctor (-c)
  unitIso :=
    NatIso.ofComponents (fun X ↦ (shiftEndoAddZeroIso (add_neg_cancel c) X).symm) (fun _ ↦ rfl)
  counitIso :=
    NatIso.ofComponents (fun X ↦ shiftEndoAddZeroIso (neg_add_cancel c) X) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Equational unfolding of `shiftEndoEquiv`. -/
lemma shiftEndoEquiv_def (c : R) :
    (shiftEndoEquiv c : ModuleWithEndo.{u} R ≌ ModuleWithEndo.{u} R) =
      { functor := shiftEndoFunctor c
        inverse := shiftEndoFunctor (-c)
        unitIso := NatIso.ofComponents
          (fun X ↦ (shiftEndoAddZeroIso (add_neg_cancel c) X).symm) (fun _ ↦ rfl)
        counitIso := NatIso.ofComponents
          (fun X ↦ shiftEndoAddZeroIso (neg_add_cancel c) X) (fun _ ↦ rfl)
        functor_unitIso_comp := fun _ ↦ rfl } :=
  rfl

/-- Forward functor of `shiftEndoEquiv c`. -/
@[simp, grind =]
lemma shiftEndoEquiv_functor (c : R) :
    (shiftEndoEquiv c).functor = shiftEndoFunctor c :=
  rfl

/-- Inverse functor of `shiftEndoEquiv c`. -/
@[simp, grind =]
lemma shiftEndoEquiv_inverse (c : R) :
    (shiftEndoEquiv c).inverse = shiftEndoFunctor (-c) :=
  rfl

/-- Component of the unit isomorphism of `shiftEndoEquiv c` at $X$. -/
@[simp, grind =]
lemma shiftEndoEquiv_unitIso_app (c : R) (X : ModuleWithEndo.{u} R) :
    (shiftEndoEquiv c).unitIso.app X = (shiftEndoAddZeroIso (add_neg_cancel c) X).symm :=
  rfl

/-- Component of the counit isomorphism of `shiftEndoEquiv c` at $X$. -/
@[simp, grind =]
lemma shiftEndoEquiv_counitIso_app (c : R) (X : ModuleWithEndo.{u} R) :
    (shiftEndoEquiv c).counitIso.app X = shiftEndoAddZeroIso (neg_add_cancel c) X :=
  rfl

end ModuleWithEndo

end EndoInvariantSubmodule

end PaperLib
