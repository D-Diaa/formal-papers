module

public import PaperLib.NumberTheory.Selmer.Modification
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Dual Selmer Structures, Local Tate Galois Connection, and Poitou–Tate Orthogonality

This module defines dual Selmer structures `dualSelmerStructure B F` and orthogonality predicates
relative to families of local `R`-bilinear pairings
`B : ∀ v, Hloc v →ₗ[R] HlocDual v →ₗ[R] D` on `LinearSelmerStructure R Hloc`, establishes the
antitone Galois connection between primal and dual Selmer lattices together with unconditional and
right-separable modification dualities, formulates global reciprocity `SatisfiesGlobalReciprocity`
with explicit finite-support guards on `∑ᶠ`, and proves Poitou–Tate global orthogonality,
single-place local orthogonality, and annihilation of relaxed global classes under the global
Poitou–Tate duality pairing `poitouTatePairing`.

## Main declarations

* `NumberTheory.dualSelmerStructure`: dual Selmer structure assigning to each place `v` the right
  orthogonal complement `(F.localCond v).orthogonalBilin (B v)`.
* `NumberTheory.AreMutuallyOrthogonalSelmer`, `NumberTheory.AreDualSelmer`,
  `NumberTheory.LinearSelmerStructure.IsSelfOrthogonal`,
  `NumberTheory.LinearSelmerStructure.IsLagrangian`: mutual orthogonality, exact duality,
  self-orthogonality, and Lagrangian predicates.
* `NumberTheory.dualSelmerStructure_gc`, `NumberTheory.le_dualSelmerStructure_flip_iff`,
  `NumberTheory.dualSelmerStructure_strictify`,
  `NumberTheory.dualSelmerStructure_relax_of_separatingRight`: antitone Galois connection and
  duality between strictification and relaxation.
* `NumberTheory.SatisfiesGlobalReciprocity`: global reciprocity predicate requiring placewise finite
  support `Function.HasFiniteSupport` and vanishing global sum
  `∑ᶠ v, B v (loc v x) (locDual v y) = 0`.
* `NumberTheory.finsum_subset_sum_eq_zero_of_mem_relax_selmerModule`,
  `NumberTheory.localPairing_eq_zero_of_mem_relax_singleton`: finite-set reciprocity reduction and
  single-place local orthogonality.
* `NumberTheory.poitouTateLocalPairing`, `NumberTheory.poitouTatePairing`,
  `NumberTheory.poitouTatePairing_relaxObstructionMap_eq_zero`,
  `NumberTheory.range_relaxObstructionMap_le_ker_poitouTatePairing`: induced `R`-bilinear
  Poitou–Tate pairings on local quotients against dual Selmer quotients and vanishing on global
  relaxed classes.
* `NumberTheory.exists_nontrivial_globalReciprocity_int`,
  `NumberTheory.exists_not_satisfiesGlobalReciprocity_int`,
  `NumberTheory.exists_not_areMutuallyOrthogonalSelmer_int`,
  `NumberTheory.exists_not_areDualSelmer_int`, `NumberTheory.exists_isLagrangian_int`,
  `NumberTheory.exists_not_isLagrangian_int`, `NumberTheory.exists_not_isSelfOrthogonal_int`:
  non-vacuity and non-tautology witnesses over `ℤ` and `ℤ × ℤ`.
-/

@[expose] public section

namespace NumberTheory

section CommSemiring

section DualStructures

variable {R V D : Type*} {Hloc HlocDual : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- The dual Selmer structure on `HlocDual` relative to a family of local `R`-bilinear pairings
`B : ∀ v, Hloc v →ₗ[R] HlocDual v →ₗ[R] D`, assigning to each place `v` the right orthogonal
complement `(F.localCond v).orthogonalBilin (B v)`. -/
def dualSelmerStructure (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) : LinearSelmerStructure R HlocDual where
  localCond v := (F.localCond v).orthogonalBilin (B v)

/-- Definitional equation for `dualSelmerStructure B F`. -/
theorem dualSelmerStructure_def (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) :
    dualSelmerStructure B F = ⟨fun v ↦ (F.localCond v).orthogonalBilin (B v)⟩ :=
  rfl

/-- At each place `v`, the local condition of `dualSelmerStructure B F` is the right orthogonal
complement `(F.localCond v).orthogonalBilin (B v)`. -/
theorem dualSelmerStructure_localCond (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) :
    (dualSelmerStructure B F).localCond v = (F.localCond v).orthogonalBilin (B v) :=
  rfl

/-- Membership in the dual local condition at `v` is right-orthogonality to `F.localCond v` under
`B v`. -/
@[simp, grind =]
theorem mem_dualSelmerStructure_localCond_iff (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) {y : HlocDual v} :
    y ∈ (dualSelmerStructure B F).localCond v ↔ ∀ x ∈ F.localCond v, B v x y = 0 :=
  Iff.rfl

/-- Two Selmer structures `F` on `Hloc` and `G` on `HlocDual` are mutually orthogonal relative to
`B` if `G ≤ dualSelmerStructure B F`. -/
def AreMutuallyOrthogonalSelmer (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (G : LinearSelmerStructure R HlocDual) : Prop :=
  G ≤ dualSelmerStructure B F

/-- Definitional characterization of `AreMutuallyOrthogonalSelmer B F G`. -/
theorem areMutuallyOrthogonalSelmer_def (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (G : LinearSelmerStructure R HlocDual) :
    AreMutuallyOrthogonalSelmer B F G ↔ G ≤ dualSelmerStructure B F :=
  Iff.rfl

/-- `F` and `G` are mutually orthogonal relative to `B` if and only if
`G ≤ dualSelmerStructure B F`. -/
@[simp, grind =]
theorem areMutuallyOrthogonalSelmer_iff_le {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} :
    AreMutuallyOrthogonalSelmer B F G ↔ G ≤ dualSelmerStructure B F :=
  Iff.rfl

/-- Mutual orthogonality of `F` and `G` relative to `B` is equivalent to vanishing of `B v x y` for
all places `v`, all `x ∈ F.localCond v`, and all `y ∈ G.localCond v`. -/
theorem areMutuallyOrthogonalSelmer_iff {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} :
    AreMutuallyOrthogonalSelmer B F G ↔
      ∀ (v : V), ∀ x ∈ F.localCond v, ∀ y ∈ G.localCond v, B v x y = 0 := by
  rw [areMutuallyOrthogonalSelmer_iff_le, LinearSelmerStructure.le_iff]
  refine forall_congr' fun v ↦ ⟨fun h x hx y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · exact (mem_dualSelmerStructure_localCond_iff B F v).mp (h hy) x hx
  · exact (mem_dualSelmerStructure_localCond_iff B F v).mpr fun x hx ↦ h x hx y hy

/-- Two Selmer structures `F` on `Hloc` and `G` on `HlocDual` are in exact duality relative to `B`
if `G = dualSelmerStructure B F`. -/
def AreDualSelmer (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (G : LinearSelmerStructure R HlocDual) : Prop :=
  G = dualSelmerStructure B F

/-- Definitional characterization of `AreDualSelmer B F G`. -/
theorem areDualSelmer_def (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (G : LinearSelmerStructure R HlocDual) :
    AreDualSelmer B F G ↔ G = dualSelmerStructure B F :=
  Iff.rfl

/-- `F` and `G` are in exact duality relative to `B` if and only if
`G = dualSelmerStructure B F`. -/
@[simp, grind =]
theorem areDualSelmer_iff {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} :
    AreDualSelmer B F G ↔ G = dualSelmerStructure B F :=
  Iff.rfl

/-- Exact duality implies mutual orthogonality. -/
theorem AreDualSelmer.areMutuallyOrthogonalSelmer
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (h : AreDualSelmer B F G) :
    AreMutuallyOrthogonalSelmer B F G :=
  h.le

/-- Dualization of Selmer structures reverses order: `F₁ ≤ F₂` implies
`dualSelmerStructure B F₂ ≤ dualSelmerStructure B F₁`. -/
@[gcongr]
theorem dualSelmerStructure_anti (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    {F₁ F₂ : LinearSelmerStructure R Hloc} (h : F₁ ≤ F₂) :
    dualSelmerStructure B F₂ ≤ dualSelmerStructure B F₁ :=
  fun v ↦ Submodule.orthogonalBilin_le (h v)

/-- `dualSelmerStructure B` is antitone between complete lattices of Selmer structures. -/
theorem antitone_dualSelmerStructure (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) :
    Antitone (dualSelmerStructure B) :=
  fun _ _ h ↦ dualSelmerStructure_anti B h

/-- `dualSelmerStructure B` and `dualSelmerStructure (fun v ↦ (B v).flip)` form a mutually
antitone Galois connection between `LinearSelmerStructure R Hloc` and
`LinearSelmerStructure R HlocDual`. -/
theorem dualSelmerStructure_gc (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) :
    @GaloisConnection (LinearSelmerStructure R Hloc) (LinearSelmerStructure R HlocDual)ᵒᵈ _ _
      (dualSelmerStructure B) (dualSelmerStructure fun v ↦ (B v).flip) :=
  fun F G ↦
    ⟨fun h v ↦ (Submodule.orthogonalBilin_gc (B v) (F.localCond v) (G.localCond v)).mp (h v),
      fun h v ↦ (Submodule.orthogonalBilin_gc (B v) (F.localCond v) (G.localCond v)).mpr (h v)⟩

/-- Explicit Galois connection equivalence between `dualSelmerStructure B` and its flipped
counterpart. -/
theorem le_dualSelmerStructure_flip_iff (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} :
    F ≤ dualSelmerStructure (fun v ↦ (B v).flip) G ↔ G ≤ dualSelmerStructure B F :=
  ((dualSelmerStructure_gc B) F G).symm

/-- Mutual orthogonality is symmetric under flipping the local pairings. -/
theorem areMutuallyOrthogonalSelmer_flip_iff (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} :
    AreMutuallyOrthogonalSelmer (fun v ↦ (B v).flip) G F ↔
      AreMutuallyOrthogonalSelmer B F G :=
  le_dualSelmerStructure_flip_iff B

/-- Flipping local pairings preserves mutual orthogonality of Selmer structures. -/
theorem AreMutuallyOrthogonalSelmer.flip {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (h : AreMutuallyOrthogonalSelmer B F G) :
    AreMutuallyOrthogonalSelmer (fun v ↦ (B v).flip) G F :=
  (areMutuallyOrthogonalSelmer_flip_iff B).mpr h

/-- Every Selmer structure is contained in its double orthogonal relative to `B` and
`(B ·).flip`. -/
theorem le_dualSelmerStructure_flip_dualSelmerStructure
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (F : LinearSelmerStructure R Hloc) :
    F ≤ dualSelmerStructure (fun v ↦ (B v).flip) (dualSelmerStructure B F) :=
  (dualSelmerStructure_gc B).le_u_l F

/-- Triple orthogonal stabilization for dual Selmer structures. -/
@[simp]
theorem dualSelmerStructure_flip_dualSelmerStructure
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (F : LinearSelmerStructure R Hloc) :
    dualSelmerStructure B
      (dualSelmerStructure (fun v ↦ (B v).flip) (dualSelmerStructure B F)) =
      dualSelmerStructure B F :=
  (dualSelmerStructure_gc B).l_u_l_eq_l F

/-- Dualization sends binary joins of Selmer structures to binary meets. -/
@[simp]
theorem dualSelmerStructure_sup (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    dualSelmerStructure B (F₁ ⊔ F₂) =
      dualSelmerStructure B F₁ ⊓ dualSelmerStructure B F₂ :=
  (dualSelmerStructure_gc B).l_sup

/-- Dualization sends arbitrary indexed suprema of Selmer structures to indexed infima. -/
@[simp]
theorem dualSelmerStructure_iSup {ι : Sort*} (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : ι → LinearSelmerStructure R Hloc) :
    dualSelmerStructure B (⨆ i, F i) = ⨅ i, dualSelmerStructure B (F i) :=
  (dualSelmerStructure_gc B).l_iSup

/-- Dualization sends suprema of sets of Selmer structures to infima. -/
theorem dualSelmerStructure_sSup (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (S : Set (LinearSelmerStructure R Hloc)) :
    dualSelmerStructure B (sSup S) = ⨅ F ∈ S, dualSelmerStructure B F :=
  (dualSelmerStructure_gc B).l_sSup

/-- Join of duals is bounded above by the dual of the meet. -/
theorem dualSelmerStructure_sup_le_inf (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    dualSelmerStructure B F₁ ⊔ dualSelmerStructure B F₂ ≤
      dualSelmerStructure B (F₁ ⊓ F₂) :=
  sup_le (dualSelmerStructure_anti B inf_le_left) (dualSelmerStructure_anti B inf_le_right)

/-- The dual of the bottom Selmer structure `⊥` is unconditionally `⊤`. -/
@[simp]
theorem dualSelmerStructure_bot (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) :
    dualSelmerStructure B ⊥ = ⊤ :=
  (dualSelmerStructure_gc B).l_bot

/-- The dual of `strictSelmerStructure` is unconditionally `canonicalSelmerStructure`. -/
@[simp]
theorem dualSelmerStructure_strictSelmerStructure
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) :
    dualSelmerStructure B strictSelmerStructure = canonicalSelmerStructure := by
  rw [← LinearSelmerStructure.bot_eq_strictSelmerStructure, dualSelmerStructure_bot,
    LinearSelmerStructure.top_eq_canonicalSelmerStructure]

/-- Unconditional modification duality: the dual of the `A`-strictification `F.strictify A` is the
`A`-relaxation `(dualSelmerStructure B F).relax A`. -/
@[simp]
theorem dualSelmerStructure_strictify (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    dualSelmerStructure B (F.strictify A) = (dualSelmerStructure B F).relax A := by
  ext v y
  by_cases hv : v ∈ A <;> simp +contextual [hv]

/-- At each place `v`, the local condition of `dualSelmerStructure B canonicalSelmerStructure` is
the right radical `LinearMap.ker (B v).flip`. -/
theorem dualSelmerStructure_canonicalSelmerStructure_localCond
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (v : V) :
    (dualSelmerStructure B canonicalSelmerStructure).localCond v =
      LinearMap.ker (B v).flip := by
  rw [dualSelmerStructure_localCond, canonicalSelmerStructure_localCond,
    Submodule.orthogonalBilin_top_eq_ker]

/-- At each place `v`, the local condition of `dualSelmerStructure B ⊤` is the right radical
`LinearMap.ker (B v).flip`. -/
theorem dualSelmerStructure_top_localCond
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (v : V) :
    (dualSelmerStructure B ⊤).localCond v = LinearMap.ker (B v).flip := by
  rw [LinearSelmerStructure.top_eq_canonicalSelmerStructure,
    dualSelmerStructure_canonicalSelmerStructure_localCond]

/-- Right-separable modification duality: if `B v` is right-separating at every `v ∈ S`, then the
dual of the `S`-relaxation `F.relax S` is the `S`-strictification
`(dualSelmerStructure B F).strictify S`. -/
theorem dualSelmerStructure_relax_of_separatingRight
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (F : LinearSelmerStructure R Hloc)
    {S : Set V} (hsep : ∀ v ∈ S, (B v).SeparatingRight) :
    dualSelmerStructure B (F.relax S) = (dualSelmerStructure B F).strictify S := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hv : v ∈ S
  · rw [dualSelmerStructure_localCond, F.relax_localCond_of_mem hv,
      Submodule.orthogonalBilin_top_eq_ker,
      LinearMap.separatingRight_iff_flip_ker_eq_bot.mp (hsep v hv),
      LinearSelmerStructure.strictify_localCond_of_mem hv]
  · rw [dualSelmerStructure_localCond, F.relax_localCond_of_notMem hv,
      LinearSelmerStructure.strictify_localCond_of_notMem hv, dualSelmerStructure_localCond]

/-- If `B v` is right-separating at every place `v : V`, the dual of `canonicalSelmerStructure` is
`strictSelmerStructure`. -/
theorem dualSelmerStructure_canonicalSelmerStructure_of_separatingRight
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (hsep : ∀ v : V, (B v).SeparatingRight) :
    dualSelmerStructure B canonicalSelmerStructure = strictSelmerStructure := by
  rw [← LinearSelmerStructure.relax_univ
      (F := (strictSelmerStructure : LinearSelmerStructure R Hloc)),
    dualSelmerStructure_relax_of_separatingRight B strictSelmerStructure (fun v _ ↦ hsep v),
    LinearSelmerStructure.strictify_univ]

/-- If `B v` is right-separating at every place `v : V`, the dual of `⊤` is `⊥`. -/
theorem dualSelmerStructure_top_of_separatingRight
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (hsep : ∀ v : V, (B v).SeparatingRight) :
    dualSelmerStructure B ⊤ = ⊥ := by
  rw [LinearSelmerStructure.top_eq_canonicalSelmerStructure,
    LinearSelmerStructure.bot_eq_strictSelmerStructure,
    dualSelmerStructure_canonicalSelmerStructure_of_separatingRight B hsep]

/-- Unconditionally, the dual of `sigmaStrictSelmerStructure A` equals the `A`-relaxation of
`dualSelmerStructure B canonicalSelmerStructure`. -/
@[simp]
theorem dualSelmerStructure_sigmaStrictSelmerStructure
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (A : Set V) :
    dualSelmerStructure B (sigmaStrictSelmerStructure A) =
      (dualSelmerStructure B canonicalSelmerStructure).relax A := by
  rw [← LinearSelmerStructure.canonicalSelmerStructure_strictify, dualSelmerStructure_strictify]

/-- When `B v` is right-separating at every place `v ∉ A`, the dual of
`sigmaStrictSelmerStructure A` is `sigmaStrictSelmerStructure Aᶜ`. -/
theorem dualSelmerStructure_sigmaStrictSelmerStructure_of_separatingRight
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) {A : Set V}
    (hsep : ∀ v ∉ A, (B v).SeparatingRight) :
    dualSelmerStructure B (sigmaStrictSelmerStructure A) =
      sigmaStrictSelmerStructure Aᶜ := by
  rw [← compl_compl A, ← LinearSelmerStructure.strictSelmerStructure_relax Aᶜ,
    dualSelmerStructure_relax_of_separatingRight B strictSelmerStructure (fun v hv ↦ hsep v hv),
    dualSelmerStructure_strictSelmerStructure, compl_compl,
    LinearSelmerStructure.canonicalSelmerStructure_strictify]

end DualStructures

section SelfDual

variable {R V D : Type*} {Hloc : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

namespace LinearSelmerStructure

/-- A Selmer structure `F` on `Hloc` is self-orthogonal (isotropic) relative to local pairings `B`
if `F ≤ dualSelmerStructure B F`. -/
def IsSelfOrthogonal (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) : Prop :=
  F ≤ dualSelmerStructure B F

/-- Definitional characterization of `LinearSelmerStructure.IsSelfOrthogonal`. -/
theorem isSelfOrthogonal_def (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) :
    F.IsSelfOrthogonal B ↔ F ≤ dualSelmerStructure B F :=
  Iff.rfl

/-- `F` is self-orthogonal relative to `B` if and only if `F ≤ dualSelmerStructure B F`. -/
@[simp, grind =]
theorem isSelfOrthogonal_iff_le {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} :
    F.IsSelfOrthogonal B ↔ F ≤ dualSelmerStructure B F :=
  Iff.rfl

/-- `F` is self-orthogonal relative to `B` if and only if `B v x y = 0` for all places `v` and all
`x, y ∈ F.localCond v`. -/
theorem isSelfOrthogonal_iff {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} :
    F.IsSelfOrthogonal B ↔
      ∀ (v : V), ∀ x ∈ F.localCond v, ∀ y ∈ F.localCond v, B v x y = 0 :=
  areMutuallyOrthogonalSelmer_iff

/-- `F` is self-orthogonal relative to `B` if and only if `F` is mutually orthogonal to itself. -/
theorem isSelfOrthogonal_iff_areMutuallyOrthogonalSelmer
    {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D} {F : LinearSelmerStructure R Hloc} :
    F.IsSelfOrthogonal B ↔ AreMutuallyOrthogonalSelmer B F F :=
  Iff.rfl

/-- A Selmer structure `F` on `Hloc` is Lagrangian (self-dual) relative to local pairings `B` if
`F = dualSelmerStructure B F`. -/
def IsLagrangian (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) : Prop :=
  F = dualSelmerStructure B F

/-- Definitional characterization of `LinearSelmerStructure.IsLagrangian`. -/
theorem isLagrangian_def (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) :
    F.IsLagrangian B ↔ F = dualSelmerStructure B F :=
  Iff.rfl

/-- `F` is Lagrangian relative to `B` if and only if `F = dualSelmerStructure B F`. -/
@[simp, grind =]
theorem isLagrangian_iff {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} :
    F.IsLagrangian B ↔ F = dualSelmerStructure B F :=
  Iff.rfl

/-- `F` is Lagrangian relative to `B` if and only if `F` is in exact duality with itself. -/
theorem isLagrangian_iff_areDualSelmer {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} :
    F.IsLagrangian B ↔ AreDualSelmer B F F :=
  Iff.rfl

/-- Every Lagrangian Selmer structure is self-orthogonal. -/
theorem IsLagrangian.isSelfOrthogonal {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} (h : F.IsLagrangian B) :
    F.IsSelfOrthogonal B :=
  h.le

end LinearSelmerStructure

end SelfDual

section DualGlobalMembership

variable {R V D HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [AddCommMonoid HglobDual] [Module R HglobDual]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- Membership in the global dual Selmer module is local right-orthogonality of `locDual v y`
against `F.localCond v` at every place `v`. -/
theorem mem_selmerModule_dualSelmerStructure_iff
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v) (F : LinearSelmerStructure R Hloc)
    {y : HglobDual} :
    y ∈ selmerModule locDual (dualSelmerStructure B F) ↔
      ∀ (v : V), ∀ x ∈ F.localCond v, B v x (locDual v y) = 0 := by
  simp

end DualGlobalMembership

section GlobalReciprocity

variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [AddCommMonoid Hglob] [Module R Hglob]
  [AddCommMonoid HglobDual] [Module R HglobDual]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- Global reciprocity for localization families `loc : ∀ v, Hglob →ₗ[R] Hloc v` and
`locDual : ∀ v, HglobDual →ₗ[R] HlocDual v` relative to local `R`-bilinear pairings `B`: for every
`x : Hglob` and `y : HglobDual`, the placewise local pairing `v ↦ B v (loc v x) (locDual v y)` has
finite support and its finitely supported global sum vanishes in `D`. -/
def SatisfiesGlobalReciprocity
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v) : Prop :=
  ∀ (x : Hglob) (y : HglobDual),
    (fun v : V ↦ B v (loc v x) (locDual v y)).HasFiniteSupport ∧
      (∑ᶠ v : V, B v (loc v x) (locDual v y)) = 0

/-- Definitional characterization of `SatisfiesGlobalReciprocity B loc locDual`. -/
theorem satisfiesGlobalReciprocity_def
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v) :
    SatisfiesGlobalReciprocity B loc locDual ↔
      ∀ (x : Hglob) (y : HglobDual),
        (fun v : V ↦ B v (loc v x) (locDual v y)).HasFiniteSupport ∧
          (∑ᶠ v : V, B v (loc v x) (locDual v y)) = 0 :=
  Iff.rfl

/-- `SatisfiesGlobalReciprocity B loc locDual` holds if and only if every pair `(x, y)` has
finitely supported local pairings whose global `finsum` vanishes. -/
@[simp, grind =]
theorem satisfiesGlobalReciprocity_iff
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v} :
    SatisfiesGlobalReciprocity B loc locDual ↔
      ∀ (x : Hglob) (y : HglobDual),
        (fun v : V ↦ B v (loc v x) (locDual v y)).HasFiniteSupport ∧
          (∑ᶠ v : V, B v (loc v x) (locDual v y)) = 0 :=
  Iff.rfl

/-- Under global reciprocity, `v ↦ B v (loc v x) (locDual v y)` has finite support for every
`x : Hglob` and `y : HglobDual`. -/
theorem SatisfiesGlobalReciprocity.hasFiniteSupport
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (h : SatisfiesGlobalReciprocity B loc locDual) (x : Hglob) (y : HglobDual) :
    (fun v : V ↦ B v (loc v x) (locDual v y)).HasFiniteSupport :=
  (h x y).1

/-- Under global reciprocity, the finitely supported sum `∑ᶠ v, B v (loc v x) (locDual v y)` equals
`0` for every `x : Hglob` and `y : HglobDual`. -/
theorem SatisfiesGlobalReciprocity.finsum_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (h : SatisfiesGlobalReciprocity B loc locDual) (x : Hglob) (y : HglobDual) :
    (∑ᶠ v : V, B v (loc v x) (locDual v y)) = 0 :=
  (h x y).2

/-- Global reciprocity is preserved under swapping `(loc, locDual)` and flipping the local pairings
`B v`. -/
theorem SatisfiesGlobalReciprocity.flip
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (h : SatisfiesGlobalReciprocity B loc locDual) :
    SatisfiesGlobalReciprocity (fun v ↦ (B v).flip) locDual loc :=
  fun y x ↦ ⟨h.hasFiniteSupport x y, h.finsum_eq_zero x y⟩

/-- Equivalence of global reciprocity with its flipped formulation. -/
theorem satisfiesGlobalReciprocity_flip_iff
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v} :
    SatisfiesGlobalReciprocity (fun v ↦ (B v).flip) locDual loc ↔
      SatisfiesGlobalReciprocity B loc locDual :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Finite-set reciprocity reduction (primal relaxed): under global reciprocity, for any finite set
`S : Finset V` of places, any `x ∈ selmerModule loc (F.relax S)`, and any
`y ∈ selmerModule locDual (dualSelmerStructure B F)`, the sum of local pairings over `S`
vanishes. -/
theorem finsum_subset_sum_eq_zero_of_mem_relax_selmerModule
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} (S : Finset V)
    {x : Hglob} (hx : x ∈ selmerModule loc (F.relax (S : Set V)))
    {y : HglobDual} (hy : y ∈ selmerModule locDual (dualSelmerStructure B F)) :
    ∑ v ∈ S, B v (loc v x) (locDual v y) = 0 := by
  have hsupp : Function.support (fun v : V ↦ B v (loc v x) (locDual v y)) ⊆ (S : Set V) := by
    intro v hv
    by_contra hvS
    exact hv ((mem_selmerModule_dualSelmerStructure_iff B locDual F).mp hy v (loc v x)
      (mem_selmerModule_relax_iff.mp hx v hvS))
  rw [← finsum_eq_sum_of_support_subset _ hsupp, hrec.finsum_eq_zero x y]

/-- Finite-set reciprocity reduction (dual relaxed): under global reciprocity, for any finite set
`S : Finset V` of places, any `x ∈ selmerModule loc F`, and any
`y ∈ selmerModule locDual ((dualSelmerStructure B F).relax S)`, the sum of local pairings over `S`
vanishes. -/
theorem finsum_subset_sum_eq_zero_of_mem_dual_relax_selmerModule
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} (S : Finset V)
    {x : Hglob} (hx : x ∈ selmerModule loc F)
    {y : HglobDual} (hy : y ∈ selmerModule locDual ((dualSelmerStructure B F).relax (S : Set V))) :
    ∑ v ∈ S, B v (loc v x) (locDual v y) = 0 :=
  finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec.flip S hy
    (selmerModule_mono_of_le (le_dualSelmerStructure_flip_dualSelmerStructure B F) hx)

/-- Single-place local orthogonality (primal relaxed): under global reciprocity, any class
`x ∈ selmerModule loc (F.relax {v₀})` is locally orthogonal at `v₀` to every class
`y ∈ selmerModule locDual (dualSelmerStructure B F)`. -/
theorem localPairing_eq_zero_of_mem_relax_singleton
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} (v₀ : V)
    {x : Hglob} (hx : x ∈ selmerModule loc (F.relax {v₀}))
    {y : HglobDual} (hy : y ∈ selmerModule locDual (dualSelmerStructure B F)) :
    B v₀ (loc v₀ x) (locDual v₀ y) = 0 := by
  simpa using finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec ({v₀} : Finset V)
    (by simpa using hx) hy

/-- Single-place local orthogonality (dual relaxed): under global reciprocity, any class
`x ∈ selmerModule loc F` is locally orthogonal at `v₀` to every class
`y ∈ selmerModule locDual ((dualSelmerStructure B F).relax {v₀})`. -/
theorem localPairing_eq_zero_of_mem_dual_relax_singleton
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} (v₀ : V)
    {x : Hglob} (hx : x ∈ selmerModule loc F)
    {y : HglobDual} (hy : y ∈ selmerModule locDual ((dualSelmerStructure B F).relax {v₀})) :
    B v₀ (loc v₀ x) (locDual v₀ y) = 0 := by
  simpa using finsum_subset_sum_eq_zero_of_mem_dual_relax_selmerModule hrec ({v₀} : Finset V)
    hx (by simpa using hy)

end GlobalReciprocity

end CommSemiring

section CommRing

section PoitouTatePairing

variable {R V D HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- Local classes in `F.localCond v` annihilate `selmerModule locDual (dualSelmerStructure B F)`
under `B v`, placing `F.localCond v` inside the left kernel of the raw local pairing. -/
theorem localCond_le_ker_poitouTateRaw
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (v : V) :
    F.localCond v ≤ LinearMap.ker
      ((B v).flip.comp
        ((locDual v).comp (selmerModule locDual (dualSelmerStructure B F)).subtype)).flip := by
  intro w hw
  rw [LinearMap.mem_ker]
  ext y
  exact (mem_selmerModule_dualSelmerStructure_iff B locDual F).mp y.2 v w hw

/-- Global dual Selmer classes strictified at `S` vanish at every `v ∈ S`, placing their preimage
inside the right kernel of the partially lifted Poitou–Tate pairing. -/
theorem strictify_comap_le_ker_poitouTateStep
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) {v : V} (hv : v ∈ S) :
    (selmerModule locDual ((dualSelmerStructure B F).strictify S)).comap
      (selmerModule locDual (dualSelmerStructure B F)).subtype ≤
        LinearMap.ker
          ((F.localCond v).liftQ
            ((B v).flip.comp
              ((locDual v).comp (selmerModule locDual (dualSelmerStructure B F)).subtype)).flip
            (localCond_le_ker_poitouTateRaw B locDual F v)).flip := by
  intro y hy
  rw [LinearMap.mem_ker]
  ext z
  have hy0 : locDual v y.1 = 0 := (mem_selmerModule_strictify_iff.mp hy).2 v hv
  change B v z (locDual v y.1) = 0
  rw [hy0, map_zero]

/-- Single-place `R`-bilinear Poitou–Tate quotient pairing at a place `v ∈ S`, pairing
`Hloc v ⧸ F.localCond v` against the relative dual Selmer quotient
`H¹_{F*}(HglobDual) ⧸ H¹_{(F*)_S}(HglobDual)` via `(z mod F(v), ybar) ↦ B v z (locDual v y)`. -/
noncomputable def poitouTateLocalPairing
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) {v : V} (hv : v ∈ S) :
    (Hloc v ⧸ F.localCond v) →ₗ[R]
      (selmerModule locDual (dualSelmerStructure B F) ⧸
        (selmerModule locDual ((dualSelmerStructure B F).strictify S)).comap
          (selmerModule locDual (dualSelmerStructure B F)).subtype) →ₗ[R] D :=
  let raw : Hloc v →ₗ[R] selmerModule locDual (dualSelmerStructure B F) →ₗ[R] D :=
    ((B v).flip.comp
      ((locDual v).comp (selmerModule locDual (dualSelmerStructure B F)).subtype)).flip
  let step₁ : (Hloc v ⧸ F.localCond v) →ₗ[R]
      selmerModule locDual (dualSelmerStructure B F) →ₗ[R] D :=
    (F.localCond v).liftQ raw (localCond_le_ker_poitouTateRaw B locDual F v)
  (((selmerModule locDual ((dualSelmerStructure B F).strictify S)).comap
    (selmerModule locDual (dualSelmerStructure B F)).subtype).liftQ step₁.flip
      (strictify_comap_le_ker_poitouTateStep B locDual F S hv)).flip

/-- Definitional equation for `poitouTateLocalPairing B locDual F S hv`. -/
theorem poitouTateLocalPairing_def
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) {v : V} (hv : v ∈ S) :
    poitouTateLocalPairing B locDual F S hv =
      (((selmerModule locDual ((dualSelmerStructure B F).strictify S)).comap
        (selmerModule locDual (dualSelmerStructure B F)).subtype).liftQ
        ((F.localCond v).liftQ
          (((B v).flip.comp
            ((locDual v).comp (selmerModule locDual (dualSelmerStructure B F)).subtype)).flip)
          (localCond_le_ker_poitouTateRaw B locDual F v)).flip
        (strictify_comap_le_ker_poitouTateStep B locDual F S hv)).flip :=
  rfl

/-- Evaluating `poitouTateLocalPairing` on quotient representatives `z` and `y` yields
`B v z (locDual v y.1)`. -/
@[simp, grind =]
theorem poitouTateLocalPairing_apply_mk
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) {v : V} (hv : v ∈ S)
    (z : Hloc v) (y : selmerModule locDual (dualSelmerStructure B F)) :
    poitouTateLocalPairing B locDual F S hv (Submodule.Quotient.mk z) (Submodule.Quotient.mk y) =
      B v z (locDual v y.1) :=
  rfl

/-- The global Poitou–Tate `R`-bilinear duality pairing for a finite set `S : Finset V` of places,
pairing local coset tuples `(z_v mod F.localCond v)_{v ∈ S}` against the relative dual Selmer
quotient `H¹_{F*}(HglobDual) ⧸ H¹_{(F*)_S}(HglobDual)` via `∑ v ∈ S, B v z_v (locDual v y)`. -/
noncomputable def poitouTatePairing
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    (∀ v : S, Hloc v.1 ⧸ F.localCond v.1) →ₗ[R]
      (selmerModule locDual (dualSelmerStructure B F) ⧸
        (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
          (selmerModule locDual (dualSelmerStructure B F)).subtype) →ₗ[R] D :=
  ∑ v ∈ S.attach, (poitouTateLocalPairing B locDual F (S : Set V) v.2).comp (LinearMap.proj v)

/-- Definitional equation for `poitouTatePairing B locDual F S`. -/
theorem poitouTatePairing_def
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    poitouTatePairing B locDual F S =
      ∑ v ∈ S.attach,
        (poitouTateLocalPairing B locDual F (S : Set V) v.2).comp (LinearMap.proj v) :=
  rfl

/-- Evaluation of `poitouTatePairing` on coset representatives `z : ∀ v : S, Hloc v.1` and
`y : selmerModule locDual (dualSelmerStructure B F)`. -/
theorem poitouTatePairing_apply_mk
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Finset V)
    (z : ∀ v : S, Hloc v.1)
    (y : selmerModule locDual (dualSelmerStructure B F)) :
    poitouTatePairing B locDual F S (fun v ↦ Submodule.Quotient.mk (z v))
      (Submodule.Quotient.mk y) =
      ∑ v ∈ S.attach, B v.1 (z v) (locDual v.1 y.1) := by
  simp [poitouTatePairing_def]

/-- Evaluation of `poitouTatePairing` on coset representatives restricted from a global local tuple
`z : ∀ v : V, Hloc v`. -/
theorem poitouTatePairing_apply_mk_of_pi
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Finset V)
    (z : ∀ v : V, Hloc v)
    (y : selmerModule locDual (dualSelmerStructure B F)) :
    poitouTatePairing B locDual F S (fun v ↦ Submodule.Quotient.mk (z v.1))
      (Submodule.Quotient.mk y) =
      ∑ v ∈ S, B v (z v) (locDual v y.1) := by
  rw [poitouTatePairing_apply_mk]
  exact Finset.sum_attach S fun v ↦ B v (z v) (locDual v y.1)

section PoitouTateComplex

variable {Hglob : Type*} [AddCommGroup Hglob] [Module R Hglob]

/-- Annihilation of global `S`-relaxed classes under the Poitou–Tate pairing: under global
reciprocity, every `x : selmerModule loc (F.relax S)` maps via `relaxObstructionMap loc F S` into
the left annihilator of the relative dual Selmer quotient. -/
theorem poitouTatePairing_relaxObstructionMap_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V)
    (x : selmerModule loc (F.relax (S : Set V)))
    (ybar : selmerModule locDual (dualSelmerStructure B F) ⧸
      (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
        (selmerModule locDual (dualSelmerStructure B F)).subtype) :
    poitouTatePairing B locDual F S (relaxObstructionMap loc F (S : Set V) x) ybar = 0 := by
  refine Submodule.Quotient.induction_on _ ybar fun y ↦ ?_
  have hobs : relaxObstructionMap loc F (S : Set V) x =
      fun (v : S) ↦ Submodule.Quotient.mk (loc v.1 x.1) := by
    ext v
    exact Submodule.mkQ_apply _ _
  rw [hobs, poitouTatePairing_apply_mk_of_pi B locDual F S (fun v ↦ loc v x.1) y]
  exact finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec S x.2 y.2

/-- Poitou–Tate complex property: under global reciprocity, the image of
`relaxObstructionMap loc F S` is contained in the left kernel of
`poitouTatePairing B locDual F S`. -/
theorem range_relaxObstructionMap_le_ker_poitouTatePairing
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    LinearMap.range (relaxObstructionMap loc F (S : Set V)) ≤
      LinearMap.ker (poitouTatePairing B locDual F S) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  exact LinearMap.ext fun ybar ↦ poitouTatePairing_relaxObstructionMap_eq_zero hrec F S x ybar

end PoitouTateComplex

end PoitouTatePairing

end CommRing

section Witnesses

/-- Non-vacuity witness over `ℤ` indexed by `Bool`: there exist right-separating local bilinear
pairings `B` with nonzero individual local invariants, diagonal localization maps `loc` and
`locDual`, and nontrivial dual Selmer structures `F` and `G` satisfying
`SatisfiesGlobalReciprocity B loc locDual` and `AreDualSelmer B F G`. -/
theorem exists_nontrivial_globalReciprocity_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (loc locDual : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ)
      (F G : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      SatisfiesGlobalReciprocity B loc locDual ∧
        (∀ b : Bool, (B b).SeparatingRight) ∧
        B true (loc true 1) (locDual true 1) ≠ 0 ∧
        AreDualSelmer B F G ∧
        F ≠ ⊥ ∧ F ≠ ⊤ := by
  let B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
    fun b ↦ if b then LinearMap.lsmul ℤ ℤ else -LinearMap.lsmul ℤ ℤ
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  let locDual : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ) := sigmaStrictSelmerStructure {true}
  let G : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ) := sigmaStrictSelmerStructure {false}
  have hsep : ∀ b : Bool, (B b).SeparatingRight := by
    intro b y hy
    have h1 := hy 1
    cases b <;> simpa [B] using h1
  refine ⟨B, loc, locDual, F, G, ?_, hsep, by simp [B, loc, locDual], ?_, ?_, ?_⟩
  · intro x y
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    simp [B, loc, locDual]
  · rw [areDualSelmer_iff]
    have hc : ({true} : Set Bool)ᶜ = {false} := by
      ext b
      cases b <;> simp
    rw [show F = sigmaStrictSelmerStructure {true} from rfl,
      dualSelmerStructure_sigmaStrictSelmerStructure_of_separatingRight B (fun b _ ↦ hsep b), hc]
  · intro hbot
    have hfalse : F.localCond false = ⊥ := by rw [hbot, LinearSelmerStructure.bot_localCond]
    have hmem : (1 : ℤ) ∈ F.localCond false := by simp [F]
    rw [hfalse, Submodule.mem_bot] at hmem
    omega
  · intro htop
    have htrue : F.localCond true = ⊤ := by rw [htop, LinearSelmerStructure.top_localCond]
    have hmem : (1 : ℤ) ∈ F.localCond true := by rw [htrue]; trivial
    simp [F] at hmem

/-- Non-tautology witness for `SatisfiesGlobalReciprocity` over `ℤ` indexed by `Bool`: when both
places carry `LinearMap.lsmul ℤ ℤ`, diagonal localizations violate global reciprocity. -/
theorem exists_not_satisfiesGlobalReciprocity_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (loc locDual : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ),
      ¬ SatisfiesGlobalReciprocity B loc locDual := by
  let B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.lsmul ℤ ℤ
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  let locDual : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  refine ⟨B, loc, locDual, fun hrec ↦ ?_⟩
  have hsum := hrec.finsum_eq_zero 1 1
  rw [finsum_eq_sum_of_fintype] at hsum
  norm_num [B, loc, locDual] at hsum

/-- Non-vacuity witness for `LinearSelmerStructure.IsLagrangian` over `ℤ × ℤ` indexed by `Bool`:
under signed hyperbolic local pairings satisfying global reciprocity and right-separability, the
first coordinate summand `ℤ × {0}` defines a Lagrangian Selmer structure. -/
theorem exists_isLagrangian_int :
    ∃ (B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ)
      (loc locDual : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))
      (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ)),
      SatisfiesGlobalReciprocity B loc locDual ∧
        (∀ b : Bool, (B b).SeparatingRight) ∧
        F.IsLagrangian B := by
  let p₁ : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ
  let p₂ : (ℤ × ℤ) →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ
  let H : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    ((LinearMap.lsmul ℤ ℤ).comp p₁).compl₂ p₂ + ((LinearMap.lsmul ℤ ℤ).comp p₂).compl₂ p₁
  let B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ := fun b ↦ if b then H else -H
  let loc : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun _ ↦ LinearMap.id
  let locDual : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun _ ↦ LinearMap.id
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := ⟨fun _ ↦ LinearMap.ker p₂⟩
  have hsep : ∀ b : Bool, (B b).SeparatingRight := by
    rintro b ⟨y₁, y₂⟩ hy
    have h01 := hy (0, 1)
    have h10 := hy (1, 0)
    exact Prod.ext
      (by cases b <;> simpa [B, H, p₁, p₂] using h01)
      (by cases b <;> simpa [B, H, p₁, p₂] using h10)
  refine ⟨B, loc, locDual, F, ?_, hsep, ?_⟩
  · intro x y
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    simp [B, loc, locDual]
  · rw [LinearSelmerStructure.isLagrangian_iff]
    ext b ⟨y₁, y₂⟩
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hy₂ : y₂ = 0 := by simpa [F, p₂] using hy
      subst hy₂
      cases b <;> simp [B, H, p₁, p₂, F]
    · have h10 := (mem_dualSelmerStructure_localCond_iff B F b).mp hy (1, 0) (by simp [F, p₂])
      cases b <;> simpa [F, B, H, p₁, p₂] using h10

/-- Non-tautology witness for `LinearSelmerStructure.IsSelfOrthogonal` over `ℤ` indexed by `Bool`:
under signed multiplication pairings, `canonicalSelmerStructure` is not self-orthogonal. -/
theorem exists_not_isSelfOrthogonal_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (G : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      ¬ G.IsSelfOrthogonal B := by
  let B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
    fun b ↦ if b then LinearMap.lsmul ℤ ℤ else -LinearMap.lsmul ℤ ℤ
  refine ⟨B, canonicalSelmerStructure, fun h ↦ ?_⟩
  have h1 := LinearSelmerStructure.isSelfOrthogonal_iff.mp h true 1 (by simp) 1 (by simp)
  norm_num [B] at h1

/-- Non-tautology witness for `AreMutuallyOrthogonalSelmer` over `ℤ` indexed by `Bool`: under
signed multiplication pairings, `canonicalSelmerStructure` is not mutually orthogonal to itself. -/
theorem exists_not_areMutuallyOrthogonalSelmer_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (F G : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      ¬ AreMutuallyOrthogonalSelmer B F G := by
  let B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
    fun b ↦ if b then LinearMap.lsmul ℤ ℤ else -LinearMap.lsmul ℤ ℤ
  refine ⟨B, canonicalSelmerStructure, canonicalSelmerStructure, fun h ↦ ?_⟩
  have h1 := areMutuallyOrthogonalSelmer_iff.mp h true 1 (by simp) 1 (by simp)
  norm_num [B] at h1

/-- Non-tautology witness for `AreDualSelmer` over `ℤ` indexed by `Bool`: under signed
multiplication pairings, `canonicalSelmerStructure` is not in exact duality with itself. -/
theorem exists_not_areDualSelmer_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (F G : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      ¬ AreDualSelmer B F G := by
  rcases exists_not_areMutuallyOrthogonalSelmer_int with ⟨B, F, G, h⟩
  exact ⟨B, F, G, fun hdual ↦ h hdual.areMutuallyOrthogonalSelmer⟩

/-- Non-tautology witness for `LinearSelmerStructure.IsLagrangian` over `ℤ` indexed by `Bool`:
under signed multiplication pairings, `canonicalSelmerStructure` is not Lagrangian. -/
theorem exists_not_isLagrangian_int :
    ∃ (B : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ)
      (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      ¬ F.IsLagrangian B := by
  rcases exists_not_isSelfOrthogonal_int with ⟨B, F, h⟩
  exact ⟨B, F, fun hlag ↦ h hlag.isSelfOrthogonal⟩

end Witnesses

end NumberTheory
