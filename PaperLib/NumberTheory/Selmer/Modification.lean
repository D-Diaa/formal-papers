module

public import PaperLib.NumberTheory.Selmer.Lattice

/-!
# Local Modifications of Mazur–Rubin Selmer Structures

This module formalizes local modifications of `R`-linear Mazur–Rubin Selmer structures
`LinearSelmerStructure R Hloc` along arbitrary subsets of places `V`: local replacement
`F.replace C L`, relaxation `F.relax B`, and strictification `F.strictify A`. We establish their
pointwise, lattice-level, and global submodule identities, empty/universal absorption and iterated
union laws, commutativity on disjoint sets of places, exactness of the strictification evaluation
map `strictifyEvalMap` and relaxation obstruction map `relaxObstructionMap`, transverse
intersection identities `F ⊓ F[C ← L] = F_C` at local, lattice, and global Selmer levels, and
concrete non-vacuity witnesses over `ℤ`.

## Main declarations

* `NumberTheory.LinearSelmerStructure.replace`: local replacement `F.replace C L` taking
  `L.localCond v` for `v ∈ C` and `F.localCond v` for `v ∉ C`.
* `NumberTheory.LinearSelmerStructure.relax`: relaxation `F.relax B` defined as
  `F.replace B canonicalSelmerStructure`, imposing `⊤` at `v ∈ B` and retaining `F.localCond v`
  outside `B`.
* `NumberTheory.LinearSelmerStructure.strictify`: strictification `F.strictify A` defined as
  `F.replace A strictSelmerStructure`, imposing `⊥` at `v ∈ A` and retaining `F.localCond v`
  outside `A`.
* `NumberTheory.LinearSelmerStructure.strictify_eq_inf_sigmaStrict`,
  `NumberTheory.LinearSelmerStructure.strictify_le`,
  `NumberTheory.LinearSelmerStructure.strictify_le_sigmaStrict`,
  `NumberTheory.LinearSelmerStructure.le_relax`,
  `NumberTheory.LinearSelmerStructure.inf_replace_eq_strictify`: complete-lattice bridges for
  strictification, relaxation, and transverse local replacement.
* `NumberTheory.strictifyEvalMap`, `NumberTheory.ker_strictifyEvalMap`: `R`-linear evaluation map
  `selmerModule loc F →ₗ[R] ∀ v : A, F.localCond v.1` with kernel corresponding to
  `selmerModule loc (F.strictify A)`.
* `NumberTheory.relaxObstructionMap`, `NumberTheory.ker_relaxObstructionMap`: `R`-linear local
  obstruction map `selmerModule loc (F.relax B) →ₗ[R] ∀ v : B, Hloc v.1 ⧸ F.localCond v.1` with
  kernel corresponding to `selmerModule loc F`.
* `NumberTheory.LinearSelmerStructure.localCond_inf_replace_eq_strictify`,
  `NumberTheory.selmerModule_inf_replace_eq_strictify`: pointwise and global transverse
  intersection identities when `Disjoint (F.localCond v) (L.localCond v)` for all `v ∈ C`.
-/

@[expose] public section

namespace NumberTheory

section Semiring

variable {R V : Type*} {Hloc : V → Type*} [Semiring R]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

namespace LinearSelmerStructure

section Definitions

/-- Local replacement of a Selmer structure `F` along a subset `C : Set V` of places by a second
Selmer structure `L`, assigning `L.localCond v` for `v ∈ C` and `F.localCond v` for `v ∉ C`. -/
noncomputable def replace (F : LinearSelmerStructure R Hloc) (C : Set V)
    (L : LinearSelmerStructure R Hloc) : LinearSelmerStructure R Hloc where
  localCond v := by
    classical
    exact if v ∈ C then L.localCond v else F.localCond v

/-- At a place `v ∈ C`, the local replacement `F.replace C L` agrees with `L`. -/
theorem replace_localCond_of_mem {F L : LinearSelmerStructure R Hloc} {C : Set V} {v : V}
    (hv : v ∈ C) :
    (F.replace C L).localCond v = L.localCond v := by
  classical
  simp [replace, hv]

/-- Outside `C`, the local replacement `F.replace C L` retains the local condition of `F`. -/
theorem replace_localCond_of_notMem {F L : LinearSelmerStructure R Hloc} {C : Set V} {v : V}
    (hv : v ∉ C) :
    (F.replace C L).localCond v = F.localCond v := by
  classical
  simp [replace, hv]

/-- A local class `y : Hloc v` belongs to `(F.replace C L).localCond v` if and only if it belongs
to `L.localCond v` when `v ∈ C` and to `F.localCond v` when `v ∉ C`. -/
@[simp, grind =]
theorem mem_replace_localCond_iff {F L : LinearSelmerStructure R Hloc} {C : Set V} {v : V}
    {y : Hloc v} :
    y ∈ (F.replace C L).localCond v ↔
      (v ∈ C → y ∈ L.localCond v) ∧ (v ∉ C → y ∈ F.localCond v) := by
  by_cases hv : v ∈ C
  · simp [replace_localCond_of_mem hv, hv]
  · simp [replace_localCond_of_notMem hv, hv]

/-- Relaxation of a Selmer structure `F` along a subset `B : Set V` of places, imposing the top
submodule `⊤` at `v ∈ B` and retaining `F.localCond v` for `v ∉ B`. -/
noncomputable def relax (F : LinearSelmerStructure R Hloc) (B : Set V) :
    LinearSelmerStructure R Hloc :=
  F.replace B canonicalSelmerStructure

/-- At a relaxed place `v ∈ B`, the local condition of `F.relax B` is `⊤`. -/
theorem relax_localCond_of_mem {F : LinearSelmerStructure R Hloc} {B : Set V} {v : V}
    (hv : v ∈ B) :
    (F.relax B).localCond v = ⊤ := by
  rw [relax, replace_localCond_of_mem hv, canonicalSelmerStructure_localCond]

/-- Outside `B`, the relaxation `F.relax B` retains `F.localCond v`. -/
theorem relax_localCond_of_notMem {F : LinearSelmerStructure R Hloc} {B : Set V} {v : V}
    (hv : v ∉ B) :
    (F.relax B).localCond v = F.localCond v :=
  F.replace_localCond_of_notMem hv

/-- A local class `y : Hloc v` belongs to `(F.relax B).localCond v` if and only if `v ∉ B` implies
`y ∈ F.localCond v`. -/
@[simp, grind =]
theorem mem_relax_localCond_iff {F : LinearSelmerStructure R Hloc} {B : Set V} {v : V}
    {y : Hloc v} :
    y ∈ (F.relax B).localCond v ↔ (v ∉ B → y ∈ F.localCond v) := by
  by_cases hv : v ∈ B
  · simp [relax_localCond_of_mem hv, hv]
  · simp [relax_localCond_of_notMem hv, hv]

/-- Strictification of a Selmer structure `F` along a subset `A : Set V` of places, imposing the
zero submodule `⊥` at `v ∈ A` and retaining `F.localCond v` for `v ∉ A`. -/
noncomputable def strictify (F : LinearSelmerStructure R Hloc) (A : Set V) :
    LinearSelmerStructure R Hloc :=
  F.replace A strictSelmerStructure

/-- At a strictified place `v ∈ A`, the local condition of `F.strictify A` is `⊥`. -/
theorem strictify_localCond_of_mem {F : LinearSelmerStructure R Hloc} {A : Set V} {v : V}
    (hv : v ∈ A) :
    (F.strictify A).localCond v = ⊥ := by
  rw [strictify, replace_localCond_of_mem hv, strictSelmerStructure_localCond]

/-- Outside `A`, the strictification `F.strictify A` retains `F.localCond v`. -/
theorem strictify_localCond_of_notMem {F : LinearSelmerStructure R Hloc} {A : Set V} {v : V}
    (hv : v ∉ A) :
    (F.strictify A).localCond v = F.localCond v :=
  F.replace_localCond_of_notMem hv

/-- A local class `y : Hloc v` belongs to `(F.strictify A).localCond v` if and only if it belongs
to `F.localCond v` and vanishes when `v ∈ A`. -/
@[simp, grind =]
theorem mem_strictify_localCond_iff {F : LinearSelmerStructure R Hloc} {A : Set V} {v : V}
    {y : Hloc v} :
    y ∈ (F.strictify A).localCond v ↔ y ∈ F.localCond v ∧ (v ∈ A → y = 0) := by
  by_cases hv : v ∈ A
  · simp +contextual [strictify_localCond_of_mem hv, hv]
  · simp [strictify_localCond_of_notMem hv, hv]

end Definitions

section Identities

/-- Replacing local conditions along `B` by `canonicalSelmerStructure` recovers `F.relax B`. -/
@[simp]
theorem replace_canonicalSelmerStructure (F : LinearSelmerStructure R Hloc) (B : Set V) :
    F.replace B canonicalSelmerStructure = F.relax B :=
  rfl

/-- Replacing local conditions along `A` by `strictSelmerStructure` recovers `F.strictify A`. -/
@[simp]
theorem replace_strictSelmerStructure (F : LinearSelmerStructure R Hloc) (A : Set V) :
    F.replace A strictSelmerStructure = F.strictify A :=
  rfl

/-- Strictifying `canonicalSelmerStructure` along `A` yields `sigmaStrictSelmerStructure A`. -/
@[simp]
theorem canonicalSelmerStructure_strictify (A : Set V) :
    (canonicalSelmerStructure : LinearSelmerStructure R Hloc).strictify A =
      sigmaStrictSelmerStructure A := by
  ext v y
  simp

/-- Relaxing `strictSelmerStructure` along `B` yields `sigmaStrictSelmerStructure Bᶜ`. -/
@[simp]
theorem strictSelmerStructure_relax (B : Set V) :
    (strictSelmerStructure : LinearSelmerStructure R Hloc).relax B =
      sigmaStrictSelmerStructure Bᶜ := by
  ext v y
  simp

/-- Pointwise decomposition of `F.strictify A` as the intersection of `F` with
`sigmaStrictSelmerStructure A`. -/
theorem strictify_localCond_eq_inf (F : LinearSelmerStructure R Hloc) (A : Set V) (v : V) :
    (F.strictify A).localCond v =
      F.localCond v ⊓ (sigmaStrictSelmerStructure A).localCond v := by
  ext y
  simp

/-- Strictifying `F` along `A` equals the lattice meet `F ⊓ sigmaStrictSelmerStructure A`. -/
theorem strictify_eq_inf_sigmaStrict (F : LinearSelmerStructure R Hloc) (A : Set V) :
    F.strictify A = F ⊓ sigmaStrictSelmerStructure A :=
  LinearSelmerStructure.ext (funext fun v ↦ F.strictify_localCond_eq_inf A v)

/-- Strictifying `F` along `A` refines the local condition at every place `v`. -/
theorem strictify_localCond_le (F : LinearSelmerStructure R Hloc) (A : Set V) (v : V) :
    (F.strictify A).localCond v ≤ F.localCond v :=
  fun _ hy ↦ (mem_strictify_localCond_iff.mp hy).1

/-- Strictifying `F` along `A` produces a finer Selmer structure `F.strictify A ≤ F`. -/
theorem strictify_le (F : LinearSelmerStructure R Hloc) (A : Set V) :
    F.strictify A ≤ F :=
  F.strictify_localCond_le A

/-- Strictifying `F` along `A` is bounded above by `sigmaStrictSelmerStructure A`. -/
theorem strictify_le_sigmaStrict (F : LinearSelmerStructure R Hloc) (A : Set V) :
    F.strictify A ≤ sigmaStrictSelmerStructure A := by
  rw [F.strictify_eq_inf_sigmaStrict A]
  exact inf_le_right

/-- Relaxing `F` along `B` enlarges the local condition at every place `v`. -/
theorem localCond_le_relax (F : LinearSelmerStructure R Hloc) (B : Set V) (v : V) :
    F.localCond v ≤ (F.relax B).localCond v :=
  fun _ hy ↦ mem_relax_localCond_iff.mpr fun _ ↦ hy

/-- Relaxing `F` along `B` produces a coarser Selmer structure `F ≤ F.relax B`. -/
theorem le_relax (F : LinearSelmerStructure R Hloc) (B : Set V) :
    F ≤ F.relax B :=
  F.localCond_le_relax B

/-- Local replacement along the empty set of places leaves `F` unchanged. -/
@[simp]
theorem replace_empty (F L : LinearSelmerStructure R Hloc) : F.replace ∅ L = F := by
  ext v y
  simp

/-- Local replacement along all places `Set.univ` overwrites `F` with `L`. -/
@[simp]
theorem replace_univ (F L : LinearSelmerStructure R Hloc) : F.replace Set.univ L = L := by
  ext v y
  simp

/-- Relaxing along the empty set of places leaves `F` unchanged. -/
@[simp]
theorem relax_empty (F : LinearSelmerStructure R Hloc) : F.relax ∅ = F :=
  F.replace_empty canonicalSelmerStructure

/-- Relaxing along all places `Set.univ` produces `canonicalSelmerStructure`. -/
@[simp]
theorem relax_univ (F : LinearSelmerStructure R Hloc) :
    F.relax Set.univ = canonicalSelmerStructure :=
  F.replace_univ canonicalSelmerStructure

/-- Strictifying along the empty set of places leaves `F` unchanged. -/
@[simp]
theorem strictify_empty (F : LinearSelmerStructure R Hloc) : F.strictify ∅ = F :=
  F.replace_empty strictSelmerStructure

/-- Strictifying along all places `Set.univ` produces `strictSelmerStructure`. -/
@[simp]
theorem strictify_univ (F : LinearSelmerStructure R Hloc) :
    F.strictify Set.univ = strictSelmerStructure :=
  F.replace_univ strictSelmerStructure

/-- Iterated relaxation along `B` and `B'` coincides with relaxation along `B ∪ B'`. -/
@[simp]
theorem relax_relax (F : LinearSelmerStructure R Hloc) (B B' : Set V) :
    (F.relax B).relax B' = F.relax (B ∪ B') := by
  ext v y
  by_cases hv : v ∈ B <;> by_cases hv' : v ∈ B' <;> simp [hv, hv']

/-- Iterated strictification along `A` and `A'` coincides with strictification along `A ∪ A'`. -/
@[simp]
theorem strictify_strictify (F : LinearSelmerStructure R Hloc) (A A' : Set V) :
    (F.strictify A).strictify A' = F.strictify (A ∪ A') := by
  ext v y
  by_cases hv : v ∈ A <;> by_cases hv' : v ∈ A' <;> simp [hv, hv']

/-- Subsequent local replacement on a superset `C₂ ⊇ C₁` overwrites the earlier replacement on
`C₁`. -/
theorem replace_replace_of_subset {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    (F L₁ L₂ : LinearSelmerStructure R Hloc) :
    (F.replace C₁ L₁).replace C₂ L₂ = F.replace C₂ L₂ := by
  ext v y
  by_cases hv₂ : v ∈ C₂
  · simp [hv₂]
  · have hv₁ : v ∉ C₁ := fun hv₁ ↦ hv₂ (h hv₁)
    simp [hv₁, hv₂]

/-- Local replacements along disjoint subsets `C₁` and `C₂` commute. -/
theorem replace_comm_of_disjoint {C₁ C₂ : Set V} (h : Disjoint C₁ C₂)
    (F L₁ L₂ : LinearSelmerStructure R Hloc) :
    (F.replace C₁ L₁).replace C₂ L₂ = (F.replace C₂ L₂).replace C₁ L₁ := by
  ext v y
  by_cases h₁ : v ∈ C₁
  · have h₂ : v ∉ C₂ := Set.disjoint_left.mp h h₁
    simp [h₁, h₂]
  · by_cases h₂ : v ∈ C₂ <;> simp [h₁, h₂]

/-- Relaxation along `B` and strictification along `A` commute whenever `A` and `B` are disjoint. -/
theorem relax_strictify_comm_of_disjoint {A B : Set V} (h : Disjoint A B)
    (F : LinearSelmerStructure R Hloc) :
    (F.relax B).strictify A = (F.strictify A).relax B :=
  replace_comm_of_disjoint h.symm F canonicalSelmerStructure strictSelmerStructure

/-- Pointwise transverse intersection: if `F.localCond v` and `L.localCond v` are disjoint for all
`v ∈ C`, then `F.localCond v ⊓ (F.replace C L).localCond v = (F.strictify C).localCond v`. -/
theorem localCond_inf_replace_eq_strictify {C : Set V} {F L : LinearSelmerStructure R Hloc}
    (hC : ∀ v ∈ C, Disjoint (F.localCond v) (L.localCond v)) (v : V) :
    F.localCond v ⊓ (F.replace C L).localCond v = (F.strictify C).localCond v := by
  by_cases hv : v ∈ C
  · rw [replace_localCond_of_mem hv, strictify_localCond_of_mem hv, (hC v hv).eq_bot]
  · rw [replace_localCond_of_notMem hv, strictify_localCond_of_notMem hv, inf_idem]

/-- Lattice transverse intersection identity: if `F.localCond v` and `L.localCond v` are disjoint
at every place `v ∈ C`, then `F ⊓ F.replace C L = F.strictify C`. -/
theorem inf_replace_eq_strictify {C : Set V} {F L : LinearSelmerStructure R Hloc}
    (hC : ∀ v ∈ C, Disjoint (F.localCond v) (L.localCond v)) :
    F ⊓ F.replace C L = F.strictify C :=
  LinearSelmerStructure.ext (funext fun v ↦ F.localCond_inf_replace_eq_strictify hC v)

end Identities

end LinearSelmerStructure

section GlobalSemiring

variable {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob]

/-- Membership in the `B`-relaxed Selmer module is equivalent to satisfying `F.localCond v` at all
places `v ∉ B`. -/
theorem mem_selmerModule_relax_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F : LinearSelmerStructure R Hloc} {B : Set V} {x : Hglob} :
    x ∈ selmerModule loc (F.relax B) ↔ ∀ v ∉ B, loc v x ∈ F.localCond v := by
  simp

/-- Membership in the `A`-strictified Selmer module is equivalent to membership in
`selmerModule loc F` together with vanishing of `loc v x` at every `v ∈ A`. -/
theorem mem_selmerModule_strictify_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F : LinearSelmerStructure R Hloc} {A : Set V} {x : Hglob} :
    x ∈ selmerModule loc (F.strictify A) ↔
      x ∈ selmerModule loc F ∧ ∀ v ∈ A, loc v x = 0 := by
  simp [forall_and]

/-- The `A`-strictified Selmer module equals the intersection of `selmerModule loc F` with
`selmerModule loc (sigmaStrictSelmerStructure A)`. -/
theorem selmerModule_strictify_eq_inf (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    selmerModule loc (F.strictify A) =
      selmerModule loc F ⊓ selmerModule loc (sigmaStrictSelmerStructure A) := by
  rw [F.strictify_eq_inf_sigmaStrict A, selmerModule_inf]

/-- Strictifying `F` along `A` shrinks the global Selmer module. -/
theorem selmerModule_strictify_le (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    selmerModule loc (F.strictify A) ≤ selmerModule loc F :=
  selmerModule_mono_of_le (F.strictify_le A)

/-- Relaxing `F` along `B` enlarges the global Selmer module. -/
theorem selmerModule_le_relax (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) :
    selmerModule loc F ≤ selmerModule loc (F.relax B) :=
  selmerModule_mono_of_le (F.le_relax B)

/-- The `R`-linear strictification evaluation map `selmerModule loc F →ₗ[R] ∀ v : A, F.localCond v`
sending `x` to `v ↦ loc v x`. -/
def strictifyEvalMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (A : Set V) :
    selmerModule loc F →ₗ[R] ∀ v : A, F.localCond v.1 :=
  LinearMap.pi fun v ↦
    ((loc v.1).comp (selmerModule loc F).subtype).codRestrict (F.localCond v.1)
      fun x ↦ mem_selmerModule_iff.mp x.2 v.1

/-- Definitional equation for `strictifyEvalMap loc F A`. -/
theorem strictifyEvalMap_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    strictifyEvalMap loc F A =
      LinearMap.pi fun v ↦
        ((loc v.1).comp (selmerModule loc F).subtype).codRestrict (F.localCond v.1)
          fun x ↦ mem_selmerModule_iff.mp x.2 v.1 :=
  rfl

/-- At each place `v : A`, `strictifyEvalMap loc F A x v` is `loc v.1 x.1` viewed inside
`F.localCond v.1`. -/
theorem strictifyEvalMap_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) (x : selmerModule loc F) (v : A) :
    strictifyEvalMap loc F A x v = ⟨loc v.1 x.1, mem_selmerModule_iff.mp x.2 v.1⟩ :=
  rfl

/-- Coercing `strictifyEvalMap loc F A x v` into `Hloc v.1` yields `loc v.1 x.1`. -/
@[simp, grind =]
theorem coe_strictifyEvalMap_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) (x : selmerModule loc F) (v : A) :
    (strictifyEvalMap loc F A x v : Hloc v.1) = loc v.1 x.1 :=
  rfl

/-- Exactness of strictification evaluation: the kernel of `strictifyEvalMap loc F A` inside
`selmerModule loc F` is the preimage of `selmerModule loc (F.strictify A)`. -/
theorem ker_strictifyEvalMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    LinearMap.ker (strictifyEvalMap loc F A) =
      (selmerModule loc (F.strictify A)).comap (selmerModule loc F).subtype := by
  ext x
  simp [funext_iff, Subtype.ext_iff, mem_selmerModule_iff.mp x.2]

/-- Pushing forward `LinearMap.ker (strictifyEvalMap loc F A)` to `Hglob` recovers
`selmerModule loc (F.strictify A)`. -/
theorem map_subtype_ker_strictifyEvalMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (A : Set V) :
    (LinearMap.ker (strictifyEvalMap loc F A)).map (selmerModule loc F).subtype =
      selmerModule loc (F.strictify A) := by
  rw [ker_strictifyEvalMap]
  exact Submodule.map_comap_eq_self (by simpa using selmerModule_strictify_le loc F A)

/-- Global transverse intersection: if `F.localCond v` and `L.localCond v` are disjoint for all
`v ∈ C`, then `selmerModule loc F ⊓ selmerModule loc (F.replace C L)` equals
`selmerModule loc (F.strictify C)`. -/
theorem selmerModule_inf_replace_eq_strictify (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    {C : Set V} {F L : LinearSelmerStructure R Hloc}
    (hC : ∀ v ∈ C, Disjoint (F.localCond v) (L.localCond v)) :
    selmerModule loc F ⊓ selmerModule loc (F.replace C L) =
      selmerModule loc (F.strictify C) := by
  rw [← selmerModule_inf, LinearSelmerStructure.inf_replace_eq_strictify hC]

end GlobalSemiring

end Semiring

section Ring

variable {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
  [AddCommGroup Hglob] [Module R Hglob]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- The `R`-linear local obstruction map on the `B`-relaxed Selmer module, sending
`x ∈ selmerModule loc (F.relax B)` to the tuple of cosets `(loc v x mod F.localCond v)_{v ∈ B}`. -/
noncomputable def relaxObstructionMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) :
    selmerModule loc (F.relax B) →ₗ[R] ∀ v : B, Hloc v.1 ⧸ F.localCond v.1 :=
  LinearMap.pi fun v ↦
    ((F.localCond v.1).mkQ.comp (loc v.1)).comp (selmerModule loc (F.relax B)).subtype

/-- Definitional equation for `relaxObstructionMap loc F B`. -/
theorem relaxObstructionMap_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) :
    relaxObstructionMap loc F B =
      LinearMap.pi fun v ↦
        ((F.localCond v.1).mkQ.comp (loc v.1)).comp (selmerModule loc (F.relax B)).subtype :=
  rfl

/-- At each place `v : B`, `relaxObstructionMap loc F B x v` is the coset
`(F.localCond v.1).mkQ (loc v.1 x.1)`. -/
@[simp, grind =]
theorem relaxObstructionMap_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) (x : selmerModule loc (F.relax B)) (v : B) :
    relaxObstructionMap loc F B x v = (F.localCond v.1).mkQ (loc v.1 x.1) :=
  rfl

/-- Exactness of the relaxation obstruction map: the kernel of `relaxObstructionMap loc F B` inside
`selmerModule loc (F.relax B)` is the preimage of `selmerModule loc F`. -/
theorem ker_relaxObstructionMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) :
    LinearMap.ker (relaxObstructionMap loc F B) =
      (selmerModule loc F).comap (selmerModule loc (F.relax B)).subtype := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff, relaxObstructionMap_apply, Pi.zero_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Subtype.forall, Submodule.mem_comap,
    Submodule.coe_subtype, mem_selmerModule_iff]
  refine ⟨fun hB v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ B
  · exact hB v hv
  · exact mem_selmerModule_relax_iff.mp x.2 v hv

/-- Pushing forward `LinearMap.ker (relaxObstructionMap loc F B)` to `Hglob` recovers
`selmerModule loc F`. -/
theorem map_subtype_ker_relaxObstructionMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (B : Set V) :
    (LinearMap.ker (relaxObstructionMap loc F B)).map (selmerModule loc (F.relax B)).subtype =
      selmerModule loc F := by
  rw [ker_relaxObstructionMap]
  exact Submodule.map_comap_eq_self (by simpa using selmerModule_le_relax loc F B)

end Ring

section Witnesses

/-- Non-vacuity witness on `ℤ × ℤ` over `Bool`: there exist a Selmer structure `F` and a transverse
replacement `L` at `{true}` such that `Disjoint (F.localCond true) (L.localCond true)` holds and
`selmerModule loc (F.strictify {true})` is strictly contained in both `selmerModule loc F` and
`selmerModule loc (F.replace {true} L)`. -/
theorem exists_transverse_modification_strict_int :
    ∃ (loc : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ)
      (F L : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ)),
      Disjoint (F.localCond true) (L.localCond true) ∧
        selmerModule loc (F.strictify {true}) < selmerModule loc F ∧
        selmerModule loc (F.strictify {true}) < selmerModule loc (F.replace {true} L) := by
  let loc : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ := fun _ ↦ LinearMap.id
  let fstSub : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let sndSub : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := ⟨fun b ↦ if b then fstSub else ⊤⟩
  let L : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := ⟨fun _ ↦ sndSub⟩
  have hdisj : Disjoint (F.localCond true) (L.localCond true) := by
    rw [disjoint_iff]
    ext ⟨a, b⟩
    simp [F, L, fstSub, sndSub, and_comm]
  refine ⟨loc, F, L, hdisj, ?_, ?_⟩
  · refine lt_of_le_of_ne (selmerModule_strictify_le loc F {true}) ?_
    intro hEq
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ selmerModule loc F := by
      rw [mem_selmerModule_iff]
      intro b
      cases b <;> simp [F, loc, fstSub]
    rw [← hEq, mem_selmerModule_strictify_iff] at hmem
    have h0 := hmem.2 true rfl
    simp [loc] at h0
  · have hle : selmerModule loc (F.strictify {true}) ≤ selmerModule loc (F.replace {true} L) := by
      rw [← selmerModule_inf_replace_eq_strictify loc (fun v hv ↦ by subst hv; exact hdisj)]
      exact inf_le_right
    refine lt_of_le_of_ne hle ?_
    intro hEq
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ selmerModule loc (F.replace {true} L) := by
      rw [mem_selmerModule_iff]
      intro b
      cases b <;> simp [F, L, loc, sndSub]
    rw [← hEq, mem_selmerModule_strictify_iff] at hmem
    have h0 := hmem.2 true rfl
    simp [loc] at h0

/-- Non-vacuity witness on `ℤ` over `Bool`: there exist a localization family and a Selmer
structure `F` such that `selmerModule loc (F.strictify {true}) < selmerModule loc F` and
`selmerModule loc F < selmerModule loc (F.relax {true})`. -/
theorem exists_strict_relax_selmerModule_int :
    ∃ (loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ) (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      selmerModule loc (F.strictify {true}) < selmerModule loc F ∧
        selmerModule loc F < selmerModule loc (F.relax {true}) := by
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  let evenSub : Submodule ℤ ℤ := LinearMap.range ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ) := ⟨fun b ↦ if b then evenSub else ⊤⟩
  refine ⟨loc, F, ?_, ?_⟩
  · refine lt_of_le_of_ne (selmerModule_strictify_le loc F {true}) ?_
    intro hEq
    have hmem : (2 : ℤ) ∈ selmerModule loc F := by
      rw [mem_selmerModule_iff]
      intro b
      cases b
      · simp [F]
      · simp only [F, loc, LinearMap.id_apply, ↓reduceIte]
        exact ⟨1, by simp⟩
    rw [← hEq, mem_selmerModule_strictify_iff] at hmem
    have h2 : (2 : ℤ) = 0 := hmem.2 true rfl
    omega
  · refine lt_of_le_of_ne (selmerModule_le_relax loc F {true}) ?_
    intro hEq
    have hmem : (1 : ℤ) ∈ selmerModule loc (F.relax {true}) := by
      rw [mem_selmerModule_relax_iff]
      intro b hb
      cases b
      · simp [F]
      · exact absurd rfl hb
    rw [← hEq, mem_selmerModule_iff] at hmem
    have h1 := hmem true
    simp only [F, loc, LinearMap.id_apply, ↓reduceIte, evenSub, LinearMap.mem_range,
      LinearMap.smul_apply, smul_eq_mul] at h1
    rcases h1 with ⟨k, hk⟩
    omega

end Witnesses

end NumberTheory
