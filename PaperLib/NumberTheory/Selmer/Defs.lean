module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Mazur–Rubin Selmer Structures, Selmer Modules, and Extremal Specializations

This module defines abstract `R`-linear Selmer structures `LinearSelmerStructure R Hloc` indexed
by a type `V` of places, the associated global Selmer submodule `selmerModule loc F` and
Tate–Shafarevich submodule `tateShafarevichModule loc`, the local-quotient exactness map
`selmerQuotientMap loc F`, canonical/strict/`Σ`-strict Selmer structures, and covariant and
contravariant propagation along families of local `R`-linear maps.

## Main declarations

* `NumberTheory.LinearSelmerStructure`: family of local condition `R`-submodules
  `localCond v : Submodule R (Hloc v)` (with reverse-cone compatibility alias
  `NumberTheory.SelmerStructure`).
* `NumberTheory.selmerModule`, `NumberTheory.tateShafarevichModule`: global Selmer and
  Tate–Shafarevich `R`-submodules cut out by a family of localization maps
  `loc : ∀ v, Hglob →ₗ[R] Hloc v`.
* `NumberTheory.selmerQuotientMap`, `NumberTheory.selmerQuotientEquivRange`: product map to local
  quotients `∀ v, Hloc v ⧸ F.localCond v` and the induced `R`-linear equivalence on
  `Hglob ⧸ selmerModule loc F`.
* `NumberTheory.canonicalSelmerStructure`, `NumberTheory.strictSelmerStructure`,
  `NumberTheory.sigmaStrictSelmerStructure`: extremal and `Σ`-strict Selmer structures.
* `NumberTheory.LinearSelmerStructure.map`, `NumberTheory.LinearSelmerStructure.comap`:
  pushforward and pullback of Selmer structures along families of local `R`-linear maps.
-/

@[expose] public section

namespace NumberTheory

section Semiring

variable (R : Type*) {V : Type*} (Hloc : V → Type*) [Semiring R]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- An `R`-linear Mazur–Rubin Selmer structure on a family `Hloc` of local `R`-modules indexed by
`V`, assigning to each place `v : V` a local condition `R`-submodule `localCond v ≤ Hloc v`. -/
@[ext]
structure LinearSelmerStructure where
  /-- The local condition $R$-submodule $\mathcal{F}(v) \le H_{\mathrm{loc}}(v)$ at place $v$. -/
  localCond : ∀ v : V, Submodule R (Hloc v)

/-- Reverse-cone compatibility alias for `LinearSelmerStructure` retained for downstream callers;
new code should use `LinearSelmerStructure` to avoid shadowing
`TauCeti.ContCohomology.SelmerStructure`. -/
abbrev SelmerStructure := LinearSelmerStructure R Hloc

variable {R Hloc}

section GlobalModules

variable {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob]

/-- The global Selmer `R`-submodule `H¹_𝓕 ≤ Hglob` cut out by `loc` and `F`, consisting of classes
whose localization at every `v : V` lies in `F.localCond v`. -/
def selmerModule (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) :
    Submodule R Hglob :=
  ⨅ v : V, (F.localCond v).comap (loc v)

/-- Definitional equation expressing `selmerModule loc F` as the indexed infimum of local
pullbacks `(F.localCond v).comap (loc v)`. -/
theorem selmerModule_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) :
    selmerModule loc F = ⨅ v : V, (F.localCond v).comap (loc v) :=
  rfl

/-- A global class `x : Hglob` lies in `selmerModule loc F` if and only if `loc v x ∈ F.localCond v`
at every place `v : V`. -/
@[simp, grind =]
theorem mem_selmerModule_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F : LinearSelmerStructure R Hloc} {x : Hglob} :
    x ∈ selmerModule loc F ↔ ∀ v : V, loc v x ∈ F.localCond v := by
  simp [selmerModule]

/-- Monotonicity of `selmerModule` with respect to pointwise inclusion of local conditions. -/
theorem selmerModule_mono (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    {F₁ F₂ : LinearSelmerStructure R Hloc}
    (h : ∀ v : V, F₁.localCond v ≤ F₂.localCond v) :
    selmerModule loc F₁ ≤ selmerModule loc F₂ :=
  iInf_mono fun v ↦ Submodule.comap_mono (h v)

/-- The Tate–Shafarevich `R`-submodule `Ш ≤ Hglob` of globally defined classes vanishing at every
place under `loc`. -/
def tateShafarevichModule (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) : Submodule R Hglob :=
  ⨅ v : V, LinearMap.ker (loc v)

/-- Definitional equation expressing `tateShafarevichModule loc` as the indexed infimum of local
kernels `LinearMap.ker (loc v)`. -/
theorem tateShafarevichModule_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    tateShafarevichModule loc = ⨅ v : V, LinearMap.ker (loc v) :=
  rfl

/-- A global class `x : Hglob` lies in `tateShafarevichModule loc` if and only if `loc v x = 0` at
every place `v : V`. -/
@[simp, grind =]
theorem mem_tateShafarevichModule_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v} {x : Hglob} :
    x ∈ tateShafarevichModule loc ↔ ∀ v : V, loc v x = 0 := by
  simp [tateShafarevichModule]

/-- `tateShafarevichModule loc` is the kernel of the product localization map `LinearMap.pi loc`. -/
theorem tateShafarevichModule_eq_ker_pi (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    tateShafarevichModule loc = LinearMap.ker (LinearMap.pi loc) := by
  ext x
  simp [funext_iff]

/-- The Tate–Shafarevich submodule is contained in the Selmer submodule for every Selmer structure
`F`. -/
theorem tateShafarevichModule_le_selmerModule (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) :
    tateShafarevichModule loc ≤ selmerModule loc F :=
  iInf_mono fun _ ↦ Submodule.comap_mono bot_le

end GlobalModules

section ExtremalStructures

/-- The canonical relaxed Selmer structure with `localCond v = ⊤` at every place `v`. -/
def canonicalSelmerStructure : LinearSelmerStructure R Hloc where
  localCond _ := ⊤

/-- Definitional equation for `canonicalSelmerStructure`. -/
theorem canonicalSelmerStructure_def :
    (canonicalSelmerStructure : LinearSelmerStructure R Hloc) = ⟨fun _ ↦ ⊤⟩ :=
  rfl

/-- At every place `v`, the local condition of `canonicalSelmerStructure` is `⊤`. -/
@[simp, grind =]
theorem canonicalSelmerStructure_localCond (v : V) :
    (canonicalSelmerStructure : LinearSelmerStructure R Hloc).localCond v = ⊤ :=
  rfl

/-- The strict Selmer structure with `localCond v = ⊥` at every place `v`. -/
def strictSelmerStructure : LinearSelmerStructure R Hloc where
  localCond _ := ⊥

/-- Definitional equation for `strictSelmerStructure`. -/
theorem strictSelmerStructure_def :
    (strictSelmerStructure : LinearSelmerStructure R Hloc) = ⟨fun _ ↦ ⊥⟩ :=
  rfl

/-- At every place `v`, the local condition of `strictSelmerStructure` is `⊥`. -/
@[simp, grind =]
theorem strictSelmerStructure_localCond (v : V) :
    (strictSelmerStructure : LinearSelmerStructure R Hloc).localCond v = ⊥ :=
  rfl

/-- The `S`-strict Selmer structure imposing the strict condition `⊥` at places `v ∈ S` and the
relaxed condition `⊤` at places `v ∉ S`. -/
noncomputable def sigmaStrictSelmerStructure (S : Set V) : LinearSelmerStructure R Hloc where
  localCond v := by
    classical
    exact if v ∈ S then ⊥ else ⊤

/-- At a place `v ∈ S`, the local condition of `sigmaStrictSelmerStructure S` is `⊥`. -/
theorem sigmaStrictSelmerStructure_localCond_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    (sigmaStrictSelmerStructure S : LinearSelmerStructure R Hloc).localCond v = ⊥ := by
  classical
  simp [sigmaStrictSelmerStructure, hv]

/-- At a place `v ∉ S`, the local condition of `sigmaStrictSelmerStructure S` is `⊤`. -/
theorem sigmaStrictSelmerStructure_localCond_of_notMem {S : Set V} {v : V} (hv : v ∉ S) :
    (sigmaStrictSelmerStructure S : LinearSelmerStructure R Hloc).localCond v = ⊤ := by
  classical
  simp [sigmaStrictSelmerStructure, hv]

/-- A local class `y : Hloc v` belongs to `(sigmaStrictSelmerStructure S).localCond v` if and only
if `v ∈ S` implies `y = 0`. -/
@[simp, grind =]
theorem mem_sigmaStrictSelmerStructure_localCond_iff {S : Set V} {v : V} {y : Hloc v} :
    y ∈ (sigmaStrictSelmerStructure S : LinearSelmerStructure R Hloc).localCond v ↔
      (v ∈ S → y = 0) := by
  by_cases hv : v ∈ S
  · simp [sigmaStrictSelmerStructure_localCond_of_mem hv, hv]
  · simp [sigmaStrictSelmerStructure_localCond_of_notMem hv, hv]

/-- With no strict places, `sigmaStrictSelmerStructure ∅` equals `canonicalSelmerStructure`. -/
@[simp]
theorem sigmaStrictSelmerStructure_empty :
    (sigmaStrictSelmerStructure (∅ : Set V) : LinearSelmerStructure R Hloc) =
      canonicalSelmerStructure := by
  ext v y
  simp

/-- When every place is strict, `sigmaStrictSelmerStructure Set.univ` equals
`strictSelmerStructure`. -/
@[simp]
theorem sigmaStrictSelmerStructure_univ :
    (sigmaStrictSelmerStructure (Set.univ : Set V) : LinearSelmerStructure R Hloc) =
      strictSelmerStructure := by
  ext v y
  simp

section Specializations

variable {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob]

/-- The global Selmer module for `canonicalSelmerStructure` is the entire module `⊤`. -/
@[simp, grind =]
theorem selmerModule_canonicalSelmerStructure (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc canonicalSelmerStructure = ⊤ := by
  ext x
  simp

/-- The global Selmer module for `strictSelmerStructure` is `tateShafarevichModule loc`. -/
@[simp, grind =]
theorem selmerModule_strictSelmerStructure (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc strictSelmerStructure = tateShafarevichModule loc := by
  ext x
  simp

/-- For the empty set of strict places, the `S`-strict Selmer module is `⊤`. -/
@[grind =]
theorem selmerModule_sigmaStrictSelmerStructure_empty (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc (sigmaStrictSelmerStructure (∅ : Set V)) = ⊤ := by
  simp

/-- When all places are strict, the `S`-strict Selmer module equals `tateShafarevichModule loc`. -/
@[grind =]
theorem selmerModule_sigmaStrictSelmerStructure_univ (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc (sigmaStrictSelmerStructure (Set.univ : Set V)) =
      tateShafarevichModule loc := by
  simp

/-- Membership in the `S`-strict Selmer module is vanishing of `loc v x` at all `v ∈ S`. -/
theorem mem_selmerModule_sigmaStrictSelmerStructure_iff (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (S : Set V) {x : Hglob} :
    x ∈ selmerModule loc (sigmaStrictSelmerStructure S) ↔ ∀ v ∈ S, loc v x = 0 := by
  simp

end Specializations

end ExtremalStructures

section Propagation

variable {Hloc₁ Hloc₂ Hloc₃ : V → Type*}
  [∀ v, AddCommMonoid (Hloc₁ v)] [∀ v, Module R (Hloc₁ v)]
  [∀ v, AddCommMonoid (Hloc₂ v)] [∀ v, Module R (Hloc₂ v)]
  [∀ v, AddCommMonoid (Hloc₃ v)] [∀ v, Module R (Hloc₃ v)]

namespace LinearSelmerStructure

/-- Covariant propagation (pushforward) of a Selmer structure along a family of local `R`-linear
maps `f : ∀ v, Hloc₁ v →ₗ[R] Hloc₂ v`. -/
def map (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₁) :
    LinearSelmerStructure R Hloc₂ where
  localCond v := (F.localCond v).map (f v)

/-- Definitional equation for `LinearSelmerStructure.map`. -/
theorem map_def (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₁) :
    F.map f = ⟨fun v ↦ (F.localCond v).map (f v)⟩ :=
  rfl

/-- At each place `v`, the local condition of `F.map f` is `(F.localCond v).map (f v)`. -/
@[simp, grind =]
theorem map_localCond (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₁)
    (v : V) :
    (F.map f).localCond v = (F.localCond v).map (f v) :=
  rfl

/-- Pushing forward a Selmer structure along the family of identity linear maps leaves it
unchanged. -/
@[simp]
theorem map_id (F : LinearSelmerStructure R Hloc₁) :
    F.map (fun v ↦ LinearMap.id (R := R) (M := Hloc₁ v)) = F := by
  ext v y
  simp

/-- Covariant functoriality of `LinearSelmerStructure.map` under composition of local linear map
families. -/
theorem map_comp (g : ∀ v : V, Hloc₂ v →ₗ[R] Hloc₃ v) (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v)
    (F : LinearSelmerStructure R Hloc₁) :
    F.map (fun v ↦ (g v).comp (f v)) = (F.map f).map g := by
  ext v y
  simp [Submodule.map_comp]

/-- Contravariant propagation (pullback) of a Selmer structure along a family of local `R`-linear
maps `f : ∀ v, Hloc₁ v →ₗ[R] Hloc₂ v`. -/
def comap (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₂) :
    LinearSelmerStructure R Hloc₁ where
  localCond v := (F.localCond v).comap (f v)

/-- Definitional equation for `LinearSelmerStructure.comap`. -/
theorem comap_def (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₂) :
    F.comap f = ⟨fun v ↦ (F.localCond v).comap (f v)⟩ :=
  rfl

/-- At each place `v`, the local condition of `F.comap f` is `(F.localCond v).comap (f v)`. -/
@[simp, grind =]
theorem comap_localCond (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) (F : LinearSelmerStructure R Hloc₂)
    (v : V) :
    (F.comap f).localCond v = (F.localCond v).comap (f v) :=
  rfl

/-- Pulling back a Selmer structure along the family of identity linear maps leaves it
unchanged. -/
@[simp]
theorem comap_id (F : LinearSelmerStructure R Hloc₁) :
    F.comap (fun v ↦ LinearMap.id (R := R) (M := Hloc₁ v)) = F := by
  ext v y
  simp

/-- Contravariant functoriality of `LinearSelmerStructure.comap` under composition of local linear
map families. -/
theorem comap_comp (g : ∀ v : V, Hloc₂ v →ₗ[R] Hloc₃ v) (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v)
    (F : LinearSelmerStructure R Hloc₃) :
    F.comap (fun v ↦ (g v).comp (f v)) = (F.comap g).comap f := by
  ext v y
  simp [Submodule.comap_comp]

end LinearSelmerStructure

/-- Pulling back `F` along `f` identifies `selmerModule loc (F.comap f)` with the Selmer module for
the composite localization family `v ↦ (f v).comp (loc v)`. -/
@[simp, grind =]
theorem selmerModule_comap {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob]
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc₁ v) (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v)
    (F : LinearSelmerStructure R Hloc₂) :
    selmerModule loc (F.comap f) = selmerModule (fun v ↦ (f v).comp (loc v)) F := by
  ext x
  simp

end Propagation

end Semiring

section Ring

variable {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
  [AddCommGroup Hglob] [Module R Hglob]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- The global-to-local-quotient `R`-linear map `Hglob →ₗ[R] ∀ v, Hloc v ⧸ F.localCond v` whose
kernel is `selmerModule loc F`. -/
def selmerQuotientMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) :
    Hglob →ₗ[R] ∀ v : V, Hloc v ⧸ F.localCond v :=
  LinearMap.pi fun v ↦ (F.localCond v).mkQ.comp (loc v)

/-- Definitional equation for `selmerQuotientMap loc F`. -/
theorem selmerQuotientMap_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) :
    selmerQuotientMap loc F = LinearMap.pi fun v ↦ (F.localCond v).mkQ.comp (loc v) :=
  rfl

/-- At each place `v`, `selmerQuotientMap loc F x v` is the coset `(F.localCond v).mkQ (loc v x)`.
-/
@[simp, grind =]
theorem selmerQuotientMap_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (x : Hglob) (v : V) :
    selmerQuotientMap loc F x v = (F.localCond v).mkQ (loc v x) :=
  rfl

/-- Exactness characterization: `selmerModule loc F` is the kernel of `selmerQuotientMap loc F`. -/
theorem selmerModule_eq_ker_selmerQuotientMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) :
    selmerModule loc F = LinearMap.ker (selmerQuotientMap loc F) := by
  ext x
  simp [funext_iff]

/-- Canonical `R`-linear equivalence between `Hglob ⧸ selmerModule loc F` and the image of
`selmerQuotientMap loc F` inside `∀ v, Hloc v ⧸ F.localCond v`. -/
noncomputable def selmerQuotientEquivRange (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) :
    (Hglob ⧸ selmerModule loc F) ≃ₗ[R] LinearMap.range (selmerQuotientMap loc F) :=
  (Submodule.quotEquivOfEq _ _ (selmerModule_eq_ker_selmerQuotientMap loc F)).trans
    (selmerQuotientMap loc F).quotKerEquivRange

/-- Definitional equation for `selmerQuotientEquivRange loc F`. -/
theorem selmerQuotientEquivRange_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) :
    selmerQuotientEquivRange loc F =
      (Submodule.quotEquivOfEq _ _ (selmerModule_eq_ker_selmerQuotientMap loc F)).trans
        (selmerQuotientMap loc F).quotKerEquivRange :=
  rfl

/-- On a quotient class `Submodule.Quotient.mk x`, `selmerQuotientEquivRange loc F` evaluates to
`selmerQuotientMap loc F x`. -/
@[simp]
theorem selmerQuotientEquivRange_apply_mk (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (x : Hglob) :
    (selmerQuotientEquivRange loc F (Submodule.Quotient.mk x) :
      ∀ v : V, Hloc v ⧸ F.localCond v) = selmerQuotientMap loc F x :=
  rfl

/-- The inverse of `selmerQuotientEquivRange loc F` sends the image of `x` back to the quotient
class `Submodule.Quotient.mk x`. -/
@[simp]
theorem selmerQuotientEquivRange_symm_apply_image (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (x : Hglob)
    (hx : selmerQuotientMap loc F x ∈ LinearMap.range (selmerQuotientMap loc F)) :
    (selmerQuotientEquivRange loc F).symm ⟨selmerQuotientMap loc F x, hx⟩ =
      Submodule.Quotient.mk x :=
  (selmerQuotientEquivRange loc F).symm_apply_apply (Submodule.Quotient.mk x)

end Ring

section Witnesses

/-- Non-vacuity witness on `ℤ` over `Bool`: there exist a localization family and a Selmer
structure whose Selmer module lies strictly between `tateShafarevichModule` and `⊤`. -/
theorem exists_nontrivial_selmerModule_int :
    ∃ (loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ) (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ)),
      tateShafarevichModule loc < selmerModule loc F ∧ selmerModule loc F < ⊤ := by
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] ℤ := fun _ ↦ LinearMap.id
  let evenSubmodule : Submodule ℤ ℤ := LinearMap.range ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ) :=
    ⟨fun b ↦ if b then evenSubmodule else ⊤⟩
  refine ⟨loc, F, ?_, ?_⟩
  · refine lt_of_le_of_ne (tateShafarevichModule_le_selmerModule loc F) ?_
    intro hEq
    have hmem : (2 : ℤ) ∈ selmerModule loc F := by
      rw [mem_selmerModule_iff]
      intro b
      cases b
      · simp [F]
      · simp only [F, loc, LinearMap.id_apply, ↓reduceIte]
        exact ⟨1, by simp⟩
    rw [← hEq, mem_tateShafarevichModule_iff] at hmem
    have h2 : (2 : ℤ) = 0 := hmem true
    omega
  · refine lt_top_iff_ne_top.2 ?_
    intro hTop
    have hmem : (1 : ℤ) ∈ selmerModule loc F := by simp [hTop]
    rw [mem_selmerModule_iff] at hmem
    have h1 := hmem true
    simp only [F, loc, LinearMap.id_apply, ↓reduceIte, evenSubmodule, LinearMap.mem_range,
      LinearMap.smul_apply, smul_eq_mul] at h1
    rcases h1 with ⟨k, hk⟩
    omega

end Witnesses

end NumberTheory
