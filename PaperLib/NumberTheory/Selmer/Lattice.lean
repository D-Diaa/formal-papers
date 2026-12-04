module

public import PaperLib.NumberTheory.Selmer.Defs

/-!
# Complete Lattice of Selmer Structures and Relative Comparison Exact Sequences

This module equips Mazur–Rubin Selmer structures `LinearSelmerStructure R Hloc` with their
pointwise complete lattice structure, establishes the order isomorphism with
`∀ v : V, Submodule R (Hloc v)` and the Galois connection between `map` and `comap`, proves
monotonicity, meet/infimum preservation, join superadditivity, and `S`-strict De Morgan laws
for global Selmer modules `selmerModule loc F`, constructs relative localization maps and
comparison exact sequences comparing `selmerModule loc F₁` and `selmerModule loc F₂` both globally
across `V` and restricted to subsets `Δ : Set V` containing the disagreement locus, and exhibits an
explicit counterexample to join additivity of global Selmer modules on `ℤ × ℤ` over `Bool`.

## Main declarations

* `NumberTheory.LinearSelmerStructure.instCompleteLattice`: pointwise `CompleteLattice` structure
  on `LinearSelmerStructure R Hloc`, with `⊥ = strictSelmerStructure` and
  `⊤ = canonicalSelmerStructure`.
* `NumberTheory.LinearSelmerStructure.orderIsoPi`: order isomorphism
  `LinearSelmerStructure R Hloc ≃o ∀ v : V, Submodule R (Hloc v)`.
* `NumberTheory.LinearSelmerStructure.gc_map_comap`,
  `NumberTheory.LinearSelmerStructure.map_le_iff_le_comap`: Galois connection between covariant
  pushforward `LinearSelmerStructure.map` and contravariant pullback `LinearSelmerStructure.comap`.
* `NumberTheory.selmerModule_mono_of_le`, `NumberTheory.selmerModule_inf`,
  `NumberTheory.selmerModule_iInf`, `NumberTheory.selmerModule_sInf`,
  `NumberTheory.selmerModule_sup_ge`: monotonicity, meet and arbitrary infimum preservation, and
  join superadditivity of `selmerModule loc`.
* `NumberTheory.sigmaStrictSelmerStructure_anti`, `NumberTheory.sigmaStrictSelmerStructure_union`,
  `NumberTheory.sigmaStrictSelmerStructure_inter`: antitonicity and De Morgan laws for
  `sigmaStrictSelmerStructure`.
* `NumberTheory.relativeSelmerQuotientMap`, `NumberTheory.ker_relativeSelmerQuotientMap`,
  `NumberTheory.range_inclusion_eq_ker_relativeSelmerQuotientMap`,
  `NumberTheory.relativeSelmerQuotientEquivRange`: relative localization `R`-linear map on
  `selmerModule loc F₂`, its kernel `(selmerModule loc F₁).comap (selmerModule loc F₂).subtype`,
  exactness with `Submodule.inclusion`, and the induced `R`-linear equivalence onto its image.
* `NumberTheory.relativeSelmerQuotientMapOn`, `NumberTheory.relativeSelmerQuotientMapOn_apply_eq`,
  `NumberTheory.relativeSelmerComparisonMapOn`,
  `NumberTheory.relativeSelmerComparisonMapOn_injective`,
  `NumberTheory.relativeSelmerComparisonEquivRangeOn`: restricted relative localization map on
  `Δ : Set V`, its pointwise agreement with `relativeSelmerQuotientMap`, the induced comparison
  `R`-linear map, its injectivity when `F₁` and `F₂` agree outside `Δ`, and the resulting
  `R`-linear equivalence onto the restricted image.
* `NumberTheory.exists_selmerModule_sup_strict_gt`: concrete witness on `ℤ × ℤ` over `Bool` where
  `selmerModule loc F₁ ⊔ selmerModule loc F₂ < selmerModule loc (F₁ ⊔ F₂)`.
-/

@[expose] public section

namespace NumberTheory

section Semiring

variable {R V : Type*} {Hloc : V → Type*} [Semiring R]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

namespace LinearSelmerStructure

/-- Pointwise complete lattice structure on Mazur–Rubin Selmer structures
`LinearSelmerStructure R Hloc`, ordered by `F₁ ≤ F₂ ↔ ∀ v, F₁.localCond v ≤ F₂.localCond v`, with
bottom `strictSelmerStructure` and top `canonicalSelmerStructure`. -/
instance instCompleteLattice : CompleteLattice (LinearSelmerStructure R Hloc) where
  le F₁ F₂ := ∀ v, F₁.localCond v ≤ F₂.localCond v
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ v := (h₁₂ v).trans (h₂₃ v)
  le_antisymm _ _ h₁₂ h₂₁ := LinearSelmerStructure.ext (funext fun v ↦ (h₁₂ v).antisymm (h₂₁ v))
  sup F₁ F₂ := ⟨fun v ↦ F₁.localCond v ⊔ F₂.localCond v⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ v := sup_le (h₁ v) (h₂ v)
  inf F₁ F₂ := ⟨fun v ↦ F₁.localCond v ⊓ F₂.localCond v⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ v := le_inf (h₁ v) (h₂ v)
  sSup S := ⟨fun v ↦ ⨆ F ∈ S, F.localCond v⟩
  isLUB_sSup S :=
    ⟨fun F hF v ↦
        le_iSup₂ (f := fun (G : LinearSelmerStructure R Hloc) (_ : G ∈ S) ↦ G.localCond v) F hF,
      fun _ hB v ↦ iSup₂_le fun F hF ↦ hB hF v⟩
  sInf S := ⟨fun v ↦ ⨅ F ∈ S, F.localCond v⟩
  isGLB_sInf S :=
    ⟨fun F hF v ↦
        iInf₂_le (f := fun (G : LinearSelmerStructure R Hloc) (_ : G ∈ S) ↦ G.localCond v) F hF,
      fun _ hB v ↦ le_iInf₂ fun F hF ↦ hB hF v⟩
  top := canonicalSelmerStructure
  le_top _ _ := le_top
  bot := strictSelmerStructure
  bot_le _ _ := bot_le

/-- Definitional characterization of the lattice order on `LinearSelmerStructure R Hloc`. -/
theorem le_def (F₁ F₂ : LinearSelmerStructure R Hloc) :
    F₁ ≤ F₂ ↔ ∀ v, F₁.localCond v ≤ F₂.localCond v :=
  Iff.rfl

/-- `F₁ ≤ F₂` holds in `LinearSelmerStructure R Hloc` if and only if
`F₁.localCond v ≤ F₂.localCond v` for every place `v : V`. -/
@[simp, grind =]
theorem le_iff {F₁ F₂ : LinearSelmerStructure R Hloc} :
    F₁ ≤ F₂ ↔ ∀ v, F₁.localCond v ≤ F₂.localCond v :=
  Iff.rfl

/-- Binary meets of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem inf_localCond (F₁ F₂ : LinearSelmerStructure R Hloc) (v : V) :
    (F₁ ⊓ F₂).localCond v = F₁.localCond v ⊓ F₂.localCond v :=
  rfl

/-- Binary joins of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem sup_localCond (F₁ F₂ : LinearSelmerStructure R Hloc) (v : V) :
    (F₁ ⊔ F₂).localCond v = F₁.localCond v ⊔ F₂.localCond v :=
  rfl

/-- Infima of sets of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem sInf_localCond (S : Set (LinearSelmerStructure R Hloc)) (v : V) :
    (sInf S).localCond v = ⨅ F ∈ S, F.localCond v :=
  rfl

/-- Suprema of sets of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem sSup_localCond (S : Set (LinearSelmerStructure R Hloc)) (v : V) :
    (sSup S).localCond v = ⨆ F ∈ S, F.localCond v :=
  rfl

/-- Indexed infima of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem iInf_localCond {ι : Sort*} (F : ι → LinearSelmerStructure R Hloc) (v : V) :
    (⨅ i, F i).localCond v = ⨅ i, (F i).localCond v := by
  rw [iInf, sInf_localCond, iInf_range]

/-- Indexed suprema of Selmer structures are computed pointwise on local conditions. -/
@[simp, grind =]
theorem iSup_localCond {ι : Sort*} (F : ι → LinearSelmerStructure R Hloc) (v : V) :
    (⨆ i, F i).localCond v = ⨆ i, (F i).localCond v := by
  rw [iSup, sSup_localCond, iSup_range]

/-- The bottom element of `LinearSelmerStructure R Hloc` is `strictSelmerStructure`. -/
theorem bot_eq_strictSelmerStructure :
    (⊥ : LinearSelmerStructure R Hloc) = strictSelmerStructure :=
  rfl

/-- At every place `v`, the local condition of the bottom Selmer structure `⊥` is `⊥`. -/
@[simp, grind =]
theorem bot_localCond (v : V) :
    (⊥ : LinearSelmerStructure R Hloc).localCond v = ⊥ :=
  strictSelmerStructure_localCond v

/-- The top element of `LinearSelmerStructure R Hloc` is `canonicalSelmerStructure`. -/
theorem top_eq_canonicalSelmerStructure :
    (⊤ : LinearSelmerStructure R Hloc) = canonicalSelmerStructure :=
  rfl

/-- At every place `v`, the local condition of the top Selmer structure `⊤` is `⊤`. -/
@[simp, grind =]
theorem top_localCond (v : V) :
    (⊤ : LinearSelmerStructure R Hloc).localCond v = ⊤ :=
  canonicalSelmerStructure_localCond v

/-- Order isomorphism identifying `LinearSelmerStructure R Hloc` with the dependent product lattice
`∀ v : V, Submodule R (Hloc v)` via `localCond`. -/
def orderIsoPi : LinearSelmerStructure R Hloc ≃o ∀ v : V, Submodule R (Hloc v) where
  toFun := localCond
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional equation for `orderIsoPi`. -/
theorem orderIsoPi_def :
    (orderIsoPi : LinearSelmerStructure R Hloc ≃o ∀ v : V, Submodule R (Hloc v)) =
      ⟨⟨localCond, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :=
  rfl

/-- Applying `orderIsoPi` to a Selmer structure `F` returns its local condition family
`F.localCond`. -/
@[simp, grind =]
theorem orderIsoPi_apply (F : LinearSelmerStructure R Hloc) :
    orderIsoPi F = F.localCond :=
  rfl

/-- At every place `v`, the local condition of `orderIsoPi.symm f` is `f v`. -/
@[simp, grind =]
theorem orderIsoPi_symm_apply (f : ∀ v : V, Submodule R (Hloc v)) (v : V) :
    (orderIsoPi.symm f).localCond v = f v :=
  rfl

section Propagation

variable {Hloc₁ Hloc₂ : V → Type*}
  [∀ v, AddCommMonoid (Hloc₁ v)] [∀ v, Module R (Hloc₁ v)]
  [∀ v, AddCommMonoid (Hloc₂ v)] [∀ v, Module R (Hloc₂ v)]

/-- Covariant pushforward `map f` and contravariant pullback `comap f` form a Galois connection on
`LinearSelmerStructure`, lifted pointwise from `Submodule.gc_map_comap`. -/
theorem gc_map_comap (f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v) :
    GaloisConnection (map f) (comap f) :=
  fun F₁ F₂ ↦ forall_congr' fun v ↦ Submodule.gc_map_comap (f v) (F₁.localCond v) (F₂.localCond v)

/-- Pushforward `F₁.map f` refines `F₂` if and only if `F₁` refines the pullback `F₂.comap f`. -/
theorem map_le_iff_le_comap {f : ∀ v : V, Hloc₁ v →ₗ[R] Hloc₂ v}
    {F₁ : LinearSelmerStructure R Hloc₁} {F₂ : LinearSelmerStructure R Hloc₂} :
    F₁.map f ≤ F₂ ↔ F₁ ≤ F₂.comap f :=
  gc_map_comap f F₁ F₂

end Propagation

end LinearSelmerStructure

section SigmaStrict

/-- Enlarging the set of strict places refines `sigmaStrictSelmerStructure`. -/
theorem sigmaStrictSelmerStructure_anti {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    (sigmaStrictSelmerStructure S₂ : LinearSelmerStructure R Hloc) ≤
      sigmaStrictSelmerStructure S₁ := by
  intro v
  by_cases hv₁ : v ∈ S₁
  · rw [sigmaStrictSelmerStructure_localCond_of_mem (h hv₁),
      sigmaStrictSelmerStructure_localCond_of_mem hv₁]
  · rw [sigmaStrictSelmerStructure_localCond_of_notMem hv₁]
    exact le_top

/-- `sigmaStrictSelmerStructure` is antitone with respect to inclusion of place sets. -/
theorem antitone_sigmaStrictSelmerStructure :
    Antitone (sigmaStrictSelmerStructure (R := R) (Hloc := Hloc)) :=
  fun _ _ h ↦ sigmaStrictSelmerStructure_anti h

/-- De Morgan law sending a union of strict-place sets to the meet of `S`-strict Selmer
structures. -/
@[simp, grind =]
theorem sigmaStrictSelmerStructure_union (S₁ S₂ : Set V) :
    (sigmaStrictSelmerStructure (S₁ ∪ S₂) : LinearSelmerStructure R Hloc) =
      sigmaStrictSelmerStructure S₁ ⊓ sigmaStrictSelmerStructure S₂ := by
  ext v y
  by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂ <;> simp [hv₁, hv₂]

/-- De Morgan law sending an intersection of strict-place sets to the join of `S`-strict Selmer
structures. -/
@[simp, grind =]
theorem sigmaStrictSelmerStructure_inter (S₁ S₂ : Set V) :
    (sigmaStrictSelmerStructure (S₁ ∩ S₂) : LinearSelmerStructure R Hloc) =
      sigmaStrictSelmerStructure S₁ ⊔ sigmaStrictSelmerStructure S₂ := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂ <;>
    simp [sigmaStrictSelmerStructure_localCond_of_mem,
      sigmaStrictSelmerStructure_localCond_of_notMem, hv₁, hv₂]

end SigmaStrict

section GlobalLattice

variable {Hglob : Type*} [AddCommMonoid Hglob] [Module R Hglob]

/-- Monotonicity of `selmerModule loc` with respect to the lattice order on
`LinearSelmerStructure R Hloc`. -/
theorem selmerModule_mono_of_le {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F₁ F₂ : LinearSelmerStructure R Hloc} (h : F₁ ≤ F₂) :
    selmerModule loc F₁ ≤ selmerModule loc F₂ :=
  selmerModule_mono loc h

/-- For fixed `loc`, `selmerModule loc` is monotone from `LinearSelmerStructure R Hloc` to
`Submodule R Hglob`. -/
theorem monotone_selmerModule (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    Monotone (selmerModule loc) :=
  fun _ _ h ↦ selmerModule_mono_of_le h

/-- Global Selmer modules preserve binary meets of Selmer structures. -/
@[simp, grind =]
theorem selmerModule_inf (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    selmerModule loc (F₁ ⊓ F₂) = selmerModule loc F₁ ⊓ selmerModule loc F₂ := by
  ext x
  simp [forall_and]

/-- Global Selmer modules preserve arbitrary indexed infima of Selmer structures. -/
@[simp]
theorem selmerModule_iInf {ι : Sort*} (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : ι → LinearSelmerStructure R Hloc) :
    selmerModule loc (⨅ i, F i) = ⨅ i, selmerModule loc (F i) := by
  ext x
  simp only [mem_selmerModule_iff, LinearSelmerStructure.iInf_localCond, Submodule.mem_iInf]
  exact forall_comm

/-- Global Selmer modules preserve infima of arbitrary sets of Selmer structures. -/
@[simp]
theorem selmerModule_sInf (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (S : Set (LinearSelmerStructure R Hloc)) :
    selmerModule loc (sInf S) = ⨅ F ∈ S, selmerModule loc F := by
  ext x
  simp only [mem_selmerModule_iff, LinearSelmerStructure.sInf_localCond, Submodule.mem_iInf]
  exact ⟨fun h F hF v ↦ h v F hF, fun h v F hF ↦ h F hF v⟩

/-- At the top Selmer structure `⊤`, the global Selmer module is `⊤`. -/
@[simp]
theorem selmerModule_top (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc ⊤ = ⊤ := by
  rw [LinearSelmerStructure.top_eq_canonicalSelmerStructure, selmerModule_canonicalSelmerStructure]

/-- At the bottom Selmer structure `⊥`, the global Selmer module is `tateShafarevichModule loc`. -/
@[simp]
theorem selmerModule_bot (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) :
    selmerModule loc ⊥ = tateShafarevichModule loc := by
  rw [LinearSelmerStructure.bot_eq_strictSelmerStructure, selmerModule_strictSelmerStructure]

/-- Superadditivity of `selmerModule loc` on binary joins: the submodule sum of two Selmer modules
is contained in the Selmer module of the join structure. -/
theorem selmerModule_sup_ge (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    selmerModule loc F₁ ⊔ selmerModule loc F₂ ≤ selmerModule loc (F₁ ⊔ F₂) :=
  sup_le (selmerModule_mono_of_le le_sup_left) (selmerModule_mono_of_le le_sup_right)

/-- Enlarging the set of strict places shrinks the `S`-strict global Selmer module. -/
theorem selmerModule_sigmaStrictSelmerStructure_anti (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    selmerModule loc (sigmaStrictSelmerStructure S₂) ≤
      selmerModule loc (sigmaStrictSelmerStructure S₁) :=
  selmerModule_mono_of_le (sigmaStrictSelmerStructure_anti h)

end GlobalLattice

end Semiring

section Ring

variable {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
  [AddCommGroup Hglob] [Module R Hglob]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- The relative localization `R`-linear map on `selmerModule loc F₂`, sending `x` at each place
`v : V` to the coset of `loc v x.1 ∈ F₂.localCond v` modulo
`(F₁.localCond v).comap (F₂.localCond v).subtype`. When `F₁ ≤ F₂`, the target factor at `v` is the
relative local quotient `F₂(v) / F₁(v)`. -/
def relativeSelmerQuotientMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    selmerModule loc F₂ →ₗ[R]
      ∀ v : V, F₂.localCond v ⧸ (F₁.localCond v).comap (F₂.localCond v).subtype :=
  LinearMap.pi fun v ↦
    ((F₁.localCond v).comap (F₂.localCond v).subtype).mkQ.comp
      (((loc v).comp (selmerModule loc F₂).subtype).codRestrict (F₂.localCond v)
        fun x ↦ mem_selmerModule_iff.mp x.2 v)

/-- Definitional equation for `relativeSelmerQuotientMap loc F₁ F₂`. -/
theorem relativeSelmerQuotientMap_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    relativeSelmerQuotientMap loc F₁ F₂ =
      LinearMap.pi fun v ↦
        ((F₁.localCond v).comap (F₂.localCond v).subtype).mkQ.comp
          (((loc v).comp (selmerModule loc F₂).subtype).codRestrict (F₂.localCond v)
            fun x ↦ mem_selmerModule_iff.mp x.2 v) :=
  rfl

/-- At each place `v`, `relativeSelmerQuotientMap loc F₁ F₂ x v` is the relative quotient class of
`loc v x.1 ∈ F₂.localCond v`. -/
@[simp, grind =]
theorem relativeSelmerQuotientMap_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (x : selmerModule loc F₂) (v : V) :
    relativeSelmerQuotientMap loc F₁ F₂ x v =
      Submodule.Quotient.mk ⟨loc v x.1, mem_selmerModule_iff.mp x.2 v⟩ :=
  rfl

/-- Exactness characterization of the relative localization map: the kernel of
`relativeSelmerQuotientMap loc F₁ F₂` on `selmerModule loc F₂` is the preimage of
`selmerModule loc F₁` along `(selmerModule loc F₂).subtype`. -/
theorem ker_relativeSelmerQuotientMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    LinearMap.ker (relativeSelmerQuotientMap loc F₁ F₂) =
      (selmerModule loc F₁).comap (selmerModule loc F₂).subtype := by
  ext x
  simp [funext_iff]

/-- Exactness of the comparison sequence
`0 → selmerModule loc F₁ → selmerModule loc F₂ → ∀ v, F₂(v) ⧸ F₁(v)` when `F₁ ≤ F₂`: the image of
`Submodule.inclusion (selmerModule_mono_of_le h)` equals the kernel of
`relativeSelmerQuotientMap loc F₁ F₂`. -/
theorem range_inclusion_eq_ker_relativeSelmerQuotientMap (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    {F₁ F₂ : LinearSelmerStructure R Hloc} (h : F₁ ≤ F₂) :
    LinearMap.range (Submodule.inclusion (selmerModule_mono_of_le h)) =
      LinearMap.ker (relativeSelmerQuotientMap loc F₁ F₂) := by
  rw [ker_relativeSelmerQuotientMap]
  ext ⟨x, hx₂⟩
  simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.ext_iff, Submodule.mem_comap,
    Submodule.subtype_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx₁ ↦ ⟨⟨x, hx₁⟩, rfl⟩⟩

/-- Canonical `R`-linear equivalence between the relative Selmer quotient
`selmerModule loc F₂ ⧸ (selmerModule loc F₁).comap (selmerModule loc F₂).subtype` and the image of
`relativeSelmerQuotientMap loc F₁ F₂`. -/
noncomputable def relativeSelmerQuotientEquivRange (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    (selmerModule loc F₂ ⧸ (selmerModule loc F₁).comap (selmerModule loc F₂).subtype) ≃ₗ[R]
      LinearMap.range (relativeSelmerQuotientMap loc F₁ F₂) :=
  (Submodule.quotEquivOfEq _ _ (ker_relativeSelmerQuotientMap loc F₁ F₂).symm).trans
    (relativeSelmerQuotientMap loc F₁ F₂).quotKerEquivRange

/-- Definitional equation for `relativeSelmerQuotientEquivRange loc F₁ F₂`. -/
theorem relativeSelmerQuotientEquivRange_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) :
    relativeSelmerQuotientEquivRange loc F₁ F₂ =
      (Submodule.quotEquivOfEq _ _ (ker_relativeSelmerQuotientMap loc F₁ F₂).symm).trans
        (relativeSelmerQuotientMap loc F₁ F₂).quotKerEquivRange :=
  rfl

/-- On a quotient class `Submodule.Quotient.mk x`, `relativeSelmerQuotientEquivRange loc F₁ F₂`
evaluates to `relativeSelmerQuotientMap loc F₁ F₂ x`. -/
@[simp]
theorem relativeSelmerQuotientEquivRange_apply_mk (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (x : selmerModule loc F₂) :
    (relativeSelmerQuotientEquivRange loc F₁ F₂ (Submodule.Quotient.mk x) :
      ∀ v : V, F₂.localCond v ⧸ (F₁.localCond v).comap (F₂.localCond v).subtype) =
        relativeSelmerQuotientMap loc F₁ F₂ x :=
  rfl

/-- The inverse of `relativeSelmerQuotientEquivRange loc F₁ F₂` sends the image of `x` back to the
quotient class `Submodule.Quotient.mk x`. -/
@[simp]
theorem relativeSelmerQuotientEquivRange_symm_apply_image (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (x : selmerModule loc F₂)
    (hx : relativeSelmerQuotientMap loc F₁ F₂ x ∈
      LinearMap.range (relativeSelmerQuotientMap loc F₁ F₂)) :
    (relativeSelmerQuotientEquivRange loc F₁ F₂).symm ⟨relativeSelmerQuotientMap loc F₁ F₂ x, hx⟩ =
      Submodule.Quotient.mk x :=
  (relativeSelmerQuotientEquivRange loc F₁ F₂).symm_apply_apply (Submodule.Quotient.mk x)

/-- The restricted relative localization `R`-linear map on `selmerModule loc F₂` along a subset
`Δ : Set V` of places, projecting only onto local quotients indexed by `v : Δ`. -/
def relativeSelmerQuotientMapOn (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    selmerModule loc F₂ →ₗ[R]
      ∀ v : Δ, F₂.localCond v.1 ⧸ (F₁.localCond v.1).comap (F₂.localCond v.1).subtype :=
  LinearMap.pi fun v ↦
    ((F₁.localCond v.1).comap (F₂.localCond v.1).subtype).mkQ.comp
      (((loc v.1).comp (selmerModule loc F₂).subtype).codRestrict (F₂.localCond v.1)
        fun x ↦ mem_selmerModule_iff.mp x.2 v.1)

/-- Definitional equation for `relativeSelmerQuotientMapOn loc F₁ F₂ Δ`. -/
theorem relativeSelmerQuotientMapOn_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    relativeSelmerQuotientMapOn loc F₁ F₂ Δ =
      LinearMap.pi fun v ↦
        ((F₁.localCond v.1).comap (F₂.localCond v.1).subtype).mkQ.comp
          (((loc v.1).comp (selmerModule loc F₂).subtype).codRestrict (F₂.localCond v.1)
            fun x ↦ mem_selmerModule_iff.mp x.2 v.1) :=
  rfl

/-- At each place `v : Δ`, `relativeSelmerQuotientMapOn loc F₁ F₂ Δ x v` is the relative quotient
class of `loc v.1 x.1 ∈ F₂.localCond v.1`. -/
@[simp, grind =]
theorem relativeSelmerQuotientMapOn_apply (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) (x : selmerModule loc F₂) (v : Δ) :
    relativeSelmerQuotientMapOn loc F₁ F₂ Δ x v =
      Submodule.Quotient.mk ⟨loc v.1 x.1, mem_selmerModule_iff.mp x.2 v.1⟩ :=
  rfl

/-- Pointwise bridge identifying the restricted relative localization map
`relativeSelmerQuotientMapOn` on `Δ : Set V` with the restriction of `relativeSelmerQuotientMap`. -/
theorem relativeSelmerQuotientMapOn_apply_eq (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) (x : selmerModule loc F₂) (v : Δ) :
    relativeSelmerQuotientMapOn loc F₁ F₂ Δ x v =
      relativeSelmerQuotientMap loc F₁ F₂ x v.1 :=
  rfl

/-- Classes in `selmerModule loc F₁` vanish under the restricted relative localization map on any
subset `Δ : Set V`. -/
theorem comap_selmerModule_le_ker_relativeSelmerQuotientMapOn
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    (selmerModule loc F₁).comap (selmerModule loc F₂).subtype ≤
      LinearMap.ker (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_selmerModule_iff] at hx
  rw [LinearMap.mem_ker]
  ext v
  simp [hx v.1]

/-- When `F₁` and `F₂` agree at every place outside `Δ`, the restricted relative localization map
`relativeSelmerQuotientMapOn loc F₁ F₂ Δ` has kernel
`(selmerModule loc F₁).comap (selmerModule loc F₂).subtype`. -/
theorem ker_relativeSelmerQuotientMapOn_of_eq_outside
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) :
    LinearMap.ker (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) =
      (selmerModule loc F₁).comap (selmerModule loc F₂).subtype := by
  refine le_antisymm ?_ (comap_selmerModule_le_ker_relativeSelmerQuotientMapOn loc F₁ F₂ Δ)
  intro x hx
  rw [LinearMap.mem_ker, funext_iff] at hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_selmerModule_iff]
  intro v
  by_cases hv : v ∈ Δ
  · have hxv := hx ⟨v, hv⟩
    simpa using hxv
  · rw [hΔ v hv]
    exact mem_selmerModule_iff.mp x.2 v

/-- Reformulation of `ker_relativeSelmerQuotientMapOn_of_eq_outside` when the disagreement locus
`{v | F₁.localCond v ≠ F₂.localCond v}` is contained in `Δ`. -/
theorem ker_relativeSelmerQuotientMapOn_of_disagreement_subset
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : {v : V | F₁.localCond v ≠ F₂.localCond v} ⊆ Δ) :
    LinearMap.ker (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) =
      (selmerModule loc F₁).comap (selmerModule loc F₂).subtype :=
  ker_relativeSelmerQuotientMapOn_of_eq_outside loc fun _ hv ↦
    by_contra fun hne ↦ hv (hΔ hne)

/-- Exactness of `0 → selmerModule loc F₁ → selmerModule loc F₂ → ∀ v : Δ, F₂(v) ⧸ F₁(v)` when
`F₁ ≤ F₂` and `F₁`, `F₂` agree outside `Δ`. -/
theorem range_inclusion_eq_ker_relativeSelmerQuotientMapOn_of_eq_outside
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} (h : F₁ ≤ F₂)
    {Δ : Set V} (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) :
    LinearMap.range (Submodule.inclusion (selmerModule_mono_of_le h)) =
      LinearMap.ker (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) := by
  rw [ker_relativeSelmerQuotientMapOn_of_eq_outside loc hΔ,
    ← ker_relativeSelmerQuotientMap loc F₁ F₂,
    range_inclusion_eq_ker_relativeSelmerQuotientMap loc h]

/-- Induced `R`-linear comparison homomorphism from the relative Selmer quotient
`selmerModule loc F₂ ⧸ (selmerModule loc F₁).comap (selmerModule loc F₂).subtype` to the product of
local quotients over `Δ : Set V`. -/
def relativeSelmerComparisonMapOn (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    (selmerModule loc F₂ ⧸ (selmerModule loc F₁).comap (selmerModule loc F₂).subtype) →ₗ[R]
      ∀ v : Δ, F₂.localCond v.1 ⧸ (F₁.localCond v.1).comap (F₂.localCond v.1).subtype :=
  Submodule.liftQ ((selmerModule loc F₁).comap (selmerModule loc F₂).subtype)
    (relativeSelmerQuotientMapOn loc F₁ F₂ Δ)
    (comap_selmerModule_le_ker_relativeSelmerQuotientMapOn loc F₁ F₂ Δ)

/-- Definitional equation for `relativeSelmerComparisonMapOn loc F₁ F₂ Δ`. -/
theorem relativeSelmerComparisonMapOn_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    relativeSelmerComparisonMapOn loc F₁ F₂ Δ =
      Submodule.liftQ ((selmerModule loc F₁).comap (selmerModule loc F₂).subtype)
        (relativeSelmerQuotientMapOn loc F₁ F₂ Δ)
        (comap_selmerModule_le_ker_relativeSelmerQuotientMapOn loc F₁ F₂ Δ) :=
  rfl

/-- On a quotient class `Submodule.Quotient.mk x`, `relativeSelmerComparisonMapOn loc F₁ F₂ Δ`
evaluates to `relativeSelmerQuotientMapOn loc F₁ F₂ Δ x`. -/
@[simp, grind =]
theorem relativeSelmerComparisonMapOn_apply_mk (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) (x : selmerModule loc F₂) :
    relativeSelmerComparisonMapOn loc F₁ F₂ Δ (Submodule.Quotient.mk x) =
      relativeSelmerQuotientMapOn loc F₁ F₂ Δ x :=
  rfl

/-- The image of `relativeSelmerComparisonMapOn loc F₁ F₂ Δ` coincides with the image of
`relativeSelmerQuotientMapOn loc F₁ F₂ Δ`. -/
@[simp]
theorem range_relativeSelmerComparisonMapOn (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F₁ F₂ : LinearSelmerStructure R Hloc) (Δ : Set V) :
    LinearMap.range (relativeSelmerComparisonMapOn loc F₁ F₂ Δ) =
      LinearMap.range (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) :=
  Submodule.range_liftQ _ _ _

/-- When `F₁` and `F₂` agree outside `Δ`, the induced comparison map
`relativeSelmerComparisonMapOn loc F₁ F₂ Δ` is injective. -/
theorem relativeSelmerComparisonMapOn_injective (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) :
    Function.Injective (relativeSelmerComparisonMapOn loc F₁ F₂ Δ) := by
  rw [← LinearMap.ker_eq_bot, relativeSelmerComparisonMapOn_def, Submodule.ker_liftQ,
    ker_relativeSelmerQuotientMapOn_of_eq_outside loc hΔ, Submodule.mkQ_map_self]

/-- Injectivity of `relativeSelmerComparisonMapOn loc F₁ F₂ Δ` when the disagreement locus is
contained in `Δ`. -/
theorem relativeSelmerComparisonMapOn_injective_of_disagreement_subset
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : {v : V | F₁.localCond v ≠ F₂.localCond v} ⊆ Δ) :
    Function.Injective (relativeSelmerComparisonMapOn loc F₁ F₂ Δ) :=
  relativeSelmerComparisonMapOn_injective loc fun _ hv ↦
    by_contra fun hne ↦ hv (hΔ hne)

/-- When `F₁` and `F₂` agree outside `Δ`, `relativeSelmerQuotientMapOn loc F₁ F₂ Δ` induces an
`R`-linear equivalence between the relative Selmer quotient and its image over `Δ`. -/
noncomputable def relativeSelmerComparisonEquivRangeOn
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) :
    (selmerModule loc F₂ ⧸ (selmerModule loc F₁).comap (selmerModule loc F₂).subtype) ≃ₗ[R]
      LinearMap.range (relativeSelmerQuotientMapOn loc F₁ F₂ Δ) :=
  (Submodule.quotEquivOfEq _ _
    (ker_relativeSelmerQuotientMapOn_of_eq_outside loc hΔ).symm).trans
      (relativeSelmerQuotientMapOn loc F₁ F₂ Δ).quotKerEquivRange

/-- Definitional equation for `relativeSelmerComparisonEquivRangeOn loc hΔ`. -/
theorem relativeSelmerComparisonEquivRangeOn_def
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) :
    relativeSelmerComparisonEquivRangeOn loc hΔ =
      (Submodule.quotEquivOfEq _ _
        (ker_relativeSelmerQuotientMapOn_of_eq_outside loc hΔ).symm).trans
          (relativeSelmerQuotientMapOn loc F₁ F₂ Δ).quotKerEquivRange :=
  rfl

/-- On a quotient class `Submodule.Quotient.mk x`, `relativeSelmerComparisonEquivRangeOn loc hΔ`
evaluates to `relativeSelmerQuotientMapOn loc F₁ F₂ Δ x`. -/
@[simp]
theorem relativeSelmerComparisonEquivRangeOn_apply_mk
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) (x : selmerModule loc F₂) :
    (relativeSelmerComparisonEquivRangeOn loc hΔ (Submodule.Quotient.mk x) :
      ∀ v : Δ, F₂.localCond v.1 ⧸ (F₁.localCond v.1).comap (F₂.localCond v.1).subtype) =
        relativeSelmerQuotientMapOn loc F₁ F₂ Δ x :=
  rfl

/-- The inverse of `relativeSelmerComparisonEquivRangeOn loc hΔ` sends the image of `x` back to the
quotient class `Submodule.Quotient.mk x`. -/
@[simp]
theorem relativeSelmerComparisonEquivRangeOn_symm_apply_image
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) {F₁ F₂ : LinearSelmerStructure R Hloc} {Δ : Set V}
    (hΔ : ∀ v, v ∉ Δ → F₁.localCond v = F₂.localCond v) (x : selmerModule loc F₂)
    (hx : relativeSelmerQuotientMapOn loc F₁ F₂ Δ x ∈
      LinearMap.range (relativeSelmerQuotientMapOn loc F₁ F₂ Δ)) :
    (relativeSelmerComparisonEquivRangeOn loc hΔ).symm
      ⟨relativeSelmerQuotientMapOn loc F₁ F₂ Δ x, hx⟩ = Submodule.Quotient.mk x :=
  (relativeSelmerComparisonEquivRangeOn loc hΔ).symm_apply_apply (Submodule.Quotient.mk x)

end Ring

section Witnesses

/-- Failure of join additivity for global Selmer modules: on `ℤ × ℤ` over `Bool` with diagonal
localization, there exist Selmer structures `F₁` and `F₂` whose individual Selmer modules vanish
while `selmerModule loc (F₁ ⊔ F₂) = ⊤`, so `selmerModule loc F₁ ⊔ selmerModule loc F₂` is strictly
smaller than `selmerModule loc (F₁ ⊔ F₂)`. -/
theorem exists_selmerModule_sup_strict_gt :
    ∃ (loc : Bool → ((ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)))
      (F₁ F₂ : LinearSelmerStructure ℤ (fun _ ↦ ℤ × ℤ)),
      selmerModule loc F₁ ⊔ selmerModule loc F₂ < selmerModule loc (F₁ ⊔ F₂) := by
  let loc : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun _ ↦ LinearMap.id
  let K₁ : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
  let K₂ : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let F₁ : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := ⟨fun b ↦ if b then K₁ else K₂⟩
  let F₂ : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := ⟨fun b ↦ if b then K₂ else K₁⟩
  refine ⟨loc, F₁, F₂, lt_of_le_of_ne (selmerModule_sup_ge loc F₁ F₂) ?_⟩
  have hF₁ : selmerModule loc F₁ = ⊥ := by
    ext ⟨a, b⟩
    simp only [mem_selmerModule_iff, loc, LinearMap.id_apply, Submodule.mem_bot, Prod.mk_eq_zero]
    exact ⟨fun h ↦ ⟨by simpa [F₁, K₁] using h true, by simpa [F₁, K₂] using h false⟩,
      by rintro ⟨rfl, rfl⟩ (_ | _) <;> simp [F₁, K₁, K₂]⟩
  have hF₂ : selmerModule loc F₂ = ⊥ := by
    ext ⟨a, b⟩
    simp only [mem_selmerModule_iff, loc, LinearMap.id_apply, Submodule.mem_bot, Prod.mk_eq_zero]
    exact ⟨fun h ↦ ⟨by simpa [F₂, K₁] using h false, by simpa [F₂, K₂] using h true⟩,
      by rintro ⟨rfl, rfl⟩ (_ | _) <;> simp [F₂, K₁, K₂]⟩
  intro hEq
  have hmem : ((1, 0) : ℤ × ℤ) ∈ selmerModule loc (F₁ ⊔ F₂) := by
    rw [mem_selmerModule_iff]
    intro v
    cases v
    · rw [LinearSelmerStructure.sup_localCond]
      exact Submodule.mem_sup_left (show ((1, 0) : ℤ × ℤ) ∈ K₂ by simp [K₂])
    · rw [LinearSelmerStructure.sup_localCond]
      exact Submodule.mem_sup_right (show ((1, 0) : ℤ × ℤ) ∈ K₂ by simp [K₂])
  rw [← hEq, hF₁, hF₂, bot_sup_eq, Submodule.mem_bot] at hmem
  have h1 : (1 : ℤ) = 0 := congrArg Prod.fst hmem
  omega

end Witnesses

end NumberTheory
