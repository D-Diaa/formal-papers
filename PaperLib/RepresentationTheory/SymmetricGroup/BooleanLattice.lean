module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Graded Boolean Lattice Representations, Up-Down Operators, and Hard Lefschetz

For a ground type `E` and degree `i : ℕ`, this module develops the graded permutation
representation of the symmetric group `Equiv.Perm E` on the free module
`PaperLib.Finset.SizedSubset E i →₀ R` spanned by the `i`-element subsets of `E`, together with its
equivariant up, down, normalized up, and iterated up intertwining operators when `E` is finite.

Over a commutative ring `R`, the up and down operators satisfy the $\mathfrak{sl}_2$ commutation
relation
$$D_{i+1} U_{i+1} - U_i D_i = (|E| - 2(i + 1)) \cdot \mathrm{id}$$
(with $D_0 U_0 = |E| \cdot \mathrm{id}$ at degree $0$) and its iterated form for $D \circ U^{m+1}$.
Over a field `F` of characteristic zero, iterating this commutation relation yields injectivity of
$U_i^m$ whenever $2i + m \le |E|$, the equivariant Hard Lefschetz isomorphism
$V_{E, i} \xrightarrow{\sim} V_{E, |E| - i}$ for $2i \le |E|$, and the sharp injectivity criterion
$2i < |E|$ for the single-step up and normalized up operators in degrees $i \le |E|$.

## Main declarations

* `PaperLib.Finset.SizedSubset`, `PaperLib.Finset.sizedSubsetEquivPowersetCard`,
  `PaperLib.Finset.card_sizedSubset`, `PaperLib.Finset.finrank_sizedSubset_finsupp`: subtype of
  `i`-element subsets of `E`, equivalence with `Finset.univ.powersetCard i`, binomial cardinality,
  and vector-space dimension.
* `PaperLib.Equiv.Perm.mapSizedSubset`, `PaperLib.Representation.booleanLevelRep`,
  `PaperLib.Representation.booleanLevelCast`: permutation action on `i`-subsets, induced
  `Equiv.Perm E`-representation on `SizedSubset E i →₀ R`, and equivariant degree-cast equivalence.
* `PaperLib.Representation.booleanUpMap`, `PaperLib.Representation.booleanDownMap`,
  `PaperLib.Representation.booleanNormUpMap`, `PaperLib.Representation.booleanUpIter`:
  `Equiv.Perm E`-equivariant up, down, normalized up, and iterated up operators on the graded
  Boolean lattice.
* `PaperLib.Representation.booleanDownMap_booleanUpMap_zero`,
  `PaperLib.Representation.booleanDownMap_booleanUpMap_sub`,
  `PaperLib.Representation.booleanDownMap_booleanUpIter_zero`,
  `PaperLib.Representation.booleanDownMap_booleanUpIter_sub`: single-step and iterated
  $\mathfrak{sl}_2$ commutator identities on the graded Boolean lattice.
* `PaperLib.Representation.booleanUpIter_injective`,
  `PaperLib.Representation.booleanUpIter_bijective`,
  `PaperLib.Representation.booleanUpIterEquiv`,
  `PaperLib.Representation.booleanHardLefschetzEquiv`: injectivity below the middle degree and Hard
  Lefschetz equivariant isomorphism over characteristic-zero fields.
* `PaperLib.Representation.booleanUpMap_injective`,
  `PaperLib.Representation.booleanNormUpMap_injective`,
  `PaperLib.Representation.not_injective_booleanUpMap`,
  `PaperLib.Representation.not_injective_booleanNormUpMap`,
  `PaperLib.Representation.booleanUpMap_injective_iff`,
  `PaperLib.Representation.booleanNormUpMap_injective_iff`,
  `PaperLib.Representation.finTwoKernelWitness`,
  `PaperLib.Representation.booleanNormUpMap_finTwoKernelWitness`: injectivity below half the
  cardinality, dimension-drop non-injectivity at and above half the cardinality, sharp `iff`
  characterizations, and explicit `Fin 2` kernel witness.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods **1** (1980), no. 2, 168–184.
  DOI:10.1137/0601021
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer-Verlag, New York, 2001.
  ISBN 978-0-387-95067-9
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  **129**, Springer-Verlag, New York, 2004.
  ISBN 0-387-97495-4
-/

public section

namespace PaperLib

/-! ### Graded Boolean lattice carrier and cardinality -/

namespace Finset

open _root_.Finset

/-- The subtype of finite subsets of `E` of cardinality `i`. -/
abbrev SizedSubset (E : Type*) (i : ℕ) : Type _ :=
  {S : _root_.Finset E // #S = i}

namespace SizedSubset

section Basic

variable {E : Type*}

/-- Reindexing equivalence between `SizedSubset E i` and `SizedSubset E j` along `h : i = j`. -/
def castEquiv {i j : ℕ} (h : i = j) : SizedSubset E i ≃ SizedSubset E j where
  toFun S := ⟨S.1, h ▸ S.2⟩
  invFun S := ⟨S.1, h.symm ▸ S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coe_castEquiv {i j : ℕ} (h : i = j) (S : SizedSubset E i) :
    (castEquiv h S).1 = S.1 := (rfl)

@[simp, grind =] theorem castEquiv_refl (i : ℕ) :
    castEquiv (E := E) (rfl : i = i) = _root_.Equiv.refl (SizedSubset E i) := (rfl)

@[simp, grind =] theorem castEquiv_symm {i j : ℕ} (h : i = j) :
    (castEquiv (E := E) h).symm = castEquiv h.symm := (rfl)

@[simp, grind =] theorem castEquiv_trans {i j k : ℕ} (h₁ : i = j) (h₂ : j = k) :
    (castEquiv (E := E) h₁).trans (castEquiv h₂) = castEquiv (h₁.trans h₂) := (rfl)

@[simp, grind =] theorem castEquiv_apply_castEquiv {i j k : ℕ} (h₁ : i = j) (h₂ : j = k)
    (S : SizedSubset E i) : castEquiv h₂ (castEquiv h₁ S) = castEquiv (h₁.trans h₂) S := (rfl)

/-- Between equal-cardinality subsets, inclusion is equality. -/
theorem subset_iff_eq {i : ℕ} (S S' : SizedSubset E i) : S.1 ⊆ S'.1 ↔ S = S' := by
  refine ⟨fun h ↦ Subtype.ext (eq_of_subset_of_card_le h ?_), fun h ↦ h ▸ Subset.rfl⟩
  rw [S.2, S'.2]

/-- Between `i`-subsets and `(i + 1)`-subsets, strict inclusion is equivalent to inclusion. -/
@[simp, grind =] theorem ssubset_iff_subset {i : ℕ} (S : SizedSubset E i)
    (T : SizedSubset E (i + 1)) : S.1 ⊂ T.1 ↔ S.1 ⊆ T.1 := by
  refine ⟨subset_of_ssubset, fun h ↦ _root_.Finset.ssubset_iff_subset_ne.mpr ⟨h, fun hEq ↦ ?_⟩⟩
  have hcard : #S.1 = #T.1 := congrArg _root_.Finset.card hEq
  omega

/-- Between `i`-subsets and `(i + 1)`-subsets over a type with decidable equality, `S ⊆ T` holds if
and only if `T` is obtained by inserting a single element outside `S`. -/
theorem subset_iff_exists_insert [DecidableEq E] {i : ℕ} (S : SizedSubset E i)
    (T : SizedSubset E (i + 1)) :
    S.1 ⊆ T.1 ↔ ∃ a ∉ S.1, T.1 = insert a S.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨a, _, hT⟩ ↦ hT ▸ subset_insert a S.1⟩
  have hdiff : #(T.1 \ S.1) = 1 := by rw [card_sdiff_of_subset h, T.2, S.2]; omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hdiff
  have ha_mem : a ∈ T.1 \ S.1 := ha ▸ mem_singleton_self a
  exact ⟨a, (mem_sdiff.mp ha_mem).2, by
    rw [← union_sdiff_of_subset h, ha, union_comm, singleton_union]⟩

/-- Every `i`-subset of a finite type `E` satisfies `i ≤ Fintype.card E`. -/
theorem le_card [Fintype E] {i : ℕ} (S : SizedSubset E i) : i ≤ Fintype.card E :=
  S.2 ▸ S.1.card_le_univ

end Basic

end SizedSubset

section Fintype

variable (E : Type*) [Fintype E]

/-- Canonical equivalence between `SizedSubset E i` and the subtype of `Finset.univ.powersetCard i`.
-/
def sizedSubsetEquivPowersetCard (i : ℕ) :
    SizedSubset E i ≃
      {S : _root_.Finset E // S ∈ (_root_.Finset.univ : _root_.Finset E).powersetCard i} where
  toFun S := ⟨S.1, mem_powersetCard_univ.mpr S.2⟩
  invFun S := ⟨S.1, mem_powersetCard_univ.mp S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coe_sizedSubsetEquivPowersetCard_apply (i : ℕ) (S : SizedSubset E i) :
    ((sizedSubsetEquivPowersetCard E i S :
      {S // S ∈ (_root_.Finset.univ : _root_.Finset E).powersetCard i}) :
        _root_.Finset E) = S.1 := (rfl)

@[simp, grind =] theorem coe_sizedSubsetEquivPowersetCard_symm_apply (i : ℕ)
    (S : {S : _root_.Finset E // S ∈ (_root_.Finset.univ : _root_.Finset E).powersetCard i}) :
    ((sizedSubsetEquivPowersetCard E i).symm S : _root_.Finset E) = S.1 := (rfl)

/-- The number of `i`-element subsets of a finite type `E` is `(Fintype.card E).choose i`. -/
theorem card_sizedSubset (i : ℕ) :
    Fintype.card (SizedSubset E i) = (Fintype.card E).choose i := by
  rw [Fintype.card_congr (sizedSubsetEquivPowersetCard E i), Fintype.card_coe, card_powersetCard,
    card_univ]

/-- Over a division ring `F`, the vector space `SizedSubset E i →₀ F` has finite dimension
`(Fintype.card E).choose i`. -/
theorem finrank_sizedSubset_finsupp (F : Type*) [DivisionRing F] (i : ℕ) :
    Module.finrank F (SizedSubset E i →₀ F) = (Fintype.card E).choose i := by
  rw [Module.finrank_finsupp_self, card_sizedSubset]

end Fintype

end Finset

/-! ### Permutation action on `i`-subsets -/

open PaperLib.Finset _root_.Finset

namespace Equiv.Perm

section Action

variable {E : Type*}

/-- A permutation `σ : Equiv.Perm E` permutes the `i`-element subsets of `E` via `Finset.map`. -/
def mapSizedSubset (σ : _root_.Equiv.Perm E) (i : ℕ) : SizedSubset E i ≃ SizedSubset E i where
  toFun S := ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by simp [S.2]⟩
  left_inv S := Subtype.ext <| by ext a; simp
  right_inv S := Subtype.ext <| by ext a; simp

@[simp, grind =] theorem coe_mapSizedSubset_apply (σ : _root_.Equiv.Perm E) (i : ℕ)
    (S : SizedSubset E i) : (mapSizedSubset σ i S).1 = S.1.map σ.toEmbedding := (rfl)

@[simp, grind =] theorem mapSizedSubset_symm (σ : _root_.Equiv.Perm E) (i : ℕ) :
    (mapSizedSubset σ i).symm = mapSizedSubset σ⁻¹ i := (rfl)

@[simp, grind =] theorem mapSizedSubset_one (i : ℕ) :
    mapSizedSubset (1 : _root_.Equiv.Perm E) i = _root_.Equiv.refl (SizedSubset E i) := by
  ext S : 1; apply Subtype.ext; ext a; simp [_root_.Equiv.Perm.one_def]

/-- Multiplication in `Equiv.Perm E` acts on `SizedSubset E i` by composition `(σ * τ) ↦ σ ∘ τ`. -/
@[simp, grind =] theorem mapSizedSubset_mul (σ τ : _root_.Equiv.Perm E) (i : ℕ) :
    mapSizedSubset (σ * τ) i = (mapSizedSubset τ i).trans (mapSizedSubset σ i) := by
  ext S : 1; apply Subtype.ext; simp [_root_.Finset.map_map, _root_.Equiv.Perm.mul_def]

theorem mapSizedSubset_mul_apply (σ τ : _root_.Equiv.Perm E) (i : ℕ) (S : SizedSubset E i) :
    mapSizedSubset (σ * τ) i S = mapSizedSubset σ i (mapSizedSubset τ i S) := by simp

@[simp, grind =] theorem mapSizedSubset_castEquiv (σ : _root_.Equiv.Perm E) {i j : ℕ} (h : i = j)
    (S : SizedSubset E i) :
    mapSizedSubset σ j (SizedSubset.castEquiv h S) =
      SizedSubset.castEquiv h (mapSizedSubset σ i S) := (rfl)

@[grind =] theorem mapSizedSubset_subset_iff (σ : _root_.Equiv.Perm E) {i j : ℕ}
    (S : SizedSubset E i) (T : SizedSubset E j) :
    (mapSizedSubset σ i S).1 ⊆ (mapSizedSubset σ j T).1 ↔ S.1 ⊆ T.1 := by simp

theorem subset_mapSizedSubset_symm_iff (σ : _root_.Equiv.Perm E) {i j : ℕ} (S : SizedSubset E i)
    (T : SizedSubset E j) :
    S.1 ⊆ (mapSizedSubset σ⁻¹ j T).1 ↔ (mapSizedSubset σ i S).1 ⊆ T.1 := by
  rw [← mapSizedSubset_subset_iff σ S (mapSizedSubset σ⁻¹ j T), ← mapSizedSubset_mul_apply,
    mul_inv_cancel, mapSizedSubset_one, _root_.Equiv.refl_apply]

end Action

end Equiv.Perm

/-! ### Graded Boolean lattice representations and equivariant operators -/

namespace Representation

open _root_.Representation

section LevelRep

/-- The `R`-linear permutation representation of `Equiv.Perm E` on the free module
`SizedSubset E i →₀ R` spanned by the `i`-element subsets of `E`. -/
noncomputable def booleanLevelRep (R : Type*) [Semiring R] (E : Type*) (i : ℕ) :
    _root_.Representation R (_root_.Equiv.Perm E) (SizedSubset E i →₀ R) where
  toFun σ := Finsupp.lmapDomain R R (PaperLib.Equiv.Perm.mapSizedSubset σ i)
  map_one' := by
    rw [PaperLib.Equiv.Perm.mapSizedSubset_one, _root_.Equiv.coe_refl, Finsupp.lmapDomain_id]; rfl
  map_mul' σ τ := by
    rw [PaperLib.Equiv.Perm.mapSizedSubset_mul, _root_.Equiv.coe_trans, Finsupp.lmapDomain_comp]
    rfl

theorem booleanLevelRep_def (R : Type*) [Semiring R] (E : Type*) (i : ℕ)
    (σ : _root_.Equiv.Perm E) :
    booleanLevelRep R E i σ = Finsupp.lmapDomain R R (PaperLib.Equiv.Perm.mapSizedSubset σ i) :=
  (rfl)

@[simp, grind =] theorem booleanLevelRep_single (R : Type*) [Semiring R] (E : Type*) (i : ℕ)
    (σ : _root_.Equiv.Perm E) (S : SizedSubset E i) (c : R) :
    booleanLevelRep R E i σ (Finsupp.single S c) =
      Finsupp.single (PaperLib.Equiv.Perm.mapSizedSubset σ i S) c := by
  simp [booleanLevelRep_def]

theorem booleanLevelRep_apply_apply (R : Type*) [Semiring R] (E : Type*) (i : ℕ)
    (σ : _root_.Equiv.Perm E) (x : SizedSubset E i →₀ R) (S : SizedSubset E i) :
    booleanLevelRep R E i σ x S = x (PaperLib.Equiv.Perm.mapSizedSubset σ⁻¹ i S) := by
  rw [booleanLevelRep_def, Finsupp.lmapDomain_apply, ← Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_apply, PaperLib.Equiv.Perm.mapSizedSubset_symm]

/-- `Equiv.Perm E`-equivariant linear isomorphism between `SizedSubset E i →₀ R` and
`SizedSubset E j →₀ R` induced by a degree equality `h : i = j`. -/
noncomputable def booleanLevelCast (R : Type*) [Semiring R] (E : Type*) {i j : ℕ} (h : i = j) :
    (booleanLevelRep R E i).Equiv (booleanLevelRep R E j) :=
  _root_.Representation.Equiv.mk (Finsupp.domLCongr (SizedSubset.castEquiv h)) fun σ ↦ by
    classical ext S T; simp [Finsupp.single_apply, Subtype.ext_iff]

@[simp, grind =] theorem booleanLevelCast_single (R : Type*) [Semiring R] (E : Type*) {i j : ℕ}
    (h : i = j) (S : SizedSubset E i) (c : R) :
    booleanLevelCast R E h (Finsupp.single S c) =
      Finsupp.single (SizedSubset.castEquiv h S) c := by simp [booleanLevelCast]

@[simp, grind =] theorem booleanLevelCast_apply_apply (R : Type*) [Semiring R] (E : Type*)
    {i j : ℕ} (h : i = j) (x : SizedSubset E i →₀ R) (T : SizedSubset E j) :
    booleanLevelCast R E h x T = x (SizedSubset.castEquiv h.symm T) := by simp [booleanLevelCast]

@[simp, grind =] theorem booleanLevelCast_refl (R : Type*) [Semiring R] (E : Type*) (i : ℕ) :
    booleanLevelCast R E (rfl : i = i) = .refl (booleanLevelRep R E i) := by ext x S; simp

@[simp, grind =] theorem booleanLevelCast_cast (R : Type*) [Semiring R] (E : Type*) {i j k : ℕ}
    (h₁ : i = j) (h₂ : j = k) (x : SizedSubset E i →₀ R) :
    booleanLevelCast R E h₂ (booleanLevelCast R E h₁ x) =
      booleanLevelCast R E (h₁.trans h₂) x := by ext T; simp

end LevelRep

section OperatorDefs

/-- Underlying `R`-linear up map sending `[S]` for an `i`-subset `S` to the sum of `[T]` over all
`(i + 1)`-subsets `T` containing `S`. -/
private noncomputable def booleanUpLinearMap (R : Type*) [Semiring R] (E : Type*) [Fintype E]
    (i : ℕ) : (SizedSubset E i →₀ R) →ₗ[R] (SizedSubset E (i + 1) →₀ R) :=
  Finsupp.linearCombination R fun S : SizedSubset E i ↦
    ∑ T ∈ @_root_.Finset.filter (SizedSubset E (i + 1)) (fun T ↦ S.1 ⊆ T.1) (Classical.decPred _)
      _root_.Finset.univ, Finsupp.single T (1 : R)

/-- Underlying `R`-linear down map sending `[T]` for an `(i + 1)`-subset `T` to the sum of `[S]`
over all `i`-subsets `S` contained in `T`. -/
private noncomputable def booleanDownLinearMap (R : Type*) [Semiring R] (E : Type*) [Fintype E]
    (i : ℕ) : (SizedSubset E (i + 1) →₀ R) →ₗ[R] (SizedSubset E i →₀ R) :=
  Finsupp.linearCombination R fun T : SizedSubset E (i + 1) ↦
    ∑ S ∈ @_root_.Finset.filter (SizedSubset E i) (fun S ↦ S.1 ⊆ T.1) (Classical.decPred _)
      _root_.Finset.univ, Finsupp.single S (1 : R)

private lemma booleanUpLinearMap_single_apply {R : Type*} [Semiring R] {E : Type*} [Fintype E]
    {i : ℕ} (S : SizedSubset E i) (c : R) (T : SizedSubset E (i + 1)) [Decidable (S.1 ⊆ T.1)] :
    booleanUpLinearMap R E i (Finsupp.single S c) T = if S.1 ⊆ T.1 then c else 0 := by
  classical
  rw [booleanUpLinearMap, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
    _root_.Finset.sum_apply']
  simp [Finsupp.single_apply]

private lemma booleanDownLinearMap_single_apply {R : Type*} [Semiring R] {E : Type*} [Fintype E]
    {i : ℕ} (T : SizedSubset E (i + 1)) (c : R) (S : SizedSubset E i) [Decidable (S.1 ⊆ T.1)] :
    booleanDownLinearMap R E i (Finsupp.single T c) S = if S.1 ⊆ T.1 then c else 0 := by
  classical
  rw [booleanDownLinearMap, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
    _root_.Finset.sum_apply']
  simp [Finsupp.single_apply]

/-- The `Equiv.Perm E`-equivariant up operator $U_i : V_{E, i} \to V_{E, i+1}$ on the graded
Boolean lattice, sending `[S]` to $\sum_{T \supseteq S,\, |T| = i+1} [T]$. -/
noncomputable def booleanUpMap (R : Type*) [CommSemiring R] (E : Type*) [Fintype E] (i : ℕ) :
    (booleanLevelRep R E i).IntertwiningMap (booleanLevelRep R E (i + 1)) where
  toLinearMap := booleanUpLinearMap R E i
  isIntertwining' σ := by
    classical
    ext S T
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      booleanLevelRep_single, booleanLevelRep_apply_apply, booleanUpLinearMap_single_apply,
      PaperLib.Equiv.Perm.subset_mapSizedSubset_symm_iff]

/-- The `Equiv.Perm E`-equivariant down operator $D_i : V_{E, i+1} \to V_{E, i}$ on the graded
Boolean lattice, sending `[T]` to $\sum_{S \subseteq T,\, |S| = i} [S]$. -/
noncomputable def booleanDownMap (R : Type*) [CommSemiring R] (E : Type*) [Fintype E] (i : ℕ) :
    (booleanLevelRep R E (i + 1)).IntertwiningMap (booleanLevelRep R E i) where
  toLinearMap := booleanDownLinearMap R E i
  isIntertwining' σ := by
    classical
    ext T S
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      booleanLevelRep_single, booleanLevelRep_apply_apply, booleanDownLinearMap_single_apply,
      ← PaperLib.Equiv.Perm.subset_mapSizedSubset_symm_iff, inv_inv]

/-- The normalized `Equiv.Perm E`-equivariant up operator
$\varphi_i = (|E| - i)^{-1} U_i : V_{E, i} \to V_{E, i+1}$ over a field `F`. -/
noncomputable def booleanNormUpMap (F : Type*) [Field F] (E : Type*) [Fintype E] (i : ℕ) :
    (booleanLevelRep F E i).IntertwiningMap (booleanLevelRep F E (i + 1)) :=
  ((Fintype.card E - i : ℕ) : F)⁻¹ • booleanUpMap F E i

theorem booleanNormUpMap_def (F : Type*) [Field F] (E : Type*) [Fintype E] (i : ℕ) :
    booleanNormUpMap F E i = ((Fintype.card E - i : ℕ) : F)⁻¹ • booleanUpMap F E i := (rfl)

/-- The `m`-fold iterated `Equiv.Perm E`-equivariant up operator
$U_i^m : V_{E, i} \to V_{E, i+m}$ on the graded Boolean lattice. -/
noncomputable def booleanUpIter (R : Type*) [CommSemiring R] (E : Type*) [Fintype E] (i : ℕ) :
    (m : ℕ) → (booleanLevelRep R E i).IntertwiningMap (booleanLevelRep R E (i + m))
  | 0 => IntertwiningMap.id (booleanLevelRep R E i)
  | m + 1 => (booleanUpMap R E (i + m)).comp (booleanUpIter R E i m)

end OperatorDefs

section UpDownAPI

private lemma sum_supersets_eq_sum_sdiff {E : Type*} [Fintype E] [DecidableEq E] {i : ℕ}
    {M : Type*} [AddCommMonoid M] (S : SizedSubset E i)
    [DecidablePred fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1]
    (f : SizedSubset E (i + 1) → M) :
    ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1), f T =
      ∑ a ∈ (_root_.Finset.univ \ S.1).attach,
        f ⟨insert a.1 S.1, by rw [card_insert_of_notMem (mem_sdiff.mp a.2).2, S.2]⟩ := by
  symm
  refine _root_.Finset.sum_bij
    (fun a _ ↦ ⟨insert a.1 S.1, by rw [card_insert_of_notMem (mem_sdiff.mp a.2).2, S.2]⟩)
    (fun a _ ↦ by simp [subset_insert])
    (fun a₁ _ a₂ _ h ↦ ?_)
    (fun T hT ↦ ?_)
    (fun _ _ ↦ rfl)
  · apply Subtype.ext
    have hins : insert a₁.1 S.1 = insert a₂.1 S.1 := Subtype.ext_iff.mp h
    rcases mem_insert.mp (hins ▸ mem_insert_self a₁.1 S.1) with ha | hS
    · exact ha
    · exact absurd hS (mem_sdiff.mp a₁.2).2
  · rw [_root_.Finset.mem_filter] at hT
    obtain ⟨a, haS, hTa⟩ := (SizedSubset.subset_iff_exists_insert S T).mp hT.2
    exact ⟨⟨a, mem_sdiff.mpr ⟨mem_univ a, haS⟩⟩, mem_attach _ _, Subtype.ext hTa.symm⟩

variable {R : Type*} [CommSemiring R] {E : Type*} [Fintype E] {i : ℕ}

@[grind =] theorem booleanUpMap_single_apply (S : SizedSubset E i) (c : R)
    (T : SizedSubset E (i + 1)) [Decidable (S.1 ⊆ T.1)] :
    booleanUpMap R E i (Finsupp.single S c) T = if S.1 ⊆ T.1 then c else 0 :=
  booleanUpLinearMap_single_apply S c T

@[simp] theorem booleanUpMap_single_apply_of_subset {S : SizedSubset E i}
    {T : SizedSubset E (i + 1)} (h : S.1 ⊆ T.1) (c : R) :
    booleanUpMap R E i (Finsupp.single S c) T = c := by
  classical rw [booleanUpMap_single_apply]; simp [h]

@[simp] theorem booleanUpMap_single_apply_of_not_subset {S : SizedSubset E i}
    {T : SizedSubset E (i + 1)} (h : ¬ S.1 ⊆ T.1) (c : R) :
    booleanUpMap R E i (Finsupp.single S c) T = 0 := by
  classical rw [booleanUpMap_single_apply]; simp [h]

/-- Expansion of `booleanUpMap` on a basis element `Finsupp.single S c` as a sum over all
`(i + 1)`-subsets containing `S`. -/
theorem booleanUpMap_single (S : SizedSubset E i) (c : R)
    [DecidablePred fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1] :
    booleanUpMap R E i (Finsupp.single S c) =
      ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1),
        Finsupp.single T c := by
  classical
  ext T; rw [booleanUpMap_single_apply, _root_.Finset.sum_apply']; simp [Finsupp.single_apply]

/-- Expansion of `booleanUpMap` on `Finsupp.single S 1` over strict `(i + 1)`-supersets of `S`. -/
theorem booleanUpMap_single_one_ssubset (S : SizedSubset E i)
    [DecidablePred fun T : SizedSubset E (i + 1) ↦ S.1 ⊂ T.1] :
    booleanUpMap R E i (Finsupp.single S 1) =
      ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 1) ↦ S.1 ⊂ T.1),
        Finsupp.single T 1 := by
  classical rw [booleanUpMap_single]; congr 1; ext T; simp

/-- Expansion of `booleanUpMap` on `Finsupp.single S c` over complement elements
`a ∈ Finset.univ \ S.1`. -/
theorem booleanUpMap_single_sdiff [DecidableEq E] (S : SizedSubset E i) (c : R) :
    booleanUpMap R E i (Finsupp.single S c) =
      ∑ a ∈ (_root_.Finset.univ \ S.1).attach,
        Finsupp.single ⟨insert a.1 S.1, by
          rw [card_insert_of_notMem (mem_sdiff.mp a.2).2, S.2]⟩ c := by
  rw [booleanUpMap_single, sum_supersets_eq_sum_sdiff]

/-- Coefficient of `booleanUpMap R E i x` at `T : SizedSubset E (i + 1)`. -/
theorem booleanUpMap_apply (x : SizedSubset E i →₀ R) (T : SizedSubset E (i + 1))
    [DecidablePred fun S : SizedSubset E i ↦ S.1 ⊆ T.1] :
    booleanUpMap R E i x T =
      ∑ S ∈ _root_.Finset.univ.filter (fun S : SizedSubset E i ↦ S.1 ⊆ T.1), x S := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, _root_.Finset.sum_add_distrib]
  | single S c => rw [booleanUpMap_single_apply]; simp [Finsupp.single_apply]

@[grind =] theorem booleanDownMap_single_apply (T : SizedSubset E (i + 1)) (c : R)
    (S : SizedSubset E i) [Decidable (S.1 ⊆ T.1)] :
    booleanDownMap R E i (Finsupp.single T c) S = if S.1 ⊆ T.1 then c else 0 :=
  booleanDownLinearMap_single_apply T c S

@[simp] theorem booleanDownMap_single_apply_of_subset {T : SizedSubset E (i + 1)}
    {S : SizedSubset E i} (h : S.1 ⊆ T.1) (c : R) :
    booleanDownMap R E i (Finsupp.single T c) S = c := by
  classical rw [booleanDownMap_single_apply]; simp [h]

@[simp] theorem booleanDownMap_single_apply_of_not_subset {T : SizedSubset E (i + 1)}
    {S : SizedSubset E i} (h : ¬ S.1 ⊆ T.1) (c : R) :
    booleanDownMap R E i (Finsupp.single T c) S = 0 := by
  classical rw [booleanDownMap_single_apply]; simp [h]

/-- Expansion of `booleanDownMap` on a basis element `Finsupp.single T c` as a sum over all
`i`-subsets contained in `T`. -/
theorem booleanDownMap_single (T : SizedSubset E (i + 1)) (c : R)
    [DecidablePred fun S : SizedSubset E i ↦ S.1 ⊆ T.1] :
    booleanDownMap R E i (Finsupp.single T c) =
      ∑ S ∈ _root_.Finset.univ.filter (fun S : SizedSubset E i ↦ S.1 ⊆ T.1),
        Finsupp.single S c := by
  classical
  ext S; rw [booleanDownMap_single_apply, _root_.Finset.sum_apply']; simp [Finsupp.single_apply]

/-- Coefficient of `booleanDownMap R E i y` at `S : SizedSubset E i`. -/
theorem booleanDownMap_apply (y : SizedSubset E (i + 1) →₀ R) (S : SizedSubset E i)
    [DecidablePred fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1] :
    booleanDownMap R E i y S =
      ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1), y T := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, _root_.Finset.sum_add_distrib]
  | single T c => rw [booleanDownMap_single_apply]; simp [Finsupp.single_apply]

@[simp, grind =] theorem booleanUpMap_booleanLevelCast {i j : ℕ} (h : i = j)
    (x : SizedSubset E i →₀ R) :
    booleanUpMap R E j (booleanLevelCast R E h x) =
      booleanLevelCast R E (congrArg (· + 1) h) (booleanUpMap R E i x) := by
  subst h; simp

end UpDownAPI

section NormUpAPI

variable {F : Type*} [Field F] {E : Type*} [Fintype E] {i : ℕ}

@[simp, grind =] theorem booleanNormUpMap_apply_eq (x : SizedSubset E i →₀ F) :
    booleanNormUpMap F E i x = ((Fintype.card E - i : ℕ) : F)⁻¹ • booleanUpMap F E i x := (rfl)

@[grind =] theorem booleanNormUpMap_single_apply (S : SizedSubset E i) (c : F)
    (T : SizedSubset E (i + 1)) [Decidable (S.1 ⊆ T.1)] :
    booleanNormUpMap F E i (Finsupp.single S c) T =
      if S.1 ⊆ T.1 then ((Fintype.card E - i : ℕ) : F)⁻¹ * c else 0 := by
  rw [booleanNormUpMap_apply_eq, Finsupp.smul_apply, booleanUpMap_single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem booleanNormUpMap_single_apply_of_subset {S : SizedSubset E i}
    {T : SizedSubset E (i + 1)} (h : S.1 ⊆ T.1) (c : F) :
    booleanNormUpMap F E i (Finsupp.single S c) T = ((Fintype.card E - i : ℕ) : F)⁻¹ * c := by
  classical rw [booleanNormUpMap_single_apply]; simp [h]

theorem booleanNormUpMap_single_apply_of_not_subset {S : SizedSubset E i}
    {T : SizedSubset E (i + 1)} (h : ¬ S.1 ⊆ T.1) (c : F) :
    booleanNormUpMap F E i (Finsupp.single S c) T = 0 := by
  classical rw [booleanNormUpMap_single_apply]; simp [h]

/-- Expansion of `booleanNormUpMap` on `Finsupp.single S 1` as the normalized sum over
`(i + 1)`-subsets containing `S`. -/
theorem booleanNormUpMap_single_one (S : SizedSubset E i)
    [DecidablePred fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1] :
    booleanNormUpMap F E i (Finsupp.single S 1) =
      ((Fintype.card E - i : ℕ) : F)⁻¹ •
        ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 1) ↦ S.1 ⊆ T.1),
          Finsupp.single T 1 := by
  rw [booleanNormUpMap_apply_eq, booleanUpMap_single]

end NormUpAPI

section UpIterAPI

variable {R : Type*} [CommSemiring R] {E : Type*} [Fintype E] {i : ℕ}

@[simp, grind =] theorem booleanUpIter_zero :
    booleanUpIter R E i 0 = IntertwiningMap.id (booleanLevelRep R E i) := (rfl)

@[simp, grind =] theorem booleanUpIter_succ (m : ℕ) :
    booleanUpIter R E i (m + 1) = (booleanUpMap R E (i + m)).comp (booleanUpIter R E i m) := (rfl)

theorem booleanUpIter_one : booleanUpIter R E i 1 = booleanUpMap R E i := by ext x; simp

private lemma card_intermediate_sizedSubset {i m : ℕ} (S : SizedSubset E i)
    (T : SizedSubset E (i + m + 1)) (hST : S.1 ⊆ T.1)
    [DecidablePred fun U : SizedSubset E (i + m) ↦ S.1 ⊆ U.1 ∧ U.1 ⊆ T.1] :
    #(_root_.Finset.univ.filter fun U : SizedSubset E (i + m) ↦ S.1 ⊆ U.1 ∧ U.1 ⊆ T.1) =
      m + 1 := by
  classical
  have hcard : #((T.1 \ S.1).attach) = m + 1 := by
    rw [card_attach, card_sdiff_of_subset hST, T.2, S.2]; omega
  have hbij :
      #((T.1 \ S.1).attach) =
        #(_root_.Finset.univ.filter fun U : SizedSubset E (i + m) ↦ S.1 ⊆ U.1 ∧ U.1 ⊆ T.1) := by
    refine _root_.Finset.card_bij
      (fun a _ ↦ ⟨T.1.erase a.1, by rw [card_erase_of_mem (mem_sdiff.mp a.2).1, T.2]; omega⟩)
      (fun a _ ↦ _root_.Finset.mem_filter.mpr
        ⟨mem_univ _, subset_erase.mpr ⟨hST, (mem_sdiff.mp a.2).2⟩, erase_subset a.1 T.1⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext <| by
        by_contra hne
        have herase : T.1.erase a₁.1 = T.1.erase a₂.1 := Subtype.ext_iff.mp h
        have hmem : a₁.1 ∈ T.1.erase a₂.1 := mem_erase.mpr ⟨hne, (mem_sdiff.mp a₁.2).1⟩
        exact notMem_erase a₁.1 T.1 (herase ▸ hmem))
      (fun U hU ↦ ?_)
    rw [_root_.Finset.mem_filter] at hU
    have hdiff : #(T.1 \ U.1) = 1 := by rw [card_sdiff_of_subset hU.2.2, T.2, U.2]; omega
    obtain ⟨a, ha⟩ := card_eq_one.mp hdiff
    have haTU : a ∈ T.1 \ U.1 := ha ▸ mem_singleton_self a
    refine ⟨⟨a, mem_sdiff.mpr ⟨(mem_sdiff.mp haTU).1,
      fun hS ↦ (mem_sdiff.mp haTU).2 (hU.2.1 hS)⟩⟩, mem_attach _ _, Subtype.ext ?_⟩
    ext b
    simp only [mem_erase]
    refine ⟨fun ⟨hbne, hbT⟩ ↦ ?_,
      fun hbU ↦ ⟨fun hba ↦ (mem_sdiff.mp haTU).2 (hba ▸ hbU), hU.2.2 hbU⟩⟩
    by_contra hbU
    exact hbne (mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨hbT, hbU⟩))
  exact hbij.symm.trans hcard

/-- Closed-form matrix coefficient of the iterated up operator `booleanUpIter`: on a basis vector
`Finsupp.single S c`, the coefficient at `T` is `m! * c` if `S ⊆ T` and `0` otherwise. -/
@[grind =] theorem booleanUpIter_single_apply (m : ℕ) (S : SizedSubset E i) (c : R)
    (T : SizedSubset E (i + m)) [Decidable (S.1 ⊆ T.1)] :
    booleanUpIter R E i m (Finsupp.single S c) T =
      if S.1 ⊆ T.1 then (m.factorial : R) * c else 0 := by
  classical
  induction m with
  | zero =>
    simp only [booleanUpIter_zero, IntertwiningMap.id_apply, Finsupp.single_apply,
      Nat.factorial_zero, Nat.cast_one, one_mul, SizedSubset.subset_iff_eq]
  | succ m ih =>
    rw [booleanUpIter_succ, IntertwiningMap.comp_apply, booleanUpMap_apply]
    simp_rw [ih]
    by_cases hST : S.1 ⊆ T.1
    · simp only [hST, ↓reduceIte]
      have hsub :
          ∑ U ∈ _root_.Finset.univ.filter (fun U : SizedSubset E (i + m) ↦ U.1 ⊆ T.1),
              (if S.1 ⊆ U.1 then (m.factorial : R) * c else 0) =
            ∑ _ ∈ _root_.Finset.univ.filter
                (fun U : SizedSubset E (i + m) ↦ S.1 ⊆ U.1 ∧ U.1 ⊆ T.1),
              (m.factorial : R) * c := by
        rw [← _root_.Finset.sum_filter]; congr 1; ext U; simp [and_comm]
      rw [hsub, _root_.Finset.sum_const, card_intermediate_sizedSubset S T hST, nsmul_eq_mul,
        Nat.factorial_succ]
      push_cast; ring
    · simp only [hST, ↓reduceIte]
      refine _root_.Finset.sum_eq_zero fun U hU ↦ ?_
      have hnot : ¬ S.1 ⊆ U.1 := fun hSU ↦ hST (hSU.trans (_root_.Finset.mem_filter.mp hU).2)
      simp [hnot]

end UpIterAPI

/-! ### $\mathfrak{sl}_2$ commutator and iterated commutator -/

section Commutator

variable {E : Type*} [Fintype E]

private lemma card_supersets_sizedSubset {k : ℕ} (S : SizedSubset E k)
    [DecidablePred fun T : SizedSubset E (k + 1) ↦ S.1 ⊆ T.1] :
    #(_root_.Finset.univ.filter fun T : SizedSubset E (k + 1) ↦ S.1 ⊆ T.1) =
      Fintype.card E - k := by
  classical
  rw [_root_.Finset.card_eq_sum_ones, sum_supersets_eq_sum_sdiff, _root_.Finset.sum_const,
    smul_eq_mul, mul_one, card_attach, card_sdiff_of_subset (subset_univ S.1), card_univ, S.2]

private lemma card_subsets_sizedSubset {k : ℕ} (T : SizedSubset E (k + 1))
    [DecidablePred fun S : SizedSubset E k ↦ S.1 ⊆ T.1] :
    #(_root_.Finset.univ.filter fun S : SizedSubset E k ↦ S.1 ⊆ T.1) = k + 1 := by
  classical
  have hcard : #(T.1.powersetCard k) = k + 1 := by
    rw [card_powersetCard, T.2, Nat.choose_succ_self_right]
  refine (_root_.Finset.card_bij
    (fun S _ ↦ S.1)
    (fun S hS ↦ mem_powersetCard.mpr ⟨(_root_.Finset.mem_filter.mp hS).2, S.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun A hA ↦ ⟨⟨A, (mem_powersetCard.mp hA).2⟩,
      _root_.Finset.mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hA).1⟩, rfl⟩)).trans hcard

private lemma card_common_superset_eq_card_common_subset [DecidableEq E] {i : ℕ}
    {S S' : SizedSubset E (i + 1)} (hne : S ≠ S') :
    #(_root_.Finset.univ.filter fun T : SizedSubset E (i + 2) ↦ S.1 ⊆ T.1 ∧ S'.1 ⊆ T.1) =
      #(_root_.Finset.univ.filter fun U : SizedSubset E i ↦ U.1 ⊆ S.1 ∧ U.1 ⊆ S'.1) := by
  have hsum : #(S.1 ∪ S'.1) + #(S.1 ∩ S'.1) = 2 * i + 2 := by
    have h := card_union_add_card_inter S.1 S'.1; rw [S.2, S'.2] at h; omega
  have hinter_lt : #(S.1 ∩ S'.1) < i + 1 := by
    by_contra hge; push Not at hge
    have heqS : S.1 ∩ S'.1 = S.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hne ((SizedSubset.subset_iff_eq S S').mp (heqS ▸ inter_subset_right))
  by_cases hinter : #(S.1 ∩ S'.1) = i
  · have hunion : #(S.1 ∪ S'.1) = i + 2 := by omega
    have hsup :
        (_root_.Finset.univ.filter fun T : SizedSubset E (i + 2) ↦ S.1 ⊆ T.1 ∧ S'.1 ⊆ T.1) =
          {⟨S.1 ∪ S'.1, hunion⟩} := by
      ext T
      simp only [_root_.Finset.mem_filter, _root_.Finset.mem_univ, true_and,
        _root_.Finset.mem_singleton, ← union_subset_iff]
      exact ⟨fun h ↦ Subtype.ext (eq_of_subset_of_card_le h (by rw [T.2, hunion])).symm,
        fun h ↦ h ▸ Subset.rfl⟩
    have hsub :
        (_root_.Finset.univ.filter fun U : SizedSubset E i ↦ U.1 ⊆ S.1 ∧ U.1 ⊆ S'.1) =
          {⟨S.1 ∩ S'.1, hinter⟩} := by
      ext U
      simp only [_root_.Finset.mem_filter, _root_.Finset.mem_univ, true_and,
        _root_.Finset.mem_singleton, ← subset_inter_iff]
      exact ⟨fun h ↦ Subtype.ext (eq_of_subset_of_card_le h (by rw [U.2, hinter])),
        fun h ↦ h ▸ Subset.rfl⟩
    simp [hsup, hsub]
  · have hsup :
        (_root_.Finset.univ.filter fun T : SizedSubset E (i + 2) ↦ S.1 ⊆ T.1 ∧ S'.1 ⊆ T.1) = ∅ := by
      rw [filter_eq_empty_iff]; intro T _ h
      have hle : #(S.1 ∪ S'.1) ≤ #T.1 := card_le_card (union_subset h.1 h.2)
      rw [T.2] at hle; omega
    have hsub :
        (_root_.Finset.univ.filter fun U : SizedSubset E i ↦ U.1 ⊆ S.1 ∧ U.1 ⊆ S'.1) = ∅ := by
      rw [filter_eq_empty_iff]; intro U _ h
      have hle : #U.1 ≤ #(S.1 ∩ S'.1) := card_le_card (subset_inter h.1 h.2)
      rw [U.2] at hle; omega
    simp [hsup, hsub]

/-- At degree `0` over a commutative ring `R`, the down-up composite $D_0 \circ U_0$ on
`SizedSubset E 0 →₀ R` acts by multiplication by `|E|`. -/
theorem booleanDownMap_booleanUpMap_zero {R : Type*} [CommRing R]
    (x : SizedSubset E 0 →₀ R) :
    booleanDownMap R E 0 (booleanUpMap R E 0 x) = (Fintype.card E : ℤ) • x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | single S c =>
    ext S'
    have hSS' : S = S' := Subtype.ext <| by rw [card_eq_zero.mp S.2, card_eq_zero.mp S'.2]
    subst hSS'
    rw [booleanDownMap_apply, Finsupp.smul_single, zsmul_eq_mul, Finsupp.single_eq_same]
    have hsub : ∀ T : SizedSubset E 1, S.1 ⊆ T.1 := fun T ↦
      (card_eq_zero.mp S.2) ▸ empty_subset T.1
    simp_rw [booleanUpMap_single_apply_of_subset (hsub _) c]
    rw [_root_.Finset.sum_const, card_supersets_sizedSubset S, Nat.sub_zero, nsmul_eq_mul,
      Int.cast_natCast]

/-- Single-step $\mathfrak{sl}_2$ commutator identity on the graded Boolean lattice over a
commutative ring `R`: at degree `i + 1`,
$(D_{i+1} U_{i+1} - U_i D_i)(x) = (|E| - 2(i + 1)) \cdot x$. -/
theorem booleanDownMap_booleanUpMap_sub {R : Type*} [CommRing R] {i : ℕ}
    (x : SizedSubset E (i + 1) →₀ R) :
    booleanDownMap R E (i + 1) (booleanUpMap R E (i + 1) x) -
        booleanUpMap R E i (booleanDownMap R E i x) =
      ((Fintype.card E : ℤ) - 2 * ((i : ℤ) + 1)) • x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add] at hx hy ⊢; rw [← hx, ← hy]; abel
  | single S c =>
    ext S'
    rw [Finsupp.sub_apply, booleanDownMap_apply, booleanUpMap_apply, Finsupp.smul_single,
      Finsupp.single_apply]
    simp_rw [booleanUpMap_single_apply, booleanDownMap_single_apply]
    have hsum₁ :
        ∑ T ∈ _root_.Finset.univ.filter (fun T : SizedSubset E (i + 2) ↦ S'.1 ⊆ T.1),
            (if S.1 ⊆ T.1 then c else 0) =
          (#(_root_.Finset.univ.filter fun T : SizedSubset E (i + 2) ↦ S.1 ⊆ T.1 ∧ S'.1 ⊆ T.1) : R)
            * c := by
      rw [← _root_.Finset.sum_filter, _root_.Finset.sum_const, nsmul_eq_mul]
      congr 3; ext T; simp [and_comm]
    have hsum₂ :
        ∑ U ∈ _root_.Finset.univ.filter (fun U : SizedSubset E i ↦ U.1 ⊆ S'.1),
            (if U.1 ⊆ S.1 then c else 0) =
          (#(_root_.Finset.univ.filter fun U : SizedSubset E i ↦ U.1 ⊆ S.1 ∧ U.1 ⊆ S'.1) : R)
            * c := by
      rw [← _root_.Finset.sum_filter, _root_.Finset.sum_const, nsmul_eq_mul]
      congr 3; ext U; simp [and_comm]
    rw [hsum₁, hsum₂]
    by_cases hSS' : S = S'
    · subst hSS'
      simp only [↓reduceIte, and_self, card_supersets_sizedSubset S, card_subsets_sizedSubset S,
        zsmul_eq_mul, Nat.cast_sub (SizedSubset.le_card S)]
      push_cast; ring
    · simp only [hSS', ↓reduceIte]
      rw [card_common_superset_eq_card_common_subset hSS', sub_self]

/-- Iterated $\mathfrak{sl}_2$ relation at degree `0` over a commutative ring `R`:
$D_m(U_0^{m+1}(x)) = (m + 1)(|E| - m) \cdot U_0^m(x)$. -/
theorem booleanDownMap_booleanUpIter_zero {R : Type*} [CommRing R] (m : ℕ)
    (x : SizedSubset E 0 →₀ R) :
    booleanDownMap R E (0 + m) (booleanUpIter R E 0 (m + 1) x) =
      (((m : ℤ) + 1) * ((Fintype.card E : ℤ) - (m : ℤ))) • booleanUpIter R E 0 m x := by
  induction m with
  | zero => simpa using booleanDownMap_booleanUpMap_zero x
  | succ m ih =>
    rw [booleanUpIter_succ (i := 0) (m := m + 1), IntertwiningMap.comp_apply]
    have hcomm :
        booleanDownMap R E (0 + (m + 1))
            (booleanUpMap R E (0 + (m + 1)) (booleanUpIter R E 0 (m + 1) x)) =
          ((Fintype.card E : ℤ) - 2 * (((0 + m : ℕ) : ℤ) + 1)) • booleanUpIter R E 0 (m + 1) x +
            booleanUpMap R E (0 + m) (booleanDownMap R E (0 + m) (booleanUpIter R E 0 (m + 1) x)) :=
      sub_eq_iff_eq_add.mp
        (booleanDownMap_booleanUpMap_sub (i := 0 + m) (booleanUpIter R E 0 (m + 1) x))
    rw [hcomm, ih, map_zsmul, ← IntertwiningMap.comp_apply, ← booleanUpIter_succ, ← add_smul]
    congr 1; push_cast; ring

/-- Iterated $\mathfrak{sl}_2$ commutator identity on the graded Boolean lattice over a commutative
ring `R`: at degree `i + 1`,
$D_{i+1+m}(U_{i+1}^{m+1}(x)) - U_i^{m+1}(D_i(x)) =
  (m + 1)(|E| - 2(i + 1) - m) \cdot U_{i+1}^m(x)$. -/
theorem booleanDownMap_booleanUpIter_sub {R : Type*} [CommRing R] (i m : ℕ)
    (x : SizedSubset E (i + 1) →₀ R) :
    booleanDownMap R E (i + 1 + m) (booleanUpIter R E (i + 1) (m + 1) x) -
        booleanLevelCast R E (by omega)
          (booleanUpIter R E i (m + 1) (booleanDownMap R E i x)) =
      (((m : ℤ) + 1) * ((Fintype.card E : ℤ) - 2 * ((i : ℤ) + 1) - (m : ℤ))) •
        booleanUpIter R E (i + 1) m x := by
  induction m with
  | zero => simpa using booleanDownMap_booleanUpMap_sub x
  | succ m ih =>
    rw [booleanUpIter_succ (i := i + 1) (m := m + 1), IntertwiningMap.comp_apply,
      booleanUpIter_succ (i := i) (m := m + 1), IntertwiningMap.comp_apply]
    have hcomm :
        booleanDownMap R E (i + 1 + (m + 1))
            (booleanUpMap R E (i + 1 + (m + 1)) (booleanUpIter R E (i + 1) (m + 1) x)) =
          ((Fintype.card E : ℤ) - 2 * (((i + 1 + m : ℕ) : ℤ) + 1)) •
              booleanUpIter R E (i + 1) (m + 1) x +
            booleanUpMap R E (i + 1 + m)
              (booleanDownMap R E (i + 1 + m) (booleanUpIter R E (i + 1) (m + 1) x)) :=
      sub_eq_iff_eq_add.mp
        (booleanDownMap_booleanUpMap_sub (i := i + 1 + m) (booleanUpIter R E (i + 1) (m + 1) x))
    rw [hcomm, sub_eq_iff_eq_add.mp ih, map_add, map_zsmul, ← IntertwiningMap.comp_apply,
      ← booleanUpIter_succ, booleanUpMap_booleanLevelCast]
    have hcancel :
        ∀ (a b c : SizedSubset E (i + 1 + (m + 1)) →₀ R), a + (b + c) - c = a + b := by
      intro a b c; abel
    rw [hcancel, ← add_smul]
    congr 1; push_cast; ring

end Commutator

/-! ### Hard Lefschetz bijectivity -/

section HardLefschetz

variable {F : Type*} [Field F] [CharZero F] {E : Type*} [Fintype E]

/-- Over a field `F` of characteristic zero, the `m`-fold iterated up operator
`booleanUpIter F E i m` is injective whenever `2 * i + m ≤ Fintype.card E`. -/
theorem booleanUpIter_injective {i m : ℕ} (h : 2 * i + m ≤ Fintype.card E) :
    Function.Injective (booleanUpIter F E i m) := by
  induction i generalizing m with
  | zero =>
    induction m with
    | zero => exact Function.injective_id
    | succ m ihm =>
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      have hd := booleanDownMap_booleanUpIter_zero (E := E) m x
      rw [hx, map_zero, ← Int.cast_smul_eq_zsmul F] at hd
      have hpos : (0 : ℤ) < ((m : ℤ) + 1) * ((Fintype.card E : ℤ) - (m : ℤ)) :=
        mul_pos (by omega) (by omega)
      have hx' : booleanUpIter F E 0 m x = 0 :=
        (smul_eq_zero.mp hd.symm).resolve_left (Int.cast_ne_zero.mpr hpos.ne')
      exact ihm (by omega) (hx'.trans (map_zero _).symm)
  | succ i ihi =>
    induction m with
    | zero => exact Function.injective_id
    | succ m ihm =>
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      have hx2 : booleanUpIter F E (i + 1) (m + 2) x = 0 := by
        rw [booleanUpIter_succ, IntertwiningMap.comp_apply, hx, map_zero]
      have hcomm1 := booleanDownMap_booleanUpIter_sub (E := E) i (m + 1) x
      rw [hx2, hx, map_zero, smul_zero, zero_sub, neg_eq_zero] at hcomm1
      have hcast_zero : booleanUpIter F E i (m + 2) (booleanDownMap F E i x) = 0 :=
        (map_eq_zero_iff (booleanLevelCast F E _) (booleanLevelCast F E _).injective).mp hcomm1
      have hDx : booleanDownMap F E i x = 0 :=
        ihi (by omega) (hcast_zero.trans (map_zero _).symm)
      have hcomm0 := booleanDownMap_booleanUpIter_sub (E := E) i m x
      rw [hx, hDx, map_zero, map_zero, map_zero, sub_zero, ← Int.cast_smul_eq_zsmul F] at hcomm0
      have hpos :
          (0 : ℤ) < ((m : ℤ) + 1) * ((Fintype.card E : ℤ) - 2 * ((i : ℤ) + 1) - (m : ℤ)) :=
        mul_pos (by omega) (by omega)
      have hxm : booleanUpIter F E (i + 1) m x = 0 :=
        (smul_eq_zero.mp hcomm0.symm).resolve_left (Int.cast_ne_zero.mpr hpos.ne')
      exact ihm (by omega) (hxm.trans (map_zero _).symm)

/-- Over a field `F` of characteristic zero, the single-step up operator `booleanUpMap F E i` is
injective whenever `2 * i < Fintype.card E`. -/
theorem booleanUpMap_injective {i : ℕ} (h : 2 * i < Fintype.card E) :
    Function.Injective (booleanUpMap F E i) := by
  rw [← booleanUpIter_one]; exact booleanUpIter_injective (by omega)

/-- Over a field `F` of characteristic zero, the normalized up operator `booleanNormUpMap F E i` is
injective whenever `2 * i < Fintype.card E`. -/
theorem booleanNormUpMap_injective {i : ℕ} (h : 2 * i < Fintype.card E) :
    Function.Injective (booleanNormUpMap F E i) := by
  intro x y hxy
  simp only [booleanNormUpMap_apply_eq] at hxy
  have hne : ((Fintype.card E - i : ℕ) : F)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact booleanUpMap_injective h (smul_right_injective _ hne hxy)

/-- Hard Lefschetz bijectivity on the graded Boolean lattice: over a field `F` of characteristic
zero, `booleanUpIter F E i m` is bijective whenever `2 * i + m = Fintype.card E`. -/
theorem booleanUpIter_bijective {i m : ℕ} (h : 2 * i + m = Fintype.card E) :
    Function.Bijective (booleanUpIter F E i m) := by
  have hinj : Function.Injective (booleanUpIter F E i m).toLinearMap :=
    booleanUpIter_injective h.le
  have hdim :
      Module.finrank F (SizedSubset E i →₀ F) = Module.finrank F (SizedSubset E (i + m) →₀ F) := by
    rw [finrank_sizedSubset_finsupp, finrank_sizedSubset_finsupp]
    exact Nat.choose_symm_of_eq_add (by omega)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Hard Lefschetz bijectivity at `m = Fintype.card E - 2 * i` for `2 * i ≤ Fintype.card E`. -/
theorem booleanUpIter_bijective_sub {i : ℕ} (h : 2 * i ≤ Fintype.card E) :
    Function.Bijective (booleanUpIter F E i (Fintype.card E - 2 * i)) :=
  booleanUpIter_bijective (by omega)

end HardLefschetz

section HardLefschetzEquiv

/-- Bundled `Equiv.Perm E`-equivariant Hard Lefschetz isomorphism
$U_i^m : V_{E, i} \xrightarrow{\sim} V_{E, i+m}$ when $2i + m = |E|$. -/
noncomputable def booleanUpIterEquiv (F : Type*) [Field F] [CharZero F] (E : Type*) [Fintype E]
    {i m : ℕ} (h : 2 * i + m = Fintype.card E) :
    (booleanLevelRep F E i).Equiv (booleanLevelRep F E (i + m)) :=
  (booleanUpIter F E i m).ofBijective (booleanUpIter_bijective h)

@[simp, grind =] theorem booleanUpIterEquiv_apply {F : Type*} [Field F] [CharZero F]
    {E : Type*} [Fintype E] {i m : ℕ} (h : 2 * i + m = Fintype.card E)
    (x : SizedSubset E i →₀ F) :
    booleanUpIterEquiv F E h x = booleanUpIter F E i m x := (rfl)

/-- Bundled `Equiv.Perm E`-equivariant Hard Lefschetz isomorphism
$V_{E, i} \xrightarrow{\sim} V_{E, |E| - i}$ for $2i \le |E|$ over a characteristic-zero field. -/
noncomputable def booleanHardLefschetzEquiv (F : Type*) [Field F] [CharZero F]
    (E : Type*) [Fintype E] {i : ℕ} (h : 2 * i ≤ Fintype.card E) :
    (booleanLevelRep F E i).Equiv (booleanLevelRep F E (Fintype.card E - i)) :=
  (booleanUpIterEquiv F E (m := Fintype.card E - 2 * i) (by omega)).trans
    (booleanLevelCast F E (by omega))

@[simp, grind =] theorem booleanHardLefschetzEquiv_apply {F : Type*} [Field F] [CharZero F]
    {E : Type*} [Fintype E] {i : ℕ} (h : 2 * i ≤ Fintype.card E) (x : SizedSubset E i →₀ F) :
    booleanHardLefschetzEquiv F E h x =
      booleanLevelCast F E (by omega) (booleanUpIter F E i (Fintype.card E - 2 * i) x) := (rfl)

end HardLefschetzEquiv

/-! ### Sharpness of single-step injectivity and kernel witness -/

section Sharpness

private lemma choose_succ_lt_choose {n i : ℕ} (h2i : n ≤ 2 * i) (hi : i ≤ n) :
    n.choose (i + 1) < n.choose i := by
  have hmul : n.choose (i + 1) * (i + 1) < n.choose i * (i + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos hi)
  exact Nat.lt_of_mul_lt_mul_right hmul

section AnyField

variable {F : Type*} [Field F] {E : Type*} [Fintype E] {i : ℕ}

/-- Over any field `F`, if `Fintype.card E ≤ 2 * i` and `i ≤ Fintype.card E`, the up operator
`booleanUpMap F E i` is not injective because $\binom{|E|}{i+1} < \binom{|E|}{i}$. -/
theorem not_injective_booleanUpMap (h2i : Fintype.card E ≤ 2 * i) (hi : i ≤ Fintype.card E) :
    ¬ Function.Injective (booleanUpMap F E i) := fun hinj ↦
  (choose_succ_lt_choose h2i hi).not_ge <| by
    simpa [finrank_sizedSubset_finsupp] using
      LinearMap.finrank_le_finrank_of_injective (f := (booleanUpMap F E i).toLinearMap) hinj

/-- Over any field `F`, if `Fintype.card E ≤ 2 * i` and `i ≤ Fintype.card E`, the normalized up
operator `booleanNormUpMap F E i` is not injective. -/
theorem not_injective_booleanNormUpMap (h2i : Fintype.card E ≤ 2 * i) (hi : i ≤ Fintype.card E) :
    ¬ Function.Injective (booleanNormUpMap F E i) := fun hinj ↦
  (choose_succ_lt_choose h2i hi).not_ge <| by
    simpa [finrank_sizedSubset_finsupp] using
      LinearMap.finrank_le_finrank_of_injective (f := (booleanNormUpMap F E i).toLinearMap) hinj

end AnyField

section CharZeroIff

variable {F : Type*} [Field F] [CharZero F] {E : Type*} [Fintype E] {i : ℕ}

/-- Sharp injectivity characterization for `booleanUpMap` over a characteristic-zero field: for
`i ≤ Fintype.card E`, `booleanUpMap F E i` is injective if and only if `2 * i < Fintype.card E`. -/
theorem booleanUpMap_injective_iff (hi : i ≤ Fintype.card E) :
    Function.Injective (booleanUpMap F E i) ↔ 2 * i < Fintype.card E :=
  ⟨fun hinj ↦ by by_contra hle; exact not_injective_booleanUpMap (not_lt.mp hle) hi hinj,
    booleanUpMap_injective⟩

/-- Sharp injectivity characterization for `booleanNormUpMap` over a characteristic-zero field: for
`i ≤ Fintype.card E`, `booleanNormUpMap F E i` is injective if and only if
`2 * i < Fintype.card E`. -/
theorem booleanNormUpMap_injective_iff (hi : i ≤ Fintype.card E) :
    Function.Injective (booleanNormUpMap F E i) ↔ 2 * i < Fintype.card E :=
  ⟨fun hinj ↦ by by_contra hle; exact not_injective_booleanNormUpMap (not_lt.mp hle) hi hinj,
    booleanNormUpMap_injective⟩

end CharZeroIff

/-- Explicit nonzero vector `[{0}] - [{1}]` in the kernel of `booleanNormUpMap ℚ (Fin 2) 1` at the
middle-degree threshold `2 * 1 = Fintype.card (Fin 2)`. -/
noncomputable def finTwoKernelWitness : SizedSubset (Fin 2) 1 →₀ ℚ :=
  Finsupp.single ⟨{0}, card_singleton 0⟩ 1 - Finsupp.single ⟨{1}, card_singleton 1⟩ 1

theorem finTwoKernelWitness_def :
    finTwoKernelWitness =
      Finsupp.single (⟨{0}, card_singleton 0⟩ : SizedSubset (Fin 2) 1) (1 : ℚ) -
        Finsupp.single ⟨{1}, card_singleton 1⟩ 1 := (rfl)

/-- The explicit witness `[{0}] - [{1}]` in `SizedSubset (Fin 2) 1 →₀ ℚ` is nonzero. -/
theorem finTwoKernelWitness_ne_zero : finTwoKernelWitness ≠ 0 := by
  intro h
  have heval : finTwoKernelWitness ⟨{0}, card_singleton 0⟩ = 0 := by rw [h, Finsupp.zero_apply]
  have hne :
      (⟨{0}, card_singleton 0⟩ : SizedSubset (Fin 2) 1) ≠ ⟨{1}, card_singleton 1⟩ := by decide
  rw [finTwoKernelWitness_def, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, sub_zero] at heval
  exact one_ne_zero heval

/-- The explicit witness `[{0}] - [{1}]` lies in the kernel of `booleanNormUpMap ℚ (Fin 2) 1`. -/
@[grind =] theorem booleanNormUpMap_finTwoKernelWitness :
    booleanNormUpMap ℚ (Fin 2) 1 finTwoKernelWitness = 0 := by
  ext T
  have hT : T.1 = _root_.Finset.univ := eq_univ_of_card T.1 T.2
  rw [finTwoKernelWitness_def, map_sub, Finsupp.sub_apply,
    booleanNormUpMap_single_apply_of_subset (hT ▸ subset_univ _),
    booleanNormUpMap_single_apply_of_subset (hT ▸ subset_univ _), sub_self, Finsupp.zero_apply]

/-- At `E = Fin 2`, `i = 1`, and `F = ℚ`, the difference `[{0}] - [{1}]` is a nonzero element in
the kernel of `booleanNormUpMap ℚ (Fin 2) 1`. -/
theorem booleanNormUpMap_fin_two_sub_single_eq_zero :
    booleanNormUpMap ℚ (Fin 2) 1
        (Finsupp.single ⟨{0}, by decide⟩ 1 - Finsupp.single ⟨{1}, by decide⟩ 1) = 0 ∧
      (Finsupp.single (⟨{0}, by decide⟩ : SizedSubset (Fin 2) 1) (1 : ℚ) -
        Finsupp.single ⟨{1}, by decide⟩ 1) ≠ 0 :=
  ⟨booleanNormUpMap_finTwoKernelWitness, finTwoKernelWitness_ne_zero⟩

end Sharpness

end Representation

end PaperLib
