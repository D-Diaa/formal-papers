module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.CHyperideal

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Hyperideal Expansions and $\delta$-Primary $\mathbf{C}$-Hyperideals

This module develops hyperideal expansions `HyperidealExpansion α` on posets (and in particular on
the complete lattice `CHyperideal R` of $\mathbf{C}$-hyperideals of a multiplicative hyperring)
together with $\delta$-primary $\mathbf{C}$-hyperideals and $(\delta, \gamma)$-homomorphisms on top
of `PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.CHyperideal`, under standard Lean
axioms:

1. **Hyperideal expansions (`HyperidealExpansion`)**: extensive (`I ≤ δ I`) and monotone endomaps
   with `FunLike`, pointwise partial order (`δ ≤ γ ↔ ∀ I, δ I ≤ γ I`), and standard constructions
   `idExpansion`, `supExpansion`, `cRadicalExpansion`, `colonExpansion`, `quotientExpansion`, and
   `prodExpansion` (plus `IsProdExpansion`).
2. **Intersection preservation (`IsInterPreserving`)**: binary and finite-intersection
   preservation (`finset_inf'`, `finset_inf`), verified for `idExpansion`, `supExpansion` on
   distributive lattices, `cRadicalExpansion`, `colonExpansion`, and `quotientExpansion` (when the
   base expansion is intersection-preserving).
3. **$\delta$-primary $\mathbf{C}$-hyperideals and $(\delta, \gamma)$-homomorphisms**:
   `CHyperideal.IsDeltaPrimary` (unifying prime $\mathbf{C}$-hyperideals via `idExpansion` and
   primary $\mathbf{C}$-hyperideals via `cRadicalExpansion`, and monotone in `δ`), together with
   `CHyperideal.IsDeltaGammaHom`, quotient compatibility `CHyperideal.IsDeltaGammaHom.mkHom`,
   pushforward compatibility `CHyperideal.IsDeltaGammaHom.map_apply`, contraction and pushforward
   preservation of $\delta$-primality, and the quotient correspondence
   `CHyperideal.isDeltaPrimary_quotientExpansion_map_iff`.

## Main definitions

- `PaperLib.Hyperring.HyperidealExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.instFunLike`,
  `PaperLib.Hyperring.HyperidealExpansion.instPartialOrder`: hyperideal expansions on posets,
  `FunLike` coercion, and pointwise partial order.
- `PaperLib.Hyperring.HyperidealExpansion.idExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.supExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.cRadicalExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.colonExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.quotientExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.prodExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.IsProdExpansion`: standard hyperideal expansions and
  product expansion predicate.
- `PaperLib.Hyperring.HyperidealExpansion.IsInterPreserving`: intersection-preserving hyperideal
  expansions.
- `PaperLib.Hyperring.CHyperideal.IsDeltaPrimary`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom`: $\delta$-primary $\mathbf{C}$-hyperideals and
  $(\delta, \gamma)$-homomorphisms.

## Main results

- `PaperLib.Hyperring.HyperidealExpansion.apply_mono`,
  `PaperLib.Hyperring.HyperidealExpansion.apply_top`,
  `PaperLib.Hyperring.HyperidealExpansion.idExpansion_le`,
  `PaperLib.Hyperring.HyperidealExpansion.supExpansion_mono`: monotonicity, top-fixing, and order
  comparisons for expansions.
- `PaperLib.Hyperring.HyperidealExpansion.quotientExpansion_apply_map`,
  `PaperLib.Hyperring.HyperidealExpansion.comap_mkHom_quotientExpansion`,
  `PaperLib.Hyperring.HyperidealExpansion.map_fstGoodHom_prod`,
  `PaperLib.Hyperring.HyperidealExpansion.map_sndGoodHom_prod`,
  `PaperLib.Hyperring.HyperidealExpansion.prodExpansion_apply_prod`,
  `PaperLib.Hyperring.HyperidealExpansion.prodExpansion_isProdExpansion`: quotient and direct
  product expansion formulas.
- `PaperLib.Hyperring.HyperidealExpansion.IsInterPreserving.finset_inf'`,
  `PaperLib.Hyperring.HyperidealExpansion.IsInterPreserving.finset_inf`,
  `PaperLib.Hyperring.HyperidealExpansion.idExpansion_isInterPreserving`,
  `PaperLib.Hyperring.HyperidealExpansion.supExpansion_isInterPreserving`,
  `PaperLib.Hyperring.HyperidealExpansion.cRadicalExpansion_isInterPreserving`,
  `PaperLib.Hyperring.HyperidealExpansion.colonExpansion_isInterPreserving`,
  `PaperLib.Hyperring.HyperidealExpansion.IsInterPreserving.quotientExpansion`: finite-meet
  preservation for standard and quotient expansions.
- `PaperLib.Hyperring.CHyperideal.IsDeltaPrimary.ne_top`,
  `PaperLib.Hyperring.CHyperideal.isDeltaPrimary_idExpansion_iff`,
  `PaperLib.Hyperring.CHyperideal.isDeltaPrimary_cRadicalExpansion_of_isPrimary`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaPrimary.mono_expansion`: specialization and monotonicity
  of $\delta$-primary $\mathbf{C}$-hyperideals.
- `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom.mkHom`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom.map_apply`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom.comap_isDeltaPrimary`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom.comap_isDeltaPrimary_of_surjective`,
  `PaperLib.Hyperring.CHyperideal.IsDeltaGammaHom.map_isDeltaPrimary`,
  `PaperLib.Hyperring.CHyperideal.isDeltaPrimary_quotientExpansion_map_iff`: pullback, pushforward,
  and quotient correspondence for $\delta$-primary $\mathbf{C}$-hyperideals.

## References

- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- A. Jaber, *Properties of $\phi$-$\delta$-primary and $2$-absorbing $\delta$-primary ideals of
  commutative rings*, Asian-Eur. J. Math. **13** (2020), no. 1, 2050026,
  `doi:10.1142/s1793557120500266`.
-/

public section

namespace PaperLib.Hyperring

/-- A hyperideal expansion on a poset `α` is an extensive (`I ≤ δ I`) and monotone
(`I ≤ J → δ I ≤ δ J`) endomap `δ : α → α`. -/
@[ext] structure HyperidealExpansion (α : Type*) [PartialOrder α] where
  /-- Underlying endomap `α → α`. -/
  toFun : α → α
  /-- Extensivity: `I ≤ toFun I` for all `I : α`. -/
  le_apply' : ∀ I : α, I ≤ toFun I
  /-- Monotonicity: `I ≤ J → toFun I ≤ toFun J`. -/
  mono' : Monotone toFun

namespace HyperidealExpansion

section Basic
variable {α : Type*} [PartialOrder α]

/-- `FunLike` coercion on `HyperidealExpansion α`. -/
instance instFunLike : FunLike (HyperidealExpansion α) α α where
  coe δ := δ.toFun
  coe_injective δ γ h := by cases δ; cases γ; congr

@[simp, grind =] theorem coe_toFun (δ : HyperidealExpansion α) : δ.toFun = ⇑δ := by rfl

@[simp, grind =] theorem mk_apply (f : α → α) (hle : ∀ I : α, I ≤ f I) (hmono : Monotone f)
    (I : α) :
    ({ toFun := f, le_apply' := hle, mono' := hmono } : HyperidealExpansion α) I = f I := by rfl

/-- Extensivity of a hyperideal expansion: `I ≤ δ I`. -/
theorem le_apply (δ : HyperidealExpansion α) (I : α) : I ≤ δ I := δ.le_apply' I

/-- Monotonicity of a hyperideal expansion: `Monotone δ`. -/
theorem mono (δ : HyperidealExpansion α) : Monotone δ := δ.mono'

/-- Pointwise partial order on `HyperidealExpansion α` (`δ ≤ γ ↔ ∀ I, δ I ≤ γ I`). -/
instance instPartialOrder : PartialOrder (HyperidealExpansion α) where
  le δ γ := ∀ I : α, δ I ≤ γ I
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ I := (h₁ I).trans (h₂ I)
  le_antisymm _ _ h₁ h₂ := HyperidealExpansion.ext (funext fun I ↦ le_antisymm (h₁ I) (h₂ I))

/-- Pointwise order characterization on `HyperidealExpansion α`. -/
lemma le_def {δ γ : HyperidealExpansion α} : δ ≤ γ ↔ ∀ I : α, δ I ≤ γ I := by rfl

/-- Joint monotonicity of evaluation in the expansion and argument:
`δ ≤ γ → I ≤ J → δ I ≤ γ J`. -/
@[mono] theorem apply_mono {δ γ : HyperidealExpansion α} {I J : α} (hδγ : δ ≤ γ) (hIJ : I ≤ J) :
    δ I ≤ γ J :=
  (δ.mono hIJ).trans (hδγ J)

/-- Every hyperideal expansion fixes `⊤` when `α` has a greatest element. -/
@[simp, grind =] theorem apply_top [OrderTop α] (δ : HyperidealExpansion α) : δ ⊤ = ⊤ :=
  le_antisymm le_top (δ.le_apply ⊤)

end Basic

section IdExpansion

/-- The identity hyperideal expansion `I ↦ I`. -/
def idExpansion (α : Type*) [PartialOrder α] : HyperidealExpansion α where
  toFun I := I
  le_apply' _ := le_rfl
  mono' _ _ h := h

/-- Definitional unfolding of `idExpansion`. -/
lemma idExpansion_def (α : Type*) [PartialOrder α] :
    idExpansion α = ⟨fun I ↦ I, fun _ ↦ le_rfl, fun _ _ h ↦ h⟩ := by rfl

@[simp, grind =] theorem idExpansion_apply {α : Type*} [PartialOrder α] (I : α) :
    idExpansion α I = I := by rfl

/-- `idExpansion α` is the least hyperideal expansion on `α`. -/
theorem idExpansion_le {α : Type*} [PartialOrder α] (δ : HyperidealExpansion α) :
    idExpansion α ≤ δ :=
  fun I ↦ δ.le_apply I

end IdExpansion

section SupExpansion
variable {α : Type*} [SemilatticeSup α]

/-- The join expansion `I ↦ I ⊔ K` in a join-semilattice. -/
def supExpansion (K : α) : HyperidealExpansion α where
  toFun I := I ⊔ K
  le_apply' _ := le_sup_left
  mono' _ _ h := sup_le_sup_right h K

/-- Definitional unfolding of `supExpansion`. -/
lemma supExpansion_def (K : α) :
    supExpansion K = ⟨fun I ↦ I ⊔ K, fun _ ↦ le_sup_left, fun _ _ h ↦ sup_le_sup_right h K⟩ := by
  rfl

@[simp, grind =] theorem supExpansion_apply (K I : α) : supExpansion K I = I ⊔ K := by rfl

/-- Monotonicity of `supExpansion` in the parameter `K`. -/
theorem supExpansion_mono {K₁ K₂ : α} (h : K₁ ≤ K₂) : supExpansion K₁ ≤ supExpansion K₂ :=
  fun I ↦ sup_le_sup_left h I

end SupExpansion

section RadicalExpansion

/-- The prime-radical expansion `I ↦ √I` (`CHyperideal.cRadical I`) on `CHyperideal R`. -/
def cRadicalExpansion (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] :
    HyperidealExpansion (CHyperideal R) where
  toFun := CHyperideal.cRadical
  le_apply' := CHyperideal.le_cRadical
  mono' _ _ := CHyperideal.cRadical_mono

/-- Definitional unfolding of `cRadicalExpansion`. -/
lemma cRadicalExpansion_def (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] :
    cRadicalExpansion R =
      ⟨CHyperideal.cRadical, CHyperideal.le_cRadical, fun _ _ ↦ CHyperideal.cRadical_mono⟩ := by
  rfl

@[simp, grind =] theorem cRadicalExpansion_apply {R : Type*} [AddCommGroup R]
    [MultiplicativeHyperring R]
    (I : CHyperideal R) :
    cRadicalExpansion R I = CHyperideal.cRadical I := by rfl

end RadicalExpansion

section ColonExpansion

/-- The colon expansion `I ↦ (I : K)` (`I.colonSet (K : Set R)`) on `CHyperideal R`. -/
def colonExpansion (R : Type*) [AddCommGroup R] [CommMultiplicativeHyperring R] (K : CHyperideal R)
    :
    HyperidealExpansion (CHyperideal R) where
  toFun I := I.colonSet (K : Set R)
  le_apply' I := I.le_colonSet (K : Set R)
  mono' _ _ h := CHyperideal.colonSet_mono_left h (K : Set R)

/-- Definitional unfolding of `colonExpansion`. -/
lemma colonExpansion_def (R : Type*) [AddCommGroup R] [CommMultiplicativeHyperring R] (K :
    CHyperideal R) :
    colonExpansion R K = ⟨fun I ↦ I.colonSet (K : Set R), fun I ↦ I.le_colonSet (K : Set R),
      fun _ _ h ↦ CHyperideal.colonSet_mono_left h (K : Set R)⟩ := by rfl

@[simp, grind =] theorem colonExpansion_apply {R : Type*} [AddCommGroup R]
    [CommMultiplicativeHyperring R]
    (K I : CHyperideal R) :
    colonExpansion R K I = I.colonSet (K : Set R) := by rfl

end ColonExpansion

section QuotientExpansion
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

private lemma mem_map_of_mem {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] (f : HyperringGoodHom R₁ R₂) {I : CHyperideal R₁}
    {x : R₁} (hx : x ∈ I) : f x ∈ CHyperideal.map f I := by
  rw [CHyperideal.map_def]
  exact CHyperideal.subset_cSpan ⟨x, hx, rfl⟩

private lemma le_comap_mkHom (I : CHyperideal R)
    (K : CHyperideal (QuotHyperring I.toHyperideal)) :
    I ≤ CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K := by
  intro x hx
  rw [CHyperideal.mem_comap, QuotHyperring.coe_mkHom, QuotHyperring.of_eq_zero_iff.mpr hx]
  exact K.zero_mem

/-- Induced hyperideal expansion on the quotient `QuotHyperring I.toHyperideal`, defined by
`K ↦ map (QuotHyperring.mkHom I.toHyperideal) (δ (comap (QuotHyperring.mkHom I.toHyperideal) K))`.
-/
def quotientExpansion (I : CHyperideal R) (δ : HyperidealExpansion (CHyperideal R)) :
    HyperidealExpansion (CHyperideal (QuotHyperring I.toHyperideal)) where
  toFun K := CHyperideal.map (QuotHyperring.mkHom I.toHyperideal)
    (δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K))
  le_apply' K := by
    calc K = CHyperideal.map (QuotHyperring.mkHom I.toHyperideal)
            (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K) :=
        (CHyperideal.map_comap_of_surjective (QuotHyperring.mkHom_surjective _) K).symm
      _ ≤ CHyperideal.map (QuotHyperring.mkHom I.toHyperideal)
            (δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K)) :=
        CHyperideal.map_mono (QuotHyperring.mkHom I.toHyperideal)
          (δ.le_apply (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K))
  mono' _ _ h :=
    CHyperideal.map_mono (QuotHyperring.mkHom I.toHyperideal)
      (δ.mono ((CHyperideal.gc_map_comap (QuotHyperring.mkHom I.toHyperideal)).monotone_u h))

@[simp, grind =] theorem quotientExpansion_apply (I : CHyperideal R)
    (δ : HyperidealExpansion (CHyperideal R)) (K : CHyperideal (QuotHyperring I.toHyperideal)) :
    quotientExpansion I δ K =
      CHyperideal.map (QuotHyperring.mkHom I.toHyperideal)
        (δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K)) := by rfl

/-- Evaluation of `quotientExpansion I δ` on the image of a **C**-hyperideal `J ≥ I`. -/
theorem quotientExpansion_apply_map {I J : CHyperideal R}
    (δ : HyperidealExpansion (CHyperideal R)) (hIJ : I ≤ J) :
    quotientExpansion I δ (CHyperideal.map (QuotHyperring.mkHom I.toHyperideal) J) =
      CHyperideal.map (QuotHyperring.mkHom I.toHyperideal) (δ J) := by
  have hker : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆ J :=
    fun _ hx ↦ hIJ (QuotHyperring.of_eq_zero_iff.mp hx)
  rw [quotientExpansion_apply,
    CHyperideal.comap_map_of_ker_le (QuotHyperring.mkHom_surjective _) hker]

/-- Contraction along `QuotHyperring.mkHom` intertwines `quotientExpansion I δ` with `δ`. -/
theorem comap_mkHom_quotientExpansion (I : CHyperideal R)
    (δ : HyperidealExpansion (CHyperideal R)) (K : CHyperideal (QuotHyperring I.toHyperideal)) :
    CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) (quotientExpansion I δ K) =
      δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K) := by
  have hker : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆
      δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K) := fun _ hx ↦
    δ.le_apply _ (le_comap_mkHom I K (QuotHyperring.of_eq_zero_iff.mp hx))
  rw [quotientExpansion_apply,
    CHyperideal.comap_map_of_ker_le (QuotHyperring.mkHom_surjective _) hker]

end QuotientExpansion

section ProdExpansion
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]

/-- Pushforward of a product **C**-hyperideal `I₁ × I₂` along the first projection recovers
`I₁`. -/
@[simp, grind =] theorem map_fstGoodHom_prod (I₁ : CHyperideal R₁) (I₂ : CHyperideal R₂) :
    CHyperideal.map Prod.fstGoodHom (CHyperideal.prod I₁ I₂) = I₁ := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [CHyperideal.map_def, CHyperideal.cSpan_le, Set.image_subset_iff]
    intro p hp
    rw [Set.mem_preimage, SetLike.mem_coe, Prod.fstGoodHom_apply]
    exact (CHyperideal.mem_prod_iff.mp hp).1
  · have hmem : Prod.fstGoodHom (x, (0 : R₂)) ∈ CHyperideal.map Prod.fstGoodHom (CHyperideal.prod I₁
  I₂) :=
      mem_map_of_mem Prod.fstGoodHom (CHyperideal.mem_prod_iff.mpr ⟨hx, I₂.zero_mem⟩)
    rwa [Prod.fstGoodHom_apply] at hmem

/-- Pushforward of a product **C**-hyperideal `I₁ × I₂` along the second projection recovers
`I₂`. -/
@[simp, grind =] theorem map_sndGoodHom_prod (I₁ : CHyperideal R₁) (I₂ : CHyperideal R₂) :
    CHyperideal.map Prod.sndGoodHom (CHyperideal.prod I₁ I₂) = I₂ := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [CHyperideal.map_def, CHyperideal.cSpan_le, Set.image_subset_iff]
    intro p hp
    rw [Set.mem_preimage, SetLike.mem_coe, Prod.sndGoodHom_apply]
    exact (CHyperideal.mem_prod_iff.mp hp).2
  · have hmem : Prod.sndGoodHom ((0 : R₁), y) ∈ CHyperideal.map Prod.sndGoodHom (CHyperideal.prod I₁
  I₂) :=
      mem_map_of_mem Prod.sndGoodHom (CHyperideal.mem_prod_iff.mpr ⟨I₁.zero_mem, hy⟩)
    rwa [Prod.sndGoodHom_apply] at hmem

private lemma prodExpansion_le_apply (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) (K : CHyperideal (R₁ × R₂)) :
    K ≤ CHyperideal.prod (δ₁ (CHyperideal.map Prod.fstGoodHom K))
      (δ₂ (CHyperideal.map Prod.sndGoodHom K)) := by
  intro p hp
  rw [CHyperideal.mem_prod_iff]
  have h1 : p.1 ∈ CHyperideal.map Prod.fstGoodHom K := by
    simpa only [Prod.fstGoodHom_apply] using mem_map_of_mem Prod.fstGoodHom hp
  have h2 : p.2 ∈ CHyperideal.map Prod.sndGoodHom K := by
    simpa only [Prod.sndGoodHom_apply] using mem_map_of_mem Prod.sndGoodHom hp
  exact ⟨δ₁.le_apply _ h1, δ₂.le_apply _ h2⟩

private lemma prodExpansion_mono (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) {K₁ K₂ : CHyperideal (R₁ × R₂)} (h : K₁ ≤ K₂) :
    CHyperideal.prod (δ₁ (CHyperideal.map Prod.fstGoodHom K₁))
      (δ₂ (CHyperideal.map Prod.sndGoodHom K₁)) ≤
      CHyperideal.prod (δ₁ (CHyperideal.map Prod.fstGoodHom K₂))
        (δ₂ (CHyperideal.map Prod.sndGoodHom K₂)) := by
  intro p hp
  rw [CHyperideal.mem_prod_iff] at hp ⊢
  exact ⟨δ₁.mono (CHyperideal.map_mono Prod.fstGoodHom h) hp.1,
    δ₂.mono (CHyperideal.map_mono Prod.sndGoodHom h) hp.2⟩

/-- Product hyperideal expansion on `CHyperideal (R₁ × R₂)` induced by expansions `δ₁` on
`CHyperideal R₁` and `δ₂` on `CHyperideal R₂`. -/
def prodExpansion (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) :
    HyperidealExpansion (CHyperideal (R₁ × R₂)) where
  toFun K := CHyperideal.prod
    (δ₁ (CHyperideal.map Prod.fstGoodHom K))
    (δ₂ (CHyperideal.map Prod.sndGoodHom K))
  le_apply' := prodExpansion_le_apply δ₁ δ₂
  mono' _ _ := prodExpansion_mono δ₁ δ₂

/-- Evaluation formula for `prodExpansion δ₁ δ₂`. -/
theorem prodExpansion_apply (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) (K : CHyperideal (R₁ × R₂)) :
    prodExpansion δ₁ δ₂ K = CHyperideal.prod
      (δ₁ (CHyperideal.map Prod.fstGoodHom K))
      (δ₂ (CHyperideal.map Prod.sndGoodHom K)) := by rfl

/-- On product **C**-hyperideals `I₁ × I₂`, `prodExpansion δ₁ δ₂` evaluates componentwise as
`δ₁ I₁ × δ₂ I₂`. -/
@[simp, grind =] theorem prodExpansion_apply_prod (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) (I₁ : CHyperideal R₁) (I₂ : CHyperideal R₂) :
    prodExpansion δ₁ δ₂ (CHyperideal.prod I₁ I₂) = CHyperideal.prod (δ₁ I₁) (δ₂ I₂) := by
  rw [prodExpansion_apply, map_fstGoodHom_prod, map_sndGoodHom_prod]

/-- Predicate expressing that `δProd` acts componentwise on product **C**-hyperideals as
`δProd (I₁ × I₂) = δ₁ I₁ × δ₂ I₂`. -/
def IsProdExpansion (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂))
    (δProd : HyperidealExpansion (CHyperideal (R₁ × R₂))) : Prop :=
  ∀ I₁ I₂, δProd (CHyperideal.prod I₁ I₂) = CHyperideal.prod (δ₁ I₁) (δ₂ I₂)

/-- Definitional unfolding of `IsProdExpansion`. -/
lemma isProdExpansion_def (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂))
    (δProd : HyperidealExpansion (CHyperideal (R₁ × R₂))) :
    IsProdExpansion δ₁ δ₂ δProd =
      ∀ I₁ I₂, δProd (CHyperideal.prod I₁ I₂) = CHyperideal.prod (δ₁ I₁) (δ₂ I₂) := by rfl

@[grind =] theorem isProdExpansion_iff (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂))
    (δProd : HyperidealExpansion (CHyperideal (R₁ × R₂))) :
    IsProdExpansion δ₁ δ₂ δProd ↔
      ∀ I₁ I₂, δProd (CHyperideal.prod I₁ I₂) = CHyperideal.prod (δ₁ I₁) (δ₂ I₂) := by rfl

/-- `prodExpansion δ₁ δ₂` is a product expansion of `δ₁` and `δ₂`. -/
@[simp] theorem prodExpansion_isProdExpansion (δ₁ : HyperidealExpansion (CHyperideal R₁))
    (δ₂ : HyperidealExpansion (CHyperideal R₂)) :
    IsProdExpansion δ₁ δ₂ (prodExpansion δ₁ δ₂) :=
  fun I₁ I₂ ↦ prodExpansion_apply_prod δ₁ δ₂ I₁ I₂

end ProdExpansion

section InterPreserving

/-- A hyperideal expansion `δ` is intersection-preserving if `δ (I ⊓ J) = δ I ⊓ δ J` for all
`I, J : α`. -/
def IsInterPreserving {α : Type*} [SemilatticeInf α] (δ : HyperidealExpansion α) : Prop :=
  ∀ I J : α, δ (I ⊓ J) = δ I ⊓ δ J

/-- Definitional unfolding of `IsInterPreserving`. -/
lemma isInterPreserving_def {α : Type*} [SemilatticeInf α] (δ : HyperidealExpansion α) :
    δ.IsInterPreserving = ∀ I J : α, δ (I ⊓ J) = δ I ⊓ δ J := by rfl

@[grind =] theorem isInterPreserving_iff {α : Type*} [SemilatticeInf α]
    {δ : HyperidealExpansion α} :
    δ.IsInterPreserving ↔ ∀ I J : α, δ (I ⊓ J) = δ I ⊓ δ J := by rfl

/-- Binary meet preservation for an intersection-preserving expansion. -/
theorem IsInterPreserving.apply_inf {α : Type*} [SemilatticeInf α]
    {δ : HyperidealExpansion α} (hδ : δ.IsInterPreserving) (I J : α) :
    δ (I ⊓ J) = δ I ⊓ δ J := hδ I J

/-- Nonempty finite meet preservation for an intersection-preserving expansion. -/
theorem IsInterPreserving.finset_inf' {α ι : Type*} [SemilatticeInf α]
    {δ : HyperidealExpansion α} (hδ : δ.IsInterPreserving) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → α) :
    δ (s.inf' hs f) = s.inf' hs fun i ↦ δ (f i) :=
  Finset.apply_inf'_eq_inf'_comp hs δ hδ

/-- Arbitrary finite meet preservation for an intersection-preserving expansion when `α` has a
greatest element. -/
theorem IsInterPreserving.finset_inf {α ι : Type*} [SemilatticeInf α] [OrderTop α]
    {δ : HyperidealExpansion α} (hδ : δ.IsInterPreserving) (s : Finset ι) (f : ι → α) :
    δ (s.inf f) = s.inf fun i ↦ δ (f i) :=
  Finset.apply_inf_eq_inf_comp δ hδ δ.apply_top

/-- `idExpansion` is intersection-preserving. -/
theorem idExpansion_isInterPreserving (α : Type*) [SemilatticeInf α] :
    (idExpansion α).IsInterPreserving := fun _ _ ↦ rfl

/-- `supExpansion K` is intersection-preserving in any distributive lattice. -/
theorem supExpansion_isInterPreserving {α : Type*} [DistribLattice α] (K : α) :
    (supExpansion K).IsInterPreserving := fun I J ↦ sup_inf_right I J K

/-- `cRadicalExpansion R` is intersection-preserving on `CHyperideal R`. -/
theorem cRadicalExpansion_isInterPreserving (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R]
    :
    (cRadicalExpansion R).IsInterPreserving := by
  intro I J
  refine le_antisymm (le_inf ((cRadicalExpansion R).mono inf_le_left)
    ((cRadicalExpansion R).mono inf_le_right)) fun x hx ↦ ?_
  rw [cRadicalExpansion_apply, CHyperideal.mem_inf] at hx
  rw [cRadicalExpansion_apply, CHyperideal.mem_cRadical_iff]
  intro P hP hIJ
  have hIJ_or : I ≤ P ∨ J ≤ P := by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hIP, hJP⟩
    have ha_ex : ∃ a ∈ I, a ∉ P := by by_contra h; push Not at h; exact hIP h
    have hb_ex : ∃ b ∈ J, b ∉ P := by by_contra h; push Not at h; exact hJP h
    rcases ha_ex with ⟨a, haI, haP⟩
    rcases hb_ex with ⟨b, hbJ, hbP⟩
    have hab : HyperMul.hmul a b ⊆ ((I ⊓ J : CHyperideal R) : Set R) :=
      Set.subset_inter (I.hmul_subset_right haI b) (J.hmul_subset_left a hbJ)
    rcases hP.mem_or_mem (hab.trans hIJ) with ha | hb
    · exact haP ha
    · exact hbP hb
  exact hIJ_or.elim
    (fun hIP ↦ (CHyperideal.mem_cRadical_iff.mp hx.1) P hP hIP)
    (fun hJP ↦ (CHyperideal.mem_cRadical_iff.mp hx.2) P hP hJP)

/-- `colonExpansion R K` is intersection-preserving on `CHyperideal R`. -/
theorem colonExpansion_isInterPreserving (R : Type*) [AddCommGroup R] [CommMultiplicativeHyperring
    R]
    (K : CHyperideal R) : (colonExpansion R K).IsInterPreserving := by
  intro I J
  apply SetLike.ext
  intro x
  simp only [colonExpansion_apply, CHyperideal.mem_colonSet_iff, CHyperideal.mem_inf,
    CHyperideal.coe_inf, Set.subset_inter_iff]
  exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ ⟨h₁ s hs, h₂ s hs⟩⟩

private lemma map_inf_of_ker_le {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] {f : HyperringGoodHom R₁ R₂}
    (hsurj : Function.Surjective f) {A B : CHyperideal R₁}
    (hkerA : (f.toAddMonoidHom.ker : Set R₁) ⊆ A)
    (hkerB : (f.toAddMonoidHom.ker : Set R₁) ⊆ B) :
    CHyperideal.map f (A ⊓ B) = CHyperideal.map f A ⊓ CHyperideal.map f B := by
  refine le_antisymm
    (le_inf (CHyperideal.map_mono f inf_le_left) (CHyperideal.map_mono f inf_le_right)) ?_
  let K : CHyperideal R₂ := CHyperideal.map f A ⊓ CHyperideal.map f B
  have hK : K ≤ CHyperideal.map f (CHyperideal.comap f K) :=
    (CHyperideal.map_comap_of_surjective hsurj K).ge
  have hcom : CHyperideal.comap f K ≤ A ⊓ B := by
    refine le_inf ?_ ?_
    · calc CHyperideal.comap f K ≤ CHyperideal.comap f (CHyperideal.map f A) :=
          (CHyperideal.gc_map_comap f).monotone_u inf_le_left
        _ = A := CHyperideal.comap_map_of_ker_le hsurj hkerA
    · calc CHyperideal.comap f K ≤ CHyperideal.comap f (CHyperideal.map f B) :=
          (CHyperideal.gc_map_comap f).monotone_u inf_le_right
        _ = B := CHyperideal.comap_map_of_ker_le hsurj hkerB
  exact hK.trans (CHyperideal.map_mono f hcom)

/-- Quotient expansions preserve intersection preservation. -/
theorem IsInterPreserving.quotientExpansion {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]
    {I : CHyperideal R} {δ : HyperidealExpansion (CHyperideal R)} (hδ : δ.IsInterPreserving) :
    (quotientExpansion I δ).IsInterPreserving := by
  intro K₁ K₂
  have hcom : CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) (K₁ ⊓ K₂) =
      CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K₁ ⊓
        CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K₂ :=
    SetLike.ext fun x ↦ by simp only [CHyperideal.mem_comap, CHyperideal.mem_inf]
  have hker1 : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆
      δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K₁) := fun _ hx ↦
    δ.le_apply _ (le_comap_mkHom I K₁ (QuotHyperring.of_eq_zero_iff.mp hx))
  have hker2 : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆
      δ (CHyperideal.comap (QuotHyperring.mkHom I.toHyperideal) K₂) := fun _ hx ↦
    δ.le_apply _ (le_comap_mkHom I K₂ (QuotHyperring.of_eq_zero_iff.mp hx))
  rw [quotientExpansion_apply, quotientExpansion_apply, quotientExpansion_apply, hcom,
    hδ.apply_inf]
  exact map_inf_of_ker_le (QuotHyperring.mkHom_surjective _) hker1 hker2

end InterPreserving
end HyperidealExpansion

namespace CHyperideal

section DeltaPrimary
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- Given a hyperideal expansion `δ` on `CHyperideal R`, a proper **C**-hyperideal `I` is
`δ`-primary if `x ∘ y ⊆ I` implies `x ∈ I` or `y ∈ δ I`. -/
def IsDeltaPrimary (δ : HyperidealExpansion (CHyperideal R)) (I : CHyperideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (I : Set R) → x ∈ I ∨ y ∈ δ I

/-- Definitional unfolding of `CHyperideal.IsDeltaPrimary`. -/
lemma isDeltaPrimary_def (δ : HyperidealExpansion (CHyperideal R)) (I : CHyperideal R) :
    IsDeltaPrimary δ I =
      (I ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (I : Set R) → x ∈ I ∨ y ∈ δ I) := by rfl

@[grind =] theorem isDeltaPrimary_iff {δ : HyperidealExpansion (CHyperideal R)}
    {I : CHyperideal R} :
    IsDeltaPrimary δ I ↔
      I ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (I : Set R) → x ∈ I ∨ y ∈ δ I := by rfl

/-- Every `δ`-primary **C**-hyperideal is proper (`I ≠ ⊤`). -/
theorem IsDeltaPrimary.ne_top {δ : HyperidealExpansion (CHyperideal R)} {I : CHyperideal R}
    (h : IsDeltaPrimary δ I) : I ≠ ⊤ := h.1

/-- An `idExpansion`-primary **C**-hyperideal is precisely a prime **C**-hyperideal. -/
theorem isDeltaPrimary_idExpansion_iff {I : CHyperideal R} :
    IsDeltaPrimary (HyperidealExpansion.idExpansion (CHyperideal R)) I ↔ I.IsPrime := by
  simp only [isDeltaPrimary_iff, isPrime_iff, HyperidealExpansion.idExpansion_apply]

/-- Every primary **C**-hyperideal is `cRadicalExpansion`-primary. -/
theorem isDeltaPrimary_cRadicalExpansion_of_isPrimary {Q : CHyperideal R} (hQ : Q.IsPrimary) :
    IsDeltaPrimary (HyperidealExpansion.cRadicalExpansion R) Q :=
  let h := isPrimary_iff.mp hQ
  ⟨h.2.1, fun x y hxy ↦ h.2.2 x y hxy⟩

/-- If `δ ≤ γ`, then every `δ`-primary **C**-hyperideal is `γ`-primary. -/
theorem IsDeltaPrimary.mono_expansion {δ γ : HyperidealExpansion (CHyperideal R)}
    {I : CHyperideal R} (h : IsDeltaPrimary δ I) (hle : δ ≤ γ) : IsDeltaPrimary γ I :=
  ⟨h.1, fun x y hxy ↦ (h.2 x y hxy).imp_right fun hy ↦ hle I hy⟩

end DeltaPrimary

section DeltaGammaHom
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]

/-- A good homomorphism `f : HyperringGoodHom R₁ R₂` is a `(δ, γ)`-homomorphism if
`δ (comap f J) = comap f (γ J)` for every `J : CHyperideal R₂`. -/
def IsDeltaGammaHom (f : HyperringGoodHom R₁ R₂)
    (δ : HyperidealExpansion (CHyperideal R₁))
    (γ : HyperidealExpansion (CHyperideal R₂)) : Prop :=
  ∀ J : CHyperideal R₂, δ (comap f J) = comap f (γ J)

/-- Definitional unfolding of `CHyperideal.IsDeltaGammaHom`. -/
lemma isDeltaGammaHom_def (f : HyperringGoodHom R₁ R₂)
    (δ : HyperidealExpansion (CHyperideal R₁))
    (γ : HyperidealExpansion (CHyperideal R₂)) :
    IsDeltaGammaHom f δ γ = ∀ J : CHyperideal R₂, δ (comap f J) = comap f (γ J) := by rfl

@[grind =] theorem isDeltaGammaHom_iff {f : HyperringGoodHom R₁ R₂}
    {δ : HyperidealExpansion (CHyperideal R₁)}
    {γ : HyperidealExpansion (CHyperideal R₂)} :
    IsDeltaGammaHom f δ γ ↔ ∀ J : CHyperideal R₂, δ (comap f J) = comap f (γ J) := by rfl

/-- A surjective `(δ, γ)`-homomorphism `f` intertwines `γ` and `δ` on pushforwards of
**C**-hyperideals containing `ker f`. -/
theorem IsDeltaGammaHom.map_apply {f : HyperringGoodHom R₁ R₂}
    {δ : HyperidealExpansion (CHyperideal R₁)}
    {γ : HyperidealExpansion (CHyperideal R₂)} (hf : IsDeltaGammaHom f δ γ)
    (hsurj : Function.Surjective f) {I : CHyperideal R₁}
    (hker : (f.toAddMonoidHom.ker : Set R₁) ⊆ I) :
    γ (map f I) = map f (δ I) := by
  have hcom : δ I = comap f (γ (map f I)) := by
    calc δ I = δ (comap f (map f I)) := by rw [comap_map_of_ker_le hsurj hker]
      _ = comap f (γ (map f I)) := hf (map f I)
  rw [hcom, map_comap_of_surjective hsurj]

/-- Contraction along a `(δ, γ)`-homomorphism preserves `δ`-primality whenever the contracted
**C**-hyperideal is proper (`comap f I₂ ≠ ⊤`). -/
theorem IsDeltaGammaHom.comap_isDeltaPrimary {f : HyperringGoodHom R₁ R₂}
    {δ : HyperidealExpansion (CHyperideal R₁)}
    {γ : HyperidealExpansion (CHyperideal R₂)} (hf : IsDeltaGammaHom f δ γ)
    {I₂ : CHyperideal R₂} (hγ : IsDeltaPrimary γ I₂) (hne : comap f I₂ ≠ ⊤) :
    IsDeltaPrimary δ (comap f I₂) := by
  refine ⟨hne, fun x y hxy ↦ ?_⟩
  have himg : HyperMul.hmul (f x) (f y) ⊆ (I₂ : Set R₂) := by
    rw [← f.image_hmul]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_comap.mp (hxy hz)
  rcases hγ.2 (f x) (f y) himg with hx | hy
  · exact Or.inl (mem_comap.mpr hx)
  · refine Or.inr ?_
    rw [hf I₂, mem_comap]
    exact hy

/-- Pushforward along a surjective `(δ, γ)`-homomorphism preserves `δ`-primality for
**C**-hyperideals containing `ker f`. -/
theorem IsDeltaGammaHom.map_isDeltaPrimary {f : HyperringGoodHom R₁ R₂}
    {δ : HyperidealExpansion (CHyperideal R₁)}
    {γ : HyperidealExpansion (CHyperideal R₂)} (hf : IsDeltaGammaHom f δ γ)
    (hsurj : Function.Surjective f) {I₁ : CHyperideal R₁}
    (hker : (f.toAddMonoidHom.ker : Set R₁) ⊆ I₁) (hδ : IsDeltaPrimary δ I₁) :
    IsDeltaPrimary γ (map f I₁) := by
  refine ⟨fun htop ↦ hδ.ne_top ?_, fun a b hab ↦ ?_⟩
  · have hcom : comap f (map f I₁) = ⊤ := by
      rw [htop]
      exact eq_top_iff.mpr fun _ _ ↦ mem_comap.mpr (mem_top _)
    rwa [comap_map_of_ker_le hsurj hker] at hcom
  · obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    have hxy : HyperMul.hmul x y ⊆ (I₁ : Set R₁) := by
      intro z hz
      have hfz : f z ∈ map f I₁ := hab (f.image_hmul x y ▸ ⟨z, hz, rfl⟩)
      have hcz : z ∈ comap f (map f I₁) := mem_comap.mpr hfz
      rwa [comap_map_of_ker_le hsurj hker] at hcz
    rcases hδ.2 x y hxy with hx | hy
    · refine Or.inl ?_
      rw [map_def]
      exact subset_cSpan ⟨x, hx, rfl⟩
    · refine Or.inr ?_
      rw [hf.map_apply hsurj hker, map_def]
      exact subset_cSpan ⟨y, hy, rfl⟩

/-- Contraction along a surjective `(δ, γ)`-homomorphism unconditionally preserves
`δ`-primality. -/
theorem IsDeltaGammaHom.comap_isDeltaPrimary_of_surjective {f : HyperringGoodHom R₁ R₂}
    {δ : HyperidealExpansion (CHyperideal R₁)}
    {γ : HyperidealExpansion (CHyperideal R₂)} (hf : IsDeltaGammaHom f δ γ)
    (hsurj : Function.Surjective f) {I₂ : CHyperideal R₂} (hγ : IsDeltaPrimary γ I₂) :
    IsDeltaPrimary δ (comap f I₂) := by
  refine hf.comap_isDeltaPrimary hγ fun htop ↦ hγ.ne_top ?_
  apply SetLike.ext
  intro y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ comap f I₂ := htop ▸ trivial
  exact mem_comap.mp hx

end DeltaGammaHom

section QuotientDeltaPrimary
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- The canonical quotient projection `QuotHyperring.mkHom` is a `(δ, quotientExpansion I δ)`-
homomorphism. -/
theorem IsDeltaGammaHom.mkHom (I : CHyperideal R)
    (δ : HyperidealExpansion (CHyperideal R)) :
    IsDeltaGammaHom (QuotHyperring.mkHom I.toHyperideal) δ
      (HyperidealExpansion.quotientExpansion I δ) :=
  fun K ↦ (HyperidealExpansion.comap_mkHom_quotientExpansion I δ K).symm

/-- Quotient correspondence for `δ`-primary **C**-hyperideals: for `I ≤ J`, the image of `J`
in `QuotHyperring I.toHyperideal` is `(quotientExpansion I δ)`-primary if and only if `J` is
`δ`-primary. -/
theorem isDeltaPrimary_quotientExpansion_map_iff {I J : CHyperideal R}
    (δ : HyperidealExpansion (CHyperideal R)) (hIJ : I ≤ J) :
    IsDeltaPrimary (HyperidealExpansion.quotientExpansion I δ)
        (map (QuotHyperring.mkHom I.toHyperideal) J) ↔
      IsDeltaPrimary δ J := by
  have hsurj := QuotHyperring.mkHom_surjective I.toHyperideal
  have hker : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆ J :=
    fun _ hx ↦ hIJ (QuotHyperring.of_eq_zero_iff.mp hx)
  have hmk := IsDeltaGammaHom.mkHom I δ
  constructor
  · intro h
    have hcom : comap (QuotHyperring.mkHom I.toHyperideal)
        (map (QuotHyperring.mkHom I.toHyperideal) J) = J :=
      comap_map_of_ker_le hsurj hker
    simpa only [hcom] using hmk.comap_isDeltaPrimary_of_surjective hsurj h
  · intro hJ
    exact hmk.map_isDeltaPrimary hsurj hker hJ

end QuotientDeltaPrimary
end CHyperideal

end PaperLib.Hyperring

end
