module

public import PaperLib.Order.DistributiveLattice.CanonicalExtension.DualSpace
public import PaperLib.Order.DistributiveLattice.PriestleyDuality.Semicontinuity

/-!
# Canonical Extensions: Three-Sorted Double Operators and Dual Partial Operations

This module develops extended Priestley duality for three-sorted double operators `h : A → B → C`
between bounded distributive lattices via canonical extensions `eA : A → CA`, `eB : B → CB`,
`eC : C → CC` and their dual Priestley spaces
`PaperLib.Order.DistributiveLattice.CanonicalExtension.CanonExtDual`:

1. **Coordinate-wise preservation of `h^π` and `h^σ`**: `doubleOpPi` preserves arbitrary meets in
   each coordinate and `doubleOpSigma` preserves nonempty joins in each coordinate and top elements.
2. **Three-sorted double operators (`IsThreeSortedDoubleOp`)**: unary slice `@(a) = h a ⊥`, its
   dual Priestley map
   `sliceDual : PaperLib.Order.DistributiveLattice.CanonicalExtension.CanonExtDual eC →`
   `PaperLib.Order.DistributiveLattice.CanonicalExtension.CanonExtDual eA`, agreement
   `@^δ u = f u ⊥ = g u ⊥` on open and closed elements, partial adjoints `firstLeftAdj`
   ($f_1^\flat$) and `secondRightAdj` ($g_1^\#$).
3. **Dual partial operations**: `firstPartialOp` ($-$ on `firstPartialDom`, a closed up-set of
   `Z × Xᵒᵈ`), lower semicontinuity and recovery of `doubleOpPi`, `secondPartialOp` ($\sim$ on
   `secondPartialDom`, an open up-set of `Z × Xᵒᵈ`), upper semicontinuity, and second-order
   definability of `secondPartialOp` as a join of `firstPartialOp` values.

## Main declarations

- `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpPi`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpSigma`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpPi_sInf_right`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpPi_sInf_left`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpSigma_sSup_right_of_nonempty`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpSigma_sSup_left_of_nonempty`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtOp.IsThreeSortedDoubleOp`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.sliceAtZero`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.sliceDual`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.canonExtHom_sliceAtZero_eq_doubleOpPi`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.canonExtHom_sliceAtZero_eq_doubleOpSigma`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtOp.firstLeftAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.firstLeftAdj_sInf_left`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.firstLeftAdj_ne_bot_iff`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.firstPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.firstPartialOp`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isClosed_firstPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isUpperSet_firstPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isOrderLowerSemicontinuous_firstPartialOp`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpPi_eq_sInf_firstPartialOp`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtOp.secondRightAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.doubleOpSigma_kappaInv_bot_le_iff`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.secondPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.secondPartialOp`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isOpen_secondPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isUpperSet_secondPartialDom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.isOrderUpperSemicontinuous_secondPartialOp`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtOp.secondPartialOp_eq_sSup_firstPartialOp`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtOp.sup_isThreeSortedDoubleOp_fin3`:
  concrete nontrivial witness on `Fin 3`.
-/

public section

namespace PaperLib.Order.DistributiveLattice

open CanonicalExtension Function OrderDual Set

namespace CanonicalExtOp

section ProductExtensions

variable {A B C CA CB CC : Type*} [DistribLattice A] [BoundedOrder A]
  [DistribLattice B] [BoundedOrder B] [DistribLattice C] [BoundedOrder C]
  [CompleteLattice CA] [CompleteLattice CB] [CompleteLattice CC]

/-- The pi-extension `h^π : CA → CB → CC` of a binary operation `h : A → B → C`. -/
@[expose] noncomputable def doubleOpPi (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) (h : A → B → C) (u : CA) (v : CB) : CC :=
  piExt (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (u, v)

/-- The sigma-extension `h^σ : CA → CB → CC` of a binary operation `h : A → B → C`. -/
@[expose] noncomputable def doubleOpSigma (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC) (h : A → B → C)
    (u : CA) (v : CB) : CC :=
  sigmaExt (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (u, v)

lemma doubleOpPi_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) (h : A → B → C) (u : CA) (v : CB) :
    doubleOpPi eA eB eC h u v =
      piExt (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (u, v) := rfl

lemma doubleOpSigma_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) (h : A → B → C) (u : CA) (v : CB) :
    doubleOpSigma eA eB eC h u v =
      sigmaExt (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (u, v) := rfl

lemma doubleOpPi_mono {eA : BoundedLatticeHom A CA} {eB : BoundedLatticeHom B CB}
    {eC : BoundedLatticeHom C CC} {h : A → B → C} {u₁ u₂ : CA} {v₁ v₂ : CB}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    doubleOpPi eA eB eC h u₁ v₁ ≤ doubleOpPi eA eB eC h u₂ v₂ :=
  piExt_mono (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h)
    (Prod.le_def.mpr ⟨hu, hv⟩)

lemma doubleOpSigma_mono {eA : BoundedLatticeHom A CA} {eB : BoundedLatticeHom B CB}
    {eC : BoundedLatticeHom C CC} {h : A → B → C} {u₁ u₂ : CA} {v₁ v₂ : CB}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    doubleOpSigma eA eB eC h u₁ v₁ ≤ doubleOpSigma eA eB eC h u₂ v₂ :=
  sigmaExt_mono (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h)
    (Prod.le_def.mpr ⟨hu, hv⟩)

omit [DistribLattice B] [BoundedOrder A] [BoundedOrder B] [BoundedOrder C] in
private lemma mono_left_of_sup {h : A → B → C}
    (hsup₁ : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b) : ∀ b, Monotone fun a ↦ h a b :=
  fun b a₁ a₂ ha ↦ calc
    h a₁ b ≤ h a₁ b ⊔ h a₂ b := le_sup_left
    _ = h (a₁ ⊔ a₂) b := (hsup₁ a₁ a₂ b).symm
    _ = h a₂ b := by rw [sup_eq_right.mpr ha]

omit [DistribLattice A] [BoundedOrder A] [BoundedOrder B] [BoundedOrder C] in
private lemma mono_right_of_inf {h : A → B → C}
    (hinf₂ : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂) : ∀ a, Monotone fun b ↦ h a b :=
  fun a b₁ b₂ hb ↦ calc
    h a b₁ = h a (b₁ ⊓ b₂) := by rw [inf_eq_left.mpr hb]
    _ = h a b₁ ⊓ h a b₂ := hinf₂ a b₁ b₂
    _ ≤ h a b₂ := inf_le_right

omit [BoundedOrder A] [BoundedOrder B] [BoundedOrder C] in
private lemma uncurry_mono {h : A → B → C}
    (hmono₁ : ∀ b, Monotone fun a ↦ h a b) (hmono₂ : ∀ a, Monotone fun b ↦ h a b) :
    Monotone (Function.uncurry h) := fun ⟨_, _⟩ ⟨_, _⟩ ⟨ha, hb⟩ ↦
  (hmono₁ _ ha).trans (hmono₂ _ hb)

@[simp, grind =]
theorem doubleOpPi_apply_embed (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) (a : A) (b : B) :
    doubleOpPi eA eB eC h (eA a) (eB b) = eC (h a b) :=
  piExt_apply_embed (eA := BoundedLatticeHom.prodMap eA eB) (uncurry_mono hmono₁ hmono₂) (a, b)

@[simp, grind =]
theorem doubleOpSigma_apply_embed (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) (a : A) (b : B) :
    doubleOpSigma eA eB eC h (eA a) (eB b) = eC (h a b) :=
  sigmaExt_apply_embed (eA := BoundedLatticeHom.prodMap eA eB) (uncurry_mono hmono₁ hmono₂) (a, b)

theorem doubleOpSigma_le_doubleOpPi (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : A → B → C) (u : CA) (v : CB) :
    doubleOpSigma eA eB eC h u v ≤ doubleOpPi eA eB eC h u v :=
  sigmaExt_le_piExt (eA := BoundedLatticeHom.prodMap eA eB) (Function.uncurry h) (u, v)

theorem doubleOpSigma_eq_doubleOpPi_of_open {eA : BoundedLatticeHom A CA}
    {eB : BoundedLatticeHom B CB} {eC : BoundedLatticeHom C CC}
    [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) {i₁ : CA} {i₂ : CB}
    (hi₁ : i₁ ∈ OpenElems eA) (hi₂ : i₂ ∈ OpenElems eB) :
    doubleOpSigma eA eB eC h i₁ i₂ = doubleOpPi eA eB eC h i₁ i₂ :=
  sigmaExt_eq_piExt_of_mem_openElems (eA := BoundedLatticeHom.prodMap eA eB)
    (uncurry_mono hmono₁ hmono₂) (by rw [openElems_prodMap]; exact ⟨hi₁, hi₂⟩)

theorem doubleOpSigma_eq_doubleOpPi_of_closed {eA : BoundedLatticeHom A CA}
    {eB : BoundedLatticeHom B CB} {eC : BoundedLatticeHom C CC}
    [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) {k₁ : CA} {k₂ : CB}
    (hk₁ : k₁ ∈ ClosedElems eA) (hk₂ : k₂ ∈ ClosedElems eB) :
    doubleOpSigma eA eB eC h k₁ k₂ = doubleOpPi eA eB eC h k₁ k₂ :=
  sigmaExt_eq_piExt_of_mem_closedElems (eA := BoundedLatticeHom.prodMap eA eB)
    (uncurry_mono hmono₁ hmono₂) (by rw [closedElems_prodMap]; exact ⟨hk₁, hk₂⟩)

theorem doubleOpPi_eq_piExtOpen_of_open {eA : BoundedLatticeHom A CA} {eB : BoundedLatticeHom B CB}
    {eC : BoundedLatticeHom C CC} {h : A → B → C} {i₁ : CA} {i₂ : CB}
    (hi₁ : i₁ ∈ OpenElems eA) (hi₂ : i₂ ∈ OpenElems eB) :
    doubleOpPi eA eB eC h i₁ i₂ =
      sSup {eC (h a b) | (a : A) (b : B) (_ : eA a ≤ i₁) (_ : eB b ≤ i₂)} := by
  have hi : (i₁, i₂) ∈ OpenElems (BoundedLatticeHom.prodMap eA eB) := by
    rw [openElems_prodMap]; exact ⟨hi₁, hi₂⟩
  rw [doubleOpPi_def, piExt_eq_sSup_of_mem_openElems _ _ _ hi, piExtOpen_def]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq, BoundedLatticeHom.prodMap_apply, Prod.le_def]
  exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hz⟩ ↦ ⟨a, b, ha, hb, hz⟩,
    fun ⟨a, b, ha, hb, hz⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hz⟩⟩

theorem doubleOpSigma_eq_sigmaExtClosed_of_closed {eA : BoundedLatticeHom A CA}
    {eB : BoundedLatticeHom B CB} {eC : BoundedLatticeHom C CC} {h : A → B → C} {k₁ : CA} {k₂ : CB}
    (hk₁ : k₁ ∈ ClosedElems eA) (hk₂ : k₂ ∈ ClosedElems eB) :
    doubleOpSigma eA eB eC h k₁ k₂ =
      sInf {eC (h a b) | (a : A) (b : B) (_ : k₁ ≤ eA a) (_ : k₂ ≤ eB b)} := by
  have hk : (k₁, k₂) ∈ ClosedElems (BoundedLatticeHom.prodMap eA eB) := by
    rw [closedElems_prodMap]; exact ⟨hk₁, hk₂⟩
  rw [doubleOpSigma_def, sigmaExt_eq_sInf_of_mem_closedElems _ _ _ hk, sigmaExtClosed_def]
  refine congrArg sInf (Set.ext fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq, BoundedLatticeHom.prodMap_apply, Prod.le_def]
  exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hz⟩ ↦ ⟨a, b, ha, hb, hz⟩,
    fun ⟨a, b, ha, hb, hz⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hz⟩⟩

private lemma doubleOpPi_swap (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) (h : A → B → C) (u : CA) (v : CB) :
    doubleOpPi eA eB eC h u v = doubleOpPi eB eA eC (fun b a ↦ h a b) v u := by
  have hopen : ∀ j₁ : CA, ∀ j₂ : CB,
      piExtOpen (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (j₁, j₂) =
        piExtOpen (BoundedLatticeHom.prodMap eB eA) eC
          (Function.uncurry fun b a ↦ h a b) (j₂, j₁) := by
    intro j₁ j₂
    refine congrArg sSup (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, BoundedLatticeHom.prodMap_apply, Prod.le_def]
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hz⟩ ↦ ⟨(b, a), ⟨hb, ha⟩, hz⟩,
      fun ⟨⟨b, a⟩, ⟨hb, ha⟩, hz⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hz⟩⟩
  rw [doubleOpPi_def, doubleOpPi_def, piExt_def, piExt_def]
  refine congrArg sInf (Set.ext fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq, openElems_prodMap, Set.mem_prod, Prod.le_def]
  exact ⟨fun ⟨⟨j₁, j₂⟩, ⟨hj₁, hj₂⟩, ⟨huj, hvj⟩, hz⟩ ↦
      ⟨(j₂, j₁), ⟨hj₂, hj₁⟩, ⟨hvj, huj⟩, (hopen j₁ j₂).symm.trans hz⟩,
    fun ⟨⟨j₂, j₁⟩, ⟨hj₂, hj₁⟩, ⟨hvj, huj⟩, hz⟩ ↦
      ⟨(j₁, j₂), ⟨hj₁, hj₂⟩, ⟨huj, hvj⟩, (hopen j₁ j₂).trans hz⟩⟩

private lemma doubleOpSigma_swap (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) (h : A → B → C) (u : CA) (v : CB) :
    doubleOpSigma eA eB eC h u v = doubleOpSigma eB eA eC (fun b a ↦ h a b) v u := by
  have hcl : ∀ k₁ : CA, ∀ k₂ : CB,
      sigmaExtClosed (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (k₁, k₂) =
        sigmaExtClosed (BoundedLatticeHom.prodMap eB eA) eC
          (Function.uncurry fun b a ↦ h a b) (k₂, k₁) := by
    intro k₁ k₂
    refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, BoundedLatticeHom.prodMap_apply, Prod.le_def]
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hz⟩ ↦ ⟨(b, a), ⟨hb, ha⟩, hz⟩,
      fun ⟨⟨b, a⟩, ⟨hb, ha⟩, hz⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hz⟩⟩
  rw [doubleOpSigma_def, doubleOpSigma_def, sigmaExt_def, sigmaExt_def]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq, closedElems_prodMap, Set.mem_prod, Prod.le_def]
  exact ⟨fun ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, ⟨hku, hkv⟩, hz⟩ ↦
      ⟨(k₂, k₁), ⟨hk₂, hk₁⟩, ⟨hkv, hku⟩, (hcl k₁ k₂).symm.trans hz⟩,
    fun ⟨⟨k₂, k₁⟩, ⟨hk₂, hk₁⟩, ⟨hkv, hku⟩, hz⟩ ↦
      ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, ⟨hku, hkv⟩, (hcl k₁ k₂).trans hz⟩⟩

private lemma doubleOpSigma_eq_ofDual_doubleOpPi_dual (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC) (h : A → B → C)
    (u : CA) (v : CB) :
    doubleOpSigma eA eB eC h u v =
      ofDual (doubleOpPi (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB)
        (BoundedLatticeHom.dual eC) (fun a b ↦ toDual (h (ofDual a) (ofDual b)))
        (toDual u) (toDual v)) := by
  let h' : Aᵒᵈ → Bᵒᵈ → Cᵒᵈ := fun a b ↦ toDual (h (ofDual a) (ofDual b))
  have hinner : ∀ k₁ : CA, ∀ k₂ : CB,
      ofDual (piExtOpen (BoundedLatticeHom.prodMap (BoundedLatticeHom.dual eA)
        (BoundedLatticeHom.dual eB)) (BoundedLatticeHom.dual eC)
        (Function.uncurry h') (toDual k₁, toDual k₂)) =
        sigmaExtClosed (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (k₁, k₂) := by
    intro k₁ k₂
    change ofDual (sSup _) = sInf _; rw [ofDual_sSup]
    refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, BoundedLatticeHom.prodMap_apply,
      Prod.le_def, Prod.exists, OrderDual.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, hz⟩
      exact ⟨a, b, ⟨OrderDual.toDual_le_toDual.mp ha, OrderDual.toDual_le_toDual.mp hb⟩,
        toDual.injective hz⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, hz⟩
      exact ⟨a, b, ⟨OrderDual.toDual_le_toDual.mpr ha, OrderDual.toDual_le_toDual.mpr hb⟩,
        congrArg toDual hz⟩
  rw [doubleOpSigma_def, doubleOpPi_def, sigmaExt_def, piExt_def, ofDual_sInf]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, closedElems_prodMap, openElems_prodMap,
    Set.mem_prod, Prod.le_def]
  constructor
  · rintro ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, ⟨hku, hkv⟩, hz⟩
    exact ⟨(toDual k₁, toDual k₂),
      ⟨(openElems_dual eA).mpr hk₁, (openElems_dual eB).mpr hk₂⟩,
      ⟨OrderDual.toDual_le_toDual.mpr hku, OrderDual.toDual_le_toDual.mpr hkv⟩,
      (toDual_ofDual _).symm.trans (congrArg toDual ((hinner k₁ k₂).trans hz))⟩
  · rintro ⟨⟨i₁, i₂⟩, ⟨hi₁, hi₂⟩, ⟨hui, hvi⟩, hz⟩
    exact ⟨(ofDual i₁, ofDual i₂),
      ⟨(openElems_dual eA).mp (by simpa using hi₁),
        (openElems_dual eB).mp (by simpa using hi₂)⟩,
      ⟨OrderDual.ofDual_le_ofDual.mpr hui, OrderDual.ofDual_le_ofDual.mpr hvi⟩,
      (hinner (ofDual i₁) (ofDual i₂)).symm.trans (by simpa using congrArg ofDual hz)⟩

private lemma doubleOpPi_open_left_eq_sInf (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC) (h : A → B → C)
    {i₁ : CA} (hi₁ : i₁ ∈ OpenElems eA) (v : CB) :
    doubleOpPi eA eB eC h i₁ v =
      sInf {doubleOpPi eA eB eC h i₁ i₂ | (i₂ : CB) (_ : i₂ ∈ OpenElems eB) (_ : v ≤ i₂)} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨i₂, _, hv, rfl⟩; exact doubleOpPi_mono le_rfl hv
  · rw [doubleOpPi_def, piExt_def]
    refine le_sInf ?_; rintro _ ⟨⟨j₁, j₂⟩, hj, huv, rfl⟩
    rw [openElems_prodMap] at hj
    obtain ⟨hi₁', hv'⟩ := Prod.le_def.mp huv
    calc sInf {doubleOpPi eA eB eC h i₁ i₂ | (i₂ : CB) (_ : i₂ ∈ OpenElems eB) (_ : v ≤ i₂)}
        ≤ doubleOpPi eA eB eC h i₁ j₂ := sInf_le ⟨j₂, hj.2, hv', rfl⟩
      _ = piExtOpen (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (i₁, j₂) := by
          rw [doubleOpPi_def, piExt_eq_sSup_of_mem_openElems _ _ _
            (by rw [openElems_prodMap]; exact ⟨hi₁, hj.2⟩)]
      _ ≤ piExtOpen (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (j₁, j₂) :=
          piExtOpen_mono _ _ _ (Prod.le_def.mpr ⟨hi₁', le_rfl⟩)

private lemma doubleOpPi_eq_sInf_open_left (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC) (h : A → B → C)
    (u : CA) (v : CB) :
    doubleOpPi eA eB eC h u v =
      sInf {doubleOpPi eA eB eC h i₁ v | (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁)} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨i₁, _, hu, rfl⟩; exact doubleOpPi_mono hu le_rfl
  · rw [doubleOpPi_def, piExt_def]
    refine le_sInf ?_; rintro _ ⟨⟨j₁, j₂⟩, hj, huv, rfl⟩
    rw [openElems_prodMap] at hj
    obtain ⟨hu', hv'⟩ := Prod.le_def.mp huv
    calc sInf {doubleOpPi eA eB eC h i₁ v | (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁)}
        ≤ doubleOpPi eA eB eC h j₁ v := sInf_le ⟨j₁, hj.1, hu', rfl⟩
      _ ≤ doubleOpPi eA eB eC h j₁ j₂ := doubleOpPi_mono le_rfl hv'
      _ = piExtOpen (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (j₁, j₂) := by
          rw [doubleOpPi_def, piExt_eq_sSup_of_mem_openElems _ _ _
            (by rw [openElems_prodMap]; exact ⟨hj.1, hj.2⟩)]

private lemma doubleOpPi_open_left_sInf_nonempty (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
    [IsCanonicalExtension eA] [heB : IsCanonicalExtension eB] [IsCanonicalExtension eC]
    {h : A → B → C} (hsup₁ : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b)
    (hinf₂ : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂)
    {i₁ : CA} (hi₁ : i₁ ∈ OpenElems eA) {S : Set CB} (hSne : S.Nonempty) :
    doubleOpPi eA eB eC h i₁ (sInf S) = ⨅ v ∈ S, doubleOpPi eA eB eC h i₁ v := by
  have hmono₁ : ∀ b, Monotone fun a ↦ h a b := mono_left_of_sup hsup₁
  have hmono₂ : ∀ a, Monotone fun b ↦ h a b := mono_right_of_inf hinf₂
  refine le_antisymm (le_iInf₂ fun v hv ↦ doubleOpPi_mono le_rfl (sInf_le hv)) ?_
  rw [(IsCanonicalExtension.isSupDense_completeSupIrred eC).le_iff]
  intro j hj hjle
  let Fset : Set B := {b : B | ∃ a : A, eA a ≤ i₁ ∧ j ≤ eC (h a b)}
  have hF_inf : ∀ b₁ ∈ Fset, ∀ b₂ ∈ Fset, b₁ ⊓ b₂ ∈ Fset := by
    rintro b₁ ⟨a₁, ha₁, hj₁⟩ b₂ ⟨a₂, ha₂, hj₂⟩
    refine ⟨a₁ ⊔ a₂, by rw [map_sup]; exact sup_le ha₁ ha₂, ?_⟩
    rw [hinf₂, map_inf]
    exact le_inf (hj₁.trans (OrderHomClass.mono eC (hmono₁ b₁ le_sup_left)))
      (hj₂.trans (OrderHomClass.mono eC (hmono₁ b₂ le_sup_right)))
  have hchar : ∀ w : CB, j ≤ doubleOpPi eA eB eC h i₁ w ↔
      Fset.Nonempty ∧ sInf (eB '' Fset) ≤ w := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun ⟨⟨b₀, hb₀⟩, hFw⟩ ↦ ?_⟩
    · refine ⟨?_, ?_⟩
      · have hjtop : j ≤ doubleOpPi eA eB eC h i₁ ⊤ := hw.trans (doubleOpPi_mono le_rfl le_top)
        rw [doubleOpPi_eq_piExtOpen_of_open hi₁ (top_mem_openElems eB),
          IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hjtop
        obtain ⟨_, ⟨a, b, ha, _, rfl⟩, hjab⟩ := hjtop
        exact ⟨b, a, ha, hjab⟩
      · rw [heB.dense_open_eq_sInf eB w]
        refine le_sInf ?_; rintro i₂ ⟨hi₂, hwi₂⟩
        have hji₂ : j ≤ doubleOpPi eA eB eC h i₁ i₂ := hw.trans (doubleOpPi_mono le_rfl hwi₂)
        rw [doubleOpPi_eq_piExtOpen_of_open hi₁ hi₂,
          IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hji₂
        obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, hjab⟩ := hji₂
        exact (sInf_le (Set.mem_image_of_mem eB (show b ∈ Fset from ⟨a, ha, hjab⟩))).trans hb
    · classical
      rw [doubleOpPi_open_left_eq_sInf eA eB eC h hi₁ w]
      refine le_sInf ?_; rintro _ ⟨i₂, hi₂, hwi₂, rfl⟩
      have hsub : sInf (eB '' Fset) ≤ sSup (eB '' {b : B | eB b ≤ i₂}) :=
        hFw.trans (hwi₂.trans_eq (openElems_eq_sSup eB hi₂))
      obtain ⟨T', S', hT', hS', hST⟩ := heB.isCompact Fset {b : B | eB b ≤ i₂} hsub
      let T₁ : Finset B := insert b₀ T'
      have hT₁_sub : ↑T₁ ⊆ Fset := by
        intro b hb
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbT
        · exact hb₀
        · exact hT' hbT
      have hT₁_ne : T₁.Nonempty := ⟨b₀, Finset.mem_insert_self _ _⟩
      have hinf_mem_aux : ∀ (T : Finset B), T.Nonempty → (↑T : Set B) ⊆ Fset → T.inf id ∈ Fset := by
        intro T hT hTF
        induction hT using Finset.Nonempty.cons_induction with
        | singleton b => simpa using hTF (Finset.mem_coe.mpr (Finset.mem_singleton_self b))
        | cons b s hb _hs ih =>
          rw [Finset.inf_cons, id]
          refine hF_inf b (hTF (Finset.mem_coe.mpr (Finset.mem_cons_self b s))) _ (ih ?_)
          intro x hx; exact hTF (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hx))
      have hinf_mem : T₁.inf id ∈ Fset := hinf_mem_aux T₁ hT₁_ne hT₁_sub
      obtain ⟨a, ha, hjab⟩ := hinf_mem
      have hT_le : eB (T₁.inf id) ≤ i₂ := by
        rw [map_finset_inf]
        calc T₁.inf eB ≤ T'.inf eB := Finset.inf_mono (Finset.subset_insert _ _)
          _ ≤ S'.sup eB := hST
          _ ≤ i₂ := Finset.sup_le fun b hb ↦ hS' hb
      exact hjab.trans <| by
        calc eC (h a (T₁.inf id))
            ≤ doubleOpPi eA eB eC h (eA a) (eB (T₁.inf id)) :=
              (doubleOpPi_apply_embed eA eB eC hmono₁ hmono₂ a (T₁.inf id)).ge
          _ ≤ doubleOpPi eA eB eC h i₁ i₂ := doubleOpPi_mono ha hT_le
  obtain ⟨v₀, hv₀⟩ := hSne
  have hFne : Fset.Nonempty := (hchar v₀).mp (hjle.trans (iInf₂_le v₀ hv₀)) |>.1
  have hFle : sInf (eB '' Fset) ≤ sInf S :=
    le_sInf fun v hv ↦ ((hchar v).mp (hjle.trans (iInf₂_le v hv))).2
  exact (hchar (sInf S)).mpr ⟨hFne, hFle⟩

/-- If `h` preserves binary joins in the first coordinate and binary meets in the second,
`doubleOpPi` preserves nonempty meets in the second coordinate. -/
theorem doubleOpPi_sInf_right_of_nonempty (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] [IsCanonicalExtension eC]
    {h : A → B → C} (hsup₁ : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b)
    (hinf₂ : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂)
    (u : CA) {S : Set CB} (hS : S.Nonempty) :
    doubleOpPi eA eB eC h u (sInf S) = ⨅ v ∈ S, doubleOpPi eA eB eC h u v := by
  rw [doubleOpPi_eq_sInf_open_left eA eB eC h u (sInf S)]
  have h1 : sInf {doubleOpPi eA eB eC h i₁ (sInf S) |
      (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁)} =
      ⨅ (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁), doubleOpPi eA eB eC h i₁ (sInf S) := by
    refine le_antisymm ?_ ?_
    · exact le_iInf fun i₁ ↦ le_iInf fun hi₁ ↦ le_iInf fun hui ↦ sInf_le ⟨i₁, hi₁, hui, rfl⟩
    · refine le_sInf ?_; rintro _ ⟨i₁, hi₁, hui, rfl⟩
      exact iInf₂_le_of_le i₁ hi₁ (iInf_le _ hui)
  have h2 : (⨅ (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁),
        doubleOpPi eA eB eC h i₁ (sInf S)) =
      ⨅ (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁) (v : CB) (_ : v ∈ S),
        doubleOpPi eA eB eC h i₁ v :=
    iInf_congr fun i₁ ↦ iInf_congr fun hi₁ ↦ iInf_congr fun _ ↦
      doubleOpPi_open_left_sInf_nonempty eA eB eC hsup₁ hinf₂ hi₁ hS
  rw [h1, h2]
  have hswap : (⨅ (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁) (v : CB) (_ : v ∈ S),
        doubleOpPi eA eB eC h i₁ v) =
      ⨅ (v : CB) (_ : v ∈ S) (i₁ : CA) (_ : i₁ ∈ OpenElems eA) (_ : u ≤ i₁),
        doubleOpPi eA eB eC h i₁ v := by
    refine le_antisymm ?_ ?_
    · exact le_iInf₂ fun v hv ↦ le_iInf fun i₁ ↦ le_iInf fun hi₁ ↦ le_iInf fun hui ↦
        iInf₂_le_of_le i₁ hi₁ (iInf_le_of_le hui (iInf₂_le v hv))
    · exact le_iInf fun i₁ ↦ le_iInf fun hi₁ ↦ le_iInf fun hui ↦ le_iInf₂ fun v hv ↦
        iInf₂_le_of_le v hv (iInf₂_le_of_le i₁ hi₁ (iInf_le _ hui))
  rw [hswap]
  refine iInf_congr fun v ↦ iInf_congr fun _ ↦ ?_
  rw [doubleOpPi_eq_sInf_open_left eA eB eC h u v]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨i₁, hi₁, hui, rfl⟩; exact iInf₂_le_of_le i₁ hi₁ (iInf_le _ hui)
  · exact le_iInf fun i₁ ↦ le_iInf fun hi₁ ↦ le_iInf fun hui ↦ sInf_le ⟨i₁, hi₁, hui, rfl⟩

/-- If `h` preserves binary meets in the first coordinate and binary joins in the second,
`doubleOpPi` preserves nonempty meets in the first coordinate. -/
theorem doubleOpPi_sInf_left_of_nonempty (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] [IsCanonicalExtension eC]
    {h : A → B → C} (hinf₁ : ∀ a₁ a₂ b, h (a₁ ⊓ a₂) b = h a₁ b ⊓ h a₂ b)
    (hsup₂ : ∀ a b₁ b₂, h a (b₁ ⊔ b₂) = h a b₁ ⊔ h a b₂)
    {S : Set CA} (hS : S.Nonempty) (v : CB) :
    doubleOpPi eA eB eC h (sInf S) v = ⨅ u ∈ S, doubleOpPi eA eB eC h u v := by
  rw [doubleOpPi_swap, doubleOpPi_sInf_right_of_nonempty eB eA eC
    (fun b₁ b₂ a ↦ hsup₂ a b₁ b₂) (fun b a₁ a₂ ↦ hinf₁ a₁ a₂ b) v hS]
  simp_rw [doubleOpPi_swap eB eA eC (fun b a ↦ h a b)]

@[simp]
theorem doubleOpPi_top_right (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) {h : A → B → C} (htop₂ : ∀ a, h a ⊤ = ⊤) (u : CA) :
    doubleOpPi eA eB eC h u ⊤ = ⊤ := by
  rw [doubleOpPi_def, piExt_def]
  refine top_unique (le_sInf ?_)
  rintro _ ⟨⟨j₁, j₂⟩, _, huv, rfl⟩
  obtain ⟨_, hv⟩ := Prod.le_def.mp huv
  have hbot : BoundedLatticeHom.prodMap eA eB (⊥, ⊤) ≤ (j₁, j₂) := by
    simp only [BoundedLatticeHom.prodMap_apply, map_bot, map_top, Prod.le_def]
    exact ⟨bot_le, top_unique hv ▸ le_rfl⟩
  calc (⊤ : CC) = eC (h ⊥ ⊤) := by rw [htop₂ ⊥, map_top]
    _ ≤ piExtOpen (BoundedLatticeHom.prodMap eA eB) eC (Function.uncurry h) (j₁, j₂) :=
        le_sSup ⟨(⊥, ⊤), hbot, rfl⟩

@[simp]
theorem doubleOpPi_top_left (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) {h : A → B → C} (htop₁ : ∀ b, h ⊤ b = ⊤) (v : CB) :
    doubleOpPi eA eB eC h ⊤ v = ⊤ := by
  rw [doubleOpPi_swap]; exact doubleOpPi_top_right eB eA eC htop₁ v

/-- `doubleOpPi` preserves arbitrary meets in the second coordinate when `h` preserves binary joins
in the first coordinate, binary meets in the second coordinate, and `h a ⊤ = ⊤`. -/
theorem doubleOpPi_sInf_right (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    [IsCanonicalExtension eC] {h : A → B → C}
    (hsup₁ : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b)
    (hinf₂ : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂)
    (htop₂ : ∀ a, h a ⊤ = ⊤) (u : CA) (S : Set CB) :
    doubleOpPi eA eB eC h u (sInf S) = ⨅ v ∈ S, doubleOpPi eA eB eC h u v := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [htop₂]
  · exact doubleOpPi_sInf_right_of_nonempty eA eB eC hsup₁ hinf₂ u hS

/-- `doubleOpPi` preserves arbitrary meets in the first coordinate when `h` preserves binary meets
in the first coordinate, binary joins in the second coordinate, and `h ⊤ b = ⊤`. -/
theorem doubleOpPi_sInf_left (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    [IsCanonicalExtension eC] {h : A → B → C}
    (hinf₁ : ∀ a₁ a₂ b, h (a₁ ⊓ a₂) b = h a₁ b ⊓ h a₂ b)
    (hsup₂ : ∀ a b₁ b₂, h a (b₁ ⊔ b₂) = h a b₁ ⊔ h a b₂)
    (htop₁ : ∀ b, h ⊤ b = ⊤) (S : Set CA) (v : CB) :
    doubleOpPi eA eB eC h (sInf S) v = ⨅ u ∈ S, doubleOpPi eA eB eC h u v := by
  rw [doubleOpPi_swap, doubleOpPi_sInf_right eB eA eC
    (fun b₁ b₂ a ↦ hsup₂ a b₁ b₂) (fun b a₁ a₂ ↦ hinf₁ a₁ a₂ b) htop₁ v S]
  simp_rw [doubleOpPi_swap eB eA eC (fun b a ↦ h a b)]

/-- `doubleOpSigma` preserves nonempty joins in the second coordinate when `h` preserves binary
meets in the first coordinate and binary joins in the second coordinate. -/
theorem doubleOpSigma_sSup_right_of_nonempty (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] [IsCanonicalExtension eC]
    {h : A → B → C} (hinf₁ : ∀ a₁ a₂ b, h (a₁ ⊓ a₂) b = h a₁ b ⊓ h a₂ b)
    (hsup₂ : ∀ a b₁ b₂, h a (b₁ ⊔ b₂) = h a b₁ ⊔ h a b₂)
    (u : CA) {S : Set CB} (hS : S.Nonempty) :
    doubleOpSigma eA eB eC h u (sSup S) = ⨆ v ∈ S, doubleOpSigma eA eB eC h u v := by
  let h' : Aᵒᵈ → Bᵒᵈ → Cᵒᵈ := fun a b ↦ toDual (h (ofDual a) (ofDual b))
  have h'sup₁ : ∀ a₁ a₂ : Aᵒᵈ, ∀ b : Bᵒᵈ, h' (a₁ ⊔ a₂) b = h' a₁ b ⊔ h' a₂ b :=
    fun a₁ a₂ b ↦ congrArg toDual (hinf₁ (ofDual a₁) (ofDual a₂) (ofDual b))
  have h'inf₂ : ∀ a : Aᵒᵈ, ∀ b₁ b₂ : Bᵒᵈ, h' a (b₁ ⊓ b₂) = h' a b₁ ⊓ h' a b₂ :=
    fun a b₁ b₂ ↦ congrArg toDual (hsup₂ (ofDual a) (ofDual b₁) (ofDual b₂))
  apply toDual.injective
  have himg : ofDual ⁻¹' S = toDual '' S := by ext x; simp
  have hres := doubleOpPi_sInf_right_of_nonempty
    (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB) (BoundedLatticeHom.dual eC)
    h'sup₁ h'inf₂ (toDual u) (hS.image toDual)
  have hleft : toDual (doubleOpSigma eA eB eC h u (sSup S)) =
      doubleOpPi (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB)
        (BoundedLatticeHom.dual eC) h' (toDual u) (sInf (toDual '' S)) := by
    rw [doubleOpSigma_eq_ofDual_doubleOpPi_dual, toDual_ofDual, toDual_sSup, himg]
  have hright : toDual (⨆ v ∈ S, doubleOpSigma eA eB eC h u v) =
      ⨅ v ∈ S, doubleOpPi (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB)
        (BoundedLatticeHom.dual eC) h' (toDual u) (toDual v) := by
    simp only [toDual_iSup, doubleOpSigma_eq_ofDual_doubleOpPi_dual, toDual_ofDual]; rfl
  rw [hleft, hres, hright]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun v hv ↦ iInf₂_le (toDual v) (Set.mem_image_of_mem toDual hv)
  · refine le_iInf₂ ?_; rintro _ ⟨v, hv, rfl⟩; exact iInf₂_le v hv

/-- `doubleOpSigma` preserves nonempty joins in the first coordinate when `h` preserves binary
joins in the first coordinate and binary meets in the second coordinate. -/
theorem doubleOpSigma_sSup_left_of_nonempty (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] [IsCanonicalExtension eC]
    {h : A → B → C} (hsup₁ : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b)
    (hinf₂ : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂)
    {S : Set CA} (hS : S.Nonempty) (v : CB) :
    doubleOpSigma eA eB eC h (sSup S) v = ⨆ u ∈ S, doubleOpSigma eA eB eC h u v := by
  rw [doubleOpSigma_swap, doubleOpSigma_sSup_right_of_nonempty eB eA eC
    (fun b₁ b₂ a ↦ hinf₂ a b₁ b₂) (fun b a₁ a₂ ↦ hsup₁ a₁ a₂ b) v hS]
  simp_rw [doubleOpSigma_swap eB eA eC (fun b a ↦ h a b)]

@[simp]
theorem doubleOpSigma_top_right (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) (htop₂ : ∀ a, h a ⊤ = ⊤) (u : CA) :
    doubleOpSigma eA eB eC h u ⊤ = ⊤ := by
  refine top_unique ?_
  calc (⊤ : CC) = eC (h ⊥ ⊤) := by rw [htop₂ ⊥, map_top]
    _ = doubleOpSigma eA eB eC h (eA ⊥) (eB ⊤) :=
        (doubleOpSigma_apply_embed eA eB eC hmono₁ hmono₂ ⊥ ⊤).symm
    _ ≤ doubleOpSigma eA eB eC h u ⊤ := doubleOpSigma_mono (by simp) (by simp)

@[simp]
theorem doubleOpSigma_top_left (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (eC : BoundedLatticeHom C CC) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {h : A → B → C} (hmono₁ : ∀ b, Monotone fun a ↦ h a b)
    (hmono₂ : ∀ a, Monotone fun b ↦ h a b) (htop₁ : ∀ b, h ⊤ b = ⊤) (v : CB) :
    doubleOpSigma eA eB eC h ⊤ v = ⊤ := by
  rw [doubleOpSigma_swap]
  exact doubleOpSigma_top_right eB eA eC (h := fun b a ↦ h a b) hmono₂ hmono₁ htop₁ v

end ProductExtensions

section ThreeSortedOperators

variable {A B C CA CB CC : Type*} [DistribLattice A] [BoundedOrder A]
  [DistribLattice B] [BoundedOrder B] [DistribLattice C] [BoundedOrder C]

/-- A binary map `h : A → B → C` between bounded distributive lattices is a
three-sorted double operator if it preserves binary meets and binary joins in each coordinate,
is dual-normal (`h a ⊤ = ⊤ = h ⊤ b`), and sends `(⊥, ⊥)` to `⊥`. -/
class IsThreeSortedDoubleOp (h : A → B → C) : Prop where
  /-- `h` preserves binary joins in the first coordinate. -/
  map_sup_left : ∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b
  /-- `h` preserves binary joins in the second coordinate. -/
  map_sup_right : ∀ a b₁ b₂, h a (b₁ ⊔ b₂) = h a b₁ ⊔ h a b₂
  /-- `h` preserves binary meets in the first coordinate. -/
  map_inf_left : ∀ a₁ a₂ b, h (a₁ ⊓ a₂) b = h a₁ b ⊓ h a₂ b
  /-- `h` preserves binary meets in the second coordinate. -/
  map_inf_right : ∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂
  /-- `h a ⊤ = ⊤` for all `a : A`. -/
  map_top_right : ∀ a, h a ⊤ = ⊤
  /-- `h ⊤ b = ⊤` for all `b : B`. -/
  map_top_left : ∀ b, h ⊤ b = ⊤
  /-- `h ⊥ ⊥ = ⊥`. -/
  map_bot_bot : h ⊥ ⊥ = ⊥

lemma isThreeSortedDoubleOp_iff (h : A → B → C) :
    IsThreeSortedDoubleOp h ↔
      (∀ a₁ a₂ b, h (a₁ ⊔ a₂) b = h a₁ b ⊔ h a₂ b) ∧
      (∀ a b₁ b₂, h a (b₁ ⊔ b₂) = h a b₁ ⊔ h a b₂) ∧
      (∀ a₁ a₂ b, h (a₁ ⊓ a₂) b = h a₁ b ⊓ h a₂ b) ∧
      (∀ a b₁ b₂, h a (b₁ ⊓ b₂) = h a b₁ ⊓ h a b₂) ∧
      (∀ a, h a ⊤ = ⊤) ∧ (∀ b, h ⊤ b = ⊤) ∧ h ⊥ ⊥ = ⊥ :=
  ⟨fun H ↦ ⟨H.map_sup_left, H.map_sup_right, H.map_inf_left, H.map_inf_right,
      H.map_top_right, H.map_top_left, H.map_bot_bot⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

namespace IsThreeSortedDoubleOp

lemma mono_left {h : A → B → C} (H : IsThreeSortedDoubleOp h) (b : B) :
    Monotone fun a ↦ h a b := mono_left_of_sup H.map_sup_left b

lemma mono_right {h : A → B → C} (H : IsThreeSortedDoubleOp h) (a : A) :
    Monotone fun b ↦ h a b := mono_right_of_inf H.map_inf_right a

end IsThreeSortedDoubleOp

/-- The unary slice `@(a) = h a ⊥` of a three-sorted double operator `h : A → B → C`,
as a `BoundedLatticeHom A C`. -/
@[expose] def sliceAtZero (h : A → B → C) [H : IsThreeSortedDoubleOp h] :
    BoundedLatticeHom A C where
  toFun a := h a ⊥
  map_sup' a₁ a₂ := H.map_sup_left a₁ a₂ ⊥
  map_inf' a₁ a₂ := H.map_inf_left a₁ a₂ ⊥
  map_top' := H.map_top_left ⊥
  map_bot' := H.map_bot_bot

@[simp, grind =]
lemma sliceAtZero_apply (h : A → B → C) [IsThreeSortedDoubleOp h] (a : A) :
    sliceAtZero h a = h a ⊥ := rfl

section DualAndAdjoints

variable [CompleteLattice CA] [CompleteLattice CB] [CompleteLattice CC]
  (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB) (eC : BoundedLatticeHom C CC)
  [heA : IsCanonicalExtension eA] [heB : IsCanonicalExtension eB] [heC : IsCanonicalExtension eC]

/-- The continuous monotone dual map `i : CanonExtDual eC → CanonExtDual eA` induced by
`sliceAtZero h`. -/
@[expose] noncomputable def sliceDual (h : A → B → C) [IsThreeSortedDoubleOp h] :
    CanonExtDual eC → CanonExtDual eA :=
  canonExtHomDual eA eC (sliceAtZero h)

lemma sliceDual_def (h : A → B → C) [IsThreeSortedDoubleOp h] :
    sliceDual eA eC h = canonExtHomDual eA eC (sliceAtZero h) := rfl

lemma monotone_sliceDual (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Monotone (sliceDual eA eC h) :=
  monotone_canonExtHomDual eA eC (sliceAtZero h)

lemma continuous_sliceDual (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Continuous (sliceDual eA eC h) :=
  continuous_canonExtHomDual eA eC (sliceAtZero h)

/-- Agreement at zero: on open and closed elements `u` of `CA`, `(sliceAtZero h)^δ u = h^π u ⊥`. -/
theorem canonExtHom_sliceAtZero_eq_doubleOpPi (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    {u : CA} (hu : u ∈ OpenElems eA ∪ ClosedElems eA) :
    canonExtHom eA eC (sliceAtZero h) u = doubleOpPi eA eB eC h u ⊥ := by
  rcases hu with ⟨S, rfl⟩ | ⟨S, rfl⟩
  · have hu' : sSup (eA '' S) ∈ OpenElems eA := ⟨S, rfl⟩
    rw [canonExtHom_eq_piExt, piExt_eq_sSup_of_mem_openElems eA eC (sliceAtZero h) hu',
      piExtOpen_def, doubleOpPi_eq_piExtOpen_of_open hu' (bot_mem_openElems eB)]
    refine congrArg sSup (Set.ext fun z ↦ ?_)
    simp only [Set.mem_ofPred_eq, sliceAtZero_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ⊥, ha, by simp, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      have hbot : b = ⊥ := le_bot_iff.mp (by
        rw [← IsCanonicalExtension.le_iff_le (e := eB), map_bot]; exact hb)
      subst hbot; exact ⟨a, ha, rfl⟩
  · have hk' : sInf (eA '' S) ∈ ClosedElems eA := ⟨S, rfl⟩
    have hpi : doubleOpSigma eA eB eC h (sInf (eA '' S)) ⊥ =
        doubleOpPi eA eB eC h (sInf (eA '' S)) ⊥ :=
      doubleOpSigma_eq_doubleOpPi_of_closed H.mono_left H.mono_right hk' (bot_mem_closedElems eB)
    rw [← hpi, canonExtHom_def, sigmaExt_eq_sInf_of_mem_closedElems eA eC (sliceAtZero h) hk',
      sigmaExtClosed_def, doubleOpSigma_eq_sigmaExtClosed_of_closed hk' (bot_mem_closedElems eB)]
    refine le_antisymm (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨a, b, ha, _, rfl⟩
      have h1 : sInf {eC (sliceAtZero h a') | (a' : A) (_ : sInf (eA '' S) ≤ eA a')} ≤
          eC (sliceAtZero h a) := sInf_le ⟨a, ha, rfl⟩
      exact h1.trans (OrderHomClass.mono eC (H.mono_right a (bot_le : ⊥ ≤ b)))
    · rintro _ ⟨a, ha, rfl⟩; exact sInf_le ⟨a, ⊥, ha, bot_le, rfl⟩

/-- Agreement at zero: on open and closed elements `u` of `CA`, `(sliceAtZero h)^δ u = h^σ u ⊥`. -/
theorem canonExtHom_sliceAtZero_eq_doubleOpSigma (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    {u : CA} (hu : u ∈ OpenElems eA ∪ ClosedElems eA) :
    canonExtHom eA eC (sliceAtZero h) u = doubleOpSigma eA eB eC h u ⊥ := by
  rw [canonExtHom_sliceAtZero_eq_doubleOpPi eA eB eC h hu]
  rcases hu with hi | hk
  · exact (doubleOpSigma_eq_doubleOpPi_of_open H.mono_left H.mono_right hi
      (bot_mem_openElems eB)).symm
  · exact (doubleOpSigma_eq_doubleOpPi_of_closed H.mono_left H.mono_right hk
      (bot_mem_closedElems eB)).symm

/-! ### First partial adjoint `f₁^♭` and first partial operation `-` -/

/-- The left adjoint `f₁^♭(u, w)` to `v ↦ h^π u v` on canonical extensions. -/
@[expose] noncomputable def firstLeftAdj (h : A → B → C) (u : CA) (w : CC) : CB :=
  sInf {v : CB | w ≤ doubleOpPi eA eB eC h u v}

omit heA heB heC in
lemma firstLeftAdj_def (h : A → B → C) (u : CA) (w : CC) :
    firstLeftAdj eA eB eC h u w = sInf {v : CB | w ≤ doubleOpPi eA eB eC h u v} := rfl

/-- Galois connection between `firstLeftAdj ... u` and `doubleOpPi ... u`. -/
theorem gc_firstLeftAdj_doubleOpPi (h : A → B → C) [H : IsThreeSortedDoubleOp h] (u : CA) :
    GaloisConnection (firstLeftAdj eA eB eC h u) (doubleOpPi eA eB eC h u) := fun w v ↦ by
  refine ⟨fun hle ↦ ?_, fun hle ↦ sInf_le hle⟩
  have hpi : w ≤ ⨅ v' ∈ {v' : CB | w ≤ doubleOpPi eA eB eC h u v'},
      doubleOpPi eA eB eC h u v' :=
    le_iInf fun v' ↦ le_iInf fun hv' ↦ hv'
  rw [← doubleOpPi_sInf_right eA eB eC H.map_sup_left H.map_inf_right H.map_top_right u] at hpi
  exact hpi.trans (doubleOpPi_mono le_rfl hle)

omit heA heB heC in
/-- `firstLeftAdj ... w` is antitone in its first argument. -/
theorem firstLeftAdj_antitone_left (h : A → B → C) (w : CC) :
    Antitone fun u ↦ firstLeftAdj eA eB eC h u w := fun _ _ hu ↦
  sInf_le_sInf fun _ hv ↦ hv.trans (doubleOpPi_mono hu le_rfl)

/-- For every `w : CC`, `firstLeftAdj (-, w)` turns arbitrary meets into joins. -/
theorem firstLeftAdj_sInf_left (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (S : Set CA) (w : CC) :
    firstLeftAdj eA eB eC h (sInf S) w = ⨆ u ∈ S, firstLeftAdj eA eB eC h u w := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ firstLeftAdj_antitone_left eA eB eC h w (sInf_le hu))
  rw [gc_firstLeftAdj_doubleOpPi eA eB eC h (sInf S),
    doubleOpPi_sInf_left eA eB eC H.map_inf_left H.map_sup_right H.map_top_left S]
  refine le_iInf₂ fun u hu ↦ ?_
  have hle : firstLeftAdj eA eB eC h u w ≤ ⨆ u' ∈ S, firstLeftAdj eA eB eC h u' w :=
    le_iSup_of_le u (le_iSup_of_le hu le_rfl)
  exact (gc_firstLeftAdj_doubleOpPi eA eB eC h u w _).mp hle

/-- For `x : CanonExtDual eA` and `j : CC` completely join-irreducible, either
`firstLeftAdj ... x.val j = ⊥` or `CompleteSupIrred (firstLeftAdj ... x.val j)`. -/
theorem completeSupIrred_or_bot_firstLeftAdj (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (x : CanonExtDual eA) {j : CC} (hj : CompleteSupIrred j) :
    firstLeftAdj eA eB eC h x.val j = ⊥ ∨ CompleteSupIrred (firstLeftAdj eA eB eC h x.val j) := by
  let Fset : Set B := {b : B | j ≤ doubleOpPi eA eB eC h x.val (eB b)}
  have hx_open : x.val ∈ OpenElems eA := heA.mem_openElems_of_completeInfIrred x.completeInfIrred
  have htop_mem : ⊤ ∈ Fset := by
    change j ≤ doubleOpPi eA eB eC h x.val (eB ⊤)
    rw [map_top, doubleOpPi_top_right eA eB eC H.map_top_right]; exact le_top
  have heq : firstLeftAdj eA eB eC h x.val j = sInf (eB '' Fset) := by
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩; exact (gc_firstLeftAdj_doubleOpPi eA eB eC h x.val _ _).mpr hb
    · rw [heB.dense_open_eq_sInf eB (firstLeftAdj eA eB eC h x.val j)]
      refine le_sInf ?_; rintro i₂ ⟨hi₂, hle⟩
      have hj_le := (gc_firstLeftAdj_doubleOpPi eA eB eC h x.val _ _).mp hle
      rw [doubleOpPi_eq_piExtOpen_of_open hx_open hi₂,
        IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hj_le
      obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, hjab⟩ := hj_le
      have hbF : b ∈ Fset := hjab.trans <| by
        calc eC (h a b) = doubleOpPi eA eB eC h (eA a) (eB b) :=
              (doubleOpPi_apply_embed eA eB eC H.mono_left H.mono_right a b).symm
          _ ≤ doubleOpPi eA eB eC h x.val (eB b) := doubleOpPi_mono ha le_rfl
      exact (sInf_le (Set.mem_image_of_mem eB hbF)).trans hb
  by_cases hbot : ⊥ ∈ Fset
  · left; rw [heq, ← le_bot_iff]; exact (sInf_le (Set.mem_image_of_mem eB hbot)).trans (by simp)
  · right
    have hfilt : Order.IsPFilter Fset := Order.IsPFilter.of_def ⟨⊤, htop_mem⟩
      (fun b₁ hb₁ b₂ hb₂ ↦ ⟨b₁ ⊓ b₂, ?_, inf_le_left, inf_le_right⟩)
      (fun {b₁ b₂} hb₁₂ hb₁ ↦ hb₁.trans (doubleOpPi_mono le_rfl (OrderHomClass.mono eB hb₁₂)))
    · have hprime : hfilt.toPFilter.IsPrime := by
        refine ⟨Order.IsIdeal.mk (fun {b₁ b₂} hb₁₂ hb₂ hb₁ ↦ hb₂
            (hb₁.trans (doubleOpPi_mono le_rfl (OrderHomClass.mono eB hb₁₂)))) ⟨⊥, hbot⟩ ?_⟩
        intro b₁ hb₁ b₂ hb₂
        refine ⟨b₁ ⊔ b₂, fun hsup ↦ ?_, le_sup_left, le_sup_right⟩
        have hsup' : j ≤ doubleOpPi eA eB eC h x.val (eB (b₁ ⊔ b₂)) := hsup
        rw [doubleOpPi_eq_piExtOpen_of_open hx_open (embed_mem_openElems eB (b₁ ⊔ b₂)),
          IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hsup'
        obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, hjab⟩ := hsup'
        have hble : b ≤ b₁ ⊔ b₂ := IsCanonicalExtension.le_iff_le.mp hb
        have hle_sup : eC (h a b) ≤ eC (h a b₁) ⊔ eC (h a b₂) := by
          rw [← map_sup, ← H.map_sup_right]; exact OrderHomClass.mono eC (H.mono_right a hble)
        rcases (IsCanonicalExtension.le_sup_iff_of_completeSupIrred eC hj).mp
            (hjab.trans hle_sup) with hj₁ | hj₂
        · exact hb₁ <| hj₁.trans <| by
            calc eC (h a b₁) = doubleOpPi eA eB eC h (eA a) (eB b₁) :=
                  (doubleOpPi_apply_embed eA eB eC H.mono_left H.mono_right a b₁).symm
              _ ≤ doubleOpPi eA eB eC h x.val (eB b₁) := doubleOpPi_mono ha le_rfl
        · exact hb₂ <| hj₂.trans <| by
            calc eC (h a b₂) = doubleOpPi eA eB eC h (eA a) (eB b₂) :=
                  (doubleOpPi_apply_embed eA eB eC H.mono_left H.mono_right a b₂).symm
              _ ≤ doubleOpPi eA eB eC h x.val (eB b₂) := doubleOpPi_mono ha le_rfl
      rw [heq]; exact completeSupIrred_primeFilterInf eB hfilt.toPFilter hprime
    · change j ≤ doubleOpPi eA eB eC h x.val (eB (b₁ ⊓ b₂))
      rw [doubleOpPi_eq_piExtOpen_of_open hx_open (embed_mem_openElems eB (b₁ ⊓ b₂))]
      have hj₁' : j ≤ doubleOpPi eA eB eC h x.val (eB b₁) := hb₁
      have hj₂' : j ≤ doubleOpPi eA eB eC h x.val (eB b₂) := hb₂
      rw [doubleOpPi_eq_piExtOpen_of_open hx_open (embed_mem_openElems eB b₁),
        IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hj₁'
      rw [doubleOpPi_eq_piExtOpen_of_open hx_open (embed_mem_openElems eB b₂),
        IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eC hj] at hj₂'
      obtain ⟨_, ⟨a₁, c₁, ha₁, hc₁, rfl⟩, hjc₁⟩ := hj₁'
      obtain ⟨_, ⟨a₂, c₂, ha₂, hc₂, rfl⟩, hjc₂⟩ := hj₂'
      have hc₁' : c₁ ≤ b₁ := IsCanonicalExtension.le_iff_le.mp hc₁
      have hc₂' : c₂ ≤ b₂ := IsCanonicalExtension.le_iff_le.mp hc₂
      have hjinf : j ≤ eC (h (a₁ ⊔ a₂) (b₁ ⊓ b₂)) := by
        rw [H.map_inf_right, map_inf]
        exact le_inf (hjc₁.trans (OrderHomClass.mono eC
            ((H.mono_right a₁ hc₁').trans (H.mono_left b₁ le_sup_left))))
          (hjc₂.trans (OrderHomClass.mono eC
            ((H.mono_right a₂ hc₂').trans (H.mono_left b₂ le_sup_right))))
      exact hjinf.trans (le_sSup ⟨a₁ ⊔ a₂, b₁ ⊓ b₂, by rw [map_sup]; exact sup_le ha₁ ha₂,
        le_rfl, rfl⟩)

/-- For `x : CanonExtDual eA` and `z : CanonExtDual eC`,
`firstLeftAdj ... x.val ((kappaDual eC).symm z).1 ≠ ⊥ ↔ x ≤ sliceDual ... z`. -/
theorem firstLeftAdj_ne_bot_iff (h : A → B → C) [IsThreeSortedDoubleOp h]
    (x : CanonExtDual eA) (z : CanonExtDual eC) :
    firstLeftAdj eA eB eC h x.val ((kappaDual eC).symm z).1 ≠ ⊥ ↔ x ≤ sliceDual eA eC h z := by
  have hx_open : x.val ∈ OpenElems eA ∪ ClosedElems eA :=
    Or.inl (heA.mem_openElems_of_completeInfIrred x.completeInfIrred)
  rw [ne_eq, le_bot_iff.symm, gc_firstLeftAdj_doubleOpPi eA eB eC h x.val,
    ← canonExtHom_sliceAtZero_eq_doubleOpPi eA eB eC h hx_open,
    kappaDual_symm_le_iff, not_not,
    gc_canonExtHom_canonExtHomRightAdj eA eC (sliceAtZero h) x.val z.val]
  rfl

/-- Domain `dom(-)` of the first dual partial operation as a subset of
`CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
@[expose] def firstPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Set (CanonExtDual eC × (CanonExtDual eA)ᵒᵈ) :=
  {p | ofDual p.2 ≤ sliceDual eA eC h p.1}

lemma firstPartialDom_def (h : A → B → C) [IsThreeSortedDoubleOp h] :
    firstPartialDom eA eC h = {p | ofDual p.2 ≤ sliceDual eA eC h p.1} := rfl

@[simp, grind =]
lemma mem_firstPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h]
    {p : CanonExtDual eC × (CanonExtDual eA)ᵒᵈ} :
    p ∈ firstPartialDom eA eC h ↔ ofDual p.2 ≤ sliceDual eA eC h p.1 := Iff.rfl

/-- `firstPartialDom` is closed in `CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
theorem isClosed_firstPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    IsClosed (firstPartialDom eA eC h) :=
  isClosed_le (continuous_ofDual.comp continuous_snd)
    ((continuous_sliceDual eA eC h).comp continuous_fst)

/-- `firstPartialDom` is an upper set in `CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
theorem isUpperSet_firstPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    IsUpperSet (firstPartialDom eA eC h) := fun _ _ hp hp₁ ↦
  (OrderDual.ofDual_le_ofDual.mpr hp.2).trans (hp₁.trans (monotone_sliceDual eA eC h hp.1))

lemma firstLeftAdj_completeSupIrred_of_mem_firstPartialDom (h : A → B → C)
    [IsThreeSortedDoubleOp h] {p : CanonExtDual eC × (CanonExtDual eA)ᵒᵈ}
    (hp : p ∈ firstPartialDom eA eC h) :
    CompleteSupIrred (firstLeftAdj eA eB eC h (ofDual p.2).val ((kappaDual eC).symm p.1).1) :=
  (completeSupIrred_or_bot_firstLeftAdj eA eB eC h (ofDual p.2)
    ((kappaDual eC).symm p.1).2).resolve_left
    ((firstLeftAdj_ne_bot_iff eA eB eC h (ofDual p.2) p.1).mpr hp)

/-- The first dual partial operation `- : dom(-) → CanonExtDual eB` defined by
`z - x := κ(f₁^♭(x, κ⁻¹(z)))`. -/
@[expose] noncomputable def firstPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (p : firstPartialDom eA eC h) : CanonExtDual eB :=
  kappaDual eB
    ⟨firstLeftAdj eA eB eC h (ofDual p.1.2).val ((kappaDual eC).symm p.1.1).1,
      firstLeftAdj_completeSupIrred_of_mem_firstPartialDom eA eB eC h p.2⟩

lemma kappaDual_symm_firstPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (p : firstPartialDom eA eC h) :
    ((kappaDual eB).symm (firstPartialOp eA eB eC h p)).1 =
      firstLeftAdj eA eB eC h (ofDual p.1.2).val ((kappaDual eC).symm p.1.1).1 := by
  simp [firstPartialOp]

@[simp, grind =]
lemma kappaInv_val_firstPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (p : firstPartialDom eA eC h) :
    kappaInv eB (firstPartialOp eA eB eC h p).val =
      firstLeftAdj eA eB eC h (ofDual p.1.2).val ((kappaDual eC).symm p.1.1).1 := by
  simpa [kappaDual_symm_apply, kappaIso_symm_apply, CanonExtDual.coe_toSubtype_apply] using
    kappaDual_symm_firstPartialOp eA eB eC h p

/-- `firstPartialOp` is monotone on `firstPartialDom`. -/
theorem monotone_firstPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Monotone (firstPartialOp eA eB eC h) := fun p₁ p₂ hp ↦ by
  refine (kappaDual eB).monotone ?_
  change firstLeftAdj eA eB eC h (ofDual p₁.1.2).val ((kappaDual eC).symm p₁.1.1).1 ≤
    firstLeftAdj eA eB eC h (ofDual p₂.1.2).val ((kappaDual eC).symm p₂.1.1).1
  have hj : ((kappaDual eC).symm p₁.1.1).1 ≤ ((kappaDual eC).symm p₂.1.1).1 :=
    (kappaDual eC).symm.monotone hp.1
  have hx : (ofDual p₂.1.2).val ≤ (ofDual p₁.1.2).val := OrderDual.ofDual_le_ofDual.mpr hp.2
  exact ((gc_firstLeftAdj_doubleOpPi eA eB eC h (ofDual p₁.1.2).val).monotone_l hj).trans
    (firstLeftAdj_antitone_left eA eB eC h ((kappaDual eC).symm p₂.1.1).1 hx)

/-- `firstPartialOp` is order-lower semicontinuous on `firstPartialDom`. -/
theorem isOrderLowerSemicontinuous_firstPartialOp (h : A → B → C) [H : IsThreeSortedDoubleOp h] :
    Order.IsOrderLowerSemicontinuous (firstPartialOp eA eB eC h) := by
  intro U hU_open hU_low
  have hpre_hat : ∀ b : B,
      firstPartialOp eA eB eC h ⁻¹' hatSet eB b =
        Subtype.val ⁻¹'
          (⋃ a : A, hatSet eC (h a b) ×ˢ (ofDual ⁻¹' (hatSet eA a)ᶜ)) := fun b ↦ by
    ext ⟨⟨z, x⟩, hdom⟩
    simp only [Set.mem_preimage, mem_hatSet_iff, firstPartialOp, kappaDual_apply]
    have hx_open : (ofDual x).val ∈ OpenElems eA :=
      heA.mem_openElems_of_completeInfIrred (ofDual x).completeInfIrred
    rw [not_congr IsCanonicalExtension.le_kappaIso_iff, not_not,
      gc_firstLeftAdj_doubleOpPi eA eB eC h (ofDual x).val,
      kappaDual_symm_le_iff,
      doubleOpPi_eq_piExtOpen_of_open hx_open (embed_mem_openElems eB b)]
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_preimage, Set.mem_compl_iff, mem_hatSet_iff,
      not_not]
    constructor
    · intro hnot
      by_contra hcon; push Not at hcon
      refine hnot (sSup_le ?_); rintro _ ⟨a, b', ha, hb', rfl⟩
      have hble : b' ≤ b := IsCanonicalExtension.le_iff_le.mp hb'
      refine (OrderHomClass.mono eC (H.mono_right a hble)).trans ?_
      by_contra hnot'
      exact hcon a hnot' ha
    · rintro ⟨a, hza, hax⟩ hle
      exact hza (le_trans (le_sSup (s := _) (by exact ⟨a, b, hax, le_rfl, rfl⟩)) hle)
  have hUnion : U = ⋃ (b : {b : B // hatSet eB b ⊆ U}), hatSet eB b.1 := by
    ext y; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hy ↦ ?_, fun ⟨_b, hbU, hyb⟩ ↦ hbU hyb⟩
    obtain ⟨b, hyb, hbU⟩ := CanonExtDual.exists_hatSet_subset_of_isOpen_isLowerSet hU_open hU_low hy
    exact ⟨b, hbU, hyb⟩
  rw [hUnion, Set.preimage_iUnion]
  refine isOpen_iUnion fun b ↦ ?_
  rw [hpre_hat b.1, Set.preimage_iUnion]
  refine isOpen_iUnion fun a ↦ ?_
  exact ((isOpen_hatSet eC (h a b.1)).prod
    ((isOpen_compl_hatSet eA a).preimage continuous_ofDual)).preimage continuous_subtype_val

/-- Recovery of `h^π u v` from the first dual partial operation `firstPartialOp`. -/
theorem doubleOpPi_eq_sInf_firstPartialOp (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (u : CA) (v : CB) :
    doubleOpPi eA eB eC h u v =
      sInf {CanonExtDual.val z | (z : CanonExtDual eC) (x : CanonExtDual eA)
        (hdom : (z, toDual x) ∈ firstPartialDom eA eC h) (_ : u ≤ x.val)
        (_ : v ≤ (firstPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val)} := by
  have hpoint : ∀ (x : CanonExtDual eA) (y : CanonExtDual eB) (z : CanonExtDual eC),
      doubleOpPi eA eB eC h x.val y.val ≤ z.val ↔
        ∃ hdom : (z, toDual x) ∈ firstPartialDom eA eC h,
          y ≤ firstPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩ := fun x y z ↦ by
    rw [iff_not_comm.mp (kappaDual_symm_le_iff (e := eC))]
    rw [not_congr (gc_firstLeftAdj_doubleOpPi eA eB eC h x.val _ _).symm]
    refine ⟨fun hnot ↦ ?_, fun ⟨_, hy⟩ ↦ ?_⟩
    · have hne : firstLeftAdj eA eB eC h x.val ((kappaDual eC).symm z).1 ≠ ⊥ := fun hbot ↦
        hnot (hbot ▸ bot_le)
      have hdom := (firstLeftAdj_ne_bot_iff eA eB eC h x z).mp hne
      refine ⟨hdom, ?_⟩
      rw [CanonExtDual.le_iff, firstPartialOp, kappaDual_apply,
        IsCanonicalExtension.le_kappaIso_iff]
      exact hnot
    · rw [CanonExtDual.le_iff, firstPartialOp, kappaDual_apply,
        IsCanonicalExtension.le_kappaIso_iff] at hy
      exact hy
  have hle_z : ∀ z : CanonExtDual eC, doubleOpPi eA eB eC h u v ≤ z.val ↔
      ∃ (x : CanonExtDual eA) (hdom : (z, toDual x) ∈ firstPartialDom eA eC h),
        u ≤ x.val ∧ v ≤ (firstPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val := fun z ↦ by
    have hu : u = sInf {CanonExtDual.val x | (x : CanonExtDual eA) (_ : u ≤ x.val)} := by
      have hd := IsCanonicalExtension.isInfDense_completeInfIrred eA
      rw [isInfDense_iff_eq_sInf] at hd
      refine (hd u).trans (congrArg sInf (Set.ext fun w ↦ ?_))
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hm, hwm⟩ ↦ ⟨⟨w, hm⟩, hwm, rfl⟩, fun ⟨x, hux, hxw⟩ ↦ ⟨hxw ▸ x.2, hxw ▸ hux⟩⟩
    have hv : v = sInf {CanonExtDual.val y | (y : CanonExtDual eB) (_ : v ≤ y.val)} := by
      have hd := IsCanonicalExtension.isInfDense_completeInfIrred eB
      rw [isInfDense_iff_eq_sInf] at hd
      refine (hd v).trans (congrArg sInf (Set.ext fun w ↦ ?_))
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hm, hwm⟩ ↦ ⟨⟨w, hm⟩, hwm, rfl⟩, fun ⟨y, hvy, hyw⟩ ↦ ⟨hyw ▸ y.2, hyw ▸ hvy⟩⟩
    have hinf_eq : doubleOpPi eA eB eC h u v =
        ⨅ (x : CanonExtDual eA) (_ : u ≤ x.val) (y : CanonExtDual eB) (_ : v ≤ y.val),
          doubleOpPi eA eB eC h x.val y.val := by
      conv_lhs => rw [hu, doubleOpPi_sInf_left eA eB eC H.map_inf_left H.map_sup_right
        H.map_top_left]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun y ↦ le_iInf fun hy ↦ ?_
        refine iInf₂_le_of_le x.val ⟨x, hx, rfl⟩ ?_
        conv_lhs => rw [hv, doubleOpPi_sInf_right eA eB eC H.map_sup_left H.map_inf_right
          H.map_top_right]
        exact iInf₂_le y.val ⟨y, hy, rfl⟩
      · refine le_iInf₂ ?_; rintro _ ⟨x, hx, rfl⟩
        conv_rhs => rw [hv, doubleOpPi_sInf_right eA eB eC H.map_sup_left H.map_inf_right
          H.map_top_right]
        refine le_iInf₂ ?_; rintro _ ⟨y, hy, rfl⟩
        exact iInf₂_le_of_le x hx (iInf₂_le y hy)
    constructor
    · intro hle
      rw [hinf_eq] at hle
      have hle' : sInf {doubleOpPi eA eB eC h x.val y.val |
          (x : CanonExtDual eA) (y : CanonExtDual eB) (_ : u ≤ x.val) (_ : v ≤ y.val)} ≤ z.val := by
        refine le_trans ?_ hle
        exact le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun y ↦ le_iInf fun hy ↦
          sInf_le ⟨x, y, hx, hy, rfl⟩
      obtain ⟨_, ⟨x, y, hux, hvy, rfl⟩, hxyz⟩ :=
        (IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eC z.completeInfIrred).mp hle'
      obtain ⟨hdom, hy⟩ := (hpoint x y z).mp hxyz
      exact ⟨x, hdom, hux, hvy.trans hy⟩
    · rintro ⟨x, hdom, hux, hvx⟩
      let y₀ := firstPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩
      have hxyz := (hpoint x y₀ z).mpr ⟨hdom, le_rfl⟩
      exact (doubleOpPi_mono hux hvx).trans hxyz
  rw [le_antisymm_iff]
  have hd := IsCanonicalExtension.isInfDense_completeInfIrred eC
  refine ⟨?_, ?_⟩
  · refine le_sInf ?_; rintro _ ⟨z, x, hdom, hux, hvx, rfl⟩
    exact (hle_z z).mpr ⟨x, hdom, hux, hvx⟩
  · rw [hd.le_iff]
    intro m hm hle
    obtain ⟨x, hdom, hux, hvx⟩ := (hle_z ⟨m, hm⟩).mp hle
    exact sInf_le ⟨⟨m, hm⟩, x, hdom, hux, hvx, rfl⟩

/-! ### Second partial adjoint `g₁^#` and second partial operation `~` -/

/-- The upper-interval right adjoint `g₁^#(u, w)` to `v ↦ h^σ u v` on canonical extensions. -/
@[expose] noncomputable def secondRightAdj (h : A → B → C) (u : CA) (w : CC) : CB :=
  sSup {v : CB | doubleOpSigma eA eB eC h u v ≤ w}

omit heA heB heC in
lemma secondRightAdj_def (h : A → B → C) (u : CA) (w : CC) :
    secondRightAdj eA eB eC h u w = sSup {v : CB | doubleOpSigma eA eB eC h u v ≤ w} := rfl

/-- Adjunction equivalence for `secondRightAdj`: `h^σ u v ≤ w ↔ h^σ u ⊥ ≤ w ∧ v ≤ g₁^#(u, w)`. -/
theorem doubleOpSigma_le_iff_le_secondRightAdj (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (u : CA) (v : CB) (w : CC) :
    doubleOpSigma eA eB eC h u v ≤ w ↔
      doubleOpSigma eA eB eC h u ⊥ ≤ w ∧ v ≤ secondRightAdj eA eB eC h u w := by
  refine ⟨fun hle ↦ ⟨(doubleOpSigma_mono le_rfl bot_le).trans hle, le_sSup hle⟩,
    fun ⟨hw₀, hv⟩ ↦ ?_⟩
  let T : Set CB := {v' : CB | doubleOpSigma eA eB eC h u v' ≤ w}
  have hTne : T.Nonempty := ⟨⊥, hw₀⟩
  calc doubleOpSigma eA eB eC h u v ≤ doubleOpSigma eA eB eC h u (sSup T) :=
        doubleOpSigma_mono le_rfl hv
    _ = ⨆ v' ∈ T, doubleOpSigma eA eB eC h u v' :=
        doubleOpSigma_sSup_right_of_nonempty eA eB eC H.map_inf_left H.map_sup_right u hTne
    _ ≤ w := iSup₂_le fun _ hv' ↦ hv'

omit heA heB heC in
/-- `secondRightAdj (-, w)` is antitone in its first argument. -/
theorem secondRightAdj_antitone_left (h : A → B → C) (w : CC) :
    Antitone fun u ↦ secondRightAdj eA eB eC h u w := fun _ _ hu ↦
  sSup_le_sSup fun _ hv ↦ (doubleOpSigma_mono hu le_rfl).trans hv

omit heA heB heC in
/-- `secondRightAdj (u, -)` is monotone in its second argument. -/
theorem secondRightAdj_mono_right (h : A → B → C) (u : CA) :
    Monotone (secondRightAdj eA eB eC h u) := fun _ _ hw ↦
  sSup_le_sSup fun _ hv ↦ hv.trans hw

/-- Whenever `z : CanonExtDual eC` and `h^σ u ⊥ ≤ z.val`, `secondRightAdj ... u z.val ≠ ⊤`. -/
theorem secondRightAdj_ne_top (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (u : CA) (z : CanonExtDual eC) (hbot : doubleOpSigma eA eB eC h u ⊥ ≤ z.val) :
    secondRightAdj eA eB eC h u z.val ≠ ⊤ := by
  intro htop
  have h1 : doubleOpSigma eA eB eC h u ⊤ ≤ z.val :=
    (doubleOpSigma_le_iff_le_secondRightAdj eA eB eC h u ⊤ z.val).mpr ⟨hbot, htop.ge⟩
  rw [doubleOpSigma_top_right eA eB eC H.mono_left H.mono_right H.map_top_right] at h1
  exact z.completeInfIrred.ne_top (top_unique h1)

/-- For `x : CanonExtDual eA` and `z : CanonExtDual eC`,
`h^σ (κ⁻¹ x) ⊥ ≤ z.val ↔ ¬ sliceDual ... z ≤ x`. -/
theorem doubleOpSigma_kappaInv_bot_le_iff (h : A → B → C) [IsThreeSortedDoubleOp h]
    (x : CanonExtDual eA) (z : CanonExtDual eC) :
    doubleOpSigma eA eB eC h ((kappaDual eA).symm x).1 ⊥ ≤ z.val ↔
      ¬ sliceDual eA eC h z ≤ x := by
  have hk_cl : ((kappaDual eA).symm x).1 ∈ OpenElems eA ∪ ClosedElems eA :=
    Or.inr (heA.mem_closedElems_of_completeSupIrred ((kappaDual eA).symm x).2)
  rw [← canonExtHom_sliceAtZero_eq_doubleOpSigma eA eB eC h hk_cl,
    gc_canonExtHom_canonExtHomRightAdj eA eC (sliceAtZero h),
    ← val_canonExtHomDual eA eC (sliceAtZero h) z, ← sliceDual_def,
    kappaDual_symm_le_iff]
  rfl

/-- Whenever `¬ sliceDual ... z ≤ x`, `secondRightAdj ... ((kappaDual eA).symm x).1 z.val`
is completely meet-irreducible in `CB`. -/
theorem completeInfIrred_secondRightAdj (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (x : CanonExtDual eA) (z : CanonExtDual eC) (hnot : ¬ sliceDual eA eC h z ≤ x) :
    CompleteInfIrred (secondRightAdj eA eB eC h ((kappaDual eA).symm x).1 z.val) := by
  let k : CA := ((kappaDual eA).symm x).1
  have hk_cl : k ∈ ClosedElems eA :=
    heA.mem_closedElems_of_completeSupIrred ((kappaDual eA).symm x).2
  have hbot : doubleOpSigma eA eB eC h k ⊥ ≤ z.val :=
    (doubleOpSigma_kappaInv_bot_le_iff eA eB eC h x z).mpr hnot
  let I : Set B := {b : B | doubleOpSigma eA eB eC h k (eB b) ≤ z.val}
  have hbot_mem : ⊥ ∈ I := by change doubleOpSigma eA eB eC h k (eB ⊥) ≤ z.val; simpa using hbot
  have htop_not : ⊤ ∉ I := fun htop ↦ by
    change doubleOpSigma eA eB eC h k (eB ⊤) ≤ z.val at htop
    rw [map_top, doubleOpSigma_top_right eA eB eC H.mono_left H.mono_right H.map_top_right] at htop
    exact z.completeInfIrred.ne_top (top_unique htop)
  have heq : secondRightAdj eA eB eC h k z.val = sSup (eB '' I) := by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [secondRightAdj_def]; refine sSup_le ?_; intro v hv
      rw [heB.dense_closed_eq_sSup eB v]; refine sSup_le ?_; rintro k₂ ⟨hk₂, hk₂v⟩
      have hk₂z : doubleOpSigma eA eB eC h k k₂ ≤ z.val :=
        (doubleOpSigma_mono le_rfl hk₂v).trans hv
      rw [doubleOpSigma_eq_sigmaExtClosed_of_closed hk_cl hk₂,
        IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eC z.completeInfIrred] at hk₂z
      obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, habz⟩ := hk₂z
      have hbI : b ∈ I := by
        change doubleOpSigma eA eB eC h k (eB b) ≤ z.val
        calc doubleOpSigma eA eB eC h k (eB b)
            ≤ doubleOpSigma eA eB eC h (eA a) (eB b) := doubleOpSigma_mono ha le_rfl
          _ = eC (h a b) := doubleOpSigma_apply_embed eA eB eC H.mono_left H.mono_right a b
          _ ≤ z.val := habz
      exact hb.trans (le_sSup (Set.mem_image_of_mem eB hbI))
    · rintro _ ⟨b, hb, rfl⟩
      exact le_sSup (show eB b ∈ {v : CB | doubleOpSigma eA eB eC h k v ≤ z.val} from hb)
  let Pset : Set B := Iᶜ
  have hP_top : ⊤ ∈ Pset := htop_not
  have hP_up : ∀ {b₁ b₂ : B}, b₁ ≤ b₂ → b₁ ∈ Pset → b₂ ∈ Pset := fun {b₁ b₂} hb₁₂ hb₁ hb₂ ↦
    hb₁ ((doubleOpSigma_mono le_rfl (OrderHomClass.mono eB hb₁₂)).trans hb₂)
  have hP_inf : ∀ b₁ ∈ Pset, ∀ b₂ ∈ Pset, ∃ b ∈ Pset, b ≤ b₁ ∧ b ≤ b₂ := by
    intro b₁ hb₁ b₂ hb₂
    refine ⟨b₁ ⊓ b₂, fun hinf ↦ ?_, inf_le_left, inf_le_right⟩
    have hinf' : doubleOpSigma eA eB eC h k (eB (b₁ ⊓ b₂)) ≤ z.val := hinf
    rw [doubleOpSigma_eq_sigmaExtClosed_of_closed hk_cl (embed_mem_closedElems eB (b₁ ⊓ b₂)),
      IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eC z.completeInfIrred] at hinf'
    obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, habz⟩ := hinf'
    have hble : b₁ ⊓ b₂ ≤ b := IsCanonicalExtension.le_iff_le.mp hb
    have hle_inf : eC (h a b₁) ⊓ eC (h a b₂) ≤ eC (h a b) := by
      rw [← map_inf, ← H.map_inf_right]; exact OrderHomClass.mono eC (H.mono_right a hble)
    rcases (IsCanonicalExtension.inf_le_iff_of_completeInfIrred eC z.completeInfIrred).mp
        (hle_inf.trans habz) with hz₁ | hz₂
    · exact hb₁ <| by
        calc doubleOpSigma eA eB eC h k (eB b₁)
            ≤ doubleOpSigma eA eB eC h (eA a) (eB b₁) := doubleOpSigma_mono ha le_rfl
          _ = eC (h a b₁) := doubleOpSigma_apply_embed eA eB eC H.mono_left H.mono_right a b₁
          _ ≤ z.val := hz₁
    · exact hb₂ <| by
        calc doubleOpSigma eA eB eC h k (eB b₂)
            ≤ doubleOpSigma eA eB eC h (eA a) (eB b₂) := doubleOpSigma_mono ha le_rfl
          _ = eC (h a b₂) := doubleOpSigma_apply_embed eA eB eC H.mono_left H.mono_right a b₂
          _ ≤ z.val := hz₂
  let P : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def ⟨⊤, hP_top⟩ hP_inf hP_up
  have hcompl : (P : Set B)ᶜ = I := by ext b; exact not_not
  have hP_prime : P.IsPrime := by
    rw [Order.PFilter.isPrime_iff, hcompl]
    refine Order.IsIdeal.mk (fun {b₁ b₂} hb₁₂ hb₂ ↦
        (doubleOpSigma_mono le_rfl (OrderHomClass.mono eB hb₁₂)).trans hb₂)
      ⟨⊥, hbot_mem⟩ ?_
    intro b₁ hb₁ b₂ hb₂
    refine ⟨b₁ ⊔ b₂, ?_, le_sup_left, le_sup_right⟩
    change doubleOpSigma eA eB eC h k (eB (b₁ ⊔ b₂)) ≤ z.val
    rw [map_sup, ← sSup_pair, doubleOpSigma_sSup_right_of_nonempty eA eB eC
      H.map_inf_left H.map_sup_right k (Set.insert_nonempty _ _)]
    refine iSup₂_le fun u hu ↦ ?_
    rcases hu with rfl | rfl
    · exact hb₁
    · exact hb₂
  rw [heq, ← hcompl]
  exact completeInfIrred_primeFilterSup eB P hP_prime

/-- Domain `dom(~)` of the second dual partial operation as a subset of
`CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
@[expose] def secondPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Set (CanonExtDual eC × (CanonExtDual eA)ᵒᵈ) :=
  {p | ¬ sliceDual eA eC h p.1 ≤ ofDual p.2}

lemma secondPartialDom_def (h : A → B → C) [IsThreeSortedDoubleOp h] :
    secondPartialDom eA eC h = {p | ¬ sliceDual eA eC h p.1 ≤ ofDual p.2} := rfl

@[simp, grind =]
lemma mem_secondPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h]
    {p : CanonExtDual eC × (CanonExtDual eA)ᵒᵈ} :
    p ∈ secondPartialDom eA eC h ↔ ¬ sliceDual eA eC h p.1 ≤ ofDual p.2 := Iff.rfl

/-- `secondPartialDom` is open in `CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
theorem isOpen_secondPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    IsOpen (secondPartialDom eA eC h) := by
  rw [← isClosed_compl_iff]
  have hcompl : (secondPartialDom eA eC h)ᶜ = {p | sliceDual eA eC h p.1 ≤ ofDual p.2} := by
    ext p; simp [secondPartialDom_def]
  rw [hcompl]
  exact isClosed_le ((continuous_sliceDual eA eC h).comp continuous_fst)
    (continuous_ofDual.comp continuous_snd)

/-- `secondPartialDom` is an upper set in `CanonExtDual eC × (CanonExtDual eA)ᵒᵈ`. -/
theorem isUpperSet_secondPartialDom (h : A → B → C) [IsThreeSortedDoubleOp h] :
    IsUpperSet (secondPartialDom eA eC h) := fun _ _ hp hp₁ hle ↦
  hp₁ ((monotone_sliceDual eA eC h hp.1).trans
    (hle.trans (OrderDual.ofDual_le_ofDual.mpr hp.2)))

/-- The second dual partial operation `~ : dom(~) → CanonExtDual eB` defined by
`z ~ x := g₁^#(κ⁻¹(x), z)`. -/
@[expose] noncomputable def secondPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (p : secondPartialDom eA eC h) : CanonExtDual eB :=
  CanonExtDual.mk (secondRightAdj eA eB eC h ((kappaDual eA).symm (ofDual p.1.2)).1 p.1.1.val)
    (completeInfIrred_secondRightAdj eA eB eC h (ofDual p.1.2) p.1.1 p.2)

@[simp, grind =]
lemma val_secondPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (p : secondPartialDom eA eC h) :
    (secondPartialOp eA eB eC h p).val =
      secondRightAdj eA eB eC h ((kappaDual eA).symm (ofDual p.1.2)).1 p.1.1.val := rfl

/-- `secondPartialOp` is monotone on `secondPartialDom`. -/
theorem monotone_secondPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h] :
    Monotone (secondPartialOp eA eB eC h) := fun p₁ p₂ hp ↦ by
  rw [CanonExtDual.le_iff, val_secondPartialOp, val_secondPartialOp]
  have hx : ((kappaDual eA).symm (ofDual p₂.1.2)).1 ≤ ((kappaDual eA).symm (ofDual p₁.1.2)).1 :=
    (kappaDual eA).symm.monotone (OrderDual.ofDual_le_ofDual.mpr hp.2)
  exact (secondRightAdj_antitone_left eA eB eC h p₁.1.1.val hx).trans
    (secondRightAdj_mono_right eA eB eC h ((kappaDual eA).symm (ofDual p₂.1.2)).1 hp.1)

/-- `secondPartialOp` is order-upper semicontinuous on `secondPartialDom`. -/
theorem isOrderUpperSemicontinuous_secondPartialOp (h : A → B → C) [H : IsThreeSortedDoubleOp h] :
    Order.IsOrderUpperSemicontinuous (secondPartialOp eA eB eC h) := by
  intro V hV_open hV_up
  have hpre_compl_hat : ∀ b : B,
      secondPartialOp eA eB eC h ⁻¹' (hatSet eB b)ᶜ =
        Subtype.val ⁻¹'
          (⋃ a : A, (hatSet eC (h a b))ᶜ ×ˢ (ofDual ⁻¹' hatSet eA a)) := fun b ↦ by
    ext ⟨⟨z, x⟩, hdom⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_hatSet_iff, not_not, val_secondPartialOp]
    have hbot : doubleOpSigma eA eB eC h ((kappaDual eA).symm (ofDual x)).1 ⊥ ≤ z.val :=
      (doubleOpSigma_kappaInv_bot_le_iff eA eB eC h (ofDual x) z).mpr hdom
    have hiff : eB b ≤ secondRightAdj eA eB eC h ((kappaDual eA).symm (ofDual x)).1 z.val ↔
        doubleOpSigma eA eB eC h ((kappaDual eA).symm (ofDual x)).1 (eB b) ≤ z.val :=
      (and_iff_right hbot).symm.trans
        (doubleOpSigma_le_iff_le_secondRightAdj eA eB eC h _ (eB b) z.val).symm
    rw [hiff]
    have hk_cl : ((kappaDual eA).symm (ofDual x)).1 ∈ ClosedElems eA :=
      heA.mem_closedElems_of_completeSupIrred ((kappaDual eA).symm (ofDual x)).2
    rw [doubleOpSigma_eq_sigmaExtClosed_of_closed hk_cl (embed_mem_closedElems eB b),
      IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eC z.completeInfIrred]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_compl_iff, mem_hatSet_iff, not_not]
    constructor
    · rintro ⟨_, ⟨a, b', ha, hb', rfl⟩, habz⟩
      have hble : b ≤ b' := IsCanonicalExtension.le_iff_le.mp hb'
      refine ⟨a, ?_, ?_⟩
      · exact (OrderHomClass.mono eC (H.mono_right a hble)).trans habz
      · rw [← kappaDual_symm_le_iff (e := eA)]; exact ha
    · rintro ⟨a, hza, hax⟩
      rw [← kappaDual_symm_le_iff (e := eA)] at hax
      exact ⟨eC (h a b), ⟨a, b, hax, le_rfl, rfl⟩, hza⟩
  have hUnion : V = ⋃ (b : {b : B // (hatSet eB b)ᶜ ⊆ V}), (hatSet eB b.1)ᶜ := by
    ext y; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hy ↦ ?_, fun ⟨_b, hbV, hyb⟩ ↦ hbV hyb⟩
    obtain ⟨b, hyb, hbV⟩ := CanonExtDual.exists_compl_hatSet_subset_of_isOpen_isUpperSet
      hV_open hV_up hy
    exact ⟨b, hbV, hyb⟩
  rw [hUnion, Set.preimage_iUnion]
  refine isOpen_iUnion fun b ↦ ?_
  rw [hpre_compl_hat b.1, Set.preimage_iUnion]
  refine isOpen_iUnion fun a ↦ ?_
  exact ((isOpen_compl_hatSet eC (h a b.1)).prod
    ((isOpen_hatSet eA a).preimage continuous_ofDual)).preimage continuous_subtype_val

/-- Second-order definability of `secondPartialOp` in terms of `firstPartialOp` in `CB`. -/
theorem secondPartialOp_eq_sSup_firstPartialOp (h : A → B → C) [H : IsThreeSortedDoubleOp h]
    (z : CanonExtDual eC) (x : CanonExtDual eA)
    (hdom : (z, toDual x) ∈ secondPartialDom eA eC h) :
    (secondPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val =
      sSup {(firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val |
        (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h)
        (_ : ¬ x' ≤ x)} := by
  let k : CA := ((kappaDual eA).symm x).1
  have hk_cl : k ∈ ClosedElems eA :=
    heA.mem_closedElems_of_completeSupIrred ((kappaDual eA).symm x).2
  have hbot : doubleOpSigma eA eB eC h k ⊥ ≤ z.val :=
    (doubleOpSigma_kappaInv_bot_le_iff eA eB eC h x z).mpr hdom
  have hle_y : ∀ y : CanonExtDual eB,
      (secondPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val ≤ y.val ↔
        ∀ (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h),
          ¬ x' ≤ x → (firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val ≤ y.val := by
    intro y
    let ky : CB := ((kappaDual eB).symm y).1
    have hky_cl : ky ∈ ClosedElems eB :=
      heB.mem_closedElems_of_completeSupIrred ((kappaDual eB).symm y).2
    have h1 : (secondPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val ≤ y.val ↔
        ¬ ky ≤ secondRightAdj eA eB eC h k z.val := by
      rw [val_secondPartialOp]
      exact iff_not_comm.mp (kappaDual_symm_le_iff (e := eB))
    have h2 : ¬ ky ≤ secondRightAdj eA eB eC h k z.val ↔ ¬ doubleOpSigma eA eB eC h k ky ≤ z.val :=
      not_congr ((and_iff_right hbot).symm.trans
        (doubleOpSigma_le_iff_le_secondRightAdj eA eB eC h k ky z.val).symm)
    have h3 : ¬ doubleOpSigma eA eB eC h k ky ≤ z.val ↔ ¬ doubleOpPi eA eB eC h k ky ≤ z.val := by
      rw [doubleOpSigma_eq_doubleOpPi_of_closed H.mono_left H.mono_right hk_cl hky_cl]
    have h4 : ¬ doubleOpPi eA eB eC h k ky ≤ z.val ↔
        firstLeftAdj eA eB eC h k ((kappaDual eC).symm z).1 ≤ ky := by
      rw [← kappaDual_symm_le_iff (e := eC), ← gc_firstLeftAdj_doubleOpPi eA eB eC h k]
    have hk_eq : k = sInf {CanonExtDual.val x' | (x' : CanonExtDual eA) (_ : ¬ x' ≤ x)} := by
      have hd := IsCanonicalExtension.isInfDense_completeInfIrred eA
      rw [isInfDense_iff_eq_sInf] at hd
      refine (hd k).trans (congrArg sInf (Set.ext fun w ↦ ?_))
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hm, hkw⟩
        refine ⟨CanonExtDual.mk w hm, ?_, rfl⟩
        rw [CanonExtDual.le_iff, ← kappaDual_symm_le_iff (e := eA)]
        exact hkw
      · rintro ⟨x', hx', rfl⟩
        refine ⟨x'.2, ?_⟩
        rw [kappaDual_symm_le_iff (e := eA)]
        exact hx'
    have h5 : firstLeftAdj eA eB eC h k ((kappaDual eC).symm z).1 ≤ ky ↔
        ∀ x' : CanonExtDual eA, ¬ x' ≤ x →
          firstLeftAdj eA eB eC h x'.val ((kappaDual eC).symm z).1 ≤ ky := by
      conv_lhs => rw [hk_eq, firstLeftAdj_sInf_left eA eB eC h]
      refine ⟨fun H' x' hx' ↦ le_trans ?_ H', fun H' ↦ iSup₂_le ?_⟩
      · exact le_iSup_of_le x'.val (le_iSup_of_le (by exact ⟨x', hx', rfl⟩) le_rfl)
      · rintro _ ⟨x', hx', rfl⟩; exact H' x' hx'
    have h6 : (∀ x' : CanonExtDual eA, ¬ x' ≤ x →
          firstLeftAdj eA eB eC h x'.val ((kappaDual eC).symm z).1 ≤ ky) ↔
        ∀ (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h),
          ¬ x' ≤ x → (firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val ≤ y.val := by
      constructor
      · intro H' x' hdom' hx'x
        have hle := H' x' hx'x
        have hkap := kappaDual_symm_firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩
        simp only [ofDual_toDual] at hkap
        rw [← hkap] at hle
        exact (kappaDual eB).symm.map_rel_iff.mp hle
      · intro H' x' hx'x
        by_cases hdom' : (z, toDual x') ∈ firstPartialDom eA eC h
        · have hkap := kappaDual_symm_firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩
          simp only [ofDual_toDual] at hkap
          rw [← hkap]
          exact (kappaDual eB).symm.map_rel_iff.mpr (H' x' hdom' hx'x)
        · have hbot' : firstLeftAdj eA eB eC h x'.val ((kappaDual eC).symm z).1 = ⊥ :=
            not_not.mp ((firstLeftAdj_ne_bot_iff eA eB eC h x' z).not.mpr hdom')
          rw [hbot']; exact bot_le
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  have hle_y' : ∀ y : CanonExtDual eB,
      sSup {(firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val |
        (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h)
        (_ : ¬ x' ≤ x)} ≤ y.val ↔
        ∀ (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h),
          ¬ x' ≤ x → (firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val ≤ y.val := fun y ↦
    ⟨fun H' x' hdom' hx'x ↦ le_trans (le_sSup (s := _) (by exact ⟨x', hdom', hx'x, rfl⟩)) H',
      fun H' ↦ sSup_le (by rintro _ ⟨x', hdom', hx'x, rfl⟩; exact H' x' hdom' hx'x)⟩
  have hd := IsCanonicalExtension.isInfDense_completeInfIrred eB
  rw [isInfDense_iff_eq_sInf] at hd
  rw [hd (secondPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩).val,
    hd (sSup {(firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩).val |
      (x' : CanonExtDual eA) (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h)
      (_ : ¬ x' ≤ x)})]
  refine congrArg sInf (Set.ext fun w ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, (hle_y' ⟨w, hm⟩).mpr ((hle_y ⟨w, hm⟩).mp hle)⟩,
    fun ⟨hm, hle⟩ ↦ ⟨hm, (hle_y ⟨w, hm⟩).mpr ((hle_y' ⟨w, hm⟩).mp hle)⟩⟩

/-- `secondPartialOp ... (z, x)` is the least upper bound in `CanonExtDual eB` of the set of
`firstPartialOp ... (z, x')` with `¬ x' ≤ x` and `(z, x') ∈ dom(-)`. -/
theorem isLUB_secondPartialOp (h : A → B → C) [IsThreeSortedDoubleOp h]
    (z : CanonExtDual eC) (x : CanonExtDual eA)
    (hdom : (z, toDual x) ∈ secondPartialDom eA eC h) :
    IsLUB {y : CanonExtDual eB | ∃ (x' : CanonExtDual eA)
        (hdom' : (z, toDual x') ∈ firstPartialDom eA eC h),
        ¬ x' ≤ x ∧ y = firstPartialOp eA eB eC h ⟨(z, toDual x'), hdom'⟩}
      (secondPartialOp eA eB eC h ⟨(z, toDual x), hdom⟩) := by
  have heq := secondPartialOp_eq_sSup_firstPartialOp eA eB eC h z x hdom
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x', hdom', hx', rfl⟩
    rw [CanonExtDual.le_iff, heq]
    refine le_sSup ?_
    exact ⟨x', hdom', hx', rfl⟩
  · intro u hu
    rw [CanonExtDual.le_iff, heq]
    exact sSup_le (by
      rintro _ ⟨x', hdom', hx', rfl⟩
      exact hu ⟨x', hdom', hx', rfl⟩)

end DualAndAdjoints

end ThreeSortedOperators

section Witness

/-- Concrete nontrivial three-sorted double operator `fun x y : Fin 3 ↦ x ⊔ y` on the
3-element bounded distributive lattice `Fin 3`, with nonempty `firstPartialDom` and
`secondPartialDom` relative to its canonical extension `canonicalExtEmbed (Fin 3)`. -/
theorem sup_isThreeSortedDoubleOp_fin3 :
    let h : Fin 3 → Fin 3 → Fin 3 := fun x y ↦ x ⊔ y
    let e := canonicalExtEmbed (Fin 3)
    ∃ H : IsThreeSortedDoubleOp h,
      let _ := H
      IsCanonicalExtension e ∧
        (∃ z x : CanonExtDual e, (z, toDual x) ∈ firstPartialDom e e h) ∧
        (∃ z x : CanonExtDual e, (z, toDual x) ∈ secondPartialDom e e h) := by
  let h : Fin 3 → Fin 3 → Fin 3 := fun x y ↦ x ⊔ y
  let e := canonicalExtEmbed (Fin 3)
  have hOp : IsThreeSortedDoubleOp h :=
    { map_sup_left := fun a₁ a₂ b ↦ by simp [h, sup_comm, sup_left_comm]
      map_sup_right := fun a b₁ b₂ ↦ by simp [h, sup_comm, sup_left_comm]
      map_inf_left := fun a₁ a₂ b ↦ sup_inf_right a₁ a₂ b
      map_inf_right := fun a b₁ b₂ ↦ sup_inf_left a b₁ b₂
      map_top_right := fun a ↦ sup_top_eq a
      map_top_left := fun b ↦ top_sup_eq b
      map_bot_bot := bot_sup_eq ⊥ }
  let _ := hOp
  refine ⟨hOp, inferInstance, ?_⟩
  let P₁ : Order.PFilter (Fin 3) := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {a : Fin 3 | (1 : Fin 3) ≤ a}) ⟨2, by decide⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, show (1 : Fin 3) ≤ a ⊓ b from le_inf ha hb, inf_le_left,
      inf_le_right⟩)
    (fun {a b} hab ha ↦ ha.trans hab)
  have hP₁ : P₁.IsPrime := by
    rw [Order.PFilter.isPrime_iff]
    refine Order.IsIdeal.mk (fun {a b} hab hb ha ↦ hb (ha.trans hab))
      ⟨0, show ¬ ((1 : Fin 3) ≤ 0) by decide⟩ ?_
    intro a ha b hb
    refine ⟨a ⊔ b, fun hsup ↦ (le_total a b).elim
      (fun hle ↦ hb (by simpa [sup_eq_right.mpr hle] using hsup))
      (fun hle ↦ ha (by simpa [sup_eq_left.mpr hle] using hsup)), le_sup_left, le_sup_right⟩
  let P₂ : Order.PFilter (Fin 3) := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {a : Fin 3 | (2 : Fin 3) ≤ a}) ⟨2, by decide⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, show (2 : Fin 3) ≤ a ⊓ b from le_inf ha hb, inf_le_left,
      inf_le_right⟩)
    (fun {a b} hab ha ↦ ha.trans hab)
  have hP₂ : P₂.IsPrime := by
    rw [Order.PFilter.isPrime_iff]
    refine Order.IsIdeal.mk (fun {a b} hab hb ha ↦ hb (ha.trans hab))
      ⟨0, show ¬ ((2 : Fin 3) ≤ 0) by decide⟩ ?_
    intro a ha b hb
    refine ⟨a ⊔ b, fun hsup ↦ (le_total a b).elim
      (fun hle ↦ hb (by simpa [sup_eq_right.mpr hle] using hsup))
      (fun hle ↦ ha (by simpa [sup_eq_left.mpr hle] using hsup)), le_sup_left, le_sup_right⟩
  let z₁ : CanonExtDual e :=
    CanonExtDual.mk (primeFilterSup e P₁) (completeInfIrred_primeFilterSup e P₁ hP₁)
  let z₀ : CanonExtDual e :=
    CanonExtDual.mk (primeFilterSup e P₂) (completeInfIrred_primeFilterSup e P₂ hP₂)
  have hslice_le : (z₀, toDual z₀) ∈ firstPartialDom e e h := by
    rw [mem_firstPartialDom, ofDual_toDual, CanonExtDual.le_iff, sliceDual_def,
      val_canonExtHomDual, ← (gc_canonExtHom_canonExtHomRightAdj e e (sliceAtZero h))]
    have hz₀_open : z₀.val ∈ OpenElems e :=
      IsCanonicalExtension.mem_openElems_of_completeInfIrred z₀.completeInfIrred
    rw [canonExtHom_eq_piExt, piExt_eq_sSup_of_mem_openElems e e (sliceAtZero h) hz₀_open,
      piExtOpen_def]
    refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
    simpa [sliceAtZero_apply, h, sup_bot_eq] using ha
  have hslice_nle : (z₀, toDual z₁) ∈ secondPartialDom e e h := by
    rw [mem_secondPartialDom, ofDual_toDual]
    intro hle
    have h1_z₀ : e (1 : Fin 3) ≤ z₀.val :=
      le_sSup (Set.mem_image_of_mem e (show ¬ ((2 : Fin 3) ≤ 1) by decide))
    have h1_slice : e (1 : Fin 3) ≤ (sliceDual e e h z₀).val := by
      rw [sliceDual_def, val_canonExtHomDual,
        ← (gc_canonExtHom_canonExtHomRightAdj e e (sliceAtZero h))]
      have h1_eq : e (1 : Fin 3) = canonExtHom e e (sliceAtZero h) (e 1) := by
        rw [canonExtHom_apply_embed, sliceAtZero_apply]; simp [h]
      exact h1_eq ▸ h1_z₀
    have h1_z₁ : e (1 : Fin 3) ≤ z₁.val := h1_slice.trans (CanonExtDual.le_iff.mp hle)
    have hinf_le : primeFilterInf e P₁ ≤ e (1 : Fin 3) :=
      sInf_le (Set.mem_image_of_mem e (show (1 : Fin 3) ≤ 1 from le_rfl))
    exact not_primeFilterInf_le_primeFilterSup e P₁ hP₁ (hinf_le.trans h1_z₁)
  exact ⟨⟨z₀, z₀, hslice_le⟩, ⟨z₀, z₁, hslice_nle⟩⟩

end Witness

end CanonicalExtOp

end PaperLib.Order.DistributiveLattice
