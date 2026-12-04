module

public import PaperLib.Order.DistributiveLattice.CanonicalExtension.Basic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Canonical Extensions: Sigma and Pi Extensions, Smoothness, Adjoints, and Products

This module constructs the lower (`PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt`)
and upper (`PaperLib.Order.DistributiveLattice.CanonicalExtension.piExt`) extensions of maps
between bounded distributive lattices, proves comparison and open/closed agreement, join and meet
preservation, smoothness of bounded lattice homomorphisms
(`PaperLib.Order.DistributiveLattice.CanonicalExtension.canonExtHom`), existence of adjoints
preserving complete irreducibility, and the canonical extension of binary products
(`PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.prod`).

## Main declarations

- `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExtClosed`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.piExtOpen`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.piExt`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_le_piExt`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_eq_piExt_of_mem_open_or_closed`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_sSup_of_nonempty`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_sSup`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.piExt_sInf_of_nonempty`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.piExt_sInf`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_eq_piExt_of_supBotHom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_eq_piExt_of_infTopHom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.sigmaExt_eq_piExt_of_boundedLatticeHom`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.canonExtHom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.canonExtHomLeftAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.canonExtHomRightAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.gc_canonExtHomLeftAdj_canonExtHom`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.gc_canonExtHom_canonExtHomRightAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.completeSupIrred_canonExtHomLeftAdj`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.completeInfIrred_canonExtHomRightAdj`.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.openElems_prodMap`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.closedElems_prodMap`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.prod`.
-/

public section

open Function OrderDual Set

/-! ### Sigma and Pi extensions, smoothness, and adjoints -/

namespace PaperLib.Order.DistributiveLattice

namespace CanonicalExtension

section Extensions

variable {A B CA CB : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B]
  [BoundedOrder B] [CompleteLattice CA] [CompleteLattice CB]

/-- Value of the sigma extension on a closed element `k`. -/
@[expose] def sigmaExtClosed (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (k : CA) : CB :=
  sInf {eB (f a) | (a : A) (_ : k ≤ eA a)}

/-- The sigma (lower) extension `f^σ : CA → CB` of a map `f : A → B`. -/
@[expose] def sigmaExt (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (u : CA) : CB :=
  sSup {sigmaExtClosed eA eB f k | (k : CA) (_ : k ∈ ClosedElems eA) (_ : k ≤ u)}

/-- Value of the pi extension on an open element `i`. -/
@[expose] def piExtOpen (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (i : CA) : CB :=
  sSup {eB (f a) | (a : A) (_ : eA a ≤ i)}

/-- The pi (upper) extension `f^π : CA → CB` of a map `f : A → B`. -/
@[expose] def piExt (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (u : CA) : CB :=
  sInf {piExtOpen eA eB f i | (i : CA) (_ : i ∈ OpenElems eA) (_ : u ≤ i)}

lemma sigmaExtClosed_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (k : CA) :
    sigmaExtClosed eA eB f k = sInf {eB (f a) | (a : A) (_ : k ≤ eA a)} := rfl

lemma sigmaExt_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (u : CA) :
    sigmaExt eA eB f u =
      sSup {sigmaExtClosed eA eB f k | (k : CA) (_ : k ∈ ClosedElems eA) (_ : k ≤ u)} := rfl

lemma piExtOpen_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (i : CA) :
    piExtOpen eA eB f i = sSup {eB (f a) | (a : A) (_ : eA a ≤ i)} := rfl

lemma piExt_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (u : CA) :
    piExt eA eB f u =
      sInf {piExtOpen eA eB f i | (i : CA) (_ : i ∈ OpenElems eA) (_ : u ≤ i)} := rfl

lemma piExt_eq_ofDual_sigmaExt_dual (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) (u : CA) :
    piExt eA eB f u =
      ofDual (sigmaExt (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB)
        (fun a ↦ toDual (f (ofDual a))) (toDual u)) := by
  rw [piExt_def, sigmaExt_def, ofDual_sSup]
  refine congrArg sInf (Set.ext fun x ↦ ?_)
  have hinner : ∀ i : CA,
      ofDual (sigmaExtClosed (BoundedLatticeHom.dual eA) (BoundedLatticeHom.dual eB)
        (fun a ↦ toDual (f (ofDual a))) (toDual i)) = piExtOpen eA eB f i := fun i ↦ by
    change ofDual (sInf _) = sSup _; rw [ofDual_sInf]
    refine congrArg sSup (Set.ext fun y ↦ ?_)
    have hle : ∀ a : A, toDual i ≤ BoundedLatticeHom.dual eA (toDual a) ↔ eA a ≤ i :=
      fun _ ↦ OrderDual.toDual_le_toDual
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, OrderDual.exists, ofDual_toDual, hle]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, toDual.injective h⟩,
      fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, congrArg toDual hy⟩⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, hui, rfl⟩
    exact ⟨toDual i, (closedElems_dual eA).mpr hi, OrderDual.toDual_le_toDual.mpr hui,
      congrArg toDual (hinner i).symm⟩
  · rintro ⟨k, hk, hku, h⟩
    exact ⟨ofDual k, (closedElems_dual eA).mp hk, OrderDual.ofDual_le_ofDual.mpr hku,
      (hinner (ofDual k)).symm.trans (by simpa using congrArg ofDual h)⟩

lemma sigmaExtClosed_mono (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) : Monotone (sigmaExtClosed eA eB f) := fun _ _ hle ↦
  sInf_le_sInf fun _ ⟨a, ha, h⟩ ↦ ⟨a, hle.trans ha, h⟩

lemma piExtOpen_mono (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    (f : A → B) : Monotone (piExtOpen eA eB f) := fun _ _ hle ↦
  sSup_le_sSup fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha.trans hle, h⟩

theorem sigmaExt_eq_sInf_of_mem_closedElems (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (f : A → B) {k : CA} (hk : k ∈ ClosedElems eA) :
    sigmaExt eA eB f k = sigmaExtClosed eA eB f k :=
  le_antisymm (sSup_le (by rintro _ ⟨_, _, hle, rfl⟩; exact sigmaExtClosed_mono eA eB f hle))
    (le_sSup ⟨k, hk, le_rfl, rfl⟩)

theorem piExt_eq_sSup_of_mem_openElems (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) (f : A → B) {i : CA} (hi : i ∈ OpenElems eA) :
    piExt eA eB f i = piExtOpen eA eB f i :=
  le_antisymm (sInf_le ⟨i, hi, le_rfl, rfl⟩)
    (le_sInf (by rintro _ ⟨_, _, hle, rfl⟩; exact piExtOpen_mono eA eB f hle))

theorem sigmaExt_mono (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB) (f : A → B) :
    Monotone (sigmaExt eA eB f) := fun _ _ hle ↦
  sSup_le_sSup fun _ ⟨k, hk, hku, h⟩ ↦ ⟨k, hk, hku.trans hle, h⟩

theorem piExt_mono (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB) (f : A → B) :
    Monotone (piExt eA eB f) := fun _ _ hle ↦
  sInf_le_sInf fun _ ⟨i, hi, hui, h⟩ ↦ ⟨i, hi, hle.trans hui, h⟩

section MonotoneMap

variable {eA : BoundedLatticeHom A CA} {eB : BoundedLatticeHom B CB}

@[simp, grind =]
theorem sigmaExt_apply_embed [IsCanonicalExtension eA] {f : A → B} (hf : Monotone f) (a : A) :
    sigmaExt eA eB f (eA a) = eB (f a) := by
  rw [sigmaExt_eq_sInf_of_mem_closedElems eA eB f (embed_mem_closedElems eA a)]
  refine le_antisymm (sInf_le ⟨a, le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨b, hba, rfl⟩; exact OrderHomClass.mono eB (hf (IsCanonicalExtension.le_iff_le.mp hba))

@[simp, grind =]
theorem piExt_apply_embed [IsCanonicalExtension eA] {f : A → B} (hf : Monotone f) (a : A) :
    piExt eA eB f (eA a) = eB (f a) := by
  rw [piExt_eq_ofDual_sigmaExt_dual]
  have hf' : Monotone (fun x : Aᵒᵈ ↦ toDual (f (ofDual x))) :=
    fun _ _ h ↦ OrderDual.toDual_le_toDual.mpr (hf (OrderDual.ofDual_le_ofDual.mpr h))
  exact congrArg ofDual
    (sigmaExt_apply_embed (eA := BoundedLatticeHom.dual eA) (eB := BoundedLatticeHom.dual eB)
      hf' (toDual a))

theorem sigmaExt_le_piExt [heA : IsCanonicalExtension eA] (f : A → B) (u : CA) :
    sigmaExt eA eB f u ≤ piExt eA eB f u := by
  refine sSup_le ?_; rintro _ ⟨k, hk, hku, rfl⟩
  refine le_sInf ?_; rintro _ ⟨i, hi, hui, rfl⟩
  obtain ⟨a, hka, hai⟩ := heA.exists_embed_between hk hi (hku.trans hui)
  change sInf {eB (f b) | (b : A) (_ : k ≤ eA b)} ≤ sSup {eB (f b) | (b : A) (_ : eA b ≤ i)}
  exact le_trans (sInf_le (a := eB (f a)) ⟨a, hka, rfl⟩) (le_sSup ⟨a, hai, rfl⟩)

theorem sigmaExt_eq_piExt_of_mem_closedElems [IsCanonicalExtension eA] {f : A → B}
    (hf : Monotone f) {k : CA} (hk : k ∈ ClosedElems eA) :
    sigmaExt eA eB f k = piExt eA eB f k := by
  refine le_antisymm (sigmaExt_le_piExt f k) ?_
  rw [sigmaExt_eq_sInf_of_mem_closedElems eA eB f hk]
  exact le_sInf fun _ ⟨a, hka, h⟩ ↦ h ▸ (piExt_mono eA eB f hka).trans_eq (piExt_apply_embed hf a)

theorem sigmaExt_eq_piExt_of_mem_openElems [IsCanonicalExtension eA] {f : A → B}
    (hf : Monotone f) {i : CA} (hi : i ∈ OpenElems eA) :
    sigmaExt eA eB f i = piExt eA eB f i := by
  refine le_antisymm (sigmaExt_le_piExt f i) ?_
  rw [piExt_eq_sSup_of_mem_openElems eA eB f hi]
  exact sSup_le fun _ ⟨a, hai, h⟩ ↦ h ▸ (sigmaExt_apply_embed hf a).symm.trans_le
    (sigmaExt_mono eA eB f hai)

theorem sigmaExt_eq_piExt_of_mem_open_or_closed [IsCanonicalExtension eA] {f : A → B}
    (hf : Monotone f) {u : CA} (hu : u ∈ OpenElems eA ∪ ClosedElems eA) :
    sigmaExt eA eB f u = piExt eA eB f u :=
  hu.elim (sigmaExt_eq_piExt_of_mem_openElems hf) (sigmaExt_eq_piExt_of_mem_closedElems hf)

private lemma finset_nonempty_sup_map {f : A → B} (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂)
    {s : Finset A} (hs : s.Nonempty) : f (s.sup id) = s.sup f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha _hs ih => rw [Finset.sup_cons, Finset.sup_cons, id, hsup, ih]

private lemma sigmaExt_sSup_aux [heA : IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (_hf : Monotone f) (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂)
    (S : Set CA) (h_empty : S = ∅ → f ⊥ = ⊥) :
    sigmaExt eA eB f (sSup S) = ⨆ u ∈ S, sigmaExt eA eB f u := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ sigmaExt_mono eA eB f (le_sSup hu))
  have hd := IsCanonicalExtension.isInfDense_completeInfIrred eB
  rw [hd.le_iff]; rintro m hm hle_m; simp only [Set.mem_ofPred_eq] at hm
  rw [sigmaExt_def]; refine sSup_le ?_; rintro _ ⟨k, hk, hksup, rfl⟩
  let W : Set A := {a : A | eB (f a) ≤ m}
  have hS_le_W : ∀ u ∈ S, u ≤ sSup (eA '' W) := fun u hu ↦ by
    have hum : sigmaExt eA eB f u ≤ m := (le_iSup₂ u hu).trans hle_m
    rw [sigmaExt_def] at hum
    rw [heA.dense_closed_eq_sSup eA u]; refine sSup_le ?_; rintro k' ⟨hk', hk'u⟩
    have hsub : sigmaExtClosed eA eB f k' ≤ sigmaExt eA eB f u := le_sSup ⟨k', hk', hk'u, rfl⟩
    have hk'm : sInf {eB (f a) | (a : A) (_ : k' ≤ eA a)} ≤ m :=
      hsub.trans ((le_iSup₂ u hu).trans hle_m)
    obtain ⟨_, ⟨a, hka, haEq⟩, ham⟩ :=
      (IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eB hm).mp hk'm
    exact hka.trans (le_sSup (Set.mem_image_of_mem eA (haEq.le.trans ham)))
  have hk_eq := closedElems_eq_sInf eA hk
  have hksup_W : sInf (eA '' {a : A | k ≤ eA a}) ≤ sSup (eA '' W) :=
    hk_eq ▸ hksup.trans (sSup_le hS_le_W)
  obtain ⟨T', W', hT', hW', hT'W'⟩ := heA.isCompact _ _ hksup_W
  have hk_le_W' : k ≤ W'.sup eA := by
    calc k ≤ T'.inf eA := by
          conv_lhs => rw [hk_eq]
          rw [Finset.inf_eq_iInf]
          exact le_iInf₂ fun a ha ↦ sInf_le (Set.mem_image_of_mem eA (hT' ha))
      _ ≤ W'.sup eA := hT'W'
  change sInf {eB (f a) | (a : A) (_ : k ≤ eA a)} ≤ m
  rcases W'.eq_empty_or_nonempty with rfl | hW'_ne
  · have hk_bot : k = ⊥ := le_bot_iff.mp (by simpa using hk_le_W')
    rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · refine le_trans (sInf_le (a := eB (f ⊥)) ⟨⊥, by simp [hk_bot], rfl⟩) ?_; simp [h_empty rfl]
    · exact (sigmaExt_eq_sInf_of_mem_closedElems eA eB f hk).symm.trans_le
        ((sigmaExt_mono eA eB f (hk_bot ▸ bot_le : k ≤ u₀)).trans ((le_iSup₂ u₀ hu₀).trans hle_m))
  · refine le_trans (sInf_le (a := eB (f (W'.sup id)))
      ⟨W'.sup id, by rw [map_finset_sup]; exact hk_le_W', rfl⟩) ?_
    rw [finset_nonempty_sup_map hsup hW'_ne, map_finset_sup]
    exact Finset.sup_le fun a ha ↦ hW' ha

/-- If `f` preserves binary joins, `sigmaExt` preserves all nonempty joins. -/
theorem sigmaExt_sSup_of_nonempty [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) {S : Set CA} (hS : S.Nonempty) :
    sigmaExt eA eB f (sSup S) = ⨆ u ∈ S, sigmaExt eA eB f u :=
  sigmaExt_sSup_aux
    (fun a₁ a₂ h ↦ by have := hsup a₁ a₂; rw [sup_eq_right.mpr h] at this; exact this ▸ le_sup_left)
    hsup S fun h ↦ absurd h hS.ne_empty

/-- If `f` preserves binary joins and `⊥`, `sigmaExt` preserves all joins. -/
theorem sigmaExt_sSup [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥) (S : Set CA) :
    sigmaExt eA eB f (sSup S) = ⨆ u ∈ S, sigmaExt eA eB f u :=
  sigmaExt_sSup_aux
    (fun a₁ a₂ h ↦ by have := hsup a₁ a₂; rw [sup_eq_right.mpr h] at this; exact this ▸ le_sup_left)
    hsup S fun _ ↦ hbot

private lemma piExt_sInf_aux [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (S : Set CA)
    (h_empty : S = ∅ → f ⊤ = ⊤) :
    piExt eA eB f (sInf S) = ⨅ u ∈ S, piExt eA eB f u := by
  let f' : Aᵒᵈ → Bᵒᵈ := fun a ↦ toDual (f (ofDual a))
  have hf'_sup : ∀ a₁ a₂ : Aᵒᵈ, f' (a₁ ⊔ a₂) = f' a₁ ⊔ f' a₂ := fun a₁ a₂ ↦
    congrArg toDual (hinf (ofDual a₁) (ofDual a₂))
  have hm : ∀ a₁ a₂ : Aᵒᵈ, a₁ ≤ a₂ → f' a₁ ≤ f' a₂ := fun a₁ a₂ h ↦ by
    have := hf'_sup a₁ a₂; rw [sup_eq_right.mpr h] at this; exact this ▸ le_sup_left
  have h := congrArg ofDual (sigmaExt_sSup_aux (eA := BoundedLatticeHom.dual eA)
    (eB := BoundedLatticeHom.dual eB) hm hf'_sup (toDual '' S)
    fun hS ↦ congrArg toDual (h_empty (by simpa using hS)))
  have himg : ofDual ⁻¹' S = toDual '' S := by ext x; simp
  rw [piExt_eq_ofDual_sigmaExt_dual, toDual_sInf, himg]
  simp only [ofDual_iSup] at h
  refine h.trans (le_antisymm (le_iInf₂ fun u hu ↦ ?_) (le_iInf₂ ?_))
  · exact (iInf₂_le (toDual u) (Set.mem_image_of_mem toDual hu)).trans_eq
      (piExt_eq_ofDual_sigmaExt_dual eA eB f u).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact (iInf₂_le v hv).trans_eq (piExt_eq_ofDual_sigmaExt_dual eA eB f v)

/-- If `f` preserves binary meets, `piExt` preserves all nonempty meets. -/
theorem piExt_sInf_of_nonempty [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) {S : Set CA} (hS : S.Nonempty) :
    piExt eA eB f (sInf S) = ⨅ u ∈ S, piExt eA eB f u :=
  piExt_sInf_aux hinf S fun h ↦ absurd h hS.ne_empty

/-- If `f` preserves binary meets and `⊤`, `piExt` preserves all meets. -/
theorem piExt_sInf [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤) (S : Set CA) :
    piExt eA eB f (sInf S) = ⨅ u ∈ S, piExt eA eB f u :=
  piExt_sInf_aux hinf S fun _ ↦ htop

/-- Every map preserving binary joins and `⊥` is smooth: `sigmaExt = piExt`. -/
theorem sigmaExt_eq_piExt_of_supBotHom [heA : IsCanonicalExtension eA]
    [IsCanonicalExtension eB] {f : A → B}
    (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥) (u : CA) :
    sigmaExt eA eB f u = piExt eA eB f u := by
  have hf : Monotone f := fun a₁ a₂ h ↦ by
    have := hsup a₁ a₂; rw [sup_eq_right.mpr h] at this; exact this ▸ le_sup_left
  refine le_antisymm (sigmaExt_le_piExt f u) ?_
  have hd := IsCanonicalExtension.isInfDense_completeInfIrred eB
  rw [hd.le_iff]; rintro m hm hum; simp only [Set.mem_ofPred_eq] at hm
  let I : Set A := {a : A | eB (f a) ≤ m}; let o : CA := sSup (eA '' I)
  have huo : u ≤ o := by
    rw [heA.dense_closed_eq_sSup eA u]; refine sSup_le ?_; rintro k ⟨hk, hku⟩
    have hsub : sigmaExtClosed eA eB f k ≤ sigmaExt eA eB f u := le_sSup ⟨k, hk, hku, rfl⟩
    have hkm : sInf {eB (f a) | (a : A) (_ : k ≤ eA a)} ≤ m := hsub.trans hum
    obtain ⟨_, ⟨a, hka, haEq⟩, ham⟩ :=
      (IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eB hm).mp hkm
    exact hka.trans (le_sSup (Set.mem_image_of_mem eA (haEq.le.trans ham)))
  have ho_le_m : piExt eA eB f o ≤ m := by
    rw [piExt_eq_sSup_of_mem_openElems eA eB f ⟨I, rfl⟩]
    refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
    obtain ⟨S', T', hS', hT', hST⟩ := heA.isCompact {a} I (by simpa using ha)
    have ha_le : eA a ≤ T'.sup eA :=
      ((Finset.inf_eq_iInf S' eA).symm ▸
        le_iInf₂ fun x hx ↦ by rw [show x = a from hS' hx]).trans hST
    rcases T'.eq_empty_or_nonempty with rfl | hT'_ne
    · have ha_bot : a = ⊥ := le_bot_iff.mp (by
        rw [Finset.sup_empty, ← map_bot eA, IsCanonicalExtension.le_iff_le] at ha_le; exact ha_le)
      simp [ha_bot, hbot]
    · have ha_le' : eA a ≤ eA (T'.sup id) := by simpa [map_finset_sup] using ha_le
      calc eB (f a) ≤ eB (f (T'.sup id)) :=
            OrderHomClass.mono eB (hf (IsCanonicalExtension.le_iff_le.mp ha_le'))
        _ = T'.sup (eB ∘ f) := by rw [finset_nonempty_sup_map hsup hT'_ne, map_finset_sup]
        _ ≤ m := Finset.sup_le fun b hb ↦ hT' hb
  exact (piExt_mono eA eB f huo).trans ho_le_m

/-- Every map preserving binary meets and `⊤` is smooth: `sigmaExt = piExt`. -/
theorem sigmaExt_eq_piExt_of_infTopHom [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    {f : A → B} (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤) (u : CA) :
    sigmaExt eA eB f u = piExt eA eB f u := by
  let f' : Aᵒᵈ → Bᵒᵈ := fun a ↦ toDual (f (ofDual a))
  have hf'_sup : ∀ a₁ a₂ : Aᵒᵈ, f' (a₁ ⊔ a₂) = f' a₁ ⊔ f' a₂ := fun a₁ a₂ ↦
    congrArg toDual (hinf (ofDual a₁) (ofDual a₂))
  have h := congrArg ofDual (sigmaExt_eq_piExt_of_supBotHom (eA := BoundedLatticeHom.dual eA)
    (eB := BoundedLatticeHom.dual eB) hf'_sup (congrArg toDual htop) (toDual u))
  have hpi := piExt_eq_ofDual_sigmaExt_dual eA eB f u
  have hsig := congrArg ofDual (piExt_eq_ofDual_sigmaExt_dual (BoundedLatticeHom.dual eA)
    (BoundedLatticeHom.dual eB) f' (toDual u))
  exact hsig.trans (h.symm.trans hpi.symm)

theorem sigmaExt_eq_piExt_of_boundedLatticeHom [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) (u : CA) : sigmaExt eA eB h u = piExt eA eB h u :=
  sigmaExt_eq_piExt_of_supBotHom (map_sup h) (map_bot h) u

/-- The canonical extension `h^δ : CA → CB` of a bounded lattice homomorphism `h : A → B`. -/
@[expose] noncomputable def canonExtHom (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) : CompleteLatticeHom CA CB where
  toFun := sigmaExt eA eB h
  map_sSup' S := by rw [sigmaExt_sSup (map_sup h) (map_bot h) S, sSup_image]
  map_sInf' S := by
    simp_rw [sigmaExt_eq_piExt_of_boundedLatticeHom (eA := eA) (eB := eB) h]
    rw [piExt_sInf (map_inf h) (map_top h) S, sInf_image]

lemma canonExtHom_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] (h : BoundedLatticeHom A B) :
    ⇑(canonExtHom eA eB h) = sigmaExt eA eB h := rfl

lemma canonExtHom_eq_piExt (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] (h : BoundedLatticeHom A B) (u : CA) :
    canonExtHom eA eB h u = piExt eA eB h u :=
  sigmaExt_eq_piExt_of_boundedLatticeHom h u

@[simp, grind =]
theorem canonExtHom_apply_embed (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] (h : BoundedLatticeHom A B) (a : A) :
    canonExtHom eA eB h (eA a) = eB (h a) := sigmaExt_apply_embed (OrderHomClass.mono h) a

/-- Left adjoint of `canonExtHom eA eB h`. -/
@[expose] noncomputable def canonExtHomLeftAdj (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) (v : CB) : CA :=
  sInf {u : CA | v ≤ canonExtHom eA eB h u}

/-- Right adjoint of `canonExtHom eA eB h`. -/
@[expose] noncomputable def canonExtHomRightAdj (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) (v : CB) : CA :=
  sSup {u : CA | canonExtHom eA eB h u ≤ v}

lemma canonExtHomLeftAdj_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] (h : BoundedLatticeHom A B) (v : CB) :
    canonExtHomLeftAdj eA eB h v = sInf {u : CA | v ≤ canonExtHom eA eB h u} := rfl

lemma canonExtHomRightAdj_def (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [IsCanonicalExtension eA] [IsCanonicalExtension eB] (h : BoundedLatticeHom A B) (v : CB) :
    canonExtHomRightAdj eA eB h v = sSup {u : CA | canonExtHom eA eB h u ≤ v} := rfl

/-- Galois connection between `canonExtHomLeftAdj` and `canonExtHom`. -/
theorem gc_canonExtHomLeftAdj_canonExtHom (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) :
    GaloisConnection (canonExtHomLeftAdj eA eB h) (canonExtHom eA eB h) := fun v u ↦
  ⟨fun hle ↦ (le_sInf (by rintro _ ⟨u', hu', rfl⟩; exact hu')).trans_eq
      (map_sInf _ _).symm |>.trans (OrderHomClass.mono (canonExtHom eA eB h) hle),
    fun hle ↦ sInf_le hle⟩

/-- Galois connection between `canonExtHom` and `canonExtHomRightAdj`. -/
theorem gc_canonExtHom_canonExtHomRightAdj (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) :
    GaloisConnection (canonExtHom eA eB h) (canonExtHomRightAdj eA eB h) := fun u v ↦
  ⟨fun hle ↦ le_sSup hle,
    fun hle ↦ (OrderHomClass.mono (canonExtHom eA eB h) hle).trans_eq (map_sSup _ _) |>.trans
      (sSup_le (by rintro _ ⟨u', hu', rfl⟩; exact hu'))⟩

/-- `canonExtHomLeftAdj` preserves completely join-irreducible elements. -/
theorem completeSupIrred_canonExtHomLeftAdj (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) {j : CB} (hj : CompleteSupIrred j) :
    CompleteSupIrred (canonExtHomLeftAdj eA eB h j) := fun S hS ↦ by
  have hle : j ≤ sSup (canonExtHom eA eB h '' S) := by
    rw [← map_sSup]; exact (gc_canonExtHomLeftAdj_canonExtHom eA eB h _ _).mp hS.le
  obtain ⟨_, ⟨u, huS, rfl⟩, hju⟩ :=
    (IsCanonicalExtension.le_sSup_iff_of_completeSupIrred eB hj).mp hle
  exact le_antisymm (hS ▸ le_sSup huS) ((gc_canonExtHomLeftAdj_canonExtHom eA eB h _ _).mpr hju)
    ▸ huS

/-- `canonExtHomRightAdj` preserves completely meet-irreducible elements. -/
theorem completeInfIrred_canonExtHomRightAdj (eA : BoundedLatticeHom A CA)
    (eB : BoundedLatticeHom B CB) [IsCanonicalExtension eA] [IsCanonicalExtension eB]
    (h : BoundedLatticeHom A B) {m : CB} (hm : CompleteInfIrred m) :
    CompleteInfIrred (canonExtHomRightAdj eA eB h m) := fun S hS ↦ by
  have hle : sInf (canonExtHom eA eB h '' S) ≤ m := by
    rw [← map_sInf]; exact (gc_canonExtHom_canonExtHomRightAdj eA eB h _ _).mpr hS.ge
  obtain ⟨_, ⟨u, huS, rfl⟩, hum⟩ :=
    (IsCanonicalExtension.sInf_le_iff_of_completeInfIrred eB hm).mp hle
  exact le_antisymm ((gc_canonExtHom_canonExtHomRightAdj eA eB h _ _).mp hum) (hS ▸ sInf_le huS)
    ▸ huS

end MonotoneMap

end Extensions

/-! ### Product of canonical extensions -/

section ProductCanonicalExt

variable {A B CA CB : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B]
  [BoundedOrder B] [CompleteLattice CA] [CompleteLattice CB]

@[simp, grind =]
theorem openElems_prodMap (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB) :
    OpenElems (BoundedLatticeHom.prodMap eA eB) = OpenElems eA ×ˢ OpenElems eB := by
  ext ⟨u, v⟩
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨⟨Prod.fst '' S, ?_⟩, ⟨Prod.snd '' S, ?_⟩⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  · simpa [Prod.fst_sSup, Set.image_image] using congrArg Prod.fst hS
  · simpa [Prod.snd_sSup, Set.image_image] using congrArg Prod.snd hS
  · dsimp only at hu hv
    refine ⟨{a : A | eA a ≤ u} ×ˢ {b : B | eB b ≤ v}, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [Prod.fst_sSup]
      refine le_antisymm ?_ (sSup_le ?_)
      · conv_lhs => rw [openElems_eq_sSup eA hu]
        refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
        exact le_sSup
          ⟨BoundedLatticeHom.prodMap eA eB (a, ⊥), ⟨(a, ⊥), ⟨ha, by simp⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨⟨a, _⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
        exact ha
    · dsimp only
      rw [Prod.snd_sSup]
      refine le_antisymm ?_ (sSup_le ?_)
      · conv_lhs => rw [openElems_eq_sSup eB hv]
        refine sSup_le ?_; rintro _ ⟨b, hb, rfl⟩
        exact le_sSup
          ⟨BoundedLatticeHom.prodMap eA eB (⊥, b), ⟨(⊥, b), ⟨by simp, hb⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨⟨_, b⟩, ⟨_, hb⟩, rfl⟩, rfl⟩
        exact hb

@[simp, grind =]
theorem closedElems_prodMap (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB) :
    ClosedElems (BoundedLatticeHom.prodMap eA eB) = ClosedElems eA ×ˢ ClosedElems eB := by
  ext ⟨u, v⟩
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨⟨Prod.fst '' S, ?_⟩, ⟨Prod.snd '' S, ?_⟩⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  · simpa [Prod.fst_sInf, Set.image_image] using congrArg Prod.fst hS
  · simpa [Prod.snd_sInf, Set.image_image] using congrArg Prod.snd hS
  · dsimp only at hu hv
    refine ⟨{a : A | u ≤ eA a} ×ˢ {b : B | v ≤ eB b}, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [Prod.fst_sInf]
      refine le_antisymm (le_sInf ?_) ?_
      · rintro _ ⟨_, ⟨⟨a, _⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
        exact ha
      · conv_rhs => rw [closedElems_eq_sInf eA hu]
        refine le_sInf ?_; rintro _ ⟨a, ha, rfl⟩
        exact sInf_le
          ⟨BoundedLatticeHom.prodMap eA eB (a, ⊤), ⟨(a, ⊤), ⟨ha, by simp⟩, rfl⟩, rfl⟩
    · dsimp only
      rw [Prod.snd_sInf]
      refine le_antisymm (le_sInf ?_) ?_
      · rintro _ ⟨_, ⟨⟨_, b⟩, ⟨_, hb⟩, rfl⟩, rfl⟩
        exact hb
      · conv_rhs => rw [closedElems_eq_sInf eB hv]
        refine le_sInf ?_; rintro _ ⟨b, hb, rfl⟩
        exact sInf_le
          ⟨BoundedLatticeHom.prodMap eA eB (⊤, b), ⟨(⊤, b), ⟨by simp, hb⟩, rfl⟩, rfl⟩

/-- Product of two canonical extensions is a canonical extension of the product lattice. -/
instance IsCanonicalExtension.prod (eA : BoundedLatticeHom A CA) (eB : BoundedLatticeHom B CB)
    [heA : IsCanonicalExtension eA] [heB : IsCanonicalExtension eB] :
    IsCanonicalExtension (BoundedLatticeHom.prodMap eA eB) where
  inj := heA.inj.prodMap heB.inj
  isDense := ⟨fun ⟨u, v⟩ ↦ by
    obtain ⟨S₁, hS₁, hu⟩ := heA.isDense.1 u; obtain ⟨S₂, hS₂, hv⟩ := heB.isDense.1 v
    refine ⟨insert ⊥ S₁ ×ˢ insert ⊥ S₂, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_, Prod.ext ?_ ?_⟩
    · rw [closedElems_prodMap]
      exact ⟨hx.elim (· ▸ bot_mem_closedElems eA) (hS₁ ·),
        hy.elim (· ▸ bot_mem_closedElems eB) (hS₂ ·)⟩
    · rw [Prod.fst_sSup, sSup_image]
      exact le_antisymm
        (hu ▸ sSup_le fun x hx ↦ le_iSup₂_of_le (x, ⊥) ⟨Or.inr hx, Or.inl rfl⟩ le_rfl)
        (iSup₂_le fun ⟨x, _⟩ ⟨hx, _⟩ ↦ hu ▸ hx.elim (· ▸ bot_le) le_sSup)
    · rw [Prod.snd_sSup, sSup_image]
      exact le_antisymm
        (hv ▸ sSup_le fun y hy ↦ le_iSup₂_of_le (⊥, y) ⟨Or.inl rfl, Or.inr hy⟩ le_rfl)
        (iSup₂_le fun ⟨_, y⟩ ⟨_, hy⟩ ↦ hv ▸ hy.elim (· ▸ bot_le) le_sSup),
    fun ⟨u, v⟩ ↦ by
    obtain ⟨S₁, hS₁, hu⟩ := heA.isDense.2 u; obtain ⟨S₂, hS₂, hv⟩ := heB.isDense.2 v
    refine ⟨insert ⊤ S₁ ×ˢ insert ⊤ S₂, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_, Prod.ext ?_ ?_⟩
    · rw [openElems_prodMap]
      exact ⟨hx.elim (· ▸ top_mem_openElems eA) (hS₁ ·),
        hy.elim (· ▸ top_mem_openElems eB) (hS₂ ·)⟩
    · rw [Prod.fst_sInf, sInf_image]
      exact le_antisymm (le_iInf₂ fun ⟨x, _⟩ ⟨hx, _⟩ ↦ hu ▸ hx.elim (· ▸ le_top) sInf_le)
        (hu ▸ le_sInf fun x hx ↦ iInf₂_le_of_le (x, ⊤) ⟨Or.inr hx, Or.inl rfl⟩ le_rfl)
    · rw [Prod.snd_sInf, sInf_image]
      exact le_antisymm (le_iInf₂ fun ⟨_, y⟩ ⟨_, hy⟩ ↦ hv ▸ hy.elim (· ▸ le_top) sInf_le)
        (hv ▸ le_sInf fun y hy ↦ iInf₂_le_of_le (⊤, y) ⟨Or.inl rfl, Or.inr hy⟩ le_rfl)⟩
  isCompact S T hST := by
    classical
    obtain ⟨S₁', T₁', hS₁', hT₁', hle₁⟩ := heA.isCompact (Prod.fst '' S) (Prod.fst '' T) (by
      simpa [Prod.fst_sInf, Prod.fst_sSup, Set.image_image] using (Prod.le_def.mp hST).1)
    obtain ⟨S₂', T₂', hS₂', hT₂', hle₂⟩ := heB.isCompact (Prod.snd '' S) (Prod.snd '' T) (by
      simpa [Prod.snd_sInf, Prod.snd_sSup, Set.image_image] using (Prod.le_def.mp hST).2)
    choose fS₁ hfS₁_mem hfS₁_eq using fun a (ha : a ∈ S₁') ↦ hS₁' ha
    choose fS₂ hfS₂_mem hfS₂_eq using fun b (hb : b ∈ S₂') ↦ hS₂' hb
    choose fT₁ hfT₁_mem hfT₁_eq using fun a (ha : a ∈ T₁') ↦ hT₁' ha
    choose fT₂ hfT₂_mem hfT₂_eq using fun b (hb : b ∈ T₂') ↦ hT₂' hb
    let SA := S₁'.attach.image fun a ↦ fS₁ a.1 a.2
    let SB := S₂'.attach.image fun b ↦ fS₂ b.1 b.2
    let TA := T₁'.attach.image fun a ↦ fT₁ a.1 a.2
    let TB := T₂'.attach.image fun b ↦ fT₂ b.1 b.2
    refine ⟨SA ∪ SB, TA ∪ TB, ?_, ?_, Prod.le_def.mpr ⟨?_, ?_⟩⟩
    · intro p hp; rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp | hp
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact hfS₁_mem a ha
      · obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact hfS₂_mem b hb
    · intro p hp; rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp | hp
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact hfT₁_mem a ha
      · obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact hfT₂_mem b hb
    · calc ((SA ∪ SB).inf (BoundedLatticeHom.prodMap eA eB)).1
          ≤ (SA.inf (BoundedLatticeHom.prodMap eA eB)).1 :=
            (Prod.le_def.mp (Finset.inf_mono
              (f := ⇑(BoundedLatticeHom.prodMap eA eB)) Finset.subset_union_left)).1
        _ ≤ S₁'.inf eA := Finset.le_inf fun a ha ↦ (Prod.le_def.mp (Finset.inf_le
            (f := ⇑(BoundedLatticeHom.prodMap eA eB))
            (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))).1
            |>.trans_eq (by simp [hfS₁_eq a ha])
        _ ≤ T₁'.sup eA := hle₁
        _ ≤ (TA.sup (BoundedLatticeHom.prodMap eA eB)).1 := Finset.sup_le fun a ha ↦
            (Prod.le_def.mp (Finset.le_sup (f := ⇑(BoundedLatticeHom.prodMap eA eB))
              (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))).1
            |>.trans_eq' (by simp [hfT₁_eq a ha])
        _ ≤ ((TA ∪ TB).sup (BoundedLatticeHom.prodMap eA eB)).1 :=
            (Prod.le_def.mp (Finset.sup_mono
              (f := ⇑(BoundedLatticeHom.prodMap eA eB)) Finset.subset_union_left)).1
    · calc ((SA ∪ SB).inf (BoundedLatticeHom.prodMap eA eB)).2
          ≤ (SB.inf (BoundedLatticeHom.prodMap eA eB)).2 :=
            (Prod.le_def.mp (Finset.inf_mono
              (f := ⇑(BoundedLatticeHom.prodMap eA eB)) Finset.subset_union_right)).2
        _ ≤ S₂'.inf eB := Finset.le_inf fun b hb ↦ (Prod.le_def.mp (Finset.inf_le
            (f := ⇑(BoundedLatticeHom.prodMap eA eB))
            (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩))).2
            |>.trans_eq (by simp [hfS₂_eq b hb])
        _ ≤ T₂'.sup eB := hle₂
        _ ≤ (TB.sup (BoundedLatticeHom.prodMap eA eB)).2 := Finset.sup_le fun b hb ↦
            (Prod.le_def.mp (Finset.le_sup (f := ⇑(BoundedLatticeHom.prodMap eA eB))
              (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩))).2
            |>.trans_eq' (by simp [hfT₂_eq b hb])
        _ ≤ ((TA ∪ TB).sup (BoundedLatticeHom.prodMap eA eB)).2 :=
            (Prod.le_def.mp (Finset.sup_mono
              (f := ⇑(BoundedLatticeHom.prodMap eA eB)) Finset.subset_union_right)).2

end ProductCanonicalExt

end CanonicalExtension

end PaperLib.Order.DistributiveLattice
