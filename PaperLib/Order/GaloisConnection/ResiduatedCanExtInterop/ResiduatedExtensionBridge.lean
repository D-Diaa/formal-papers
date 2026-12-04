module

public import PaperLib.Order.CompleteLattice.CanonicalExtension
public import PaperLib.Order.Lattice.CanonicalExtension.Basic
public import PaperLib.Order.Lattice.ResiduatedSpectrum.Basic

import PaperLib.Logic.NonClassical.ResiduatedLattice
import PaperLib.Order.BooleanAlgebra.CanonicalExtension
import PaperLib.Order.DistributiveLattice.CanonicalExtTripleInterop.CanonicalExtensionBridge
import PaperLib.Order.Lattice.CanonicalExtension.Distrib
import PaperLib.Order.Lattice.FilterIdeal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PrimeIdeal
import Mathlib.Order.PrimeSeparator
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WithBot

/-!
# Gehrke–Harding `σ`/`π`-Extensions, Adjoint Lifts, and Residuated Canonical Extensions

This module develops Gehrke–Harding lower (`f^σ`) and upper (`f^π`) canonical extensions of
monotone maps, lifts Galois connections to adjoint pairs `(f^σ, g^π)`, constructs unique smooth
`CompleteLatticeHom` lifts of `BoundedLatticeHom`s, equips canonical extensions of bounded
commutative residuated lattices with `(sigmaMul, piHimp)`, and connects
`HeytingAlgebra.toCommResiduatedLattice`, `LinearOrder.toCommResiduatedLattice`,
`RLHom.toBoundedLatticeHom`, and `RLHom.id` (`PaperLib.Order.Lattice.ResiduatedSpectrum.Basic`)
with Heyting-implication-preserving lifts on `L^δ`.

## Main declarations

- **Gehrke–Harding `σ`/`π`-extensions**: `mapSigmaExtClosed`, `mapSigmaExt`, `mapPiExtOpen`,
  `mapPiExt` (with monotonicity, closed/open evaluation, and embedding lemmas),
  `isClosedElem_mapSigmaExt_of_isClosedElem`, `isOpenElem_mapPiExt_of_isOpenElem`,
  `mapSigmaExt_le_mapPiExt`, `mapSigmaExt_eq_mapPiExt_of_isClosedElem`,
  `mapSigmaExt_eq_mapPiExt_of_isOpenElem`, `mapSigmaExt_eq_sigmaExt`, `mapPiExt_eq_piExt`,
  `mapSigmaExt_id`, `mapPiExt_id`.
- **Galois connection and smooth lifts**: `sigmaPiExtension_galoisConnection_adj`,
  `mapSigmaExt_sSup_of_galoisConnection`, `mapPiExt_sInf_of_galoisConnection`,
  `canonicalExtension_sigmaPi_galoisConnection_adj`, `mapSigmaExt_sSup_of_supBotHom`,
  `mapPiExt_sInf_of_infTopHom`, `mapSigmaExt_eq_mapPiExt_of_supBotHom`,
  `mapSigmaExt_eq_mapPiExt_of_infTopHom`, `completeLatticeHom_eq_of_emb_eq`, `smoothLift`,
  `smoothLift_eq_mapPiExt`, `smoothLift_emb`, `smoothLift_id`, `smoothLift_comp`,
  `canonicalExt_boundedLatticeHom_smoothLift`.
- **Residuated and Heyting canonical extensions**: `sigmaMulClosed`, `sigmaMul`,
  `piHimpClosedOpen`, `piHimp`, `sigmaMul_of_isClosedElem`, `sigmaMul_le_iff_le_piHimp`,
  `sigmaMul_comm`, `sigmaMul_assoc`, `sigmaMul_one_right`, `one_sigmaMul`,
  `canonCommResiduatedLattice`, `isIntegralResiduated_canonCommResiduatedLattice`,
  `embRLHom`, `embRLHom_apply`, `isCanonicalExtension_map_himp`, `heytingEmbRLHom`,
  `heytingEmbRLHom_apply`, `heytingToResiduated_rlHom_preservesImp`,
  `heytingToResiduated_rlHom_id`, `linearOrder_toCommResiduatedLattice_eq_heyting`,
  `linearOrder_isCanonicalExtension_map_godelImp`.
- **Separation example**: `exists_monotone_sigmaExt_lt_piExt`.
-/

public section

universe u v w z

open Set

namespace Order.CanonicalExtSiloInterop

/-! ### Private canonical-extension and directedness helpers -/

private lemma directedOn_ge_image {A B : Type*} [Preorder A] [Preorder B]
    {S : Set A} (hS : DirectedOn (· ≥ ·) S) {f : A → B} (hf : Monotone f) :
    DirectedOn (· ≥ ·) (f '' S) := by
  rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
  obtain ⟨a₃, ha₃, ha₃₁, ha₃₂⟩ := hS a₁ ha₁ a₂ ha₂
  exact ⟨f a₃, Set.mem_image_of_mem f ha₃, hf ha₃₁, hf ha₃₂⟩

private lemma directedOn_le_image {A B : Type*} [Preorder A] [Preorder B]
    {T : Set A} (hT : DirectedOn (· ≤ ·) T) {f : A → B} (hf : Monotone f) :
    DirectedOn (· ≤ ·) (f '' T) := by
  rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
  obtain ⟨a₃, ha₃, ha₁₃, ha₂₃⟩ := hT a₁ ha₁ a₂ ha₂
  exact ⟨f a₃, Set.mem_image_of_mem f ha₃, hf ha₁₃, hf ha₂₃⟩

private lemma isClosedElem_eq_sInf_upperBounds {A : Type u} {L : Type v}
    [PartialOrder A] [CompleteLattice L] {e : A →o L}
    (he : Order.IsCanonicalExtension e) {k : L} (hk : Order.IsClosedElem e k) :
    let S : Set A := {a : A | k ≤ e a}
    S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ k = sInf (e '' S) := by
  obtain ⟨F, hFne, hFdir, rfl⟩ := (Order.isClosedElem_iff).mp hk
  refine ⟨let ⟨a, haF⟩ := hFne; ⟨a, sInf_le (Set.mem_image_of_mem e haF)⟩, fun a₁ ha₁ a₂ ha₂ ↦ by
      obtain ⟨c₁, hc₁F, hc₁a₁⟩ := (he.sInf_image_le_emb_iff hFne hFdir a₁).mp ha₁
      obtain ⟨c₂, hc₂F, hc₂a₂⟩ := (he.sInf_image_le_emb_iff hFne hFdir a₂).mp ha₂
      obtain ⟨c₃, hc₃F, hc₃₁, hc₃₂⟩ := hFdir c₁ hc₁F c₂ hc₂F
      exact ⟨c₃, sInf_le (Set.mem_image_of_mem e hc₃F), hc₃₁.trans hc₁a₁, hc₃₂.trans hc₂a₂⟩,
    le_antisymm (le_sInf fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)
      (sInf_le_sInf (Set.image_mono fun _ haF ↦ sInf_le (Set.mem_image_of_mem e haF)))⟩

private lemma isOpenElem_eq_sSup_lowerBounds {A : Type u} {L : Type v}
    [PartialOrder A] [CompleteLattice L] {e : A →o L}
    (he : Order.IsCanonicalExtension e) {o : L} (ho : Order.IsOpenElem e o) :
    let T : Set A := {a : A | e a ≤ o}
    T.Nonempty ∧ DirectedOn (· ≤ ·) T ∧ o = sSup (e '' T) := by
  obtain ⟨I, hIne, hIdir, rfl⟩ := (Order.isOpenElem_iff).mp ho
  refine ⟨let ⟨a, haI⟩ := hIne; ⟨a, le_sSup (Set.mem_image_of_mem e haI)⟩, fun a₁ ha₁ a₂ ha₂ ↦ by
      obtain ⟨c₁, hc₁I, ha₁c₁⟩ := (he.emb_le_sSup_image_iff hIne hIdir a₁).mp ha₁
      obtain ⟨c₂, hc₂I, ha₂c₂⟩ := (he.emb_le_sSup_image_iff hIne hIdir a₂).mp ha₂
      obtain ⟨c₃, hc₃I, hc₁₃, hc₂₃⟩ := hIdir c₁ hc₁I c₂ hc₂I
      exact ⟨c₃, le_sSup (Set.mem_image_of_mem e hc₃I), ha₁c₁.trans hc₁₃, ha₂c₂.trans hc₂₃⟩,
    le_antisymm (sSup_le_sSup (Set.image_mono fun _ haI ↦ le_sSup (Set.mem_image_of_mem e haI)))
      (sSup_le fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)⟩

private lemma exists_primeFilter_sInf_le_not_le {A : Type u} {L : Type v}
    [DistribLattice A] [CompleteLattice L] {e : A →o L}
    (he : Order.IsCanonicalExtension e) {x y : L} (hxy : ¬ x ≤ y) :
    ∃ P : Order.PFilter A, P.IsPrime ∧ sInf (e '' (P : Set A)) ≤ x ∧
      ¬ sInf (e '' (P : Set A)) ≤ y := by
  obtain ⟨k, hk, hkx, hky⟩ : ∃ k : L, Order.IsClosedElem e k ∧ k ≤ x ∧ ¬ k ≤ y := by
    by_contra! hall
    exact hxy (by rw [← he.sSup_closed_le x]; exact sSup_le fun k ⟨hk, hkx⟩ ↦ hall k hk hkx)
  obtain ⟨F, hFne, hFdir, rfl⟩ := (Order.isClosedElem_iff).mp hk
  rw [he.le_iff_forall_open] at hky; push Not at hky
  obtain ⟨o, ho, hyo, hko⟩ := hky
  obtain ⟨I, hIne, hIdir, rfl⟩ := (Order.isOpenElem_iff).mp ho
  obtain ⟨hFeq, hPFne, hPFdir⟩ := Order.sInf_image_upperClosure hFne hFdir e
  obtain ⟨hIeq, hJIne, hJIdir⟩ := Order.sSup_image_lowerClosure hIne hIdir e
  let P₀ : Order.PFilter A := Order.IsPFilter.toPFilter
    (Order.IsPFilter.of_def hPFne hPFdir fun hab ha ↦ (upperClosure F).upper hab ha)
  let J₀ : Order.Ideal A := Order.IsIdeal.toIdeal
    { IsLowerSet := (lowerClosure I).lower, Nonempty := hJIne, Directed := hJIdir }
  have hdisj : Disjoint (P₀ : Set A) (J₀ : Set A) := by
    rw [Set.disjoint_left]; intro a haP haJ; apply hko; rw [← hFeq, ← hIeq]
    exact (sInf_le (Set.mem_image_of_mem e haP)).trans (le_sSup (Set.mem_image_of_mem e haJ))
  obtain ⟨Q, hQ, hPQ, hQdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨Q, hQ, (hFeq ▸ sInf_le_sInf (Set.image_mono fun _ ha ↦ hPQ ha)).trans hkx, fun hQy ↦ ?_⟩
  obtain ⟨a, haQ, b, hbI, hab⟩ :=
    he.compact (Q : Set A) I Q.nonempty Q.directed hIne hIdir (hQy.trans hyo)
  exact Set.disjoint_left.mp hQdisj haQ
    ((lowerClosure I).lower (a := b) (b := a) hab (subset_lowerClosure hbI))

/-! ### Gehrke–Harding `σ` and `π` canonical extensions of maps `A → B` -/

section SigmaPiDefs

variable {A : Type u} {B : Type v} {L : Type w} {M : Type z}
  [PartialOrder A] [PartialOrder B] [CompleteLattice L] [CompleteLattice M]

/-- Closed-element evaluation `f^σ(k) = ⋀ { eB (f a) | k ≤ eA a }`. -/
@[expose] noncomputable def mapSigmaExtClosed (eA : A →o L) (eB : B →o M) (f : A → B) (k : L) : M :=
  sInf {eB (f a) | (a : A) (_ : k ≤ eA a)}

/-- Gehrke–Harding lower (`σ`) canonical extension `f^σ : L → M` of `f : A → B`. -/
@[expose] noncomputable def mapSigmaExt (eA : A →o L) (eB : B →o M) (f : A → B) (u : L) : M :=
  sSup {mapSigmaExtClosed eA eB f k | (k : L) (_ : Order.IsClosedElem eA k) (_ : k ≤ u)}

/-- Open-element evaluation `f^π(o) = ⋁ { eB (f a) | eA a ≤ o }`. -/
@[expose] noncomputable def mapPiExtOpen (eA : A →o L) (eB : B →o M) (f : A → B) (o : L) : M :=
  sSup {eB (f a) | (a : A) (_ : eA a ≤ o)}

/-- Gehrke–Harding upper (`π`) canonical extension `f^π : L → M` of `f : A → B`. -/
@[expose] noncomputable def mapPiExt (eA : A →o L) (eB : B →o M) (f : A → B) (u : L) : M :=
  sInf {mapPiExtOpen eA eB f o | (o : L) (_ : Order.IsOpenElem eA o) (_ : u ≤ o)}

/-- Definitional unfolding of `mapSigmaExtClosed`. -/
theorem mapSigmaExtClosed_def (eA : A →o L) (eB : B →o M) (f : A → B) (k : L) :
    mapSigmaExtClosed eA eB f k = sInf {eB (f a) | (a : A) (_ : k ≤ eA a)} := rfl

/-- Definitional unfolding of `mapSigmaExt`. -/
theorem mapSigmaExt_def (eA : A →o L) (eB : B →o M) (f : A → B) (u : L) :
    mapSigmaExt eA eB f u =
      sSup {mapSigmaExtClosed eA eB f k | (k : L) (_ : Order.IsClosedElem eA k) (_ : k ≤ u)} :=
  rfl

/-- Definitional unfolding of `mapPiExtOpen`. -/
theorem mapPiExtOpen_def (eA : A →o L) (eB : B →o M) (f : A → B) (o : L) :
    mapPiExtOpen eA eB f o = sSup {eB (f a) | (a : A) (_ : eA a ≤ o)} := rfl

/-- Definitional unfolding of `mapPiExt`. -/
theorem mapPiExt_def (eA : A →o L) (eB : B →o M) (f : A → B) (u : L) :
    mapPiExt eA eB f u =
      sInf {mapPiExtOpen eA eB f o | (o : L) (_ : Order.IsOpenElem eA o) (_ : u ≤ o)} := rfl

/-- `mapSigmaExtClosed eA eB f` is monotone. -/
theorem mapSigmaExtClosed_mono (eA : A →o L) (eB : B →o M) (f : A → B) :
    Monotone (mapSigmaExtClosed eA eB f) := fun _ _ hle ↦
  sInf_le_sInf <| by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hle.trans ha, rfl⟩

/-- `mapSigmaExt eA eB f` is monotone. -/
theorem mapSigmaExt_mono (eA : A →o L) (eB : B →o M) (f : A → B) :
    Monotone (mapSigmaExt eA eB f) := fun _ _ huv ↦
  sSup_le_sSup <| by rintro _ ⟨k, hk, hku, rfl⟩; exact ⟨k, hk, hku.trans huv, rfl⟩

/-- `mapPiExtOpen eA eB f` is monotone. -/
theorem mapPiExtOpen_mono (eA : A →o L) (eB : B →o M) (f : A → B) :
    Monotone (mapPiExtOpen eA eB f) := fun _ _ hle ↦
  sSup_le_sSup <| by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha.trans hle, rfl⟩

/-- `mapPiExt eA eB f` is monotone. -/
theorem mapPiExt_mono (eA : A →o L) (eB : B →o M) (f : A → B) :
    Monotone (mapPiExt eA eB f) := fun _ _ huv ↦
  sInf_le_sInf <| by rintro _ ⟨o, ho, hvo, rfl⟩; exact ⟨o, ho, huv.trans hvo, rfl⟩

/-- On closed elements `k`, `mapSigmaExt eA eB f k` coincides with `mapSigmaExtClosed eA eB f k`. -/
@[simp, grind =]
theorem mapSigmaExt_of_isClosedElem (eA : A →o L) (eB : B →o M) (f : A → B) {k : L}
    (hk : Order.IsClosedElem eA k) : mapSigmaExt eA eB f k = mapSigmaExtClosed eA eB f k :=
  le_antisymm (sSup_le fun _ ⟨_, _, hk'k, h⟩ ↦ h ▸ mapSigmaExtClosed_mono eA eB f hk'k)
    (le_sSup ⟨k, hk, le_rfl, rfl⟩)

/-- On open elements `o`, `mapPiExt eA eB f o` coincides with `mapPiExtOpen eA eB f o`. -/
@[simp, grind =]
theorem mapPiExt_of_isOpenElem (eA : A →o L) (eB : B →o M) (f : A → B) {o : L}
    (ho : Order.IsOpenElem eA o) :
    mapPiExt eA eB f o = mapPiExtOpen eA eB f o :=
  le_antisymm (sInf_le ⟨o, ho, le_rfl, rfl⟩)
    (le_sInf fun _ ⟨_, _, hoo', h⟩ ↦ h ▸ mapPiExtOpen_mono eA eB f hoo')

/-- For monotone `f`, `mapSigmaExt` extends `f` along the canonical embeddings `eA`, `eB`. -/
@[simp, grind =]
theorem mapSigmaExt_emb {eA : A →o L} (heA : Order.IsCanonicalExtension eA) (eB : B →o M)
    {f : A → B} (hf : Monotone f) (a : A) : mapSigmaExt eA eB f (eA a) = eB (f a) := by
  rw [mapSigmaExt_of_isClosedElem eA eB f (Order.isClosedElem_emb eA a), mapSigmaExtClosed_def]
  exact le_antisymm (sInf_le ⟨a, le_rfl, rfl⟩)
    (le_sInf fun _ ⟨b, hab, h⟩ ↦ h ▸ eB.monotone (hf (heA.le_iff_le.mp hab)))

/-- For monotone `f`, `mapPiExt` extends `f` along the canonical embeddings `eA`, `eB`. -/
@[simp, grind =]
theorem mapPiExt_emb {eA : A →o L} (heA : Order.IsCanonicalExtension eA) (eB : B →o M)
    {f : A → B} (hf : Monotone f) (a : A) : mapPiExt eA eB f (eA a) = eB (f a) := by
  rw [mapPiExt_of_isOpenElem eA eB f (Order.isOpenElem_emb eA a), mapPiExtOpen_def]
  exact le_antisymm (sSup_le fun _ ⟨b, hba, h⟩ ↦ h ▸ eB.monotone (hf (heA.le_iff_le.mp hba)))
    (le_sSup ⟨a, le_rfl, rfl⟩)

/-- For monotone `f`, `mapSigmaExt` maps closed elements of `L` to closed elements of `M`. -/
theorem isClosedElem_mapSigmaExt_of_isClosedElem {eA : A →o L}
    (heA : Order.IsCanonicalExtension eA) (eB : B →o M) {f : A → B} (hf : Monotone f)
    {k : L} (hk : Order.IsClosedElem eA k) : Order.IsClosedElem eB (mapSigmaExt eA eB f k) := by
  obtain ⟨hSne, hSdir, _⟩ := isClosedElem_eq_sInf_upperBounds heA hk
  rw [Order.isClosedElem_iff]
  refine ⟨f '' {a : A | k ≤ eA a}, hSne.image f, directedOn_ge_image hSdir hf, ?_⟩
  rw [mapSigmaExt_of_isClosedElem eA eB f hk, mapSigmaExtClosed_def, Set.image_image]
  congr 1; ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- For monotone `f`, `mapPiExt` maps open elements of `L` to open elements of `M`. -/
theorem isOpenElem_mapPiExt_of_isOpenElem {eA : A →o L}
    (heA : Order.IsCanonicalExtension eA) (eB : B →o M) {f : A → B} (hf : Monotone f)
    {o : L} (ho : Order.IsOpenElem eA o) : Order.IsOpenElem eB (mapPiExt eA eB f o) := by
  obtain ⟨hTne, hTdir, _⟩ := isOpenElem_eq_sSup_lowerBounds heA ho
  rw [Order.isOpenElem_iff]
  refine ⟨f '' {a : A | eA a ≤ o}, hTne.image f, directedOn_le_image hTdir hf, ?_⟩
  rw [mapPiExt_of_isOpenElem eA eB f ho, mapPiExtOpen_def, Set.image_image]
  congr 1; ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- The lower extension never exceeds the upper extension:
`mapSigmaExt eA eB f u ≤ mapPiExt eA eB f u`. -/
theorem mapSigmaExt_le_mapPiExt {eA : A →o L} (heA : Order.IsCanonicalExtension eA)
    (eB : B →o M) (f : A → B) (u : L) : mapSigmaExt eA eB f u ≤ mapPiExt eA eB f u := by
  refine sSup_le fun _ ⟨k, hk, hku, hks⟩ ↦ le_sInf fun _ ⟨o, ho, huo, hos⟩ ↦ ?_
  obtain ⟨a, hka, hao⟩ := heA.exists_between_of_isClosedElem_le_isOpenElem hk ho (hku.trans huo)
  have h1 : mapSigmaExtClosed eA eB f k ≤ eB (f a) := sInf_le ⟨a, hka, rfl⟩
  have h2 : eB (f a) ≤ mapPiExtOpen eA eB f o := le_sSup ⟨a, hao, rfl⟩
  exact hks ▸ hos ▸ h1.trans h2

/-- For monotone `f`, `mapSigmaExt` and `mapPiExt` agree on closed elements. -/
theorem mapSigmaExt_eq_mapPiExt_of_isClosedElem {eA : A →o L}
    (heA : Order.IsCanonicalExtension eA) (eB : B →o M) {f : A → B} (hf : Monotone f)
    {k : L} (hk : Order.IsClosedElem eA k) : mapSigmaExt eA eB f k = mapPiExt eA eB f k := by
  refine le_antisymm (mapSigmaExt_le_mapPiExt heA eB f k) ?_
  rw [mapSigmaExt_of_isClosedElem eA eB f hk, mapSigmaExtClosed_def]
  refine le_sInf fun _ ⟨a, ha, h⟩ ↦ ?_
  have hle : mapPiExt eA eB f k ≤ mapPiExtOpen eA eB f (eA a) :=
    sInf_le ⟨eA a, Order.isOpenElem_emb eA a, ha, rfl⟩
  refine h ▸ hle.trans ?_
  rw [mapPiExtOpen_def]
  exact sSup_le fun _ ⟨b, hba, hb⟩ ↦ hb ▸ eB.monotone (hf (heA.le_iff_le.mp hba))

/-- For monotone `f`, `mapSigmaExt` and `mapPiExt` agree on open elements. -/
theorem mapSigmaExt_eq_mapPiExt_of_isOpenElem {eA : A →o L}
    (heA : Order.IsCanonicalExtension eA) (eB : B →o M) {f : A → B} (hf : Monotone f)
    {o : L} (ho : Order.IsOpenElem eA o) : mapSigmaExt eA eB f o = mapPiExt eA eB f o := by
  refine le_antisymm (mapSigmaExt_le_mapPiExt heA eB f o) ?_
  rw [mapPiExt_of_isOpenElem eA eB f ho, mapPiExtOpen_def]
  refine sSup_le fun _ ⟨a, ha, h⟩ ↦ ?_
  have hle : mapSigmaExtClosed eA eB f (eA a) ≤ mapSigmaExt eA eB f o :=
    le_sSup ⟨eA a, Order.isClosedElem_emb eA a, ha, rfl⟩
  refine h ▸ le_trans ?_ hle
  rw [mapSigmaExtClosed_def]
  exact le_sInf fun _ ⟨b, hab, hb⟩ ↦ hb ▸ eB.monotone (hf (heA.le_iff_le.mp hab))

/-- Identification of `mapSigmaExt e OrderHom.id f` with `Order.sigmaExt e f`. -/
theorem mapSigmaExt_eq_sigmaExt (e : A →o L) (f : A → L) :
    mapSigmaExt e OrderHom.id f = Order.sigmaExt e f := by
  ext u; rw [Order.sigmaExt_eq_sSup_closed, mapSigmaExt_def]
  refine le_antisymm (sSup_le fun _ ⟨k, hk, hku, h⟩ ↦ ?_) (sSup_le fun _ ⟨k, hk, hku, h⟩ ↦ ?_)
  · rw [← h, mapSigmaExtClosed_def]; change sInf {f a | (a : A) (_ : k ≤ e a)} ≤ _
    rw [← Order.sigmaExt_of_isClosedElem e f hk]; exact le_sSup ⟨k, hk, hku, rfl⟩
  · rw [← h, Order.sigmaExt_of_isClosedElem e f hk]; exact le_sSup ⟨k, hk, hku, rfl⟩

/-- Identification of `mapPiExt e OrderHom.id f` with `Order.piExt e f`. -/
theorem mapPiExt_eq_piExt (e : A →o L) (f : A → L) :
    mapPiExt e OrderHom.id f = Order.piExt e f := by
  ext u; rw [Order.piExt_eq_sInf_open, mapPiExt_def]
  refine le_antisymm (le_sInf fun _ ⟨o, ho, huo, h⟩ ↦ ?_) (le_sInf fun _ ⟨o, ho, huo, h⟩ ↦ ?_)
  · rw [← h, Order.piExt_of_isOpenElem e f ho]; exact sInf_le ⟨o, ho, huo, rfl⟩
  · rw [← h, mapPiExtOpen_def]; change _ ≤ sSup {f a | (a : A) (_ : e a ≤ o)}
    rw [← Order.piExt_of_isOpenElem e f ho]; exact sInf_le ⟨o, ho, huo, rfl⟩

/-- `mapSigmaExt e e id` is the identity map on `L`. -/
@[simp, grind =]
theorem mapSigmaExt_id {e : A →o L} (he : Order.IsCanonicalExtension e) (u : L) :
    mapSigmaExt e e id u = u := by
  have hk_eq : ∀ k : L, Order.IsClosedElem e k → mapSigmaExtClosed e e id k = k := fun k hk ↦ by
    obtain ⟨F, _, _, rfl⟩ := (Order.isClosedElem_iff).mp hk; rw [mapSigmaExtClosed_def]
    exact le_antisymm (le_sInf fun _ ⟨a, haF, ha⟩ ↦
        ha ▸ sInf_le ⟨a, sInf_le (Set.mem_image_of_mem e haF), rfl⟩)
      (le_sInf fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)
  refine le_antisymm (sSup_le fun _ ⟨k, hk, hku, h⟩ ↦ h ▸ (hk_eq k hk).le.trans hku) ?_
  conv_lhs => rw [← he.sSup_closed_le u]
  exact sSup_le fun k ⟨hk, hku⟩ ↦ (hk_eq k hk).symm.le.trans (le_sSup ⟨k, hk, hku, rfl⟩)

/-- `mapPiExt e e id` is the identity map on `L`. -/
@[simp, grind =]
theorem mapPiExt_id {e : A →o L} (he : Order.IsCanonicalExtension e) (u : L) :
    mapPiExt e e id u = u := by
  have ho_eq : ∀ o : L, Order.IsOpenElem e o → mapPiExtOpen e e id o = o := fun o ho ↦ by
    obtain ⟨I, _, _, rfl⟩ := (Order.isOpenElem_iff).mp ho; rw [mapPiExtOpen_def]
    exact le_antisymm (sSup_le fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)
      (sSup_le fun _ ⟨a, haI, h⟩ ↦ h ▸ le_sSup ⟨a, le_sSup (Set.mem_image_of_mem e haI), rfl⟩)
  refine le_antisymm ?_ (le_sInf fun _ ⟨o, ho, huo, h⟩ ↦ h ▸ huo.trans (ho_eq o ho).ge)
  conv_rhs => rw [← he.sInf_open_ge u]
  exact le_sInf fun o ⟨ho, huo⟩ ↦ (ho_eq o ho) ▸ sInf_le ⟨o, ho, huo, rfl⟩

end SigmaPiDefs

/-! ### Lifting Galois connections to `(f^σ, g^π)` -/

section GaloisLift

variable {A : Type u} {B : Type v} {L : Type w} {M : Type z}
  [PartialOrder A] [PartialOrder B] [CompleteLattice L] [CompleteLattice M]

/-- **Gehrke–Harding Galois connection lifting**: every Galois connection `f ⊣ g` between posets
lifts canonically to an adjoint pair `mapSigmaExt eA eB f ⊣ mapPiExt eB eA g` between any
canonical extensions `(L, eA)` and `(M, eB)`. -/
theorem sigmaPiExtension_galoisConnection_adj {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB)
    {f : A → B} {g : B → A} (hfg : GaloisConnection f g) :
    GaloisConnection (mapSigmaExt eA eB f) (mapPiExt eB eA g) := fun u v ↦ by
  constructor
  · intro huv
    rw [heA.le_iff_forall_closed]; intro k hk hku
    refine le_sInf ?_; rintro _ ⟨o, ho, hvo, rfl⟩
    have hko : mapSigmaExt eA eB f k ≤ o := (mapSigmaExt_mono eA eB f hku).trans (huv.trans hvo)
    obtain ⟨b, hkb, hbo⟩ := heB.exists_between_of_isClosedElem_le_isOpenElem
      (isClosedElem_mapSigmaExt_of_isClosedElem heA eB hfg.monotone_l hk) ho hko
    obtain ⟨hSne, hSdir, _⟩ := isClosedElem_eq_sInf_upperBounds heA hk
    have hfin_le : sInf (eB '' (f '' {a : A | k ≤ eA a})) ≤ eB b := by
      refine le_trans ?_ hkb
      rw [mapSigmaExt_of_isClosedElem eA eB f hk, mapSigmaExtClosed_def]
      exact le_sInf fun _ ⟨a, haS, h⟩ ↦
        h ▸ sInf_le (Set.mem_image_of_mem eB (Set.mem_image_of_mem f haS))
    obtain ⟨_, ⟨a, haS, rfl⟩, hfab⟩ :=
      (heB.sInf_image_le_emb_iff (hSne.image f) (directedOn_ge_image hSdir hfg.monotone_l) b).mp
        hfin_le
    exact (haS : k ≤ eA a).trans ((eA.monotone ((hfg a b).mp hfab)).trans (le_sSup ⟨b, hbo, rfl⟩))
  · intro huv
    rw [heB.le_iff_forall_open]; intro o ho hvo
    refine sSup_le ?_; rintro _ ⟨k, hk, hku, rfl⟩
    have hko : k ≤ mapPiExt eB eA g o := hku.trans (huv.trans (mapPiExt_mono eB eA g hvo))
    obtain ⟨a, hka, hao⟩ := heA.exists_between_of_isClosedElem_le_isOpenElem
      hk (isOpenElem_mapPiExt_of_isOpenElem heB eA hfg.monotone_u ho) hko
    obtain ⟨hTne, hTdir, _⟩ := isOpenElem_eq_sSup_lowerBounds heB ho
    have hea_le : eA a ≤ sSup (eA '' (g '' {b : B | eB b ≤ o})) := by
      refine hao.trans ?_
      rw [mapPiExt_of_isOpenElem eB eA g ho, mapPiExtOpen_def]
      exact sSup_le fun _ ⟨b, hbT, h⟩ ↦
        h ▸ le_sSup (Set.mem_image_of_mem eA (Set.mem_image_of_mem g hbT))
    obtain ⟨_, ⟨b, hbT, rfl⟩, hagb⟩ :=
      (heA.emb_le_sSup_image_iff (hTne.image g) (directedOn_le_image hTdir hfg.monotone_u) a).mp
        hea_le
    exact (sInf_le ⟨a, hka, rfl⟩ : mapSigmaExtClosed eA eB f k ≤ eB (f a)).trans
      ((eB.monotone ((hfg a b).mpr hagb)).trans hbT)

/-- `mapSigmaExt eA eB f` preserves arbitrary suprema whenever `f` is a lower adjoint. -/
theorem mapSigmaExt_sSup_of_galoisConnection {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB)
    {f : A → B} {g : B → A} (hfg : GaloisConnection f g) (S : Set L) :
    mapSigmaExt eA eB f (sSup S) = ⨆ u ∈ S, mapSigmaExt eA eB f u :=
  (sigmaPiExtension_galoisConnection_adj heA heB hfg).l_sSup

/-- `mapPiExt eB eA g` preserves arbitrary infima whenever `g` is an upper adjoint. -/
theorem mapPiExt_sInf_of_galoisConnection {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB)
    {f : A → B} {g : B → A} (hfg : GaloisConnection f g) (S : Set M) :
    mapPiExt eB eA g (sInf S) = ⨅ v ∈ S, mapPiExt eB eA g v :=
  (sigmaPiExtension_galoisConnection_adj heA heB hfg).u_sInf

/-- Specialization of `sigmaPiExtension_galoisConnection_adj` to the filter–ideal canonical
extensions `Order.CanonicalExtension A` and `Order.CanonicalExtension B`. -/
theorem canonicalExtension_sigmaPi_galoisConnection_adj {f : A → B} {g : B → A}
    (hfg : GaloisConnection f g) :
    GaloisConnection
      (mapSigmaExt (Order.CanonicalExtension.emb (A := A)).toOrderHom
        (Order.CanonicalExtension.emb (A := B)).toOrderHom f)
      (mapPiExt (Order.CanonicalExtension.emb (A := B)).toOrderHom
        (Order.CanonicalExtension.emb (A := A)).toOrderHom g) :=
  sigmaPiExtension_galoisConnection_adj canonicalExtension_isLatticeCanonicalExt
    canonicalExtension_isLatticeCanonicalExt hfg

end GaloisLift

/-! ### Smooth `CompleteLatticeHom` lifts of `BoundedLatticeHom` -/

section SmoothLifts

private lemma supBotHom_lower_directed {A : Type u} {B : Type v} {M : Type z}
    [SemilatticeSup A] [OrderBot A] [SemilatticeSup B] [OrderBot B] [CompleteLattice M]
    {eB : B →o M} (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥) (o : M) :
    let I : Set A := {a : A | eB (f a) ≤ o}
    I.Nonempty ∧ DirectedOn (· ≤ ·) I :=
  ⟨⟨⊥, by simp [hbot, heB.map_bot]⟩, fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊔ a₂, by
    change eB (f (a₁ ⊔ a₂)) ≤ o; rw [hsup, heB.map_sup]; exact sup_le ha₁ ha₂,
    le_sup_left, le_sup_right⟩⟩

private lemma infTopHom_upper_directed {A : Type u} {B : Type v} {M : Type z}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [CompleteLattice M]
    {eB : B →o M} (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤) (k : M) :
    let F : Set A := {a : A | k ≤ eB (f a)}
    F.Nonempty ∧ DirectedOn (· ≥ ·) F :=
  ⟨⟨⊤, by simp [htop, heB.map_top]⟩, fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊓ a₂, by
    change k ≤ eB (f (a₁ ⊓ a₂)); rw [hinf, heB.map_inf]; exact le_inf ha₁ ha₂,
    inf_le_left, inf_le_right⟩⟩

private lemma monotone_of_map_sup {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] {f : A → B}
    (h : ∀ a b, f (a ⊔ b) = f a ⊔ f b) : Monotone f :=
  fun a b hab ↦ (le_sup_left.trans_eq (h a b).symm).trans_eq (congrArg f (sup_eq_right.mpr hab))

private lemma monotone_of_map_inf {A B : Type*} [SemilatticeInf A] [SemilatticeInf B] {f : A → B}
    (h : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : Monotone f :=
  fun a b hab ↦ ((congrArg f (inf_eq_left.mpr hab)).symm.trans (h a b)).le.trans inf_le_right

private lemma mapSigmaExt_le_open_of_supBotHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeSup A] [OrderBot A] [SemilatticeSup B] [OrderBot B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥)
    {u : L} {o : M} (ho : Order.IsOpenElem eB o) (huo : mapSigmaExt eA eB f u ≤ o) :
    let I : Set A := {a : A | eB (f a) ≤ o}
    I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧ u ≤ sSup (eA '' I) := by
  have hf_mono := monotone_of_map_sup hsup
  obtain ⟨hIne, hIdir⟩ := supBotHom_lower_directed heB hsup hbot o
  refine ⟨hIne, hIdir, ?_⟩
  rw [heA.le_iff_forall_closed]; intro k hk hku
  obtain ⟨b, hkb, hbo⟩ := heB.exists_between_of_isClosedElem_le_isOpenElem
    (isClosedElem_mapSigmaExt_of_isClosedElem heA eB hf_mono hk) ho
    ((mapSigmaExt_mono eA eB f hku).trans huo)
  obtain ⟨hSne, hSdir, _⟩ := isClosedElem_eq_sInf_upperBounds heA hk
  let S : Set A := {a : A | k ≤ eA a}
  have hfin_le : sInf (eB '' (f '' S)) ≤ eB b := le_trans (by
    rw [mapSigmaExt_of_isClosedElem eA eB f hk, mapSigmaExtClosed_def]
    exact le_sInf fun _ ⟨a, haS, h⟩ ↦
      h ▸ sInf_le (Set.mem_image_of_mem eB (Set.mem_image_of_mem f haS))) hkb
  obtain ⟨_, ⟨a, haS, rfl⟩, hfab⟩ :=
    (heB.sInf_image_le_emb_iff (hSne.image f) (directedOn_ge_image hSdir hf_mono) b).mp hfin_le
  exact (haS : k ≤ eA a).trans (le_sSup (Set.mem_image_of_mem eA ((eB.monotone hfab).trans hbo)))

/-- `mapSigmaExt` of a `⊔, ⊥`-preserving map preserves arbitrary suprema. -/
theorem mapSigmaExt_sSup_of_supBotHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeSup A] [OrderBot A] [SemilatticeSup B] [OrderBot B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥) (S : Set L) :
    mapSigmaExt eA eB f (sSup S) = ⨆ u ∈ S, mapSigmaExt eA eB f u := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun u hu ↦ mapSigmaExt_mono eA eB f (le_sSup hu))
  rintro _ ⟨k, hk, hks, rfl⟩
  rw [heB.le_iff_forall_open]; intro o ho hsup_o
  obtain ⟨hIne, hIdir⟩ := supBotHom_lower_directed heB hsup hbot o
  let I : Set A := {a : A | eB (f a) ≤ o}
  have hS_le : sSup S ≤ sSup (eA '' I) := sSup_le fun u huS ↦
    (mapSigmaExt_le_open_of_supBotHom heA heB hsup hbot ho
      ((le_biSup (fun x ↦ mapSigmaExt eA eB f x) huS).trans hsup_o)).2.2
  obtain ⟨a₀, hka₀, ha₀_le⟩ := heA.exists_between_of_isClosedElem_le_isOpenElem hk
    ((Order.isOpenElem_iff).mpr ⟨I, hIne, hIdir, rfl⟩) (hks.trans hS_le)
  obtain ⟨a₁, ha₁I, ha₀₁⟩ := (heA.emb_le_sSup_image_iff hIne hIdir a₀).mp ha₀_le
  exact (by rw [mapSigmaExtClosed_def]; exact sInf_le ⟨a₁, hka₀.trans (eA.monotone ha₀₁), rfl⟩ :
    mapSigmaExtClosed eA eB f k ≤ eB (f a₁)).trans ha₁I

/-- Every `⊔, ⊥`-preserving map between bounded join-semilattices is smooth (`f^σ = f^π`). -/
theorem mapSigmaExt_eq_mapPiExt_of_supBotHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeSup A] [OrderBot A] [SemilatticeSup B] [OrderBot B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hsup : ∀ a₁ a₂ : A, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) (hbot : f ⊥ = ⊥) (u : L) :
    mapSigmaExt eA eB f u = mapPiExt eA eB f u := by
  refine le_antisymm (mapSigmaExt_le_mapPiExt heA eB f u) ?_
  rw [heB.le_iff_forall_open]; intro o ho huo
  obtain ⟨hIne, hIdir, huI⟩ := mapSigmaExt_le_open_of_supBotHom heA heB hsup hbot ho huo
  refine (sInf_le ⟨_, (Order.isOpenElem_iff).mpr ⟨_, hIne, hIdir, rfl⟩, huI, rfl⟩ :
    mapPiExt eA eB f u ≤ mapPiExtOpen eA eB f (sSup (eA '' {a : A | eB (f a) ≤ o}))).trans (by
      rw [mapPiExtOpen_def]; exact sSup_le fun _ ⟨a, ha_le, h⟩ ↦ by
        obtain ⟨a₁, ha₁I, haa₁⟩ := (heA.emb_le_sSup_image_iff hIne hIdir a).mp ha_le
        exact h ▸ (eB.monotone (monotone_of_map_sup hsup haa₁)).trans ha₁I)

private lemma open_le_mapPiExt_of_infTopHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤)
    {u : L} {k : M} (hk : Order.IsClosedElem eB k) (hku : k ≤ mapPiExt eA eB f u) :
    let F : Set A := {a : A | k ≤ eB (f a)}
    F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ sInf (eA '' F) ≤ u := by
  have hf_mono := monotone_of_map_inf hinf
  obtain ⟨hFne, hFdir⟩ := infTopHom_upper_directed heB hinf htop k
  refine ⟨hFne, hFdir, ?_⟩
  rw [heA.le_iff_forall_open]; intro o ho huo
  obtain ⟨b, hkb, hbo⟩ := heB.exists_between_of_isClosedElem_le_isOpenElem hk
    (isOpenElem_mapPiExt_of_isOpenElem heA eB hf_mono ho)
    (hku.trans (mapPiExt_mono eA eB f huo))
  obtain ⟨hTne, hTdir, _⟩ := isOpenElem_eq_sSup_lowerBounds heA ho
  let T : Set A := {a : A | eA a ≤ o}
  have hle_fin : eB b ≤ sSup (eB '' (f '' T)) := hbo.trans (by
    rw [mapPiExt_of_isOpenElem eA eB f ho, mapPiExtOpen_def]
    exact sSup_le fun _ ⟨a, haT, h⟩ ↦
      h ▸ le_sSup (Set.mem_image_of_mem eB (Set.mem_image_of_mem f haT)))
  obtain ⟨_, ⟨a, haT, rfl⟩, hbfa⟩ :=
    (heB.emb_le_sSup_image_iff (hTne.image f) (directedOn_le_image hTdir hf_mono) b).mp hle_fin
  exact (sInf_le (Set.mem_image_of_mem eA (hkb.trans (eB.monotone hbfa)))).trans haT

/-- `mapPiExt` of a `⊓, ⊤`-preserving map preserves arbitrary infima. -/
theorem mapPiExt_sInf_of_infTopHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤) (S : Set L) :
    mapPiExt eA eB f (sInf S) = ⨅ u ∈ S, mapPiExt eA eB f u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ mapPiExt_mono eA eB f (sInf_le hu)) (le_sInf ?_)
  rintro _ ⟨o, ho, hso, rfl⟩
  rw [heB.le_iff_forall_closed]; intro k hk hk_inf
  obtain ⟨hFne, hFdir⟩ := infTopHom_upper_directed heB hinf htop k
  let F : Set A := {a : A | k ≤ eB (f a)}
  have hF_le : sInf (eA '' F) ≤ sInf S := le_sInf fun u huS ↦
    (open_le_mapPiExt_of_infTopHom heA heB hinf htop hk
      (hk_inf.trans (iInf₂_le u huS))).2.2
  obtain ⟨a₀, ha₀_le, ha₀o⟩ := heA.exists_between_of_isClosedElem_le_isOpenElem
    ((Order.isClosedElem_iff).mpr ⟨F, hFne, hFdir, rfl⟩) ho (hF_le.trans hso)
  obtain ⟨a₁, ha₁F, ha₁₀⟩ := (heA.sInf_image_le_emb_iff hFne hFdir a₀).mp ha₀_le
  exact (ha₁F : k ≤ eB (f a₁)).trans (by
    rw [mapPiExtOpen_def]; exact le_sSup ⟨a₁, (eA.monotone ha₁₀).trans ha₀o, rfl⟩)

/-- Every `⊓, ⊤`-preserving map between bounded meet-semilattices is smooth (`f^σ = f^π`). -/
theorem mapSigmaExt_eq_mapPiExt_of_infTopHom {A : Type u} {B : Type v} {L : Type w} {M : Type z}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}
    (heA : Order.IsCanonicalExtension eA) (heB : Order.IsCanonicalExtension eB) {f : A → B}
    (hinf : ∀ a₁ a₂ : A, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) (htop : f ⊤ = ⊤) (u : L) :
    mapSigmaExt eA eB f u = mapPiExt eA eB f u := by
  refine le_antisymm (mapSigmaExt_le_mapPiExt heA eB f u) ?_
  rw [heB.le_iff_forall_closed]; intro k hk hku
  obtain ⟨hFne, hFdir, hFu⟩ := open_le_mapPiExt_of_infTopHom heA heB hinf htop hk hku
  refine le_trans ?_ (le_sSup ⟨_, (Order.isClosedElem_iff).mpr ⟨_, hFne, hFdir, rfl⟩, hFu, rfl⟩ :
    mapSigmaExtClosed eA eB f (sInf (eA '' {a : A | k ≤ eB (f a)})) ≤ mapSigmaExt eA eB f u)
  rw [mapSigmaExtClosed_def]; refine le_sInf fun _ ⟨a, ha_le, h⟩ ↦ ?_
  obtain ⟨a₁, ha₁F, ha₁a⟩ := (heA.sInf_image_le_emb_iff hFne hFdir a).mp ha_le
  exact h ▸ (ha₁F : k ≤ eB (f a₁)).trans (eB.monotone (monotone_of_map_inf hinf ha₁a))

/-- Two `CompleteLatticeHom`s out of a canonical extension `(L, eA)` that agree on `eA '' univ`
are equal everywhere. -/
theorem completeLatticeHom_eq_of_emb_eq {A : Type u} {L : Type w} {M : Type z}
    [PartialOrder A] [CompleteLattice L] [CompleteLattice M] {eA : A →o L}
    (heA : Order.IsCanonicalExtension eA) (F G : CompleteLatticeHom L M)
    (hFG : ∀ a : A, F (eA a) = G (eA a)) : F = G := by
  have hclosed : ∀ k : L, Order.IsClosedElem eA k → F k = G k := fun k hk ↦ by
    obtain ⟨_, _, hk_eq⟩ := isClosedElem_eq_sInf_upperBounds heA hk
    rw [hk_eq, map_sInf F, map_sInf G, Set.image_image, Set.image_image]
    congr 1; ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (hFG a).symm.trans h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (hFG a).trans h⟩⟩
  ext u
  rw [← heA.sSup_closed_le u, map_sSup F, map_sSup G]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hclosed k hk.1).symm.trans h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hclosed k hk.1).trans h⟩⟩

section SmoothLiftDef

variable {A : Type u} {B : Type v} {L : Type w} {M : Type z}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
  [CompleteLattice L] [CompleteLattice M] {eA : A →o L} {eB : B →o M}

/-- Canonical smooth `CompleteLatticeHom` lift `h^σ = h^π : L → M` of a bounded lattice
homomorphism `h : BoundedLatticeHom A B`. -/
@[expose]
noncomputable def smoothLift (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (h : BoundedLatticeHom A B) :
    CompleteLatticeHom L M where
  toFun := mapSigmaExt eA eB h
  map_sInf' S := by
    have hsm : ∀ u : L, mapSigmaExt eA eB h u = mapPiExt eA eB h u :=
      mapSigmaExt_eq_mapPiExt_of_supBotHom heA heB h.map_sup' h.map_bot'
    simp_rw [hsm, sInf_image]
    exact mapPiExt_sInf_of_infTopHom heA heB h.map_inf' h.map_top' S
  map_sSup' S := by
    rw [sSup_image]
    exact mapSigmaExt_sSup_of_supBotHom heA heB h.map_sup' h.map_bot' S

/-- Definitional evaluation formula for `smoothLift`. -/
theorem smoothLift_def (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (h : BoundedLatticeHom A B) (u : L) :
    smoothLift heA heB h u = mapSigmaExt eA eB h u := rfl

/-- `smoothLift heA heB h` agrees everywhere with `mapPiExt eA eB h`. -/
theorem smoothLift_eq_mapPiExt (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (h : BoundedLatticeHom A B) (u : L) :
    smoothLift heA heB h u = mapPiExt eA eB h u :=
  mapSigmaExt_eq_mapPiExt_of_supBotHom heA heB h.map_sup' h.map_bot' u

/-- `smoothLift` extends `h` along the canonical embeddings `eA`, `eB`. -/
@[simp, grind =]
theorem smoothLift_emb (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (h : BoundedLatticeHom A B) (a : A) :
    smoothLift heA heB h (eA a) = eB (h a) :=
  mapSigmaExt_emb heA eB (OrderHomClass.mono h) a

/-- **Smooth lifting theorem for bounded lattice homomorphisms**: every `BoundedLatticeHom A B`
lifts uniquely to a `CompleteLatticeHom L M` extending `h`, and this unique lift coincides with
both `mapSigmaExt eA eB h` and `mapPiExt eA eB h`. -/
theorem canonicalExt_boundedLatticeHom_smoothLift (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (h : BoundedLatticeHom A B) :
    ∃ F : CompleteLatticeHom L M,
      (∀ a : A, F (eA a) = eB (h a)) ∧
      (∀ G : CompleteLatticeHom L M, (∀ a : A, G (eA a) = eB (h a)) → G = F) ∧
      (⇑F = mapSigmaExt eA eB h) ∧
      (⇑F = mapPiExt eA eB h) :=
  ⟨smoothLift heA heB h, smoothLift_emb heA heB h,
    fun G hG ↦ completeLatticeHom_eq_of_emb_eq heA G (smoothLift heA heB h)
      fun a ↦ (hG a).trans (smoothLift_emb heA heB h a).symm,
    rfl, funext (smoothLift_eq_mapPiExt heA heB h)⟩

/-- Lifting the identity bounded lattice homomorphism gives the identity complete lattice
homomorphism. -/
@[simp]
theorem smoothLift_id (heA : Order.IsCanonicalExtension eA) :
    smoothLift heA heA (BoundedLatticeHom.id A) = CompleteLatticeHom.id L := by
  ext u; exact mapSigmaExt_id heA u

/-- `smoothLift` preserves composition of bounded lattice homomorphisms. -/
theorem smoothLift_comp {C : Type*} {N : Type*} [Lattice C] [BoundedOrder C]
    [CompleteLattice N] {eC : C →o N} (heA : Order.IsCanonicalExtension eA)
    (heB : Order.IsCanonicalExtension eB) (heC : Order.IsCanonicalExtension eC)
    (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    smoothLift heA heC (g.comp f) = (smoothLift heB heC g).comp (smoothLift heA heB f) :=
  completeLatticeHom_eq_of_emb_eq heA _ _ fun a ↦ by
    rw [smoothLift_emb, CompleteLatticeHom.comp_apply, smoothLift_emb, smoothLift_emb]; rfl

end SmoothLiftDef

end SmoothLifts

/-! ### Canonical residuation, `HeytingAlgebra`, `LinearOrder`, and `RLHom` lifts -/

section ResiduatedAndHeyting

section GeneralResiduated

variable {R : Type u} {L : Type v} [CommResiduatedLattice R] [CompleteLattice L]

/-- Closed-element evaluation of the canonical `σ`-multiplication on `L`. -/
@[expose] noncomputable def sigmaMulClosed (e : R →o L) (k₁ k₂ : L) : L :=
  sInf {e (a * b) | (a : R) (b : R) (_ : k₁ ≤ e a) (_ : k₂ ≤ e b)}

/-- Canonical `σ`-extension of monoid multiplication from `R` to `L`. -/
@[expose] noncomputable def sigmaMul (e : R →o L) (u v : L) : L :=
  sSup {sigmaMulClosed e k₁ k₂ | (k₁ : L) (k₂ : L)
    (_ : Order.IsClosedElem e k₁) (_ : k₁ ≤ u) (_ : Order.IsClosedElem e k₂) (_ : k₂ ≤ v)}

/-- Closed–open evaluation of the canonical `π`-implication on `L`. -/
@[expose] noncomputable def piHimpClosedOpen (e : R →o L) (k o : L) : L :=
  sSup {e (a ⇨ b) | (a : R) (b : R) (_ : k ≤ e a) (_ : e b ≤ o)}

/-- Canonical `π`-extension of residuated implication from `R` to `L`. -/
@[expose] noncomputable def piHimp (e : R →o L) (u v : L) : L :=
  sInf {piHimpClosedOpen e k o | (k : L) (o : L)
    (_ : Order.IsClosedElem e k) (_ : k ≤ u) (_ : Order.IsOpenElem e o) (_ : v ≤ o)}

/-- Definitional unfolding of `sigmaMulClosed`. -/
theorem sigmaMulClosed_def (e : R →o L) (k₁ k₂ : L) :
    sigmaMulClosed e k₁ k₂ = sInf {e (a * b) | (a : R) (b : R) (_ : k₁ ≤ e a) (_ : k₂ ≤ e b)} := rfl

/-- Definitional unfolding of `sigmaMul`. -/
theorem sigmaMul_def (e : R →o L) (u v : L) :
    sigmaMul e u v = sSup {sigmaMulClosed e k₁ k₂ | (k₁ : L) (k₂ : L)
      (_ : Order.IsClosedElem e k₁) (_ : k₁ ≤ u) (_ : Order.IsClosedElem e k₂) (_ : k₂ ≤ v)} := rfl

/-- Definitional unfolding of `piHimpClosedOpen`. -/
theorem piHimpClosedOpen_def (e : R →o L) (k o : L) :
    piHimpClosedOpen e k o = sSup {e (a ⇨ b) | (a : R) (b : R) (_ : k ≤ e a) (_ : e b ≤ o)} := rfl

/-- Definitional unfolding of `piHimp`. -/
theorem piHimp_def (e : R →o L) (u v : L) :
    piHimp e u v = sInf {piHimpClosedOpen e k o | (k : L) (o : L)
      (_ : Order.IsClosedElem e k) (_ : k ≤ u) (_ : Order.IsOpenElem e o) (_ : v ≤ o)} := rfl

private lemma sigmaMulClosed_mono_left (e : R →o L) {k₁ k₁' k₂ : L} (h : k₁ ≤ k₁') :
    sigmaMulClosed e k₁ k₂ ≤ sigmaMulClosed e k₁' k₂ :=
  sInf_le_sInf <| by rintro _ ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, h.trans ha, hb, rfl⟩

private lemma sigmaMulClosed_mono_right (e : R →o L) {k₁ k₂ k₂' : L} (h : k₂ ≤ k₂') :
    sigmaMulClosed e k₁ k₂ ≤ sigmaMulClosed e k₁ k₂' :=
  sInf_le_sInf <| by rintro _ ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, ha, h.trans hb, rfl⟩

/-- On closed elements `k₁, k₂`, `sigmaMul e k₁ k₂` coincides with `sigmaMulClosed e k₁ k₂`. -/
theorem sigmaMul_of_isClosedElem (e : R →o L) {k₁ k₂ : L}
    (hk₁ : Order.IsClosedElem e k₁) (hk₂ : Order.IsClosedElem e k₂) :
    sigmaMul e k₁ k₂ = sigmaMulClosed e k₁ k₂ :=
  le_antisymm (sSup_le fun _ ⟨_, _, _, hk₁', _, hk₂', h⟩ ↦
      h ▸ (sigmaMulClosed_mono_left e hk₁').trans (sigmaMulClosed_mono_right e hk₂'))
    (le_sSup ⟨k₁, k₂, hk₁, le_rfl, hk₂, le_rfl, rfl⟩)

/-- Commutativity of `sigmaMul`. -/
theorem sigmaMul_comm (e : R →o L) (u v : L) : sigmaMul e u v = sigmaMul e v u := by
  have hclosed : ∀ k₁ k₂ : L, sigmaMulClosed e k₁ k₂ = sigmaMulClosed e k₂ k₁ := fun k₁ k₂ ↦
    le_antisymm (le_sInf fun _ ⟨a, b, ha, hb, h⟩ ↦ h ▸ mul_comm a b ▸ sInf_le ⟨b, a, hb, ha, rfl⟩)
      (le_sInf fun _ ⟨b, a, hb, ha, h⟩ ↦ h ▸ mul_comm b a ▸ sInf_le ⟨a, b, ha, hb, rfl⟩)
  exact le_antisymm
    (sSup_le fun _ ⟨k₁, k₂, hk₁, hku, hk₂, hkv, h⟩ ↦
      h ▸ hclosed k₁ k₂ ▸ le_sSup ⟨k₂, k₁, hk₂, hkv, hk₁, hku, rfl⟩)
    (sSup_le fun _ ⟨k₁, k₂, hk₁, hkv, hk₂, hku, h⟩ ↦
      h ▸ hclosed k₁ k₂ ▸ le_sSup ⟨k₂, k₁, hk₂, hku, hk₁, hkv, rfl⟩)

section Bounded

variable [BoundedOrder R]

private lemma sigmaMulClosed_directed_set {e : R →o L} (he : Order.IsCanonicalExtension e)
    (k₁ k₂ : L) :
    let S : Set R := {x : R | ∃ a b : R, k₁ ≤ e a ∧ k₂ ≤ e b ∧ x = a * b}
    S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ sigmaMulClosed e k₁ k₂ = sInf (e '' S) := by
  let S : Set R := {x : R | ∃ a b : R, k₁ ≤ e a ∧ k₂ ≤ e b ∧ x = a * b}
  refine ⟨⟨⊤ * ⊤, ⊤, ⊤, he.map_top ▸ le_top, he.map_top ▸ le_top, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    refine ⟨(a₁ ⊓ a₂) * (b₁ ⊓ b₂), ⟨a₁ ⊓ a₂, b₁ ⊓ b₂,
        he.map_inf a₁ a₂ ▸ le_inf ha₁ ha₂, he.map_inf b₁ b₂ ▸ le_inf hb₁ hb₂, rfl⟩,
      CommResiduatedLattice.mul_le_mul inf_le_left inf_le_left,
      CommResiduatedLattice.mul_le_mul inf_le_right inf_le_right⟩
  · rw [sigmaMulClosed]; congr 1; ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a * b, ⟨a, b, ha, hb, rfl⟩, h⟩,
      fun ⟨_, ⟨a, b, ha, hb, rfl⟩, h⟩ ↦ ⟨a, b, ha, hb, h⟩⟩

private lemma piHimpClosedOpen_directed_set {e : R →o L} (he : Order.IsCanonicalExtension e)
    (k o : L) :
    let T : Set R := {x : R | ∃ a b : R, k ≤ e a ∧ e b ≤ o ∧ x = a ⇨ b}
    T.Nonempty ∧ DirectedOn (· ≤ ·) T ∧ piHimpClosedOpen e k o = sSup (e '' T) := by
  let T : Set R := {x : R | ∃ a b : R, k ≤ e a ∧ e b ≤ o ∧ x = a ⇨ b}
  refine ⟨⟨⊤ ⇨ ⊥, ⊤, ⊥, he.map_top ▸ le_top, he.map_bot ▸ bot_le, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    have h₁ : a₁ ⇨ b₁ ≤ (a₁ ⊓ a₂) ⇨ (b₁ ⊔ b₂) := CommResiduatedLattice.mul_le_iff_le_himp.mp
      ((CommResiduatedLattice.mul_le_mul inf_le_left le_rfl).trans
        ((CommResiduatedLattice.mul_himp_le a₁ b₁).trans le_sup_left))
    have h₂ : a₂ ⇨ b₂ ≤ (a₁ ⊓ a₂) ⇨ (b₁ ⊔ b₂) := CommResiduatedLattice.mul_le_iff_le_himp.mp
      ((CommResiduatedLattice.mul_le_mul inf_le_right le_rfl).trans
        ((CommResiduatedLattice.mul_himp_le a₂ b₂).trans le_sup_right))
    exact ⟨(a₁ ⊓ a₂) ⇨ (b₁ ⊔ b₂), ⟨a₁ ⊓ a₂, b₁ ⊔ b₂,
      he.map_inf a₁ a₂ ▸ le_inf ha₁ ha₂, he.map_sup b₁ b₂ ▸ sup_le hb₁ hb₂, rfl⟩, h₁, h₂⟩
  · rw [piHimpClosedOpen]; congr 1; ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a ⇨ b, ⟨a, b, ha, hb, rfl⟩, h⟩,
      fun ⟨_, ⟨a, b, ha, hb, rfl⟩, h⟩ ↦ ⟨a, b, ha, hb, h⟩⟩

private lemma sigmaMulClosed_isClosedElem {e : R →o L} (he : Order.IsCanonicalExtension e)
    (k₁ k₂ : L) : Order.IsClosedElem e (sigmaMulClosed e k₁ k₂) :=
  let ⟨hSne, hSdir, hSeq⟩ := sigmaMulClosed_directed_set he k₁ k₂
  (Order.isClosedElem_iff).mpr ⟨_, hSne, hSdir, hSeq⟩

private lemma piHimpClosedOpen_isOpenElem {e : R →o L} (he : Order.IsCanonicalExtension e)
    (k o : L) : Order.IsOpenElem e (piHimpClosedOpen e k o) :=
  let ⟨hTne, hTdir, hTeq⟩ := piHimpClosedOpen_directed_set he k o
  (Order.isOpenElem_iff).mpr ⟨_, hTne, hTdir, hTeq⟩

private lemma sigmaMulClosed_le_emb_iff {e : R →o L} (he : Order.IsCanonicalExtension e)
    (k₁ k₂ : L) (c : R) :
    sigmaMulClosed e k₁ k₂ ≤ e c ↔ ∃ a b : R, k₁ ≤ e a ∧ k₂ ≤ e b ∧ a * b ≤ c := by
  obtain ⟨hSne, hSdir, hSeq⟩ := sigmaMulClosed_directed_set he k₁ k₂
  rw [hSeq, he.sInf_image_le_emb_iff hSne hSdir]
  exact ⟨fun ⟨_, ⟨a, b, ha, hb, rfl⟩, hab⟩ ↦ ⟨a, b, ha, hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a * b, ⟨a, b, ha, hb, rfl⟩, hab⟩⟩

/-- Canonical residuation adjunction `u *^σ v ≤ w ↔ v ≤ u ⇨^π w` on `L`. -/
theorem sigmaMul_le_iff_le_piHimp {e : R →o L} (he : Order.IsCanonicalExtension e)
    (u v w : L) : sigmaMul e u v ≤ w ↔ v ≤ piHimp e u w := by
  constructor
  · intro huv
    rw [he.le_iff_forall_closed]; intro k₂ hk₂ hkv
    refine le_sInf ?_; rintro _ ⟨k₁, o, hk₁, hku, ho, hwo, rfl⟩
    have hmul_le : sigmaMulClosed e k₁ k₂ ≤ o :=
      (le_sSup ⟨k₁, k₂, hk₁, hku, hk₂, hkv, rfl⟩ : sigmaMulClosed e k₁ k₂ ≤ sigmaMul e u v).trans
        (huv.trans hwo)
    obtain ⟨c, hkc, hco⟩ := he.exists_between_of_isClosedElem_le_isOpenElem
      (sigmaMulClosed_isClosedElem he k₁ k₂) ho hmul_le
    obtain ⟨a, b, ha, hb, habc⟩ := (sigmaMulClosed_le_emb_iff he k₁ k₂ c).mp hkc
    have hco' : e (a ⇨ c) ≤ piHimpClosedOpen e k₁ o := le_sSup ⟨a, c, ha, hco, rfl⟩
    exact hb.trans ((e.monotone (CommResiduatedLattice.mul_le_iff_le_himp.mp habc)).trans hco')
  · intro hvu
    refine sSup_le ?_; rintro _ ⟨k₁, k₂, hk₁, hku, hk₂, hkv, rfl⟩
    rw [he.le_iff_forall_open]; intro o ho hwo
    have hle_open : k₂ ≤ piHimpClosedOpen e k₁ o :=
      hkv.trans (hvu.trans (sInf_le ⟨k₁, o, hk₁, hku, ho, hwo, rfl⟩))
    obtain ⟨hTne, hTdir, hTeq⟩ := piHimpClosedOpen_directed_set he k₁ o
    obtain ⟨c, hkc, hc_le⟩ := he.exists_between_of_isClosedElem_le_isOpenElem
      hk₂ (piHimpClosedOpen_isOpenElem he k₁ o) hle_open
    rw [hTeq] at hc_le
    obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, hca⟩ := (he.emb_le_sSup_image_iff hTne hTdir c).mp hc_le
    have hmul_le : sigmaMulClosed e k₁ k₂ ≤ e (a * (a ⇨ b)) :=
      sInf_le ⟨a, a ⇨ b, ha, hkc.trans (e.monotone hca), rfl⟩
    exact hmul_le.trans ((e.monotone (CommResiduatedLattice.mul_himp_le a b)).trans hb)

private lemma sigmaMul_iSup₂_right {e : R →o L} (he : Order.IsCanonicalExtension e)
    (u : L) {ι : Type*} (P : ι → Prop) (f : ι → L) :
    sigmaMul e u (⨆ (i : ι) (_ : P i), f i) = ⨆ (i : ι) (_ : P i), sigmaMul e u (f i) := by
  have hgc : GaloisConnection (sigmaMul e u) (piHimp e u) := sigmaMul_le_iff_le_piHimp he u
  simp only [hgc.l_iSup]

private lemma sigmaMul_iSup₂_left {e : R →o L} (he : Order.IsCanonicalExtension e)
    {ι : Type*} (P : ι → Prop) (f : ι → L) (v : L) :
    sigmaMul e (⨆ (i : ι) (_ : P i), f i) v = ⨆ (i : ι) (_ : P i), sigmaMul e (f i) v := by
  rw [sigmaMul_comm, sigmaMul_iSup₂_right he]
  exact iSup_congr fun i ↦ iSup_congr fun _ ↦ sigmaMul_comm e v (f i)

/-- Associativity of `sigmaMul`. -/
theorem sigmaMul_assoc {e : R →o L} (he : Order.IsCanonicalExtension e) (u v w : L) :
    sigmaMul e (sigmaMul e u v) w = sigmaMul e u (sigmaMul e v w) := by
  have hclosed_assoc : ∀ k₁ k₂ k₃ : L,
      Order.IsClosedElem e k₁ → Order.IsClosedElem e k₂ → Order.IsClosedElem e k₃ →
      sigmaMul e (sigmaMul e k₁ k₂) k₃ = sigmaMul e k₁ (sigmaMul e k₂ k₃) :=
        fun k₁ k₂ k₃ hk₁ hk₂ hk₃ ↦ by
    rw [sigmaMul_of_isClosedElem e hk₁ hk₂, sigmaMul_of_isClosedElem e hk₂ hk₃,
      sigmaMul_of_isClosedElem e (sigmaMulClosed_isClosedElem he k₁ k₂) hk₃,
      sigmaMul_of_isClosedElem e hk₁ (sigmaMulClosed_isClosedElem he k₂ k₃)]
    have heq_iff : ∀ d : R, sigmaMulClosed e (sigmaMulClosed e k₁ k₂) k₃ ≤ e d ↔
        sigmaMulClosed e k₁ (sigmaMulClosed e k₂ k₃) ≤ e d := fun d ↦ by
      rw [sigmaMulClosed_le_emb_iff he, sigmaMulClosed_le_emb_iff he]
      constructor
      · rintro ⟨x, c, hxc, hc, hxcd⟩
        obtain ⟨a, b, ha, hb, habx⟩ := (sigmaMulClosed_le_emb_iff he k₁ k₂ x).mp hxc
        refine ⟨a, b * c, ha, (sigmaMulClosed_le_emb_iff he k₂ k₃ (b * c)).mpr ⟨b, c, hb, hc,
          le_rfl⟩, ?_⟩
        rw [← mul_assoc]; exact (CommResiduatedLattice.mul_le_mul habx le_rfl).trans hxcd
      · rintro ⟨a, y, ha, hy, hayd⟩
        obtain ⟨b, c, hb, hc, hbcy⟩ := (sigmaMulClosed_le_emb_iff he k₂ k₃ y).mp hy
        refine ⟨a * b, c, (sigmaMulClosed_le_emb_iff he k₁ k₂ (a * b)).mpr ⟨a, b, ha, hb, le_rfl⟩,
          hc, ?_⟩
        rw [mul_assoc]; exact (CommResiduatedLattice.mul_le_mul le_rfl hbcy).trans hayd
    rw [(isClosedElem_eq_sInf_upperBounds he
        (sigmaMulClosed_isClosedElem he (sigmaMulClosed e k₁ k₂) k₃)).2.2,
      (isClosedElem_eq_sInf_upperBounds he
        (sigmaMulClosed_isClosedElem he k₁ (sigmaMulClosed e k₂ k₃))).2.2]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨d, (heq_iff d).mp hd, hdz⟩,
      fun ⟨d, hd, hdz⟩ ↦ ⟨d, (heq_iff d).mpr hd, hdz⟩⟩
  conv_lhs => rw [← he.sSup_closed_le u, ← he.sSup_closed_le v, ← he.sSup_closed_le w]
  conv_rhs => rw [← he.sSup_closed_le u, ← he.sSup_closed_le v, ← he.sSup_closed_le w]
  simp only [sSup_eq_iSup, Set.mem_ofPred_eq]
  conv_lhs => simp only [sigmaMul_iSup₂_right he]; simp only [sigmaMul_iSup₂_left he]
  conv_rhs =>
    simp only [sigmaMul_iSup₂_right he]; simp only [sigmaMul_iSup₂_left he]
    simp only [sigmaMul_iSup₂_right he]
  refine le_antisymm
    (iSup₂_le fun k₃ hk₃ ↦ iSup₂_le fun k₂ hk₂ ↦ iSup₂_le fun k₁ hk₁ ↦
      (hclosed_assoc k₁ k₂ k₃ hk₁.1 hk₂.1 hk₃.1).le.trans
        (le_iSup₂_of_le k₃ hk₃ (le_iSup₂_of_le k₁ hk₁ (le_iSup₂_of_le k₂ hk₂ le_rfl))))
    (iSup₂_le fun k₃ hk₃ ↦ iSup₂_le fun k₁ hk₁ ↦ iSup₂_le fun k₂ hk₂ ↦
      (hclosed_assoc k₁ k₂ k₃ hk₁.1 hk₂.1 hk₃.1).symm.le.trans
        (le_iSup₂_of_le k₃ hk₃ (le_iSup₂_of_le k₂ hk₂ (le_iSup₂_of_le k₁ hk₁ le_rfl))))

/-- Right unit law `sigmaMul e u (e 1) = u`. -/
theorem sigmaMul_one_right {e : R →o L} (he : Order.IsCanonicalExtension e) (u : L) :
    sigmaMul e u (e 1) = u := by
  have hclosed_one : ∀ k : L, Order.IsClosedElem e k → sigmaMul e k (e 1) = k := fun k hk ↦ by
    rw [sigmaMul_of_isClosedElem e hk (Order.isClosedElem_emb e 1)]
    have heq_iff : ∀ d : R, sigmaMulClosed e k (e 1) ≤ e d ↔ k ≤ e d := fun d ↦ by
      rw [sigmaMulClosed_le_emb_iff he]
      refine ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ha.trans (e.monotone ((mul_one a).ge.trans
        ((CommResiduatedLattice.mul_le_mul le_rfl (he.le_iff_le.mp hb)).trans hab))),
        fun hkd ↦ ⟨d, 1, hkd, le_rfl, (mul_one d).le⟩⟩
    rw [(isClosedElem_eq_sInf_upperBounds he (sigmaMulClosed_isClosedElem he k (e 1))).2.2]
    conv_rhs => rw [(isClosedElem_eq_sInf_upperBounds he hk).2.2]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨d, (heq_iff d).mp hd, hdz⟩,
      fun ⟨d, hd, hdz⟩ ↦ ⟨d, (heq_iff d).mpr hd, hdz⟩⟩
  conv_lhs => rw [← he.sSup_closed_le u, sSup_eq_iSup]
  simp only [Set.mem_ofPred_eq, sigmaMul_iSup₂_left he]
  refine le_antisymm (iSup₂_le fun k hk ↦ (hclosed_one k hk.1).le.trans hk.2) ?_
  conv_lhs => rw [← he.sSup_closed_le u]
  exact sSup_le fun k hk ↦ (hclosed_one k hk.1).symm.le.trans (le_iSup₂_of_le k hk le_rfl)

/-- Left unit law `sigmaMul e (e 1) u = u`. -/
theorem one_sigmaMul {e : R →o L} (he : Order.IsCanonicalExtension e) (u : L) :
    sigmaMul e (e 1) u = u := by rw [sigmaMul_comm, sigmaMul_one_right he]

/-- Canonical `CommResiduatedLattice` structure `(sigmaMul e, e 1, piHimp e)` on any canonical
extension `(L, e)` of a bounded commutative residuated lattice `R`. -/
@[expose, instance_reducible]
noncomputable def canonCommResiduatedLattice {e : R →o L} (he : Order.IsCanonicalExtension e) :
    CommResiduatedLattice L where
  mul := sigmaMul e; one := e 1; himp := piHimp e
  mul_assoc := sigmaMul_assoc he; one_mul := one_sigmaMul he
  mul_one := sigmaMul_one_right he; mul_comm := sigmaMul_comm e
  mul_le_iff_le_himp {u v w} := sigmaMul_le_iff_le_piHimp he u v w

/-- Integrality transfers from `R` to `(L, canonCommResiduatedLattice he)`. -/
theorem isIntegralResiduated_canonCommResiduatedLattice {e : R →o L}
    (he : Order.IsCanonicalExtension e) [IsIntegralResiduated R] :
    @IsIntegralResiduated L inferInstance (canonCommResiduatedLattice he).toOne :=
  @IsIntegralResiduated.mk L inferInstance (canonCommResiduatedLattice he).toOne fun u ↦ by
    change u ≤ e 1; rw [IsIntegralResiduated.one_eq_top, he.map_top]; exact le_top

/-- Canonical embedding `e : R →o L` upgraded to a residuated lattice homomorphism
`RLHom R L` into `(L, canonCommResiduatedLattice he)`. -/
@[expose]
noncomputable def embRLHom {e : R →o L} (he : Order.IsCanonicalExtension e) :
    @RLHom R L _ inferInstance (canonCommResiduatedLattice he) inferInstance :=
  let _instL : CommResiduatedLattice L := canonCommResiduatedLattice he
  { toFun := e, map_sup' := he.map_sup, map_inf' := he.map_inf
    map_mul' := fun a b ↦ by
      change e (a * b) = sigmaMul e (e a) (e b)
      rw [sigmaMul_of_isClosedElem e (Order.isClosedElem_emb e a) (Order.isClosedElem_emb e b)]
      exact le_antisymm (le_sInf fun _ ⟨a', b', ha', hb', h⟩ ↦ h ▸ e.monotone
        (CommResiduatedLattice.mul_le_mul (he.le_iff_le.mp ha') (he.le_iff_le.mp hb')))
        (sInf_le ⟨a, b, le_rfl, le_rfl, rfl⟩)
    map_himp' := fun a b ↦ by
      change e (a ⇨ b) = piHimp e (e a) (e b)
      refine le_antisymm (le_sInf fun _ ⟨k, o, _, hka, _, hbo, h⟩ ↦
          h ▸ le_sSup ⟨a, b, hka, hbo, rfl⟩) ?_
      have h1 : piHimp e (e a) (e b) ≤ piHimpClosedOpen e (e a) (e b) :=
        sInf_le ⟨e a, e b, Order.isClosedElem_emb e a, le_rfl, Order.isOpenElem_emb e b, le_rfl,
          rfl⟩
      exact h1.trans (sSup_le fun _ ⟨a', b', ha', hb', h⟩ ↦ h ▸ e.monotone
        (CommResiduatedLattice.mul_le_iff_le_himp.mp ((CommResiduatedLattice.mul_le_mul
          (he.le_iff_le.mp ha') le_rfl).trans ((CommResiduatedLattice.mul_himp_le a' b').trans
            (he.le_iff_le.mp hb')))))
    map_bot' := he.map_bot, map_top' := he.map_top }

/-- Pointwise evaluation of `embRLHom he`. -/
@[simp, grind =]
theorem embRLHom_apply {e : R →o L} (he : Order.IsCanonicalExtension e) (a : R) :
    embRLHom he a = e a := rfl

end Bounded

end GeneralResiduated

section HeytingAndLinear

/-- Every `Order.IsCanonicalExtension` embedding `e : H →o L` of a Heyting algebra `H` into a
completely distributive lattice `L` preserves Heyting implication `⇨`. -/
theorem isCanonicalExtension_map_himp {H : Type u} {L : Type v}
    [HeytingAlgebra H] [CompletelyDistribLattice L] {e : H →o L}
    (he : Order.IsCanonicalExtension e) (a b : H) : e (a ⇨ b) = e a ⇨ e b := by
  let instR : CommResiduatedLattice H := HeytingAlgebra.toCommResiduatedLattice H
  have hmul : ∀ u v : L, @sigmaMul H L instR inferInstance e u v = u ⊓ v := by
    intro u v
    have hclosed : ∀ k₁ k₂ : L, Order.IsClosedElem e k₁ → Order.IsClosedElem e k₂ →
        @sigmaMulClosed H L instR inferInstance e k₁ k₂ = k₁ ⊓ k₂ := fun k₁ k₂ hk₁ hk₂ ↦ by
      refine le_antisymm (le_inf ?_ ?_) (le_sInf fun _ ⟨x, y, hx, hy, h⟩ ↦
          h ▸ (he.map_inf x y ▸ inf_le_inf hx hy))
      · conv_rhs => rw [(isClosedElem_eq_sInf_upperBounds he hk₁).2.2]
        refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
        exact (sInf_le ⟨x, ⊤, hx, he.map_top ▸ le_top, rfl⟩ :
          @sigmaMulClosed H L instR inferInstance e k₁ k₂ ≤ e (x * ⊤)).trans_eq
          (congrArg e (inf_top_eq x))
      · conv_rhs => rw [(isClosedElem_eq_sInf_upperBounds he hk₂).2.2]
        refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
        exact (sInf_le ⟨⊤, y, he.map_top ▸ le_top, hy, rfl⟩ :
          @sigmaMulClosed H L instR inferInstance e k₁ k₂ ≤ e (⊤ * y)).trans_eq
          (congrArg e (top_inf_eq y))
    refine le_antisymm (sSup_le fun _ ⟨k₁, k₂, hk₁, hku, hk₂, hkv, h⟩ ↦
        h ▸ (hclosed k₁ k₂ hk₁ hk₂).symm ▸ inf_le_inf hku hkv) ?_
    conv_lhs => rw [← he.sSup_closed_le u, ← he.sSup_closed_le v]
    rw [sSup_inf_eq]; refine iSup₂_le fun k₁ ⟨hk₁, hku⟩ ↦ ?_
    rw [inf_sSup_eq]; refine iSup₂_le fun k₂ ⟨hk₂, hkv⟩ ↦ ?_
    rw [← hclosed k₁ k₂ hk₁ hk₂]; exact le_sSup ⟨k₁, k₂, hk₁, hku, hk₂, hkv, rfl⟩
  have hhimp : ∀ u v : L, @piHimp H L instR inferInstance e u v = u ⇨ v := fun u v ↦
    le_antisymm (le_himp_iff.mpr <| inf_comm u (@piHimp H L instR inferInstance e u v) ▸
        hmul u (@piHimp H L instR inferInstance e u v) ▸
        (@sigmaMul_le_iff_le_piHimp H L instR _ _ e he u _ v).mpr le_rfl)
      ((@sigmaMul_le_iff_le_piHimp H L instR _ _ e he u (u ⇨ v) v).mp
        (by rw [hmul, inf_comm]; exact le_himp_iff.mp le_rfl))
  let _instL : CommResiduatedLattice L := @canonCommResiduatedLattice H L instR _ _ e he
  have hemb : e (a ⇨ b) = @piHimp H L instR inferInstance e (e a) (e b) :=
    (@embRLHom H L instR inferInstance inferInstance e he).map_himp' a b
  rw [hemb, hhimp]

/-- Canonical `RLHom H L` induced by `e : H →o L` when `H` is a `HeytingAlgebra` and `L` is a
`CompletelyDistribLattice` (equipping both with `HeytingAlgebra.toCommResiduatedLattice`). -/
@[expose]
noncomputable def heytingEmbRLHom {H : Type u} {L : Type v}
    [HeytingAlgebra H] [CompletelyDistribLattice L] {e : H →o L}
    (he : Order.IsCanonicalExtension e) :
    @RLHom H L (HeytingAlgebra.toCommResiduatedLattice H) inferInstance
      (HeytingAlgebra.toCommResiduatedLattice L) inferInstance :=
  let _instH : CommResiduatedLattice H := HeytingAlgebra.toCommResiduatedLattice H
  let _instL : CommResiduatedLattice L := HeytingAlgebra.toCommResiduatedLattice L
  { toFun := e, map_sup' := he.map_sup, map_inf' := he.map_inf, map_mul' := he.map_inf
    map_himp' := isCanonicalExtension_map_himp he, map_bot' := he.map_bot, map_top' := he.map_top }

/-- Pointwise evaluation of `heytingEmbRLHom he`. -/
@[simp, grind =]
theorem heytingEmbRLHom_apply {H : Type u} {L : Type v}
    [HeytingAlgebra H] [CompletelyDistribLattice L] {e : H →o L}
    (he : Order.IsCanonicalExtension e) (a : H) :
    heytingEmbRLHom he a = e a := rfl

/-- **Heyting–residuated lift theorem**: for any `RLHom f` between Heyting algebras (equipped with
`HeytingAlgebra.toCommResiduatedLattice`), `f` preserves Heyting implication, its underlying
`RLHom.toBoundedLatticeHom` lifts uniquely to `F := smoothLift he₁ he₂ f.toBoundedLatticeHom`,
and `F` preserves Heyting implication on `L₁ → L₂`, yielding a unique lifting `RLHom L₁ L₂`. -/
theorem heytingToResiduated_rlHom_preservesImp
    {H₁ : Type u} {H₂ : Type v} {L₁ : Type w} {L₂ : Type z}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    [CompletelyDistribLattice L₁] [CompletelyDistribLattice L₂]
    {e₁ : H₁ →o L₁} {e₂ : H₂ →o L₂}
    (he₁ : Order.IsCanonicalExtension e₁) (he₂ : Order.IsCanonicalExtension e₂)
    (f : @RLHom H₁ H₂ (HeytingAlgebra.toCommResiduatedLattice H₁) inferInstance
      (HeytingAlgebra.toCommResiduatedLattice H₂) inferInstance) :
    let F := smoothLift he₁ he₂
      (@RLHom.toBoundedLatticeHom H₁ H₂ (HeytingAlgebra.toCommResiduatedLattice H₁)
        inferInstance (HeytingAlgebra.toCommResiduatedLattice H₂) inferInstance f)
    (∀ a b : H₁, f (a ⇨ b) = f a ⇨ f b) ∧
    (∀ a : H₁, F (e₁ a) = e₂ (f a)) ∧
    (∀ u v : L₁, F (u ⇨ v) = F u ⇨ F v) ∧
    ∃! G : @RLHom L₁ L₂ (HeytingAlgebra.toCommResiduatedLattice L₁) inferInstance
        (HeytingAlgebra.toCommResiduatedLattice L₂) inferInstance,
      (∀ a : H₁, G (e₁ a) = e₂ (f a)) ∧
      (@RLHom.toBoundedLatticeHom L₁ L₂ (HeytingAlgebra.toCommResiduatedLattice L₁)
        inferInstance (HeytingAlgebra.toCommResiduatedLattice L₂) inferInstance G) =
          F.toBoundedLatticeHom := by
  let _instR₁ : CommResiduatedLattice H₁ := HeytingAlgebra.toCommResiduatedLattice H₁
  let _instR₂ : CommResiduatedLattice H₂ := HeytingAlgebra.toCommResiduatedLattice H₂
  let _instL₁ : CommResiduatedLattice L₁ := HeytingAlgebra.toCommResiduatedLattice L₁
  let _instL₂ : CommResiduatedLattice L₂ := HeytingAlgebra.toCommResiduatedLattice L₂
  let h : BoundedLatticeHom H₁ H₂ := RLHom.toBoundedLatticeHom f
  let F : CompleteLatticeHom L₁ L₂ := smoothLift he₁ he₂ h
  have hf_himp : ∀ a b : H₁, f (a ⇨ b) = f a ⇨ f b := f.map_himp
  have hF_emb : ∀ a : H₁, F (e₁ a) = e₂ (f a) := fun a ↦ smoothLift_emb he₁ he₂ h a
  have hF_himp : ∀ u v : L₁, F (u ⇨ v) = F u ⇨ F v := fun u v ↦ by
    refine le_antisymm (by rw [le_himp_iff, ← map_inf F]; exact OrderHomClass.mono F himp_inf_le) ?_
    by_contra hnot
    obtain ⟨P₂, hP₂, hP₂_le, hP₂_not⟩ := exists_primeFilter_sInf_le_not_le he₂ hnot
    let p₂ : L₂ := sInf (e₂ '' (P₂ : Set H₂))
    let F_adj : L₂ → L₁ := fun z ↦ sInf {w : L₁ | z ≤ F w}
    have hadj : GaloisConnection F_adj F := fun z w ↦
      ⟨fun hzw ↦ (show z ≤ sInf (F '' {w' : L₁ | z ≤ F w'}) from
          le_sInf fun _ ⟨w', hw', h'⟩ ↦ h' ▸ hw').trans
        (by rw [← map_sInf F]; exact OrderHomClass.mono F hzw), fun hzw ↦ sInf_le hzw⟩
    obtain ⟨Q₁, hQ₁, hQ₁_le, hQ₁_not⟩ := exists_primeFilter_sInf_le_not_le he₁
      (fun hle ↦ hP₂_not ((hadj p₂ (u ⇨ v)).mp (le_himp_iff.mpr hle)))
    have hsub_pre : f ⁻¹' (P₂ : Set H₂) ⊆ (Q₁ : Set H₁) := fun a haP ↦ by
      have hfa : p₂ ≤ F (e₁ a) := hF_emb a ▸ sInf_le (Set.mem_image_of_mem e₂ haP)
      obtain ⟨c, hcQ, hca⟩ := (he₁.sInf_image_le_emb_iff Q₁.nonempty Q₁.directed a).mp
        ((hQ₁_le.trans inf_le_left).trans ((hadj p₂ (e₁ a)).mpr hfa))
      exact Q₁.mem_of_le hca hcQ
    let F₀ : Order.PFilter H₂ := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {z : H₂ | ∃ p ∈ P₂, ∃ a ∈ Q₁, p ⊓ f a ≤ z})
        ⟨⊤, ⊤, P₂.top_mem, ⊤, Q₁.top_mem, le_top⟩
        (fun _ ⟨p₁, hp₁, a₁, ha₁, h₁⟩ _ ⟨p₂', hp₂', a₂, ha₂, h₂⟩ ↦
          ⟨(p₁ ⊓ p₂') ⊓ f (a₁ ⊓ a₂), ⟨p₁ ⊓ p₂', P₂.inf_mem hp₁ hp₂',
            a₁ ⊓ a₂, Q₁.inf_mem ha₁ ha₂, le_rfl⟩,
            by rw [f.map_inf]; exact (inf_le_inf inf_le_left inf_le_left).trans h₁,
            by rw [f.map_inf]; exact (inf_le_inf inf_le_right inf_le_right).trans h₂⟩)
        (fun hxy ⟨p, hp, a, ha, h⟩ ↦ ⟨p, hp, a, ha, h.trans hxy⟩)
    let I₀ : Order.Ideal H₂ := Order.IsIdeal.toIdeal
      ({ IsLowerSet := fun _ _ hxy ⟨c, hc, hy⟩ ↦ ⟨c, hc, hxy.trans hy⟩
         Nonempty := by
           obtain ⟨c, hc⟩ : ∃ c : H₁, c ∉ Q₁ := by
             by_contra! hall; exact hQ₁.isProper (Set.eq_univ_of_forall hall)
           exact ⟨f c, c, hc, le_rfl⟩
         Directed := fun _ ⟨c₁, hc₁, h₁⟩ _ ⟨c₂, hc₂, h₂⟩ ↦
           ⟨f (c₁ ⊔ c₂), ⟨c₁ ⊔ c₂, hQ₁.compl_ideal.toIdeal.sup_mem hc₁ hc₂, le_rfl⟩,
             f.map_sup c₁ c₂ ▸ h₁.trans le_sup_left, f.map_sup c₁ c₂ ▸ h₂.trans le_sup_right⟩ } :
        Order.IsIdeal {y : H₂ | ∃ c ∉ Q₁, y ≤ f c})
    have hdisj : Disjoint (F₀ : Set H₂) (I₀ : Set H₂) := by
      rw [Set.disjoint_left]; rintro z ⟨p, hpP, a, haQ, hpaz⟩ ⟨c, hcQ, hzc⟩
      have hfac : f (a ⇨ c) ∈ P₂ := hf_himp a c ▸
        P₂.mem_of_le (le_himp_iff.mpr (inf_comm p (f a) ▸ (hpaz.trans hzc))) hpP
      exact hcQ (Q₁.mem_of_le (inf_himp_le : a ⊓ (a ⇨ c) ≤ c) (Q₁.inf_mem haQ (hsub_pre hfac)))
    obtain ⟨Q₂, _, hF₀Q₂, hQ₂disj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have hP₂Q₂ : P₂ ≤ Q₂ := fun p hpP ↦
      hF₀Q₂ ⟨p, hpP, ⊤, Q₁.top_mem, by rw [f.map_top, inf_top_eq]; exact le_rfl⟩
    have hfQ₁Q₂ : ∀ a ∈ Q₁, f a ∈ Q₂ := fun a haQ ↦
      hF₀Q₂ ⟨⊤, P₂.top_mem, a, haQ, by rw [top_inf_eq]; exact le_rfl⟩
    rw [he₁.le_iff_forall_open] at hQ₁_not; push Not at hQ₁_not
    obtain ⟨o, ho, hvo, hQ₁o⟩ := hQ₁_not
    obtain ⟨J, hJne, hJdir, rfl⟩ := (Order.isOpenElem_iff).mp ho
    have hJ_notQ₁ : ∀ a ∈ J, a ∉ Q₁ := fun a haJ haQ₁ ↦
      hQ₁o ((sInf_le (Set.mem_image_of_mem e₁ haQ₁)).trans (le_sSup (Set.mem_image_of_mem e₁ haJ)))
    have hq₂_le_Fv : sInf (e₂ '' (Q₂ : Set H₂)) ≤ F v := by
      have hq₂_le_Fu : sInf (e₂ '' (Q₂ : Set H₂)) ≤ F u :=
        (show sInf (e₂ '' (Q₂ : Set H₂)) ≤ F (sInf (e₁ '' (Q₁ : Set H₁))) by
          rw [map_sInf F, Set.image_image]
          exact sInf_le_sInf fun _ ⟨a, haQ, ha⟩ ↦ ⟨f a, hfQ₁Q₂ a haQ, ha ▸ (hF_emb a).symm⟩).trans
          (OrderHomClass.mono F (hQ₁_le.trans inf_le_right))
      exact (le_inf (sInf_le_sInf (Set.image_mono fun _ hx ↦ hP₂Q₂ hx)) hq₂_le_Fu).trans
        (le_himp_iff.mp hP₂_le)
    have hFo_eq : F (sSup (e₁ '' J)) = sSup (e₂ '' (f '' J)) := by
      rw [map_sSup F, Set.image_image, Set.image_image]; congr 1; ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨a, haJ, hya⟩ ↦ ⟨a, haJ, (hF_emb a).symm.trans hya⟩,
        fun ⟨a, haJ, hya⟩ ↦ ⟨a, haJ, (hF_emb a).trans hya⟩⟩
    obtain ⟨b, hbQ₂, _, ⟨a, haJ, rfl⟩, hbfa⟩ :=
      he₂.compact (Q₂ : Set H₂) (f '' J) Q₂.nonempty Q₂.directed (hJne.image f)
        (directedOn_le_image hJdir f.monotone)
          (hFo_eq ▸ (hq₂_le_Fv.trans (OrderHomClass.mono F hvo)))
    exact Set.disjoint_left.mp hQ₂disj (Q₂.mem_of_le hbfa hbQ₂) ⟨a, hJ_notQ₁ a haJ, le_rfl⟩
  let G₀ : @RLHom L₁ L₂ _ _ _ _ :=
    { toFun := F, map_sup' := map_sup F, map_inf' := map_inf F, map_mul' := map_inf F,
      map_himp' := hF_himp, map_bot' := map_bot F, map_top' := map_top F }
  exact ⟨hf_himp, hF_emb, hF_himp, G₀, ⟨hF_emb, by ext u; rfl⟩,
    fun G ⟨_, hG_blh⟩ ↦ by ext u; exact congrArg (fun k : BoundedLatticeHom L₁ L₂ ↦ k u) hG_blh⟩

/-- Identity preservation under `heytingToResiduated_rlHom_preservesImp`: lifting `RLHom.id H`
yields `CompleteLatticeHom.id L`. -/
theorem heytingToResiduated_rlHom_id {H : Type u} {L : Type v}
    [HeytingAlgebra H] [CompletelyDistribLattice L] {e : H →o L}
    (he : Order.IsCanonicalExtension e) :
    smoothLift he he (@RLHom.toBoundedLatticeHom H H (HeytingAlgebra.toCommResiduatedLattice H)
      inferInstance (HeytingAlgebra.toCommResiduatedLattice H) inferInstance
      (@RLHom.id H (HeytingAlgebra.toCommResiduatedLattice H) inferInstance)) =
      CompleteLatticeHom.id L := by
  have hid : (@RLHom.toBoundedLatticeHom H H (HeytingAlgebra.toCommResiduatedLattice H)
      inferInstance (HeytingAlgebra.toCommResiduatedLattice H) inferInstance
      (@RLHom.id H (HeytingAlgebra.toCommResiduatedLattice H) inferInstance)) =
      BoundedLatticeHom.id H := by ext a; rfl
  rw [hid]; exact smoothLift_id he

/-- Definitional bridge: `LinearOrder.toCommResiduatedLattice α` coincides with
`HeytingAlgebra.toCommResiduatedLattice α` under `LinearOrder.toBiheytingAlgebra`. -/
theorem linearOrder_toCommResiduatedLattice_eq_heyting (α : Type u) [LinearOrder α]
    [BoundedOrder α] : LinearOrder.toCommResiduatedLattice α =
      @HeytingAlgebra.toCommResiduatedLattice α
        (LinearOrder.toBiheytingAlgebra α).toHeytingAlgebra := rfl

/-- Every `Order.IsCanonicalExtension` of a bounded linear order `α` into a completely distributive
lattice `L` maps Gödel implication `if a ≤ b then ⊤ else b` to Heyting implication `e a ⇨ e b`.
-/
theorem linearOrder_isCanonicalExtension_map_godelImp {α : Type u} {L : Type v}
    [LinearOrder α] [BoundedOrder α] [CompletelyDistribLattice L] {e : α →o L}
    (he : Order.IsCanonicalExtension e) (a b : α) :
    e (if a ≤ b then ⊤ else b) =
      @HImp.himp L (CompletelyDistribLattice.toBiheytingAlgebra.toHImp) (e a) (e b) := by
  let instBH : BiheytingAlgebra α := LinearOrder.toBiheytingAlgebra α
  have h1 : (if a ≤ b then (⊤ : α) else b) = @HImp.himp α instBH.toHeytingAlgebra.toHImp a b := rfl
  rw [h1]; exact @isCanonicalExtension_map_himp α L instBH.toHeytingAlgebra _ e he a b

end HeytingAndLinear

end ResiduatedAndHeyting

/-! ### Non-Vacuity and Non-Smooth Separation Witnesses -/

section Witnesses

private lemma exists_stoneSpectrum_of_filter_set {F_set : Set (Set ℕ)}
    (hne : F_set.Nonempty) (hdir : DirectedOn (· ≥ ·) F_set)
    (hmem : ∀ {S T : Set ℕ}, S ≤ T → S ∈ F_set → T ∈ F_set) (hbot : ∅ ∉ F_set) :
    ∃ U : StoneSpectrum (Set ℕ), F_set ⊆ (U : Set (Set ℕ)) := by
  let F : Order.PFilter (Set ℕ) := Order.IsPFilter.toPFilter (Order.IsPFilter.of_def hne hdir @hmem)
  have hdisj : Disjoint (F : Set (Set ℕ)) (Order.Ideal.principal (∅ : Set ℕ) : Set (Set ℕ)) := by
    rw [Set.disjoint_left]; intro S hSF hSbot
    exact hbot ((Set.subset_empty_iff.mp (Order.Ideal.mem_principal.mp hSbot)) ▸ hSF)
  obtain ⟨P, hP, hFP, _⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨P, hP⟩, fun _ h ↦ hFP h⟩

private def natStonePrincipal (k : ℕ) : StoneSpectrum (Set ℕ) :=
  ⟨Order.PFilter.principal {k},
    ⟨{ IsLowerSet := fun _ _ h hS hle ↦ hS (hle.trans h), Nonempty := ⟨∅, by simp⟩
       Directed := fun S hS T hT ↦ ⟨S ∪ T, fun h ↦
         (h (Set.mem_singleton k)).elim (fun h1 ↦ hS (Set.singleton_subset_iff.mpr h1))
           fun h2 ↦ hT (Set.singleton_subset_iff.mpr h2),
         Set.subset_union_left, Set.subset_union_right⟩ }⟩⟩

/-- **Concrete infinite Galois-connection lift witness**: on `WithTop ℕ`, the strictly
non-identity predecessor–successor Galois connection `(f, g)` (`f n = n - 1`, `g m = m + 1` on `ℕ`,
fixing `⊤`) lifts to a nontrivial adjoint pair `(f^σ, g^π)` on
`Order.CanonicalExtension (WithTop ℕ)`. -/
theorem exists_galoisConnection_sigmaPi_witness :
    ∃ (f g : WithTop ℕ → WithTop ℕ),
      GaloisConnection f g ∧ f ≠ id ∧ g ≠ id ∧
      GaloisConnection
        (mapSigmaExt (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom
          (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom f)
        (mapPiExt (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom
          (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom g) ∧
      (∀ a : WithTop ℕ,
        mapSigmaExt (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom
          (Order.CanonicalExtension.emb (A := WithTop ℕ)).toOrderHom f
          (Order.CanonicalExtension.toCE a) = Order.CanonicalExtension.toCE (f a)) := by
  let f : WithTop ℕ → WithTop ℕ := WithTop.map (· - 1)
  let g : WithTop ℕ → WithTop ℕ := WithTop.map (· + 1)
  have hfg : GaloisConnection f g := by
    change ∀ a b : WithTop ℕ, f a ≤ b ↔ a ≤ g b
    rw [WithTop.forall]
    refine ⟨by rw [WithTop.forall]; exact ⟨by simp [f, g], fun m ↦ by simp [f, g]⟩, fun n ↦ ?_⟩
    rw [WithTop.forall]
    refine ⟨by simp [f, g], fun m ↦ ?_⟩
    simp only [f, g, WithTop.map_coe, WithTop.coe_le_coe]
    omega
  refine ⟨f, g, hfg, ?_, ?_, canonicalExtension_sigmaPi_galoisConnection_adj hfg,
    fun a ↦ mapSigmaExt_emb canonicalExtension_isLatticeCanonicalExt _ hfg.monotone_l a⟩
  · intro h; have h1 : f (Option.some 1) = Option.some 1 := congrFun h (Option.some 1)
    dsimp [f, WithTop.map, Option.map] at h1; cases h1
  · intro h; have h0 : g (Option.some 0) = Option.some 0 := congrFun h (Option.some 0)
    dsimp [g, WithTop.map, Option.map] at h0; cases h0

/-- **Concrete Heyting–residuated `RLHom` lift witness**: the surjective non-injective
projection `Prod.fst : Set Bool × Set Bool → Set Bool` induces an `RLHom` whose smooth lift
preserves Heyting implication on `Order.CanonicalExtension`. -/
theorem exists_heytingToResiduated_rlHom_witness :
    ∃ (L₁ L₂ : Type) (_ : CompletelyDistribLattice L₁) (_ : CompletelyDistribLattice L₂)
      (e₁ : Set Bool × Set Bool →o L₁) (e₂ : Set Bool →o L₂)
      (he₁ : Order.IsCanonicalExtension e₁) (he₂ : Order.IsCanonicalExtension e₂)
      (f : @RLHom (Set Bool × Set Bool) (Set Bool)
        (HeytingAlgebra.toCommResiduatedLattice _) inferInstance
        (HeytingAlgebra.toCommResiduatedLattice _) inferInstance),
      ¬ Function.Injective f ∧ (∀ a b, f (a ⇨ b) = f a ⇨ f b) ∧
      (∀ u v : L₁,
        smoothLift he₁ he₂ (@RLHom.toBoundedLatticeHom _ _
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance f) (u ⇨ v) =
        smoothLift he₁ he₂ (@RLHom.toBoundedLatticeHom _ _
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance f) u ⇨
        smoothLift he₁ he₂ (@RLHom.toBoundedLatticeHom _ _
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance
          (HeytingAlgebra.toCommResiduatedLattice _) inferInstance f) v) := by
  let _instR₁ := HeytingAlgebra.toCommResiduatedLattice (Set Bool × Set Bool)
  let _instR₂ := HeytingAlgebra.toCommResiduatedLattice (Set Bool)
  let instL₁ := Order.CanonicalExtension.instCompletelyDistribLattice (Set Bool × Set Bool)
  let instL₂ := Order.CanonicalExtension.instCompletelyDistribLattice (Set Bool)
  let f : @RLHom (Set Bool × Set Bool) (Set Bool) _ _ _ _ :=
    { toFun := Prod.fst, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_himp' := fun _ _ ↦ rfl, map_bot' := rfl, map_top' := rfl }
  refine ⟨Order.CanonicalExtension (Set Bool × Set Bool), Order.CanonicalExtension (Set Bool),
    instL₁, instL₂, (Order.CanonicalExtension.emb (A := Set Bool × Set Bool)).toOrderHom,
    (Order.CanonicalExtension.emb (A := Set Bool)).toOrderHom,
    canonicalExtension_isLatticeCanonicalExt, canonicalExtension_isLatticeCanonicalExt, f,
    fun hinj ↦ Set.empty_ne_univ (congrArg Prod.snd (@hinj (∅, ∅) (∅, Set.univ) rfl)),
    f.map_himp, (@heytingToResiduated_rlHom_preservesImp _ _ _ _ _ _ instL₁ instL₂ _ _
      canonicalExtension_isLatticeCanonicalExt canonicalExtension_isLatticeCanonicalExt f).2.2.1⟩

/-- **Sharpness witness separating `mapSigmaExt` and `mapPiExt`**: there exist Boolean algebras
`A, B`, canonical extensions `eA, eB`, a monotone map `f : A → B`, and an element `u` such that
`mapSigmaExt eA eB f u < mapPiExt eA eB f u`. -/
theorem exists_monotone_sigmaExt_lt_piExt :
    ∃ (A : Type) (_ : BooleanAlgebra A) (B : Type) (_ : CompleteBooleanAlgebra B)
      (L : Type) (_ : CompleteLattice L) (M : Type) (_ : CompleteLattice M)
      (eA : A →o L) (eB : B →o M),
      Order.IsCanonicalExtension eA ∧ Order.IsCanonicalExtension eB ∧
      ∃ (f : A → B) (u : L), Monotone f ∧ mapSigmaExt eA eB f u < mapPiExt eA eB f u := by
  classical
  let E : Set ℕ := {k : ℕ | ∃ n : ℕ, k = 2 * n}
  let O : Set ℕ := {k : ℕ | ∃ n : ℕ, k = 2 * n + 1}
  obtain ⟨U_inf, hU_inf_sub⟩ := exists_stoneSpectrum_of_filter_set
    (F_set := {S : Set ℕ | ∃ N : ℕ, ∀ n ≥ N, 2 * n ∈ S})
    ⟨Set.univ, ⟨0, fun _ _ ↦ Set.mem_univ _⟩⟩
    (fun S₁ ⟨N₁, h₁⟩ S₂ ⟨N₂, h₂⟩ ↦ ⟨S₁ ∩ S₂, ⟨max N₁ N₂, fun n hn ↦
      ⟨h₁ n ((le_max_left N₁ N₂).trans hn), h₂ n ((le_max_right N₁ N₂).trans hn)⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩)
    (fun {S T} hsub ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hsub (hN n hn)⟩)
    (by rintro ⟨N, hN⟩; exact Set.notMem_empty _ (hN N le_rfl))
  have hU_inf_even : ∀ N : ℕ, {k : ℕ | ∃ n ≥ N, k = 2 * n} ∈ U_inf := fun N ↦
    Set.mem_of_mem_of_subset (s := {S : Set ℕ | ∃ M : ℕ, ∀ n ≥ M, 2 * n ∈ S})
      ⟨N, fun n hn ↦ ⟨n, hn, rfl⟩⟩ hU_inf_sub
  have hE : E ∈ U_inf := U_inf.toPFilter.mem_of_le
    (show {k : ℕ | ∃ n ≥ 0, k = 2 * n} ⊆ E from fun _ ⟨n, _, h⟩ ↦ ⟨n, h⟩) (hU_inf_even 0)
  have hU_inf_odd : O ∉ U_inf := fun hO ↦ by
    have hEO : E ∩ O = ∅ := by
      ext k; simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_ofPred_eq, E, O,
        iff_false, not_and]; rintro ⟨n, rfl⟩ ⟨m, hm⟩; omega
    have hbot : (∅ : Set ℕ) ∈ U_inf.toPFilter := by rw [← hEO]; exact U_inf.toPFilter.inf_mem hE hO
    exact U_inf.toPFilter.bot_notMem hbot
  let eA := OrderHom.ofClass (StoneSpectrum.canonicalExtensionEmb (Set ℕ))
  let eB : Set Unit →o Set Unit := OrderHom.id
  let f : Set ℕ → Set Unit := fun S ↦ if ∃ n : ℕ, 2 * n ∈ S ∧ 2 * n + 1 ∈ S then Set.univ else ∅
  have hf_mono : Monotone f := fun S T hST ↦ by
    dsimp [f]; split_ifs with hS hT
    · exact le_rfl
    · exact False.elim (hT (let ⟨n, h1, h2⟩ := hS; ⟨n, hST h1, hST h2⟩))
    · exact bot_le
    · exact le_rfl
  let u : Set (StoneSpectrum (Set ℕ)) :=
    {U : StoneSpectrum (Set ℕ) | U = U_inf ∨ ∃ n : ℕ, U = natStonePrincipal (2 * n + 1)}
  refine ⟨Set ℕ, inferInstance, Set Unit, inferInstance, Set (StoneSpectrum (Set ℕ)),
    inferInstance, Set Unit, inferInstance, eA, eB, stoneSpectrum_isLatticeCanonicalExt (Set ℕ),
    finiteLattice_selfIsCanonicalExtension, f, u, hf_mono, ?_⟩
  have hsig : mapSigmaExt eA eB f u = (∅ : Set Unit) := by
    refine le_bot_iff.mp (sSup_le ?_); rintro _ ⟨k, hk, hku, rfl⟩
    let T_idx : Set ℕ := {n : ℕ | natStonePrincipal (2 * n + 1) ∈ k}
    have hT_fin : T_idx.Finite := by
      by_contra hT_inf
      let T : Set ℕ := {m : ℕ | ∃ n ∈ T_idx, m = 2 * n + 1}
      have hT_img_inf : ((fun n : ℕ ↦ 2 * n + 1) '' T_idx).Infinite :=
        Set.Infinite.image (fun x₁ _ x₂ _ h ↦ by change 2 * x₁ + 1 = 2 * x₂ + 1 at h; omega) hT_inf
      have hT_inf' : T.Infinite := hT_img_inf.mono
        (show (fun n : ℕ ↦ 2 * n + 1) '' T_idx ⊆ T from fun _ ⟨n, hn, h⟩ ↦ ⟨n, hn, h.symm⟩)
      obtain ⟨V, hFV⟩ := exists_stoneSpectrum_of_filter_set (F_set := {S : Set ℕ | (T \ S).Finite})
        ⟨Set.univ, by simp⟩
        (fun S₁ h₁ S₂ h₂ ↦ ⟨S₁ ∩ S₂, show (T \ (S₁ ∩ S₂)).Finite by
          rw [Set.sdiff_inter]; exact h₁.union h₂, Set.inter_subset_left, Set.inter_subset_right⟩)
        (fun hsub h₁ ↦ h₁.subset (Set.sdiff_subset_sdiff_right hsub))
        (fun hfin ↦ hT_inf' (by simpa using hfin))
      have hV_mem_k : V ∈ k := by
        obtain ⟨D, _, _, hk_eq⟩ := (Order.isClosedElem_iff).mp hk
        rw [hk_eq, sInf_eq_sInter, Set.mem_sInter]; rintro _ ⟨S, hSD, rfl⟩
        have hTS : T ⊆ S := fun _ ⟨n, hn, h⟩ ↦ h ▸ by
          dsimp only [T_idx, Set.mem_ofPred_eq] at hn
          rw [hk_eq, sInf_eq_sInter, Set.mem_sInter] at hn
          exact Order.PFilter.mem_principal.mp (StoneSpectrum.mem_canonicalExtensionEmb.mp
            (hn (eA S) (Set.mem_image_of_mem eA hSD))) rfl
        exact Set.mem_of_mem_of_subset (s := {S' : Set ℕ | (T \ S').Finite})
          (show (T \ S).Finite by rw [Set.sdiff_eq_empty.mpr hTS]; exact Set.finite_empty) hFV
      rcases hku hV_mem_k with hV | ⟨n, hV⟩
      · have hTO : T ⊆ O := fun _ ⟨m, _, hm⟩ ↦ hm ▸ ⟨m, rfl⟩
        have hVO : O ∈ V := Set.mem_of_mem_of_subset (s := {S' : Set ℕ | (T \ S').Finite})
          (show (T \ O).Finite by rw [Set.sdiff_eq_empty.mpr hTO]; exact Set.finite_empty) hFV
        rw [hV] at hVO; exact hU_inf_odd hVO
      · have hc : ({2 * n + 1} : Set ℕ)ᶜ ∈ (natStonePrincipal (2 * n + 1)).toPFilter := by
          rw [← hV]; exact Set.mem_of_mem_of_subset (s := {S' : Set ℕ | (T \ S').Finite})
            (show (T \ ({2 * n + 1} : Set ℕ)ᶜ).Finite from
              (Set.finite_singleton (2 * n + 1)).subset fun _ hx ↦ not_not.mp hx.2) hFV
        have hs : ({2 * n + 1} : Set ℕ) ∈ (natStonePrincipal (2 * n + 1)).toPFilter :=
          Order.PFilter.mem_principal.mpr le_rfl
        have hbot_eq : ({2 * n + 1} : Set ℕ) ⊓ ({2 * n + 1} : Set ℕ)ᶜ = ∅ := Set.inter_compl_self _
        have hbot : (∅ : Set ℕ) ∈ (natStonePrincipal (2 * n + 1)).toPFilter := by
          rw [← hbot_eq]; exact (natStonePrincipal (2 * n + 1)).toPFilter.inf_mem hs hc
        exact (natStonePrincipal (2 * n + 1)).toPFilter.bot_notMem hbot
    let N : ℕ := hT_fin.toFinset.sup id + 1
    let S : Set ℕ :=
      {k : ℕ | ∃ n ≥ N, k = 2 * n} ∪ {k : ℕ | ∃ n ∈ hT_fin.toFinset, k = 2 * n + 1}
    have hk_le_S : k ≤ eA S := fun U hUk ↦ by
      rcases hku hUk with hU | ⟨n, hU⟩
      · rw [hU]; exact StoneSpectrum.mem_canonicalExtensionEmb.mpr
          (U_inf.toPFilter.mem_of_le Set.subset_union_left (hU_inf_even N))
      · rw [hU] at hUk ⊢
        exact StoneSpectrum.mem_canonicalExtensionEmb.mpr <| Order.PFilter.mem_principal.mpr
          (Set.singleton_subset_iff.mpr (Or.inr ⟨n, hT_fin.mem_toFinset.mpr hUk, rfl⟩))
    have hfS_empty : f S = ∅ := by
      dsimp [f]; split_ifs with h
      · exfalso; rcases h with ⟨n, hn1, hn2⟩
        rcases hn1 with ⟨m₁, hm₁, h2m₁⟩ | ⟨m₁, _, h2m₁⟩
        · rcases hn2 with ⟨m₂, _, h2m₂⟩ | ⟨m₂, hm₂, h2m₂⟩
          · omega
          · have : m₂ < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm₂); omega
        · omega
      · rfl
    exact le_trans (by rw [mapSigmaExtClosed_def]; exact sInf_le ⟨S, hk_le_S, rfl⟩) hfS_empty.le
  have hpi : mapPiExt eA eB f u = (Set.univ : Set Unit) := by
    refine top_unique (le_sInf ?_); rintro _ ⟨o, ho, huo, rfl⟩
    obtain ⟨I, _, hIdir, rfl⟩ := (Order.isOpenElem_iff).mp ho
    have hUinf_in : U_inf ∈ sSup (eA '' I) := huo (Or.inl rfl)
    rw [sSup_eq_sUnion, Set.mem_sUnion] at hUinf_in
    obtain ⟨_, ⟨S₀, hS₀I, rfl⟩, hS₀U⟩ := hUinf_in
    have hS₀_even : (S₀ ∩ E).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hbot : (∅ : Set ℕ) ∈ U_inf.toPFilter := by
        rw [← hempty]
        exact U_inf.toPFilter.inf_mem (StoneSpectrum.mem_canonicalExtensionEmb.mp hS₀U) hE
      exact U_inf.toPFilter.bot_notMem hbot
    obtain ⟨k, hkS₀, n, rfl⟩ := hS₀_even
    have hUn_in : natStonePrincipal (2 * n + 1) ∈ sSup (eA '' I) := huo (Or.inr ⟨n, rfl⟩)
    rw [sSup_eq_sUnion, Set.mem_sUnion] at hUn_in
    obtain ⟨_, ⟨S₁, hS₁I, rfl⟩, hS₁U⟩ := hUn_in
    obtain ⟨S₂, hS₂I, hS₀₂, hS₁₂⟩ := hIdir S₀ hS₀I S₁ hS₁I
    have h2n1 : 2 * n + 1 ∈ S₁ :=
      Order.PFilter.mem_principal.mp (StoneSpectrum.mem_canonicalExtensionEmb.mp hS₁U) rfl
    have hfS₂ : f S₂ = Set.univ := by
      dsimp [f]; split_ifs with h; · rfl
      exact absurd ⟨n, hS₀₂ hkS₀, hS₁₂ h2n1⟩ h
    rw [mapPiExtOpen_def]
    exact le_sSup (α := Set Unit) ⟨S₂, le_sSup (Set.mem_image_of_mem eA hS₂I), hfS₂⟩
  rw [hsig, hpi]; exact Set.empty_ssubset.mpr ⟨(), Set.mem_univ ()⟩

end Witnesses

end Order.CanonicalExtSiloInterop
