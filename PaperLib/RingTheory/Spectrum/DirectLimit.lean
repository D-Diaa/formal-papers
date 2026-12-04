module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.ProConstructible

import PaperLib.RingTheory.Spectrum.Constructible
import TauCeti.Algebra.Colimit.CommonStage
import TauCeti.Topology.Spectral.Limits.Basic

/-!
# Inverse Limits of Prime Spectra of Directed Colimits of Commutative Rings

This module develops the topological, order-theoretic, spectral, and stage-descent theory of prime
spectra of directed colimits of commutative rings, modeling compatible colimit cocones and
specializing to `Ring.DirectLimit`:

1. **Compatible spectral locus and diagonal pullback (`PrimeSpectrum.compatibleLocus`,
   `PrimeSpectrum.piComap`)**: for any preorder `ι` and system of commutative semiring
   homomorphisms `t i j h : A i →+* A j`, the subspace
   `compatibleLocus t ⊆ ∀ i, PrimeSpectrum (A i)` of transition-compatible prime tuples
   `{w | ∀ i j h, comap (t i j h) (w j) = w i}` is
   pro-constructible (`isProConstructible_compatibleLocus`) and inherits a canonical `SpectralSpace`
   structure (`instSpectralSpaceCompatibleLocus`). Given maps `φ i : A i →+* L`, the diagonal
   pullback `piComap φ : PrimeSpectrum L → ∀ i, PrimeSpectrum (A i)` is continuous, monotone, and
   lands in `compatibleLocus t` under cocone compatibility.
2. **Inverse-limit homeomorphism and order isomorphism (`PrimeSpectrum.coconeHomeomorph`,
   `PrimeSpectrum.coconeOrderIso`, `PrimeSpectrum.directLimitHomeomorph`,
   `PrimeSpectrum.directLimitOrderIso`)**: when `φ` covers `L`, `piComap φ` is both a topological
   embedding (`isEmbedding_piComap`) and an order embedding (`piComap_le_piComap_iff`). Over a
   directed system of commutative semirings whose pointwise kernel pairs become equal at later
   stages, every compatible family `w ∈ compatibleLocus t` glues explicitly to the prime ideal
   `ofCompatible hφt hcover hker w` (`{x : L | ∃ i, ∃ a ∈ (w.1 i).asIdeal, φ i a = x}` =
   `⨆ i, ((w.1 i).asIdeal).map (φ i)`), identifying `Set.range (piComap φ)` with
   `compatibleLocus t` and yielding canonical homeomorphisms and order isomorphisms for general
   colimit cocones and for `Ring.DirectLimit G f`.
3. **Nonemptiness permanence, finite-stage spectral descent, and concrete examples**: over a
   nonempty directed preorder, `PrimeSpectrum L` is nonempty if and only if every stage
   `PrimeSpectrum (A i)` is nonempty (`nonempty_iff_forall_nonempty_of_cocone`,
   `directLimit_nonempty_iff`), and every quasi-compact open subset
   (`exists_isOpen_isCompact_preimage_of_cocone`, `exists_isOpen_isCompact_preimage_directLimit`),
   clopen subset (`exists_isClopen_preimage_of_cocone`, `exists_isClopen_preimage_directLimit`),
   and constructible subset (`exists_isConstructible_preimage_of_cocone`,
   `exists_isConstructible_preimage_directLimit`) descends to a single stage `PrimeSpectrum (A i)`.
   Two concrete examples contrast the constant directed system `ℕ → ℤ × ℤ` (possessing a nontrivial
   proper clopen descending to stage `0`) with the `Bool`-indexed system collapsing `ℤ` to `PUnit`
   at `true` (whose colimit prime spectrum is empty despite a nontrivial initial stage).

## Main declarations

* `PrimeSpectrum.compatibleLocus`, `PrimeSpectrum.compatibleLocus_def`,
  `PrimeSpectrum.mem_compatibleLocus_iff`: the subspace of transition-compatible prime families in
  `∀ i, PrimeSpectrum (A i)`.
* `PrimeSpectrum.isProConstructible_compatibleLocus`,
  `PrimeSpectrum.instSpectralSpaceCompatibleLocus`: pro-constructibility and `SpectralSpace`
  instance on `compatibleLocus t` over an arbitrary preorder `ι` and `CommSemiring (A i)`.
* `PrimeSpectrum.piComap`, `PrimeSpectrum.piComap_def`, `PrimeSpectrum.piComap_apply`,
  `PrimeSpectrum.continuous_piComap`, `PrimeSpectrum.monotone_piComap`,
  `PrimeSpectrum.comap_comap_of_comp_eq`, `PrimeSpectrum.piComap_mem_compatibleLocus`: diagonal
  pullback map into the stagewise product of prime spectra and compatibility with transitions.
* `PrimeSpectrum.piComap_le_piComap_iff`, `PrimeSpectrum.isEmbedding_piComap`: order-embedding and
  topological-embedding properties of `piComap φ` under joint surjectivity.
* `PrimeSpectrum.ofCompatible`, `PrimeSpectrum.ofCompatible_def`,
  `PrimeSpectrum.mem_asIdeal_ofCompatible_iff`, `PrimeSpectrum.asIdeal_ofCompatible_eq_iSup_map`,
  `PrimeSpectrum.comap_ofCompatible`, `PrimeSpectrum.piComap_ofCompatible`,
  `PrimeSpectrum.range_piComap`: explicit glued prime ideal on a colimit cocone and exact range
  identification `Set.range (piComap φ) = compatibleLocus t`.
* `PrimeSpectrum.coconeOrderIso`, `PrimeSpectrum.coconeHomeomorph`,
  `PrimeSpectrum.directLimitOfCompatible`, `PrimeSpectrum.directLimitOrderIso`,
  `PrimeSpectrum.directLimitHomeomorph`: canonical order
  isomorphisms and homeomorphisms `PrimeSpectrum L ≃o compatibleLocus t` and
  `PrimeSpectrum L ≃ₜ compatibleLocus t`, specialized to `Ring.DirectLimit G f`.
* `PrimeSpectrum.nonempty_iff_forall_nonempty_of_cocone`,
  `PrimeSpectrum.directLimit_nonempty_iff`,
  `PrimeSpectrum.exists_isOpen_isCompact_preimage_of_cocone`,
  `PrimeSpectrum.exists_isOpen_isCompact_preimage_directLimit`,
  `PrimeSpectrum.exists_isClopen_preimage_of_cocone`,
  `PrimeSpectrum.exists_isClopen_preimage_directLimit`,
  `PrimeSpectrum.exists_isConstructible_preimage_of_cocone`,
  `PrimeSpectrum.exists_isConstructible_preimage_directLimit`: stagewise nonemptiness equivalence
  and finite-stage descent of quasi-compact opens, clopens, and constructible sets.
* `PrimeSpectrum.constIntProdClopenSet`, `PrimeSpectrum.exists_nontrivial_clopen_constIntProd`,
  `PrimeSpectrum.boolCollapseCarrier`, `PrimeSpectrum.boolCollapseMap`,
  `PrimeSpectrum.isEmpty_directLimit_boolCollapse`: clopen-descent example on `ℕ → ℤ × ℤ` and
  empty-colimit example on `Bool`.
-/

public section

open Topology TopologicalSpace

namespace PrimeSpectrum

/-! ### Diagonal pullback and the compatible spectral locus -/

section PiComap

variable {ι : Type*} {A : ι → Type*} [∀ i, CommSemiring (A i)]
  {L : Type*} [CommSemiring L]

/-- The diagonal pullback map `PrimeSpectrum L → ∀ i, PrimeSpectrum (A i)` sending a prime ideal
`p` of `L` to its family of contractions `i ↦ comap (φ i) p` along homomorphisms `φ i : A i →+* L`.
-/
def piComap (φ : ∀ i, A i →+* L) (p : PrimeSpectrum L) : ∀ i, PrimeSpectrum (A i) :=
  fun i ↦ comap (φ i) p

/-- Definitional expansion of `PrimeSpectrum.piComap`. -/
theorem piComap_def (φ : ∀ i, A i →+* L) (p : PrimeSpectrum L) :
    piComap φ p = fun i ↦ comap (φ i) p := by
  rfl

/-- Evaluating the diagonal pullback `piComap φ p` at stage `i` yields `comap (φ i) p`. -/
@[simp, grind =]
theorem piComap_apply (φ : ∀ i, A i →+* L) (p : PrimeSpectrum L) (i : ι) :
    piComap φ p i = comap (φ i) p := by
  rfl

/-- The diagonal pullback `piComap φ` is continuous for the product of the Zariski topologies. -/
@[fun_prop]
theorem continuous_piComap (φ : ∀ i, A i →+* L) : Continuous (piComap φ) :=
  continuous_pi fun i ↦ continuous_comap (φ i)

/-- The diagonal pullback `piComap φ` is monotone with respect to prime-ideal inclusion and the
coordinatewise product order. -/
theorem monotone_piComap (φ : ∀ i, A i →+* L) : Monotone (piComap φ) :=
  fun p q (h : p ≤ q) i ↦ show comap (φ i) p ≤ comap (φ i) q from Ideal.comap_mono h

/-- When the homomorphisms `φ i : A i →+* L` jointly cover `L`, the diagonal pullback `piComap φ`
reflects and preserves the prime-inclusion order (`piComap φ p ≤ piComap φ q ↔ p ≤ q`). -/
theorem piComap_le_piComap_iff {φ : ∀ i, A i →+* L} (hcover : ∀ x : L, ∃ i a, φ i a = x)
    {p q : PrimeSpectrum L} :
    piComap φ p ≤ piComap φ q ↔ p ≤ q := by
  refine ⟨fun h x hxp ↦ ?_, fun h ↦ monotone_piComap φ h⟩
  obtain ⟨i, a, rfl⟩ := hcover x
  exact h i hxp

/-- When every element of `L` lifts to some stage `A i` along `φ i`, the diagonal pullback
`piComap φ : PrimeSpectrum L → ∀ i, PrimeSpectrum (A i)` is a topological embedding. -/
theorem isEmbedding_piComap {φ : ∀ i, A i →+* L} (hcover : ∀ x : L, ∃ i a, φ i a = x) :
    IsEmbedding (piComap φ) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (continuous_piComap φ)) ?_⟩,
    fun p q h ↦ ?_⟩
  · rw [isTopologicalBasis_basic_opens.eq_generateFrom]
    refine le_generateFrom fun U ⟨x, hU⟩ ↦ ?_
    obtain ⟨i, a, rfl⟩ := hcover x
    refine isOpen_induced_iff.mpr ⟨(fun w : ∀ i, PrimeSpectrum (A i) ↦ w i) ⁻¹' basicOpen a,
      isOpen_basicOpen.preimage (continuous_apply i), ?_⟩
    rw [← hU]
    rfl
  · exact le_antisymm ((piComap_le_piComap_iff hcover).mp h.le)
      ((piComap_le_piComap_iff hcover).mp h.ge)

end PiComap

section CompatibleLocus

variable {ι : Type*} [Preorder ι] {A : ι → Type*} [∀ i, CommSemiring (A i)]

/-- The **compatible spectral locus** of a family of transition homomorphisms
`t i j h : A i →+* A j` (`i ≤ j`) over a preorder `ι`, consisting of all tuples
`w : ∀ i, PrimeSpectrum (A i)` satisfying `comap (t i j h) (w j) = w i` whenever `i ≤ j`. -/
def compatibleLocus (t : ∀ i j, i ≤ j → A i →+* A j) : Set (∀ i, PrimeSpectrum (A i)) :=
  {w | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i}

/-- Definitional expansion of `PrimeSpectrum.compatibleLocus`. -/
theorem compatibleLocus_def (t : ∀ i j, i ≤ j → A i →+* A j) :
    compatibleLocus t = {w | ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i} := by
  rfl

/-- Membership characterization of `PrimeSpectrum.compatibleLocus`: a tuple `w` belongs to
`compatibleLocus t` if and only if `comap (t i j h) (w j) = w i` for all `i ≤ j`. -/
theorem mem_compatibleLocus_iff {t : ∀ i j, i ≤ j → A i →+* A j}
    {w : ∀ i, PrimeSpectrum (A i)} :
    w ∈ compatibleLocus t ↔ ∀ i j (h : i ≤ j), comap (t i j h) (w j) = w i := by
  rfl

/-- Pulling back a prime ideal of `L` along `φ j` and then along `t i j h` agrees with pulling back
along `φ i` whenever `φ j ∘ t i j h = φ i` pointwise. -/
theorem comap_comap_of_comp_eq {t : ∀ i j, i ≤ j → A i →+* A j}
    {L : Type*} [CommSemiring L] {φ : ∀ i, A i →+* L}
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    {i j : ι} (h : i ≤ j) (p : PrimeSpectrum L) :
    comap (t i j h) (comap (φ j) p) = comap (φ i) p := by
  rw [← comap_comp_apply]
  exact congrArg (comap · p) (RingHom.ext (hφt i j h))

/-- For any compatible cocone `φ i : A i →+* L` satisfying `φ j (t i j h a) = φ i a`, the diagonal
pullback `piComap φ p` of every prime `p : PrimeSpectrum L` belongs to `compatibleLocus t`. -/
theorem piComap_mem_compatibleLocus {t : ∀ i j, i ≤ j → A i →+* A j}
    {L : Type*} [CommSemiring L] {φ : ∀ i, A i →+* L}
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a) (p : PrimeSpectrum L) :
    piComap φ p ∈ compatibleLocus t :=
  fun _ _ h ↦ comap_comap_of_comp_eq hφt h p

/-- For any preorder `ι` and family of commutative semirings `A i` with transition homomorphisms
`t i j h : A i →+* A j`, the compatible locus `compatibleLocus t` is pro-constructible in the
product space `∀ i, PrimeSpectrum (A i)`. -/
theorem isProConstructible_compatibleLocus (t : ∀ i j, i ≤ j → A i →+* A j) :
    TauCeti.IsProConstructible (compatibleLocus t) := by
  have heq : compatibleLocus t =
      ⋂ i, ⋂ j, ⋂ h : i ≤ j,
        {w : ∀ k, PrimeSpectrum (A k) | comap (t i j h) (w j) = w i} := by
    ext w
    simp only [mem_compatibleLocus_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine TauCeti.IsProConstructible.iInter fun i ↦
    TauCeti.IsProConstructible.iInter fun j ↦
      TauCeti.IsProConstructible.iInter fun h ↦ ?_
  have hi : IsSpectralMap (fun w : ∀ k, PrimeSpectrum (A k) ↦ w i) :=
    TauCeti.isSpectralMap_eval i fun _ _ ↦ isCompact_univ
  have hj : IsSpectralMap (fun w : ∀ k, PrimeSpectrum (A k) ↦ w j) :=
    TauCeti.isSpectralMap_eval j fun _ _ ↦ isCompact_univ
  exact ((isSpectralMap_comap (t i j h)).comp hj).isProConstructible_eq hi

/-- The compatible spectral locus `compatibleLocus t` of any family of transition homomorphisms of
commutative semirings over a preorder is a spectral space under the subspace topology inherited from
`∀ i, PrimeSpectrum (A i)`. -/
instance instSpectralSpaceCompatibleLocus (t : ∀ i j, i ≤ j → A i →+* A j) :
    SpectralSpace (compatibleLocus t) :=
  (isProConstructible_compatibleLocus t).spectralSpace

end CompatibleLocus

/-! ### Gluing compatible prime families and the inverse-limit equivalences -/

section Cocone

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {A : ι → Type*} [∀ i, CommSemiring (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A fun i j h ↦ t i j h]
  {L : Type*} [CommSemiring L] {φ : ∀ i, A i →+* L}

private def ofCompatibleIdeal
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (w : compatibleLocus t) : Ideal L where
  carrier := {x : L | ∃ i, ∃ a ∈ (w.1 i).asIdeal, φ i a = x}
  zero_mem' := by
    obtain ⟨i₀, -⟩ := hcover 0
    exact ⟨i₀, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨i, a, ha, rfl⟩ ⟨j, b, hb, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    have hak : t i k hik a ∈ (w.1 k).asIdeal := by
      have hw := w.2 i k hik
      rwa [← hw] at ha
    have hbk : t j k hjk b ∈ (w.1 k).asIdeal := by
      have hw := w.2 j k hjk
      rwa [← hw] at hb
    refine ⟨k, t i k hik a + t j k hjk b, add_mem hak hbk, ?_⟩
    rw [map_add, hφt, hφt]
  smul_mem' := by
    rintro c _ ⟨i, a, ha, rfl⟩
    obtain ⟨j, r, rfl⟩ := hcover c
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    have hak : t i k hik a ∈ (w.1 k).asIdeal := by
      have hw := w.2 i k hik
      rwa [← hw] at ha
    refine ⟨k, t j k hjk r * t i k hik a, Ideal.mul_mem_left _ _ hak, ?_⟩
    rw [smul_eq_mul, map_mul, hφt, hφt]

private lemma comap_ofCompatibleIdeal
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) (i : ι) :
    (ofCompatibleIdeal hφt hcover w).comap (φ i) = (w.1 i).asIdeal := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ⟨i, a, ha, rfl⟩⟩
  obtain ⟨j, b, hb, hba⟩ := ha
  obtain ⟨m, him, hjm⟩ := directed_of (· ≤ ·) i j
  have hm : φ m (t i m him a) = φ m (t j m hjm b) := by
    rw [hφt, hφt, hba.symm]
  obtain ⟨k, hmk, hk⟩ := hker m _ _ hm
  have hbk : t j k (hjm.trans hmk) b ∈ (w.1 k).asIdeal := by
    have hw := w.2 j k (hjm.trans hmk)
    rwa [← hw] at hb
  have hak : t i k (him.trans hmk) a = t j k (hjm.trans hmk) b := by
    simpa only [DirectedSystem.map_map (f := fun i j h ↦ t i j h)] using hk
  have hw := w.2 i k (him.trans hmk)
  rw [← hw, comap_asIdeal, Ideal.mem_comap, hak]
  exact hbk

private lemma isPrime_ofCompatibleIdeal
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    (ofCompatibleIdeal hφt hcover w).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨i₀, -⟩ := hcover 0
    have h1 : (1 : A i₀) ∈ (ofCompatibleIdeal hφt hcover w).comap (φ i₀) := by
      rw [Ideal.mem_comap, map_one, htop]
      exact Submodule.mem_top
    rw [comap_ofCompatibleIdeal hφt hcover hker w i₀] at h1
    exact (w.1 i₀).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · obtain ⟨i, a, rfl⟩ := hcover x
    obtain ⟨j, b, rfl⟩ := hcover y
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    have hmul : t i k hik a * t j k hjk b ∈ (w.1 k).asIdeal := by
      rw [← comap_ofCompatibleIdeal hφt hcover hker w k, Ideal.mem_comap, map_mul, hφt, hφt]
      exact hxy
    rcases (w.1 k).isPrime.mem_or_mem hmul with hak | hbk
    · left
      rw [← hφt i k hik a]
      exact ⟨k, t i k hik a, hak, rfl⟩
    · right
      rw [← hφt j k hjk b]
      exact ⟨k, t j k hjk b, hbk, rfl⟩

/-- The prime ideal of a directed colimit cocone `L` glued from a compatible family
`w : compatibleLocus t` of stagewise prime ideals, with underlying carrier
`{x : L | ∃ i, ∃ a ∈ (w.1 i).asIdeal, φ i a = x}`. -/
def ofCompatible
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) : PrimeSpectrum L where
  asIdeal := ofCompatibleIdeal hφt hcover w
  isPrime := isPrime_ofCompatibleIdeal hφt hcover hker w

/-- Explicit description of the underlying carrier set of `ofCompatible`. -/
theorem ofCompatible_def
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    ((ofCompatible hφt hcover hker w).asIdeal : Set L) =
      {x : L | ∃ i, ∃ a ∈ (w.1 i).asIdeal, φ i a = x} := by
  rfl

/-- Membership characterization for the glued prime ideal `ofCompatible hφt hcover hker w`. -/
theorem mem_asIdeal_ofCompatible_iff
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) {x : L} :
    x ∈ (ofCompatible hφt hcover hker w).asIdeal ↔
      ∃ i, ∃ a ∈ (w.1 i).asIdeal, φ i a = x := by
  rfl

/-- The underlying ideal of `ofCompatible hφt hcover hker w` coincides with the supremum
`⨆ i, ((w.1 i).asIdeal).map (φ i)` of the pushed-forward stagewise prime ideals. -/
theorem asIdeal_ofCompatible_eq_iSup_map
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    (ofCompatible hφt hcover hker w).asIdeal = ⨆ i, ((w.1 i).asIdeal).map (φ i) := by
  refine le_antisymm ?_
    (iSup_le fun i ↦ Ideal.map_le_iff_le_comap.mpr fun a ha ↦
      (mem_asIdeal_ofCompatible_iff hφt hcover hker w).mpr ⟨i, a, ha, rfl⟩)
  intro x hx
  obtain ⟨i, a, ha, rfl⟩ := (mem_asIdeal_ofCompatible_iff hφt hcover hker w).mp hx
  exact Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ ha)

/-- Pulling back the glued prime `ofCompatible hφt hcover hker w` along `φ i` recovers the `i`-th
component `w.1 i`. -/
@[simp]
theorem comap_ofCompatible
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) (i : ι) :
    comap (φ i) (ofCompatible hφt hcover hker w) = w.1 i :=
  PrimeSpectrum.ext (comap_ofCompatibleIdeal hφt hcover hker w i)

/-- Applying the diagonal pullback `piComap φ` to `ofCompatible hφt hcover hker w` recovers the
underlying tuple `w.1`. -/
@[simp, grind =]
theorem piComap_ofCompatible
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    piComap φ (ofCompatible hφt hcover hker w) = w.1 :=
  funext fun i ↦ comap_ofCompatible hφt hcover hker w i

/-- For a directed colimit cocone `(L, φ)` of commutative semirings, the image of the diagonal
pullback `piComap φ` is precisely `compatibleLocus t`. -/
theorem range_piComap
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b) :
    Set.range (piComap φ) = compatibleLocus t := by
  refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact piComap_mem_compatibleLocus hφt p
  · exact ⟨ofCompatible hφt hcover hker ⟨w, hw⟩,
      piComap_ofCompatible hφt hcover hker ⟨w, hw⟩⟩

/-- Canonical order isomorphism `PrimeSpectrum L ≃o compatibleLocus t` between the prime spectrum
of a directed colimit cocone `L` and the compatible spectral locus of its stages, ordered by prime
inclusion and coordinatewise prime inclusion respectively. -/
def coconeOrderIso
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b) :
    PrimeSpectrum L ≃o compatibleLocus t where
  toFun p := ⟨piComap φ p, piComap_mem_compatibleLocus hφt p⟩
  invFun w := ofCompatible hφt hcover hker w
  left_inv p := (isEmbedding_piComap hcover).injective <|
    piComap_ofCompatible hφt hcover hker ⟨piComap φ p, piComap_mem_compatibleLocus hφt p⟩
  right_inv w := Subtype.ext <| piComap_ofCompatible hφt hcover hker w
  map_rel_iff' := piComap_le_piComap_iff hcover

/-- Evaluating `coconeOrderIso hφt hcover hker p` at stage `i` yields `comap (φ i) p`. -/
@[simp, grind =]
theorem coconeOrderIso_apply_coe
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (p : PrimeSpectrum L) (i : ι) :
    (coconeOrderIso hφt hcover hker p : ∀ i, PrimeSpectrum (A i)) i = comap (φ i) p := by
  rfl

/-- The inverse of `coconeOrderIso hφt hcover hker` sends a compatible tuple `w` to the glued prime
`ofCompatible hφt hcover hker w`. -/
@[simp, grind =]
theorem coconeOrderIso_symm_apply
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    (coconeOrderIso hφt hcover hker).symm w = ofCompatible hφt hcover hker w := by
  rfl

/-- Pulling back `(coconeOrderIso hφt hcover hker).symm w` along `φ i` recovers `w.1 i`. -/
theorem comap_coconeOrderIso_symm_apply
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) (i : ι) :
    comap (φ i) ((coconeOrderIso hφt hcover hker).symm w) = w.1 i :=
  comap_ofCompatible hφt hcover hker w i

/-- Canonical homeomorphism `PrimeSpectrum L ≃ₜ compatibleLocus t` between the Zariski prime
spectrum of a directed colimit cocone `L` and the subspace of compatible stagewise primes in
`∀ i, PrimeSpectrum (A i)`, with explicit inverse `ofCompatible`. -/
def coconeHomeomorph
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b) :
    PrimeSpectrum L ≃ₜ compatibleLocus t where
  toEquiv := (coconeOrderIso hφt hcover hker).toEquiv
  continuous_toFun := (continuous_piComap φ).subtype_mk _
  continuous_invFun := by
    refine ((isEmbedding_piComap hcover).isInducing.continuous_iff).mpr ?_
    have hcomp : piComap φ ∘ (ofCompatible hφt hcover hker) = Subtype.val :=
      funext fun w ↦ piComap_ofCompatible hφt hcover hker w
    change Continuous (piComap φ ∘ ofCompatible hφt hcover hker)
    rw [hcomp]
    exact continuous_subtype_val

/-- Evaluating `coconeHomeomorph hφt hcover hker p` at stage `i` yields `comap (φ i) p`. -/
@[simp, grind =]
theorem coconeHomeomorph_apply_coe
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (p : PrimeSpectrum L) (i : ι) :
    (coconeHomeomorph hφt hcover hker p : ∀ i, PrimeSpectrum (A i)) i = comap (φ i) p := by
  rfl

/-- The inverse of `coconeHomeomorph hφt hcover hker` sends a compatible tuple `w` to
`ofCompatible hφt hcover hker w`. -/
@[simp, grind =]
theorem coconeHomeomorph_symm_apply
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) :
    (coconeHomeomorph hφt hcover hker).symm w = ofCompatible hφt hcover hker w := by
  rfl

/-- Pulling back `(coconeHomeomorph hφt hcover hker).symm w` along `φ i` recovers `w.1 i`. -/
theorem comap_coconeHomeomorph_symm_apply
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (w : compatibleLocus t) (i : ι) :
    comap (φ i) ((coconeHomeomorph hφt hcover hker).symm w) = w.1 i :=
  comap_ofCompatible hφt hcover hker w i

end Cocone

/-! ### Specialization to `Ring.DirectLimit` -/

section DirectLimitKer

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, CommRing (G i)]
  (f : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G fun i j h ↦ f i j h]

private lemma directLimit_ker_exact (i : ι) (a b : G i)
    (hab : Ring.DirectLimit.of G (fun i j h ↦ f i j h) i a =
      Ring.DirectLimit.of G (fun i j h ↦ f i j h) i b) :
    ∃ j, ∃ hij : i ≤ j, f i j hij a = f i j hij b := by
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact (G := G) (f' := f) (i := i) (x := a - b)
    (by rw [map_sub, hab, sub_self])
  exact ⟨j, hij, sub_eq_zero.mp (by rwa [map_sub] at hj)⟩

end DirectLimitKer

section DirectLimit

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, CommRing (G i)]
  (f : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G fun i j h ↦ f i j h]

/-- The prime ideal of `Ring.DirectLimit G f` glued from a compatible family `w : compatibleLocus f`
of stagewise prime ideals. -/
noncomputable def directLimitOfCompatible (w : compatibleLocus f) :
    PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h) :=
  ofCompatible (t := f) (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of
    (directLimit_ker_exact G f) w

/-- Explicit carrier description of `PrimeSpectrum.directLimitOfCompatible`. -/
theorem directLimitOfCompatible_def (w : compatibleLocus f) :
    ((directLimitOfCompatible G f w).asIdeal : Set (Ring.DirectLimit G fun i j h ↦ f i j h)) =
      {x | ∃ i, ∃ a ∈ (w.1 i).asIdeal, Ring.DirectLimit.of G (fun i j h ↦ f i j h) i a = x} := by
  rfl

/-- Membership characterization for the glued prime ideal `directLimitOfCompatible G f w`. -/
theorem mem_asIdeal_directLimitOfCompatible_iff (w : compatibleLocus f)
    {x : Ring.DirectLimit G fun i j h ↦ f i j h} :
    x ∈ (directLimitOfCompatible G f w).asIdeal ↔
      ∃ i, ∃ a ∈ (w.1 i).asIdeal, Ring.DirectLimit.of G (fun i j h ↦ f i j h) i a = x := by
  rfl

/-- The underlying ideal of `directLimitOfCompatible G f w` equals the supremum of the
pushed-forward stagewise prime ideals. -/
theorem asIdeal_directLimitOfCompatible_eq_iSup_map (w : compatibleLocus f) :
    (directLimitOfCompatible G f w).asIdeal =
      ⨆ i, ((w.1 i).asIdeal).map (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) :=
  asIdeal_ofCompatible_eq_iSup_map _ _ _ w

/-- Pulling back `directLimitOfCompatible G f w` to stage `i` recovers `w.1 i`. -/
@[simp]
theorem comap_directLimitOfCompatible (w : compatibleLocus f) (i : ι) :
    comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) (directLimitOfCompatible G f w) =
      w.1 i :=
  comap_ofCompatible _ _ _ w i

/-- Canonical order isomorphism identifying `PrimeSpectrum (Ring.DirectLimit G f)` with the
compatible spectral locus `compatibleLocus f` of a directed system of commutative rings over a
nonempty directed preorder. -/
noncomputable def directLimitOrderIso :
    PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h) ≃o compatibleLocus f :=
  coconeOrderIso (t := f) (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of
    (directLimit_ker_exact G f)

/-- Evaluating `directLimitOrderIso G f p` at stage `i` yields the pullback of `p` along
`Ring.DirectLimit.of G f i`. -/
@[simp, grind =]
theorem directLimitOrderIso_apply_coe
    (p : PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h)) (i : ι) :
    (directLimitOrderIso G f p : ∀ i, PrimeSpectrum (G i)) i =
      comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) p := by
  rfl

/-- The inverse of `directLimitOrderIso G f` sends a compatible tuple `w` to
`directLimitOfCompatible G f w`. -/
@[simp, grind =]
theorem directLimitOrderIso_symm_apply (w : compatibleLocus f) :
    (directLimitOrderIso G f).symm w = directLimitOfCompatible G f w := by
  rfl

/-- Pulling back `(directLimitOrderIso G f).symm w` to stage `i` recovers `w.1 i`. -/
theorem comap_directLimitOrderIso_symm_apply (w : compatibleLocus f) (i : ι) :
    comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
      ((directLimitOrderIso G f).symm w) = w.1 i :=
  comap_coconeOrderIso_symm_apply _ _ _ w i

/-- Canonical homeomorphism identifying `PrimeSpectrum (Ring.DirectLimit G f)` with the compatible
spectral locus `compatibleLocus f` of a directed system of commutative rings over a nonempty
directed preorder. -/
noncomputable def directLimitHomeomorph :
    PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h) ≃ₜ compatibleLocus f :=
  coconeHomeomorph (t := f) (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of
    (directLimit_ker_exact G f)

/-- Evaluating `directLimitHomeomorph G f p` at stage `i` yields the pullback of `p` along
`Ring.DirectLimit.of G f i`. -/
@[simp, grind =]
theorem directLimitHomeomorph_apply_coe
    (p : PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h)) (i : ι) :
    (directLimitHomeomorph G f p : ∀ i, PrimeSpectrum (G i)) i =
      comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) p := by
  rfl

/-- The inverse of `directLimitHomeomorph G f` sends a compatible tuple `w` to
`directLimitOfCompatible G f w`. -/
@[simp, grind =]
theorem directLimitHomeomorph_symm_apply (w : compatibleLocus f) :
    (directLimitHomeomorph G f).symm w = directLimitOfCompatible G f w := by
  rfl

/-- Pulling back `(directLimitHomeomorph G f).symm w` to stage `i` recovers `w.1 i`. -/
theorem comap_directLimitHomeomorph_symm_apply (w : compatibleLocus f) (i : ι) :
    comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
      ((directLimitHomeomorph G f).symm w) = w.1 i :=
  comap_coconeHomeomorph_symm_apply _ _ _ w i

/-- The underlying equivalence of `directLimitHomeomorph G f` coincides with that of
`directLimitOrderIso G f`. -/
@[simp, grind =]
theorem directLimitHomeomorph_toEquiv :
    (directLimitHomeomorph G f).toEquiv = (directLimitOrderIso G f).toEquiv := by
  rfl

end DirectLimit

/-! ### Nonemptiness permanence and stage descent -/

section CoconeNonemptyAndClopen

variable {ι : Type*} [Preorder ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} {L : Type*} [CommRing L] {φ : ∀ i, A i →+* L}

/-- Over a nonempty preorder `ι`, the prime spectrum `PrimeSpectrum L` of a cocone with stagewise
kernel detection is nonempty if and only if `PrimeSpectrum (A i)` is nonempty at every stage `i`.
-/
theorem nonempty_iff_forall_nonempty_of_cocone [Nonempty ι]
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b) :
    Nonempty (PrimeSpectrum L) ↔ ∀ i, Nonempty (PrimeSpectrum (A i)) := by
  refine ⟨fun ⟨p⟩ i ↦ ⟨comap (φ i) p⟩, fun hA ↦ ?_⟩
  rw [nonempty_iff_nontrivial]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have hφ01 : φ i₀ 0 = φ i₀ 1 := by rw [map_zero, map_one, h01]
  obtain ⟨j, _, hj⟩ := hker i₀ 0 1 hφ01
  rw [map_zero, map_one] at hj
  have : Nontrivial (A j) := nonempty_iff_nontrivial.mp (hA j)
  exact zero_ne_one hj

/-- Every clopen subset of `PrimeSpectrum L` descends to a clopen subset at a single stage
`PrimeSpectrum (A i)` by lifting its defining idempotent and waiting for `a * a = a` to hold in
`A i`. -/
theorem exists_isClopen_preimage_of_cocone
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    {C : Set (PrimeSpectrum L)} (hC : IsClopen C) :
    ∃ (i : ι) (D : Set (PrimeSpectrum (A i))),
      IsClopen D ∧ C = comap (φ i) ⁻¹' D := by
  obtain ⟨e, he, rfl⟩ := isClopen_iff.mp hC
  obtain ⟨i₀, a, rfl⟩ := hcover e
  have ha : φ i₀ (a * a) = φ i₀ a := by
    rw [map_mul]
    exact he
  obtain ⟨i, hi₀i, hi⟩ := hker i₀ (a * a) a ha
  have hidem : IsIdempotentElem (t i₀ i hi₀i a) := by
    rw [IsIdempotentElem, ← map_mul, hi]
  refine ⟨i, basicOpen (t i₀ i hi₀i a), isClopen_iff.mpr ⟨_, hidem, rfl⟩, ?_⟩
  ext p
  simp only [SetLike.mem_coe, mem_basicOpen, Set.mem_preimage, comap_asIdeal, Ideal.mem_comap,
    hφt]

end CoconeNonemptyAndClopen

section CoconeCompactAndConstructible

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {A : ι → Type*} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j}
  {L : Type*} [CommRing L] {φ : ∀ i, A i →+* L}

/-- Every quasi-compact open subset `U ⊆ PrimeSpectrum L` of a directed colimit cocone descends to a
quasi-compact open subset `V ⊆ PrimeSpectrum (A i)` at some stage `i`. -/
theorem exists_isOpen_isCompact_preimage_of_cocone
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    {U : Set (PrimeSpectrum L)} (hUo : IsOpen U) (hUc : IsCompact U) :
    ∃ (i : ι) (V : Set (PrimeSpectrum (A i))),
      IsOpen V ∧ IsCompact V ∧ U = comap (φ i) ⁻¹' V := by
  classical
  obtain ⟨F, hF⟩ := isCompact_isOpen_iff.mp ⟨hUc, hUo⟩
  obtain ⟨i, g, hg⟩ := TauCeti.DirectLimit.exists_lift hφt hcover F
  let V : Set (PrimeSpectrum (A i)) := ⋃ x ∈ F, (basicOpen (g x) : Set (PrimeSpectrum (A i)))
  have hVo : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_basicOpen
  have hVc : IsCompact V := F.isCompact_biUnion fun x _ ↦ isCompact_basicOpen (g x)
  refine ⟨i, V, hVo, hVc, ?_⟩
  rw [← hF, Set.preimage_iUnion₂]
  ext p
  simp only [Set.mem_compl_iff, mem_zeroLocus, Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe,
    mem_basicOpen, comap_asIdeal, Ideal.mem_comap]
  refine ⟨fun hp ↦ ?_, fun ⟨x, hxF, hgx⟩ hsub ↦ hgx ?_⟩
  · by_contra! hall
    exact hp fun x hxF ↦ by
      rw [← hg x hxF]
      exact hall x hxF
  · rw [hg x hxF]
    exact hsub hxF

/-- Every constructible subset `E ⊆ PrimeSpectrum L` of a directed colimit cocone descends to a
constructible subset `F ⊆ PrimeSpectrum (A i)` at some stage `i`. -/
theorem exists_isConstructible_preimage_of_cocone
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a)
    (hcover : ∀ x : L, ∃ i a, φ i a = x)
    {E : Set (PrimeSpectrum L)} (hE : IsConstructible E) :
    ∃ (i : ι) (F : Set (PrimeSpectrum (A i))),
      IsConstructible F ∧ E = comap (φ i) ⁻¹' F := by
  induction hE using IsConstructible.empty_union_induction with
  | open_retrocompact U hUo hUr =>
    obtain ⟨i, V, hVo, hVc, rfl⟩ :=
      exists_isOpen_isCompact_preimage_of_cocone hφt hcover hUo hUr.isCompact
    exact ⟨i, V, hVc.isConstructible hVo, rfl⟩
  | union _ _ _ _ ih ih' =>
    obtain ⟨i, F₁, hF₁, rfl⟩ := ih
    obtain ⟨j, F₂, hF₂, rfl⟩ := ih'
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    refine ⟨k, comap (t i k hik) ⁻¹' F₁ ∪ comap (t j k hjk) ⁻¹' F₂,
      (isConstructible_preimage_comap (t i k hik) hF₁).union
        (isConstructible_preimage_comap (t j k hjk) hF₂), ?_⟩
    ext p
    simp only [Set.mem_union, Set.mem_preimage, ← comap_comp_apply]
    have h₁ : (φ k).comp (t i k hik) = φ i := RingHom.ext (hφt i k hik)
    have h₂ : (φ k).comp (t j k hjk) = φ j := RingHom.ext (hφt j k hjk)
    rw [h₁, h₂]
  | compl _ _ ih =>
    obtain ⟨i, F, hF, rfl⟩ := ih
    exact ⟨i, Fᶜ, hF.compl, Set.preimage_compl.symm⟩

end CoconeCompactAndConstructible

section DirectLimitDescentCover

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, CommRing (G i)]
  (f : ∀ i j, i ≤ j → G i →+* G j)

/-- Every quasi-compact open subset of `PrimeSpectrum (Ring.DirectLimit G f)` is the preimage along
`comap (Ring.DirectLimit.of G f i)` of a quasi-compact open subset of `PrimeSpectrum (G i)` at some
stage `i`. -/
theorem exists_isOpen_isCompact_preimage_directLimit
    {U : Set (PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h))}
    (hUo : IsOpen U) (hUc : IsCompact U) :
    ∃ (i : ι) (V : Set (PrimeSpectrum (G i))),
      IsOpen V ∧ IsCompact V ∧
        U = comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) ⁻¹' V :=
  exists_isOpen_isCompact_preimage_of_cocone (t := f)
    (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of hUo hUc

/-- Every constructible subset of `PrimeSpectrum (Ring.DirectLimit G f)` is the preimage along
`comap (Ring.DirectLimit.of G f i)` of a constructible subset of `PrimeSpectrum (G i)` at some
stage `i`. -/
theorem exists_isConstructible_preimage_directLimit
    {E : Set (PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h))}
    (hE : IsConstructible E) :
    ∃ (i : ι) (F : Set (PrimeSpectrum (G i))),
      IsConstructible F ∧ E = comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) ⁻¹' F :=
  exists_isConstructible_preimage_of_cocone (t := f)
    (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of hE

end DirectLimitDescentCover

section DirectLimitDescentExact

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, CommRing (G i)]
  (f : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G fun i j h ↦ f i j h]

/-- Over a nonempty directed preorder, `PrimeSpectrum (Ring.DirectLimit G f)` is nonempty if and
only if `PrimeSpectrum (G i)` is nonempty for every stage `i`. -/
theorem directLimit_nonempty_iff :
    Nonempty (PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h)) ↔
      ∀ i, Nonempty (PrimeSpectrum (G i)) :=
  nonempty_iff_forall_nonempty_of_cocone (t := f)
    (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (directLimit_ker_exact G f)

/-- Every clopen subset of `PrimeSpectrum (Ring.DirectLimit G f)` is the preimage along
`comap (Ring.DirectLimit.of G f i)` of a clopen subset of `PrimeSpectrum (G i)` at some stage `i`.
-/
theorem exists_isClopen_preimage_directLimit
    {C : Set (PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h))} (hC : IsClopen C) :
    ∃ (i : ι) (D : Set (PrimeSpectrum (G i))),
      IsClopen D ∧ C = comap (Ring.DirectLimit.of G (fun i j h ↦ f i j h) i) ⁻¹' D :=
  exists_isClopen_preimage_of_cocone (t := f)
    (φ := fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) i)
    (fun _ _ h a ↦ Ring.DirectLimit.of_f h a)
    Ring.DirectLimit.exists_of
    (directLimit_ker_exact G f) hC

end DirectLimitDescentExact

/-! ### Concrete examples -/

section Witnesses

/-- On the constant directed system `ℕ → ℤ × ℤ` with identity transition homomorphisms, the basic
open associated to the image of the idempotent `(1, 0) : ℤ × ℤ` at stage `0`. -/
noncomputable def constIntProdClopenSet :
    Set (PrimeSpectrum
      (Ring.DirectLimit (fun _ : ℕ ↦ ℤ × ℤ) fun _ _ _ ↦ ⇑(RingHom.id (ℤ × ℤ)))) :=
  basicOpen
    (Ring.DirectLimit.of (fun _ : ℕ ↦ ℤ × ℤ) (fun _ _ _ ↦ ⇑(RingHom.id (ℤ × ℤ))) 0 (1, 0))

/-- Definitional expansion of `PrimeSpectrum.constIntProdClopenSet`. -/
theorem constIntProdClopenSet_def :
    constIntProdClopenSet =
      (basicOpen
        (Ring.DirectLimit.of (fun _ : ℕ ↦ ℤ × ℤ) (fun _ _ _ ↦ ⇑(RingHom.id (ℤ × ℤ))) 0 (1, 0)) :
        Set _) := by
  rfl

/-- On the nontrivial directed colimit of the constant system `ℕ → ℤ × ℤ`, `constIntProdClopenSet`
is a nonempty proper clopen subset (hence `≠ ∅` and `≠ Set.univ`) that descends to a clopen subset
of `PrimeSpectrum (ℤ × ℤ)` at some stage `i : ℕ`. -/
theorem exists_nontrivial_clopen_constIntProd :
    Nontrivial (Ring.DirectLimit (fun _ : ℕ ↦ ℤ × ℤ) fun _ _ _ ↦ ⇑(RingHom.id (ℤ × ℤ))) ∧
      IsClopen constIntProdClopenSet ∧
      constIntProdClopenSet.Nonempty ∧
      constIntProdClopenSet ≠ Set.univ ∧
      ∃ (i : ℕ) (D : Set (PrimeSpectrum (ℤ × ℤ))),
        IsClopen D ∧
          constIntProdClopenSet =
            comap (Ring.DirectLimit.of (fun _ : ℕ ↦ ℤ × ℤ)
              (fun _ _ _ ↦ ⇑(RingHom.id (ℤ × ℤ))) i) ⁻¹' D := by
  let G : ℕ → Type := fun _ ↦ ℤ × ℤ
  let f : ∀ i j : ℕ, i ≤ j → G i →+* G j := fun _ _ _ ↦ RingHom.id (ℤ × ℤ)
  have : DirectedSystem G fun i j h ↦ f i j h := ⟨fun ⦃_⦄ _ ↦ rfl, fun ⦃_ _ _⦄ _ _ _ ↦ rfl⟩
  let π : Ring.DirectLimit G (fun i j h ↦ f i j h) →+* ℤ × ℤ :=
    Ring.DirectLimit.lift G (fun i j h ↦ f i j h) (ℤ × ℤ)
      (fun _ ↦ RingHom.id (ℤ × ℤ)) fun _ _ _ _ ↦ rfl
  have hπ0 : π (Ring.DirectLimit.of G (fun i j h ↦ f i j h) 0 (1, 0)) = (1, 0) :=
    Ring.DirectLimit.lift_of _ _ _ _ _
  have hidem0 : IsIdempotentElem ((1, 0) : ℤ × ℤ) := by ext <;> simp
  have hidem : IsIdempotentElem (Ring.DirectLimit.of G (fun i j h ↦ f i j h) 0 (1, 0)) := by
    rw [IsIdempotentElem, ← map_mul, hidem0.eq]
  have hclopen : IsClopen constIntProdClopenSet :=
    isClopen_iff.mpr ⟨_, hidem, rfl⟩
  let p₁ : PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h) :=
    comap π (comap (RingHom.fst ℤ ℤ) ⟨⊥, Ideal.isPrime_bot⟩)
  let p₂ : PrimeSpectrum (Ring.DirectLimit G fun i j h ↦ f i j h) :=
    comap π (comap (RingHom.snd ℤ ℤ) ⟨⊥, Ideal.isPrime_bot⟩)
  have hp₁ : p₁ ∈ constIntProdClopenSet := by
    rw [constIntProdClopenSet_def, SetLike.mem_coe, mem_basicOpen]
    change (RingHom.fst ℤ ℤ) (π (Ring.DirectLimit.of G (fun i j h ↦ f i j h) 0 (1, 0))) ∉
      (⊥ : Ideal ℤ)
    rw [hπ0]
    simp
  have hp₂ : p₂ ∉ constIntProdClopenSet := by
    rw [constIntProdClopenSet_def, SetLike.mem_coe, mem_basicOpen]
    change ¬ (RingHom.snd ℤ ℤ) (π (Ring.DirectLimit.of G (fun i j h ↦ f i j h) 0 (1, 0))) ∉
      (⊥ : Ideal ℤ)
    rw [hπ0]
    simp
  have hnontriv : Nontrivial (Ring.DirectLimit G fun i j h ↦ f i j h) :=
    nonempty_iff_nontrivial.mp ⟨p₁⟩
  exact ⟨hnontriv, hclopen, ⟨p₁, hp₁⟩, fun huniv ↦ hp₂ (huniv ▸ Set.mem_univ p₂),
    exists_isClopen_preimage_directLimit G f hclopen⟩

/-- Two-stage `Bool`-indexed ring family sending `false ↦ ℤ` (nontrivial) and `true ↦ PUnit`
(trivial). -/
@[expose]
def boolCollapseCarrier : Bool → Type
  | false => ℤ
  | true => PUnit

/-- Stagewise `CommRing` structure on `PrimeSpectrum.boolCollapseCarrier`. -/
instance instCommRingBoolCollapseCarrier : ∀ b : Bool, CommRing (boolCollapseCarrier b)
  | false => inferInstanceAs (CommRing ℤ)
  | true => inferInstanceAs (CommRing PUnit)

/-- Transition ring homomorphisms for `boolCollapseCarrier` over `Bool` (`false ≤ true`), collapsing
`ℤ` to `PUnit` at `true`. -/
def boolCollapseMap :
    ∀ b₁ b₂ : Bool, b₁ ≤ b₂ → boolCollapseCarrier b₁ →+* boolCollapseCarrier b₂
  | false, false, _ => RingHom.id ℤ
  | false, true, _ =>
    { toFun := fun _ ↦ PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  | true, false, h => absurd h (by decide)
  | true, true, _ => RingHom.id PUnit

/-- `boolCollapseCarrier` and `boolCollapseMap` form a `DirectedSystem` over `Bool`. -/
instance instDirectedSystemBoolCollapse :
    DirectedSystem boolCollapseCarrier fun b₁ b₂ h ↦ boolCollapseMap b₁ b₂ h where
  map_self := by
    rintro (_ | _) _ <;> rfl
  map_map := by
    rintro (_ | _) (_ | _) (_ | _) hij hjk _
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · rfl
    · exact absurd hij (by decide)
    · rfl
    · rfl

/-- Although the initial stage `boolCollapseCarrier false = ℤ` is nontrivial and has nonempty prime
spectrum, collapsing to `PUnit` at `true` forces
`PrimeSpectrum (Ring.DirectLimit boolCollapseCarrier boolCollapseMap)` and
`compatibleLocus boolCollapseMap` to be empty. -/
theorem isEmpty_directLimit_boolCollapse :
    Nonempty (PrimeSpectrum (boolCollapseCarrier false)) ∧
      IsEmpty (PrimeSpectrum
        (Ring.DirectLimit boolCollapseCarrier fun b₁ b₂ h ↦ boolCollapseMap b₁ b₂ h)) ∧
      compatibleLocus boolCollapseMap = ∅ := by
  have hfalse : Nonempty (PrimeSpectrum (boolCollapseCarrier false)) := by
    change Nonempty (PrimeSpectrum ℤ)
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have htrueEmpty : IsEmpty (PrimeSpectrum (boolCollapseCarrier true)) := by
    change IsEmpty (PrimeSpectrum PUnit)
    infer_instance
  have hnotAll : ¬ ∀ b : Bool, Nonempty (PrimeSpectrum (boolCollapseCarrier b)) := fun hall ↦
    let ⟨p⟩ := hall true
    htrueEmpty.false p
  have hempty : IsEmpty (PrimeSpectrum
      (Ring.DirectLimit boolCollapseCarrier fun b₁ b₂ h ↦ boolCollapseMap b₁ b₂ h)) := by
    rw [← not_nonempty_iff, directLimit_nonempty_iff]
    exact hnotAll
  have hlocus : compatibleLocus boolCollapseMap = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w _
    exact htrueEmpty.false (w true)
  exact ⟨hfalse, hempty, hlocus⟩

end Witnesses

end PrimeSpectrum

end
