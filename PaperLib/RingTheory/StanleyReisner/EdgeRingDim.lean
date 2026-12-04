module

public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Krull Dimension, Functoriality, and Prime-Ideal Bounds for Graph Edge Rings

This module develops Krull dimension formulas, functoriality under graph morphisms, and
prime-ideal variable-count lower bounds for edge ideals `G.edgeIdeal R` and edge rings
`G.EdgeRing R` of simple graphs `G : SimpleGraph V`.

1. **Independence number, vertex cover number, and supremum bridge**:
   Over `[Finite V]`, `⨆ S ∈ G.indepLowerSet, (a + Nat.card ↥S) = a + G.indepNum` in `WithBot ℕ∞`
   for every `a : WithBot ℕ∞` (including `a = ⊥`, `a = ⊤`, and `IsEmpty V`), together with the
   Gallai-type identity `G.vertexCoverNum + G.indepNum = Nat.card V` in `ℕ∞` and `@[simp]`
   evaluations / antitonicity of `SimpleGraph.indepNum`.
2. **Krull dimension of graph edge rings**:
   Via `SimpleGraph.edgeRingAlgEquivStanleyReisnerRing` and the Stanley–Reisner Krull dimension
   theorem, for any Noetherian commutative ring `R` and `[Finite V]`,
   `ringKrullDim (G.EdgeRing R) = ringKrullDim R + (G.indepNum : WithBot ℕ∞)` (without requiring
   `[Nontrivial R]`), specializing over a field `k` to
   `ringKrullDim (G.EdgeRing k) = (G.indepNum : WithBot ℕ∞)`, complement duality
   `ringKrullDim (Gᶜ.EdgeRing k) = (G.cliqueNum : WithBot ℕ∞)`, and
   `ringKrullDim (G.EdgeRing k) + G.vertexCoverNum = Nat.card V`.
3. **Functoriality of edge ideals and edge rings**:
   For `f : G →g H`, `G.edgeIdeal R ≤ (H.edgeIdeal R).comap (MvPolynomial.rename f)` and
   `Ideal.map (MvPolynomial.rename f) (G.edgeIdeal R) ≤ H.edgeIdeal R`, inducing
   `SimpleGraph.edgeRingMap R f : G.EdgeRing R →ₐ[R] H.EdgeRing R`. For injective `f : V → W`
   (in particular `f : G ↪g H`), contraction yields exact equality
   `(H.edgeIdeal R).comap (MvPolynomial.rename f) = G.edgeIdeal R` and injectivity of
   `edgeRingMap R f.toHom`. For `e : G ≃g H`, this upgrades to `SimpleGraph.edgeRingAlgEquivOfIso`
   preserving `ringKrullDim` over arbitrary commutative rings `R` and vertex types `V, W`.
4. **Prime ideals containing the edge ideal and variable-count lower bounds**:
   For any prime ideal `p` of `MvPolynomial V R`, `G.edgeIdeal R ≤ p` iff `{v | X v ∈ p}` is a
   vertex cover of `G` (iff `{v | X v ∉ p}` is an independent set of `G`). Hence
   `G.vertexCoverNum ≤ ({v | X v ∈ p}).encard`, and for finite `V`,
   `({v | X v ∉ p}).ncard ≤ G.indepNum` and `Nat.card V - G.indepNum ≤ ({v | X v ∈ p}).ncard`
   (with matching `Finset.card` forms).
5. **Concrete witnesses over `ℚ` and sharpness**:
   Evaluations over `ℚ` for `⊤` on `Fin 5` (`1`), `⊥` on `Fin 3` (`3`), `⊤` on `Fin 0` (`0`), the
   4-cycle `cycleFour` on `Fin 4` (`2`, neither `⊤` nor `⊥`), a sharp prime ideal containing
   `(⊤ : SimpleGraph (Fin 5)).edgeIdeal ℚ` with exactly `4` coordinate variables, and a
   counterexample showing injectivity is sharp in `comap_rename_edgeIdeal_of_injective`.

## Main declarations

- `SimpleGraph.iSup_add_natCard_mem_indepLowerSet_eq`,
  `SimpleGraph.iSup_natCard_mem_indepLowerSet_eq_indepNum`,
  `SimpleGraph.vertexCoverNum_add_indepNum_eq_natCard`.
- `SimpleGraph.ringKrullDim_edgeRing_of_isNoetherianRing`, `SimpleGraph.ringKrullDim_edgeRing`,
  `SimpleGraph.ringKrullDim_edgeRing_compl_of_isNoetherianRing`,
  `SimpleGraph.ringKrullDim_edgeRing_compl`, `SimpleGraph.ringKrullDim_edgeRing_bot`,
  `SimpleGraph.ringKrullDim_edgeRing_top`, `SimpleGraph.ringKrullDim_edgeRing_of_isEmpty`,
  `SimpleGraph.ringKrullDim_edgeRing_anti`, `SimpleGraph.ringKrullDim_edgeRing_add_vertexCoverNum`.
- `SimpleGraph.edgeIdeal_le_comap_rename`, `SimpleGraph.map_rename_edgeIdeal_le`,
  `SimpleGraph.comap_rename_edgeIdeal_of_injective`, `SimpleGraph.edgeIdeal_mono_induced`,
  `SimpleGraph.rename_mem_edgeIdeal_iff_of_embedding`, `SimpleGraph.map_rename_edgeIdeal_of_iso`,
  `SimpleGraph.edgeRingMap`, `SimpleGraph.edgeRingMap_injective_of_embedding`,
  `SimpleGraph.edgeRingAlgEquivOfIso`, `SimpleGraph.ringKrullDim_edgeRing_eq_of_iso`.
- `SimpleGraph.edgeIdeal_le_prime_iff`, `SimpleGraph.edgeIdeal_le_iff_isVertexCover_of_isPrime`,
  `SimpleGraph.edgeIdeal_le_iff_isIndepSet_of_isPrime`,
  `SimpleGraph.vertexCoverNum_le_encard_X_mem_of_edgeIdeal_le`,
  `SimpleGraph.ncard_not_X_mem_le_indepNum_of_edgeIdeal_le`,
  `SimpleGraph.natCard_le_ncard_X_mem_add_indepNum_of_edgeIdeal_le`,
  `SimpleGraph.sub_indepNum_le_ncard_X_mem_of_edgeIdeal_le`,
  `SimpleGraph.card_not_X_mem_le_indepNum_of_edgeIdeal_le`,
  `SimpleGraph.sub_indepNum_le_card_X_mem_of_edgeIdeal_le`.
- `SimpleGraph.cycleFour`, `SimpleGraph.ringKrullDim_edgeRing_top_fin_five`,
  `SimpleGraph.ringKrullDim_edgeRing_bot_fin_three`,
  `SimpleGraph.ringKrullDim_edgeRing_top_fin_zero`,
  `SimpleGraph.ringKrullDim_edgeRing_cycleFour`,
  `SimpleGraph.four_le_ncard_X_mem_of_edgeIdeal_top_fin_five_le`,
  `SimpleGraph.exists_isPrime_edgeIdeal_top_fin_five_ncard_eq_four`,
  `SimpleGraph.exists_not_comap_rename_edgeIdeal_eq`.
-/

public section

namespace SimpleGraph

/-! ### 1. Independence Number, Vertex Cover Number, and Supremum Bridge -/

section IndepNumBridge
variable {V : Type*}

private lemma natCard_coe_finset (s : Finset V) : Nat.card ↥(s : Set V) = s.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Over `[Finite V]`, for any `a : WithBot ℕ∞`, the supremum of `a + Nat.card ↥S` over
`S ∈ G.indepLowerSet` equals `a + G.indepNum` (including `a = ⊥`, `a = ⊤`, and `IsEmpty V`). -/
theorem iSup_add_natCard_mem_indepLowerSet_eq [Finite V] (G : SimpleGraph V) (a : WithBot ℕ∞) :
    (⨆ S ∈ G.indepLowerSet, (a + (Nat.card ↥S : WithBot ℕ∞))) = a + (G.indepNum : WithBot ℕ∞) := by
  refine le_antisymm (iSup₂_le fun S hS ↦ ?_) ?_
  · let s : Finset V := S.toFinite.toFinset
    have hsS : (s : Set V) = S := Set.Finite.coe_toFinset _
    have hcard : Nat.card ↥S ≤ G.indepNum := by
      rw [← hsS, natCard_coe_finset]
      exact (hsS.symm ▸ mem_indepLowerSet_iff.mp hS).card_le_indepNum
    have hcast : (Nat.card ↥S : WithBot ℕ∞) ≤ (G.indepNum : WithBot ℕ∞) := by exact_mod_cast hcard
    exact add_le_add le_rfl hcast
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle := le_iSup₂
      (f := fun S (_ : S ∈ G.indepLowerSet) ↦ a + (Nat.card ↥S : WithBot ℕ∞))
      (s : Set V) (mem_indepLowerSet_iff.mpr hs.isIndepSet)
    rwa [natCard_coe_finset, hs.card_eq] at hle

/-- Over `[Finite V]`, `(⨆ S ∈ G.indepLowerSet, (Nat.card ↥S : WithBot ℕ∞)) = G.indepNum`. -/
theorem iSup_natCard_mem_indepLowerSet_eq_indepNum [Finite V] (G : SimpleGraph V) :
    (⨆ S ∈ G.indepLowerSet, (Nat.card ↥S : WithBot ℕ∞)) = (G.indepNum : WithBot ℕ∞) := by
  simpa using iSup_add_natCard_mem_indepLowerSet_eq G 0

/-- Gallai-type vertex cover / independence identity: for every simple graph `G` on a finite
vertex type `V`, `G.vertexCoverNum + G.indepNum = Nat.card V` in `ℕ∞`. -/
theorem vertexCoverNum_add_indepNum_eq_natCard [Finite V] (G : SimpleGraph V) :
    G.vertexCoverNum + (G.indepNum : ℕ∞) = (Nat.card V : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hle : G.vertexCoverNum ≤ ((s : Set V)ᶜ).encard :=
      (isVertexCover_compl.mpr hs.isIndepSet).vertexCoverNum_le
    calc G.vertexCoverNum + (G.indepNum : ℕ∞)
        ≤ ((s : Set V)ᶜ).encard + (s : Set V).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, hs.card_eq]
          exact add_le_add hle le_rfl
      _ = (Set.univ : Set V).encard := by
          rw [← Set.encard_union_eq disjoint_compl_left, Set.compl_union_self]
      _ = (Nat.card V : ℕ∞) := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]
  · obtain ⟨c, hccard, hc⟩ := G.vertexCoverNum_exists
    let s : Finset V := cᶜ.toFinite.toFinset
    have hs : (s : Set V) = cᶜ := Set.Finite.coe_toFinset _
    have hsle : (cᶜ).encard ≤ (G.indepNum : ℕ∞) := by
      rw [← hs, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (hs.symm ▸ isIndepSet_compl_iff_isVertexCover.mpr hc).card_le_indepNum
    calc (Nat.card V : ℕ∞)
        = (Set.univ : Set V).encard := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]
      _ = c.encard + (cᶜ).encard := by
          rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]
      _ ≤ G.vertexCoverNum + (G.indepNum : ℕ∞) := by
          rw [hccard]; exact add_le_add le_rfl hsle
end IndepNumBridge

/-! ### 2. Krull Dimension of Graph Edge Rings -/

section EdgeRingKrullDim
variable {V : Type*}

/-- Over any Noetherian commutative ring `R` and `[Finite V]`,
`ringKrullDim (G.EdgeRing R) = ringKrullDim R + G.indepNum` (holds even when `Subsingleton R`
or `IsEmpty V`). -/
theorem ringKrullDim_edgeRing_of_isNoetherianRing (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Finite V] (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing R) = ringKrullDim R + (G.indepNum : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv (G.edgeRingAlgEquivStanleyReisnerRing R).toRingEquiv]
  change ringKrullDim (MvPolynomial.StanleyReisnerRing R G.indepComplex.faceIdeal) = _
  rw [PaperLib.MvPolynomial.ringKrullDim_stanleyReisnerRing, faceIdeal_indepComplex,
    iSup_add_natCard_mem_indepLowerSet_eq]

/-- Over a field `k` and `[Finite V]`, `ringKrullDim (G.EdgeRing k) = G.indepNum`. -/
theorem ringKrullDim_edgeRing (k : Type*) [Field k] [Finite V] (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing k) = (G.indepNum : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Complement duality over a Noetherian commutative ring `R` and `[Finite V]`:
`ringKrullDim (Gᶜ.EdgeRing R) = ringKrullDim R + G.cliqueNum`. -/
theorem ringKrullDim_edgeRing_compl_of_isNoetherianRing (R : Type*) [CommRing R]
    [IsNoetherianRing R] [Finite V] (G : SimpleGraph V) :
    ringKrullDim (Gᶜ.EdgeRing R) = ringKrullDim R + (G.cliqueNum : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing_of_isNoetherianRing, indepNum_compl]

/-- Complement duality over a field `k` and `[Finite V]`:
`ringKrullDim (Gᶜ.EdgeRing k) = G.cliqueNum`. -/
theorem ringKrullDim_edgeRing_compl (k : Type*) [Field k] [Finite V] (G : SimpleGraph V) :
    ringKrullDim (Gᶜ.EdgeRing k) = (G.cliqueNum : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing, indepNum_compl]

/-- Over a field `k` and `[Finite V]`, `ringKrullDim ((⊥ : SimpleGraph V).EdgeRing k) = Nat.card V`.
-/
theorem ringKrullDim_edgeRing_bot (k : Type*) [Field k] [Finite V] :
    ringKrullDim ((⊥ : SimpleGraph V).EdgeRing k) = (Nat.card V : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing, indepNum_bot]

/-- Over a field `k` and finite nonempty `V`, `ringKrullDim ((⊤ : SimpleGraph V).EdgeRing k) = 1`.
-/
theorem ringKrullDim_edgeRing_top (k : Type*) [Field k] [Finite V] [Nonempty V] :
    ringKrullDim ((⊤ : SimpleGraph V).EdgeRing k) = 1 := by
  rw [ringKrullDim_edgeRing, indepNum_top_of_nonempty]; rfl

/-- Over a field `k` and `[IsEmpty V]`, every edge ring has Krull dimension `0`. -/
theorem ringKrullDim_edgeRing_of_isEmpty (k : Type*) [Field k] [IsEmpty V] (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing k) = 0 := by
  rw [ringKrullDim_edgeRing, indepNum_of_isEmpty]; rfl

/-- Over a Noetherian commutative ring `R` and `[Finite V]`, `ringKrullDim (G.EdgeRing R)` is
antitone in `G`. -/
theorem ringKrullDim_edgeRing_anti (R : Type*) [CommRing R] [IsNoetherianRing R] [Finite V]
    {G H : SimpleGraph V} (hGH : G ≤ H) :
    ringKrullDim (H.EdgeRing R) ≤ ringKrullDim (G.EdgeRing R) := by
  rw [ringKrullDim_edgeRing_of_isNoetherianRing, ringKrullDim_edgeRing_of_isNoetherianRing]
  have hcast : (H.indepNum : WithBot ℕ∞) ≤ (G.indepNum : WithBot ℕ∞) := by
    exact_mod_cast indepNum_anti hGH
  exact add_le_add le_rfl hcast

/-- Over a field `k` and `[Finite V]`, `ringKrullDim (G.EdgeRing k) + G.vertexCoverNum = Nat.card V`
in `WithBot ℕ∞`. -/
theorem ringKrullDim_edgeRing_add_vertexCoverNum (k : Type*) [Field k] [Finite V]
    (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing k) + (G.vertexCoverNum : WithBot ℕ∞) = (Nat.card V : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing]
  have h : (G.indepNum : ℕ∞) + G.vertexCoverNum = (Nat.card V : ℕ∞) := by
    rw [add_comm, vertexCoverNum_add_indepNum_eq_natCard]
  exact_mod_cast h
end EdgeRingKrullDim

/-! ### 3. Functoriality of Edge Ideals and Edge Rings -/

section EdgeIdealFunctoriality
variable {V W U : Type*}

private lemma edgeRingMk_surjective (R : Type*) [CommRing R] (G : SimpleGraph V) :
    Function.Surjective (G.edgeRingMk R) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨p, by rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩

/-- For every graph homomorphism `f : G →g H`,
`G.edgeIdeal R ≤ (H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom`. -/
theorem edgeIdeal_le_comap_rename (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) :
    G.edgeIdeal R ≤ (H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom := by
  rw [edgeIdeal_def, Ideal.span_le]
  rintro p ⟨u, v, hadj, rfl⟩
  change MvPolynomial.rename f (MvPolynomial.X u * MvPolynomial.X v) ∈ H.edgeIdeal R
  rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
  exact H.mul_X_mem_edgeIdeal_of_adj R (f.map_rel hadj)

/-- For every graph homomorphism `f : G →g H`,
`Ideal.map (MvPolynomial.rename f).toRingHom (G.edgeIdeal R) ≤ H.edgeIdeal R`. -/
theorem map_rename_edgeIdeal_le (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) :
    Ideal.map (MvPolynomial.rename f).toRingHom (G.edgeIdeal R) ≤ H.edgeIdeal R :=
  Ideal.map_le_iff_le_comap.mpr (edgeIdeal_le_comap_rename R f)

/-- For injective `f : V → W` and any simple graph `H` on `W`, contracting `H.edgeIdeal R` along
`MvPolynomial.rename f` recovers the edge ideal of the pullback graph `H.comap f`. -/
theorem comap_rename_edgeIdeal_of_injective (R : Type*) [CommSemiring R] {f : V → W}
    (hf : Function.Injective f) (H : SimpleGraph W) :
    (H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom = (H.comap f).edgeIdeal R := by
  classical
  refine le_antisymm ?_ (edgeIdeal_le_comap_rename R (Hom.comap f H))
  intro p hp
  rw [mem_edgeIdeal_iff]
  intro m hm
  have hmem_supp : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp hm
  have hnot := (mem_edgeIdeal_iff.mp hp) (Finsupp.mapDomain f m) hmem_supp
  intro hind
  apply hnot
  have hsupp : ((Finsupp.mapDomain f m).support : Set W) = f '' (m.support : Set V) := by
    ext w
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_image]
    constructor
    · intro hw
      obtain ⟨v, rfl⟩ : w ∈ Set.range f := by
        by_contra hnr
        exact hw (Finsupp.mapDomain_of_notMem_range m w hnr)
      exact ⟨v, by rwa [Finsupp.mapDomain_apply_of_injective hf] at hw, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rwa [Finsupp.mapDomain_apply_of_injective hf]
  rw [hsupp]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
  exact hind hu hv (fun h ↦ hne (congrArg f h)) hadj

/-- Contraction characterization for induced-subgraph embeddings `f : G ↪g H`:
`(H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom = G.edgeIdeal R`. -/
theorem edgeIdeal_mono_induced (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    (H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom = G.edgeIdeal R := by
  rw [comap_rename_edgeIdeal_of_injective R f.injective H]
  congr 1; ext u v; exact f.map_rel_iff

/-- For `f : G ↪g H`, `MvPolynomial.rename f p ∈ H.edgeIdeal R ↔ p ∈ G.edgeIdeal R`. -/
@[simp, grind =] theorem rename_mem_edgeIdeal_iff_of_embedding (R : Type*) [CommSemiring R]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (p : MvPolynomial V R) :
    MvPolynomial.rename f p ∈ H.edgeIdeal R ↔ p ∈ G.edgeIdeal R := by
  change p ∈ (H.edgeIdeal R).comap (MvPolynomial.rename f).toRingHom ↔ p ∈ G.edgeIdeal R
  rw [edgeIdeal_mono_induced]

/-- A graph isomorphism `e : G ≃g H` maps `G.edgeIdeal R` onto `H.edgeIdeal R`. -/
theorem map_rename_edgeIdeal_of_iso (R : Type*) [CommSemiring R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    Ideal.map (MvPolynomial.rename e).toRingHom (G.edgeIdeal R) = H.edgeIdeal R := by
  refine le_antisymm (map_rename_edgeIdeal_le R e.toHom) ?_
  have hcomp : ((MvPolynomial.rename (R := R) e).comp (MvPolynomial.rename e.symm)) =
      AlgHom.id R (MvPolynomial W R) := by
    rw [MvPolynomial.rename_comp_rename]
    have hfun : (e : V → W) ∘ (e.symm : W → V) = id := funext e.apply_symm_apply
    rw [hfun, MvPolynomial.rename_id]
  have hring : ((MvPolynomial.rename (R := R) e).toRingHom.comp
      (MvPolynomial.rename e.symm).toRingHom) = RingHom.id (MvPolynomial W R) :=
    congrArg AlgHom.toRingHom hcomp
  calc H.edgeIdeal R
      = Ideal.map (RingHom.id _) (H.edgeIdeal R) := (Ideal.map_id _).symm
    _ = Ideal.map (MvPolynomial.rename e).toRingHom
          (Ideal.map (MvPolynomial.rename e.symm).toRingHom (H.edgeIdeal R)) := by
        rw [Ideal.map_map, hring]
    _ ≤ Ideal.map (MvPolynomial.rename e).toRingHom (G.edgeIdeal R) :=
        Ideal.map_mono (map_rename_edgeIdeal_le R e.symm.toHom)

/-- The `R`-algebra homomorphism `G.EdgeRing R →ₐ[R] H.EdgeRing R` induced by `f : G →g H`. -/
noncomputable def edgeRingMap (R : Type*) [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : G.EdgeRing R →ₐ[R] H.EdgeRing R :=
  Ideal.Quotient.liftₐ (G.edgeIdeal R) ((H.edgeRingMk R).comp (MvPolynomial.rename f)) fun p hp ↦ by
    rw [AlgHom.coe_comp, Function.comp_apply, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact edgeIdeal_le_comap_rename R f hp

/-- Definitional formula for `SimpleGraph.edgeRingMap`. -/
lemma edgeRingMap_def (R : Type*) [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) :
    edgeRingMap R f =
      Ideal.Quotient.liftₐ (G.edgeIdeal R) ((H.edgeRingMk R).comp (MvPolynomial.rename f))
        (fun p hp ↦ by
          rw [AlgHom.coe_comp, Function.comp_apply, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          exact edgeIdeal_le_comap_rename R f hp) := (rfl)

/-- Action of `SimpleGraph.edgeRingMap` on quotient classes `G.edgeRingMk R p`. -/
@[simp, grind =] lemma edgeRingMap_mk (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (p : MvPolynomial V R) :
    edgeRingMap R f (G.edgeRingMk R p) = H.edgeRingMk R (MvPolynomial.rename f p) := by
  have hmk : G.edgeRingMk R p = Ideal.Quotient.mk (G.edgeIdeal R) p := by
    rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  rw [edgeRingMap_def, hmk]
  rfl

/-- Action of `SimpleGraph.edgeRingMap` on vertex variables `G.edgeRingVar R v`. -/
@[simp, grind =] lemma edgeRingMap_var (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (v : V) :
    edgeRingMap R f (G.edgeRingVar R v) = H.edgeRingVar R (f v) := by
  rw [← edgeRingMk_X, edgeRingMap_mk, MvPolynomial.rename_X, edgeRingMk_X]

/-- `SimpleGraph.edgeRingMap` sends the identity graph homomorphism to `AlgHom.id`. -/
@[simp] theorem edgeRingMap_id (R : Type*) [CommRing R] (G : SimpleGraph V) :
    edgeRingMap R (Hom.id : G →g G) = AlgHom.id R (G.EdgeRing R) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := edgeRingMk_surjective R G x
  rw [edgeRingMap_mk, AlgHom.id_apply]
  simp

/-- `SimpleGraph.edgeRingMap` respects composition of graph homomorphisms. -/
@[simp] theorem edgeRingMap_comp (R : Type*) [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (g : H →g K) (f : G →g H) :
    edgeRingMap R (g.comp f) = (edgeRingMap R g).comp (edgeRingMap R f) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := edgeRingMk_surjective R G x
  rw [AlgHom.comp_apply, edgeRingMap_mk, edgeRingMap_mk, edgeRingMap_mk]
  exact congrArg (K.edgeRingMk R) (MvPolynomial.rename_rename f g p).symm

/-- For an induced-subgraph embedding `f : G ↪g H`, `edgeRingMap R f.toHom` is injective. -/
theorem edgeRingMap_injective_of_embedding (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) :
    Function.Injective (edgeRingMap R f.toHom) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := edgeRingMk_surjective R G x
  rw [edgeRingMap_mk, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact (rename_mem_edgeIdeal_iff_of_embedding R f p).mp hx

/-- The `R`-algebra isomorphism `G.EdgeRing R ≃ₐ[R] H.EdgeRing R` induced by `e : G ≃g H`. -/
noncomputable def edgeRingAlgEquivOfIso (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.EdgeRing R ≃ₐ[R] H.EdgeRing R :=
  AlgEquiv.ofAlgHom (edgeRingMap R e.toHom) (edgeRingMap R e.symm.toHom)
    (by rw [← edgeRingMap_comp, show e.toHom.comp e.symm.toHom = Hom.id from by
          ext w; exact e.apply_symm_apply w, edgeRingMap_id])
    (by rw [← edgeRingMap_comp, show e.symm.toHom.comp e.toHom = Hom.id from by
          ext v; exact e.symm_apply_apply v, edgeRingMap_id])

/-- Definitional formula for `SimpleGraph.edgeRingAlgEquivOfIso`. -/
lemma edgeRingAlgEquivOfIso_def (R : Type*) [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (edgeRingAlgEquivOfIso R e : G.EdgeRing R →ₐ[R] H.EdgeRing R) = edgeRingMap R e.toHom := (rfl)

/-- Action of `edgeRingAlgEquivOfIso` on quotient classes `G.edgeRingMk R p`. -/
@[simp, grind =] lemma edgeRingAlgEquivOfIso_mk (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (p : MvPolynomial V R) :
    edgeRingAlgEquivOfIso R e (G.edgeRingMk R p) = H.edgeRingMk R (MvPolynomial.rename e p) :=
  edgeRingMap_mk R e.toHom p

/-- Action of `edgeRingAlgEquivOfIso` on vertex variables `G.edgeRingVar R v`. -/
@[simp, grind =] lemma edgeRingAlgEquivOfIso_var (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    edgeRingAlgEquivOfIso R e (G.edgeRingVar R v) = H.edgeRingVar R (e v) :=
  edgeRingMap_var R e.toHom v

/-- Inverse action of `edgeRingAlgEquivOfIso` on quotient classes `H.edgeRingMk R p`. -/
@[grind =] lemma edgeRingAlgEquivOfIso_symm_mk (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (p : MvPolynomial W R) :
    (edgeRingAlgEquivOfIso R e).symm (H.edgeRingMk R p) =
      G.edgeRingMk R (MvPolynomial.rename e.symm p) :=
  edgeRingMap_mk R e.symm.toHom p

/-- Inverse action of `edgeRingAlgEquivOfIso` on vertex variables `H.edgeRingVar R w`. -/
@[grind =] lemma edgeRingAlgEquivOfIso_symm_var (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (w : W) :
    (edgeRingAlgEquivOfIso R e).symm (H.edgeRingVar R w) = G.edgeRingVar R (e.symm w) :=
  edgeRingMap_var R e.symm.toHom w

/-- Taking `.symm` of `edgeRingAlgEquivOfIso R e` yields `edgeRingAlgEquivOfIso R e.symm`. -/
@[simp] theorem edgeRingAlgEquivOfIso_symm (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    (edgeRingAlgEquivOfIso R e).symm = edgeRingAlgEquivOfIso R e.symm := (rfl)

/-- `edgeRingAlgEquivOfIso` maps `Iso.refl` to `AlgEquiv.refl`. -/
@[simp] theorem edgeRingAlgEquivOfIso_refl (R : Type*) [CommRing R] (G : SimpleGraph V) :
    edgeRingAlgEquivOfIso R (Iso.refl : G ≃g G) = AlgEquiv.refl := by
  ext x
  obtain ⟨p, rfl⟩ := edgeRingMk_surjective R G x
  rw [edgeRingAlgEquivOfIso_mk, show ⇑(Iso.refl : G ≃g G) = id from rfl, MvPolynomial.rename_id]
  rfl

/-- `edgeRingAlgEquivOfIso` respects composition of graph isomorphisms. -/
@[simp] theorem edgeRingAlgEquivOfIso_trans (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} {K : SimpleGraph U} (e₁ : G ≃g H) (e₂ : H ≃g K) :
    edgeRingAlgEquivOfIso R (e₁.trans e₂) =
      (edgeRingAlgEquivOfIso R e₁).trans (edgeRingAlgEquivOfIso R e₂) := by
  ext x
  obtain ⟨p, rfl⟩ := edgeRingMk_surjective R G x
  rw [AlgEquiv.trans_apply, edgeRingAlgEquivOfIso_mk, edgeRingAlgEquivOfIso_mk,
    edgeRingAlgEquivOfIso_mk]
  exact congrArg (K.edgeRingMk R) (MvPolynomial.rename_rename e₁ e₂ p).symm

/-- Isomorphic graphs have edge rings of equal Krull dimension over any commutative ring `R`
(without finiteness or Noetherian hypotheses). -/
theorem ringKrullDim_edgeRing_eq_of_iso (R : Type*) [CommRing R] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    ringKrullDim (G.EdgeRing R) = ringKrullDim (H.EdgeRing R) :=
  ringKrullDim_eq_of_ringEquiv (edgeRingAlgEquivOfIso R e).toRingEquiv
end EdgeIdealFunctoriality

/-! ### 4. Prime Ideals Containing the Edge Ideal and Variable-Count Bounds -/

section PrimeIdealBounds
variable {V : Type*}

/-- A prime ideal `p` of `MvPolynomial V R` contains `G.edgeIdeal R` iff for every adjacent pair
`u, v`, either `X u ∈ p` or `X v ∈ p`. -/
theorem edgeIdeal_le_prime_iff {R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime) :
    G.edgeIdeal R ≤ p ↔ ∀ u v : V, G.Adj u v → MvPolynomial.X u ∈ p ∨ MvPolynomial.X v ∈ p := by
  rw [edgeIdeal_def, Ideal.span_le]
  refine ⟨fun h u v hadj ↦ hp.mem_or_mem (h ⟨u, v, hadj, rfl⟩), ?_⟩
  rintro h _ ⟨u, v, hadj, rfl⟩
  rcases h u v hadj with hu | hv
  · exact Ideal.mul_mem_right _ p hu
  · exact Ideal.mul_mem_left p _ hv

/-- A prime ideal `p` contains `G.edgeIdeal R` iff `{v : V | X v ∈ p}` is a vertex cover of `G`. -/
theorem edgeIdeal_le_iff_isVertexCover_of_isPrime {R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime) :
    G.edgeIdeal R ≤ p ↔ G.IsVertexCover {v : V | MvPolynomial.X v ∈ p} := by
  rw [edgeIdeal_le_prime_iff hp]; rfl

/-- A prime ideal `p` contains `G.edgeIdeal R` iff `{v : V | X v ∉ p}` is an independent set of `G`.
-/
theorem edgeIdeal_le_iff_isIndepSet_of_isPrime {R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime) :
    G.edgeIdeal R ≤ p ↔ G.IsIndepSet {v : V | MvPolynomial.X v ∉ p} := by
  rw [edgeIdeal_le_iff_isVertexCover_of_isPrime hp, ← isIndepSet_compl_iff_isVertexCover]; rfl

/-- Over arbitrary `V` (possibly infinite), every prime ideal `p` containing `G.edgeIdeal R`
contains at least `G.vertexCoverNum` coordinate variables (in `ℕ∞`). -/
theorem vertexCoverNum_le_encard_X_mem_of_edgeIdeal_le {R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    G.vertexCoverNum ≤ ({v : V | MvPolynomial.X v ∈ p}).encard :=
  ((edgeIdeal_le_iff_isVertexCover_of_isPrime hp).mp h).vertexCoverNum_le

/-- Over `[Finite V]`, a prime ideal `p` containing `G.edgeIdeal R` omits at most `G.indepNum`
coordinate variables. -/
theorem ncard_not_X_mem_le_indepNum_of_edgeIdeal_le {R : Type*} [CommSemiring R] [Finite V]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    ({v : V | MvPolynomial.X v ∉ p}).ncard ≤ G.indepNum := by
  have hind := (edgeIdeal_le_iff_isIndepSet_of_isPrime hp).mp h
  let s : Finset V := ({v : V | MvPolynomial.X v ∉ p}).toFinite.toFinset
  have hs : (s : Set V) = {v : V | MvPolynomial.X v ∉ p} := Set.Finite.coe_toFinset _
  rw [← hs, Set.ncard_coe_finset]
  exact (hs.symm ▸ hind).card_le_indepNum

/-- Over `[Finite V]`, if `p` is prime and `G.edgeIdeal R ≤ p`, then
`Nat.card V ≤ ({v | X v ∈ p}).ncard + G.indepNum` (free of `ℕ`-subtraction). -/
theorem natCard_le_ncard_X_mem_add_indepNum_of_edgeIdeal_le {R : Type*} [CommSemiring R] [Finite V]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    Nat.card V ≤ ({v : V | MvPolynomial.X v ∈ p}).ncard + G.indepNum := by
  have hcompl := ncard_not_X_mem_le_indepNum_of_edgeIdeal_le hp h
  have hsum : ({v : V | MvPolynomial.X v ∈ p}).ncard + ({v : V | MvPolynomial.X v ∉ p}).ncard =
      Nat.card V := by
    let S : Set V := {v : V | MvPolynomial.X v ∈ p}
    change S.ncard + Sᶜ.ncard = Nat.card V
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  omega

/-- Over `[Finite V]`, a prime ideal `p` containing `G.edgeIdeal R` contains at least
`Nat.card V - G.indepNum` coordinate variables. -/
theorem sub_indepNum_le_ncard_X_mem_of_edgeIdeal_le {R : Type*} [CommSemiring R] [Finite V]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)} (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    Nat.card V - G.indepNum ≤ ({v : V | MvPolynomial.X v ∈ p}).ncard := by
  have := natCard_le_ncard_X_mem_add_indepNum_of_edgeIdeal_le hp h
  omega

/-- `Finset.card` form of `ncard_not_X_mem_le_indepNum_of_edgeIdeal_le`. -/
theorem card_not_X_mem_le_indepNum_of_edgeIdeal_le {R : Type*} [CommSemiring R] [Fintype V]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)}
    [DecidablePred fun v : V ↦ MvPolynomial.X v ∈ p] (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    (Finset.univ.filter fun v : V ↦ MvPolynomial.X v ∉ p).card ≤ G.indepNum := by
  have hset : ((Finset.univ.filter fun v : V ↦ MvPolynomial.X v ∉ p : Finset V) : Set V) =
      {v : V | MvPolynomial.X v ∉ p} := by ext v; simp
  rw [← Set.ncard_coe_finset, hset]
  exact ncard_not_X_mem_le_indepNum_of_edgeIdeal_le hp h

/-- `Finset.card` form of `sub_indepNum_le_ncard_X_mem_of_edgeIdeal_le`. -/
theorem sub_indepNum_le_card_X_mem_of_edgeIdeal_le {R : Type*} [CommSemiring R] [Fintype V]
    {G : SimpleGraph V} {p : Ideal (MvPolynomial V R)}
    [DecidablePred fun v : V ↦ MvPolynomial.X v ∈ p] (hp : p.IsPrime)
    (h : G.edgeIdeal R ≤ p) :
    Fintype.card V - G.indepNum ≤ (Finset.univ.filter fun v : V ↦ MvPolynomial.X v ∈ p).card := by
  have hset : ((Finset.univ.filter fun v : V ↦ MvPolynomial.X v ∈ p : Finset V) : Set V) =
      {v : V | MvPolynomial.X v ∈ p} := by ext v; simp
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_coe_finset, hset]
  exact sub_indepNum_le_ncard_X_mem_of_edgeIdeal_le hp h
end PrimeIdealBounds

/-! ### 5. Concrete Witnesses over `ℚ` and Sharpness -/

section ConcreteWitnesses

/-- The 4-cycle graph $C_4$ on `Fin 4`, with edges `{0,1}`, `{1,2}`, `{2,3}`, and `{3,0}`. -/
def cycleFour : SimpleGraph (Fin 4) where
  Adj u v := u + 1 = v ∨ v + 1 = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `SimpleGraph.cycleFour`. -/
@[simp, grind =] lemma cycleFour_adj (u v : Fin 4) :
    cycleFour.Adj u v ↔ u + 1 = v ∨ v + 1 = u := Iff.rfl

/-- `cycleFour` is not the complete graph `⊤` on `Fin 4` (`0` and `2` are non-adjacent). -/
theorem cycleFour_ne_top : cycleFour ≠ (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have hadj : cycleFour.Adj 0 2 := by rw [h]; decide
  rw [cycleFour_adj] at hadj
  revert hadj; decide

/-- `cycleFour` is not the empty graph `⊥` on `Fin 4` (`0` and `1` are adjacent). -/
theorem cycleFour_ne_bot : cycleFour ≠ (⊥ : SimpleGraph (Fin 4)) := by
  intro h
  have hadj : cycleFour.Adj 0 1 := by rw [cycleFour_adj]; decide
  rw [h] at hadj
  exact hadj

/-- The independence number of the 4-cycle `cycleFour` is `2`. -/
theorem indepNum_cycleFour : cycleFour.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := cycleFour.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hpair : ∀ u v : Fin 4, cycleFour.Adj u v → (s ∩ {u, v}).card ≤ 1 := by
      intro u v hadj
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      have hne : ∀ x y : Fin 4, x ∈ s → y ∈ s → cycleFour.Adj x y → False := fun x y hx hy hxy ↦
        hs.isIndepSet hx hy hxy.ne hxy
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact (hne _ _ ha.1 hb.1 hadj).elim
      · exact (hne _ _ hb.1 ha.1 hadj).elim
      · rfl
    have hunion : s ⊆ (s ∩ {0, 1}) ∪ (s ∩ {2, 3}) := by
      intro x hx
      rw [← Finset.inter_union_distrib_left]
      exact Finset.mem_inter.mpr ⟨hx, by fin_cases x <;> decide⟩
    calc s.card
        ≤ ((s ∩ {0, 1}) ∪ (s ∩ {2, 3})).card := Finset.card_le_card hunion
      _ ≤ (s ∩ {0, 1}).card + (s ∩ {2, 3}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add
          (hpair 0 1 (by rw [cycleFour_adj]; decide))
          (hpair 2 3 (by rw [cycleFour_adj]; decide))
  · have hind : cycleFour.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFour_adj]
    exact (by decide : ({0, 2} : Finset (Fin 4)).card = 2) ▸ hind.card_le_indepNum

/-- Over `ℚ`, the edge ring of `⊤ : SimpleGraph (Fin 5)` ($K_5$) has Krull dimension `1`. -/
theorem ringKrullDim_edgeRing_top_fin_five :
    ringKrullDim ((⊤ : SimpleGraph (Fin 5)).EdgeRing ℚ) = 1 :=
  ringKrullDim_edgeRing_top ℚ

/-- Over `ℚ`, the edge ring of `⊥ : SimpleGraph (Fin 3)` has Krull dimension `3`. -/
theorem ringKrullDim_edgeRing_bot_fin_three :
    ringKrullDim ((⊥ : SimpleGraph (Fin 3)).EdgeRing ℚ) = 3 := by
  rw [ringKrullDim_edgeRing_bot, Nat.card_fin]; rfl

/-- Over `ℚ`, the edge ring of `⊤ : SimpleGraph (Fin 0)` has Krull dimension `0`. -/
theorem ringKrullDim_edgeRing_top_fin_zero :
    ringKrullDim ((⊤ : SimpleGraph (Fin 0)).EdgeRing ℚ) = 0 :=
  ringKrullDim_edgeRing_of_isEmpty ℚ _

/-- Over `ℚ`, the edge ring of `cycleFour` on `Fin 4` has Krull dimension `2`. -/
theorem ringKrullDim_edgeRing_cycleFour :
    ringKrullDim (cycleFour.EdgeRing ℚ) = 2 := by
  rw [ringKrullDim_edgeRing, indepNum_cycleFour]; rfl

/-- Every prime ideal `p` of `MvPolynomial (Fin 5) ℚ` containing
`(⊤ : SimpleGraph (Fin 5)).edgeIdeal ℚ` contains at least `4` coordinate variables `X i`. -/
theorem four_le_ncard_X_mem_of_edgeIdeal_top_fin_five_le
    {p : Ideal (MvPolynomial (Fin 5) ℚ)} (hp : p.IsPrime)
    (h : (⊤ : SimpleGraph (Fin 5)).edgeIdeal ℚ ≤ p) :
    4 ≤ ({v : Fin 5 | MvPolynomial.X v ∈ p}).ncard := by
  have hle := sub_indepNum_le_ncard_X_mem_of_edgeIdeal_le hp h
  rw [Nat.card_fin, indepNum_top_of_nonempty] at hle
  exact hle

/-- Sharpness witness for $K_5$ over `ℚ`: there exists a prime ideal `p` containing
`(⊤ : SimpleGraph (Fin 5)).edgeIdeal ℚ` whose set of coordinate variables has cardinality `4`. -/
theorem exists_isPrime_edgeIdeal_top_fin_five_ncard_eq_four :
    ∃ p : Ideal (MvPolynomial (Fin 5) ℚ),
      p.IsPrime ∧
      (⊤ : SimpleGraph (Fin 5)).edgeIdeal ℚ ≤ p ∧
      ({v : Fin 5 | MvPolynomial.X v ∈ p}).ncard = 4 := by
  let S : Set (Fin 5) := ({4} : Set (Fin 5))ᶜ
  refine ⟨MvPolynomial.coordVarIdeal ℚ S, MvPolynomial.isPrime_coordVarIdeal ℚ S, ?_, ?_⟩
  · rw [edgeIdeal_le_prime_iff (MvPolynomial.isPrime_coordVarIdeal ℚ S)]
    intro u v hadj
    by_cases hu : u = 4
    · right
      rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨v, fun h4 ↦ hadj.ne (hu.trans h4.symm), rfl⟩
    · left
      rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨u, hu, rfl⟩
  · have hset : {v : Fin 5 | MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal ℚ S} = S := by
      ext v
      simp only [Set.mem_ofPred_eq, MvPolynomial.mem_coordVarIdeal_iff]
      constructor
      · intro hv
        have hsupp : Finsupp.single v 1 ∈ (MvPolynomial.X v : MvPolynomial (Fin 5) ℚ).support := by
          rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _
        obtain ⟨i, hiS, hne⟩ := hv _ hsupp
        have hiv : i = v := by
          by_contra h
          exact hne (Finsupp.single_eq_of_ne (fun heq ↦ h heq))
        exact hiv ▸ hiS
      · intro hv m hm
        rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
          Finset.mem_singleton] at hm
        exact ⟨v, hv, hm ▸ by simp⟩
    have hfin : S = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext x; fin_cases x <;> decide
    rw [hset, hfin, Set.ncard_coe_finset]; decide

/-- Sharpness witness for injectivity in `comap_rename_edgeIdeal_of_injective`: for the unique
non-injective homomorphism `(⊥ : SimpleGraph (Fin 2)) →g (⊥ : SimpleGraph (Fin 1))`, `X 0 - X 1`
lies in the contracted ideal over `ℚ` but not in the domain edge ideal. -/
theorem exists_not_comap_rename_edgeIdeal_eq :
    ∃ (f : (⊥ : SimpleGraph (Fin 2)) →g (⊥ : SimpleGraph (Fin 1))),
      ((⊥ : SimpleGraph (Fin 1)).edgeIdeal ℚ).comap (MvPolynomial.rename f).toRingHom ≠
        (⊥ : SimpleGraph (Fin 2)).edgeIdeal ℚ := by
  let f : (⊥ : SimpleGraph (Fin 2)) →g (⊥ : SimpleGraph (Fin 1)) :=
    ⟨fun _ ↦ 0, fun hadj ↦ hadj.elim⟩
  refine ⟨f, fun heq ↦ ?_⟩
  let q : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hmem : q ∈ ((⊥ : SimpleGraph (Fin 1)).edgeIdeal ℚ).comap
      (MvPolynomial.rename f).toRingHom := by
    change MvPolynomial.rename f q ∈ (⊥ : SimpleGraph (Fin 1)).edgeIdeal ℚ
    simp [q, f]
  rw [heq, edgeIdeal_bot, Ideal.mem_bot] at hmem
  have hev := congrArg (MvPolynomial.eval fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 0) hmem
  simp [q] at hev

end ConcreteWitnesses

end SimpleGraph

end
