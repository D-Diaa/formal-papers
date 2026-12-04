/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Spectral.Basic

/-!
# Prime Ideal Spectrum, Speed's Lemma, and Boolean Center of a Bounded Distributive Lattice

This module develops the Stone spectral theory of prime, maximal, and minimal prime order ideals of
a bounded distributive lattice $L$, together with ideal and element annihilators, Speed's
characterization of minimal prime ideals, the zero-dimensional Hausdorff minimal prime spectrum,
and the Boolean center of complemented elements. All results are proved under standard Lean axioms.

## Main definitions

- `Order.PrimeIdealSpectrum`: the prime ideal spectrum $\mathrm{Spec}_{\mathrm{Id}}(L)$ of a
  preorder (in particular, a bounded distributive lattice) $L$, ordered by inclusion, with zero
  loci `Order.PrimeIdealSpectrum.zeroLocus`, open complements `Order.PrimeIdealSpectrum.openCompl`,
  basic opens `Order.PrimeIdealSpectrum.basicOpen`, vanishing ideals
  `Order.PrimeIdealSpectrum.vanishingIdeal`, the Stone topology
  `Order.PrimeIdealSpectrum.instTopologicalSpace`, and contravariant pullback
  `Order.PrimeIdealSpectrum.comap` along bounded lattice homomorphisms.
- `Order.MaxIdealSpectrum`: the maximal ideal spectrum $\mathrm{Max}_{\mathrm{Id}}(L)$ with the
  subspace Stone topology.
- `Order.Ideal.ann`, `Order.ann`: annihilator ideals of ideals and elements.
- `Order.MinIdealSpectrum`: the minimal prime ideal spectrum $\mathrm{Min}_{\mathrm{Id}}(L)$ with
  the subspace Stone topology.
- `Order.BooleanCenter`, `OrderIso.booleanCenter`: the Boolean algebra of complemented elements of
  a bounded distributive lattice and its functoriality under order isomorphisms.

## Main results

- `Order.PrimeIdealSpectrum.isTopologicalBasis_basicOpen`,
  `Order.PrimeIdealSpectrum.isCompact_basicOpen`, `Order.PrimeIdealSpectrum.instSpectralSpace`:
  the basic opens form a basis of quasi-compact open sets and $\mathrm{Spec}_{\mathrm{Id}}(L)$ is
  a spectral space (Stone's spectrality theorem).
- `Order.Ideal.exists_prime_le_disjoint`, `Order.Ideal.eq_sInf_prime`,
  `Order.Ideal.exists_le_maximal`: the Prime Ideal Separation Theorem (Stone's theorem), prime
  intersection representation of ideals, and Krull's maximal ideal theorem for bounded
  distributive lattices.
- `Order.MaxIdealSpectrum.instCompactSpace`, `Order.MaxIdealSpectrum.instT1Space`:
  $\mathrm{Max}_{\mathrm{Id}}(L)$ is quasi-compact and $T_1$.
- `Order.PrimeIdealSpectrum.isMinimalPrime_iff_forall_ann_not_le`,
  `Order.PrimeIdealSpectrum.isMinimalPrime_iff_mem_iff_ann_not_le`: Speed's Lemma characterizing
  minimal prime ideals via element annihilators.
- `Order.MinIdealSpectrum.basicOpen_eq_zeroLocus_ann`,
  `Order.MinIdealSpectrum.instZeroDimensionalSpace`, `Order.MinIdealSpectrum.instT2Space`:
  basic opens are clopen in $\mathrm{Min}_{\mathrm{Id}}(L)$, which is zero-dimensional and
  Hausdorff.
- `Order.BooleanCenter.instBooleanAlgebra`, `Order.PrimeIdealSpectrum.continuous_comap`:
  the Boolean center carries a canonical `BooleanAlgebra` structure, and `comap` is continuous.

## References

- M. H. Stone, *Topological representations of distributive lattices and Brouwerian logics*,
  Časopis pro pěstování matematiky a fysiky **67** (1938), 1–25,
  doi:10.21136/cpmf.1938.124080.
- T. P. Speed, *Some remarks on a class of distributive lattices*,
  Journal of the Australian Mathematical Society **9** (1969), 289–296,
  doi:10.1017/S1446788700007205.
- M. Hochster, *Prime ideal structure in commutative rings*,
  Transactions of the American Mathematical Society **142** (1969), 43–60,
  doi:10.1090/S0002-9947-1969-0251026-X.
- M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*,
  Cambridge University Press, 2019, doi:10.1017/9781316543870.

## Tags

distributive lattice, prime ideal spectrum, Stone topology, spectral space, Speed's lemma,
minimal prime ideal, maximal ideal spectrum, Boolean center
-/

public section

universe u v w

namespace Order

section SpectrumDefs

/-- The prime ideal spectrum `Spec_Id(L)` of a preorder (in particular, a bounded distributive
lattice) `L`, consisting of all prime order ideals of `L`. -/
abbrev PrimeIdealSpectrum (L : Type u) [Preorder L] : Type u :=
  {P : Ideal L // P.IsPrime}

namespace PrimeIdealSpectrum

section Preorder

variable {L : Type u} [Preorder L]

/-- Coercion from a point of `PrimeIdealSpectrum L` to its underlying `Order.Ideal L`. -/
instance instCoeOutIdeal : CoeOut (PrimeIdealSpectrum L) (Ideal L) where
  coe P := P.1

/-- The underlying ideal of `⟨P, hP⟩ : PrimeIdealSpectrum L` is `P`. -/
@[simp]
theorem coe_mk (P : Ideal L) (hP : P.IsPrime) :
    ((⟨P, hP⟩ : PrimeIdealSpectrum L) : Ideal L) = P := rfl

/-- Two points of `PrimeIdealSpectrum L` are equal iff their underlying ideals are equal. -/
@[ext]
theorem ext {P Q : PrimeIdealSpectrum L} (h : (P : Ideal L) = Q) : P = Q :=
  Subtype.ext h

/-- Partial order on `PrimeIdealSpectrum L` induced by inclusion of prime ideals. -/
instance instPartialOrder : PartialOrder (PrimeIdealSpectrum L) :=
  Subtype.partialOrder _

/-- Order relation on `PrimeIdealSpectrum L` unfolds to inclusion of underlying ideals. -/
theorem le_def {P Q : PrimeIdealSpectrum L} : P ≤ Q ↔ (P : Ideal L) ≤ Q := Iff.rfl

/-- Strict order relation on `PrimeIdealSpectrum L` unfolds to strict inclusion of ideals. -/
theorem lt_def {P Q : PrimeIdealSpectrum L} : P < Q ↔ (P : Ideal L) < Q := Iff.rfl

/-- The zero locus `V_Id(I) = {P ∈ Spec_Id(L) | I ≤ P}` of an order ideal `I : Ideal L`. -/
@[expose] def zeroLocus (I : Ideal L) : Set (PrimeIdealSpectrum L) :=
  {P | I ≤ (P : Ideal L)}

/-- Definitional unfolding of `PrimeIdealSpectrum.zeroLocus`. -/
theorem zeroLocus_def (I : Ideal L) :
    zeroLocus I = {P : PrimeIdealSpectrum L | I ≤ (P : Ideal L)} := rfl

/-- Membership criterion for `PrimeIdealSpectrum.zeroLocus`. -/
@[simp, grind =]
theorem mem_zeroLocus_iff {I : Ideal L} {P : PrimeIdealSpectrum L} :
    P ∈ zeroLocus I ↔ I ≤ (P : Ideal L) := Iff.rfl

/-- `PrimeIdealSpectrum.zeroLocus` is antitone in the ideal argument. -/
theorem zeroLocus_anti : Antitone (zeroLocus (L := L)) :=
  fun _ _ h _ hP ↦ h.trans hP

/-- The open complement `D_Id(I) = (V_Id(I))ᶜ` of the zero locus of `I : Ideal L`. -/
@[expose] def openCompl (I : Ideal L) : Set (PrimeIdealSpectrum L) :=
  (zeroLocus I)ᶜ

/-- Definitional unfolding of `PrimeIdealSpectrum.openCompl`. -/
theorem openCompl_def (I : Ideal L) : openCompl I = (zeroLocus I)ᶜ := rfl

/-- Membership criterion for `PrimeIdealSpectrum.openCompl`. -/
@[simp, grind =]
theorem mem_openCompl_iff {I : Ideal L} {P : PrimeIdealSpectrum L} :
    P ∈ openCompl I ↔ ¬ I ≤ (P : Ideal L) := Iff.rfl

/-- `PrimeIdealSpectrum.openCompl` is monotone in the ideal argument. -/
theorem openCompl_mono : Monotone (openCompl (L := L)) :=
  fun _ _ h ↦ Set.compl_subset_compl.mpr (zeroLocus_anti h)

/-- The principal basic open `D_Id(a) = D_Id(Ideal.principal a)` associated to `a : L`. -/
@[expose] def basicOpen (a : L) : Set (PrimeIdealSpectrum L) :=
  openCompl (Ideal.principal a)

/-- Definitional unfolding of `PrimeIdealSpectrum.basicOpen`. -/
theorem basicOpen_def (a : L) : basicOpen a = openCompl (Ideal.principal a) := rfl

/-- Membership criterion for `PrimeIdealSpectrum.basicOpen`. -/
@[simp, grind =]
theorem mem_basicOpen_iff {a : L} {P : PrimeIdealSpectrum L} :
    P ∈ basicOpen a ↔ a ∉ (P : Ideal L) := by
  rw [basicOpen_def, mem_openCompl_iff, Ideal.principal_le_iff]

/-- `PrimeIdealSpectrum.basicOpen` is monotone in `a : L`. -/
theorem basicOpen_mono : Monotone (basicOpen (L := L)) :=
  fun _ _ h ↦ openCompl_mono (Ideal.principal_le_iff.mpr h)

/-- Every open complement `D_Id(I)` decomposes as the union of `D_Id(a)` over `a ∈ I`. -/
theorem openCompl_eq_biUnion_basicOpen (I : Ideal L) :
    openCompl I = ⋃ a ∈ (I : Set L), basicOpen a := by
  ext P
  simp only [mem_openCompl_iff, IsConcreteLE.not_le_iff_exists, Set.mem_iUnion, SetLike.mem_coe,
    mem_basicOpen_iff, exists_prop]

end Preorder

section Distrib

variable {L : Type u} [DistribLattice L]

/-- `basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b` in a distributive lattice. -/
theorem basicOpen_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P
  simp only [mem_basicOpen_iff, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun ha ↦ h (P.1.lower inf_le_left ha),
      fun hb ↦ h (P.1.lower inf_le_right hb)⟩, fun ⟨ha, hb⟩ hab ↦ ?_⟩
  rcases P.2.mem_or_mem hab with h | h
  · exact ha h
  · exact hb h

/-- `basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b` in a distributive lattice. -/
theorem basicOpen_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P
  simp only [mem_basicOpen_iff, Ideal.sup_mem_iff, not_and_or, Set.mem_union]

end Distrib

section BoundedDistrib

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- The zero locus of the bottom ideal `⊥` is the whole spectrum. -/
@[simp]
theorem zeroLocus_bot : zeroLocus (⊥ : Ideal L) = Set.univ := by
  ext P; simp

/-- The zero locus of the top ideal `⊤` is empty. -/
@[simp]
theorem zeroLocus_top : zeroLocus (⊤ : Ideal L) = ∅ := by
  ext P
  simp only [mem_zeroLocus_iff, top_le_iff, Set.mem_empty_iff_false, iff_false]
  exact P.2.ne_top

/-- `zeroLocus` sends arbitrary suprema of ideals to intersections. -/
theorem zeroLocus_iSup {ι : Sort*} (I : ι → Ideal L) :
    zeroLocus (⨆ i, I i) = ⋂ i, zeroLocus (I i) := by
  ext P; simp

/-- `zeroLocus` sends `sSup` of ideals to indexed intersections. -/
theorem zeroLocus_sSup (S : Set (Ideal L)) :
    zeroLocus (sSup S) = ⋂ I ∈ S, zeroLocus I := by
  ext P; simp

/-- `zeroLocus` sends binary joins of ideals to intersections. -/
theorem zeroLocus_sup (I J : Ideal L) :
    zeroLocus (I ⊔ J) = zeroLocus I ∩ zeroLocus J := by
  ext P; simp

/-- `zeroLocus` sends binary meets of ideals to unions in a distributive lattice. -/
theorem zeroLocus_inf (I J : Ideal L) :
    zeroLocus (I ⊓ J) = zeroLocus I ∪ zeroLocus J := by
  ext P
  simp only [mem_zeroLocus_iff, Set.mem_union]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (inf_le_left.trans) (inf_le_right.trans)⟩
  by_contra! hnot
  obtain ⟨x, hxI, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
  obtain ⟨y, hyJ, hyP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
  have hxy : x ⊓ y ∈ I ⊓ J := Ideal.mem_inf.mpr ⟨I.lower inf_le_left hxI, J.lower inf_le_right hyJ⟩
  rcases P.2.mem_or_mem (h hxy) with hx | hy
  · exact hxP hx
  · exact hyP hy

/-- The open complement of `⊥` is empty. -/
@[simp]
theorem openCompl_bot : openCompl (⊥ : Ideal L) = ∅ := by
  rw [openCompl_def, zeroLocus_bot, Set.compl_univ]

/-- The open complement of `⊤` is the whole spectrum. -/
@[simp]
theorem openCompl_top : openCompl (⊤ : Ideal L) = Set.univ := by
  rw [openCompl_def, zeroLocus_top, Set.compl_empty]

/-- `openCompl` sends arbitrary suprema of ideals to unions. -/
theorem openCompl_iSup {ι : Sort*} (I : ι → Ideal L) :
    openCompl (⨆ i, I i) = ⋃ i, openCompl (I i) := by
  rw [openCompl_def, zeroLocus_iSup, Set.compl_iInter]; rfl

/-- `openCompl` sends binary joins of ideals to unions. -/
theorem openCompl_sup (I J : Ideal L) :
    openCompl (I ⊔ J) = openCompl I ∪ openCompl J := by
  rw [openCompl_def, zeroLocus_sup, Set.compl_inter]; rfl

/-- `openCompl` sends binary meets of ideals to intersections. -/
theorem openCompl_inf (I J : Ideal L) :
    openCompl (I ⊓ J) = openCompl I ∩ openCompl J := by
  rw [openCompl_def, zeroLocus_inf, Set.compl_union]; rfl

/-- The basic open of `⊥` is empty. -/
@[simp]
theorem basicOpen_bot : basicOpen (⊥ : L) = ∅ := by
  rw [basicOpen_def, Ideal.principal_bot, openCompl_bot]

/-- The basic open of `⊤` is the whole spectrum. -/
@[simp]
theorem basicOpen_top : basicOpen (⊤ : L) = Set.univ := by
  rw [basicOpen_def, Ideal.principal_top, openCompl_top]

/-- The Stone topology on `PrimeIdealSpectrum L`, whose closed sets are precisely `zeroLocus I`
for `I : Ideal L`. -/
instance instTopologicalSpace : TopologicalSpace (PrimeIdealSpectrum L) :=
  TopologicalSpace.ofClosed (Set.range (zeroLocus (L := L)))
    ⟨⊤, zeroLocus_top⟩
    (fun Zs hZs ↦ by
      rw [Set.sInter_eq_iInter]
      choose f hf using fun i : Zs ↦ hZs i.2
      exact ⟨⨆ i : Zs, f i, by rw [zeroLocus_iSup]; exact Set.iInter_congr fun i ↦ hf i⟩)
    (by
      rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩
      exact ⟨I ⊓ J, zeroLocus_inf I J⟩)

/-- A subset of `PrimeIdealSpectrum L` is closed iff it equals `zeroLocus I` for some ideal `I`. -/
theorem isClosed_iff_exists_zeroLocus {Z : Set (PrimeIdealSpectrum L)} :
    IsClosed Z ↔ ∃ I : Ideal L, Z = zeroLocus I := by
  rw [← isOpen_compl_iff]
  change Zᶜᶜ ∈ Set.range (zeroLocus (L := L)) ↔ _
  simp only [compl_compl, Set.mem_range, @eq_comm _ Z]

/-- A subset of `PrimeIdealSpectrum L` is open iff it equals `openCompl I` for some ideal `I`. -/
theorem isOpen_iff_exists_openCompl {U : Set (PrimeIdealSpectrum L)} :
    IsOpen U ↔ ∃ I : Ideal L, U = openCompl I := by
  rw [← isClosed_compl_iff, isClosed_iff_exists_zeroLocus]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, by rw [openCompl_def, ← hI, compl_compl]⟩,
    fun ⟨I, hI⟩ ↦ ⟨I, by rw [hI, openCompl_def, compl_compl]⟩⟩

/-- Every zero locus `zeroLocus I` is closed in the Stone topology. -/
theorem isClosed_zeroLocus (I : Ideal L) : IsClosed (zeroLocus I) :=
  isClosed_iff_exists_zeroLocus.mpr ⟨I, rfl⟩

/-- Every open complement `openCompl I` is open in the Stone topology. -/
theorem isOpen_openCompl (I : Ideal L) : IsOpen (openCompl I) :=
  isOpen_iff_exists_openCompl.mpr ⟨I, rfl⟩

/-- Every basic open `basicOpen a` is open in the Stone topology. -/
theorem isOpen_basicOpen (a : L) : IsOpen (basicOpen a) :=
  isOpen_openCompl (Ideal.principal a)

/-- The family `{basicOpen a | a ∈ L}` forms a topological basis for the Stone topology on
`PrimeIdealSpectrum L`. -/
theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (L := L))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨a, rfl⟩; exact isOpen_basicOpen a) fun P U hPU hUopen ↦ ?_
  obtain ⟨I, rfl⟩ := isOpen_iff_exists_openCompl.mp hUopen
  rw [openCompl_eq_biUnion_basicOpen, Set.mem_iUnion₂] at hPU
  obtain ⟨a, haI, haP⟩ := hPU
  refine ⟨basicOpen a, ⟨a, rfl⟩, haP, ?_⟩
  rw [openCompl_eq_biUnion_basicOpen]
  exact Set.subset_biUnion_of_mem (u := fun x : L ↦ basicOpen x) haI

/-- The vanishing ideal `I_Id(T) = ⨅ P ∈ T, (P : Ideal L)` of a subset `T` of the spectrum. -/
@[expose] def vanishingIdeal (T : Set (PrimeIdealSpectrum L)) : Ideal L :=
  ⨅ P ∈ T, (P : Ideal L)

/-- Definitional unfolding of `PrimeIdealSpectrum.vanishingIdeal`. -/
theorem vanishingIdeal_def (T : Set (PrimeIdealSpectrum L)) :
    vanishingIdeal T = ⨅ P ∈ T, (P : Ideal L) := rfl

/-- Adjunction between `zeroLocus` and `vanishingIdeal`. -/
theorem le_vanishingIdeal_iff {I : Ideal L} {T : Set (PrimeIdealSpectrum L)} :
    I ≤ vanishingIdeal T ↔ T ⊆ zeroLocus I := by
  simp only [vanishingIdeal_def, le_iInf_iff, Set.subset_def, mem_zeroLocus_iff]

/-- The vanishing ideal of a singleton `{P}` is `P`. -/
@[simp]
theorem vanishingIdeal_singleton (P : PrimeIdealSpectrum L) :
    vanishingIdeal ({P} : Set (PrimeIdealSpectrum L)) = (P : Ideal L) := by
  simp [vanishingIdeal_def]

/-- The Stone closure of `T ⊆ PrimeIdealSpectrum L` is `zeroLocus (vanishingIdeal T)`. -/
theorem closure_eq_zeroLocus_vanishingIdeal (T : Set (PrimeIdealSpectrum L)) :
    closure T = zeroLocus (vanishingIdeal T) := by
  refine Set.Subset.antisymm
    ((isClosed_zeroLocus (vanishingIdeal T)).closure_subset_iff.mpr
      (le_vanishingIdeal_iff.mp le_rfl)) ?_
  obtain ⟨I, hI⟩ := isClosed_iff_exists_zeroLocus.mp (isClosed_closure (s := T))
  exact (zeroLocus_anti (le_vanishingIdeal_iff.mpr (hI ▸ subset_closure))).trans hI.symm.subset

/-- The Stone closure of a singleton `{P}` is `zeroLocus (P : Ideal L)`. -/
theorem closure_singleton (P : PrimeIdealSpectrum L) :
    closure ({P} : Set (PrimeIdealSpectrum L)) = zeroLocus (P : Ideal L) := by
  rw [closure_eq_zeroLocus_vanishingIdeal, vanishingIdeal_singleton]

end BoundedDistrib

end PrimeIdealSpectrum

end SpectrumDefs

section SeparationTheorem

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

private lemma isPrime_of_maximal_disjoint {I : Ideal L} {F : PFilter L} {P : Ideal L}
    (hIP : I ≤ P) (hPF : Disjoint (P : Set L) F)
    (hmax : ∀ J : Ideal L, I ≤ J ∧ Disjoint (J : Set L) F → P ≤ J → P = J) :
    P.IsPrime := by
  have hprop : P.IsProper := by
    obtain ⟨w, hw⟩ := F.nonempty
    exact Ideal.isProper_of_notMem (Set.disjoint_right.mp hPF hw)
  refine Ideal.IsPrime.of_mem_or_mem (I := P) fun {a b} hab ↦ ?_
  by_contra! hnot
  have hnot_in : ∀ c : L, c ∉ P → ∃ f ∈ F, f ∈ P ⊔ Ideal.principal c := by
    intro c hc
    have hlt : P < P ⊔ Ideal.principal c := Ideal.lt_sup_principal_of_notMem hc
    have hnotS :
        ¬ (I ≤ P ⊔ Ideal.principal c ∧ Disjoint ((P ⊔ Ideal.principal c : Ideal L) : Set L) F) :=
      fun hS ↦ hlt.ne (hmax _ hS le_sup_left)
    rw [not_and_or, Set.not_disjoint_iff] at hnotS
    rcases hnotS with hI | ⟨f, hfP, hfF⟩
    · exact (hI (hIP.trans le_sup_left)).elim
    · exact ⟨f, hfF, hfP⟩
  obtain ⟨f₁, hf₁F, hf₁P⟩ := hnot_in a hnot.1
  obtain ⟨f₂, hf₂F, hf₂P⟩ := hnot_in b hnot.2
  rw [Ideal.mem_sup] at hf₁P hf₂P
  obtain ⟨p₁, hp₁, q₁, hq₁, hf₁_le⟩ := hf₁P
  obtain ⟨p₂, hp₂, q₂, hq₂, hf₂_le⟩ := hf₂P
  rw [Ideal.mem_principal] at hq₁ hq₂
  have hfF : f₁ ⊓ f₂ ∈ F := PFilter.inf_mem hf₁F hf₂F
  have hle : f₁ ⊓ f₂ ≤ (p₁ ⊔ p₂) ⊔ (a ⊓ b) := by
    calc f₁ ⊓ f₂
        ≤ (p₁ ⊔ q₁) ⊓ (p₂ ⊔ q₂) := inf_le_inf hf₁_le hf₂_le
      _ ≤ ((p₁ ⊔ p₂) ⊔ a) ⊓ ((p₁ ⊔ p₂) ⊔ b) :=
          inf_le_inf (sup_le_sup le_sup_left hq₁) (sup_le_sup le_sup_right hq₂)
      _ = (p₁ ⊔ p₂) ⊔ (a ⊓ b) := (sup_inf_left (p₁ ⊔ p₂) a b).symm
  have hfP : f₁ ⊓ f₂ ∈ P := P.lower hle (Ideal.sup_mem (Ideal.sup_mem hp₁ hp₂) hab)
  exact Set.disjoint_left.mp hPF hfP hfF

omit [BoundedOrder L] in
private lemma exists_ideal_upperBound_of_isChain {C : Set (Ideal L)} (hC : IsChain (· ≤ ·) C)
    {J₀ : Ideal L} (hJ₀ : J₀ ∈ C) :
    ∃ M : Ideal L, (∀ J ∈ C, J ≤ M) ∧ ∀ x ∈ M, ∃ J ∈ C, x ∈ J := by
  let U : Set L := ⋃ J ∈ C, (J : Set L)
  have hU : IsIdeal U :=
    { IsLowerSet := fun {x y} hxy hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨J, hJC, hyJ⟩
        exact Set.mem_iUnion₂.mpr ⟨J, hJC, J.lower hxy hyJ⟩
      Nonempty := by
        obtain ⟨x, hx⟩ := J₀.nonempty
        exact ⟨x, Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, hx⟩⟩
      Directed := fun x hx y hy ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨J₁, hJ₁, hx₁⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨J₂, hJ₂, hy₂⟩
        rcases hC.total hJ₁ hJ₂ with h12 | h21
        · exact ⟨x ⊔ y, Set.mem_iUnion₂.mpr ⟨J₂, hJ₂, Ideal.sup_mem (h12 hx₁) hy₂⟩,
            le_sup_left, le_sup_right⟩
        · exact ⟨x ⊔ y, Set.mem_iUnion₂.mpr ⟨J₁, hJ₁, Ideal.sup_mem hx₁ (h21 hy₂)⟩,
            le_sup_left, le_sup_right⟩ }
  exact ⟨hU.toIdeal, fun J hJC x hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJC, hx⟩,
    fun x hx ↦ by simpa using Set.mem_iUnion₂.mp hx⟩

/-- **Prime Ideal Separation Theorem** (Stone's theorem): in a bounded distributive lattice `L`,
any ideal `I` and filter `F` that are disjoint can be separated by a prime ideal `P` containing `I`
and disjoint from `F`. -/
theorem Ideal.exists_prime_le_disjoint {I : Ideal L} {F : PFilter L}
    (hdisj : Disjoint (I : Set L) F) :
    ∃ P : PrimeIdealSpectrum L, I ≤ P ∧ Disjoint (P : Set L) F := by
  let S : Set (Ideal L) := {J : Ideal L | I ≤ J ∧ Disjoint (J : Set L) F}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ J₀ ∈ C, ∃ ub ∈ S, ∀ J ∈ C, J ≤ ub := by
    intro C hCS hC J₀ hJ₀
    obtain ⟨M, hMub, hMmem⟩ := exists_ideal_upperBound_of_isChain hC hJ₀
    refine ⟨M, ⟨(hCS hJ₀).1.trans (hMub J₀ hJ₀), ?_⟩, hMub⟩
    rw [Set.disjoint_left]
    intro x hxM hxF
    rcases hMmem x hxM with ⟨J, hJC, hxJ⟩
    exact Set.disjoint_left.mp (hCS hJC).2 hxJ hxF
  obtain ⟨P, -, ⟨hIP, hPF⟩, hmax⟩ := zorn_le_nonempty₀ S hchain I ⟨le_rfl, hdisj⟩
  exact ⟨⟨P, isPrime_of_maximal_disjoint hIP hPF fun J hJS hPJ ↦
    le_antisymm hPJ fun x hx ↦ hmax hJS hPJ hx⟩, hIP, hPF⟩

omit [BoundedOrder L] in
private lemma disjoint_principal_pfilter_of_notMem {I : Ideal L} {x : L} (hx : x ∉ I) :
    Disjoint (I : Set L) (PFilter.principal x) := by
  rw [Set.disjoint_left]
  intro y hyI hyF
  rw [SetLike.mem_coe, PFilter.mem_principal] at hyF
  exact hx (I.lower hyF hyI)

/-- Every ideal `I` of a bounded distributive lattice `L` is the intersection of all prime ideals
containing `I`. -/
theorem Ideal.eq_sInf_prime (I : Ideal L) :
    I = sInf {P : Ideal L | P.IsPrime ∧ I ≤ P} := by
  refine le_antisymm (le_sInf fun _ hP ↦ hP.2) fun x hx ↦ ?_
  by_contra hxI
  obtain ⟨P, hIP, hPF⟩ := Ideal.exists_prime_le_disjoint (disjoint_principal_pfilter_of_notMem hxI)
  have hxP : x ∈ (P : Ideal L) :=
    (Ideal.mem_sInf.mp hx) (P : Ideal L) ⟨P.2, hIP⟩
  exact Set.disjoint_left.mp hPF hxP (PFilter.mem_principal.mpr le_rfl)

/-- Every proper ideal `I` of a bounded distributive lattice `L` is contained in a maximal
ideal. -/
theorem Ideal.exists_le_maximal {I : Ideal L} (hI : I.IsProper) :
    ∃ M : Ideal L, M.IsMaximal ∧ I ≤ M := by
  let S : Set (Ideal L) := {J : Ideal L | I ≤ J ∧ J.IsProper}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ J₀ ∈ C, ∃ ub ∈ S, ∀ J ∈ C, J ≤ ub := by
    intro C hCS hC J₀ hJ₀
    obtain ⟨M, hMub, hMmem⟩ := exists_ideal_upperBound_of_isChain hC hJ₀
    have hMprop : M.IsProper := by
      rw [Ideal.isProper_iff_top_notMem]
      intro htop
      rcases hMmem ⊤ htop with ⟨J, hJC, htopJ⟩
      exact (hCS hJC).2.top_notMem htopJ
    exact ⟨M, ⟨(hCS hJ₀).1.trans (hMub J₀ hJ₀), hMprop⟩, hMub⟩
  obtain ⟨M, -, ⟨hIM, hMprop⟩, hmax⟩ := zorn_le_nonempty₀ S hchain I ⟨le_rfl, hI⟩
  refine ⟨M, { hMprop with maximal_proper := fun J hMJ ↦ ?_ }, hIM⟩
  by_contra hne
  exact hMJ.not_ge fun x hx ↦ hmax ⟨hIM.trans hMJ.le, ⟨hne⟩⟩ hMJ.le hx

end SeparationTheorem

section SpectralProperties

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

private lemma basicOpen_subset_iUnion_finset_of_subset_iUnion {a : L} {S : Set L}
    (hcov : PrimeIdealSpectrum.basicOpen a ⊆ ⋃ b ∈ S, PrimeIdealSpectrum.basicOpen b) :
    ∃ s : Finset L, (s : Set L) ⊆ S ∧
      PrimeIdealSpectrum.basicOpen a ⊆ ⋃ b ∈ s, PrimeIdealSpectrum.basicOpen b := by
  classical
  let K : Set L := {x : L | ∃ s : Finset L, (s : Set L) ⊆ S ∧ x ≤ s.sup id}
  have hK : IsIdeal K :=
    { IsLowerSet := fun {x y} hxy ⟨s, hsS, hys⟩ ↦ ⟨s, hsS, hxy.trans hys⟩
      Nonempty := ⟨⊥, ∅, by simp⟩
      Directed := fun x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩ ↦ by
        refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, Finset.coe_union s₁ s₂ ▸ Set.union_subset hs₁ hs₂, ?_⟩,
          le_sup_left, le_sup_right⟩
        exact sup_le (hx.trans (Finset.sup_mono Finset.subset_union_left))
          (hy.trans (Finset.sup_mono Finset.subset_union_right)) }
  have haK : a ∈ K := by
    by_contra haK
    have hdisj : Disjoint ((hK.toIdeal : Ideal L) : Set L) (PFilter.principal a) :=
      disjoint_principal_pfilter_of_notMem (I := hK.toIdeal) haK
    obtain ⟨P, hKP, hPF⟩ := Ideal.exists_prime_le_disjoint hdisj
    have hPa : P ∈ PrimeIdealSpectrum.basicOpen a := by
      rw [PrimeIdealSpectrum.mem_basicOpen_iff]
      exact Set.disjoint_right.mp hPF (PFilter.mem_principal.mpr le_rfl)
    rcases Set.mem_iUnion₂.mp (hcov hPa) with ⟨b, hbS, hPb⟩
    rw [PrimeIdealSpectrum.mem_basicOpen_iff] at hPb
    have hbK : b ∈ hK.toIdeal := ⟨{b}, by simpa using hbS, by simp⟩
    exact hPb (hKP hbK)
  obtain ⟨s, hsS, has⟩ := haK
  refine ⟨s, hsS, fun P hPa ↦ ?_⟩
  rw [PrimeIdealSpectrum.mem_basicOpen_iff] at hPa
  have hsup : s.sup id ∉ (P : Ideal L) := fun hmem ↦ hPa (P.1.lower has hmem)
  rw [Ideal.finsetSup_mem_iff] at hsup
  push Not at hsup
  obtain ⟨b, hbs, hbP⟩ := hsup
  exact Set.mem_iUnion₂.mpr ⟨b, hbs, PrimeIdealSpectrum.mem_basicOpen_iff.mpr hbP⟩

namespace PrimeIdealSpectrum

/-- Every basic open `basicOpen a` in `PrimeIdealSpectrum L` is quasi-compact. -/
theorem isCompact_basicOpen (a : L) : IsCompact (basicOpen a) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hcov ↦ ?_
  let S : Set L := {b : L | ∃ i : ι, basicOpen b ⊆ U i}
  have hScov : basicOpen a ⊆ ⋃ b ∈ S, basicOpen b := by
    intro P hPa
    rcases Set.mem_iUnion.mp (hcov hPa) with ⟨i, hPU⟩
    obtain ⟨_, ⟨b, rfl⟩, hPb, hbU⟩ :=
      isTopologicalBasis_basicOpen.exists_subset_of_mem_open hPU (hUopen i)
    exact Set.mem_iUnion₂.mpr ⟨b, ⟨i, hbU⟩, hPb⟩
  obtain ⟨s, hsS, hscov⟩ := basicOpen_subset_iUnion_finset_of_subset_iUnion hScov
  choose idx hidx using fun b : s ↦ hsS b.2
  classical
  refine ⟨s.attach.image idx, fun P hPa ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hscov hPa) with ⟨b, hbs, hPb⟩
  rw [Set.mem_iUnion₂]
  exact ⟨idx ⟨b, hbs⟩, Finset.mem_image_of_mem idx (Finset.mem_attach s ⟨b, hbs⟩),
    hidx ⟨b, hbs⟩ hPb⟩

/-- `PrimeIdealSpectrum L` is quasi-compact. -/
instance instCompactSpace : CompactSpace (PrimeIdealSpectrum L) where
  isCompact_univ := by
    rw [← basicOpen_top]
    exact isCompact_basicOpen ⊤

/-- `PrimeIdealSpectrum L` is a $T_0$ topological space. -/
instance instT0Space : T0Space (PrimeIdealSpectrum L) where
  t0 P Q hPQ := by
    rw [inseparable_iff_closure_eq, closure_singleton, closure_singleton] at hPQ
    ext1
    refine le_antisymm ?_ ?_
    · have hQ : Q ∈ zeroLocus (Q : Ideal L) := mem_zeroLocus_iff.mpr le_rfl
      rwa [← hPQ, mem_zeroLocus_iff] at hQ
    · have hP : P ∈ zeroLocus (P : Ideal L) := mem_zeroLocus_iff.mpr le_rfl
      rwa [hPQ, mem_zeroLocus_iff] at hP

/-- `PrimeIdealSpectrum L` is a prespectral space. -/
instance instPrespectralSpace : PrespectralSpace (PrimeIdealSpectrum L) :=
  PrespectralSpace.of_isTopologicalBasis' isTopologicalBasis_basicOpen isCompact_basicOpen

/-- `PrimeIdealSpectrum L` is quasi-separated. -/
instance instQuasiSeparatedSpace : QuasiSeparatedSpace (PrimeIdealSpectrum L) :=
  QuasiSeparatedSpace.of_isTopologicalBasis isTopologicalBasis_basicOpen fun a b ↦ by
    rw [← basicOpen_inf]
    exact isCompact_basicOpen (a ⊓ b)

/-- `PrimeIdealSpectrum L` is quasi-sober. -/
instance instQuasiSober : QuasiSober (PrimeIdealSpectrum L) where
  sober {Z} hZirr hZcl := by
    let P : Ideal L := vanishingIdeal Z
    have hPprop : P.IsProper := by
      obtain ⟨Q, hQZ⟩ := hZirr.1
      refine Ideal.isProper_of_notMem (p := ⊤) fun htop ↦ Q.2.toIsProper.top_notMem ?_
      exact (le_vanishingIdeal_iff.mp le_rfl hQZ) htop
    have hPprime : P.IsPrime := by
      refine Ideal.IsPrime.of_mem_or_mem fun {a b} hab ↦ ?_
      by_contra! hnot
      have hnonempty : ∀ c : L, c ∉ P → (Z ∩ basicOpen c).Nonempty := fun c hc ↦ by
        have hnotc : ¬ Ideal.principal c ≤ vanishingIdeal Z := fun hle ↦
          hc (hle Ideal.mem_principal_self)
        rw [le_vanishingIdeal_iff, Set.not_subset] at hnotc
        obtain ⟨Q, hQZ, hQnot⟩ := hnotc
        rw [mem_zeroLocus_iff, Ideal.principal_le_iff] at hQnot
        exact ⟨Q, hQZ, mem_basicOpen_iff.mpr hQnot⟩
      obtain ⟨Q, hQZ, hQa, hQb⟩ := hZirr.2 (basicOpen a) (basicOpen b)
        (isOpen_basicOpen a) (isOpen_basicOpen b) (hnonempty a hnot.1) (hnonempty b hnot.2)
      have hQab : Q ∈ basicOpen (a ⊓ b) := by
        rw [basicOpen_inf]
        exact ⟨hQa, hQb⟩
      rw [mem_basicOpen_iff] at hQab
      exact hQab ((le_vanishingIdeal_iff.mp le_rfl hQZ) hab)
    refine ⟨⟨P, hPprime⟩, ?_⟩
    rw [isGenericPoint_def, closure_singleton, coe_mk, ← closure_eq_zeroLocus_vanishingIdeal,
      hZcl.closure_eq]

/-- **Stone Spectrality Theorem**: `PrimeIdealSpectrum L` is a spectral space for every bounded
distributive lattice `L`. -/
instance instSpectralSpace : SpectralSpace (PrimeIdealSpectrum L) where

end PrimeIdealSpectrum

end SpectralProperties

section MaxSpectrum

/-- The maximal ideal spectrum `Max_Id(L)` of a preorder (in particular, a bounded distributive
lattice) `L`, consisting of all maximal order ideals of `L`. -/
abbrev MaxIdealSpectrum (L : Type u) [Preorder L] : Type u :=
  {M : Ideal L // M.IsMaximal}

namespace MaxIdealSpectrum

section Distrib

variable {L : Type u} [DistribLattice L]

/-- Canonical injection from `MaxIdealSpectrum L` into `PrimeIdealSpectrum L`. -/
@[expose] def toPrimeIdealSpectrum (M : MaxIdealSpectrum L) : PrimeIdealSpectrum L :=
  ⟨M.1, M.2.isPrime⟩

/-- Definitional unfolding of `MaxIdealSpectrum.toPrimeIdealSpectrum`. -/
theorem toPrimeIdealSpectrum_def :
    (toPrimeIdealSpectrum : MaxIdealSpectrum L → PrimeIdealSpectrum L) =
      fun M ↦ ⟨M.1, M.2.isPrime⟩ := rfl

/-- Underlying ideal of `toPrimeIdealSpectrum M`. -/
@[simp, grind =]
theorem coe_toPrimeIdealSpectrum (M : MaxIdealSpectrum L) :
    ((toPrimeIdealSpectrum M : PrimeIdealSpectrum L) : Ideal L) = M.1 := rfl

/-- `MaxIdealSpectrum.toPrimeIdealSpectrum` is injective. -/
theorem toPrimeIdealSpectrum_injective :
    Function.Injective (toPrimeIdealSpectrum (L := L)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun P : PrimeIdealSpectrum L ↦ (P : Ideal L)) h)

end Distrib

section BoundedDistrib

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Subspace Stone topology on `MaxIdealSpectrum L` induced from `PrimeIdealSpectrum L`. -/
instance instTopologicalSpace : TopologicalSpace (MaxIdealSpectrum L) :=
  TopologicalSpace.induced toPrimeIdealSpectrum inferInstance

/-- `MaxIdealSpectrum L` is a $T_1$ topological space. -/
instance instT1Space : T1Space (MaxIdealSpectrum L) where
  t1 M := by
    rw [isClosed_induced_iff]
    refine ⟨PrimeIdealSpectrum.zeroLocus M.1, PrimeIdealSpectrum.isClosed_zeroLocus M.1, ?_⟩
    ext N
    simp only [Set.mem_preimage, PrimeIdealSpectrum.mem_zeroLocus_iff, coe_toPrimeIdealSpectrum,
      Set.mem_singleton_iff]
    refine ⟨fun hMN ↦ Subtype.ext ?_, fun h ↦ h ▸ le_rfl⟩
    by_contra hne
    have hlt : M.1 < N.1 := lt_of_le_of_ne hMN (Ne.symm hne)
    exact N.2.ne_univ (M.2.maximal_proper hlt)

/-- `MaxIdealSpectrum L` is quasi-compact in the induced Stone topology. -/
instance instCompactSpace : CompactSpace (MaxIdealSpectrum L) := by
  refine isCompact_univ_iff.mp <|
    isCompact_iff_finite_subfamily_closed.mpr fun {ι} F hFcl hFfin ↦ ?_
  have hex : ∀ i : ι, ∃ I : Ideal L,
      F i = toPrimeIdealSpectrum ⁻¹' PrimeIdealSpectrum.zeroLocus I :=
    fun i ↦ by
      obtain ⟨Z, hZcl, hZeq⟩ := isClosed_induced_iff.mp (hFcl i)
      obtain ⟨I, rfl⟩ := PrimeIdealSpectrum.isClosed_iff_exists_zeroLocus.mp hZcl
      exact ⟨I, hZeq.symm⟩
  choose I hI using hex
  by_cases htop : (⨆ i, I i) = ⊤
  · let K : Set L := {x : L | ∃ s : Finset ι, x ∈ ⨆ i ∈ s, I i}
    have hK : IsIdeal K :=
      { IsLowerSet := fun {x y} hxy ⟨s, hs⟩ ↦ ⟨s, (⨆ i ∈ s, I i).lower hxy hs⟩
        Nonempty := ⟨⊥, ∅, (⨆ i ∈ (∅ : Finset ι), I i).bot_mem⟩
        Directed := fun x ⟨s₁, hx⟩ y ⟨s₂, hy⟩ ↦ by
          classical
          refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, Ideal.sup_mem ?_ ?_⟩, le_sup_left, le_sup_right⟩
          · exact Ideal.mem_of_mem_of_le hx
              (iSup₂_mono' fun i hi ↦ ⟨i, Finset.mem_union_left _ hi, le_rfl⟩)
          · exact Ideal.mem_of_mem_of_le hy
              (iSup₂_mono' fun i hi ↦ ⟨i, Finset.mem_union_right _ hi, le_rfl⟩) }
    have hleK : (⨆ i, I i) ≤ hK.toIdeal := iSup_le fun i x hx ↦ ⟨{i}, by simpa using hx⟩
    have htopK : (⊤ : L) ∈ K := hleK (htop ▸ trivial)
    obtain ⟨s, hs⟩ := htopK
    refine ⟨s, Set.disjoint_left.mpr fun M _ hM ↦ ?_⟩
    rw [Set.mem_iInter₂] at hM
    have hMle : (⨆ i ∈ s, I i) ≤ M.1 := iSup₂_le fun i hi ↦ by
      have hMi : M ∈ F i := hM i hi
      rw [hI i, Set.mem_preimage, PrimeIdealSpectrum.mem_zeroLocus_iff,
        coe_toPrimeIdealSpectrum] at hMi
      exact hMi
    exact M.2.top_notMem (hMle hs)
  · obtain ⟨M, hMmax, hIle⟩ := Ideal.exists_le_maximal (Ideal.isProper_of_ne_top htop)
    refine (Set.disjoint_left.mp hFfin (Set.mem_univ (⟨M, hMmax⟩ : MaxIdealSpectrum L)) ?_).elim
    refine Set.mem_iInter.mpr fun i ↦ ?_
    rw [hI i, Set.mem_preimage, PrimeIdealSpectrum.mem_zeroLocus_iff, coe_toPrimeIdealSpectrum]
    exact (le_iSup I i).trans hIle

end BoundedDistrib

end MaxIdealSpectrum

end MaxSpectrum

section AnnihilatorsAndSpeed

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- The annihilator ideal `ann(I) = {x ∈ L | ∀ y ∈ I, x ⊓ y = ⊥}` of an ideal `I : Ideal L`. -/
@[expose] def Ideal.ann (I : Ideal L) : Ideal L where
  carrier := {x : L | ∀ y ∈ I, x ⊓ y = ⊥}
  lower' {x₁ x₂} hx hx₂ y hy := le_bot_iff.mp ((inf_le_inf_right y hx).trans (hx₂ y hy).le)
  nonempty' := ⟨⊥, fun y _ ↦ bot_inf_eq y⟩
  directed' x₁ hx₁ x₂ hx₂ :=
    ⟨x₁ ⊔ x₂, fun y hy ↦ by rw [inf_sup_right, hx₁ y hy, hx₂ y hy, bot_sup_eq],
      le_sup_left, le_sup_right⟩

/-- Definitional unfolding of `Order.Ideal.ann`. -/
theorem Ideal.ann_def (I : Ideal L) : (I.ann : Set L) = {x : L | ∀ y ∈ I, x ⊓ y = ⊥} := rfl

/-- Membership criterion for `Order.Ideal.ann`. -/
@[simp, grind =]
theorem Ideal.mem_ann_iff {I : Ideal L} {x : L} : x ∈ I.ann ↔ ∀ y ∈ I, x ⊓ y = ⊥ := Iff.rfl

/-- `Order.Ideal.ann` is antitone. -/
theorem Ideal.ann_anti : Antitone (Ideal.ann (L := L)) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

/-- `Order.Ideal.ann` sends binary joins of ideals to intersections. -/
theorem Ideal.ann_sup (I J : Ideal L) : (I ⊔ J).ann = I.ann ⊓ J.ann := by
  refine le_antisymm (le_inf (Ideal.ann_anti le_sup_left) (Ideal.ann_anti le_sup_right)) ?_
  intro x hx y hy
  rw [Ideal.mem_inf, Ideal.mem_ann_iff, Ideal.mem_ann_iff] at hx
  rw [Ideal.mem_sup] at hy
  rcases hy with ⟨a, ha, b, hb, hy_le⟩
  exact le_bot_iff.mp ((inf_le_inf_left x hy_le).trans
    (by rw [inf_sup_left, hx.1 a ha, hx.2 b hb, bot_sup_eq]))

/-- The annihilator of `⊥` is `⊤`. -/
@[simp]
theorem Ideal.ann_bot : (⊥ : Ideal L).ann = ⊤ := by
  ext x
  simp only [Ideal.mem_ann_iff, ← Ideal.principal_bot, Ideal.mem_principal, le_bot_iff,
    SetLike.mem_coe, Ideal.coe_top, Set.mem_univ, iff_true]
  rintro y rfl
  exact inf_bot_eq x

/-- The annihilator of `⊤` is `⊥`. -/
@[simp]
theorem Ideal.ann_top : (⊤ : Ideal L).ann = ⊥ := by
  ext x
  change (∀ y ∈ (⊤ : Ideal L), x ⊓ y = ⊥) ↔ x ∈ (⊥ : Ideal L)
  rw [← Ideal.principal_bot, Ideal.mem_principal, le_bot_iff]
  exact ⟨fun h ↦ by simpa using h ⊤ trivial, fun h y _ ↦ by simp [h]⟩

/-- The element annihilator ideal `ann(x) = {y ∈ L | y ⊓ x = ⊥}` of `x : L`. -/
@[expose] def ann (x : L) : Ideal L where
  carrier := {y : L | y ⊓ x = ⊥}
  lower' {y₁ y₂} hy hy₂ := le_bot_iff.mp ((inf_le_inf_right x hy).trans hy₂.le)
  nonempty' := ⟨⊥, bot_inf_eq x⟩
  directed' y₁ hy₁ y₂ hy₂ :=
    ⟨y₁ ⊔ y₂, by dsimp; rw [inf_sup_right, hy₁, hy₂, bot_sup_eq], le_sup_left, le_sup_right⟩

/-- Definitional unfolding of `Order.ann`. -/
theorem ann_def (x : L) : (ann x : Set L) = {y : L | y ⊓ x = ⊥} := rfl

/-- Membership criterion for `Order.ann`. -/
@[simp, grind =]
theorem mem_ann_iff {x y : L} : y ∈ ann x ↔ y ⊓ x = ⊥ := Iff.rfl

/-- `Order.ann` is antitone. -/
theorem ann_anti : Antitone (ann (L := L)) := by
  intro x₁ x₂ hx y hy
  rw [mem_ann_iff] at hy ⊢
  exact le_bot_iff.mp ((inf_le_inf_left y hx).trans hy.le)

/-- `Order.ann x` equals the ideal annihilator `(Ideal.principal x).ann`. -/
theorem ann_eq_ann_principal (x : L) : ann x = (Ideal.principal x).ann := by
  ext y
  simp only [SetLike.mem_coe, mem_ann_iff, Ideal.mem_ann_iff, Ideal.mem_principal]
  exact ⟨fun h z hz ↦ le_bot_iff.mp ((inf_le_inf_left y hz).trans h.le), fun h ↦ h x le_rfl⟩

/-- `Order.ann` sends binary joins to intersections of ideals. -/
theorem ann_sup (x y : L) : ann (x ⊔ y) = ann x ⊓ ann y := by
  have hsup : Ideal.principal (x ⊔ y) = Ideal.principal x ⊔ Ideal.principal y := by
    refine le_antisymm (Ideal.principal_le_iff.mpr (Ideal.sup_mem
      ((le_sup_left : Ideal.principal x ≤ Ideal.principal x ⊔ Ideal.principal y)
        Ideal.mem_principal_self)
      ((le_sup_right : Ideal.principal y ≤ Ideal.principal x ⊔ Ideal.principal y)
        Ideal.mem_principal_self))) ?_
    exact sup_le (Ideal.principal_le_iff.mpr (Ideal.mem_principal.mpr le_sup_left))
      (Ideal.principal_le_iff.mpr (Ideal.mem_principal.mpr le_sup_right))
  rw [ann_eq_ann_principal, hsup, Ideal.ann_sup, ← ann_eq_ann_principal, ← ann_eq_ann_principal]

/-- The element annihilator of `⊥` is `⊤`. -/
@[simp]
theorem ann_bot : ann (⊥ : L) = ⊤ := by
  rw [ann_eq_ann_principal, Ideal.principal_bot, Ideal.ann_bot]

/-- The element annihilator of `⊤` is `⊥`. -/
@[simp]
theorem ann_top : ann (⊤ : L) = ⊥ := by
  rw [ann_eq_ann_principal, Ideal.principal_top, Ideal.ann_top]

namespace PrimeIdealSpectrum

private lemma mem_of_ann_not_le {P : PrimeIdealSpectrum L} {x : L}
    (h : ¬ ann x ≤ (P : Ideal L)) : x ∈ (P : Ideal L) := by
  obtain ⟨y, hyann, hyP⟩ := IsConcreteLE.not_le_iff_exists.mp h
  have hyx : y ⊓ x ∈ (P : Ideal L) := by
    rw [mem_ann_iff.mp hyann]
    exact P.1.bot_mem
  rcases P.2.mem_or_mem hyx with hy | hx
  · exact (hyP hy).elim
  · exact hx

/-- **Speed's Lemma** (universal form): a prime ideal `P` of a bounded distributive lattice `L` is
minimal in `PrimeIdealSpectrum L` iff `¬ ann x ≤ P` for every `x ∈ P`. -/
theorem isMinimalPrime_iff_forall_ann_not_le (P : PrimeIdealSpectrum L) :
    IsMin P ↔ ∀ x ∈ (P : Ideal L), ¬ ann x ≤ (P : Ideal L) := by
  refine ⟨fun hmin x hxP hann ↦ ?_, fun h Q hQP x hxP ↦ ?_⟩
  · let Fset : Set L := {z : L | ∃ y ∉ (P : Ideal L), y ⊓ x ≤ z}
    have hF : IsPFilter Fset :=
      IsPFilter.of_def
        ⟨⊤, ⊤, P.2.toIsProper.top_notMem, le_top⟩
        (fun z₁ ⟨y₁, hy₁, hz₁⟩ z₂ ⟨y₂, hy₂, hz₂⟩ ↦ by
          refine ⟨z₁ ⊓ z₂, ⟨y₁ ⊓ y₂, fun hmem ↦ ?_, ?_⟩, inf_le_left, inf_le_right⟩
          · rcases P.2.mem_or_mem hmem with h1 | h2
            · exact hy₁ h1
            · exact hy₂ h2
          · calc (y₁ ⊓ y₂) ⊓ x = (y₁ ⊓ x) ⊓ (y₂ ⊓ x) := by ac_rfl
              _ ≤ z₁ ⊓ z₂ := inf_le_inf hz₁ hz₂)
        (fun {z₁ z₂} hle ⟨y, hy, hz₁⟩ ↦ ⟨y, hy, hz₁.trans hle⟩)
    have hdisj : Disjoint ((⊥ : Ideal L) : Set L) hF.toPFilter := by
      rw [Set.disjoint_left]
      intro z hzbot hzF
      rw [SetLike.mem_coe, ← Ideal.principal_bot, Ideal.mem_principal, le_bot_iff] at hzbot
      subst hzbot
      rcases hzF with ⟨y, hyP, hyx⟩
      exact hyP (hann (mem_ann_iff.mpr (le_bot_iff.mp hyx)))
    obtain ⟨Q, _, hQF⟩ := Ideal.exists_prime_le_disjoint hdisj
    have hQP : Q ≤ P := by
      intro y hyQ
      by_contra hyP
      exact Set.disjoint_left.mp hQF hyQ ⟨y, hyP, inf_le_left⟩
    have hxQ : x ∉ (Q : Ideal L) := fun hxQ ↦
      Set.disjoint_left.mp hQF hxQ ⟨⊤, P.2.toIsProper.top_notMem, (top_inf_eq x).le⟩
    exact hxQ (hmin hQP hxP)
  · exact mem_of_ann_not_le fun hle ↦ h x hxP (hle.trans hQP)

/-- **Speed's Lemma** (biconditional form): `P : PrimeIdealSpectrum L` is minimal iff
`x ∈ P ↔ ¬ ann x ≤ P` holds for all `x : L`. -/
theorem isMinimalPrime_iff_mem_iff_ann_not_le (P : PrimeIdealSpectrum L) :
    IsMin P ↔ ∀ x : L, x ∈ (P : Ideal L) ↔ ¬ ann x ≤ (P : Ideal L) := by
  rw [isMinimalPrime_iff_forall_ann_not_le]
  exact ⟨fun h x ↦ ⟨h x, mem_of_ann_not_le⟩, fun h x hx ↦ (h x).mp hx⟩

end PrimeIdealSpectrum

end AnnihilatorsAndSpeed

section MinSpectrum

/-- The minimal prime ideal spectrum `Min_Id(L)` of a preorder (in particular, a bounded
distributive lattice) `L`, consisting of all minimal prime ideals of `L`. -/
abbrev MinIdealSpectrum (L : Type u) [Preorder L] : Type u :=
  {P : PrimeIdealSpectrum L // IsMin P}

namespace MinIdealSpectrum

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Subspace Stone topology on `MinIdealSpectrum L` induced from `PrimeIdealSpectrum L`. -/
instance instTopologicalSpace : TopologicalSpace (MinIdealSpectrum L) :=
  TopologicalSpace.induced Subtype.val inferInstance

/-- On `MinIdealSpectrum L`, the preimage of `PrimeIdealSpectrum.basicOpen x` coincides with the
preimage of `PrimeIdealSpectrum.zeroLocus (Order.ann x)`. -/
theorem basicOpen_eq_zeroLocus_ann (x : L) :
    (Subtype.val ⁻¹' PrimeIdealSpectrum.basicOpen x : Set (MinIdealSpectrum L)) =
      Subtype.val ⁻¹' PrimeIdealSpectrum.zeroLocus (ann x) := by
  ext P
  have hmin := (PrimeIdealSpectrum.isMinimalPrime_iff_mem_iff_ann_not_le P.1).mp P.2 x
  rw [Set.mem_preimage, Set.mem_preimage, PrimeIdealSpectrum.mem_basicOpen_iff,
    PrimeIdealSpectrum.mem_zeroLocus_iff, hmin, not_not]

/-- Every basic open preimage `Subtype.val ⁻¹' PrimeIdealSpectrum.basicOpen x` is clopen in
`MinIdealSpectrum L`. -/
theorem isClopen_preimage_basicOpen (x : L) :
    IsClopen (Subtype.val ⁻¹' PrimeIdealSpectrum.basicOpen x : Set (MinIdealSpectrum L)) := by
  refine ⟨?_, (PrimeIdealSpectrum.isOpen_basicOpen x).preimage continuous_subtype_val⟩
  rw [basicOpen_eq_zeroLocus_ann]
  exact (PrimeIdealSpectrum.isClosed_zeroLocus (ann x)).preimage continuous_subtype_val

/-- `MinIdealSpectrum L` is a zero-dimensional topological space (`ZeroDimensionalSpace`). -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace (MinIdealSpectrum L) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (u := Set.preimage Subtype.val '' Set.range PrimeIdealSpectrum.basicOpen)
    (by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact isClopen_preimage_basicOpen x)
    ((Topology.IsInducing.subtypeVal
        (t := {P : PrimeIdealSpectrum L | IsMin P})).isTopologicalBasis
      PrimeIdealSpectrum.isTopologicalBasis_basicOpen)

/-- `MinIdealSpectrum L` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space : T2Space (MinIdealSpectrum L) where
  t2 P Q hPQ := by
    have _ : T0Space (MinIdealSpectrum L) := (Topology.IsEmbedding.subtypeVal).t0Space
    have hnot : ¬ Inseparable P Q := fun hins ↦ hPQ hins.eq
    rw [inseparable_iff_forall_isOpen, not_forall] at hnot
    obtain ⟨U, hU⟩ := hnot
    rw [not_forall] at hU
    obtain ⟨hUopen, hiff⟩ := hU
    have hsep : ∀ {A B : MinIdealSpectrum L}, A ∈ U → B ∉ U →
        ∃ u v, IsOpen u ∧ IsOpen v ∧ A ∈ u ∧ B ∈ v ∧ Disjoint u v := fun hAU hBU ↦ by
      obtain ⟨V, hVclopen, hAV, hVU⟩ := exists_isClopen_mem_of_isOpen hUopen hAU
      exact ⟨V, Vᶜ, hVclopen.isOpen, hVclopen.isClosed.isOpen_compl, hAV,
        fun hBV ↦ hBU (hVU hBV), disjoint_compl_right⟩
    by_cases hPU : P ∈ U
    · exact hsep hPU fun hQU ↦ hiff (iff_of_true hPU hQU)
    · have hQU : Q ∈ U := by_contra fun hQU ↦ hiff (iff_of_false hPU hQU)
      obtain ⟨u, v, hu, hv, hQu, hPv, hdisj⟩ := hsep hQU hPU
      exact ⟨v, u, hv, hu, hPv, hQu, hdisj.symm⟩

end MinIdealSpectrum

end MinSpectrum

section BooleanCenter

/-- The Boolean center of a bounded lattice `L`, consisting of all complemented elements of `L`. -/
abbrev BooleanCenter (L : Type u) [Lattice L] [BoundedOrder L] : Type u :=
  {x : L // IsComplemented x}

namespace BooleanCenter

section Lattice

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- Coercion from `BooleanCenter L` to the ambient lattice `L`. -/
instance instCoeOut : CoeOut (BooleanCenter L) L where
  coe x := x.1

/-- Two elements of `BooleanCenter L` are equal iff their underlying lattice elements are equal. -/
@[ext]
theorem ext {x y : BooleanCenter L} (h : (x : L) = y) : x = y :=
  Subtype.ext h

instance instPartialOrder : PartialOrder (BooleanCenter L) :=
  Subtype.partialOrder _

instance instBoundedOrder : BoundedOrder (BooleanCenter L) where
  top := ⟨⊤, isComplemented_top⟩
  le_top _ := le_top
  bot := ⟨⊥, isComplemented_bot⟩
  bot_le _ := bot_le

/-- Coercion of `⊥ : BooleanCenter L` to `L` is `⊥`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : BooleanCenter L) : L) = ⊥ := rfl

/-- Coercion of `⊤ : BooleanCenter L` to `L` is `⊤`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : BooleanCenter L) : L) = ⊤ := rfl

end Lattice

section Distrib

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

instance instSemilatticeSup : SemilatticeSup (BooleanCenter L) where
  sup x y := ⟨x.1 ⊔ y.1, x.2.sup y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hx hy := sup_le hx hy

instance instSemilatticeInf : SemilatticeInf (BooleanCenter L) where
  inf x y := ⟨x.1 ⊓ y.1, x.2.inf y.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hx hy := le_inf hx hy

instance instDistribLattice : DistribLattice (BooleanCenter L) where
  le_sup_inf x y z := le_sup_inf (x := x.1) (y := y.1) (z := z.1)

instance instComplementedLattice : ComplementedLattice (BooleanCenter L) where
  exists_isCompl x := by
    obtain ⟨b, hb⟩ := x.2
    refine ⟨⟨b, ⟨x.1, hb.symm⟩⟩, isCompl_iff.mpr ⟨?_, ?_⟩⟩
    · rw [disjoint_iff]
      exact Subtype.ext hb.inf_eq_bot
    · rw [codisjoint_iff]
      exact Subtype.ext hb.sup_eq_top

/-- `BooleanCenter L` carries a canonical `BooleanAlgebra` structure. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (BooleanCenter L) :=
  DistribLattice.booleanAlgebraOfComplemented (BooleanCenter L)

/-- Coercion of `x ⊔ y` in `BooleanCenter L` to `L` is `x.1 ⊔ y.1`. -/
@[simp, norm_cast]
theorem coe_sup (x y : BooleanCenter L) : ((x ⊔ y : BooleanCenter L) : L) = x.1 ⊔ y.1 := rfl

/-- Coercion of `x ⊓ y` in `BooleanCenter L` to `L` is `x.1 ⊓ y.1`. -/
@[simp, norm_cast]
theorem coe_inf (x y : BooleanCenter L) : ((x ⊓ y : BooleanCenter L) : L) = x.1 ⊓ y.1 := rfl

end Distrib

end BooleanCenter

end BooleanCenter

section Functoriality

variable {L₁ : Type u} {L₂ : Type v} {L₃ : Type w}
  [DistribLattice L₁] [BoundedOrder L₁]
  [DistribLattice L₂] [BoundedOrder L₂]
  [DistribLattice L₃] [BoundedOrder L₃]

/-- Order isomorphism between Boolean centers induced by an order isomorphism `e : L₁ ≃o L₂` of
bounded distributive lattices. -/
@[expose] def _root_.OrderIso.booleanCenter (e : L₁ ≃o L₂) :
    Order.BooleanCenter L₁ ≃o Order.BooleanCenter L₂ where
  toFun x := ⟨e x.1, let ⟨b, hb⟩ := x.2; ⟨e b,
    by rw [disjoint_iff, ← map_inf, hb.inf_eq_bot, map_bot],
    by rw [codisjoint_iff, ← map_sup, hb.sup_eq_top, map_top]⟩⟩
  invFun y := ⟨e.symm y.1, let ⟨b, hb⟩ := y.2; ⟨e.symm b,
    by rw [disjoint_iff, ← map_inf, hb.inf_eq_bot, map_bot],
    by rw [codisjoint_iff, ← map_sup, hb.sup_eq_top, map_top]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

/-- Forward evaluation of `OrderIso.booleanCenter`. -/
@[simp, grind =]
theorem _root_.OrderIso.booleanCenter_apply (e : L₁ ≃o L₂) (x : Order.BooleanCenter L₁) :
    ((e.booleanCenter x : Order.BooleanCenter L₂) : L₂) = e x.1 := rfl

/-- Inverse evaluation of `OrderIso.booleanCenter`. -/
@[simp, grind =]
theorem _root_.OrderIso.booleanCenter_symm_apply (e : L₁ ≃o L₂) (y : Order.BooleanCenter L₂) :
    ((e.booleanCenter.symm y : Order.BooleanCenter L₁) : L₁) = e.symm y.1 := rfl

namespace PrimeIdealSpectrum

/-- Continuous contravariant pullback `comap f : Spec_Id(L₂) → Spec_Id(L₁)` induced by a bounded
lattice homomorphism `f : BoundedLatticeHom L₁ L₂`. -/
@[expose] def comap (f : BoundedLatticeHom L₁ L₂) (Q : PrimeIdealSpectrum L₂) :
    PrimeIdealSpectrum L₁ :=
  let P : Ideal L₁ :=
    { carrier := f ⁻¹' ((Q : Ideal L₂) : Set L₂)
      lower' := fun {a b} hab hb ↦ Q.1.lower (OrderHomClass.mono f hab) hb
      nonempty' := ⟨⊥, by rw [Set.mem_preimage, map_bot]; exact Q.1.bot_mem⟩
      directed' := fun a ha b hb ↦
        ⟨a ⊔ b, by rw [Set.mem_preimage, map_sup]; exact Ideal.sup_mem ha hb,
          le_sup_left, le_sup_right⟩ }
  ⟨P, by
    have hprop : P.IsProper :=
      Ideal.isProper_of_notMem (p := ⊤) fun htop ↦ by
        have htop' : f ⊤ ∈ (Q : Ideal L₂) := htop
        rw [map_top] at htop'
        exact Q.2.toIsProper.top_notMem htop'
    refine @Ideal.IsPrime.of_mem_or_mem L₁ _ _ hprop fun {a b} hab ↦ ?_
    have hab' : f (a ⊓ b) ∈ (Q : Ideal L₂) := hab
    rw [map_inf] at hab'
    exact Q.2.mem_or_mem hab'⟩

/-- Membership criterion for `PrimeIdealSpectrum.comap`. -/
@[simp, grind =]
theorem mem_comap_iff (f : BoundedLatticeHom L₁ L₂) (Q : PrimeIdealSpectrum L₂) (a : L₁) :
    a ∈ (comap f Q : Ideal L₁) ↔ f a ∈ (Q : Ideal L₂) := Iff.rfl

/-- `PrimeIdealSpectrum.comap` preserves the identity homomorphism. -/
@[simp]
theorem comap_id : comap (BoundedLatticeHom.id L₁) = id := by
  ext Q a; rfl

/-- `PrimeIdealSpectrum.comap` is contravariantly functorial under composition. -/
theorem comap_comp (g : BoundedLatticeHom L₂ L₃) (f : BoundedLatticeHom L₁ L₂) :
    comap (g.comp f) = comap f ∘ comap g := by
  ext Q a; rfl

/-- Preimage of a basic open under `PrimeIdealSpectrum.comap f`. -/
@[simp]
theorem preimage_comap_basicOpen (f : BoundedLatticeHom L₁ L₂) (a : L₁) :
    comap f ⁻¹' basicOpen a = basicOpen (f a) := by
  ext Q; simp

/-- `PrimeIdealSpectrum.comap f` is continuous in the Stone topology. -/
@[fun_prop]
theorem continuous_comap (f : BoundedLatticeHom L₁ L₂) : Continuous (comap f) :=
  isTopologicalBasis_basicOpen.continuous_iff.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ preimage_comap_basicOpen f a ▸ isOpen_basicOpen (f a)

end PrimeIdealSpectrum

end Functoriality

section NonVacuity

private lemma bot_bool_isPrime : (⊥ : Ideal Bool).IsPrime := by
  have hprop : (⊥ : Ideal Bool).IsProper :=
    Ideal.isProper_of_notMem (p := true) (by
      rw [← Ideal.principal_bot, Ideal.mem_principal, le_bot_iff]
      decide)
  refine Ideal.isPrime_of_mem_or_compl_mem fun {x} ↦ ?_
  cases x <;> simp [← Ideal.principal_bot]

private lemma bot_bool_isMaximal : (⊥ : Ideal Bool).IsMaximal := by
  have _ : (⊥ : Ideal Bool).IsPrime := bot_bool_isPrime
  infer_instance

/-- Non-vacuity witness: `PrimeIdealSpectrum Bool` is nonempty (`⊥` is a prime ideal). -/
theorem nonempty_primeIdealSpectrum_bool : Nonempty (PrimeIdealSpectrum Bool) :=
  ⟨⟨⊥, bot_bool_isPrime⟩⟩

/-- Non-vacuity witness: `MaxIdealSpectrum Bool` is nonempty (`⊥` is a maximal ideal). -/
theorem nonempty_maxIdealSpectrum_bool : Nonempty (MaxIdealSpectrum Bool) :=
  ⟨⟨⊥, bot_bool_isMaximal⟩⟩

/-- Non-vacuity witness: `MinIdealSpectrum Bool` is nonempty (`⊥` is a minimal prime ideal). -/
theorem nonempty_minIdealSpectrum_bool : Nonempty (MinIdealSpectrum Bool) :=
  ⟨⟨⟨⊥, bot_bool_isPrime⟩, fun Q _ ↦ (bot_le : (⊥ : Ideal Bool) ≤ Q.1)⟩⟩

/-- Non-vacuity witness: `BooleanCenter Bool` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_booleanCenter_bool : Nontrivial (BooleanCenter Bool) :=
  ⟨⟨⊥, ⊤, fun h ↦ by cases h⟩⟩

end NonVacuity

end Order
