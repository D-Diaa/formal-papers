module

public import PaperLib.Algebra.Hyperstructure.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Prime Spectrum and Zariski Topology of Commutative Krasner Hyperrings

This module develops the prime spectrum `KrasnerSpectrum R`, maximal spectrum
`KrasnerMaxSpectrum R`, Zariski topology, functoriality `KrasnerSpectrum.comap`, closed and open
embeddings for quotients and localizations, product decomposition, and Krull dimension for
commutative Krasner hyperrings:

1. **Prime and maximal spectra (`KrasnerSpectrum`, `KrasnerMaxSpectrum`)**:
   carrier structures ordered by hyperideal inclusion (the specialization order), canonical
   embedding `KrasnerMaxSpectrum.toKrasnerSpectrum`, discrete ring-spectrum equivalence
   `DiscreteHyper.krasnerSpectrumOrderIso`, and unique-point property over Krasner hyperfields.
2. **Zero loci `zeroLocus`, vanishing hyperideals `vanishingHyperideal`, and basic opens
   `basicOpen`**:
   closed-set lattice identities (`zeroLocus_iUnion`, `zeroLocus_iSup`, `zeroLocus_union`,
   `zeroLocus_mul`, `zeroLocus_inf`, `zeroLocus_radical`, `zeroLocus_eq_zeroLocus_iff`) and
   basic open algebra (`basicOpen_zero`, `basicOpen_one`, `basicOpen_mul`, `basicOpen_eq_empty_iff`,
   `basicOpen_eq_univ_iff`).
3. **Zariski topology on `KrasnerSpectrum R` and subspace topology on `KrasnerMaxSpectrum R`**:
   `TopologicalSpace (KrasnerSpectrum R)` with basis `{basicOpen f | f : R}`, closure and closed
   points (`zeroLocus_vanishingHyperideal_eq_closure`, `isClosed_singleton_iff_isMaximal`),
   `T0Space`, `CompactSpace` and compactness of `basicOpen f`, irreducibility criteria
   (`irreducibleSpace_iff_nilradical_isPrime`, `isIrreducible_zeroLocus_iff`), and Noetherian
   spaces (`noetherianSpace_of_isNoetherian`).
4. **Functoriality, quotients, localizations, products, and Krull dimension**:
   continuous contravariant `KrasnerSpectrum.comap` for unital good Krasner homomorphisms, closed
   embedding of `KrasnerSpectrum (R ⧸ I)` onto `zeroLocus I`, embedding of
   `KrasnerSpectrum (KrasnerLocalization S)` onto prime hyperideals disjoint from `S`,
   disjoint-union homeomorphism
   `KrasnerSpectrum R ⊕ KrasnerSpectrum S ≃ₜ KrasnerSpectrum (KrasnerProd R S)`, and equivalence
   of `T1Space`, `T2Space`, `krullDim R ≤ 0`, and `KrasnerMaxSpectrum = KrasnerSpectrum`.

## Main declarations
- `KrasnerSpectrum`, `KrasnerMaxSpectrum`, `KrasnerMaxSpectrum.toKrasnerSpectrum`,
  `DiscreteHyper.krasnerSpectrumOrderIso`: prime and maximal spectra of commutative Krasner
  hyperrings.
- `KrasnerSpectrum.zeroLocus`, `KrasnerSpectrum.vanishingHyperideal`,
  `KrasnerSpectrum.basicOpen`: closed sets, vanishing hyperideals, and principal open basis.
- `KrasnerSpectrum.zariskiTopology`, `KrasnerSpectrum.isTopologicalBasis_basicOpen`,
  `KrasnerSpectrum.isClosed_singleton_iff_isMaximal`, `KrasnerSpectrum.instT0Space`,
  `KrasnerSpectrum.instCompactSpace`, `KrasnerSpectrum.isCompact_basicOpen`,
  `KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime`,
  `KrasnerSpectrum.noetherianSpace_of_isNoetherian`: topological properties of the Zariski
  topology.
- `KrasnerSpectrum.comap`, `KrasnerSpectrum.isClosedEmbedding_comap_mkUnitalQ`,
  `KrasnerSpectrum.quotientHomeomorphZeroLocus`,
  `KrasnerSpectrum.isEmbedding_comap_locKrasnerHom`,
  `KrasnerSpectrum.prodHomeomorph`: functoriality, quotient/localization embeddings, and product
  homeomorphism.
- `KrasnerSpectrum.krullDim`, `KrasnerSpectrum.height`,
  `KrasnerSpectrum.t1Space_iff_krullDim_le_zero`,
  `KrasnerSpectrum.t2Space_iff_krullDim_le_zero`: Krull dimension and `T₁`/`T₂` separation
  characterizations.
-/

@[expose] public section

open Topology

universe u v w

/-! ### Section 1: Prime and Maximal Spectra of Commutative Krasner Hyperrings -/

/-- The prime spectrum of a commutative Krasner hyperring `R`, consisting of all prime two-sided
hyperideals of `R`. -/
@[ext] structure KrasnerSpectrum (R : Type u) [CommKrasnerHyperring R] where
  /-- Underlying prime two-sided hyperideal. -/
  asHyperideal : Hyperideal R
  /-- Proof that `asHyperideal` is prime. -/
  isPrime : asHyperideal.IsPrime

namespace KrasnerSpectrum

section OrderAndBasic
variable {R : Type u} [CommKrasnerHyperring R]

instance : Coe (KrasnerSpectrum R) (Hyperideal R) where
  coe x := x.asHyperideal

instance : PartialOrder (KrasnerSpectrum R) :=
  PartialOrder.lift asHyperideal (@KrasnerSpectrum.ext _ _)

@[simp] theorem asHyperideal_le_asHyperideal (x y : KrasnerSpectrum R) :
    x.asHyperideal ≤ y.asHyperideal ↔ x ≤ y := Iff.rfl

@[simp] theorem asHyperideal_lt_asHyperideal (x y : KrasnerSpectrum R) :
    x.asHyperideal < y.asHyperideal ↔ x < y := Iff.rfl

variable (R) in
/-- Order isomorphism between `KrasnerSpectrum R` and the subtype of prime hyperideals of `R`. -/
@[simps] def equivSubtype : KrasnerSpectrum R ≃o {P : Hyperideal R // P.IsPrime} where
  toFun x := ⟨x.asHyperideal, x.isPrime⟩
  invFun P := ⟨P.1, P.2⟩
  map_rel_iff' := Iff.rfl

end OrderAndBasic

end KrasnerSpectrum

/-- The maximal spectrum of a commutative Krasner hyperring `R`, consisting of all maximal
two-sided hyperideals of `R`. -/
@[ext] structure KrasnerMaxSpectrum (R : Type u) [CommKrasnerHyperring R] where
  /-- Underlying maximal two-sided hyperideal. -/
  asHyperideal : Hyperideal R
  /-- Proof that `asHyperideal` is maximal. -/
  isMaximal : asHyperideal.IsMaximal

namespace KrasnerMaxSpectrum
variable {R : Type u} [CommKrasnerHyperring R]

/-- Canonical inclusion of `KrasnerMaxSpectrum R` into `KrasnerSpectrum R`. -/
def toKrasnerSpectrum (x : KrasnerMaxSpectrum R) : KrasnerSpectrum R :=
  ⟨x.asHyperideal, x.isMaximal.isPrime⟩

@[simp] theorem asHyperideal_toKrasnerSpectrum (x : KrasnerMaxSpectrum R) :
    x.toKrasnerSpectrum.asHyperideal = x.asHyperideal := rfl

theorem toKrasnerSpectrum_injective : Function.Injective (toKrasnerSpectrum (R := R)) :=
  fun _ _ h ↦ KrasnerMaxSpectrum.ext (congrArg KrasnerSpectrum.asHyperideal h)

theorem range_toKrasnerSpectrum :
    Set.range (toKrasnerSpectrum (R := R)) = {x : KrasnerSpectrum R | x.asHyperideal.IsMaximal} :=
  Set.ext fun x ↦
    ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.isMaximal, fun hx ↦ ⟨⟨x.asHyperideal, hx⟩, KrasnerSpectrum.ext rfl⟩⟩

end KrasnerMaxSpectrum

namespace DiscreteHyper

/-- Over any commutative ring `A`, `KrasnerSpectrum (DiscreteHyper A)` is order-isomorphic to
`PrimeSpectrum A`. -/
def krasnerSpectrumOrderIso (A : Type u) [CommRing A] :
    KrasnerSpectrum (DiscreteHyper A) ≃o PrimeSpectrum A where
  toFun x := ⟨(hyperidealOrderIso (R := A)).symm x.asHyperideal, by
    rw [Ideal.isPrime_iff]
    have hp := Hyperideal.isPrime_iff_mem_mul.mp x.isPrime
    refine ⟨fun htop ↦ hp.1 ((hyperidealOrderIso (R := A)).symm.injective
      (htop.trans (map_top (hyperidealOrderIso (R := A)).symm).symm)), fun {a b} hab ↦ ?_⟩
    have hab' : (⟨a⟩ : DiscreteHyper A) * ⟨b⟩ ∈ x.asHyperideal :=
      ((hyperidealOrderIso (R := A)).apply_symm_apply x.asHyperideal) ▸ hab
    exact (hp.2 ⟨a⟩ ⟨b⟩ hab').imp id id⟩
  invFun p := ⟨hyperidealOrderIso (R := A) p.asIdeal, by
    rw [Hyperideal.isPrime_iff_mem_mul]
    refine ⟨fun htop ↦ p.isPrime.ne_top ((hyperidealOrderIso (R := A)).injective
      (htop.trans (map_top (hyperidealOrderIso (R := A))).symm)), fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
    exact p.isPrime.mem_or_mem hab⟩
  left_inv x :=
    KrasnerSpectrum.ext ((hyperidealOrderIso (R := A)).apply_symm_apply x.asHyperideal)
  right_inv p := PrimeSpectrum.ext ((hyperidealOrderIso (R := A)).symm_apply_apply p.asIdeal)
  map_rel_iff' {x y} := by
    change (hyperidealOrderIso (R := A)).symm x.asHyperideal ≤
      (hyperidealOrderIso (R := A)).symm y.asHyperideal ↔ x.asHyperideal ≤ y.asHyperideal
    exact (hyperidealOrderIso (R := A)).symm.le_iff_le

end DiscreteHyper

section HyperfieldSpec

/-- Over a Krasner hyperfield `K`, `⊥` is prime and is the unique point of `KrasnerSpectrum K`. -/
theorem KrasnerHyperfield.isPrime_bot {K : Type u} [KrasnerHyperfield K] :
    (⊥ : Hyperideal K).IsPrime := by
  have hne_top : (⊥ : Hyperideal K) ≠ ⊤ := fun htop ↦
    zero_ne_one (Hyperideal.mem_bot.mp (htop ▸ trivial : (1 : K) ∈ (⊥ : Hyperideal K))).symm
  refine Hyperideal.isPrime_iff_mem_mul.mpr ⟨hne_top, fun a b hab ↦ ?_⟩
  rw [Hyperideal.mem_bot, mul_eq_zero] at hab
  exact hab.imp id id

/-- Over a Krasner hyperfield `K`, `⊥` is a maximal hyperideal. -/
theorem KrasnerHyperfield.isMaximal_bot {K : Type u} [KrasnerHyperfield K] :
    (⊥ : Hyperideal K).IsMaximal := by
  have hne_top : (⊥ : Hyperideal K) ≠ ⊤ := fun htop ↦
    zero_ne_one (Hyperideal.mem_bot.mp (htop ▸ trivial : (1 : K) ∈ (⊥ : Hyperideal K))).symm
  refine ⟨hne_top, fun I hlt ↦ ?_⟩
  rcases IsConcreteLE.exists_of_lt hlt with ⟨x, hxI, hx0⟩
  rw [Hyperideal.mem_bot] at hx0
  have h1 : (1 : K) ∈ I := by
    have hmul : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
    exact hmul ▸ I.mul_left_mem x⁻¹ hxI
  exact Hyperideal.eq_top_iff_one_mem.mpr h1

/-- Over a Krasner hyperfield `K`, every point of `KrasnerSpectrum K` equals `⟨⊥, isPrime_bot⟩`. -/
theorem KrasnerHyperfield.eq_bot_of_mem_spectrum {K : Type u} [KrasnerHyperfield K]
    (x : KrasnerSpectrum K) : x = ⟨⊥, KrasnerHyperfield.isPrime_bot⟩ := by
  ext y
  change y ∈ x.asHyperideal ↔ y ∈ (⊥ : Hyperideal K)
  rw [Hyperideal.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ x.asHyperideal.zero_mem⟩
  by_contra hy0
  have h1 : (1 : K) ∈ x.asHyperideal := by
    have hmul : y⁻¹ * y = 1 := inv_mul_cancel₀ hy0
    exact hmul ▸ x.asHyperideal.mul_left_mem y⁻¹ hy
  exact x.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)

end HyperfieldSpec

/-! ### Section 2: Zero Loci, Vanishing Hyperideals, and Basic Opens -/

namespace KrasnerSpectrum

section ZeroLocusAndBasicOpen
variable {R : Type u} [CommKrasnerHyperring R]

/-- The Zariski zero locus `V(S) = {P ∈ KrasnerSpectrum R | S ⊆ P}` of a subset `S ⊆ R`. -/
def zeroLocus (S : Set R) : Set (KrasnerSpectrum R) :=
  {x | S ⊆ x.asHyperideal}

@[simp, grind =] theorem mem_zeroLocus {S : Set R} {x : KrasnerSpectrum R} :
    x ∈ zeroLocus S ↔ S ⊆ x.asHyperideal := Iff.rfl

@[simp] theorem zeroLocus_span (S : Set R) :
    zeroLocus (Hyperideal.span S : Set R) = zeroLocus S :=
  Set.ext fun _ ↦ Hyperideal.span_le

theorem zeroLocus_anti {S₁ S₂ : Set R} (h : S₁ ⊆ S₂) : zeroLocus S₂ ⊆ zeroLocus S₁ :=
  fun _ hx ↦ h.trans hx

@[simp] theorem zeroLocus_empty : zeroLocus (∅ : Set R) = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.empty_subset _⟩

theorem zeroLocus_bot : zeroLocus ((⊥ : Hyperideal R) : Set R) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ (bot_le : (⊥ : Hyperideal R) ≤ x.asHyperideal)⟩

@[simp] theorem zeroLocus_univ : zeroLocus (Set.univ : Set R) = ∅ :=
  Set.ext fun x ↦ ⟨fun h ↦ x.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr (h trivial)), False.elim⟩

theorem zeroLocus_top : zeroLocus ((⊤ : Hyperideal R) : Set R) = ∅ :=
  zeroLocus_univ

theorem zeroLocus_eq_empty_iff (S : Set R) :
    zeroLocus S = ∅ ↔ (1 : R) ∈ Hyperideal.span S := by
  rw [← zeroLocus_span, ← Hyperideal.eq_top_iff_one_mem]
  refine ⟨fun hemp ↦ ?_, fun htop ↦ htop ▸ zeroLocus_top⟩
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Hyperideal.exists_le_isMaximal hne
  have hmem : (⟨M, hM.isPrime⟩ : KrasnerSpectrum R) ∈ zeroLocus (Hyperideal.span S : Set R) := hle
  rw [hemp] at hmem
  exact hmem

theorem zeroLocus_iUnion {ι : Sort*} (f : ι → Set R) :
    zeroLocus (⋃ i, f i) = ⋂ i, zeroLocus (f i) :=
  Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_iInter.mpr fun i ↦ (Set.subset_iUnion f i).trans h,
    fun h ↦ Set.iUnion_subset fun i ↦ Set.mem_iInter.mp h i⟩

theorem zeroLocus_iSup {ι : Sort*} (I : ι → Hyperideal R) :
    zeroLocus ((⨆ i, I i : Hyperideal R) : Set R) = ⋂ i, zeroLocus (I i : Set R) :=
  Set.ext fun x ↦ ⟨fun h ↦ Set.mem_iInter.mpr fun i ↦ (le_iSup I i).trans h,
    fun h ↦ SetLike.coe_subset_coe.mpr
      (iSup_le fun i ↦ (Set.mem_iInter.mp h i : I i ≤ x.asHyperideal))⟩

theorem zeroLocus_union (S₁ S₂ : Set R) :
    zeroLocus (S₁ ∪ S₂) = zeroLocus S₁ ∩ zeroLocus S₂ :=
  Set.ext fun _ ↦ Set.union_subset_iff

theorem zeroLocus_mul (I J : Hyperideal R) :
    zeroLocus ((I * J : Hyperideal R) : Set R) = zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) :=
  Set.ext fun x ↦ ⟨fun h ↦ x.isPrime.2 h, fun h ↦ h.elim
    (fun hI ↦ Hyperideal.mul_le_inf.trans (inf_le_left.trans hI))
    (fun hJ ↦ Hyperideal.mul_le_inf.trans (inf_le_right.trans hJ))⟩

theorem zeroLocus_inf (I J : Hyperideal R) :
    zeroLocus ((I ⊓ J : Hyperideal R) : Set R) = zeroLocus (I : Set R) ∪ zeroLocus (J : Set R) := by
  rw [← zeroLocus_mul]
  refine Set.Subset.antisymm
    (zeroLocus_anti (SetLike.coe_subset_coe.mpr Hyperideal.mul_le_inf)) fun x hx ↦ ?_
  rcases x.isPrime.2 hx with hI | hJ
  · exact inf_le_left.trans hI
  · exact inf_le_right.trans hJ

@[simp] theorem zeroLocus_radical (I : Hyperideal R) :
    zeroLocus ((I.radical : Hyperideal R) : Set R) = zeroLocus (I : Set R) :=
  Set.ext fun x ↦ ⟨fun h ↦ Hyperideal.le_radical.trans h, fun h ↦ by
    have h' := Hyperideal.radical_mono h
    rwa [x.isPrime.radical] at h'⟩

/-- The vanishing hyperideal `I(t) = ⋂_{P ∈ t} P` of a subset `t ⊆ KrasnerSpectrum R`. -/
def vanishingHyperideal (t : Set (KrasnerSpectrum R)) : Hyperideal R :=
  sInf (asHyperideal '' t)

theorem subset_zeroLocus_iff_le_vanishingHyperideal {t : Set (KrasnerSpectrum R)}
    {I : Hyperideal R} :
    t ⊆ zeroLocus (I : Set R) ↔ I ≤ vanishingHyperideal t :=
  ⟨fun h ↦ le_sInf <| by rintro _ ⟨x, hx, rfl⟩; exact h hx,
   fun h x hx ↦ h.trans (sInf_le ⟨x, hx, rfl⟩)⟩

theorem subset_zeroLocus_vanishingHyperideal (t : Set (KrasnerSpectrum R)) :
    t ⊆ zeroLocus (vanishingHyperideal t : Set R) :=
  subset_zeroLocus_iff_le_vanishingHyperideal.mpr le_rfl

theorem vanishingHyperideal_anti {s t : Set (KrasnerSpectrum R)} (h : s ⊆ t) :
    vanishingHyperideal t ≤ vanishingHyperideal s :=
  sInf_le_sInf (Set.image_mono h)

theorem vanishingHyperideal_singleton (x : KrasnerSpectrum R) :
    vanishingHyperideal ({x} : Set (KrasnerSpectrum R)) = x.asHyperideal := by
  simp [vanishingHyperideal]

theorem vanishingHyperideal_zeroLocus_eq_radical (I : Hyperideal R) :
    vanishingHyperideal (zeroLocus (I : Set R)) = I.radical := by
  rw [Hyperideal.radical_eq_sInf]
  refine le_antisymm (le_sInf fun P ⟨hP, hIP⟩ ↦ sInf_le ⟨⟨P, hP⟩, hIP, rfl⟩) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact sInf_le ⟨x.isPrime, hx⟩

theorem zeroLocus_subset_zeroLocus_iff {I J : Hyperideal R} :
    zeroLocus (I : Set R) ⊆ zeroLocus (J : Set R) ↔ J.radical ≤ I.radical := by
  rw [subset_zeroLocus_iff_le_vanishingHyperideal, vanishingHyperideal_zeroLocus_eq_radical]
  refine ⟨fun h ↦ ?_, fun h ↦ Hyperideal.le_radical.trans h⟩
  have h' := Hyperideal.radical_mono h
  rwa [Hyperideal.radical_idem] at h'

theorem zeroLocus_eq_zeroLocus_iff {I J : Hyperideal R} :
    zeroLocus (I : Set R) = zeroLocus (J : Set R) ↔ I.radical = J.radical := by
  simp only [zeroLocus_subset_zeroLocus_iff, le_antisymm_iff, and_comm]

/-- The principal (basic) Zariski open set `D(f) = {P ∈ KrasnerSpectrum R | f ∉ P}` of `f : R`. -/
def basicOpen (f : R) : Set (KrasnerSpectrum R) :=
  {x | f ∉ x.asHyperideal}

@[simp, grind =] theorem mem_basicOpen {f : R} {x : KrasnerSpectrum R} :
    x ∈ basicOpen f ↔ f ∉ x.asHyperideal := Iff.rfl

@[simp] theorem compl_zeroLocus_singleton (f : R) :
    (zeroLocus ({f} : Set R))ᶜ = basicOpen f :=
  Set.ext fun _ ↦ not_congr Set.singleton_subset_iff

@[simp] theorem compl_basicOpen (f : R) :
    (basicOpen f)ᶜ = zeroLocus ({f} : Set R) := by
  rw [← compl_zeroLocus_singleton, compl_compl]

@[simp] theorem basicOpen_zero : basicOpen (0 : R) = ∅ :=
  Set.ext fun x ↦ ⟨fun h ↦ h x.asHyperideal.zero_mem, False.elim⟩

@[simp] theorem basicOpen_one : basicOpen (1 : R) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ h1 ↦ x.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)⟩

@[simp] theorem basicOpen_mul (f g : R) :
    basicOpen (f * g) = basicOpen f ∩ basicOpen g := by
  ext x
  simp only [mem_basicOpen, Set.mem_inter_iff]
  refine ⟨fun hfg ↦ ⟨fun hf ↦ hfg (x.asHyperideal.mul_right_mem g hf),
    fun hg ↦ hfg (x.asHyperideal.mul_left_mem f hg)⟩, fun ⟨hf, hg⟩ hfg ↦ ?_⟩
  exact ((Hyperideal.isPrime_iff_mem_mul.mp x.isPrime).2 f g hfg).elim hf hg

theorem basicOpen_eq_empty_iff (f : R) :
    basicOpen f = ∅ ↔ f ∈ Hyperideal.nilradical R := by
  rw [← compl_zeroLocus_singleton, Set.compl_empty_iff, ← zeroLocus_span,
    Hyperideal.nilradical_eq_sInf, ← SetLike.mem_coe, Hyperideal.coe_sInf, Set.mem_iInter₂]
  refine ⟨fun huniv P hP ↦ ?_, fun hall ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  · have hmem : (⟨P, hP⟩ : KrasnerSpectrum R) ∈ zeroLocus (Hyperideal.span {f} : Set R) := by
      rw [huniv]; trivial
    exact hmem (Hyperideal.subset_span (Set.mem_singleton f))
  · rw [zeroLocus_span, mem_zeroLocus, Set.singleton_subset_iff]
    exact hall x.asHyperideal x.isPrime

theorem basicOpen_eq_univ_iff (f : R) :
    basicOpen f = Set.univ ↔ IsUnit f := by
  rw [← compl_zeroLocus_singleton, Set.compl_univ_iff, zeroLocus_eq_empty_iff]
  refine ⟨fun h1 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp h1
    refine ⟨⟨f, r, mul_comm r f ▸ hr, hr⟩, rfl⟩
  · rw [Hyperideal.mem_span_singleton]
    refine ⟨(↑u⁻¹ : R), ?_⟩
    rw [← hu]
    exact Units.inv_mul u

theorem compl_zeroLocus_eq_iUnion_basicOpen (S : Set R) :
    (zeroLocus S)ᶜ = ⋃ f ∈ S, basicOpen f := by
  ext x
  simp only [Set.mem_compl_iff, mem_zeroLocus, Set.not_subset, Set.mem_iUnion, mem_basicOpen]
  exact ⟨fun ⟨f, hfS, hfx⟩ ↦ ⟨f, hfS, hfx⟩, fun ⟨f, hfS, hfx⟩ ↦ ⟨f, hfS, hfx⟩⟩

theorem basicOpen_eq_basicOpen_iff (f g : R) :
    basicOpen f = basicOpen g ↔
      (Hyperideal.span ({f} : Set R)).radical = (Hyperideal.span ({g} : Set R)).radical := by
  rw [← compl_inj_iff, compl_basicOpen, compl_basicOpen, ← zeroLocus_span {f},
    ← zeroLocus_span {g}, zeroLocus_eq_zeroLocus_iff]

end ZeroLocusAndBasicOpen

/-! ### Section 3: Zariski Topology, Compactness, Irreducibility, and Separation -/

section ZariskiTopology
variable {R : Type u} [CommKrasnerHyperring R]

/-- The Zariski topology on `KrasnerSpectrum R`, whose closed sets are the zero loci `V(S)`. -/
instance zariskiTopology : TopologicalSpace (KrasnerSpectrum R) :=
  TopologicalSpace.ofClosed (Set.range zeroLocus) ⟨Set.univ, zeroLocus_univ⟩
    (by
      intro Zs h
      rw [Set.sInter_eq_iInter]
      choose f hf using fun i : Zs ↦ h i.prop
      simp only [← hf]
      exact ⟨_, zeroLocus_iUnion _⟩)
    (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      refine ⟨((Hyperideal.span s * Hyperideal.span t : Hyperideal R) : Set R), ?_⟩
      rw [zeroLocus_mul, zeroLocus_span, zeroLocus_span])

theorem isOpen_iff (U : Set (KrasnerSpectrum R)) : IsOpen U ↔ ∃ S : Set R, Uᶜ = zeroLocus S := by
  simp only [@eq_comm _ Uᶜ]; rfl

theorem isClosed_iff_zeroLocus (Z : Set (KrasnerSpectrum R)) :
    IsClosed Z ↔ ∃ S : Set R, Z = zeroLocus S := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_compl]

theorem isClosed_iff_zeroLocus_hyperideal (Z : Set (KrasnerSpectrum R)) :
    IsClosed Z ↔ ∃ I : Hyperideal R, Z = zeroLocus (I : Set R) :=
  (isClosed_iff_zeroLocus Z).trans
    ⟨fun ⟨S, hS⟩ ↦ ⟨Hyperideal.span S, hS.trans (zeroLocus_span S).symm⟩,
     fun ⟨I, hI⟩ ↦ ⟨I, hI⟩⟩

theorem isClosed_zeroLocus (S : Set R) : IsClosed (zeroLocus S) :=
  (isClosed_iff_zeroLocus _).mpr ⟨S, rfl⟩

theorem isOpen_basicOpen (f : R) : IsOpen (basicOpen f) :=
  (isOpen_iff _).mpr ⟨{f}, compl_basicOpen f⟩

theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (R := R))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨f, rfl⟩; exact isOpen_basicOpen f) fun x U hxU hU ↦ ?_
  rcases (isOpen_iff U).mp hU with ⟨S, hS⟩
  have hnx : x ∉ zeroLocus S := by rw [← hS]; exact Set.notMem_compl_iff.mpr hxU
  rw [mem_zeroLocus, Set.not_subset] at hnx
  rcases hnx with ⟨f, hfS, hfx⟩
  refine ⟨basicOpen f, ⟨f, rfl⟩, hfx, fun y hyf ↦ ?_⟩
  by_contra hyU
  have hyZ : y ∈ zeroLocus S := by rw [← hS]; exact hyU
  exact hyf (hyZ hfS)

theorem zeroLocus_vanishingHyperideal_eq_closure (t : Set (KrasnerSpectrum R)) :
    zeroLocus (vanishingHyperideal t : Set R) = closure t := by
  rcases (isClosed_iff_zeroLocus_hyperideal (closure t)).mp isClosed_closure with ⟨I, hI⟩
  refine Set.Subset.antisymm ?_
    ((isClosed_zeroLocus _).closure_subset_iff.mpr (subset_zeroLocus_vanishingHyperideal t))
  rw [hI]
  exact zeroLocus_anti (subset_zeroLocus_iff_le_vanishingHyperideal.mp (hI ▸ subset_closure))

theorem closure_singleton (x : KrasnerSpectrum R) :
    closure ({x} : Set (KrasnerSpectrum R)) = zeroLocus (x.asHyperideal : Set R) := by
  rw [← zeroLocus_vanishingHyperideal_eq_closure, vanishingHyperideal_singleton]

theorem mem_closure_singleton_iff {x y : KrasnerSpectrum R} :
    y ∈ closure ({x} : Set (KrasnerSpectrum R)) ↔ x ≤ y := by
  rw [closure_singleton, mem_zeroLocus, SetLike.coe_subset_coe, asHyperideal_le_asHyperideal]

lemma isMaximal_eq_of_le {M J : Hyperideal R} (hM : M.IsMaximal) (hJ : J ≠ ⊤) (hle : M ≤ J) :
    M = J := by
  by_contra hne
  exact hJ (hM.2 J (lt_of_le_of_ne hle hne))

/-- A singleton `{x}` in `KrasnerSpectrum R` is closed if and only if `x.asHyperideal` is
maximal. -/
theorem isClosed_singleton_iff_isMaximal (x : KrasnerSpectrum R) :
    IsClosed ({x} : Set (KrasnerSpectrum R)) ↔ x.asHyperideal.IsMaximal := by
  rw [← closure_subset_iff_isClosed, closure_singleton]
  refine ⟨fun h ↦ ?_, fun hMax y hy ↦
    KrasnerSpectrum.ext (isMaximal_eq_of_le hMax y.isPrime.1 hy).symm⟩
  obtain ⟨M, hM, hxM⟩ := Hyperideal.exists_le_isMaximal x.isPrime.1
  have heq : (⟨M, hM.isPrime⟩ : KrasnerSpectrum R) = x := h hxM
  exact congrArg KrasnerSpectrum.asHyperideal heq ▸ hM

/-- `KrasnerSpectrum R` is always a `T₀` topological space. -/
instance instT0Space : T0Space (KrasnerSpectrum R) where
  t0 x y h := by
    by_contra hne
    have hne' : x.asHyperideal ≠ y.asHyperideal := fun heq ↦ hne (KrasnerSpectrum.ext heq)
    by_cases hxy : x.asHyperideal ≤ y.asHyperideal
    · have hyx : ¬ y.asHyperideal ≤ x.asHyperideal := fun hyx ↦ hne' (le_antisymm hxy hyx)
      have hmem : x ∈ (closure ({y} : Set (KrasnerSpectrum R)))ᶜ ↔
          y ∈ (closure ({y} : Set (KrasnerSpectrum R)))ᶜ :=
        h.mem_open_iff (isOpen_compl_iff.mpr isClosed_closure)
      have hxcl : x ∈ closure ({y} : Set (KrasnerSpectrum R)) :=
        not_not.mp (fun hnx ↦ (hmem.mp hnx) (subset_closure rfl))
      exact hyx (mem_closure_singleton_iff.mp hxcl)
    · have hmem : x ∈ (closure ({x} : Set (KrasnerSpectrum R)))ᶜ ↔
          y ∈ (closure ({x} : Set (KrasnerSpectrum R)))ᶜ :=
        h.mem_open_iff (isOpen_compl_iff.mpr isClosed_closure)
      have hycl : y ∈ closure ({x} : Set (KrasnerSpectrum R)) :=
        not_not.mp (fun hny ↦ (hmem.mpr hny) (subset_closure rfl))
      exact hxy (mem_closure_singleton_iff.mp hycl)

lemma exists_finset_mem_iSup_of_mem_iSup {ι : Type*} (I : ι → Hyperideal R) {x : R}
    (hx : x ∈ ⨆ i, I i) : ∃ s : Finset ι, x ∈ ⨆ i ∈ s, I i := by
  classical
  rcases Hyperideal.mem_iSup_iff.mp hx with ⟨l, hl, hxl⟩
  choose idx hidx using hl
  let s : Finset ι := l.attach.toFinset.image fun a ↦ idx a.1 a.2
  refine ⟨s, Hyperideal.haddList_subset _ (fun y hy ↦ ?_) hxl⟩
  have his : idx y hy ∈ s := Finset.mem_image.mpr ⟨⟨y, hy⟩, List.mem_toFinset.mpr
    (List.mem_attach l ⟨y, hy⟩), rfl⟩
  exact (le_iSup₂ (f := fun i (_ : i ∈ s) ↦ I i) (idx y hy) his) (hidx y hy)

/-- `KrasnerSpectrum R` is quasi-compact (`CompactSpace`) for every commutative Krasner
hyperring `R`. -/
instance instCompactSpace : CompactSpace (KrasnerSpectrum R) := by
  refine compactSpace_of_finite_subfamily_closed fun S hS hemp ↦ ?_
  choose I hI using fun i ↦ (isClosed_iff_zeroLocus_hyperideal (S i)).mp (hS i)
  simp_rw [hI, ← zeroLocus_iSup, zeroLocus_eq_empty_iff] at hemp ⊢
  have h1 : (1 : R) ∈ ⨆ i, I i := (Hyperideal.span_le.mpr Set.Subset.rfl) hemp
  rcases exists_finset_mem_iSup_of_mem_iSup I h1 with ⟨s, hs⟩
  exact ⟨s, Hyperideal.subset_span hs⟩

/-- Every basic open subset `basicOpen f` of `KrasnerSpectrum R` is quasi-compact. -/
theorem isCompact_basicOpen (f : R) : IsCompact (basicOpen f) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hsub ↦ ?_
  choose S hS using fun i ↦ (isOpen_iff (U i)).mp (hU i)
  have hcompl : (⋃ i, U i)ᶜ = zeroLocus (⋃ i, S i) := by
    rw [Set.compl_iUnion, zeroLocus_iUnion]
    exact Set.iInter_congr fun i ↦ hS i
  have hsub' : zeroLocus (⋃ i, S i) ⊆ zeroLocus ({f} : Set R) := by
    rw [← hcompl, ← compl_basicOpen]
    exact Set.compl_subset_compl.mpr hsub
  rw [← zeroLocus_span (⋃ i, S i), ← zeroLocus_span {f}, zeroLocus_subset_zeroLocus_iff] at hsub'
  have hf_rad : f ∈ (Hyperideal.span (⋃ i, S i)).radical :=
    hsub' (Hyperideal.le_radical (Hyperideal.subset_span (Set.mem_singleton f)))
  rcases Hyperideal.mem_radical_iff.mp hf_rad with ⟨n, hfn⟩
  have hspan_eq : Hyperideal.span (⋃ i, S i) = ⨆ i, Hyperideal.span (S i) :=
    le_antisymm (Hyperideal.span_le.mpr (Set.iUnion_subset fun i _ hx ↦
        (le_iSup (fun j ↦ Hyperideal.span (S j)) i) (Hyperideal.subset_span hx)))
      (iSup_le fun i ↦ Hyperideal.giSpan.gc.monotone_l (Set.subset_iUnion S i))
  rw [hspan_eq] at hfn
  rcases exists_finset_mem_iSup_of_mem_iSup (fun i ↦ Hyperideal.span (S i)) hfn with ⟨s, hfns⟩
  refine ⟨s, fun x hxf ↦ ?_⟩
  by_contra hnx
  have hxZ : x ∈ zeroLocus (⋃ i ∈ s, S i) := by
    rw [zeroLocus_iUnion]
    refine Set.mem_iInter.mpr fun i ↦ ?_
    rw [zeroLocus_iUnion]
    refine Set.mem_iInter.mpr fun his ↦ ?_
    rw [← hS i]
    exact fun hxi ↦ hnx (Set.mem_iUnion₂.mpr ⟨i, his, hxi⟩)
  have hx_span : (⨆ i ∈ s, Hyperideal.span (S i)) ≤ x.asHyperideal :=
    iSup₂_le fun i his ↦ Hyperideal.span_le.mpr
      ((Set.subset_iUnion₂ (s := fun j _ ↦ S j) i his).trans hxZ)
  have hfnx : f ^ n ∈ x.asHyperideal := hx_span hfns
  exact hxf (x.isPrime.radical ▸ (⟨n, hfnx⟩ : f ∈ x.asHyperideal.radical))

theorem isIrreducible_zeroLocus_iff_of_radical (I : Hyperideal R) (hI : I.radical = I) :
    IsIrreducible (zeroLocus (I : Set R)) ↔ I.IsPrime := by
  refine ⟨fun ⟨hne, hpre⟩ ↦ Hyperideal.isPrime_iff_mem_mul.mpr ⟨?_, fun a b hab ↦ ?_⟩, fun hP ↦ ?_⟩
  · intro htop
    rcases hne with ⟨x, hx⟩
    rw [htop, zeroLocus_top] at hx
    exact hx
  · by_contra! hnot
    have haI : a ∉ I := hnot.1
    have hbI : b ∉ I := hnot.2
    have hP0 : I.IsPrime := by
      rw [← hI, Hyperideal.radical_eq_sInf] at haI hbI
      rw [← SetLike.mem_coe, Hyperideal.coe_sInf, Set.mem_iInter₂] at haI hbI
      push Not at haI hbI
      rcases haI with ⟨P₁, ⟨hP₁, hIP₁⟩, haP₁⟩
      rcases hbI with ⟨P₂, ⟨hP₂, hIP₂⟩, hbP₂⟩
      rcases hpre (basicOpen a) (basicOpen b) (isOpen_basicOpen a) (isOpen_basicOpen b)
        ⟨⟨P₁, hP₁⟩, hIP₁, haP₁⟩ ⟨⟨P₂, hP₂⟩, hIP₂, hbP₂⟩ with ⟨z, hzI, hza, hzb⟩
      exact False.elim
        (((Hyperideal.isPrime_iff_mem_mul.mp z.isPrime).2 a b (hzI hab)).elim hza hzb)
    exact (Hyperideal.isPrime_iff_mem_mul.mp hP0).2 a b hab |>.elim haI hbI
  · refine ⟨⟨⟨I, hP⟩, Set.Subset.rfl⟩, fun u v hu hv ⟨x, hxI, hxu⟩ ⟨y, hyI, hyv⟩ ↦ ?_⟩
    rcases (isOpen_iff u).mp hu with ⟨S₁, huS⟩
    rcases (isOpen_iff v).mp hv with ⟨S₂, hvS⟩
    have hxu' : x ∉ zeroLocus S₁ := by rw [← huS]; exact Set.notMem_compl_iff.mpr hxu
    have h1 : ¬ Hyperideal.span S₁ ≤ I := fun hle ↦ hxu' ((Hyperideal.span_le.mp hle).trans hxI)
    have hyv' : y ∉ zeroLocus S₂ := by rw [← hvS]; exact Set.notMem_compl_iff.mpr hyv
    have h2 : ¬ Hyperideal.span S₂ ≤ I := fun hle ↦ hyv' ((Hyperideal.span_le.mp hle).trans hyI)
    have hmul : ¬ Hyperideal.span S₁ * Hyperideal.span S₂ ≤ I := fun hle ↦
      (hP.2 hle).elim h1 h2
    have hmul' : ¬ (Hyperideal.span S₁ * Hyperideal.span S₂).radical ≤ I.radical := fun hle ↦
      hmul (Hyperideal.le_radical.trans (hP.radical ▸ hle))
    rw [← zeroLocus_subset_zeroLocus_iff, zeroLocus_mul,
      zeroLocus_span, zeroLocus_span, ← huS, ← hvS] at hmul'
    rw [Set.not_subset] at hmul'
    rcases hmul' with ⟨z, hzI, hzn⟩
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hzn
    exact ⟨z, hzI, hzn.1, hzn.2⟩

theorem isIrreducible_zeroLocus_iff (I : Hyperideal R) :
    IsIrreducible (zeroLocus (I : Set R)) ↔ I.radical.IsPrime := by
  rw [← zeroLocus_radical I]
  exact isIrreducible_zeroLocus_iff_of_radical I.radical Hyperideal.radical_idem

theorem isIrreducible_iff_vanishingHyperideal_isPrime {s : Set (KrasnerSpectrum R)} :
    IsIrreducible s ↔ (vanishingHyperideal s).IsPrime := by
  rw [← isIrreducible_iff_closure, ← zeroLocus_vanishingHyperideal_eq_closure,
    isIrreducible_zeroLocus_iff]
  rcases (isClosed_iff_zeroLocus_hyperideal (closure s)).mp isClosed_closure with ⟨I, hI⟩
  have hvan : vanishingHyperideal s = I.radical := by
    calc
      vanishingHyperideal s = vanishingHyperideal (closure s) := by
        refine le_antisymm
          (subset_zeroLocus_iff_le_vanishingHyperideal.mp
            ((isClosed_zeroLocus _).closure_subset_iff.mpr
              (subset_zeroLocus_vanishingHyperideal s)))
          (vanishingHyperideal_anti subset_closure)
      _ = vanishingHyperideal (zeroLocus (I : Set R)) := by rw [hI]
      _ = I.radical := vanishingHyperideal_zeroLocus_eq_radical I
  rw [hvan, Hyperideal.radical_idem]

/-- `KrasnerSpectrum R` is irreducible if and only if `Hyperideal.nilradical R` is prime. -/
theorem irreducibleSpace_iff_nilradical_isPrime :
    IrreducibleSpace (KrasnerSpectrum R) ↔ (Hyperideal.nilradical R).IsPrime := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← zeroLocus_bot, isIrreducible_zeroLocus_iff]
  rfl

/-- If `R` is an integral Krasner hyperdomain, then `KrasnerSpectrum R` is irreducible. -/
theorem irreducibleSpace_of_isKrasnerDomain [IsKrasnerDomain R] :
    IrreducibleSpace (KrasnerSpectrum R) := by
  rw [irreducibleSpace_iff_nilradical_isPrime]
  have hbot : Hyperideal.nilradical R = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨n, hxn⟩ ↦ ?_
    rw [Hyperideal.mem_bot] at hxn ⊢
    induction n with
    | zero =>
      simp only [pow_zero] at hxn
      exact absurd hxn one_ne_zero
    | succ k ih =>
      rw [pow_succ, mul_eq_zero] at hxn
      exact hxn.elim ih id
  have hne_top : (⊥ : Hyperideal R) ≠ ⊤ := fun htop ↦
    zero_ne_one (Hyperideal.mem_bot.mp (htop ▸ trivial : (1 : R) ∈ (⊥ : Hyperideal R))).symm
  rw [hbot, Hyperideal.isPrime_iff_mem_mul]
  refine ⟨hne_top, fun a b hab ↦ ?_⟩
  rw [Hyperideal.mem_bot, mul_eq_zero] at hab
  exact hab.imp id id

/-- If `R` is a Noetherian commutative Krasner hyperring, then `KrasnerSpectrum R` is a
Noetherian topological space. -/
theorem noetherianSpace_of_isNoetherian (hNoeth : Hyperideal.IsNoetherian R) :
    TopologicalSpace.NoetherianSpace (KrasnerSpectrum R) := by
  refine ((TopologicalSpace.noetherianSpace_tfae (KrasnerSpectrum R)).out 1 2).mpr ?_
  refine Subrelation.wf (r := InvImage (· > ·)
      (fun Z : TopologicalSpace.Closeds (KrasnerSpectrum R) ↦ vanishingHyperideal Z.carrier))
    (fun {Z₁ Z₂} hlt ↦ ?_) (InvImage.wf _ hNoeth)
  change vanishingHyperideal Z₂.carrier < vanishingHyperideal Z₁.carrier
  refine lt_of_le_of_ne (vanishingHyperideal_anti hlt.le) fun heq ↦ hlt.ne ?_
  have h1 := zeroLocus_vanishingHyperideal_eq_closure (Z₁ : Set (KrasnerSpectrum R))
  have h2 := zeroLocus_vanishingHyperideal_eq_closure (Z₂ : Set (KrasnerSpectrum R))
  rw [Z₁.isClosed.closure_eq] at h1
  rw [Z₂.isClosed.closure_eq] at h2
  exact TopologicalSpace.Closeds.ext
    (h1.symm.trans ((congrArg (fun I : Hyperideal R ↦ zeroLocus (I : Set R)) heq.symm).trans h2))

end ZariskiTopology
end KrasnerSpectrum

namespace KrasnerMaxSpectrum
variable {R : Type u} [CommKrasnerHyperring R]

/-- Subspace Zariski topology on `KrasnerMaxSpectrum R` induced from `KrasnerSpectrum R`. -/
instance instTopologicalSpace : TopologicalSpace (KrasnerMaxSpectrum R) :=
  TopologicalSpace.induced toKrasnerSpectrum inferInstance

theorem isInducing_toKrasnerSpectrum :
    Topology.IsInducing (toKrasnerSpectrum (R := R)) := ⟨rfl⟩

theorem isEmbedding_toKrasnerSpectrum :
    Topology.IsEmbedding (toKrasnerSpectrum (R := R)) :=
  ⟨isInducing_toKrasnerSpectrum, toKrasnerSpectrum_injective⟩

end KrasnerMaxSpectrum

/-! ### Section 4: Functoriality, Quotients, Localization, Products, and Krull Dimension -/

namespace KrasnerSpectrum

section Comap
variable {R : Type u} {S : Type v} {T : Type w}
  [CommKrasnerHyperring R] [CommKrasnerHyperring S] [CommKrasnerHyperring T]

/-- Preimage of a prime hyperideal under a unital good Krasner homomorphism is prime. -/
theorem comap_isPrime (φ : UnitalKrasnerHom R S) {P : Hyperideal S} (hP : P.IsPrime) :
    (Hyperideal.comap φ.toKrasnerHom P).IsPrime := by
  rw [Hyperideal.isPrime_iff_mem_mul]
  refine ⟨fun htop ↦ hP.1 ?_, fun a b hab ↦ ?_⟩
  · have h1 : (1 : R) ∈ Hyperideal.comap φ.toKrasnerHom P := by rw [htop]; trivial
    change φ 1 ∈ P at h1
    rw [φ.map_one] at h1
    exact Hyperideal.eq_top_iff_one_mem.mpr h1
  · exact (Hyperideal.isPrime_iff_mem_mul.mp hP).2 (φ a) (φ b) (by rw [← φ.map_mul]; exact hab)

/-- Continuous contravariant map `C(KrasnerSpectrum S, KrasnerSpectrum R)` induced by a unital good
Krasner homomorphism `φ : UnitalKrasnerHom R S`. -/
def comap (φ : UnitalKrasnerHom R S) : C(KrasnerSpectrum S, KrasnerSpectrum R) where
  toFun y := ⟨Hyperideal.comap φ.toKrasnerHom y.asHyperideal, comap_isPrime φ y.isPrime⟩
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    rcases (isClosed_iff_zeroLocus Z).mp hZ with ⟨U, rfl⟩
    have hpre : (fun y : KrasnerSpectrum S ↦
        (⟨Hyperideal.comap φ.toKrasnerHom y.asHyperideal, comap_isPrime φ y.isPrime⟩ :
          KrasnerSpectrum R)) ⁻¹' zeroLocus U = zeroLocus (φ '' U) := by
      ext y
      simp only [Set.mem_preimage, mem_zeroLocus, Set.image_subset_iff]
      rfl
    rw [hpre]
    exact isClosed_zeroLocus _

@[simp] theorem asHyperideal_comap (φ : UnitalKrasnerHom R S) (y : KrasnerSpectrum S) :
    (comap φ y).asHyperideal = Hyperideal.comap φ.toKrasnerHom y.asHyperideal := rfl

@[simp] theorem comap_id :
    comap (UnitalKrasnerHom.id R) = ContinuousMap.id (KrasnerSpectrum R) := by
  ext x; rfl

theorem comap_comp (ψ : UnitalKrasnerHom S T) (φ : UnitalKrasnerHom R S) :
    comap (ψ.comp φ) = (comap φ).comp (comap ψ) := by
  ext z; rfl

@[simp] theorem preimage_zeroLocus_eq_zeroLocus_image (φ : UnitalKrasnerHom R S) (U : Set R) :
    comap φ ⁻¹' zeroLocus U = zeroLocus (φ '' U) := by
  ext y
  simp only [Set.mem_preimage, mem_zeroLocus, Set.image_subset_iff]
  rfl

theorem preimage_zeroLocus_hyperideal (φ : UnitalKrasnerHom R S) (I : Hyperideal R) :
    comap φ ⁻¹' zeroLocus (I : Set R) =
      zeroLocus (Hyperideal.map φ.toKrasnerHom I : Set S) := by
  rw [preimage_zeroLocus_eq_zeroLocus_image, Hyperideal.map_def, zeroLocus_span]
  rfl

@[simp] theorem preimage_basicOpen (φ : UnitalKrasnerHom R S) (r : R) :
    comap φ ⁻¹' basicOpen r = basicOpen (φ r) := by
  ext y; rfl

lemma unitalKrasnerHom_map_pow (φ : UnitalKrasnerHom R S) (r : R) :
    ∀ n : ℕ, φ (r ^ n) = φ r ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, φ.map_mul, unitalKrasnerHom_map_pow φ r n]

theorem vanishingHyperideal_range_comap (φ : UnitalKrasnerHom R S) :
    vanishingHyperideal (Set.range (comap φ)) = (Hyperideal.ker φ.toKrasnerHom).radical := by
  ext r
  change r ∈ vanishingHyperideal (Set.range (comap φ)) ↔
    r ∈ (Hyperideal.ker φ.toKrasnerHom).radical
  rw [vanishingHyperideal, ← SetLike.mem_coe, Hyperideal.coe_sInf, Set.mem_iInter₂]
  have h1 : (∀ I ∈ asHyperideal '' Set.range (comap φ), r ∈ (I : Set R)) ↔
      ∀ y : KrasnerSpectrum S, φ r ∈ y.asHyperideal := by
    refine ⟨fun h y ↦ h (comap φ y).asHyperideal ⟨comap φ y, ⟨y, rfl⟩, rfl⟩, ?_⟩
    rintro h _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact h y
  have h2 : (∀ y : KrasnerSpectrum S, φ r ∈ y.asHyperideal) ↔
      φ r ∈ Hyperideal.nilradical S := by
    rw [Hyperideal.nilradical_eq_sInf, ← SetLike.mem_coe, Hyperideal.coe_sInf, Set.mem_iInter₂]
    exact ⟨fun h P hP ↦ h ⟨P, hP⟩, fun h y ↦ h y.asHyperideal y.isPrime⟩
  rw [h1, h2, Hyperideal.mem_nilradical_iff, Hyperideal.mem_radical_iff]
  exact exists_congr fun n ↦ by
    rw [Hyperideal.mem_ker]
    change φ r ^ n = 0 ↔ φ (r ^ n) = 0
    rw [unitalKrasnerHom_map_pow]

theorem closure_range_comap (φ : UnitalKrasnerHom R S) :
    closure (Set.range (comap φ)) = zeroLocus (Hyperideal.ker φ.toKrasnerHom : Set R) := by
  rw [← zeroLocus_vanishingHyperideal_eq_closure, vanishingHyperideal_range_comap,
    zeroLocus_radical]

theorem denseRange_comap_iff (φ : UnitalKrasnerHom R S) :
    DenseRange (comap φ) ↔ Hyperideal.ker φ.toKrasnerHom ≤ Hyperideal.nilradical R := by
  rw [denseRange_iff_closure_range, closure_range_comap, ← zeroLocus_bot,
    zeroLocus_eq_zeroLocus_iff]
  change (Hyperideal.ker φ.toKrasnerHom).radical = Hyperideal.nilradical R ↔ _
  refine ⟨fun h ↦ h ▸ Hyperideal.le_radical,
    fun h ↦ le_antisymm ?_ (Hyperideal.radical_mono bot_le)⟩
  have hrad := Hyperideal.radical_mono h
  change (Hyperideal.ker φ.toKrasnerHom).radical ≤ (⊥ : Hyperideal R).radical.radical at hrad
  rwa [Hyperideal.radical_idem] at hrad

end Comap

section QuotientAndLocalization
variable {R : Type u} [CommKrasnerHyperring R]

/-- Pushforward of a prime hyperideal `P ≥ I` to the quotient `R ⧸ I`. -/
def quotientPrimeOfLe (I P : Hyperideal R) (_hIP : I ≤ P) (_hP : P.IsPrime) :
    Hyperideal (R ⧸ I) where
  carrier := Hyperideal.mkQ I '' (P : Set R)
  zero_mem' := ⟨0, P.zero_mem, (Hyperideal.mkQ I).map_zero⟩
  hadd_subset' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ z hz
    rw [← (Hyperideal.mkQ I).image_hadd] at hz
    rcases hz with ⟨c, hc, rfl⟩
    exact ⟨c, P.hadd_subset ha hb hc, rfl⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, P.neg_mem ha, (Hyperideal.mkQ I).map_neg a⟩
  mul_left_mem' q _ hq := by
    obtain ⟨a, ha, rfl⟩ := hq
    revert q
    refine _root_.Quotient.ind fun r ↦ ⟨r * a, P.mul_left_mem r ha, rfl⟩
  mul_right_mem' {a} q hq := by
    obtain ⟨x, hx, rfl⟩ := hq
    revert q
    refine _root_.Quotient.ind fun r ↦ ⟨x * r, P.mul_right_mem r hx, rfl⟩

lemma comap_quotientPrimeOfLe (I P : Hyperideal R) (hIP : I ≤ P) (hP : P.IsPrime) :
    Hyperideal.comap (Hyperideal.mkQ I) (quotientPrimeOfLe I P hIP hP) = P := by
  ext x
  change Hyperideal.mkQ I x ∈ quotientPrimeOfLe I P hIP hP ↔ x ∈ P
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦
    show Hyperideal.mkQ I x ∈ (quotientPrimeOfLe I P hIP hP : Set (R ⧸ I)) from ⟨x, hx, rfl⟩⟩
  obtain ⟨d, hd, hdI⟩ := AddSubhypergroup.quotientRel_iff.mp (_root_.Quotient.exact hax)
  have hrev := (Polygroup.mem_hadd_rev hd).2
  have hx' : x ∈ HyperAdd.hadd a (-d) := by
    have hneg : -(-x) ∈ (- ·) '' HyperAdd.hadd (-a) d := ⟨-x, hrev, rfl⟩
    rw [neg_neg, AddCanonicalHypergroup.image_neg_hadd, neg_neg] at hneg
    exact hneg
  exact P.hadd_subset ha (P.neg_mem (hIP hdI)) hx'

lemma isPrime_quotientPrimeOfLe (I P : Hyperideal R) (hIP : I ≤ P) (hP : P.IsPrime) :
    (quotientPrimeOfLe I P hIP hP).IsPrime := by
  rw [Hyperideal.isPrime_iff_mem_mul]
  refine ⟨fun htop ↦ hP.1 ?_, fun q₁ q₂ hq ↦ ?_⟩
  · have h1 : (1 : R) ∈ Hyperideal.comap (Hyperideal.mkQ I) (quotientPrimeOfLe I P hIP hP) := by
      change Hyperideal.mkQ I 1 ∈ quotientPrimeOfLe I P hIP hP
      rw [htop]; trivial
    rw [comap_quotientPrimeOfLe] at h1
    exact Hyperideal.eq_top_iff_one_mem.mpr h1
  · revert hq
    refine _root_.Quotient.ind₂ (fun a b hab ↦ ?_) q₁ q₂
    have hab' : a * b ∈ Hyperideal.comap (Hyperideal.mkQ I) (quotientPrimeOfLe I P hIP hP) := hab
    rw [comap_quotientPrimeOfLe] at hab'
    exact ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 a b hab').imp
      (fun ha ↦ show Hyperideal.mkQ I a ∈ (quotientPrimeOfLe I P hIP hP : Set (R ⧸ I)) from
        ⟨a, ha, rfl⟩)
      (fun hb ↦ show Hyperideal.mkQ I b ∈ (quotientPrimeOfLe I P hIP hP : Set (R ⧸ I)) from
        ⟨b, hb, rfl⟩)

theorem range_comap_mkUnitalQ (I : Hyperideal R) :
    Set.range (comap (Hyperideal.mkUnitalQ I)) = zeroLocus (I : Set R) := by
  ext x
  refine ⟨?_, fun hxI ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    intro a haI
    change Hyperideal.mkQ I a ∈ y.asHyperideal
    have h0 : Hyperideal.mkQ I a = 0 :=
      Hyperideal.mem_ker.mp ((Hyperideal.ker_mkQ I).symm ▸ haI)
    rw [h0]; exact y.asHyperideal.zero_mem
  · refine ⟨⟨quotientPrimeOfLe I x.asHyperideal hxI x.isPrime,
        isPrime_quotientPrimeOfLe I x.asHyperideal hxI x.isPrime⟩, ?_⟩
    exact KrasnerSpectrum.ext (comap_quotientPrimeOfLe I x.asHyperideal hxI x.isPrime)

/-- The canonical quotient homomorphism `R → R ⧸ I` induces a closed embedding
`KrasnerSpectrum (R ⧸ I) → KrasnerSpectrum R` onto `zeroLocus I`. -/
theorem isClosedEmbedding_comap_mkUnitalQ (I : Hyperideal R) :
    Topology.IsClosedEmbedding (comap (Hyperideal.mkUnitalQ I)) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (comap (Hyperideal.mkUnitalQ I)).continuous ?_ ?_
  · intro y₁ y₂ h
    refine KrasnerSpectrum.ext (SetLike.ext fun q ↦ _root_.Quotient.inductionOn q fun r ↦ ?_)
    exact SetLike.ext_iff.mp (congrArg KrasnerSpectrum.asHyperideal h) r
  · intro U hU
    rcases (isClosed_iff_zeroLocus U).mp hU with ⟨S, rfl⟩
    have himg : comap (Hyperideal.mkUnitalQ I) '' zeroLocus S =
        zeroLocus ((Hyperideal.mkUnitalQ I) ⁻¹' S ∪ (I : Set R)) := by
      ext x
      simp only [Set.mem_image, mem_zeroLocus, Set.union_subset_iff]
      constructor
      · rintro ⟨y, hyS, rfl⟩
        refine ⟨fun r hr ↦ hyS hr, fun a haI ↦ ?_⟩
        change Hyperideal.mkQ I a ∈ y.asHyperideal
        have h0 : Hyperideal.mkQ I a = 0 :=
          Hyperideal.mem_ker.mp ((Hyperideal.ker_mkQ I).symm ▸ haI)
        rw [h0]; exact y.asHyperideal.zero_mem
      · rintro ⟨hpre, hxI⟩
        refine ⟨⟨quotientPrimeOfLe I x.asHyperideal hxI x.isPrime,
            isPrime_quotientPrimeOfLe I x.asHyperideal hxI x.isPrime⟩, fun q hqS ↦ ?_,
          KrasnerSpectrum.ext (comap_quotientPrimeOfLe I x.asHyperideal hxI x.isPrime)⟩
        obtain ⟨r, rfl⟩ := Hyperideal.mkQ_surjective I q
        exact show Hyperideal.mkQ I r ∈
          (quotientPrimeOfLe I x.asHyperideal hxI x.isPrime : Set (R ⧸ I)) from ⟨r, hpre hqS, rfl⟩
    rw [himg]
    exact isClosed_zeroLocus _

/-- Homeomorphism between `KrasnerSpectrum (R ⧸ I)` and the closed subspace `zeroLocus I`. -/
noncomputable def quotientHomeomorphZeroLocus (I : Hyperideal R) :
    KrasnerSpectrum (R ⧸ I) ≃ₜ zeroLocus (I : Set R) :=
  (isClosedEmbedding_comap_mkUnitalQ I).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_mkUnitalQ I))

/-- Homeomorphism `KrasnerSpectrum (R ⧸ Hyperideal.nilradical R) ≃ₜ KrasnerSpectrum R`. -/
noncomputable def nilradicalQuotientHomeomorph :
    KrasnerSpectrum (R ⧸ Hyperideal.nilradical R) ≃ₜ KrasnerSpectrum R :=
  (quotientHomeomorphZeroLocus (Hyperideal.nilradical R)).trans
    ((Homeomorph.setCongr (by
        change zeroLocus (((⊥ : Hyperideal R).radical : Hyperideal R) : Set R) = Set.univ
        rw [zeroLocus_radical, zeroLocus_bot])).trans
      (Homeomorph.Set.univ (KrasnerSpectrum R)))

theorem range_comap_locMkHom (S : Submonoid R) :
    Set.range (comap (KrasnerLocalization.mkHom S)) =
      {x : KrasnerSpectrum R | Disjoint (x.asHyperideal : Set R) S} := by
  ext x
  refine ⟨?_, fun hdisj ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact KrasnerLocalization.comap_mkHom_disjoint y.isPrime
  · let iso := KrasnerLocalization.primeOrderIso S
    refine ⟨⟨(iso ⟨x.asHyperideal, x.isPrime, hdisj⟩).1,
      (iso ⟨x.asHyperideal, x.isPrime, hdisj⟩).2⟩, ?_⟩
    exact KrasnerSpectrum.ext
      (congrArg Subtype.val (iso.left_inv ⟨x.asHyperideal, x.isPrime, hdisj⟩))

lemma map_comap_locMkHom_eq (S : Submonoid R) (I : Hyperideal (KrasnerLocalization S)) :
    Hyperideal.map (KrasnerLocalization.mkHom S).toKrasnerHom
      (Hyperideal.comap (KrasnerLocalization.mkHom S).toKrasnerHom I) = I := by
  have heq : Hyperideal.map (KrasnerLocalization.mkHom S).toKrasnerHom
      (Hyperideal.comap (KrasnerLocalization.mkHom S).toKrasnerHom I) =
      KrasnerLocalization.mapIdeal S
        (Hyperideal.comap (KrasnerLocalization.locKrasnerHom S) I) := by
    refine le_antisymm (Hyperideal.span_le.mpr ?_) (fun q ⟨a, ha, s, hq⟩ ↦ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact KrasnerLocalization.mk_mem_mapIdeal ha 1
    · rw [hq, show KrasnerLocalization.mk S a s =
          KrasnerLocalization.mk S a 1 * KrasnerLocalization.mk S 1 s by
        rw [KrasnerLocalization.mk_mul, mul_one, one_mul]]
      exact Hyperideal.mul_right_mem _ _ (Hyperideal.subset_span ⟨a, ha, rfl⟩)
  rw [heq, KrasnerLocalization.mapIdeal_comap_eq]

/-- The canonical localization map `R → KrasnerLocalization S` induces a topological embedding
`KrasnerSpectrum (KrasnerLocalization S) → KrasnerSpectrum R`. -/
theorem isEmbedding_comap_locMkHom (S : Submonoid R) :
    Topology.IsEmbedding (comap (KrasnerLocalization.mkHom S)) where
  eq_induced := by
    refine TopologicalSpace.ext_isClosed fun Z ↦ ?_
    simp_rw [isClosed_induced_iff, isClosed_iff_zeroLocus_hyperideal,
      @eq_comm _ _ (zeroLocus _), exists_exists_eq_and, preimage_zeroLocus_hyperideal]
    refine ⟨fun ⟨I, hI⟩ ↦ ⟨Hyperideal.comap (KrasnerLocalization.mkHom S).toKrasnerHom I, ?_⟩,
      fun ⟨J, hJ⟩ ↦ ⟨Hyperideal.map (KrasnerLocalization.mkHom S).toKrasnerHom J, hJ⟩⟩
    rw [map_comap_locMkHom_eq, hI]
  injective y₁ y₂ h := by
    let iso := KrasnerLocalization.primeOrderIso S
    have hsub : iso.symm ⟨y₁.asHyperideal, y₁.isPrime⟩ =
        iso.symm ⟨y₂.asHyperideal, y₂.isPrime⟩ :=
      Subtype.ext (congrArg KrasnerSpectrum.asHyperideal h)
    exact KrasnerSpectrum.ext (congrArg Subtype.val (iso.symm.injective hsub))

end QuotientAndLocalization

section Product
variable (R : Type u) (S : Type v) [CommKrasnerHyperring R] [CommKrasnerHyperring S]

/-- Inclusion of `KrasnerSpectrum R` into `KrasnerSpectrum (KrasnerProd R S)`. -/
def prodInl (x : KrasnerSpectrum R) : KrasnerSpectrum (KrasnerProd R S) :=
  comap (KrasnerProd.fstUnitalHom (R := R) (S := S)) x

/-- Inclusion of `KrasnerSpectrum S` into `KrasnerSpectrum (KrasnerProd R S)`. -/
def prodInr (y : KrasnerSpectrum S) : KrasnerSpectrum (KrasnerProd R S) :=
  comap (KrasnerProd.sndUnitalHom (R := R) (S := S)) y

lemma prod_prime_cases (z : KrasnerSpectrum (KrasnerProd R S)) :
    (∃ x : KrasnerSpectrum R, prodInl R S x = z) ∨
      (∃ y : KrasnerSpectrum S, prodInr R S y = z) := by
  have h0 : (⟨1, 0⟩ : KrasnerProd R S) * ⟨0, 1⟩ ∈ z.asHyperideal := by
    rw [KrasnerProd.mul_one_zero_zero_one]; exact z.asHyperideal.zero_mem
  rcases (Hyperideal.isPrime_iff_mem_mul.mp z.isPrime).2 ⟨1, 0⟩ ⟨0, 1⟩ h0 with h10 | h01
  · right
    let Q : Hyperideal S :=
      { carrier := {s : S | (⟨0, s⟩ : KrasnerProd R S) ∈ z.asHyperideal}
        zero_mem' := z.asHyperideal.zero_mem
        hadd_subset' := fun {a b} ha hb c hc ↦
          z.asHyperideal.hadd_subset ha hb ⟨by simp, hc⟩
        neg_mem' := fun {a} ha ↦ by
          change (⟨0, -a⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (-0 : R) = 0 := Polygroup.neg_zero
          rw [← h0, KrasnerProd.mk_neg]
          exact z.asHyperideal.neg_mem ha
        mul_left_mem' := fun r {a} ha ↦ by
          change (⟨0, r * a⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (0 : R) * 0 = 0 := zero_mul 0
          rw [← h0, KrasnerProd.mk_mul]
          exact z.asHyperideal.mul_left_mem ⟨0, r⟩ ha
        mul_right_mem' := fun {a} r ha ↦ by
          change (⟨0, a * r⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (0 : R) * 0 = 0 := zero_mul 0
          rw [← h0, KrasnerProd.mk_mul]
          exact z.asHyperideal.mul_right_mem ⟨0, r⟩ ha }
    have hQ : Q.IsPrime := by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ z.isPrime.1 ?_, fun a b hab ↦ ?_⟩
      · have h01' : (⟨0, 1⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
          change (1 : S) ∈ Q; rw [htop]; trivial
        have h1 : (1 : KrasnerProd R S) ∈ z.asHyperideal := by
          have hmem : (1 : KrasnerProd R S) ∈ HyperAdd.hadd (⟨1, 0⟩ : KrasnerProd R S) ⟨0, 1⟩ := by
            simp
          exact z.asHyperideal.hadd_subset h10 h01' hmem
        exact Hyperideal.eq_top_iff_one_mem.mpr h1
      · have hab' : (⟨0, a⟩ : KrasnerProd R S) * ⟨0, b⟩ ∈ z.asHyperideal := by
          change (⟨0 * 0, a * b⟩ : KrasnerProd R S) ∈ z.asHyperideal
          rw [zero_mul]; exact hab
        exact (Hyperideal.isPrime_iff_mem_mul.mp z.isPrime).2 ⟨0, a⟩ ⟨0, b⟩ hab'
    refine ⟨⟨Q, hQ⟩, ?_⟩
    ext ⟨r, s⟩
    change (⟨0, s⟩ : KrasnerProd R S) ∈ z.asHyperideal ↔ ⟨r, s⟩ ∈ z.asHyperideal
    have hr0 : (⟨r, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
      have hm : (⟨r, 0⟩ : KrasnerProd R S) * ⟨1, 0⟩ ∈ z.asHyperideal :=
        z.asHyperideal.mul_left_mem ⟨r, 0⟩ h10
      have hmul : (⟨r, 0⟩ : KrasnerProd R S) * ⟨1, 0⟩ = ⟨r, 0⟩ :=
        KrasnerProd.ext (mul_one r) (zero_mul 0)
      exact hmul ▸ hm
    refine ⟨fun h0s ↦ z.asHyperideal.hadd_subset hr0 h0s (by simp), fun hrs ↦ ?_⟩
    have hnr0 : (⟨-r, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
      have h0 : (-0 : S) = 0 := Polygroup.neg_zero
      rw [← h0, KrasnerProd.mk_neg]
      exact z.asHyperideal.neg_mem hr0
    exact z.asHyperideal.hadd_subset hrs hnr0 (by simp)
  · left
    let P : Hyperideal R :=
      { carrier := {r : R | (⟨r, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal}
        zero_mem' := z.asHyperideal.zero_mem
        hadd_subset' := fun {a b} ha hb c hc ↦
          z.asHyperideal.hadd_subset ha hb ⟨hc, by simp⟩
        neg_mem' := fun {a} ha ↦ by
          change (⟨-a, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (-0 : S) = 0 := Polygroup.neg_zero
          rw [← h0, KrasnerProd.mk_neg]
          exact z.asHyperideal.neg_mem ha
        mul_left_mem' := fun r {a} ha ↦ by
          change (⟨r * a, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (0 : S) * 0 = 0 := zero_mul 0
          rw [← h0, KrasnerProd.mk_mul]
          exact z.asHyperideal.mul_left_mem ⟨r, 0⟩ ha
        mul_right_mem' := fun {a} r ha ↦ by
          change (⟨a * r, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal
          have h0 : (0 : S) * 0 = 0 := zero_mul 0
          rw [← h0, KrasnerProd.mk_mul]
          exact z.asHyperideal.mul_right_mem ⟨r, 0⟩ ha }
    have hP : P.IsPrime := by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ z.isPrime.1 ?_, fun a b hab ↦ ?_⟩
      · have h10' : (⟨1, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
          change (1 : R) ∈ P; rw [htop]; trivial
        have h1 : (1 : KrasnerProd R S) ∈ z.asHyperideal := by
          have hmem : (1 : KrasnerProd R S) ∈ HyperAdd.hadd (⟨1, 0⟩ : KrasnerProd R S) ⟨0, 1⟩ := by
            simp
          exact z.asHyperideal.hadd_subset h10' h01 hmem
        exact Hyperideal.eq_top_iff_one_mem.mpr h1
      · have hab' : (⟨a, 0⟩ : KrasnerProd R S) * ⟨b, 0⟩ ∈ z.asHyperideal := by
          change (⟨a * b, 0 * 0⟩ : KrasnerProd R S) ∈ z.asHyperideal
          rw [zero_mul]; exact hab
        exact (Hyperideal.isPrime_iff_mem_mul.mp z.isPrime).2 ⟨a, 0⟩ ⟨b, 0⟩ hab'
    refine ⟨⟨P, hP⟩, ?_⟩
    ext ⟨r, s⟩
    change (⟨r, 0⟩ : KrasnerProd R S) ∈ z.asHyperideal ↔ ⟨r, s⟩ ∈ z.asHyperideal
    have h0s : (⟨0, s⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
      have hm : (⟨0, s⟩ : KrasnerProd R S) * ⟨0, 1⟩ ∈ z.asHyperideal :=
        z.asHyperideal.mul_left_mem ⟨0, s⟩ h01
      have hmul : (⟨0, s⟩ : KrasnerProd R S) * ⟨0, 1⟩ = ⟨0, s⟩ :=
        KrasnerProd.ext (zero_mul 0) (mul_one s)
      exact hmul ▸ hm
    refine ⟨fun hr0 ↦ z.asHyperideal.hadd_subset hr0 h0s (by simp), fun hrs ↦ ?_⟩
    have hn0s : (⟨0, -s⟩ : KrasnerProd R S) ∈ z.asHyperideal := by
      have h0 : (-0 : R) = 0 := Polygroup.neg_zero
      rw [← h0, KrasnerProd.mk_neg]
      exact z.asHyperideal.neg_mem h0s
    exact z.asHyperideal.hadd_subset hrs hn0s (by simp)

/-- Disjoint-union homeomorphism
`KrasnerSpectrum R ⊕ KrasnerSpectrum S ≃ₜ KrasnerSpectrum (KrasnerProd R S)`. -/
noncomputable def prodHomeomorph :
    KrasnerSpectrum R ⊕ KrasnerSpectrum S ≃ₜ KrasnerSpectrum (KrasnerProd R S) := by
  let toFun : KrasnerSpectrum R ⊕ KrasnerSpectrum S → KrasnerSpectrum (KrasnerProd R S) :=
    Sum.elim (prodInl R S) (prodInr R S)
  have hbij : Function.Bijective toFun := by
    refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
    · cases a with
      | inl x₁ =>
        cases b with
        | inl x₂ =>
          congr 1
          ext r
          exact SetLike.ext_iff.mp (congrArg KrasnerSpectrum.asHyperideal h) ⟨r, 0⟩
        | inr y₂ =>
          exfalso
          have h01 : (1 : S) ∈ y₂.asHyperideal :=
            (SetLike.ext_iff.mp (congrArg KrasnerSpectrum.asHyperideal h) ⟨0, 1⟩).mp
              x₁.asHyperideal.zero_mem
          exact y₂.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h01)
      | inr y₁ =>
        cases b with
        | inl x₂ =>
          exfalso
          have h01 : (1 : S) ∈ y₁.asHyperideal :=
            (SetLike.ext_iff.mp (congrArg KrasnerSpectrum.asHyperideal h) ⟨0, 1⟩).mpr
              x₂.asHyperideal.zero_mem
          exact y₁.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h01)
        | inr y₂ =>
          congr 1
          ext s
          exact SetLike.ext_iff.mp (congrArg KrasnerSpectrum.asHyperideal h) ⟨0, s⟩
    · rcases prod_prime_cases R S z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
  let e : KrasnerSpectrum R ⊕ KrasnerSpectrum S ≃ KrasnerSpectrum (KrasnerProd R S) :=
    Equiv.ofBijective toFun hbij
  refine
    { toEquiv := e
      continuous_toFun := by
        change Continuous toFun
        exact (comap (KrasnerProd.fstUnitalHom (R := R) (S := S))).continuous.sumElim
          (comap (KrasnerProd.sndUnitalHom (R := R) (S := S))).continuous
      continuous_invFun := ?_ }
  rw [continuous_iff_isClosed]
  intro Z hZ
  rw [isClosed_sum_iff] at hZ
  rcases (isClosed_iff_zeroLocus_hyperideal _).mp hZ.1 with ⟨I, hI⟩
  rcases (isClosed_iff_zeroLocus_hyperideal _).mp hZ.2 with ⟨J, hJ⟩
  have himg : e.symm ⁻¹' Z =
      zeroLocus ({p : KrasnerProd R S | p.fst ∈ I ∧ p.snd ∈ J} : Set (KrasnerProd R S)) := by
    ext z
    rw [Set.mem_preimage, mem_zeroLocus]
    rcases prod_prime_cases R S z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hleft : e.symm (prodInl R S x) = Sum.inl x := e.symm_apply_apply (Sum.inl x)
      rw [hleft]
      change x ∈ Sum.inl ⁻¹' Z ↔ _
      rw [hI, mem_zeroLocus]
      refine ⟨fun hx p hp ↦ hx hp.1, fun hx r hrI ↦ ?_⟩
      exact hx (show (⟨r, 0⟩ : KrasnerProd R S) ∈ {p | p.fst ∈ I ∧ p.snd ∈ J} from
        ⟨hrI, J.zero_mem⟩)
    · have hright : e.symm (prodInr R S y) = Sum.inr y := e.symm_apply_apply (Sum.inr y)
      rw [hright]
      change y ∈ Sum.inr ⁻¹' Z ↔ _
      rw [hJ, mem_zeroLocus]
      refine ⟨fun hy p hp ↦ hy hp.2, fun hy s hrJ ↦ ?_⟩
      exact hy (show (⟨0, s⟩ : KrasnerProd R S) ∈ {p | p.fst ∈ I ∧ p.snd ∈ J} from
        ⟨I.zero_mem, hrJ⟩)
  change IsClosed (e.symm ⁻¹' Z)
  rw [himg]
  exact isClosed_zeroLocus _

end Product

section KrullDimension

/-- Krull dimension `dim R` of a commutative Krasner hyperring, defined as `Order.krullDim` of its
prime spectrum ordered by hyperideal inclusion. -/
noncomputable def krullDim (R : Type u) [CommKrasnerHyperring R] : WithBot ℕ∞ :=
  Order.krullDim (KrasnerSpectrum R)

variable {R : Type u} [CommKrasnerHyperring R]

/-- Height `ht(P)` of a prime hyperideal `P ∈ KrasnerSpectrum R`. -/
noncomputable def height (x : KrasnerSpectrum R) : ℕ∞ :=
  Order.height x

/-- Every Krasner hyperfield has Krull dimension `0`. -/
theorem krullDim_eq_zero_of_krasnerHyperfield (K : Type u) [KrasnerHyperfield K] :
    krullDim K = 0 := by
  have hsub : Subsingleton (KrasnerSpectrum K) :=
    ⟨fun x y ↦ (KrasnerHyperfield.eq_bot_of_mem_spectrum x).trans
      (KrasnerHyperfield.eq_bot_of_mem_spectrum y).symm⟩
  have hne : Nonempty (KrasnerSpectrum K) := ⟨⟨⊥, KrasnerHyperfield.isPrime_bot⟩⟩
  exact Order.krullDim_eq_zero

/-- `KrasnerSpectrum R` is `T₁` if and only if every prime hyperideal of `R` is maximal. -/
theorem t1Space_iff_range_toKrasnerSpectrum_eq_univ :
    T1Space (KrasnerSpectrum R) ↔
      Set.range (KrasnerMaxSpectrum.toKrasnerSpectrum (R := R)) = Set.univ := by
  rw [KrasnerMaxSpectrum.range_toKrasnerSpectrum, Set.eq_univ_iff_forall]
  refine ⟨fun h x ↦ (isClosed_singleton_iff_isMaximal x).mp (h.t1 x),
    fun h ↦ ⟨fun x ↦ (isClosed_singleton_iff_isMaximal x).mpr (h x)⟩⟩

/-- `KrasnerSpectrum R` is `T₁` if and only if `krullDim R ≤ 0`. -/
theorem t1Space_iff_krullDim_le_zero :
    T1Space (KrasnerSpectrum R) ↔ krullDim R ≤ 0 := by
  rw [krullDim, Order.krullDim_nonpos_iff_forall_isMax]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · have hmax : x.asHyperideal.IsMaximal :=
      (isClosed_singleton_iff_isMaximal x).mp (h.t1 x)
    exact (KrasnerSpectrum.ext (isMaximal_eq_of_le hmax y.isPrime.1 hxy)).ge
  · rw [isClosed_singleton_iff_isMaximal]
    obtain ⟨M, hM, hxM⟩ := Hyperideal.exists_le_isMaximal x.isPrime.1
    by_contra hnotM
    have hlt : x < ⟨M, hM.isPrime⟩ := lt_of_le_of_ne hxM fun heq ↦
      hnotM ((congrArg KrasnerSpectrum.asHyperideal heq) ▸ hM)
    exact hlt.not_ge (h x hlt.le)

/-- `KrasnerSpectrum R` is Hausdorff (`T₂`) if and only if `krullDim R ≤ 0`. -/
theorem t2Space_iff_krullDim_le_zero :
    T2Space (KrasnerSpectrum R) ↔ krullDim R ≤ 0 := by
  refine ⟨fun _ ↦ t1Space_iff_krullDim_le_zero.mp inferInstance, fun hdim ↦ ?_⟩
  have ht1 : T1Space (KrasnerSpectrum R) := t1Space_iff_krullDim_le_zero.mpr hdim
  have hmax_all : ∀ z : KrasnerSpectrum R, IsMax z :=
    Order.krullDim_nonpos_iff_forall_isMax.mp hdim
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hxmax : x.asHyperideal.IsMaximal :=
    (isClosed_singleton_iff_isMaximal x).mp (ht1.t1 x)
  have hxny : ¬ x.asHyperideal ≤ y.asHyperideal := fun hle ↦
    hxy (KrasnerSpectrum.ext (isMaximal_eq_of_le hxmax y.isPrime.1 hle))
  rw [IsConcreteLE.not_le_iff_exists] at hxny
  rcases hxny with ⟨a, hax, hay⟩
  let S : Submonoid R :=
    { carrier := {s : R | s ∉ x.asHyperideal}
      one_mem' := fun h1 ↦ x.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)
      mul_mem' := fun {s₁ s₂} hs₁ hs₂ hmul ↦
        ((Hyperideal.isPrime_iff_mem_mul.mp x.isPrime).2 s₁ s₂ hmul).elim hs₁ hs₂ }
  have hdisj_x : Disjoint (x.asHyperideal : Set R) S := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
  let iso := KrasnerLocalization.primeOrderIso S
  let Qx : Hyperideal (KrasnerLocalization S) := KrasnerLocalization.mapIdeal S x.asHyperideal
  have hQx_nil : Qx ≤ Hyperideal.nilradical (KrasnerLocalization S) := by
    rw [Hyperideal.nilradical_eq_sInf]
    refine le_sInf fun Q hQmem ↦ ?_
    have hQ : Q.IsPrime := hQmem
    let Psub := iso.symm ⟨Q, hQ⟩
    have hPx : Psub.1 ≤ x.asHyperideal := fun r hr ↦ by
      by_contra hnr
      exact Set.disjoint_left.mp Psub.2.2 hr hnr
    have hPeq : Psub.1 = x.asHyperideal := by
      by_contra hne
      have hlt : (⟨Psub.1, Psub.2.1⟩ : KrasnerSpectrum R) < x :=
        lt_of_le_of_ne hPx (fun h ↦ hne (congrArg KrasnerSpectrum.asHyperideal h))
      exact hlt.not_ge (hmax_all ⟨Psub.1, Psub.2.1⟩ hlt.le)
    have hsub_eq : Psub = ⟨x.asHyperideal, x.isPrime, hdisj_x⟩ := Subtype.ext hPeq
    have hQeq : (⟨Q, hQ⟩ : {Q : Hyperideal (KrasnerLocalization S) // Q.IsPrime}) =
        iso ⟨x.asHyperideal, x.isPrime, hdisj_x⟩ := by
      rw [← hsub_eq]; exact (iso.apply_symm_apply ⟨Q, hQ⟩).symm
    exact (congrArg Subtype.val hQeq).ge
  have ha_nil : KrasnerLocalization.mk S a 1 ∈ Hyperideal.nilradical (KrasnerLocalization S) :=
    hQx_nil (KrasnerLocalization.mk_mem_mapIdeal hax 1)
  rcases Hyperideal.mem_nilradical_iff.mp ha_nil with ⟨n, hpow0⟩
  rw [KrasnerLocalization.mk_pow, KrasnerLocalization.mk_eq_zero_iff] at hpow0
  rcases hpow0 with ⟨s, hs⟩
  refine ⟨basicOpen (s : R), basicOpen a, isOpen_basicOpen (s : R),
    isOpen_basicOpen a, s.2, hay, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← basicOpen_mul, basicOpen_eq_empty_iff,
    Hyperideal.mem_nilradical_iff]
  refine ⟨n, ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero, mul_one] at hs
    exact absurd (hs ▸ x.asHyperideal.zero_mem) s.2
  | succ k =>
    calc ((s : R) * a) ^ (k + 1)
        = ((s : R) * a ^ (k + 1)) * (s : R) ^ k := by rw [mul_pow, pow_succ']; ac_rfl
      _ = 0 := by rw [hs, zero_mul]

end KrullDimension

end KrasnerSpectrum
