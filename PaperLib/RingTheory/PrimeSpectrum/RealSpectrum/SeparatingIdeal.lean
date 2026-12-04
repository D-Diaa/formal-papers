module

public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Algebra.Order.RealNullstellensatz

/-!
# Constructible Compactness, Tilde Extension, and Madden Separating Ideals

This module develops the constructible (patch) topology on `PaperLib.RealSpectrum R`, the
Artin–Lang tilde extension operator on semialgebraic sets over real closed fields, and Madden's
separating-ideal machinery for pointwise `max`/`min` representations.

## Main definitions

- `PaperLib.RealSpectrum.charMap`, `PaperLib.RealSpectrum.constructibleTopology`:
  characteristic Boolean embedding into `R → Bool` and the induced constructible (patch)
  topology on `PaperLib.RealSpectrum R`.
- `PaperLib.RealSpectrum.evalPoint`, `PaperLib.RealSpectrum.signAt`, `PaperLib.RealSpectrum.tilde`:
  point evaluation prime cones on `MvPolynomial σ R`, prime-cone sign maps, and the Artin–Lang
  tilde extension on subsets of `σ → R`.
- `PaperLib.RealSpectrum.separatingGenerators`, `PaperLib.RealSpectrum.separatingIdeal`,
  `PaperLib.RealSpectrum.setSeparatingGenerators`, `PaperLib.RealSpectrum.setSeparatingIdeal`:
  Madden's separating ideals $\langle \alpha, \beta \rangle$ and semialgebraic separating ideals
  $\langle U, V \rangle$.

## Main results

- `PaperLib.RealSpectrum.isClosedEmbedding_charMap`,
  `PaperLib.RealSpectrum.isCompact_univ_constructible`,
  `PaperLib.RealSpectrum.t2Space_constructible`,
  `PaperLib.RealSpectrum.compactSpace_constructible`,
  `PaperLib.RealSpectrum.isSetAlgebra_isClopen_constructible`: compactness, Hausdorffness, and
  constructible-clopen set algebra of `PaperLib.RealSpectrum R`.
- `PaperLib.RealSpectrum.exists_sign_eval_eq_signAt`,
  `PaperLib.RealSpectrum.mem_tilde_iff_of_presentation`,
  `PaperLib.RealSpectrum.tilde_compl`, `PaperLib.RealSpectrum.tilde_union`,
  `PaperLib.RealSpectrum.tilde_inter`, `PaperLib.RealSpectrum.tilde_sdiff`,
  `PaperLib.RealSpectrum.tilde_eq_empty_iff`,
  `PaperLib.RealSpectrum.isClopen_constructible_tilde`: Artin–Lang sign realization, Boolean
  homomorphism laws, monotonicity, and constructible clopenness of `tilde`.
- `PaperLib.RealSpectrum.mem_separatingIdeal_of_sandwich`,
  `PaperLib.RealSpectrum.mem_separatingIdeal_iff_exists_sub`,
  `PaperLib.RealSpectrum.sub_mem_separatingIdeal_of_max_min`,
  `PaperLib.RealSpectrum.exists_max_min_of_sub_mem_separatingIdeal`,
  `PaperLib.RealSpectrum.exists_max_min_eval_eq_of_sub_mem_separatingIdeal`,
  `PaperLib.RealSpectrum.setSeparatingIdeal_le_separatingIdeal`: order-convexity, difference of
  generators, Madden's abstract and semialgebraic `max_i min_j` sandwich criteria, and
  comparison with semialgebraic separating ideals.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-03718-8`.
- J. J. Madden, *Pierce-Birkhoff rings*, Archiv der Mathematik (1989).
  DOI: `10.1007/bf01199816`.
- M. Marshall, *Positive Polynomials and Sums of Squares*, AMS, 2008.
  DOI: `10.1090/surv/146`.
- N. Jacobson, *Basic Algebra II*, W. H. Freeman and Company, 1989. ISBN: `0-7167-1933-9`.
-/

public section

open TopologicalSpace Topology MeasureTheory MvPolynomial TauCeti

namespace PaperLib

namespace RealSpectrum

section ConstructibleTopology

/-- Characteristic Boolean indicator map $\chi : \mathrm{Sper}(R) \to \{0,1\}^R$ sending a prime
cone $\alpha$ to the predicate $a \mapsto \mathbf{1}_{a \in \alpha}$. -/
noncomputable def charMap {R : Type*} [CommRing R] (α : RealSpectrum R) (a : R) : Bool := by
  classical
  exact decide (a ∈ α)

/-- Explicit definitional formula for `PaperLib.RealSpectrum.charMap`. -/
theorem charMap_def {R : Type*} [CommRing R] (α : RealSpectrum R) (a : R) :
    charMap α a = by classical exact decide (a ∈ α) := by
  rfl

/-- The *constructible* (or *patch*) topology on `PaperLib.RealSpectrum R`, induced by `charMap`
from the product topology on `R → Bool`. -/
@[instance_reducible]
noncomputable def constructibleTopology (R : Type*) [CommRing R] :
    TopologicalSpace (RealSpectrum R) :=
  TopologicalSpace.induced charMap inferInstance

/-- Explicit definitional formula for `PaperLib.RealSpectrum.constructibleTopology`. -/
theorem constructibleTopology_def (R : Type*) [CommRing R] :
    constructibleTopology R = TopologicalSpace.induced charMap inferInstance := by
  rfl

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem charMap_eq_true_iff {α : RealSpectrum R} {a : R} :
    charMap α a = true ↔ a ∈ α := by
  classical
  simp [charMap]

@[simp, grind =]
theorem charMap_eq_false_iff {α : RealSpectrum R} {a : R} :
    charMap α a = false ↔ a ∉ α := by
  classical
  simp [charMap]

/-- `RealSpectrum.charMap` is injective. -/
theorem charMap_injective : Function.Injective (charMap (R := R)) := by
  intro α β h
  ext a
  have ha := congrFun h a
  rw [← charMap_eq_true_iff, ← charMap_eq_true_iff, ha]

/-- Characterization of the image `Set.range (charMap (R := R))` in `R → Bool` via the seven
prime-cone axioms. -/
theorem mem_range_charMap_iff {c : R → Bool} :
    c ∈ Set.range (charMap (R := R)) ↔
      c 0 = true ∧ c 1 = true ∧ c (-1) = false ∧
      (∀ a b, c a = true → c b = true → c (a + b) = true ∧ c (a * b) = true) ∧
      (∀ a, c a = true ∨ c (-a) = true) ∧
      (∀ a b, c (-(a * b)) = true → c a = true ∨ c b = true) := by
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨by simp, by simp, by simp, fun a b ha hb ↦ ?_, fun a ↦ ?_, fun a b h ↦ ?_⟩
    · simp only [charMap_eq_true_iff] at ha hb ⊢
      exact ⟨add_mem ha hb, mul_mem ha hb⟩
    · simp only [charMap_eq_true_iff]
      exact α.mem_or_neg_mem a
    · simp only [charMap_eq_true_iff] at h ⊢
      exact α.mem_or_mem_of_neg_mul_mem h
  · rintro ⟨h0, h1, hn1, hadd_mul, hspan, hord⟩
    let P : Subsemiring R :=
      { carrier := {a : R | c a = true}
        zero_mem' := h0
        one_mem' := h1
        add_mem' := fun {a b} ha hb ↦ (hadd_mul a b ha hb).1
        mul_mem' := fun {a b} ha hb ↦ (hadd_mul a b ha hb).2 }
    have hP_pre : P.IsPreordering :=
      { mem_of_isSquare := by
          rintro x ⟨y, rfl⟩
          rcases hspan y with hy | hny
          · exact (hadd_mul y y hy hy).2
          · simpa [P, neg_mul, mul_neg] using (hadd_mul (-y) (-y) hny hny).2
        neg_one_notMem := by
          change c (-1) ≠ true
          simp [hn1] }
    have hP : P.IsOrdering := hP_pre.isOrdering_iff.mpr fun a b h ↦ hord a b h
    refine ⟨⟨P, hP⟩, funext fun a ↦ ?_⟩
    by_cases ha : c a = true
    · rw [ha, charMap_eq_true_iff]; exact ha
    · have haf : c a = false := Bool.eq_false_iff.mpr ha
      rw [haf, charMap_eq_false_iff]; exact ha

/-- The image of `RealSpectrum.charMap` is closed in the product space `R → Bool`. -/
theorem isClosed_range_charMap : IsClosed (Set.range (charMap (R := R))) := by
  let cyl (r : R) (b : Bool) : Set (R → Bool) := {c | c r = b}
  have hcyl : ∀ r b, IsClosed (cyl r b) := fun r b ↦
    isClosed_singleton.preimage (continuous_apply r)
  have heq : Set.range (charMap (R := R)) =
      cyl 0 true ∩ cyl 1 true ∩ cyl (-1) false ∩
      (⋂ a : R, ⋂ b : R, cyl a false ∪ cyl b false ∪ cyl (a + b) true) ∩
      (⋂ a : R, ⋂ b : R, cyl a false ∪ cyl b false ∪ cyl (a * b) true) ∩
      (⋂ a : R, cyl a true ∪ cyl (-a) true) ∩
      (⋂ a : R, ⋂ b : R, cyl (-(a * b)) false ∪ cyl a true ∪ cyl b true) := by
    ext c
    rw [mem_range_charMap_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq, cyl,
      Bool.eq_false_iff, ne_eq]
    constructor
    · rintro ⟨h0, h1, hn1, hadd_mul, hspan, hord⟩
      refine ⟨⟨⟨⟨⟨⟨h0, h1⟩, by simpa using hn1⟩, fun a b ↦ ?_⟩, fun a b ↦ ?_⟩, hspan⟩,
        fun a b ↦ ?_⟩
      · by_cases ha : c a = true
        · by_cases hb : c b = true
          · exact Or.inr (hadd_mul a b ha hb).1
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
      · by_cases ha : c a = true
        · by_cases hb : c b = true
          · exact Or.inr (hadd_mul a b ha hb).2
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
      · by_cases hab : c (-(a * b)) = true
        · rcases hord a b hab with ha | hb
          · exact Or.inl (Or.inr ha)
          · exact Or.inr hb
        · exact Or.inl (Or.inl hab)
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, hn1⟩, hadd⟩, hmul⟩, hspan⟩, hord⟩
      refine ⟨h0, h1, ?_, fun a b ha hb ↦ ⟨?_, ?_⟩, hspan, fun a b hab ↦ ?_⟩
      · simpa using hn1
      · rcases hadd a b with (hna | hnb) | hab
        · exact absurd ha hna
        · exact absurd hb hnb
        · exact hab
      · rcases hmul a b with (hna | hnb) | hab
        · exact absurd ha hna
        · exact absurd hb hnb
        · exact hab
      · rcases hord a b with (hnab | ha) | hb
        · exact absurd hab hnab
        · exact Or.inl ha
        · exact Or.inr hb
  rw [heq]
  refine (((((((hcyl 0 true).inter (hcyl 1 true)).inter (hcyl (-1) false)).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcyl a false).union (hcyl b false)).union (hcyl (a + b) true))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcyl a false).union (hcyl b false)).union (hcyl (a * b) true))).inter
    (isClosed_iInter fun a ↦ (hcyl a true).union (hcyl (-a) true))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcyl (-(a * b)) false).union (hcyl a true)).union (hcyl b true)))

/-- `PaperLib.RealSpectrum.charMap` is a closed topological embedding from
`(RealSpectrum R, constructibleTopology R)` into `R → Bool`. -/
theorem isClosedEmbedding_charMap :
    @Topology.IsClosedEmbedding (RealSpectrum R) (R → Bool) (constructibleTopology R)
      inferInstance charMap := by
  let _ := constructibleTopology R
  exact
    { eq_induced := rfl
      injective := charMap_injective
      isClosed_range := isClosed_range_charMap }

/-- `(RealSpectrum R, constructibleTopology R)` is compact. -/
theorem isCompact_univ_constructible :
    @IsCompact (RealSpectrum R) (constructibleTopology R) Set.univ := by
  let _ := constructibleTopology R
  rw [← Set.preimage_univ (f := charMap (R := R))]
  exact isClosedEmbedding_charMap.isCompact_preimage isCompact_univ

/-- `(RealSpectrum R, constructibleTopology R)` is Hausdorff. -/
theorem t2Space_constructible : @T2Space (RealSpectrum R) (constructibleTopology R) :=
  let _ := constructibleTopology R
  isClosedEmbedding_charMap.isEmbedding.t2Space

/-- `(RealSpectrum R, constructibleTopology R)` is a `CompactSpace`. -/
theorem compactSpace_constructible : @CompactSpace (RealSpectrum R) (constructibleTopology R) :=
  let _ := constructibleTopology R
  ⟨isCompact_univ_constructible⟩

/-- Every strict positivity locus $\mathcal{P}(f)$ is clopen in `constructibleTopology R`. -/
theorem isClopen_constructible_posLocus (f : R) :
    @IsClopen (RealSpectrum R) (constructibleTopology R) (posLocus f) := by
  let _ := constructibleTopology R
  have hpre : posLocus f = charMap ⁻¹' {c : R → Bool | c (-f) = false} := by
    ext α; simp
  rw [hpre]
  have hcont : Continuous (fun α ↦ charMap α (-f)) :=
    (continuous_apply (-f) : Continuous fun c : R → Bool ↦ c (-f)).comp
      (@continuous_induced_dom (RealSpectrum R) (R → Bool) charMap inferInstance)
  have hcl : IsClosed ({false} : Set Bool) := isClosed_discrete _
  have hop : IsOpen ({false} : Set Bool) := isOpen_discrete _
  exact ⟨hcl.preimage hcont, hop.preimage hcont⟩

/-- Every singleton nonnegativity locus $\mathcal{W}(\{f\})$ is clopen in
`constructibleTopology R`. -/
theorem isClopen_constructible_nonnegLocus_singleton (f : R) :
    @IsClopen (RealSpectrum R) (constructibleTopology R) (nonnegLocus {f}) := by
  let _ := constructibleTopology R
  rw [nonnegLocus_singleton]
  exact (isClopen_constructible_posLocus (-f)).compl

/-- Every singleton real zero locus $\mathcal{Z}(\{f\})$ is clopen in
`constructibleTopology R`. -/
theorem isClopen_constructible_zeroLocus_singleton (f : R) :
    @IsClopen (RealSpectrum R) (constructibleTopology R) (zeroLocus {f}) := by
  let _ := constructibleTopology R
  rw [zeroLocus_singleton]
  exact (isClopen_constructible_nonnegLocus_singleton f).inter
    (isClopen_constructible_nonnegLocus_singleton (-f))

/-- Every basic Harrison open $\mathcal{U}(s)$ is clopen in `constructibleTopology R`. -/
theorem isClopen_constructible_basicOpen (s : Finset R) :
    @IsClopen (RealSpectrum R) (constructibleTopology R) (basicOpen s) := by
  let _ := constructibleTopology R
  rw [basicOpen_eq_biInter]
  exact isClopen_biInter_finset fun f _ ↦ isClopen_constructible_posLocus f

/-- Every Harrison-open set is open in `constructibleTopology R`. -/
theorem isOpen_constructible_of_isOpen {S : Set (RealSpectrum R)} (hS : IsOpen S) :
    @IsOpen (RealSpectrum R) (constructibleTopology R) S := by
  rw [instTopologicalSpace_eq_generateFrom] at hS
  let _ := constructibleTopology R
  induction hS with
  | basic _ h =>
    rcases h with ⟨f, rfl⟩
    exact (isClopen_constructible_posLocus f).isOpen
  | univ => exact @isOpen_univ _ (constructibleTopology R)
  | inter _ _ _ _ ih1 ih2 => exact @IsOpen.inter _ (constructibleTopology R) _ _ ih1 ih2
  | sUnion _ _ ih => exact @isOpen_sUnion _ (constructibleTopology R) _ ih

/-- Every Harrison-closed set is closed in `constructibleTopology R`. -/
theorem isClosed_constructible_of_isClosed {S : Set (RealSpectrum R)} (hS : IsClosed S) :
    @IsClosed (RealSpectrum R) (constructibleTopology R) S := by
  rw [← @isOpen_compl_iff _ _ (constructibleTopology R)]
  rw [← @isOpen_compl_iff _ S instTopologicalSpace] at hS
  exact isOpen_constructible_of_isOpen hS

/-- The family of `constructibleTopology R`-clopen subsets forms an algebra of sets
(`MeasureTheory.IsSetAlgebra`). -/
theorem isSetAlgebra_isClopen_constructible :
    IsSetAlgebra {S : Set (RealSpectrum R) |
      @IsClopen (RealSpectrum R) (constructibleTopology R) S} where
  empty_mem := @isClopen_empty (RealSpectrum R) (constructibleTopology R)
  compl_mem {_} hS := @IsClopen.compl (RealSpectrum R) (constructibleTopology R) _ hS
  union_mem {_ _} hS hT := @IsClopen.union (RealSpectrum R) (constructibleTopology R) _ _ hS hT

end ConstructibleTopology

section EvalPointSignAtTilde

section EvalPoint

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Point evaluation prime cone $\mathrm{ev}_x^*(\mathbb{R}_{\ge 0}) \in
\mathrm{Sper}(R[\mathbf{X}])$ induced by `MvPolynomial.eval x`. -/
noncomputable def evalPoint (x : σ → R) : RealSpectrum (MvPolynomial σ R) :=
  ofRingHom (MvPolynomial.eval x)

/-- Explicit definitional formula for `PaperLib.RealSpectrum.evalPoint`. -/
theorem evalPoint_def (x : σ → R) :
    evalPoint x = ofRingHom (MvPolynomial.eval x) := by
  rfl

@[simp, grind =]
theorem mem_evalPoint_iff {x : σ → R} {p : MvPolynomial σ R} :
    p ∈ evalPoint x ↔ 0 ≤ MvPolynomial.eval x p := by
  rw [evalPoint_def, mem_ofRingHom_iff]

/-- Strict positivity in `evalPoint x` coincides with strict inequality `0 < MvPolynomial.eval x p`.
-/
theorem evalPoint_mem_posLocus_iff {x : σ → R} {p : MvPolynomial σ R} :
    evalPoint x ∈ posLocus p ↔ 0 < MvPolynomial.eval x p :=
  ofRingHom_mem_posLocus_iff

@[simp]
theorem supportIdeal_evalPoint (x : σ → R) :
    (evalPoint x).supportIdeal = RingHom.ker (MvPolynomial.eval x) :=
  supportIdeal_ofRingHom (MvPolynomial.eval x)

/-- `PaperLib.RealSpectrum.evalPoint` is injective on `σ → R`. -/
theorem evalPoint_injective : Function.Injective (evalPoint (σ := σ) (R := R)) := by
  intro x y hxy
  ext i
  have hmem : (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial σ R) ∈
      (evalPoint x).supportIdeal := by
    simp
  rw [hxy, supportIdeal_evalPoint, RingHom.mem_ker, map_sub, eval_X, eval_C, sub_eq_zero] at hmem
  exact hmem.symm

end EvalPoint

section SignAt

variable {A : Type*} [CommRing A]

/-- Sign $\mathrm{sign}_\alpha(a) \in \{-1, 0, 1\}$ of an element $a \in A$ at a prime cone
$\alpha \in \mathrm{Sper}(A)$. -/
noncomputable def signAt (α : RealSpectrum A) (a : A) : SignType := by
  classical
  exact if a ∈ α.supportIdeal then 0 else if a ∈ α then 1 else -1

/-- Explicit definitional formula for `PaperLib.RealSpectrum.signAt`. -/
theorem signAt_def (α : RealSpectrum A) (a : A) :
    signAt α a = by classical exact if a ∈ α.supportIdeal then 0 else if a ∈ α then 1 else -1 := by
  rfl

@[simp]
theorem signAt_eq_zero_iff {α : RealSpectrum A} {a : A} :
    signAt α a = 0 ↔ a ∈ α.supportIdeal := by
  classical
  dsimp [signAt]
  split_ifs <;> simp_all

@[simp]
theorem signAt_eq_one_iff {α : RealSpectrum A} {a : A} :
    signAt α a = 1 ↔ α ∈ posLocus a := by
  classical
  dsimp [signAt]
  rw [mem_posLocus_iff_mem_and_notMem_supportIdeal]
  split_ifs with hs ha
  · simp [hs]
  · simp [hs, ha]
  · simp [ha]

@[simp]
theorem signAt_eq_neg_one_iff {α : RealSpectrum A} {a : A} :
    signAt α a = -1 ↔ α ∈ posLocus (-a) := by
  classical
  dsimp [signAt]
  rw [mem_posLocus_iff, neg_neg]
  split_ifs with hs ha
  · exact iff_of_false (by decide) (not_not.mpr (supportIdeal_subset α hs))
  · simp [ha]
  · simp [ha]

/-- Membership $a \in \alpha$ in terms of `signAt`: `0 ≤ signAt α a`. -/
theorem mem_iff_zero_le_signAt {α : RealSpectrum A} {a : A} :
    a ∈ α ↔ (0 : SignType) ≤ signAt α a := by
  rw [SignType.nonneg_iff, signAt_eq_zero_iff, signAt_eq_one_iff,
    mem_posLocus_iff_mem_and_notMem_supportIdeal]
  exact ⟨fun ha ↦ by by_cases hs : a ∈ α.supportIdeal <;> [exact Or.inl hs; exact Or.inr ⟨ha, hs⟩],
    fun h ↦ h.elim (fun hs ↦ supportIdeal_subset α hs) And.left⟩

@[simp]
theorem signAt_neg (α : RealSpectrum A) (a : A) : signAt α (-a) = -signAt α a := by
  rcases (signAt α a).trichotomy with h | h | h
  · have h' : signAt α (-a) = 1 := by simpa using signAt_eq_neg_one_iff.mp h
    rw [h, h']; decide
  · have h' : signAt α (-a) = 0 := signAt_eq_zero_iff.mpr
      (α.supportIdeal.neg_mem (signAt_eq_zero_iff.mp h))
    rw [h, h']; decide
  · have h' : signAt α (-a) = -1 := by simpa using signAt_eq_one_iff.mp h
    rw [h, h']

@[simp]
theorem signAt_zero (α : RealSpectrum A) : signAt α 0 = 0 :=
  signAt_eq_zero_iff.mpr α.supportIdeal.zero_mem

@[simp]
theorem signAt_one (α : RealSpectrum A) : signAt α 1 = 1 :=
  signAt_eq_one_iff.mpr (mem_posLocus_iff.mpr α.neg_one_notMem)

@[simp]
theorem signAt_mul (α : RealSpectrum A) (a b : A) :
    signAt α (a * b) = signAt α a * signAt α b := by
  rcases (signAt α a).trichotomy with ha | ha | ha <;>
    rcases (signAt α b).trichotomy with hb | hb | hb
  · have ha' := signAt_eq_neg_one_iff.mp ha
    have hb' := signAt_eq_neg_one_iff.mp hb
    have hab : α ∈ posLocus (a * b) := by
      rw [posLocus_mul]; exact Or.inr ⟨ha', hb'⟩
    rw [ha, hb, signAt_eq_one_iff.mpr hab]; decide
  · have hb' := signAt_eq_zero_iff.mp hb
    rw [ha, hb, signAt_eq_zero_iff.mpr (α.supportIdeal.mul_mem_left a hb')]; decide
  · have ha' := signAt_eq_neg_one_iff.mp ha
    have hb' := signAt_eq_one_iff.mp hb
    have hab : α ∈ posLocus (-(a * b)) := by
      rw [← neg_mul, posLocus_mul]; exact Or.inl ⟨ha', hb'⟩
    rw [ha, hb, signAt_eq_neg_one_iff.mpr hab]; decide
  · have ha' := signAt_eq_zero_iff.mp ha
    rw [ha, hb, signAt_eq_zero_iff.mpr (α.supportIdeal.mul_mem_right b ha')]; decide
  · have ha' := signAt_eq_zero_iff.mp ha
    rw [ha, hb, signAt_eq_zero_iff.mpr (α.supportIdeal.mul_mem_right b ha')]; decide
  · have ha' := signAt_eq_zero_iff.mp ha
    rw [ha, hb, signAt_eq_zero_iff.mpr (α.supportIdeal.mul_mem_right b ha')]; decide
  · have ha' := signAt_eq_one_iff.mp ha
    have hb' := signAt_eq_neg_one_iff.mp hb
    have hab : α ∈ posLocus (-(a * b)) := by
      rw [← mul_neg, posLocus_mul]; exact Or.inl ⟨ha', hb'⟩
    rw [ha, hb, signAt_eq_neg_one_iff.mpr hab]; decide
  · have hb' := signAt_eq_zero_iff.mp hb
    rw [ha, hb, signAt_eq_zero_iff.mpr (α.supportIdeal.mul_mem_left a hb')]; decide
  · have ha' := signAt_eq_one_iff.mp ha
    have hb' := signAt_eq_one_iff.mp hb
    have hab : α ∈ posLocus (a * b) := by
      rw [posLocus_mul]; exact Or.inl ⟨ha', hb'⟩
    rw [ha, hb, signAt_eq_one_iff.mpr hab]; decide

@[simp]
theorem signAt_evalPoint {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : σ → R) (p : MvPolynomial σ R) :
    signAt (evalPoint x) p = SignType.sign (MvPolynomial.eval x p) := by
  rcases lt_trichotomy (MvPolynomial.eval x p) 0 with h | h | h
  · rw [sign_neg h, signAt_eq_neg_one_iff, mem_posLocus_iff, neg_neg, mem_evalPoint_iff]
    exact not_le_of_gt h
  · rw [h, sign_zero, signAt_eq_zero_iff, supportIdeal_evalPoint, RingHom.mem_ker, h]
  · rw [sign_pos h, signAt_eq_one_iff, evalPoint_mem_posLocus_iff]
    exact h

end SignAt

section Tilde

variable {σ R : Type*}

private lemma ringHom_apply_eq_eval₂ {σ R F : Type*} [CommRing R] [CommRing F]
    (φ : MvPolynomial σ R →+* F) (p : MvPolynomial σ R) :
    φ p = MvPolynomial.eval₂ (φ.comp MvPolynomial.C) (fun s ↦ φ (MvPolynomial.X s)) p := by
  have heq : φ = MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (fun s ↦ φ (MvPolynomial.X s)) := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact RingHom.congr_fun heq p

/-- **Artin–Lang Sign Realization at a Prime Cone**: for any prime cone
$\alpha \in \mathrm{Sper}(R[\mathbf{X}])$ over a real closed field `R` with `[Finite σ]` and
any finite polynomial family `P : ι → MvPolynomial σ R`, there exists a point `x : σ → R`
realizing the exact sign vector `fun i ↦ signAt α (P i)`. -/
theorem exists_sign_eval_eq_signAt [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Finite σ] {ι : Type*} [Finite ι]
    (α : RealSpectrum (MvPolynomial σ R)) (P : ι → MvPolynomial σ R) :
    ∃ x : σ → R, ∀ i : ι, SignType.sign (MvPolynomial.eval x (P i)) = signAt α (P i) := by
  obtain ⟨F, field, order, hoF, hrF, φ, hker, hiff⟩ := α.isOrdering.exists_realClosed_ringHom
  let _ : Field F := field
  let _ : LinearOrder F := order
  have _ := hoF
  have _ := hrF
  obtain ⟨x, hx⟩ := MvPolynomial.exists_sign_eval_eq_of_isRealClosed
    (φ.comp MvPolynomial.C) P (fun s ↦ φ (MvPolynomial.X s))
  refine ⟨x, fun i ↦ ?_⟩
  rw [hx i, ← ringHom_apply_eq_eval₂]
  rcases lt_trichotomy (φ (P i)) 0 with h | h | h
  · rw [sign_neg h, eq_comm, signAt_eq_neg_one_iff, mem_posLocus_iff, neg_neg,
      ← mem_asSubsemiring, hiff]
    exact not_le_of_gt h
  · rw [h, sign_zero, eq_comm, signAt_eq_zero_iff, supportIdeal_def, ← hker, RingHom.mem_ker]
    exact h
  · rw [sign_pos h, eq_comm, signAt_eq_one_iff, mem_posLocus_iff, ← mem_asSubsemiring,
      hiff, map_neg, neg_nonneg]
    exact not_le_of_gt h

/-- The *tilde extension* $\widetilde{V} \subseteq \mathrm{Sper}(R[\mathbf{X}])$ of a subset
$V \subseteq R^\sigma$, collecting all prime cones satisfying a sign-condition presentation of
$V$. -/
def tilde [CommRing R] [LinearOrder R] (V : Set (σ → R)) :
    Set (RealSpectrum (MvPolynomial σ R)) :=
  {α | ∃ (m : ℕ) (P : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
    V = {x | Φ (fun i ↦ SignType.sign (MvPolynomial.eval x (P i)))} ∧
      Φ (fun i ↦ signAt α (P i))}

/-- Explicit definitional formula for `PaperLib.RealSpectrum.tilde`. -/
theorem tilde_def [CommRing R] [LinearOrder R] (V : Set (σ → R)) :
    tilde V = {α | ∃ (m : ℕ) (P : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
      V = {x | Φ (fun i ↦ SignType.sign (MvPolynomial.eval x (P i)))} ∧
        Φ (fun i ↦ signAt α (P i))} := by
  rfl

section RealClosedTilde

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]

/-- **Presentation independence of `tilde`**: membership in `tilde V` is determined by any
sign-condition presentation of `V`. -/
theorem mem_tilde_iff_of_presentation {m : ℕ} (P : Fin m → MvPolynomial σ R)
    (Φ : (Fin m → SignType) → Prop) {V : Set (σ → R)}
    (hV : V = {x | Φ (fun i ↦ SignType.sign (MvPolynomial.eval x (P i)))})
    (α : RealSpectrum (MvPolynomial σ R)) :
    α ∈ tilde V ↔ Φ (fun i ↦ signAt α (P i)) := by
  refine ⟨?_, fun hΦ ↦ ⟨m, P, Φ, hV, hΦ⟩⟩
  rintro ⟨m', P', Φ', hV', hΦ'⟩
  obtain ⟨x₀, hx₀⟩ := exists_sign_eval_eq_signAt α (Sum.elim P P')
  have hx1 : (fun i ↦ SignType.sign (MvPolynomial.eval x₀ (P i))) = fun i ↦ signAt α (P i) :=
    funext fun i ↦ hx₀ (Sum.inl i)
  have hx2 : (fun j ↦ SignType.sign (MvPolynomial.eval x₀ (P' j))) = fun j ↦ signAt α (P' j) :=
    funext fun j ↦ hx₀ (Sum.inr j)
  have hxV' : x₀ ∈ V := by
    rw [hV']
    change Φ' fun j ↦ SignType.sign (MvPolynomial.eval x₀ (P' j))
    rwa [hx2]
  rw [hV] at hxV'
  change Φ fun i ↦ SignType.sign (MvPolynomial.eval x₀ (P i)) at hxV'
  rwa [← hx1]

@[simp]
theorem tilde_empty : tilde (∅ : Set (σ → R)) = ∅ := by
  ext α
  rw [mem_tilde_iff_of_presentation (m := 0) Fin.elim0 (fun _ ↦ False) (by ext; simp)]
  simp

@[simp]
theorem tilde_univ : tilde (Set.univ : Set (σ → R)) = Set.univ := by
  ext α
  rw [mem_tilde_iff_of_presentation (m := 0) Fin.elim0 (fun _ ↦ True) (by ext; simp)]
  simp

@[simp]
theorem tilde_eval_pos (f : MvPolynomial σ R) :
    tilde {x : σ → R | 0 < MvPolynomial.eval x f} = posLocus f := by
  ext α
  rw [mem_tilde_iff_of_presentation (m := 1) (fun _ ↦ f) (fun s ↦ s 0 = 1)
    (by ext; simp [sign_eq_one_iff])]
  simp

@[simp]
theorem tilde_eval_nonneg (f : MvPolynomial σ R) :
    tilde {x : σ → R | 0 ≤ MvPolynomial.eval x f} = nonnegLocus {f} := by
  ext α
  rw [mem_tilde_iff_of_presentation (m := 1) (fun _ ↦ f) (fun s ↦ (0 : SignType) ≤ s 0)
    (by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, SignType.nonneg_iff, sign_eq_zero_iff,
        sign_eq_one_iff, le_iff_lt_or_eq, or_comm, eq_comm])]
  simp [← mem_iff_zero_le_signAt]

@[simp]
theorem tilde_eval_eq_zero (f : MvPolynomial σ R) :
    tilde {x : σ → R | MvPolynomial.eval x f = 0} = zeroLocus {f} := by
  ext α
  rw [mem_tilde_iff_of_presentation (m := 1) (fun _ ↦ f) (fun s ↦ s 0 = 0)
    (by ext; simp [sign_eq_zero_iff])]
  simp

/-- `tilde` commutes with set complements for semialgebraic sets. -/
theorem tilde_compl {V : Set (σ → R)} (hV : IsSemialgebraic V) :
    tilde Vᶜ = (tilde V)ᶜ := by
  obtain ⟨m, P, Φ, hV_eq⟩ := hV.exists_eq_setOf_sign_eval
  have hVc_eq : Vᶜ = {x | ¬ Φ (fun i ↦ SignType.sign (MvPolynomial.eval x (P i)))} := by
    ext x; simp [hV_eq]
  ext α
  rw [Set.mem_compl_iff, mem_tilde_iff_of_presentation P (fun s ↦ ¬ Φ s) hVc_eq,
    mem_tilde_iff_of_presentation P Φ hV_eq]

/-- `tilde` commutes with binary unions for semialgebraic sets. -/
theorem tilde_union {U V : Set (σ → R)} (hU : IsSemialgebraic U) (hV : IsSemialgebraic V) :
    tilde (U ∪ V) = tilde U ∪ tilde V := by
  obtain ⟨m₁, P₁, Φ₁, hU_eq⟩ := hU.exists_eq_setOf_sign_eval
  obtain ⟨m₂, P₂, Φ₂, hV_eq⟩ := hV.exists_eq_setOf_sign_eval
  let P : Fin (m₁ + m₂) → MvPolynomial σ R := Fin.append P₁ P₂
  let Φ : (Fin (m₁ + m₂) → SignType) → Prop := fun s ↦
    Φ₁ (fun i ↦ s (Fin.castAdd m₂ i)) ∨ Φ₂ (fun j ↦ s (Fin.natAdd m₁ j))
  have hUV_eq : U ∪ V = {x | Φ (fun k ↦ SignType.sign (MvPolynomial.eval x (P k)))} := by
    ext x
    simp only [Set.mem_union, hU_eq, hV_eq, Set.mem_ofPred_eq, Φ, P, Fin.append_left,
      Fin.append_right]
  ext α
  simp only [Set.mem_union, mem_tilde_iff_of_presentation P Φ hUV_eq,
    mem_tilde_iff_of_presentation P₁ Φ₁ hU_eq, mem_tilde_iff_of_presentation P₂ Φ₂ hV_eq,
    Φ, P, Fin.append_left, Fin.append_right]

/-- `tilde` commutes with binary intersections for semialgebraic sets. -/
theorem tilde_inter {U V : Set (σ → R)} (hU : IsSemialgebraic U) (hV : IsSemialgebraic V) :
    tilde (U ∩ V) = tilde U ∩ tilde V := by
  rw [Set.inter_eq_compl_compl_union_compl, tilde_compl (hU.compl.union hV.compl),
    tilde_union hU.compl hV.compl, tilde_compl hU, tilde_compl hV,
    ← Set.inter_eq_compl_compl_union_compl]

/-- `tilde` commutes with set differences for semialgebraic sets. -/
theorem tilde_sdiff {U V : Set (σ → R)} (hU : IsSemialgebraic U) (hV : IsSemialgebraic V) :
    tilde (U \ V) = tilde U \ tilde V := by
  rw [Set.sdiff_eq, tilde_inter hU hV.compl, tilde_compl hV, Set.sdiff_eq]

/-- `tilde` commutes with finite indexed unions of semialgebraic sets. -/
theorem tilde_biUnion {ι : Type*} (s : Finset ι) {U : ι → Set (σ → R)}
    (hU : ∀ i ∈ s, IsSemialgebraic (U i)) :
    tilde (⋃ i ∈ s, U i) = ⋃ i ∈ s, tilde (U i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    have hfin : (⋃ i ∈ insert a s, U i) = U a ∪ ⋃ i ∈ s, U i := by ext x; simp
    have hfin' : (⋃ i ∈ insert a s, tilde (U i)) = tilde (U a) ∪ ⋃ i ∈ s, tilde (U i) := by
      ext α; simp
    have hUs : IsSemialgebraic (⋃ i ∈ s, U i) := by
      simpa using IsSemialgebraic.biUnion s.finite_toSet fun i hi ↦
        hU i (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi))
    rw [hfin, hfin', tilde_union (hU a (Finset.mem_insert_self a s)) hUs,
      ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)]

/-- `tilde` commutes with finite unions of semialgebraic sets. -/
theorem tilde_iUnion {ι : Type*} [Finite ι] {U : ι → Set (σ → R)}
    (hU : ∀ i, IsSemialgebraic (U i)) :
    tilde (⋃ i, U i) = ⋃ i, tilde (U i) := by
  cases nonempty_fintype ι
  simpa using tilde_biUnion Finset.univ fun i _ ↦ hU i

/-- `tilde` commutes with finite intersections of semialgebraic sets. -/
theorem tilde_iInter {ι : Type*} [Finite ι] {U : ι → Set (σ → R)}
    (hU : ∀ i, IsSemialgebraic (U i)) :
    tilde (⋂ i, U i) = ⋂ i, tilde (U i) := by
  have heq : (⋂ i, U i) = (⋃ i, (U i)ᶜ)ᶜ := by ext x; simp
  rw [heq, tilde_compl (IsSemialgebraic.iUnion fun i ↦ (hU i).compl),
    tilde_iUnion fun i ↦ (hU i).compl]
  ext α
  simp [tilde_compl (hU _)]

/-- A point `x : σ → R` lies in `V` iff `evalPoint x ∈ tilde V`. -/
theorem evalPoint_mem_tilde_iff {V : Set (σ → R)} (hV : IsSemialgebraic V) (x : σ → R) :
    evalPoint x ∈ tilde V ↔ x ∈ V := by
  obtain ⟨m, P, Φ, hV_eq⟩ := hV.exists_eq_setOf_sign_eval
  rw [mem_tilde_iff_of_presentation P Φ hV_eq]
  conv_rhs => rw [hV_eq]
  simp

/-- Preimage of `tilde V` under `evalPoint` equals `V`. -/
theorem evalPoint_preimage_tilde {V : Set (σ → R)} (hV : IsSemialgebraic V) :
    evalPoint ⁻¹' tilde V = V :=
  Set.ext fun x ↦ evalPoint_mem_tilde_iff hV x

/-- `tilde` preserves and reflects inclusion on semialgebraic sets. -/
theorem tilde_mono {U V : Set (σ → R)} (hU : IsSemialgebraic U) (hV : IsSemialgebraic V) :
    tilde U ⊆ tilde V ↔ U ⊆ V := by
  refine ⟨fun h x hx ↦
      (evalPoint_mem_tilde_iff hV x).mp (h ((evalPoint_mem_tilde_iff hU x).mpr hx)),
    fun h ↦ ?_⟩
  have heq : U ∪ V = V := Set.union_eq_self_of_subset_left h
  rw [← heq, tilde_union hU hV]
  exact Set.subset_union_left

/-- `tilde V = ∅` iff `V = ∅` for semialgebraic sets `V`. -/
theorem tilde_eq_empty_iff {V : Set (σ → R)} (hV : IsSemialgebraic V) :
    tilde V = ∅ ↔ V = ∅ := by
  rw [← Set.subset_empty_iff, ← tilde_empty (σ := σ) (R := R),
    tilde_mono hV isSemialgebraic_empty, Set.subset_empty_iff]

/-- A polynomial `f` is nonnegative on a semialgebraic set `V` iff `f ∈ α` for all
`α ∈ tilde V`. -/
theorem forall_eval_nonneg_iff_tilde {V : Set (σ → R)} (hV : IsSemialgebraic V)
    (f : MvPolynomial σ R) :
    (∀ x ∈ V, 0 ≤ MvPolynomial.eval x f) ↔ ∀ α ∈ tilde V, f ∈ α := by
  have hsub : tilde V ⊆ nonnegLocus {f} ↔ V ⊆ {x : σ → R | 0 ≤ MvPolynomial.eval x f} := by
    rw [← tilde_eval_nonneg f, tilde_mono hV (isSemialgebraic_eval_nonneg f)]
  simpa [Set.subset_def] using hsub.symm

/-- Every tilde extension `tilde V` of a semialgebraic set `V` is clopen in
`constructibleTopology (MvPolynomial σ R)`. -/
theorem isClopen_constructible_tilde {V : Set (σ → R)} (hV : IsSemialgebraic V) :
    @IsClopen (RealSpectrum (MvPolynomial σ R))
      (constructibleTopology (MvPolynomial σ R)) (tilde V) := by
  let _ := constructibleTopology (MvPolynomial σ R)
  refine IsSemialgebraic.induction (motive := fun s ↦
    @IsClopen (RealSpectrum (MvPolynomial σ R))
      (constructibleTopology (MvPolynomial σ R)) (tilde s))
    ?_ ?_ ?_ ?_ hV
  · intro p
    rw [tilde_eval_eq_zero]
    exact isClopen_constructible_zeroLocus_singleton p
  · intro p
    rw [tilde_eval_pos]
    exact isClopen_constructible_posLocus p
  · intro s hs ih
    rw [tilde_compl hs]
    exact ih.compl
  · intro s t hs ht ihs iht
    rw [tilde_union hs ht]
    exact ihs.union iht

end RealClosedTilde

end Tilde

end EvalPointSignAtTilde

section SeparatingIdeal

section CommRingSeparating

variable {R : Type*} [CommRing R]

/-- The set of *separating generators* $S(\alpha, \beta) = \{f \in R \mid f \in \alpha \text{ and }
{-f} \in \beta\}$ of a pair of prime cones $\alpha, \beta \in \mathrm{Sper}(R)$. -/
def separatingGenerators (α β : RealSpectrum R) : Set R :=
  {f : R | f ∈ α ∧ -f ∈ β}

/-- Explicit definitional formula for `PaperLib.RealSpectrum.separatingGenerators`. -/
theorem separatingGenerators_def (α β : RealSpectrum R) :
    separatingGenerators α β = {f : R | f ∈ α ∧ -f ∈ β} := by
  rfl

@[simp, grind =]
theorem mem_separatingGenerators_iff {α β : RealSpectrum R} {f : R} :
    f ∈ separatingGenerators α β ↔ f ∈ α ∧ -f ∈ β := by
  exact Iff.rfl

/-- Madden's *separating ideal* $\langle \alpha, \beta \rangle \subseteq R$, defined as the ideal
generated by `separatingGenerators α β`. -/
def separatingIdeal (α β : RealSpectrum R) : Ideal R :=
  Ideal.span (separatingGenerators α β)

/-- Explicit definitional formula for `PaperLib.RealSpectrum.separatingIdeal`. -/
theorem separatingIdeal_def (α β : RealSpectrum R) :
    separatingIdeal α β = Ideal.span (separatingGenerators α β) := by
  rfl

/-- Every separating generator belongs to `separatingIdeal α β`. -/
theorem subset_separatingIdeal (α β : RealSpectrum R) :
    separatingGenerators α β ⊆ (separatingIdeal α β : Set R) :=
  Ideal.subset_span

/-- If $f \in \alpha$ and $-f \in \beta$, then $f \in \langle \alpha, \beta \rangle$. -/
theorem mem_separatingIdeal_of_mem {α β : RealSpectrum R} {f : R}
    (hfα : f ∈ α) (hfβ : -f ∈ β) : f ∈ separatingIdeal α β :=
  Ideal.subset_span ⟨hfα, hfβ⟩

@[simp]
theorem separatingIdeal_self (α : RealSpectrum R) : separatingIdeal α α = α.supportIdeal := by
  have hgen : separatingGenerators α α = (α.supportIdeal : Set R) := by
    ext f; simp [mem_supportIdeal_iff]
  rw [separatingIdeal_def, hgen, Ideal.span_eq]

/-- Symmetry of Madden's separating ideal:
$\langle \alpha, \beta \rangle = \langle \beta, \alpha \rangle$. -/
theorem separatingIdeal_comm (α β : RealSpectrum R) :
    separatingIdeal α β = separatingIdeal β α := by
  refine le_antisymm (Ideal.span_le.mpr fun f ⟨hfα, hfβ⟩ ↦ ?_)
    (Ideal.span_le.mpr fun f ⟨hfβ, hfα⟩ ↦ ?_)
  · exact neg_neg f ▸ (separatingIdeal β α).neg_mem (Ideal.subset_span ⟨hfβ, by simpa using hfα⟩)
  · exact neg_neg f ▸ (separatingIdeal α β).neg_mem (Ideal.subset_span ⟨hfα, by simpa using hfβ⟩)

/-- The left support ideal $\mathrm{supp}(\alpha)$ is contained in $\langle \alpha, \beta \rangle$.
-/
theorem supportIdeal_le_separatingIdeal_left (α β : RealSpectrum R) :
    α.supportIdeal ≤ separatingIdeal α β := by
  intro p hp
  rw [mem_supportIdeal_iff] at hp
  rcases β.mem_or_neg_mem p with hpβ | hnpβ
  · exact neg_neg p ▸
      (separatingIdeal α β).neg_mem (mem_separatingIdeal_of_mem hp.2 (by simpa using hpβ))
  · exact mem_separatingIdeal_of_mem hp.1 hnpβ

/-- The right support ideal $\mathrm{supp}(\beta)$ is contained in $\langle \alpha, \beta \rangle$.
-/
theorem supportIdeal_le_separatingIdeal_right (α β : RealSpectrum R) :
    β.supportIdeal ≤ separatingIdeal α β :=
  separatingIdeal_comm β α ▸ supportIdeal_le_separatingIdeal_left β α

/-- **Madden's Order-Convexity Lemma**: if $v \in S(\alpha, \beta)$, $u \in \alpha$, and
$v - u \in \alpha$ (so $0 \le_\alpha u \le_\alpha v$), then $u \in \langle \alpha, \beta \rangle$.
-/
theorem mem_separatingIdeal_of_sandwich {α β : RealSpectrum R} {u v : R}
    (hv : v ∈ separatingGenerators α β) (hu : u ∈ α) (hvu : v - u ∈ α) :
    u ∈ separatingIdeal α β := by
  rcases β.mem_or_neg_mem u with huβ | hnuβ
  · have hnv : -(v - u) ∈ β := by
      have heq : -(v - u) = u + (-v) := by ring
      rw [heq]
      exact add_mem huβ hv.2
    have hvu_mem : v - u ∈ separatingIdeal α β := mem_separatingIdeal_of_mem hvu hnv
    have hv_mem : v ∈ separatingIdeal α β := Ideal.subset_span hv
    have heq : u = v - (v - u) := by ring
    rw [heq]
    exact (separatingIdeal α β).sub_mem hv_mem hvu_mem
  · exact mem_separatingIdeal_of_mem hu hnuβ

/-- **Difference-of-Generators Representation**: when `2` is a unit in `R`, an element lies in
$\langle \alpha, \beta \rangle$ if and only if it is the difference $a - b$ of two separating
generators $a, b \in S(\alpha, \beta)$. -/
theorem mem_separatingIdeal_iff_exists_sub (h2 : IsUnit (2 : R))
    (α β : RealSpectrum R) (h : R) :
    h ∈ separatingIdeal α β ↔
      ∃ a ∈ separatingGenerators α β, ∃ b ∈ separatingGenerators α β, h = a - b := by
  refine ⟨?_, ?_⟩
  · obtain ⟨half, hhalf⟩ := h2.exists_right_inv
    let I : Ideal R :=
      { carrier := {x | ∃ a ∈ separatingGenerators α β, ∃ b ∈ separatingGenerators α β, x = a - b}
        zero_mem' := ⟨0, ⟨zero_mem α, by simp⟩, 0, ⟨zero_mem α, by simp⟩, by ring⟩
        add_mem' := by
          rintro x y ⟨a₁, ⟨ha₁α, ha₁β⟩, b₁, ⟨hb₁α, hb₁β⟩, rfl⟩
            ⟨a₂, ⟨ha₂α, ha₂β⟩, b₂, ⟨hb₂α, hb₂β⟩, rfl⟩
          refine ⟨a₁ + a₂, ⟨add_mem ha₁α ha₂α, ?_⟩, b₁ + b₂, ⟨add_mem hb₁α hb₂α, ?_⟩, by ring⟩
          · rw [show -(a₁ + a₂) = -a₁ + -a₂ by ring]; exact add_mem ha₁β ha₂β
          · rw [show -(b₁ + b₂) = -b₁ + -b₂ by ring]; exact add_mem hb₁β hb₂β
        smul_mem' := by
          rintro r x ⟨a, ⟨haα, haβ⟩, b, ⟨hbα, hbβ⟩, rfl⟩
          let s₁ : R := (r + 1) * half
          let s₂ : R := (r - 1) * half
          have hr : r = s₁ ^ 2 - s₂ ^ 2 := by
            dsimp [s₁, s₂]
            linear_combination (-r - r * half * 2) * hhalf
          have hsq : ∀ (s : R) {c : R}, c ∈ separatingGenerators α β →
              s ^ 2 * c ∈ separatingGenerators α β := fun s {c} ⟨hcα, hcβ⟩ ↦
            ⟨mul_mem (α.sq_mem s) hcα, by simpa [mul_neg] using mul_mem (β.sq_mem s) hcβ⟩
          refine ⟨s₁ ^ 2 * a + s₂ ^ 2 * b, ?_, s₂ ^ 2 * a + s₁ ^ 2 * b, ?_, ?_⟩
          · have h1 := hsq s₁ ⟨haα, haβ⟩
            have h2' := hsq s₂ ⟨hbα, hbβ⟩
            refine ⟨add_mem h1.1 h2'.1, ?_⟩
            rw [show -(s₁ ^ 2 * a + s₂ ^ 2 * b) = -(s₁ ^ 2 * a) + -(s₂ ^ 2 * b) by ring]
            exact add_mem h1.2 h2'.2
          · have h1 := hsq s₂ ⟨haα, haβ⟩
            have h2' := hsq s₁ ⟨hbα, hbβ⟩
            refine ⟨add_mem h1.1 h2'.1, ?_⟩
            rw [show -(s₂ ^ 2 * a + s₁ ^ 2 * b) = -(s₂ ^ 2 * a) + -(s₁ ^ 2 * b) by ring]
            exact add_mem h1.2 h2'.2
          · rw [hr]; ring }
    have hle : separatingIdeal α β ≤ I := Ideal.span_le.mpr fun c hc ↦
      ⟨c, hc, 0, ⟨zero_mem α, by simp⟩, by ring⟩
    exact fun hh ↦ hle hh
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (separatingIdeal α β).sub_mem (Ideal.subset_span ha) (Ideal.subset_span hb)

/-- **Forward Madden Criterion**: if `gα` (resp. `gβ`) represents $\max_i \min_j F_{ij}$ at `α`
(resp. `β`), then $g_\alpha - g_\beta \in \langle \alpha, \beta \rangle$. -/
theorem sub_mem_separatingIdeal_of_max_min {p p' : ℕ} (F : Fin p → Fin p' → R)
    {α β : RealSpectrum R} {gα gβ : R}
    (hα₁ : ∃ i₀ : Fin p, ∀ j : Fin p', F i₀ j - gα ∈ α)
    (hα₂ : ∀ i : Fin p, ∃ j : Fin p', gα - F i j ∈ α)
    (hβ₁ : ∃ i₁ : Fin p, ∀ j : Fin p', F i₁ j - gβ ∈ β)
    (hβ₂ : ∀ i : Fin p, ∃ j : Fin p', gβ - F i j ∈ β) :
    gα - gβ ∈ separatingIdeal α β := by
  obtain ⟨i₀, hi₀⟩ := hα₁
  obtain ⟨j₁, hj₁⟩ := hβ₂ i₀
  obtain ⟨i₁, hi₁⟩ := hβ₁
  obtain ⟨j₂, hj₂⟩ := hα₂ i₁
  let h₁ : R := F i₀ j₁
  let h₂ : R := F i₁ j₂
  have hvα : h₁ - h₂ ∈ α := by
    have heq : h₁ - h₂ = (h₁ - gα) + (gα - h₂) := by ring
    rw [heq]; exact add_mem (hi₀ j₁) hj₂
  have hvβ : -(h₁ - h₂) ∈ β := by
    have heq : -(h₁ - h₂) = (h₂ - gβ) + (gβ - h₁) := by ring
    rw [heq]; exact add_mem (hi₁ j₂) hj₁
  have hleft : gα - h₂ ∈ separatingIdeal α β :=
    mem_separatingIdeal_of_sandwich ⟨hvα, hvβ⟩ hj₂
      (by simpa [show (h₁ - h₂) - (gα - h₂) = h₁ - gα by ring] using hi₀ j₁)
  have hright : h₂ - gβ ∈ separatingIdeal α β := by
    rw [separatingIdeal_comm]
    exact mem_separatingIdeal_of_sandwich ⟨hvβ, by simpa using hvα⟩ (hi₁ j₂)
      (by simpa [show -(h₁ - h₂) - (h₂ - gβ) = gβ - h₁ by ring] using hj₁)
  have heq : gα - gβ = (gα - h₂) + (h₂ - gβ) := by ring
  rw [heq]
  exact (separatingIdeal α β).add_mem hleft hright

private lemma exists_finset_cover_right (h2 : IsUnit (2 : R))
    {ι : Type*} {T : ι → Set (RealSpectrum R)}
    (hT_clopen : ∀ k, @IsClopen (RealSpectrum R) (constructibleTopology R) (T k))
    (g : ι → R)
    (hsep : ∀ k₁ k₂ : ι, ∀ α ∈ T k₁, ∀ β ∈ T k₂, g k₁ - g k₂ ∈ separatingIdeal α β)
    {k₁ : ι} {α : RealSpectrum R} (hα : α ∈ T k₁) (k₂ : ι) :
    ∃ s : Finset R, (∀ h ∈ s, h - g k₁ ∈ α) ∧
      T k₂ ⊆ ⋃ h ∈ s, nonnegLocus {g k₂ - h} := by
  classical
  let _ := constructibleTopology R
  let S : Set R := {h : R | h - g k₁ ∈ α}
  have hcov : T k₂ ⊆ ⋃ h ∈ S, nonnegLocus {g k₂ - h} := by
    intro β hβ
    have hmem : g k₂ - g k₁ ∈ separatingIdeal α β := by
      rw [separatingIdeal_comm]
      exact hsep k₂ k₁ β hβ α hα
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_separatingIdeal_iff_exists_sub h2 α β _).mp hmem
    refine Set.mem_iUnion₂.mpr ⟨g k₁ + a, ?_, ?_⟩
    · change (g k₁ + a) - g k₁ ∈ α
      simpa using ha.1
    · rw [mem_nonnegLocus_iff, Set.singleton_subset_iff]
      change g k₂ - (g k₁ + a) ∈ β
      have heq : g k₂ - (g k₁ + a) = -b := by linear_combination hab
      rw [heq]; exact hb.2
  have hcomp : IsCompact (T k₂) :=
    isCompact_univ_constructible.of_isClosed_subset (hT_clopen k₂).isClosed (Set.subset_univ _)
  obtain ⟨s, hsS, hs_fin, hscov⟩ := hcomp.elim_finite_subcover_image
    (fun h _ ↦ (isClopen_constructible_nonnegLocus_singleton (g k₂ - h)).isOpen) hcov
  refine ⟨hs_fin.toFinset, fun h hh ↦ hsS (hs_fin.mem_toFinset.mp hh), ?_⟩
  simpa [hs_fin.mem_toFinset] using hscov

/-- **Madden's Abstract Sandwich Theorem**: if `T : ι → Set (RealSpectrum R)` is a finite cover
of `RealSpectrum R` by `constructibleTopology R`-clopen sets and `g : ι → R` satisfies
$g(k_1) - g(k_2) \in \langle \alpha, \beta \rangle$ whenever $\alpha \in T(k_1)$ and
$\beta \in T(k_2)$, then there exists a matrix
$F : \mathrm{Fin}\,p \to \mathrm{Fin}\,p' \to R$ ($p, p' \ge 1$) representing every $g(k)$ on
$T(k)$ as $\max_i \min_j F_{ij}$. -/
theorem exists_max_min_of_sub_mem_separatingIdeal (h2 : IsUnit (2 : R))
    [Nonempty (RealSpectrum R)] {ι : Type*} [Finite ι] {T : ι → Set (RealSpectrum R)}
    (hT_clopen : ∀ k, @IsClopen (RealSpectrum R) (constructibleTopology R) (T k))
    (hT_cover : (⋃ k, T k) = Set.univ) (g : ι → R)
    (hsep : ∀ k₁ k₂ : ι, ∀ α ∈ T k₁, ∀ β ∈ T k₂, g k₁ - g k₂ ∈ separatingIdeal α β) :
    ∃ (p p' : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ p') (F : Fin p → Fin p' → R),
      ∀ k : ι, ∀ γ ∈ T k,
        (∃ i : Fin p, ∀ j : Fin p', F i j - g k ∈ γ) ∧
        (∀ i : Fin p, ∃ j : Fin p', g k - F i j ∈ γ) := by
  classical
  cases nonempty_fintype ι
  let _ := constructibleTopology R
  have hγ₀ : ∃ (k₀ : ι) (γ₀ : RealSpectrum R), γ₀ ∈ T k₀ := by
    obtain ⟨γ₀⟩ := ‹Nonempty (RealSpectrum R)›
    have hmem : γ₀ ∈ ⋃ k, T k := hT_cover ▸ Set.mem_univ γ₀
    exact Set.mem_iUnion.mp hmem |>.imp fun k hk ↦ ⟨γ₀, hk⟩
  let good : Set (Finset R) :=
    {s : Finset R | s.Nonempty ∧ ∀ k₂ : ι, T k₂ ⊆ ⋃ h ∈ s, nonnegLocus {g k₂ - h}}
  have hcover_left : ∀ k₁ : ι, ∃ ℱ : Finset (Finset R),
      (∀ s ∈ ℱ, s ∈ good) ∧
      T k₁ ⊆ ⋃ s ∈ ℱ, ⋂ h ∈ s, nonnegLocus {h - g k₁} := by
    intro k₁
    have hcov : T k₁ ⊆ ⋃ s ∈ good, ⋂ h ∈ s, nonnegLocus {h - g k₁} := by
      intro α hα
      choose sk hsk_α hsk_cov using fun k₂ ↦ exists_finset_cover_right h2 hT_clopen g hsep hα k₂
      let s : Finset R := Finset.univ.biUnion sk
      have hs_good : s ∈ good := by
        refine ⟨?_, fun k₂ β hβ ↦ ?_⟩
        · obtain ⟨k₀, γ₀, hγ₀_mem⟩ := hγ₀
          obtain ⟨h, hh_sk, _⟩ := Set.mem_iUnion₂.mp (hsk_cov k₀ hγ₀_mem)
          exact ⟨h, Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀, hh_sk⟩⟩
        · obtain ⟨h, hh_sk, hβ_loc⟩ := Set.mem_iUnion₂.mp (hsk_cov k₂ hβ)
          exact Set.mem_iUnion₂.mpr ⟨h, Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_univ k₂, hh_sk⟩,
            hβ_loc⟩
      refine Set.mem_iUnion₂.mpr ⟨s, hs_good, Set.mem_iInter₂.mpr fun h hh ↦ ?_⟩
      obtain ⟨k₂, -, hh_sk⟩ := Finset.mem_biUnion.mp hh
      rw [mem_nonnegLocus_iff, Set.singleton_subset_iff]
      exact hsk_α k₂ h hh_sk
    have hcomp : IsCompact (T k₁) :=
      isCompact_univ_constructible.of_isClosed_subset (hT_clopen k₁).isClosed (Set.subset_univ _)
    obtain ⟨ℱ, hℱ_good, hℱ_fin, hℱ_cov⟩ := hcomp.elim_finite_subcover_image
      (fun s _ ↦ isOpen_biInter_finset fun h _ ↦
        (isClopen_constructible_nonnegLocus_singleton (h - g k₁)).isOpen) hcov
    refine ⟨hℱ_fin.toFinset, fun s hs ↦ hℱ_good (hℱ_fin.mem_toFinset.mp hs), ?_⟩
    simpa [hℱ_fin.mem_toFinset] using hℱ_cov
  choose ℱ hℱ_good hℱ_cov using hcover_left
  let rows : Finset (Σ _ : ι, Finset R) := Finset.univ.sigma ℱ
  have hrows_ne : rows.Nonempty := by
    obtain ⟨k₀, γ₀, hγ₀_mem⟩ := hγ₀
    obtain ⟨s, hs_mem, _⟩ := Set.mem_iUnion₂.mp (hℱ_cov k₀ hγ₀_mem)
    exact ⟨⟨k₀, s⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ k₀, hs_mem⟩⟩
  let p : ℕ := rows.card
  have hp_pos : 1 ≤ p := Finset.card_pos.mpr hrows_ne
  let e_row : Fin p ≃ rows := rows.equivFin.symm
  let p' : ℕ := max 1 (Finset.univ.sup fun i : Fin p ↦ (e_row i).1.2.card)
  have hp'_pos : 1 ≤ p' := le_max_left 1 _
  have hcard_le (i : Fin p) : (e_row i).1.2.card ≤ p' :=
    (Finset.le_sup (f := fun j : Fin p ↦ (e_row j).1.2.card) (Finset.mem_univ i)).trans
      (le_max_right 1 _)
  have hcard_pos (i : Fin p) : 0 < (e_row i).1.2.card := by
    have hmem : (e_row i).1 ∈ rows := (e_row i).2
    have hsℱ := (Finset.mem_sigma.mp hmem).2
    exact Finset.card_pos.mpr (hℱ_good _ _ hsℱ).1
  let colMap (i : Fin p) (j : Fin p') : R :=
    ((e_row i).1.2.equivFin.symm ⟨min j.val ((e_row i).1.2.card - 1), by
      have := hcard_pos i; omega⟩).1
  have hcolMap_mem (i : Fin p) (j : Fin p') : colMap i j ∈ (e_row i).1.2 :=
    ((e_row i).1.2.equivFin.symm _).2
  have hcolMap_surj (i : Fin p) {h : R} (hh : h ∈ (e_row i).1.2) :
      ∃ j : Fin p', colMap i j = h := by
    let idx := (e_row i).1.2.equivFin ⟨h, hh⟩
    have hlt : idx.val < p' := lt_of_lt_of_le idx.isLt (hcard_le i)
    refine ⟨⟨idx.val, hlt⟩, ?_⟩
    dsimp [colMap]
    have hmin : min idx.val ((e_row i).1.2.card - 1) = idx.val := by
      have := idx.isLt; omega
    simp only [hmin]
    exact congrArg Subtype.val ((e_row i).1.2.equivFin.symm_apply_apply ⟨h, hh⟩)
  refine ⟨p, p', hp_pos, hp'_pos, colMap, fun k γ hγ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨s, hsℱ, hγs⟩ := Set.mem_iUnion₂.mp (hℱ_cov k hγ)
    have hks : (⟨k, s⟩ : Σ _ : ι, Finset R) ∈ rows :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ k, hsℱ⟩
    let i : Fin p := e_row.symm ⟨⟨k, s⟩, hks⟩
    refine ⟨i, fun j ↦ ?_⟩
    have hmem_s : colMap i j ∈ s := by
      have heq : (e_row i).1 = ⟨k, s⟩ := congrArg Subtype.val (e_row.apply_symm_apply ⟨⟨k, s⟩, hks⟩)
      simpa [heq] using hcolMap_mem i j
    have hloc := Set.mem_iInter₂.mp hγs (colMap i j) hmem_s
    rw [mem_nonnegLocus_iff, Set.singleton_subset_iff] at hloc
    exact hloc
  · intro i
    have hs_good := hℱ_good _ _ (Finset.mem_sigma.mp (e_row i).2).2
    obtain ⟨h, hh_mem, hγh⟩ := Set.mem_iUnion₂.mp (hs_good.2 k hγ)
    obtain ⟨j, rfl⟩ := hcolMap_surj i hh_mem
    rw [mem_nonnegLocus_iff, Set.singleton_subset_iff] at hγh
    exact ⟨j, hγh⟩

end CommRingSeparating

/-- **Semialgebraic Madden Representation**: if semialgebraic sets `V : ι → Set (σ → R)` cover
`Set.univ` and polynomials `g : ι → MvPolynomial σ R` satisfy `g k₁ - g k₂ ∈ separatingIdeal α β`
for all `α ∈ tilde (V k₁)` and `β ∈ tilde (V k₂)`, then there exist `p, p' ≥ 1` and
`F : Fin p → Fin p' → MvPolynomial σ R` such that `max_i min_j (eval x (F i j)) = eval x (g k)`
for all `k : ι` and `x ∈ V k`. -/
theorem exists_max_min_eval_eq_of_sub_mem_separatingIdeal {σ R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    {ι : Type*} [Finite ι] {V : ι → Set (σ → R)}
    (hV : ∀ k, IsSemialgebraic (V k)) (hV_cover : (⋃ k, V k) = Set.univ)
    (g : ι → MvPolynomial σ R)
    (hsep : ∀ k₁ k₂ : ι, ∀ α ∈ tilde (V k₁), ∀ β ∈ tilde (V k₂),
      g k₁ - g k₂ ∈ separatingIdeal α β) :
    ∃ (p p' : ℕ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (F : Fin p → Fin p' → MvPolynomial σ R),
      ∀ k : ι, ∀ x ∈ V k,
        (Finset.univ : Finset (Fin p)).sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          (fun i ↦ (Finset.univ : Finset (Fin p')).inf' ⟨⟨0, hp'⟩, Finset.mem_univ _⟩
            fun j ↦ MvPolynomial.eval x (F i j)) = MvPolynomial.eval x (g k) := by
  have h2 : IsUnit (2 : MvPolynomial σ R) :=
    (MvPolynomial.C : R →+* MvPolynomial σ R).isUnit_map (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hne : Nonempty (RealSpectrum (MvPolynomial σ R)) := ⟨evalPoint 0⟩
  have hT_cover : (⋃ k, tilde (V k)) = Set.univ := by
    rw [← tilde_iUnion hV, hV_cover, tilde_univ]
  obtain ⟨p, p', hp, hp', F, hF⟩ := exists_max_min_of_sub_mem_separatingIdeal h2
    (fun k ↦ isClopen_constructible_tilde (hV k)) hT_cover g hsep
  refine ⟨p, p', hp, hp', F, fun k x hx ↦ ?_⟩
  obtain ⟨⟨i₀, hi₀⟩, hall⟩ := hF k (evalPoint x) ((evalPoint_mem_tilde_iff (hV k) x).mpr hx)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨j₀, hj₀⟩ := hall i
    have hle : MvPolynomial.eval x (F i j₀) ≤ MvPolynomial.eval x (g k) := by
      have h0 : 0 ≤ MvPolynomial.eval x (g k - F i j₀) := (mem_evalPoint_iff).mp hj₀
      rw [map_sub, sub_nonneg] at h0
      exact h0
    exact (Finset.inf'_le (f := fun j ↦ MvPolynomial.eval x (F i j)) (Finset.mem_univ j₀)).trans hle
  · have hmin_ge : MvPolynomial.eval x (g k) ≤
        (Finset.univ : Finset (Fin p')).inf' ⟨⟨0, hp'⟩, Finset.mem_univ _⟩
          (fun j ↦ MvPolynomial.eval x (F i₀ j)) := by
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      have h0 : 0 ≤ MvPolynomial.eval x (F i₀ j - g k) := (mem_evalPoint_iff).mp (hi₀ j)
      rw [map_sub, sub_nonneg] at h0
      exact h0
    exact hmin_ge.trans (Finset.le_sup' (f := fun i ↦ (Finset.univ : Finset (Fin p')).inf'
      ⟨⟨0, hp'⟩, Finset.mem_univ _⟩ (fun j ↦ MvPolynomial.eval x (F i j))) (Finset.mem_univ i₀))

section SetSeparatingIdeal

variable {σ R : Type*}

/-- Separating generators between two subsets `U, V ⊆ σ → R`: polynomials nonnegative on `U` and
nonpositive on `V`. -/
def setSeparatingGenerators [CommRing R] [LinearOrder R] (U V : Set (σ → R)) :
    Set (MvPolynomial σ R) :=
  {f | (∀ x ∈ U, 0 ≤ MvPolynomial.eval x f) ∧ (∀ y ∈ V, MvPolynomial.eval y f ≤ 0)}

/-- Explicit definitional formula for `PaperLib.RealSpectrum.setSeparatingGenerators`. -/
theorem setSeparatingGenerators_def [CommRing R] [LinearOrder R] (U V : Set (σ → R)) :
    setSeparatingGenerators U V =
      {f | (∀ x ∈ U, 0 ≤ MvPolynomial.eval x f) ∧ (∀ y ∈ V, MvPolynomial.eval y f ≤ 0)} := by
  rfl

@[grind =]
theorem mem_setSeparatingGenerators_iff [CommRing R] [LinearOrder R]
    {U V : Set (σ → R)} {f : MvPolynomial σ R} :
    f ∈ setSeparatingGenerators U V ↔
      (∀ x ∈ U, 0 ≤ MvPolynomial.eval x f) ∧ (∀ y ∈ V, MvPolynomial.eval y f ≤ 0) := by
  exact Iff.rfl

/-- The *semialgebraic separating ideal* $\langle U, V \rangle \subseteq R[\mathbf{X}]$ of two
subsets $U, V \subseteq R^\sigma$, generated by polynomials nonnegative on $U$ and nonpositive on
$V$. -/
noncomputable def setSeparatingIdeal [CommRing R] [LinearOrder R] (U V : Set (σ → R)) :
    Ideal (MvPolynomial σ R) :=
  Ideal.span (setSeparatingGenerators U V)

/-- Explicit definitional formula for `PaperLib.RealSpectrum.setSeparatingIdeal`. -/
theorem setSeparatingIdeal_def [CommRing R] [LinearOrder R] (U V : Set (σ → R)) :
    setSeparatingIdeal U V = Ideal.span (setSeparatingGenerators U V) := by
  rfl

/-- Every generator in `setSeparatingGenerators U V` belongs to `setSeparatingIdeal U V`. -/
theorem subset_setSeparatingIdeal [CommRing R] [LinearOrder R] (U V : Set (σ → R)) :
    setSeparatingGenerators U V ⊆ (setSeparatingIdeal U V : Set (MvPolynomial σ R)) :=
  Ideal.subset_span

/-- Symmetry of the semialgebraic separating ideal:
$\langle U, V \rangle = \langle V, U \rangle$. -/
theorem setSeparatingIdeal_comm [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (U V : Set (σ → R)) :
    setSeparatingIdeal U V = setSeparatingIdeal V U := by
  refine le_antisymm (Ideal.span_le.mpr fun f ⟨hU, hV⟩ ↦ ?_)
    (Ideal.span_le.mpr fun f ⟨hV, hU⟩ ↦ ?_)
  · exact neg_neg f ▸ (setSeparatingIdeal V U).neg_mem (Ideal.subset_span
      ⟨fun y hy ↦ by simpa using neg_nonneg.mpr (hV y hy),
        fun x hx ↦ by simpa using neg_nonpos.mpr (hU x hx)⟩)
  · exact neg_neg f ▸ (setSeparatingIdeal U V).neg_mem (Ideal.subset_span
      ⟨fun x hx ↦ by simpa using neg_nonneg.mpr (hU x hx),
        fun y hy ↦ by simpa using neg_nonpos.mpr (hV y hy)⟩)

/-- Every generator-level separating ideal $\langle U, V \rangle$ is contained in Madden's
separating ideal $\langle \alpha, \beta \rangle$ for any $\alpha \in \widetilde{U}$ and
$\beta \in \widetilde{V}$. -/
theorem setSeparatingIdeal_le_separatingIdeal [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Finite σ] {U V : Set (σ → R)} (hU : IsSemialgebraic U)
    (hV : IsSemialgebraic V) {α β : RealSpectrum (MvPolynomial σ R)}
    (hα : α ∈ tilde U) (hβ : β ∈ tilde V) :
    setSeparatingIdeal U V ≤ separatingIdeal α β := by
  refine Ideal.span_le.mpr fun f ⟨hfU, hfV⟩ ↦ ?_
  have hfα : f ∈ α := (forall_eval_nonneg_iff_tilde hU f).mp hfU α hα
  have hfβ : -f ∈ β := (forall_eval_nonneg_iff_tilde hV (-f)).mp
    (fun y hy ↦ by simpa using neg_nonneg.mpr (hfV y hy)) β hβ
  exact mem_separatingIdeal_of_mem hfα hfβ

/-- Witness: distinct evaluation points $x \neq y$ in $\mathrm{Sper}(R[\mathbf{X}])$ have unit
separating ideal $\langle \alpha_x, \alpha_y \rangle = R[\mathbf{X}]$. -/
theorem separatingIdeal_evalPoint_eq_top_of_ne [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : σ → R} (hxy : x ≠ y) :
    separatingIdeal (evalPoint x) (evalPoint y) = ⊤ := by
  have hi : ∃ i : σ, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hi
  have hx : MvPolynomial.X i - MvPolynomial.C (x i) ∈ separatingIdeal (evalPoint x) (evalPoint y) :=
    supportIdeal_le_separatingIdeal_left _ _ (by simp)
  have hy : MvPolynomial.X i - MvPolynomial.C (y i) ∈ separatingIdeal (evalPoint x) (evalPoint y) :=
    supportIdeal_le_separatingIdeal_right _ _ (by simp)
  have hc : MvPolynomial.C (y i - x i) ∈ separatingIdeal (evalPoint x) (evalPoint y) := by
    have heq : (MvPolynomial.C (y i - x i) : MvPolynomial σ R) =
        (MvPolynomial.X i - MvPolynomial.C (x i)) - (MvPolynomial.X i - MvPolynomial.C (y i)) := by
      rw [map_sub]; ring
    rw [heq]
    exact (separatingIdeal (evalPoint x) (evalPoint y)).sub_mem hx hy
  exact Ideal.eq_top_of_isUnit_mem _ hc ((MvPolynomial.C : R →+* MvPolynomial σ R).isUnit_map
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hi.symm)))

/-- Witness on $\mathbb{R}^1$: the semialgebraic separating ideal of $[0, \infty)$ and
$(-\infty, 0]$ is the principal ideal $(X_0) \subseteq \mathbb{R}[X_0]$. -/
theorem setSeparatingIdeal_Ici_Iic_fin_one :
    setSeparatingIdeal (Set.Ici (0 : Fin 1 → ℝ)) (Set.Iic 0) =
      Ideal.span {MvPolynomial.X 0} := by
  refine le_antisymm (Ideal.span_le.mpr fun f ⟨hfU, hfV⟩ ↦ ?_) ?_
  · have h0_le : 0 ≤ MvPolynomial.eval (0 : Fin 1 → ℝ) f := hfU 0 (Set.mem_Ici.mpr (le_refl 0))
    have h0_ge : MvPolynomial.eval (0 : Fin 1 → ℝ) f ≤ 0 := hfV 0 (Set.mem_Iic.mpr (le_refl 0))
    have h0 : MvPolynomial.eval (0 : Fin 1 → ℝ) f = 0 := le_antisymm h0_ge h0_le
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    conv_rhs => rw [f.as_sum]
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hconst : MvPolynomial.eval (0 : Fin 1 → ℝ) f = f.coeff 0 := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      have hc0 : f.coeff 0 = 0 := hconst.symm.trans h0
      exact (MvPolynomial.mem_support_iff.mp hm) hc0
    have hm_pos : 0 < m 0 := by
      by_contra hle
      have hmz : m 0 = 0 := Nat.eq_zero_of_not_pos hle
      exact hm0 (Finsupp.ext fun j ↦ by rw [Fin.eq_zero j]; exact hmz)
    have hsplit : m = Finsupp.single 0 1 + (m - Finsupp.single 0 1) := by
      refine Finsupp.ext fun j ↦ ?_
      rw [Fin.eq_zero j, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) (f.coeff m), ?_⟩
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, ← hsplit]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact subset_setSeparatingIdeal _ _
      ⟨fun x hx ↦ by simpa using hx 0, fun y hy ↦ by simpa using hy 0⟩

end SetSeparatingIdeal

end SeparatingIdeal

end RealSpectrum

end PaperLib
