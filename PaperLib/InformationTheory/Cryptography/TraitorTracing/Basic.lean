module

public import PaperLib.InformationTheory.Coding.SeparableCode.Basic
public import PaperLib.InformationTheory.Coding.SeparableCode.CoverFreeCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Traitor Tracing, $c$-IPP Codes, and $c$-Traceability Codes

This module formalizes the combinatorial theory of Chor–Fiat–Naor traitor tracing schemes,
identifiable parent property ($c$-IPP) codes, and $c$-traceability ($c$-TA) codes over arbitrary
Hamming spaces `ι → α`, following Chor–Fiat–Naor (CRYPTO '94), Hollmann–van Lint–Linnartz–Tolhuizen
(1998), Stinson–Wei (1998), and Staddon–Stinson–Wei (2001):

1. **Descendant cone**: defines `descendantCone` (`desc(P)`) as the set of words `y : ι → α` whose
   every coordinate `y i` belongs to `PaperLib.Set.coordDescendant P i`, proves membership,
   extensivity, monotonicity, empty, and singleton laws, and characterizes
   `PaperLib.Set.IsFrameproofCode` via `descendantCone P ∩ C = P`.
2. **$c$-IPP codes**: defines `IsIPPCode` requiring every valid pirate descendant `y` of a nonempty
   finite coalition `P ⊆ C` of size `≤ c` to admit an unavoidable parent `x ∈ C` belonging to every
   such coalition, with `Finset` characterization, base cases, subcode/parameter monotonicity, and
   the injective-coordinate sufficient condition `isIPPCode_of_injOn_coord`.
3. **$c$-Traceability ($c$-TA) codes**: defines `IsTraceabilityCode` requiring every valid pirate
   descendant `y ∈ descendantCone P` (`1 ≤ |P| ≤ c`) to be strictly closer in Hamming distance to
   some coalition member `p ∈ P` than to every innocent codeword `z ∈ C \ P`, and proves the
   unconditional nearest-neighbor characterization `isTraceabilityCode_iff_nearest_mem` via
   well-ordering of `ℕ`.
4. **Implication hierarchy**: proves `c`-TA `→` `c`-IPP `→` `c`-frameproof `→` `c̄`-separable
   (`IsTraceabilityCode.isIPPCode`, `IsIPPCode.isFrameproofCode`, `IsIPPCode.isSeparableCode`).
5. **Sharp finite separation witnesses**: certifies that the binary even-parity code
   `{![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} ⊆ Fin 3 → Fin 2` is `2`-frameproof and
   `2̄`-separable yet not `2`-IPP (`exists_frameproof_not_ipp`), and that
   `{![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 2, 1, 2]} ⊆ Fin 4 → Fin 3` is `2`-IPP yet not `2`-TA
   (`exists_ipp_not_traceability`).
6. **Cover-free, minimum-distance, and Reed–Solomon constructions**: proves that every finite
   `(c, 1 - 1 / c)`-cover-free code with `1 ≤ c < C.card` is `c`-TA
   (`isTraceabilityCode_of_isCoverFreeCode`), proves the Chor–Fiat–Naor / Stinson–Wei exact integer
   minimum-distance criterion `c ^ 2 * (|ι| - d(x, z)) < |ι|`
   (`chorFiatNaor_stinsonWei_ta_of_minDist`) along with its real and `hammingMinDist` forms,
   derives `c`-TA Reed–Solomon codes whenever `c ^ 2 * (k - 1) < |ι|`
   (`reedSolomon_isTraceabilityCode`), and instantiates a concrete `49`-user `2`-TA Reed–Solomon
   code over `ZMod 7` of length `5` and dimension `2`.
7. **Combinatorial traitor tracing algorithm**: defines the nearest-neighbor decoder `traceTraitor`
   and proves soundness (`combinatorialTraitorTracing_sound`).
8. **Alphabet size lower bound**: proves by pigeonhole that every finite `c`-IPP (hence every
   finite `c`-TA) code with `1 ≤ c` and `c + 1 ≤ C.ncard` satisfies `c < Fintype.card α`
   (`card_alphabet_gt_of_isIPPCode`, `card_alphabet_gt_of_isTraceabilityCode`).

## Main definitions

* `PaperLib.InformationTheory.Cryptography.TraitorTracing.descendantCone`: pirate descendant cone
  `{y : ι → α | ∀ i, y i ∈ PaperLib.Set.coordDescendant P i}`.
* `PaperLib.InformationTheory.Cryptography.TraitorTracing.IsIPPCode`: $c$-identifiable parent
  property ($c$-IPP) code predicate.
* `PaperLib.InformationTheory.Cryptography.TraitorTracing.IsTraceabilityCode`: $c$-traceability
  ($c$-TA) code predicate.
* `PaperLib.InformationTheory.Cryptography.TraitorTracing.traceTraitor`: nearest-neighbor traitor
  tracing decoder on nonempty finite codes.

## Main results

* `isFrameproofCode_iff_descendantCone`, `isTraceabilityCode_iff_nearest_mem`
* `IsTraceabilityCode.isIPPCode`, `IsIPPCode.isFrameproofCode`, `IsIPPCode.isSeparableCode`
* `exists_frameproof_not_ipp`, `exists_ipp_not_traceability`
* `isTraceabilityCode_of_isCoverFreeCode`, `chorFiatNaor_stinsonWei_ta_of_minDist`,
  `chorFiatNaor_stinsonWei_ta_of_minDist_real`, `chorFiatNaor_stinsonWei_ta_of_hammingMinDist`
* `reedSolomon_isTraceabilityCode`, `ncard_reedSolomonCode`,
  `isTraceabilityCode_two_reedSolomon_zmod_seven`, `ncard_reedSolomon_zmod_seven`
* `combinatorialTraitorTracing_sound`
* `card_alphabet_gt_of_isIPPCode`, `card_alphabet_gt_of_isTraceabilityCode`

## References

* B. Chor, A. Fiat, and M. Naor, *Tracing Traitors*, Advances in Cryptology — CRYPTO '94,
  Lecture Notes in Computer Science 839 (1994), 257–270, DOI `10.1007/3-540-48658-5_25`.
* B. Chor, A. Fiat, M. Naor, and B. Pinkas, *Tracing traitors*, IEEE Trans. Inform. Theory
  46 (2000), no. 3, 893–910, DOI `10.1109/18.841169`.
* H. D. L. Hollmann, J. H. van Lint, J.-P. M. G. Linnartz, and L. M. G. M. Tolhuizen,
  *On Codes with the Identifiable Parent Property*, J. Combin. Theory Ser. A 82 (1998), no. 1,
  121–133, DOI `10.1006/jcta.1997.2851`.
* D. R. Stinson and R. Wei, *Combinatorial Properties and Constructions of Traceability Schemes
  and Frameproof Codes*, SIAM J. Discrete Math. 11 (1998), no. 1, 41–53,
  DOI `10.1137/s0895480196304246`.
* J. N. Staddon, D. R. Stinson, and R. Wei, *Combinatorial properties of frameproof and
  traceability codes*, IEEE Trans. Inform. Theory 47 (2001), no. 3, 1042–1049,
  DOI `10.1109/18.915661`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.TraitorTracing

/-! ### 1. Descendant cone -/

section DescendantCone

variable {ι α : Type*}

/-- The *descendant cone* `descendantCone P` of a coalition `P : Set (ι → α)` consists of all
words `y : ι → α` whose symbol at every coordinate `i : ι` appears in
`PaperLib.Set.coordDescendant P i`. -/
def descendantCone (P : Set (ι → α)) : Set (ι → α) :=
  {y : ι → α | ∀ i : ι, y i ∈ PaperLib.Set.coordDescendant P i}

/-- Definitional equality unfolding `descendantCone`. -/
theorem descendantCone_def (P : Set (ι → α)) :
    descendantCone P = {y : ι → α | ∀ i : ι, y i ∈ PaperLib.Set.coordDescendant P i} := by
  rfl

/-- A word `y` lies in `descendantCone P` iff `y i ∈ PaperLib.Set.coordDescendant P i` for every
coordinate `i`. -/
@[grind =]
theorem mem_descendantCone_iff {P : Set (ι → α)} {y : ι → α} :
    y ∈ descendantCone P ↔ ∀ i : ι, y i ∈ PaperLib.Set.coordDescendant P i := by
  rfl

/-- A word `y` lies in `descendantCone P` iff at every coordinate `i` some member `p ∈ P` satisfies
`p i = y i`. -/
theorem mem_descendantCone_iff_exists {P : Set (ι → α)} {y : ι → α} :
    y ∈ descendantCone P ↔ ∀ i : ι, ∃ p ∈ P, p i = y i := by
  simp only [mem_descendantCone_iff, PaperLib.Set.mem_coordDescendant_iff]

/-- Every coalition is contained in its own descendant cone. -/
theorem subset_descendantCone (P : Set (ι → α)) : P ⊆ descendantCone P :=
  fun p hp ↦ mem_descendantCone_iff_exists.mpr fun _ ↦ ⟨p, hp, rfl⟩

/-- `descendantCone` is monotone with respect to coalition inclusion. -/
theorem descendantCone_mono {P₁ P₂ : Set (ι → α)} (h : P₁ ⊆ P₂) :
    descendantCone P₁ ⊆ descendantCone P₂ :=
  fun _ hy i ↦ PaperLib.Set.coordDescendant_mono h i (hy i)

/-- Over a nonempty coordinate set, the descendant cone of the empty coalition is empty. -/
@[simp]
theorem descendantCone_empty [Nonempty ι] :
    descendantCone (∅ : Set (ι → α)) = ∅ := by
  ext y
  simp only [mem_descendantCone_iff, PaperLib.Set.coordDescendant_empty, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨Classical.arbitrary ι, id⟩

/-- The descendant cone of a singleton coalition `{x}` is `{x}`. -/
@[simp]
theorem descendantCone_singleton (x : ι → α) :
    descendantCone ({x} : Set (ι → α)) = {x} := by
  ext y
  simp only [mem_descendantCone_iff, PaperLib.Set.coordDescendant_singleton,
    Set.mem_singleton_iff, funext_iff]

/-- A code `C` is `c`-frameproof if and only if for every finite nonempty coalition `P ⊆ C` of size
at most `c`, `descendantCone P ∩ C = P`. -/
theorem isFrameproofCode_iff_descendantCone {C : Set (ι → α)} {c : ℕ} :
    PaperLib.Set.IsFrameproofCode C c ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ c →
        descendantCone P ∩ C = P := by
  rw [PaperLib.Set.isFrameproofCode_iff]
  refine ⟨fun hC P hPC hfin h1 hle ↦ ?_, fun hC P hPC hfin h1 hle z hzC hzP ↦ ?_⟩
  · refine Set.Subset.antisymm (fun z ⟨hzdesc, hzC⟩ ↦ ?_)
      (Set.subset_inter (subset_descendantCone P) hPC)
    by_contra hzP
    obtain ⟨i, hi⟩ := hC hPC hfin h1 hle hzC hzP
    exact hi (hzdesc i)
  · by_contra! hdesc
    have hz : z ∈ descendantCone P ∩ C := ⟨hdesc, hzC⟩
    rw [hC hPC hfin h1 hle] at hz
    exact hzP hz

end DescendantCone

/-! ### 2. Identifiable Parent Property ($c$-IPP) codes -/

section IPPCode

variable {ι α : Type*}

/-- A code `C : Set (ι → α)` has the *$c$-identifiable parent property* (`c`-IPP) if whenever a
word `y : ι → α` lies in `descendantCone P` for at least one finite nonempty coalition `P ⊆ C` of
size `≤ c`, there exists an unavoidable parent `x ∈ C` belonging to every such coalition `P`. -/
def IsIPPCode (C : Set (ι → α)) (c : ℕ) : Prop :=
  ∀ y : ι → α,
    (∃ P ⊆ C, P.Finite ∧ 1 ≤ P.ncard ∧ P.ncard ≤ c ∧ y ∈ descendantCone P) →
    ∃ x ∈ C, ∀ P ⊆ C, P.Finite → 1 ≤ P.ncard → P.ncard ≤ c → y ∈ descendantCone P → x ∈ P

/-- Definitional equality unfolding `IsIPPCode`. -/
theorem isIPPCode_def (C : Set (ι → α)) (c : ℕ) :
    IsIPPCode C c =
      (∀ y : ι → α,
        (∃ P ⊆ C, P.Finite ∧ 1 ≤ P.ncard ∧ P.ncard ≤ c ∧ y ∈ descendantCone P) →
        ∃ x ∈ C, ∀ P ⊆ C, P.Finite → 1 ≤ P.ncard → P.ncard ≤ c → y ∈ descendantCone P → x ∈ P) := by
  rfl

/-- Logical characterization of `IsIPPCode`. -/
@[grind =]
theorem isIPPCode_iff {C : Set (ι → α)} {c : ℕ} :
    IsIPPCode C c ↔
      ∀ y : ι → α,
        (∃ P ⊆ C, P.Finite ∧ 1 ≤ P.ncard ∧ P.ncard ≤ c ∧ y ∈ descendantCone P) →
        ∃ x ∈ C, ∀ P ⊆ C, P.Finite → 1 ≤ P.ncard → P.ncard ≤ c → y ∈ descendantCone P → x ∈ P := by
  rfl

/-- Characterization of `IsIPPCode` via `Finset` coalitions `P` with `1 ≤ P.card ≤ c`. -/
theorem isIPPCode_iff_finset {C : Set (ι → α)} {c : ℕ} :
    IsIPPCode C c ↔
      ∀ y : ι → α,
        (∃ P : Finset (ι → α),
          (P : Set (ι → α)) ⊆ C ∧ 1 ≤ P.card ∧ P.card ≤ c ∧
            y ∈ descendantCone (P : Set (ι → α))) →
        ∃ x ∈ C, ∀ P : Finset (ι → α),
          (P : Set (ι → α)) ⊆ C → 1 ≤ P.card → P.card ≤ c →
            y ∈ descendantCone (P : Set (ι → α)) → x ∈ P := by
  refine ⟨fun hC y ⟨P₀, hP₀C, h1, hle, hy⟩ ↦ ?_, fun hC y ⟨P₀, hP₀C, hfin₀, h1, hle, hy⟩ ↦ ?_⟩
  · obtain ⟨x, hxC, hx⟩ := hC y ⟨P₀, hP₀C, P₀.finite_toSet,
      by rwa [Set.ncard_coe_finset], by rwa [Set.ncard_coe_finset], hy⟩
    refine ⟨x, hxC, fun P hPC hP1 hPle hPy ↦ ?_⟩
    exact Finset.mem_coe.mp (hx P hPC P.finite_toSet
      (by rwa [Set.ncard_coe_finset]) (by rwa [Set.ncard_coe_finset]) hPy)
  · let F₀ := hfin₀.toFinset
    have hF₀ : (F₀ : Set (ι → α)) = P₀ := hfin₀.coe_toFinset
    have hcard₀ : F₀.card = P₀.ncard := by rw [← Set.ncard_coe_finset, hF₀]
    obtain ⟨x, hxC, hx⟩ := hC y ⟨F₀, hF₀.symm ▸ hP₀C, hcard₀.symm ▸ h1,
      hcard₀.symm ▸ hle, hF₀.symm ▸ hy⟩
    refine ⟨x, hxC, fun P hPC hfin hP1 hPle hPy ↦ ?_⟩
    let F := hfin.toFinset
    have hF : (F : Set (ι → α)) = P := hfin.coe_toFinset
    have hcard : F.card = P.ncard := by rw [← Set.ncard_coe_finset, hF]
    exact hfin.mem_toFinset.mp (hx F (hF.symm ▸ hPC) (hcard.symm ▸ hP1)
      (hcard.symm ▸ hPle) (hF.symm ▸ hPy))

/-- The empty code is `c`-IPP for every `c`. -/
@[simp]
theorem isIPPCode_empty (c : ℕ) : IsIPPCode (∅ : Set (ι → α)) c := by
  rintro y ⟨P, hP, _, h1, _⟩
  rw [Set.subset_empty_iff.mp hP, Set.ncard_empty] at h1
  omega

/-- Every singleton code `{x}` is `c`-IPP for every `c`. -/
@[simp]
theorem isIPPCode_singleton (x : ι → α) (c : ℕ) : IsIPPCode ({x} : Set (ι → α)) c := by
  rintro y _
  refine ⟨x, Set.mem_singleton x, fun P hP _ h1 _ _ ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (by omega : P.ncard ≠ 0)
  exact Set.mem_singleton_iff.mp (hP hz) ▸ hz

/-- Every code is vacuously `0`-IPP. -/
@[simp]
theorem isIPPCode_zero (C : Set (ι → α)) : IsIPPCode C 0 := by
  rintro y ⟨_, _, _, h1, h0, _⟩
  omega

/-- Every code is `1`-IPP. -/
@[simp]
theorem isIPPCode_one (C : Set (ι → α)) : IsIPPCode C 1 := by
  rintro y ⟨P₀, hP₀C, _, h1, hle, hy⟩
  obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : P₀.ncard = 1)
  rw [descendantCone_singleton, Set.mem_singleton_iff] at hy
  subst y
  refine ⟨x, hP₀C (Set.mem_singleton x), fun P _ _ hP1 hPle hPy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp (by omega : P.ncard = 1)
  rw [descendantCone_singleton, Set.mem_singleton_iff] at hPy
  exact hPy ▸ Set.mem_singleton x

/-- Any subcode of a `c`-IPP code is `c`-IPP. -/
theorem IsIPPCode.mono_set {C₁ C₂ : Set (ι → α)} {c : ℕ}
    (hC₂ : IsIPPCode C₂ c) (h : C₁ ⊆ C₂) : IsIPPCode C₁ c := by
  rintro y ⟨P₀, hP₀C₁, hfin₀, h1, hle, hy⟩
  obtain ⟨x, -, hx⟩ := hC₂ y ⟨P₀, hP₀C₁.trans h, hfin₀, h1, hle, hy⟩
  exact ⟨x, hP₀C₁ (hx P₀ (hP₀C₁.trans h) hfin₀ h1 hle hy),
    fun P hPC₁ hfin hP1 hPle hPy ↦ hx P (hPC₁.trans h) hfin hP1 hPle hPy⟩

/-- Every `c₂`-IPP code is `c₁`-IPP whenever `c₁ ≤ c₂`. -/
theorem IsIPPCode.anti_param {C : Set (ι → α)} {c₁ c₂ : ℕ}
    (hC : IsIPPCode C c₂) (hc : c₁ ≤ c₂) : IsIPPCode C c₁ := by
  rintro y ⟨P₀, hP₀C, hfin₀, h1, hle, hy⟩
  obtain ⟨x, hxC, hx⟩ := hC y ⟨P₀, hP₀C, hfin₀, h1, hle.trans hc, hy⟩
  exact ⟨x, hxC, fun P hPC hfin hP1 hPle hPy ↦ hx P hPC hfin hP1 (hPle.trans hc) hPy⟩

/-- If evaluation at a single coordinate `i : ι` is injective on `C`, then `C` is `c`-IPP for
every coalition bound `c : ℕ`. -/
theorem isIPPCode_of_injOn_coord {C : Set (ι → α)} {i : ι}
    (hinj : Set.InjOn (fun x : ι → α ↦ x i) C) (c : ℕ) : IsIPPCode C c := by
  rintro y ⟨P₀, hP₀C, _, _, _, hy₀⟩
  obtain ⟨x, hxP₀, hxi⟩ := mem_descendantCone_iff_exists.mp hy₀ i
  refine ⟨x, hP₀C hxP₀, fun P hPC _ _ _ hy ↦ ?_⟩
  obtain ⟨p, hpP, hpi⟩ := mem_descendantCone_iff_exists.mp hy i
  have hxp : x = p := hinj (hP₀C hxP₀) (hPC hpP) (hxi.trans hpi.symm)
  exact hxp ▸ hpP

end IPPCode

/-! ### 3. Traceability ($c$-TA) codes -/

section TraceabilityCode

variable {ι α : Type*}

/-- A code `C : Set (ι → α)` over a finite coordinate set `ι` is a *$c$-traceability code*
(`c`-TA) if for every finite nonempty coalition `P ⊆ C` with `1 ≤ P.ncard ≤ c` and every pirate
word `y ∈ descendantCone P`, there exists a traitor `p ∈ P` strictly closer in Hamming distance
to `y` than every innocent codeword `z ∈ C \ P`. -/
def IsTraceabilityCode [Fintype ι] [DecidableEq α] (C : Set (ι → α)) (c : ℕ) : Prop :=
  ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ c →
    ∀ ⦃y : ι → α⦄, y ∈ descendantCone P →
      ∃ p ∈ P, ∀ z ∈ C, z ∉ P → hammingDist y p < hammingDist y z

/-- Definitional equality unfolding `IsTraceabilityCode`. -/
theorem isTraceabilityCode_def [Fintype ι] [DecidableEq α] (C : Set (ι → α)) (c : ℕ) :
    IsTraceabilityCode C c =
      (∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ c →
        ∀ ⦃y : ι → α⦄, y ∈ descendantCone P →
          ∃ p ∈ P, ∀ z ∈ C, z ∉ P → hammingDist y p < hammingDist y z) := by
  rfl

/-- Logical characterization of `IsTraceabilityCode`. -/
@[grind =]
theorem isTraceabilityCode_iff [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ} :
    IsTraceabilityCode C c ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ c →
        ∀ ⦃y : ι → α⦄, y ∈ descendantCone P →
          ∃ p ∈ P, ∀ z ∈ C, z ∉ P → hammingDist y p < hammingDist y z := by
  rfl

/-- Characterization of `IsTraceabilityCode` via `Finset` coalitions `P` with `1 ≤ P.card ≤ c`. -/
theorem isTraceabilityCode_iff_finset [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ} :
    IsTraceabilityCode C c ↔
      ∀ P : Finset (ι → α), (P : Set (ι → α)) ⊆ C → 1 ≤ P.card → P.card ≤ c →
        ∀ y ∈ descendantCone (P : Set (ι → α)),
          ∃ p ∈ P, ∀ z ∈ C, z ∉ P → hammingDist y p < hammingDist y z := by
  refine ⟨fun hC P hPC h1 hle y hy ↦ ?_, fun hC P hPC hfin h1 hle y hy ↦ ?_⟩
  · obtain ⟨p, hp, hlt⟩ := hC hPC P.finite_toSet
      (by rwa [Set.ncard_coe_finset]) (by rwa [Set.ncard_coe_finset]) hy
    exact ⟨p, Finset.mem_coe.mp hp, fun z hzC hzP ↦ hlt z hzC (fun hz ↦ hzP (Finset.mem_coe.mp hz))⟩
  · let F := hfin.toFinset
    have hF : (F : Set (ι → α)) = P := hfin.coe_toFinset
    have hcard : F.card = P.ncard := by rw [← Set.ncard_coe_finset, hF]
    obtain ⟨p, hp, hlt⟩ := hC F (hF.symm ▸ hPC) (hcard.symm ▸ h1) (hcard.symm ▸ hle) y
      (hF.symm ▸ hy)
    exact ⟨p, hfin.mem_toFinset.mp hp,
      fun z hzC hzP ↦ hlt z hzC (fun hz ↦ hzP (hfin.mem_toFinset.mp hz))⟩

private lemma exists_hammingDist_min [Fintype ι] [DecidableEq α] {C : Set (ι → α)}
    (hC : C.Nonempty) (y : ι → α) :
    ∃ x ∈ C, ∀ w ∈ C, hammingDist y x ≤ hammingDist y w := by
  classical
  have hex : ∃ d : ℕ, ∃ w ∈ C, hammingDist y w = d := by
    obtain ⟨w, hw⟩ := hC
    exact ⟨hammingDist y w, w, hw, rfl⟩
  obtain ⟨x, hxC, hxd⟩ := Nat.find_spec hex
  exact ⟨x, hxC, fun w hwC ↦ hxd.symm ▸ Nat.find_min' hex ⟨w, hwC, rfl⟩⟩

/-- Nearest-neighbor equivalence for `IsTraceabilityCode`: unconditionally (without assuming `C` is
finite, via well-ordering of `ℕ`), `C` is `c`-TA iff every minimizer of `hammingDist y ·` over `C`
belongs to `P` whenever `P ⊆ C` is finite with `1 ≤ P.ncard ≤ c` and `y ∈ descendantCone P`. -/
theorem isTraceabilityCode_iff_nearest_mem [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ} :
    IsTraceabilityCode C c ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ c →
        ∀ ⦃y : ι → α⦄, y ∈ descendantCone P →
          ∀ ⦃x : ι → α⦄, x ∈ C → (∀ w ∈ C, hammingDist y x ≤ hammingDist y w) → x ∈ P := by
  refine ⟨fun hTA P hPC hfin h1 hle y hy x hxC hmin ↦ ?_,
    fun hnear P hPC hfin h1 hle y hy ↦ ?_⟩
  · by_contra hxP
    obtain ⟨p, hpP, hlt⟩ := hTA hPC hfin h1 hle hy
    exact (hlt x hxC hxP).not_ge (hmin p (hPC hpP))
  · have hPne : P.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨p, hpC, hpmin⟩ := exists_hammingDist_min (hPne.mono hPC) y
    have hpP : p ∈ P := hnear hPC hfin h1 hle hy hpC hpmin
    refine ⟨p, hpP, fun z hzC hzP ↦ lt_of_le_of_ne (hpmin z hzC) fun heq ↦ ?_⟩
    exact hzP (hnear hPC hfin h1 hle hy hzC fun w hwC ↦ heq.symm ▸ hpmin w hwC)

/-- The empty code is `c`-TA for every `c`. -/
@[simp]
theorem isTraceabilityCode_empty [Fintype ι] [DecidableEq α] (c : ℕ) :
    IsTraceabilityCode (∅ : Set (ι → α)) c := by
  intro P hP _ h1
  rw [Set.subset_empty_iff.mp hP, Set.ncard_empty] at h1
  omega

/-- Every singleton code `{x}` is `c`-TA for every `c`. -/
@[simp]
theorem isTraceabilityCode_singleton [Fintype ι] [DecidableEq α] (x : ι → α) (c : ℕ) :
    IsTraceabilityCode ({x} : Set (ι → α)) c := by
  intro P hP _ h1 _ y _
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (by omega : P.ncard ≠ 0)
  have hzx : z = x := Set.mem_singleton_iff.mp (hP hz)
  exact ⟨z, hz, fun w hw hwP ↦ (hwP ((Set.mem_singleton_iff.mp hw).trans hzx.symm ▸ hz)).elim⟩

/-- Every code is vacuously `0`-TA. -/
@[simp]
theorem isTraceabilityCode_zero [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    IsTraceabilityCode C 0 := by
  intro _ _ _ h1 h0
  omega

/-- Every code is `1`-TA. -/
@[simp]
theorem isTraceabilityCode_one [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    IsTraceabilityCode C 1 := by
  intro P _ _ h1 hle y hy
  obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : P.ncard = 1)
  rw [descendantCone_singleton, Set.mem_singleton_iff] at hy
  subst y
  refine ⟨x, Set.mem_singleton x, fun z _ hz ↦ ?_⟩
  rw [hammingDist_self]
  exact hammingDist_pos.mpr fun hxz ↦ hz (Set.mem_singleton_iff.mpr hxz.symm)

/-- Any subcode of a `c`-TA code is `c`-TA. -/
theorem IsTraceabilityCode.mono_set [Fintype ι] [DecidableEq α] {C₁ C₂ : Set (ι → α)} {c : ℕ}
    (hC₂ : IsTraceabilityCode C₂ c) (h : C₁ ⊆ C₂) : IsTraceabilityCode C₁ c := by
  intro P hPC₁ hfin h1 hle y hy
  obtain ⟨p, hpP, hlt⟩ := hC₂ (hPC₁.trans h) hfin h1 hle hy
  exact ⟨p, hpP, fun z hzC₁ hzP ↦ hlt z (h hzC₁) hzP⟩

/-- Every `c₂`-TA code is `c₁`-TA whenever `c₁ ≤ c₂`. -/
theorem IsTraceabilityCode.anti_param [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c₁ c₂ : ℕ}
    (hC : IsTraceabilityCode C c₂) (hc : c₁ ≤ c₂) : IsTraceabilityCode C c₁ :=
  fun _ hPC hfin h1 hle _ hy ↦ hC hPC hfin h1 (hle.trans hc) hy

end TraceabilityCode

/-! ### 4. Implication hierarchy: $c$-TA $\Rightarrow$ $c$-IPP $\Rightarrow$ $c$-FP $\Rightarrow$
$\overline{c}$-separable -/

section Hierarchy

variable {ι α : Type*}

/-- Every `c`-traceability code is a `c`-IPP code. -/
theorem IsTraceabilityCode.isIPPCode [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ}
    (hTA : IsTraceabilityCode C c) : IsIPPCode C c := by
  rintro y ⟨P₀, hP₀C, _, h1, _, _⟩
  have hP₀ne : P₀.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hxC, hmin⟩ := exists_hammingDist_min (hP₀ne.mono hP₀C) y
  exact ⟨x, hxC, fun P hPC hfin hP1 hPle hy ↦
    isTraceabilityCode_iff_nearest_mem.mp hTA hPC hfin hP1 hPle hy hxC hmin⟩

/-- Every `c`-IPP code is `c`-frameproof. -/
theorem IsIPPCode.isFrameproofCode {C : Set (ι → α)} {c : ℕ}
    (hIPP : IsIPPCode C c) : PaperLib.Set.IsFrameproofCode C c := by
  rw [isFrameproofCode_iff_descendantCone]
  intro P hPC hfin h1 hle
  refine Set.Subset.antisymm (fun z ⟨hzdesc, hzC⟩ ↦ ?_)
    (Set.subset_inter (subset_descendantCone P) hPC)
  obtain ⟨x, -, hx⟩ := hIPP z ⟨P, hPC, hfin, h1, hle, hzdesc⟩
  have hxz : x = z := Set.mem_singleton_iff.mp <|
    hx {z} (Set.singleton_subset_iff.mpr hzC) (Set.finite_singleton z)
      (by simp only [Set.ncard_singleton, le_refl])
      (by rw [Set.ncard_singleton]; omega)
      (by simp only [descendantCone_singleton, Set.mem_singleton_iff])
  exact hxz ▸ hx P hPC hfin h1 hle hzdesc

/-- Every `c`-IPP code is `c̄`-separable. -/
theorem IsIPPCode.isSeparableCode {C : Set (ι → α)} {c : ℕ}
    (hIPP : IsIPPCode C c) : PaperLib.Set.IsSeparableCode C c :=
  hIPP.isFrameproofCode.isSeparableCode

/-- Every `c`-traceability code is `c`-frameproof. -/
theorem IsTraceabilityCode.isFrameproofCode [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ}
    (hTA : IsTraceabilityCode C c) : PaperLib.Set.IsFrameproofCode C c :=
  hTA.isIPPCode.isFrameproofCode

/-- Every `c`-traceability code is `c̄`-separable. -/
theorem IsTraceabilityCode.isSeparableCode [Fintype ι] [DecidableEq α] {C : Set (ι → α)} {c : ℕ}
    (hTA : IsTraceabilityCode C c) : PaperLib.Set.IsSeparableCode C c :=
  hTA.isIPPCode.isSeparableCode

end Hierarchy

/-! ### 5. Sharp finite separation witnesses -/

section SeparationWitnesses

/-- The binary even-parity code `{![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} ⊆ Fin 3 → Fin 2`
is `2`-frameproof. -/
theorem isFrameproofCode_two_evenParity :
    PaperLib.Set.IsFrameproofCode
      ({(![0, 0, 0] : Fin 3 → Fin 2), ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} : Set (Fin 3 → Fin 2))
      2 := by
  let S : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}
  have hcoe : (S : Set (Fin 3 → Fin 2)) = {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton]
  rw [← hcoe, PaperLib.Set.isFrameproofCode_iff_tuple (by omega)]
  have hdec : ∀ w : Fin 2 → Fin 3 → Fin 2, (∀ r, w r ∈ S) →
      ∀ c ∈ S, (∀ r, c ≠ w r) → ∃ i : Fin 3, ∀ r, c i ≠ w r i := by
    decide
  intro w hw c hc hcw
  exact hdec w hw c hc hcw

/-- The binary even-parity code `{![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} ⊆ Fin 3 → Fin 2`
is not `2`-IPP: the pirate word `![1, 1, 1]` lies in the descendant cone of all three `2`-element
subsets of `{![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}`, whose common intersection is empty. -/
theorem not_isIPPCode_two_evenParity :
    ¬ IsIPPCode
      ({(![0, 0, 0] : Fin 3 → Fin 2), ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} : Set (Fin 3 → Fin 2))
      2 := by
  let S : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}
  let P₁ : Finset (Fin 3 → Fin 2) := {![0, 1, 1], ![1, 0, 1]}
  let P₂ : Finset (Fin 3 → Fin 2) := {![0, 1, 1], ![1, 1, 0]}
  let P₃ : Finset (Fin 3 → Fin 2) := {![1, 0, 1], ![1, 1, 0]}
  let y : Fin 3 → Fin 2 := ![1, 1, 1]
  have hcoe : (S : Set (Fin 3 → Fin 2)) = {![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton]
  rw [← hcoe, isIPPCode_iff_finset]
  intro hIPP
  have hP₁S : (P₁ : Set (Fin 3 → Fin 2)) ⊆ S := Finset.coe_subset.mpr (by decide)
  have hP₂S : (P₂ : Set (Fin 3 → Fin 2)) ⊆ S := Finset.coe_subset.mpr (by decide)
  have hP₃S : (P₃ : Set (Fin 3 → Fin 2)) ⊆ S := Finset.coe_subset.mpr (by decide)
  have hdesc₁ : y ∈ descendantCone (P₁ : Set (Fin 3 → Fin 2)) :=
    mem_descendantCone_iff_exists.mpr (by decide : ∀ i : Fin 3, ∃ p ∈ P₁, p i = y i)
  have hdesc₂ : y ∈ descendantCone (P₂ : Set (Fin 3 → Fin 2)) :=
    mem_descendantCone_iff_exists.mpr (by decide : ∀ i : Fin 3, ∃ p ∈ P₂, p i = y i)
  have hdesc₃ : y ∈ descendantCone (P₃ : Set (Fin 3 → Fin 2)) :=
    mem_descendantCone_iff_exists.mpr (by decide : ∀ i : Fin 3, ∃ p ∈ P₃, p i = y i)
  obtain ⟨x, hxS, hx⟩ := hIPP y ⟨P₁, hP₁S, by decide, by decide, hdesc₁⟩
  have h1 : x ∈ P₁ := hx P₁ hP₁S (by decide) (by decide) hdesc₁
  have h2 : x ∈ P₂ := hx P₂ hP₂S (by decide) (by decide) hdesc₂
  have h3 : x ∈ P₃ := hx P₃ hP₃S (by decide) (by decide) hdesc₃
  exact (by decide : ∀ x ∈ S, ¬ (x ∈ P₁ ∧ x ∈ P₂ ∧ x ∈ P₃)) x hxS ⟨h1, h2, h3⟩

/-- Sharp separation between `2`-frameproof (and `2̄`-separable) codes and `2`-IPP codes:
the binary even-parity code on `Fin 3 → Fin 2` is `2`-frameproof and `2̄`-separable, yet not
`2`-IPP. -/
theorem exists_frameproof_not_ipp :
    ∃ C : Set (Fin 3 → Fin 2),
      PaperLib.Set.IsFrameproofCode C 2 ∧ PaperLib.Set.IsSeparableCode C 2 ∧ ¬ IsIPPCode C 2 :=
  ⟨{![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]},
    isFrameproofCode_two_evenParity,
    isFrameproofCode_two_evenParity.isSeparableCode,
    not_isIPPCode_two_evenParity⟩

/-- The ternary code `{![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 2, 1, 2]} ⊆ Fin 4 → Fin 3` is `2`-IPP,
because coordinate `1` distinguishes all three codewords `{0, 1, 2}`. -/
theorem isIPPCode_two_ternary_triple :
    IsIPPCode
      ({(![0, 0, 0, 0] : Fin 4 → Fin 3), ![1, 1, 1, 1], ![0, 2, 1, 2]} : Set (Fin 4 → Fin 3))
      2 := by
  refine isIPPCode_of_injOn_coord (i := (1 : Fin 4)) ?_ 2
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert hxy; decide)

/-- The ternary code `{![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 2, 1, 2]} ⊆ Fin 4 → Fin 3` is not `2`-TA:
for `P = {![0, 0, 0, 0], ![1, 1, 1, 1]}` and pirate `y = ![0, 0, 1, 1]`, all three codewords lie at
Hamming distance `2` from `y`. -/
theorem not_isTraceabilityCode_two_ternary_triple :
    ¬ IsTraceabilityCode
      ({(![0, 0, 0, 0] : Fin 4 → Fin 3), ![1, 1, 1, 1], ![0, 2, 1, 2]} : Set (Fin 4 → Fin 3))
      2 := by
  let a : Fin 4 → Fin 3 := ![0, 0, 0, 0]
  let b : Fin 4 → Fin 3 := ![1, 1, 1, 1]
  let z : Fin 4 → Fin 3 := ![0, 2, 1, 2]
  let S : Finset (Fin 4 → Fin 3) := {a, b, z}
  let P : Finset (Fin 4 → Fin 3) := {a, b}
  let y : Fin 4 → Fin 3 := ![0, 0, 1, 1]
  have hcoe : (S : Set (Fin 4 → Fin 3)) = {a, b, z} := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton]
  rw [← hcoe, isTraceabilityCode_iff_finset]
  intro hTA
  have hPS : (P : Set (Fin 4 → Fin 3)) ⊆ S := Finset.coe_subset.mpr (by decide)
  have hdesc : y ∈ descendantCone (P : Set (Fin 4 → Fin 3)) :=
    mem_descendantCone_iff_exists.mpr (by decide : ∀ i : Fin 4, ∃ p ∈ P, p i = y i)
  obtain ⟨p, hpP, hlt⟩ := hTA P hPS (by decide) (by decide) y hdesc
  have hzlt : hammingDist y p < hammingDist y z := hlt z (by decide) (by decide)
  exact (by decide : ∀ p ∈ P, ¬ (hammingDist y p < hammingDist y z)) p hpP hzlt

/-- Sharp separation between `2`-IPP codes and `2`-traceability codes:
`{![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 2, 1, 2]} ⊆ Fin 4 → Fin 3` is `2`-IPP yet not `2`-TA. -/
theorem exists_ipp_not_traceability :
    ∃ C : Set (Fin 4 → Fin 3), IsIPPCode C 2 ∧ ¬ IsTraceabilityCode C 2 :=
  ⟨{![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 2, 1, 2]},
    isIPPCode_two_ternary_triple,
    not_isTraceabilityCode_two_ternary_triple⟩

end SeparationWitnesses

/-! ### 6. Cover-free, minimum-distance, and Reed–Solomon constructions -/

section Constructions

variable {ι α : Type*}

private lemma exists_mem_card_le_mul_agree [Fintype ι] [DecidableEq α]
    {P : Finset (ι → α)} (hP : P.Nonempty) {y : ι → α}
    (hy : y ∈ descendantCone (P : Set (ι → α))) :
    ∃ p ∈ P, Fintype.card ι ≤ P.card * (Fintype.card ι - hammingDist y p) := by
  have huniv : PaperLib.Finset.coordAgreement y P = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
    obtain ⟨p, hp, hpi⟩ := mem_descendantCone_iff_exists.mp hy i
    exact PaperLib.Finset.mem_coordAgreement_iff.mpr ⟨p, Finset.mem_coe.mp hp, hpi.symm⟩
  have hsum : Fintype.card ι ≤ ∑ p ∈ P, (Fintype.card ι - hammingDist y p) := by
    calc Fintype.card ι = (PaperLib.Finset.coordAgreement y P).card := by
          rw [huniv, Finset.card_univ]
      _ ≤ ∑ p ∈ P, (Fintype.card ι - hammingDist y p) :=
          PaperLib.Finset.card_coordAgreement_le_sum y P
  by_contra! hlt
  have hstrict :
      ∑ p ∈ P, (P.card * (Fintype.card ι - hammingDist y p)) < ∑ _p ∈ P, Fintype.card ι :=
    Finset.sum_lt_sum_of_nonempty hP hlt
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hstrict
  exact hstrict.not_ge (Nat.mul_le_mul_left P.card hsum)

private lemma coordAgreement_singleton_subset_of_mem_descendantCone [Fintype ι] [DecidableEq α]
    {P : Finset (ι → α)} {y : ι → α} (hy : y ∈ descendantCone (P : Set (ι → α))) (z : ι → α) :
    PaperLib.Finset.coordAgreement y {z} ⊆ PaperLib.Finset.coordAgreement z P := by
  intro i hi
  rw [PaperLib.Finset.mem_coordAgreement_iff] at hi ⊢
  obtain ⟨w, hw, hyw⟩ := hi
  have hwz : w = z := Finset.mem_singleton.mp hw
  obtain ⟨q, hqP, hqi⟩ := mem_descendantCone_iff_exists.mp hy i
  exact ⟨q, Finset.mem_coe.mp hqP, (hwz ▸ hyw).symm.trans hqi.symm⟩

/-- Every finite `(c, 1 - 1 / c)`-cover-free code `C` satisfying `1 ≤ c` and `c < C.card` is a
`c`-traceability code. The guard `c < C.card` is essential because `IsCoverFreeCode C c δ` is
vacuous whenever `C.card ≤ c`. -/
theorem isTraceabilityCode_of_isCoverFreeCode [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {c : ℕ} (hc : 1 ≤ c) (hcard : c < C.card)
    (hcf : PaperLib.Finset.IsCoverFreeCode C c (1 - 1 / (c : ℝ))) :
    IsTraceabilityCode (C : Set (ι → α)) c := by
  rw [PaperLib.Finset.isCoverFreeCode_iff_card_le hc hcard] at hcf
  rw [isTraceabilityCode_iff_finset]
  intro P hPC hP1 hPc y hy
  have hPC' : P ⊆ C := Finset.coe_subset.mp hPC
  obtain ⟨p, hpP, hpagree⟩ := exists_mem_card_le_mul_agree (Finset.card_pos.mp (by omega)) hy
  have hpc : Fintype.card ι ≤ c * (Fintype.card ι - hammingDist y p) :=
    hpagree.trans (Nat.mul_le_mul_right _ hPc)
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨p, hpP, fun z hzC hzP ↦ ?_⟩
  have hsub := coordAgreement_singleton_subset_of_mem_descendantCone hy z
  have hzle : Fintype.card ι - hammingDist y z ≤ (PaperLib.Finset.coordAgreement z P).card := by
    rw [← PaperLib.Finset.coordAgreement_singleton_card]
    exact Finset.card_le_card hsub
  have hzlt_real : ((PaperLib.Finset.coordAgreement z P).card : ℝ) <
      (1 - (1 - 1 / (c : ℝ))) * Fintype.card ι :=
    hcf P hPC' hP1 hPc z hzC hzP
  have hagree_lt_real :
      ((Fintype.card ι - hammingDist y z : ℕ) : ℝ) <
        ((Fintype.card ι - hammingDist y p : ℕ) : ℝ) := by
    have hpc_real : (Fintype.card ι : ℝ) ≤
        (c : ℝ) * ((Fintype.card ι - hammingDist y p : ℕ) : ℝ) := by
      exact_mod_cast hpc
    have hdiv : (1 - (1 - 1 / (c : ℝ))) * Fintype.card ι ≤
        ((Fintype.card ι - hammingDist y p : ℕ) : ℝ) := by
      have hc0 : (c : ℝ) ≠ 0 := hcpos.ne'
      have heq : (1 - (1 - 1 / (c : ℝ))) * Fintype.card ι = (Fintype.card ι : ℝ) / (c : ℝ) := by
        field_simp [hc0]
        ring
      rw [heq, div_le_iff₀ hcpos]
      linarith
    exact (Nat.cast_le.mpr hzle).trans_lt (hzlt_real.trans_le hdiv)
  have hagree_lt : Fintype.card ι - hammingDist y z < Fintype.card ι - hammingDist y p :=
    Nat.cast_lt.mp hagree_lt_real
  have hdp : hammingDist y p ≤ Fintype.card ι := hammingDist_le_card_fintype
  have hdz : hammingDist y z ≤ Fintype.card ι := hammingDist_le_card_fintype
  omega

/-- **Chor–Fiat–Naor / Stinson–Wei minimum-distance criterion (exact integer form)**:
if every pair of distinct codewords `x, z ∈ C` satisfies
`c ^ 2 * (Fintype.card ι - hammingDist x z) < Fintype.card ι`, then `C` is `c`-TA. -/
theorem chorFiatNaor_stinsonWei_ta_of_minDist [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {c : ℕ}
    (hd : ∀ x ∈ C, ∀ z ∈ C, x ≠ z →
      c ^ 2 * (Fintype.card ι - hammingDist x z) < Fintype.card ι) :
    IsTraceabilityCode C c := by
  rw [isTraceabilityCode_iff_finset]
  intro P hPC hP1 hPc y hy
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpP, hpagree⟩ := exists_mem_card_le_mul_agree hPne hy
  have hpc : Fintype.card ι ≤ c * (Fintype.card ι - hammingDist y p) :=
    hpagree.trans (Nat.mul_le_mul_right _ hPc)
  refine ⟨p, hpP, fun z hzC hzP ↦ ?_⟩
  have hsub := coordAgreement_singleton_subset_of_mem_descendantCone hy z
  have hzle : Fintype.card ι - hammingDist y z ≤
      ∑ q ∈ P, (Fintype.card ι - hammingDist z q) := by
    calc Fintype.card ι - hammingDist y z
        = (PaperLib.Finset.coordAgreement y {z}).card :=
          (PaperLib.Finset.coordAgreement_singleton_card y z).symm
      _ ≤ (PaperLib.Finset.coordAgreement z P).card := Finset.card_le_card hsub
      _ ≤ ∑ q ∈ P, (Fintype.card ι - hammingDist z q) :=
          PaperLib.Finset.card_coordAgreement_le_sum z P
  have hmul_lt : c ^ 2 * (Fintype.card ι - hammingDist y z) <
      c ^ 2 * (Fintype.card ι - hammingDist y p) := by
    calc c ^ 2 * (Fintype.card ι - hammingDist y z)
        ≤ c ^ 2 * ∑ q ∈ P, (Fintype.card ι - hammingDist z q) := Nat.mul_le_mul_left _ hzle
      _ = ∑ q ∈ P, c ^ 2 * (Fintype.card ι - hammingDist z q) := Finset.mul_sum _ _ _
      _ < ∑ _q ∈ P, Fintype.card ι := by
          refine Finset.sum_lt_sum_of_nonempty hPne fun q hqP ↦ ?_
          exact hd z hzC q (hPC hqP) (fun hzq ↦ hzP (hzq ▸ hqP))
      _ = P.card * Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ c * Fintype.card ι := Nat.mul_le_mul_right _ hPc
      _ ≤ c * (c * (Fintype.card ι - hammingDist y p)) := Nat.mul_le_mul_left _ hpc
      _ = c ^ 2 * (Fintype.card ι - hammingDist y p) := by ring
  have hagree_lt : Fintype.card ι - hammingDist y z < Fintype.card ι - hammingDist y p :=
    Nat.lt_of_mul_lt_mul_left hmul_lt
  have hdp : hammingDist y p ≤ Fintype.card ι := hammingDist_le_card_fintype
  have hdz : hammingDist y z ≤ Fintype.card ι := hammingDist_le_card_fintype
  omega

/-- **Chor–Fiat–Naor / Stinson–Wei minimum-distance criterion (real form)**:
for `1 ≤ c`, if every pair of distinct codewords `x, z ∈ C` has Hamming distance at least `d` with
`(1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι < d`, then `C` is `c`-TA. -/
theorem chorFiatNaor_stinsonWei_ta_of_minDist_real [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {c : ℕ} {d : ℝ} (hc : 1 ≤ c)
    (hd_gt : (1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι < d)
    (hd : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → d ≤ (hammingDist x z : ℝ)) :
    IsTraceabilityCode C c := by
  refine chorFiatNaor_stinsonWei_ta_of_minDist fun x hx z hz hxz ↦ ?_
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc2pos : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hxz_real : (1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι < (hammingDist x z : ℝ) :=
    hd_gt.trans_le (hd x hx z hz hxz)
  have hcast : ((c ^ 2 * (Fintype.card ι - hammingDist x z) : ℕ) : ℝ) < (Fintype.card ι : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hammingDist_le_card_fintype]
    have hdiff : (Fintype.card ι : ℝ) - (hammingDist x z : ℝ) <
        (Fintype.card ι : ℝ) / (c : ℝ) ^ 2 := by
      have hid : (Fintype.card ι : ℝ) - (1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι =
          (Fintype.card ι : ℝ) / (c : ℝ) ^ 2 := by
        ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hdiff hc2pos
    have hsimp : (c : ℝ) ^ 2 * ((Fintype.card ι : ℝ) / (c : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by
      field_simp [hc0]
    exact hmul.trans_eq hsimp
  exact Nat.cast_lt.mp hcast

/-- Minimum-distance criterion phrased directly via `Set.hammingMinDist`: for `1 ≤ c`, if
`(1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι < (C.hammingMinDist : ℝ)`, then `C` is `c`-TA. -/
theorem chorFiatNaor_stinsonWei_ta_of_hammingMinDist [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {c : ℕ} (hc : 1 ≤ c)
    (hd : (1 - 1 / (c : ℝ) ^ 2) * Fintype.card ι < (C.hammingMinDist : ℝ)) :
    IsTraceabilityCode C c :=
  chorFiatNaor_stinsonWei_ta_of_minDist_real hc hd fun _ hx _ hz hxz ↦
    Nat.cast_le.mpr (Set.hammingMinDist_le hx hz hxz)

/-- **Reed–Solomon `c`-traceability code construction**: for any field `F`, injective evaluation
locus `α : ι → F`, `c : ℕ`, and `1 ≤ k ≤ Fintype.card ι` satisfying
`c ^ 2 * (k - 1) < Fintype.card ι`, the Reed–Solomon code `TauCeti.reedSolomonCode α k` is
`c`-TA. -/
theorem reedSolomon_isTraceabilityCode {F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {c k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    (hparam : c ^ 2 * (k - 1) < Fintype.card ι) :
    IsTraceabilityCode (TauCeti.reedSolomonCode α k : Set (ι → F)) c := by
  refine chorFiatNaor_stinsonWei_ta_of_minDist fun x hx z hz hxz ↦ ?_
  have hd : Fintype.card ι - k + 1 ≤ hammingDist x z := by
    rw [← TauCeti.hammingMinDist_reedSolomonCode hα hk1 hkn]
    exact Set.hammingMinDist_le hx hz hxz
  have hagree : Fintype.card ι - hammingDist x z ≤ k - 1 := by omega
  exact (Nat.mul_le_mul_left (c ^ 2) hagree).trans_lt hparam

/-- Over a finite field `F`, when `α : ι → F` is injective and `k ≤ Fintype.card ι`, the
Reed–Solomon code `TauCeti.reedSolomonCode α k` has exactly `Fintype.card F ^ k` codewords. -/
theorem ncard_reedSolomonCode {F : Type*} [Field F] [Fintype F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hkn : k ≤ Fintype.card ι) :
    (TauCeti.reedSolomonCode α k : Set (ι → F)).ncard = Fintype.card F ^ k := by
  rw [TauCeti.reedSolomonCode_def]
  let e : (Fin k → F) ≃ (TauCeti.grsCode α 1 k : Set (ι → F)) :=
    ((Polynomial.degreeLTEquiv F k).symm.trans (TauCeti.grsEncodingEquiv hα 1 hkn)).toEquiv
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

section ConcreteRSWitness

/-- Local primality fact for `7`, used to synthesize `Field (ZMod 7)` for the concrete `49`-user
`2`-TA Reed–Solomon code without exporting a global instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness: the `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7` with evaluation locus
`i ↦ (i.val : ZMod 7)` is a `2`-traceability code (`2 ^ 2 * (2 - 1) = 4 < 5`). -/
theorem isTraceabilityCode_two_reedSolomon_zmod_seven :
    IsTraceabilityCode
      (TauCeti.reedSolomonCode (fun i : Fin 5 ↦ (i.val : ZMod 7)) 2 : Set (Fin 5 → ZMod 7)) 2 := by
  have hα : Function.Injective (fun i : Fin 5 ↦ (i.val : ZMod 7)) := by decide
  exact reedSolomon_isTraceabilityCode hα (by omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)

/-- The `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7` contains exactly `49` user codewords. -/
theorem ncard_reedSolomon_zmod_seven :
    (TauCeti.reedSolomonCode (fun i : Fin 5 ↦ (i.val : ZMod 7)) 2 : Set (Fin 5 → ZMod 7)).ncard =
      49 := by
  have hα : Function.Injective (fun i : Fin 5 ↦ (i.val : ZMod 7)) := by decide
  rw [ncard_reedSolomonCode hα (by rw [Fintype.card_fin]; omega), ZMod.card]
  norm_num

example :
    let α : Fin 5 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
    let C : Set (Fin 5 → ZMod 7) := (TauCeti.reedSolomonCode α 2 : Set (Fin 5 → ZMod 7))
    IsTraceabilityCode C 2 ∧ C.ncard = 49 :=
  ⟨isTraceabilityCode_two_reedSolomon_zmod_seven, ncard_reedSolomon_zmod_seven⟩

end ConcreteRSWitness

end Constructions

/-! ### 7. Combinatorial traitor tracing soundness -/

section TracingAlgorithm

variable {ι α : Type*}

/-- Nearest-neighbor traitor tracing decoder: given a nonempty finite code `C : Finset (ι → α)`
and a pirate word `y : ι → α`, returns a codeword in `C` minimizing `hammingDist y ·`. -/
noncomputable def traceTraitor [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (hC : C.Nonempty) (y : ι → α) : ι → α :=
  Classical.choose (Finset.exists_min_image C (hammingDist y) hC)

/-- Definitional equality unfolding `traceTraitor`. -/
theorem traceTraitor_def [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (hC : C.Nonempty) (y : ι → α) :
    traceTraitor C hC y = Classical.choose (Finset.exists_min_image C (hammingDist y) hC) := by
  rfl

/-- `traceTraitor C hC y` always outputs a member of `C`. -/
theorem traceTraitor_mem [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (hC : C.Nonempty) (y : ι → α) :
    traceTraitor C hC y ∈ C :=
  (Classical.choose_spec (Finset.exists_min_image C (hammingDist y) hC)).1

/-- `traceTraitor C hC y` minimizes `hammingDist y ·` over `C`. -/
theorem traceTraitor_le [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (hC : C.Nonempty) (y : ι → α) {w : ι → α} (hw : w ∈ C) :
    hammingDist y (traceTraitor C hC y) ≤ hammingDist y w :=
  (Classical.choose_spec (Finset.exists_min_image C (hammingDist y) hC)).2 w hw

/-- **Combinatorial traitor tracing soundness**: if `C` is a `c`-traceability code, then for every
coalition `P ⊆ C` with `1 ≤ P.card ≤ c` and every pirate word `y ∈ descendantCone P`,
`traceTraitor C hC y` identifies a member of `P`. -/
theorem combinatorialTraitorTracing_sound [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} (hC : C.Nonempty) {c : ℕ}
    (hTA : IsTraceabilityCode (C : Set (ι → α)) c)
    {P : Finset (ι → α)} (hPC : P ⊆ C) (hP1 : 1 ≤ P.card) (hPc : P.card ≤ c)
    {y : ι → α} (hy : y ∈ descendantCone (P : Set (ι → α))) :
    traceTraitor C hC y ∈ P :=
  Finset.mem_coe.mp <|
    isTraceabilityCode_iff_nearest_mem.mp hTA (Finset.coe_subset.mpr hPC) P.finite_toSet
      (by rwa [Set.ncard_coe_finset]) (by rwa [Set.ncard_coe_finset]) hy
      (Finset.mem_coe.mpr (traceTraitor_mem C hC y))
      (fun _ hw ↦ traceTraitor_le C hC y (Finset.mem_coe.mp hw))

end TracingAlgorithm

/-! ### 8. Alphabet size necessity (`q > c`) -/

section AlphabetNecessity

variable {ι α : Type*}

/-- **Alphabet size lower bound for `c`-IPP codes**: if `1 ≤ c` and `C` is a finite `c`-IPP code
with at least `c + 1` codewords, then the alphabet has strictly more than `c` symbols
(`c < Fintype.card α`). The guard `c + 1 ≤ C.ncard` is necessary because any code of size `≤ c`
admits smaller alphabets trivially. -/
theorem card_alphabet_gt_of_isIPPCode [Fintype α] {C : Set (ι → α)} {c : ℕ}
    (hc : 1 ≤ c) (hfin : C.Finite) (hcard : c + 1 ≤ C.ncard)
    (hIPP : IsIPPCode C c) :
    c < Fintype.card α := by
  classical
  by_contra! hq
  let S : Finset (ι → α) := hfin.toFinset
  have hScard : c + 1 ≤ S.card := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact hcard
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin (c + 1) ≃ T := (T.equivFinOfCardEq hTcard).symm
  let f : Fin (c + 1) ↪ ι → α := ⟨fun r ↦ (e r).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hfC : ∀ r : Fin (c + 1), f r ∈ C := fun r ↦ hfin.mem_toFinset.mp (hTS (e r).2)
  have hrep : ∀ i : ι, ∃ a b : Fin (c + 1), a ≠ b ∧ f a i = f b i := by
    intro i
    have hlt : Fintype.card α < Fintype.card (Fin (c + 1)) := by
      rw [Fintype.card_fin]
      omega
    exact Fintype.exists_ne_map_eq_of_card_lt (fun r ↦ f r i) hlt
  choose a b hab hfab using hrep
  let y : ι → α := fun i ↦ f (a i) i
  let P : Fin (c + 1) → Finset (ι → α) := fun j ↦ (Finset.univ.erase j).map f
  have hPC : ∀ j : Fin (c + 1), (P j : Set (ι → α)) ⊆ C := by
    intro j x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact hfC r
  have hPcard : ∀ j : Fin (c + 1), (P j).card = c := by
    intro j
    simp only [P, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have hPdesc : ∀ j : Fin (c + 1), y ∈ descendantCone (P j : Set (ι → α)) := by
    intro j
    rw [mem_descendantCone_iff_exists]
    intro i
    by_cases hij : a i = j
    · refine ⟨f (b i), Finset.mem_coe.mpr (Finset.mem_map.mpr ?_), (hfab i).symm⟩
      exact ⟨b i, Finset.mem_erase.mpr ⟨fun h ↦ hab i (hij.trans h.symm), Finset.mem_univ _⟩, rfl⟩
    · refine ⟨f (a i), Finset.mem_coe.mpr (Finset.mem_map.mpr ?_), rfl⟩
      exact ⟨a i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, rfl⟩
  rw [isIPPCode_iff_finset] at hIPP
  have hP1 : ∀ j : Fin (c + 1), 1 ≤ (P j).card := fun j ↦ (hPcard j).symm ▸ hc
  obtain ⟨x, -, hx⟩ := hIPP y ⟨P 0, hPC 0, hP1 0, (hPcard 0).le, hPdesc 0⟩
  have hx0 : x ∈ P 0 := hx (P 0) (hPC 0) (hP1 0) (hPcard 0).le (hPdesc 0)
  obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx0
  have hxr : f r ∈ P r := hx (P r) (hPC r) (hP1 r) (hPcard r).le (hPdesc r)
  obtain ⟨r', hr', hrr'⟩ := Finset.mem_map.mp hxr
  exact (Finset.mem_erase.mp hr').1 (f.injective hrr')

/-- **Alphabet size lower bound for `c`-traceability codes**: if `1 ≤ c` and `C` is a finite
`c`-TA code with at least `c + 1` codewords, then `c < Fintype.card α`. -/
theorem card_alphabet_gt_of_isTraceabilityCode [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {c : ℕ} (hc : 1 ≤ c) (hfin : C.Finite) (hcard : c + 1 ≤ C.ncard)
    (hTA : IsTraceabilityCode C c) :
    c < Fintype.card α :=
  card_alphabet_gt_of_isIPPCode hc hfin hcard hTA.isIPPCode

end AlphabetNecessity

end PaperLib.InformationTheory.Cryptography.TraitorTracing
