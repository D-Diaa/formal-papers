module

public import PaperLib.RepresentationTheory.Crystal.LSPath.Crystal
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral

import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import TauCeti.RepresentationTheory.LSPath.Integrality

/-!
# Demazure Subsets, String Recursion, and Character Formulas on Lakshmibai–Seshadri Paths

Let `P : RootPairing ι ℤ M N` be a finite reduced integral root pairing with base `b` and dominant
shape `λ ∈ dominantChamber P b`. Without assuming `Module.Finite ℤ M`, root spanning, or `2`
invertible, this module filters `TauCeti.LSPath P b lam` by Bruhat bounds on initial minimal coset
directions in `W / W_λ` and proves Littelmann's Demazure string property, Demazure recursion,
Demazure character formula, and combinatorial Weyl character formula:

1. **Demazure subsets, finsets, and characters** (`PaperLib.LSPath.demazureSet`,
   `PaperLib.LSPath.demazureFinset`, `PaperLib.LSPath.demazureCharacter`): paths `π` with initial
   direction `(π.dir 0).1` Bruhat-below the minimal coset representative of `w W_λ` (equivalently
   Bruhat-below `w`, `PaperLib.LSPath.mem_demazureSet_iff_bruhatLE`), the canonical `Finset`
   carrier `PaperLib.LSPath.demazureFinset`, and their weight sum in `AddMonoidAlgebra ℤ M`.
2. **Demazure string property and recursion** (`PaperLib.LSPath.mem_demazureSet_of_e_eq_some`,
   `PaperLib.LSPath.dir_zero_fIter_of_e_eq_none`, `PaperLib.LSPath.demazureSet_string_dichotomy`,
   `PaperLib.LSPath.mem_demazureSet_of_f_eq_some_of_coroot'_nonpos`,
   `PaperLib.LSPath.demazureSet_simple_mul_of_coroot'_nonneg`): `eᵢ`-closure of `B_w(λ)`,
   constancy of `τ₀(fᵢ^k π₀)` (`k ≥ 1`) along each maximal `i`-string `S` forcing
   `S ∩ B_w(λ) ∈ {∅, {π₀}, S}`, `fᵢ`-closure when `⟨w λ, αᵢ^∨⟩ ≤ 0`, and
   `B_{sᵢ w}(λ) = {fᵢ^k π | π ∈ B_w(λ), k ≥ 0}` when `⟨w λ, αᵢ^∨⟩ ≥ 0`.
3. **Demazure and Weyl character formulas**
   (`PaperLib.LSPath.demazureCharacter_wordProd_eq_prod_demazureOperator`,
   `PaperLib.LSPath.demazureCharacter_eq_prod_demazureOperator`,
   `PaperLib.LSPath.weylDenominator_mul_formalCharacter`):
   `ch B_w(λ) = D_{i₁} ⋯ D_{iᵣ}(e^λ)` along every reduced word of `w`, and
   `Δ · ch B(λ) = J(e^λ) = ∑_{w ∈ W} (-1)^{ℓ(w)} e^{w · λ}`.
4. **Rank-one witnesses** (`PaperLib.LSPath.exists_mem_and_exists_notMem_demazureSet_typeAOne`): on
   simply connected `A₁` at `2 ω₁`, `demazureSet (2 ω₁) 1` separates `straight` from
   `typeAOneSimplePath`.

## Main definitions

- `PaperLib.LSPath.demazureSet`, `PaperLib.LSPath.demazureFinset`,
  `PaperLib.LSPath.demazureCharacter`.

## Main results

- `PaperLib.LSPath.mem_demazureSet_iff`, `PaperLib.LSPath.mem_demazureSet_iff_bruhatLE`,
  `PaperLib.LSPath.demazureSet_eq_of_smul_eq`, `PaperLib.LSPath.demazureSet_mono`,
  `PaperLib.LSPath.straight_mem_demazureSet`, `PaperLib.LSPath.demazureSet_one`,
  `PaperLib.LSPath.demazureSet_eq_univ_of_forall_isLeftDescent`,
  `PaperLib.LSPath.demazureSet_eq_univ_of_isLongest`, `PaperLib.LSPath.demazureSet_longestElement`.
- `PaperLib.LSPath.mem_demazureFinset_iff`, `PaperLib.LSPath.coe_demazureFinset`,
  `PaperLib.LSPath.demazureCharacter_eq_sum_demazureFinset`.
- `PaperLib.LSPath.coeff_demazureCharacter`, `PaperLib.LSPath.demazureCharacter_one`,
  `PaperLib.LSPath.demazureCharacter_eq_of_smul_eq`,
  `PaperLib.LSPath.demazureCharacter_eq_formalCharacter_of_demazureSet_eq_univ`,
  `PaperLib.LSPath.demazureCharacter_longestElement`.
- `PaperLib.LSPath.dir_zero_of_e_eq_some`, `PaperLib.LSPath.mem_demazureSet_of_e_eq_some`,
  `PaperLib.LSPath.mem_demazureSet_of_eIter_eq_some`,
  `PaperLib.LSPath.dir_zero_fIter_of_e_eq_none`, `PaperLib.LSPath.demazureSet_string_dichotomy`,
  `PaperLib.LSPath.mem_demazureSet_of_f_eq_some_of_coroot'_nonpos`,
  `PaperLib.LSPath.mem_demazureSet_of_fIter_eq_some_of_coroot'_nonpos`,
  `PaperLib.LSPath.demazureSet_simple_mul_of_coroot'_nonneg`.
- `PaperLib.LSPath.demazureOperator_demazureCharacter_of_coroot'_nonneg`,
  `PaperLib.LSPath.demazureOperator_demazureCharacter_of_coroot'_nonpos`,
  `PaperLib.LSPath.demazureCharacter_wordProd_eq_prod_demazureOperator`,
  `PaperLib.LSPath.demazureCharacter_eq_prod_demazureOperator`,
  `PaperLib.LSPath.weylDenominator_mul_formalCharacter_eq_dotAlternatization`,
  `PaperLib.LSPath.weylDenominator_mul_formalCharacter`.
- `PaperLib.LSPath.straight_mem_demazureSet_typeAOne_one`,
  `PaperLib.LSPath.typeAOneSimplePath_notMem_demazureSet_one`,
  `PaperLib.LSPath.exists_mem_and_exists_notMem_demazureSet_typeAOne`.

## References

- P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142 (1995),
  499–525, DOI: 10.2307/2118553.
- P. Littelmann, *A Littlewood–Richardson rule for symmetrizable Kac–Moody algebras*, Invent. Math.
  116 (1994), 329–346, DOI: 10.1007/bf01231564.
- J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, GSM 42, AMS, 2002,
  DOI: 10.1090/gsm/042.
-/

public section

namespace PaperLib.LSPath

open AddMonoidAlgebra _root_.RootPairing PaperLib.RootPairing TauCeti TauCeti.LSPath TensorProduct

/-! ### 1. Demazure subsets and Demazure formal characters -/

section DemazureSet

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- **The Demazure subset `B_w(λ)` of Lakshmibai–Seshadri paths** of shape `λ`: the set of paths
`π : TauCeti.LSPath P b lam` whose initial minimal coset direction `(π.dir 0).1` lies
Bruhat-below the minimal coset representative of `w W_λ` in `weylCoxeterSystem P b`. -/
def demazureSet (lam : M) (w : P.weylGroup) : Set (TauCeti.LSPath P b lam) :=
  {π | (weylCoxeterSystem P b).BruhatLE (π.dir 0).1
    ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w)}

/-- Unfolding equation for `PaperLib.LSPath.demazureSet`. -/
theorem demazureSet_def (lam : M) (w : P.weylGroup) :
    demazureSet (P := P) (b := b) lam w =
      {π | (weylCoxeterSystem P b).BruhatLE (π.dir 0).1
        ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w)} :=
  (rfl)

/-- Membership in `demazureSet lam w` compares `(π.dir 0).1` with the minimal coset representative
of `w` modulo `P.wallIndices b lam`. -/
@[simp, grind =]
theorem mem_demazureSet_iff {w : P.weylGroup} {π : TauCeti.LSPath P b lam} :
    π ∈ demazureSet lam w ↔
      (weylCoxeterSystem P b).BruhatLE (π.dir 0).1
        ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w) :=
  Iff.rfl

/-- Since `(π.dir 0).1` is already a minimal coset representative modulo `P.wallIndices b lam`,
it lies Bruhat-below the minimal coset representative of `w` if and only if it lies Bruhat-below
`w` itself. -/
theorem mem_demazureSet_iff_bruhatLE {w : P.weylGroup} {π : TauCeti.LSPath P b lam} :
    π ∈ demazureSet lam w ↔ (weylCoxeterSystem P b).BruhatLE (π.dir 0).1 w := by
  rw [mem_demazureSet_iff]
  set cs := weylCoxeterSystem P b
  set J := P.wallIndices b lam
  refine ⟨fun h ↦ h.trans (cs.minimalCosetRep_bruhatLE J w), fun h ↦ ?_⟩
  exact (π.dir 0).2.bruhatLE_of_bruhatLE_mul cs
    (inv_mem (cs.inv_mul_minimalCosetRep_mem J w))
    (by rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]; exact h)

/-- For a dominant weight `λ`, `demazureSet lam w` depends only on the orbit weight `w • λ`. -/
theorem demazureSet_eq_of_smul_eq (hlam : lam ∈ P.dominantChamber b) {w w' : P.weylGroup}
    (h : w • lam = w' • lam) :
    demazureSet (P := P) (b := b) lam w = demazureSet lam w' := by
  have := P.flip_isReduced
  have hrep : (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w =
      (weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w' :=
    ((weylCoxeterSystem P b).minimalCosetRep_eq_minimalCosetRep_iff).mpr
      ((inv_mul_mem_parabolic_wallIndices_iff hlam).mpr h.symm)
  ext π
  rw [mem_demazureSet_iff, mem_demazureSet_iff, hrep]

/-- `demazureSet lam` is monotone with respect to the Bruhat order on `P.weylGroup`. -/
theorem demazureSet_mono {u w : P.weylGroup} (h : (weylCoxeterSystem P b).BruhatLE u w) :
    demazureSet (P := P) (b := b) lam u ⊆ demazureSet lam w :=
  fun _ hπ ↦ mem_demazureSet_iff_bruhatLE.mpr ((mem_demazureSet_iff_bruhatLE.mp hπ).trans h)

/-- The straight path `straight lam` lies in `demazureSet lam w` for every `w : P.weylGroup`. -/
theorem straight_mem_demazureSet (w : P.weylGroup) :
    (straight lam : TauCeti.LSPath P b lam) ∈ demazureSet lam w := by
  rw [mem_demazureSet_iff_bruhatLE, dir_straight]
  exact (weylCoxeterSystem P b).one_bruhatLE w

/-- At the identity `1 : P.weylGroup`, `demazureSet lam 1` consists solely of `straight lam`. -/
@[simp]
theorem demazureSet_one :
    demazureSet (P := P) (b := b) lam 1 = {straight lam} := by
  ext π
  rw [mem_demazureSet_iff_bruhatLE, Set.mem_singleton_iff,
    (weylCoxeterSystem P b).bruhatLE_one_iff, eq_straight_iff_dir_zero_eq_one]

private theorem bruhatLE_of_forall_isLeftDescent {B W : Type*} [Group W] {M₀ : CoxeterMatrix B}
    (cs : CoxeterSystem M₀ W) {w₀ : W} (hdesc : ∀ i, cs.IsLeftDescent w₀ i) (u : W) :
    cs.BruhatLE u w₀ := by
  obtain ⟨σ, -, rfl⟩ := cs.exists_isReduced u
  induction σ with
  | nil => rw [cs.wordProd_nil]; exact cs.one_bruhatLE w₀
  | cons i σ ih => rw [cs.wordProd_cons]; exact ih.simple_mul_of_isLeftDescent i (hdesc i)

/-- At any Weyl group element `w₀` of which every simple reflection is a left descent, the
Demazure subset `demazureSet lam w₀` is the entire path set `Set.univ`. -/
theorem demazureSet_eq_univ_of_forall_isLeftDescent {w₀ : P.weylGroup}
    (hw₀ : ∀ i, (weylCoxeterSystem P b).IsLeftDescent w₀ i) :
    demazureSet (P := P) (b := b) lam w₀ = Set.univ := by
  ext π
  simp only [mem_demazureSet_iff_bruhatLE, Set.mem_univ, iff_true]
  exact bruhatLE_of_forall_isLeftDescent (weylCoxeterSystem P b) hw₀ (π.dir 0).1

/-- At any longest element `w₀` of `weylCoxeterSystem P b`, `demazureSet lam w₀` is `Set.univ`. -/
theorem demazureSet_eq_univ_of_isLongest {w₀ : P.weylGroup}
    (hw₀ : (weylCoxeterSystem P b).IsLongest w₀) :
    demazureSet (P := P) (b := b) lam w₀ = Set.univ :=
  demazureSet_eq_univ_of_forall_isLeftDescent hw₀.isLeftDescent

/-- At the canonical longest element `longestElement P b`, `demazureSet lam (longestElement P b)`
is the entire path set `Set.univ`. -/
@[simp]
theorem demazureSet_longestElement :
    demazureSet (P := P) (b := b) lam (longestElement P b) = Set.univ :=
  demazureSet_eq_univ_of_isLongest (P.isLongest_longestElement b)

/-- **The Demazure finset `B_w(λ)` of Lakshmibai–Seshadri paths** of dominant shape `λ`: the
canonical `Finset` realization of `demazureSet lam w` inside the finite type
`TauCeti.LSPath P b lam`. -/
noncomputable def demazureFinset (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    Finset (TauCeti.LSPath P b lam) := by
  classical
  let _ := @Fintype.ofFinite (TauCeti.LSPath P b lam) (by
    have := P.flip_isReduced; exact TauCeti.LSPath.finite hlam)
  exact Finset.univ.filter (· ∈ demazureSet lam w)

/-- Unfolding equation for `PaperLib.LSPath.demazureFinset`. -/
theorem demazureFinset_def (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    demazureFinset hlam w = by
      classical
      let _ := @Fintype.ofFinite (TauCeti.LSPath P b lam) (by
        have := P.flip_isReduced
        exact TauCeti.LSPath.finite hlam)
      exact Finset.univ.filter (· ∈ demazureSet lam w) :=
  (rfl)

private theorem demazureFinset_eq_filter (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) [inst : Fintype (TauCeti.LSPath P b lam)]
    [dec : DecidablePred (· ∈ demazureSet (P := P) (b := b) lam w)] :
    demazureFinset hlam w = Finset.univ.filter (· ∈ demazureSet lam w) := by
  rw [demazureFinset_def]
  exact Subsingleton.elim
      (@Fintype.ofFinite (TauCeti.LSPath P b lam) (by
        have := P.flip_isReduced; exact TauCeti.LSPath.finite hlam))
      inst ▸
    Subsingleton.elim (Classical.decPred _) dec ▸ rfl

/-- Membership in `demazureFinset hlam w` coincides with membership in `demazureSet lam w`. -/
@[simp, grind =]
theorem mem_demazureFinset_iff (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup}
    {π : TauCeti.LSPath P b lam} :
    π ∈ demazureFinset hlam w ↔ π ∈ demazureSet lam w := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureFinset_eq_filter hlam w, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ π)

/-- Coercing `demazureFinset hlam w` to a set recovers `demazureSet lam w`. -/
@[simp]
theorem coe_demazureFinset (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    (demazureFinset hlam w : Set (TauCeti.LSPath P b lam)) = demazureSet lam w := by
  ext π
  rw [Finset.mem_coe, mem_demazureFinset_iff]

/-- **The Demazure formal character** `ch B_w(λ) = ∑_{π ∈ B_w(λ)} e^{wt(π)} ∈ AddMonoidAlgebra ℤ M`
of the Demazure subset `demazureSet lam w` for a dominant weight `λ ∈ dominantChamber P b`. -/
noncomputable def demazureCharacter (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M := by
  classical
  let _ := @Fintype.ofFinite (TauCeti.LSPath P b lam) (by
    have := P.flip_isReduced; exact TauCeti.LSPath.finite hlam)
  exact ∑ π ∈ Finset.univ.filter (· ∈ demazureSet lam w), single (wt hlam π) 1

/-- Unfolding equation for `PaperLib.LSPath.demazureCharacter`. -/
theorem demazureCharacter_def (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) :
    demazureCharacter hlam w = by
      classical
      let _ := @Fintype.ofFinite (TauCeti.LSPath P b lam) (by
        have := P.flip_isReduced
        exact TauCeti.LSPath.finite hlam)
      exact ∑ π ∈ Finset.univ.filter (· ∈ demazureSet lam w), single (wt hlam π) 1 :=
  (rfl)

private theorem demazureCharacter_eq_sum_filter (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) [inst : Fintype (TauCeti.LSPath P b lam)]
    [dec : DecidablePred (· ∈ demazureSet (P := P) (b := b) lam w)] :
    demazureCharacter hlam w =
      ∑ π ∈ Finset.univ.filter (· ∈ demazureSet lam w), single (wt hlam π) 1 := by
  rw [demazureCharacter_def]
  exact Subsingleton.elim
      (@Fintype.ofFinite (TauCeti.LSPath P b lam) (by
        have := P.flip_isReduced; exact TauCeti.LSPath.finite hlam))
      inst ▸
    Subsingleton.elim (Classical.decPred _) dec ▸ rfl

/-- `demazureCharacter hlam w` is the weight sum over `demazureFinset hlam w`. -/
theorem demazureCharacter_eq_sum_demazureFinset (hlam : lam ∈ P.dominantChamber b)
    (w : P.weylGroup) :
    demazureCharacter hlam w = ∑ π ∈ demazureFinset hlam w, single (wt hlam π) 1 := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam w, demazureFinset_eq_filter hlam w]

/-- The coefficient of `μ` in `demazureCharacter hlam w` counts paths in `demazureSet lam w` of
weight `μ`. -/
@[simp]
theorem coeff_demazureCharacter (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup) (μ : M) :
    (demazureCharacter hlam w).coeff μ =
      (Nat.card {π : TauCeti.LSPath P b lam // π ∈ demazureSet lam w ∧ wt hlam π = μ} : ℤ) := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam w, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole,
    Finset.filter_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- At `w = 1`, the Demazure formal character is the single basis element `e^λ`. -/
@[simp]
theorem demazureCharacter_one (hlam : lam ∈ P.dominantChamber b) :
    demazureCharacter hlam 1 = single lam 1 := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam 1]
  have hfilt : Finset.univ.filter (· ∈ demazureSet (P := P) (b := b) lam 1) = {straight lam} := by
    ext π; simp [demazureSet_one]
  rw [hfilt, Finset.sum_singleton, wt_straight]

/-- For a dominant weight `λ`, `demazureCharacter hlam w` depends only on `w • λ`. -/
theorem demazureCharacter_eq_of_smul_eq (hlam : lam ∈ P.dominantChamber b) {w w' : P.weylGroup}
    (h : w • lam = w' • lam) :
    demazureCharacter hlam w = demazureCharacter hlam w' := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam w, demazureCharacter_eq_sum_filter hlam w']
  congr 1; ext π; simp [demazureSet_eq_of_smul_eq hlam h]

/-- Whenever `demazureSet lam w = Set.univ`, the Demazure character equals the full formal
character `PaperLib.LSPath.formalCharacter hlam`. -/
theorem demazureCharacter_eq_formalCharacter_of_demazureSet_eq_univ
    (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup}
    (hw : demazureSet (P := P) (b := b) lam w = Set.univ) :
    demazureCharacter hlam w = formalCharacter hlam := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam w, formalCharacter_eq_normalCrystal_formalCharacter hlam,
    NormalCrystal.formalCharacter_def]
  have hfilt : Finset.univ.filter (· ∈ demazureSet (P := P) (b := b) lam w) = Finset.univ := by
    ext π; simp [hw]
  rw [hfilt]; simp only [normalCrystal_wt]

/-- The Demazure character at `longestElement P b` equals
`PaperLib.LSPath.formalCharacter hlam`. -/
@[simp]
theorem demazureCharacter_longestElement (hlam : lam ∈ P.dominantChamber b) :
    demazureCharacter hlam (longestElement P b) = formalCharacter hlam :=
  demazureCharacter_eq_formalCharacter_of_demazureSet_eq_univ hlam demazureSet_longestElement

end DemazureSet

/-! ### 2. Demazure string property and recursion -/

section DemazureString

private theorem sameRay_head_normalize {𝕜 V : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {v : V} (hv : v ≠ 0) (l : List V) :
    ∃ w m, PLPath.normalize 𝕜 (v :: l) = w :: m ∧ w ≠ 0 ∧ SameRay 𝕜 v w := by
  rw [PLPath.normalize_cons]
  rcases PLPath.normalize 𝕜 l with _ | ⟨u, m⟩
  · exact ⟨v, [], PLPath.consMerge_nil_of_ne_zero hv, hv, SameRay.rfl⟩
  · by_cases hvu : SameRay 𝕜 v u
    · exact ⟨v + u, m, PLPath.consMerge_cons_of_sameRay hvu, hvu.add_ne_zero hv,
        SameRay.rfl.add_right hvu⟩
    · exact ⟨v, u :: m, PLPath.consMerge_cons_of_not_sameRay hvu, hv, SameRay.rfl⟩

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

private theorem dir_zero_eq_of_toRatPLPath_eq_ofSegments
    (hlam : lam ∈ P.dominantChamber b) {η : TauCeti.LSPath P b lam}
    {c : ℚ} (hc : 0 < c) {u : P.weylGroup}
    (hu : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u)
    {l : List (ℚ ⊗[ℤ] M)}
    (hpath : toRatPLPath η = PLPath.ofSegments ℚ (c • ratWeightMap P (u • lam) :: l)) :
    (η.dir 0).1 = u := by
  have := P.flip_isReduced
  rcases eq_or_ne lam 0 with rfl | hlam0
  · exact eq_of_isMinimalCosetRep_of_smul_eq hlam (η.dir 0).2 hu (by simp)
  have hulam_ne : ratWeightMap P (u • lam) ≠ 0 := fun h0 ↦
    hlam0 (by
      simpa using congrArg (u⁻¹ • ·) (ratWeightMap_injective P (h0.trans (map_zero _).symm)))
  obtain ⟨w, m, hnorm, -, hray⟩ :=
    sameRay_head_normalize (𝕜 := ℚ) (smul_ne_zero hc.ne' hulam_ne) l
  have hseg : (toRatPLPath η).segments = w :: m := by
    rw [hpath, PLPath.segments_ofSegments, hnorm]
  have hp := η.isDistinguished_timed ℚ (ratWeightMap P) hlam (ratWeightMap_injective P).injOn
  have hS := pairwise_not_sameRay_ratWeightMap_orbit P b lam
  have h0S : (0 : ℚ ⊗[ℤ] M) ∉
      Set.range fun g : P.weylGroup ↦ ratWeightMap P (g • lam) := by
    rintro ⟨g, hg⟩
    exact hlam0 (by
      simpa using congrArg (g⁻¹ • ·) (ratWeightMap_injective P (hg.trans (map_zero _).symm)))
  have hseg_η : (toRatPLPath η).segments = (η.timed ℚ (ratWeightMap P)).map Prod.snd := by
    rw [toRatPLPath_def, toPLPath_def, PLPath.segments_ofSegments,
      (hp.isReduced hS h0S).normalize_eq]
  have hhead : w = (η.duration 0 : ℚ) • ratWeightMap P ((η.dir 0).1 • lam) := by
    have h1 := hseg.symm.trans hseg_η
    simp only [timed_def, List.ofFn_succ, List.map_cons, List.cons.injEq] at h1
    exact h1.1
  have hd0 : (0 : ℚ) < (η.duration 0 : ℚ) := Rat.cast_pos.mpr (η.duration_pos 0)
  have hray' : SameRay ℚ (ratWeightMap P (u • lam)) (ratWeightMap P ((η.dir 0).1 • lam)) := by
    rw [hhead] at hray
    have h1 := (hray.pos_smul_left (inv_pos.mpr hc)).pos_smul_right (inv_pos.mpr hd0)
    rwa [inv_smul_smul₀ hc.ne', inv_smul_smul₀ hd0.ne'] at h1
  have hweq : ratWeightMap P ((η.dir 0).1 • lam) = ratWeightMap P (u • lam) := by
    by_contra hne
    exact hS ⟨(η.dir 0).1, rfl⟩ ⟨u, rfl⟩ hne hray'.symm
  exact eq_of_isMinimalCosetRep_of_smul_eq hlam (η.dir 0).2 hu (ratWeightMap_injective P hweq)

/-- **Initial direction under crystal raising**: if `eᵢ π = some η`, then either `τ₀(η) = τ₀(π)`
(the falling window starts after time `0`), or `⟨τ₀(π) λ, αᵢ^∨⟩ < 0` and `τ₀(η) = sᵢ τ₀(π)`
(the falling window starts at time `0`). -/
theorem dir_zero_of_e_eq_some (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π η : TauCeti.LSPath P b lam} (h : (normalCrystal hlam).e i π = some η) :
    (η.dir 0).1 = (π.dir 0).1 ∨
      (P.coroot' i ((π.dir 0).1 • lam) < 0 ∧
        (η.dir 0).1 = (weylCoxeterSystem P b).simple i * (π.dir 0).1) := by
  have hraise : PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) =
      some (toRatPLPath η) := by rwa [normalCrystal_e, crystalRaise_eq_some_iff] at h
  have hmin : (toRatPLPath π).minHeight (ratCorootForm P i) ≤ -1 := by
    have hnone := mt (PLPath.raise_eq_none_iff (f := ratCorootForm P i)
      (x := ratWeightMap P (P.root i)) (p := toRatPLPath π)).mpr
    rw [hraise] at hnone
    linarith [not_lt.mp (hnone (by simp))]
  rw [toRatPLPath_def] at hraise hmin
  obtain ⟨j₀, k₁, θ, hj₀k₁, -, hθ₀, -, -, -, hfall, -, -, heq⟩ :=
    exists_raise_toPLPath_eq π hlam (ratWeightMap P) i (ratCorootForm P i)
      (ratCorootForm_apply_ratWeightMap P i) (ratWeightMap P (P.root i)) hmin
  have hη : toRatPLPath η = _ := Option.some.inj (hraise.symm.trans heq)
  set L := (π.timed ℚ (ratWeightMap P)).map Prod.snd
  have hd0 : (0 : ℚ) < π.duration 0 := π.duration_pos 0
  rcases Nat.eq_zero_or_pos (j₀ : ℕ) with hj0 | hjpos
  · obtain rfl : j₀ = 0 := Fin.ext hj0
    rcases hθ₀.eq_or_lt with rfl | hθpos
    · right
      have hfall0 := hfall 0 le_rfl hj₀k₁
      simp only [List.take_zero, List.sum_nil, map_zero, L, timed_def, List.ofFn_succ,
        List.map_cons, List.take_succ_cons, List.sum_cons, add_zero, Rat.cast_eq_id, id_eq,
        map_smul, smul_eq_mul, ratCorootForm_apply_ratWeightMap P] at hfall0
      have hneg : P.coroot' i ((π.dir 0).1 • lam) < 0 :=
        by exact_mod_cast neg_of_mul_neg_right hfall0 hd0.le
      refine ⟨hneg, ?_⟩
      simp only [Fin.val_zero, List.take_zero, List.nil_append, zero_mul, sub_zero, one_mul,
        zero_smul, List.map_cons, List.cons_append, Rat.cast_eq_id, id_eq] at hη
      rw [PLPath.ofSegments_zero_cons, map_smul,
        ← P.map_reflection_eq_preReflection i (ratCorootForm_apply_ratWeightMap P i),
        ← simple_mul_smul_eq_reflection] at hη
      exact dir_zero_eq_of_toRatPLPath_eq_ofSegments hlam hd0
        (isMinimalCosetRep_simple_mul_of_coroot'_ne_zero (π.dir 0).2 hneg.ne) hη
    · left
      simp only [Fin.val_zero, List.take_zero, List.nil_append, List.cons_append,
        Rat.cast_eq_id, id_eq] at hη
      exact dir_zero_eq_of_toRatPLPath_eq_ofSegments hlam (mul_pos hθpos hd0) (π.dir 0).2 hη
  · left
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    have hL : L.take (j₀ : ℕ) =
        π.duration 0 • ratWeightMap P ((π.dir 0).1 • lam) :: L.tail.take n := by
      rw [hn]
      simp only [L, timed_def, List.ofFn_succ, List.map_cons, List.take_succ_cons, List.tail_cons,
        Rat.cast_eq_id, id_eq]
    rw [hL, List.cons_append, List.cons_append] at hη
    exact dir_zero_eq_of_toRatPLPath_eq_ofSegments hlam hd0 (π.dir 0).2 hη

/-- **Demazure subsets are closed under crystal raising**: if `π ∈ demazureSet lam w` and
`eᵢ π = some η`, then `η ∈ demazureSet lam w`. -/
theorem mem_demazureSet_of_e_eq_some (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup}
    {i : b.support} {π η : TauCeti.LSPath P b lam} (hπ : π ∈ demazureSet lam w)
    (he : (normalCrystal hlam).e i π = some η) :
    η ∈ demazureSet lam w := by
  rw [mem_demazureSet_iff_bruhatLE] at hπ ⊢
  rcases dir_zero_of_e_eq_some hlam he with heq | ⟨hneg, heq⟩
  · rwa [heq]
  · rw [heq, weylCoxeterSystem_simple]
    exact (bruhatStep_ofIdx_mul_of_coroot'_neg hlam (b.isPos_of_mem_support i.2)
      hneg).bruhatLE.trans hπ

/-- Iterated crystal raising preserves membership in `demazureSet lam w`. -/
theorem mem_demazureSet_of_eIter_eq_some (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup}
    {i : b.support} {k : ℕ} {π η : TauCeti.LSPath P b lam} (hπ : π ∈ demazureSet lam w)
    (he : (normalCrystal hlam).eIter i k π = some η) :
    η ∈ demazureSet lam w := by
  induction k generalizing π with
  | zero => rw [NormalCrystal.eIter_zero, Option.some.injEq] at he; exact he ▸ hπ
  | succ k ih =>
    rw [NormalCrystal.eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨ρ, hρ, hk⟩ := he
    exact ih (mem_demazureSet_of_e_eq_some hlam hπ hρ) hk

/-- **Initial-direction dichotomy along an `i`-string**: for any `i`-string head `π₀`
(`eᵢ π₀ = none`), either every lowered element `fᵢ^k π₀` (`k ≥ 1`) has initial direction
`τ₀(π₀)`, or `⟨τ₀(π₀) λ, αᵢ^∨⟩ > 0` and every lowered element `fᵢ^k π₀` (`k ≥ 1`) has initial
direction `sᵢ τ₀(π₀)`. -/
theorem dir_zero_fIter_of_e_eq_none (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π₀ : TauCeti.LSPath P b lam} (h0 : (normalCrystal hlam).e i π₀ = none) :
    (∀ k ≥ 1, ∀ η, (normalCrystal hlam).fIter i k π₀ = some η →
        (η.dir 0).1 = (π₀.dir 0).1) ∨
      (0 < P.coroot' i ((π₀.dir 0).1 • lam) ∧
        ∀ k ≥ 1, ∀ η, (normalCrystal hlam).fIter i k π₀ = some η →
          (η.dir 0).1 = (weylCoxeterSystem P b).simple i * (π₀.dir 0).1) := by
  set F := ratCorootForm P i
  set x := ratWeightMap P (P.root i)
  have hx : F x = 2 := ratCorootForm_apply_root P i
  have hε0 : (normalCrystal hlam).ε i π₀ = 0 := (normalCrystal hlam).ε_eq_zero_iff.mpr h0
  have hmin0 : (toRatPLPath π₀).minHeight F = 0 := by
    have h1 := natCast_crystalEps hlam i π₀
    rw [← normalCrystal_ε, hε0, Nat.cast_zero] at h1; linarith
  set v₀ : ℚ ⊗[ℤ] M := π₀.duration 0 • ratWeightMap P ((π₀.dir 0).1 • lam)
  set l : List (ℚ ⊗[ℤ] M) := ((π₀.timed ℚ (ratWeightMap P)).map Prod.snd).tail
  have hπ₀_path : toRatPLPath π₀ = PLPath.ofSegments ℚ (v₀ :: l) := by
    rw [toRatPLPath_def, toPLPath_def]
    simp only [v₀, l, timed_def, List.ofFn_succ, List.map_cons, List.tail_cons,
      Rat.cast_eq_id, id_eq]
  set M_val : ℚ := F v₀ + PLPath.listMinHeight F l
  have hM_nonneg : 0 ≤ M_val := by
    have hm := hmin0
    rw [hπ₀_path, PLPath.minHeight_ofSegments, PLPath.listMinHeight_cons] at hm
    by_contra! hlt
    exact hlt.ne (min_eq_right hlt.le ▸ hm)
  have hd0 : (0 : ℚ) < π₀.duration 0 := π₀.duration_pos 0
  have hfIter_cap (k : ℕ) (η : TauCeti.LSPath P b lam)
      (hk : (normalCrystal hlam).fIter i k π₀ = some η) :
      toRatPLPath η = PLPath.ofSegments ℚ (PLPath.reflectRecords F x (k : ℚ) (v₀ :: l)) := by
    have hs : ((normalCrystal hlam).fIter i k π₀).isSome := by rw [hk]; rfl
    have hk_le : k ≤ (normalCrystal hlam).φ i π₀ := (normalCrystal hlam).isSome_fIter_iff.mp hs
    have hk_bound : (k : ℚ) ≤ F (toRatPLPath π₀).endpoint - (toRatPLPath π₀).minHeight F := by
      rw [← natCast_crystalPhi hlam i π₀, ← normalCrystal_φ]; exact_mod_cast hk_le
    have hmap := map_toRatPLPath_fIter hlam i k π₀
    rw [hk, Option.map_some, PLPath.lowerIter_eq_some_cappedReflection hx (n := k) _ hk_bound,
      Option.some.injEq, hmin0, zero_add, hπ₀_path, PLPath.cappedReflection_ofSegments] at hmap
    exact hmap
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · left
    intro k _ η hk
    have hcap := hfIter_cap k η hk
    have hnonpos : min (F v₀ + PLPath.listMinHeight F l) (k : ℚ) ≤ 0 := by
      change min M_val (k : ℚ) ≤ 0; rw [← hM0]; exact min_le_left _ _
    rw [PLPath.reflectRecords_cons_of_nonpos hnonpos] at hcap
    exact dir_zero_eq_of_toRatPLPath_eq_ofSegments hlam hd0 (π₀.dir 0).2 hcap
  · right
    have hFv₀ : 0 < F v₀ := by linarith [PLPath.listMinHeight_nonpos (f := F) l]
    have hcor : 0 < P.coroot' i ((π₀.dir 0).1 • lam) := by
      have hFv₀' : F v₀ = π₀.duration 0 * (P.coroot' i ((π₀.dir 0).1 • lam) : ℚ) := by
        simp only [v₀, F, map_smul, smul_eq_mul, ratCorootForm_apply_ratWeightMap P]
      exact_mod_cast pos_of_mul_pos_right (hFv₀' ▸ hFv₀) hd0.le
    refine ⟨hcor, fun k hk1 η hk ↦ ?_⟩
    have hcap := hfIter_cap k η hk
    have hpos : 0 < min (F v₀ + PLPath.listMinHeight F l) (k : ℚ) :=
      lt_min hMpos (by exact_mod_cast (show 0 < k by omega))
    rw [PLPath.reflectRecords_cons_of_pos hpos] at hcap
    set r := min (F v₀ + PLPath.listMinHeight F l) (k : ℚ)
    have hrefl : Module.preReflection x F ((r / F v₀) • v₀) =
        ((r / F v₀) * π₀.duration 0) •
          ratWeightMap P (((weylCoxeterSystem P b).simple i * (π₀.dir 0).1) • lam) := by
      simp only [v₀, smul_smul, map_smul, x, F,
        ← P.map_reflection_eq_preReflection i (ratCorootForm_apply_ratWeightMap P i),
        ← simple_mul_smul_eq_reflection]
    rw [hrefl] at hcap
    exact dir_zero_eq_of_toRatPLPath_eq_ofSegments hlam (mul_pos (div_pos hpos hFv₀) hd0)
      (isMinimalCosetRep_simple_mul_of_coroot'_ne_zero (π₀.dir 0).2 hcor.ne') hcap

/-- **The Demazure string property**: for any maximal `i`-string
`S = {η | ∃ k, fᵢ^k π₀ = some η}` with head `π₀` (`eᵢ π₀ = none`) and any `w : P.weylGroup`, the
intersection `S ∩ demazureSet lam w` is `∅`, `{π₀}`, or all of `S`. -/
theorem demazureSet_string_dichotomy (hlam : lam ∈ P.dominantChamber b) (w : P.weylGroup)
    {i : b.support} {π₀ : TauCeti.LSPath P b lam} (h0 : (normalCrystal hlam).e i π₀ = none) :
    let S : Set (TauCeti.LSPath P b lam) :=
      {η | ∃ k, (normalCrystal hlam).fIter i k π₀ = some η}
    S ∩ demazureSet lam w = ∅ ∨
      S ∩ demazureSet lam w = {π₀} ∨
      S ∩ demazureSet lam w = S := by
  intro S
  by_cases hπ₀ : π₀ ∈ demazureSet lam w
  · right
    have hfull_of (hpos_mem : ∀ k ≥ 1, ∀ η, (normalCrystal hlam).fIter i k π₀ = some η →
        η ∈ demazureSet lam w) : S ∩ demazureSet lam w = S := by
      refine Set.inter_eq_left.mpr fun η ⟨k, hk⟩ ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [NormalCrystal.fIter_zero, Option.some.injEq] at hk; exact hk ▸ hπ₀
      · exact hpos_mem k hkpos η hk
    rcases dir_zero_fIter_of_e_eq_none hlam h0 with hsame | ⟨_, hrefl⟩
    · exact Or.inr (hfull_of fun k hkpos η hk ↦ by
        rw [mem_demazureSet_iff_bruhatLE, hsame k hkpos η hk, ← mem_demazureSet_iff_bruhatLE]
        exact hπ₀)
    · by_cases hsw : (weylCoxeterSystem P b).BruhatLE
          ((weylCoxeterSystem P b).simple i * (π₀.dir 0).1) w
      · exact Or.inr (hfull_of fun k hkpos η hk ↦ by
          rw [mem_demazureSet_iff_bruhatLE, hrefl k hkpos η hk]; exact hsw)
      · left
        ext η
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨k, hk⟩, hη⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨0, NormalCrystal.fIter_zero _ _⟩, hπ₀⟩⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [NormalCrystal.fIter_zero, Option.some.injEq] at hk; exact hk.symm
        · rw [mem_demazureSet_iff_bruhatLE, hrefl k hkpos η hk] at hη; exact absurd hη hsw
  · left
    ext η
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ⟨_, hk⟩ hη ↦ hπ₀ (mem_demazureSet_of_eIter_eq_some hlam hη
      ((normalCrystal hlam).fIter_eq_some_iff.mp hk))

private noncomputable def iStringHead (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : TauCeti.LSPath P b lam) :
    {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none} :=
  let c := normalCrystal hlam
  let η := (c.eIter i (c.ε i π) π).get (c.isSome_eIter_iff.mpr le_rfl)
  ⟨η, c.ε_eq_zero_iff.mp (by
    have := c.ε_of_eIter_eq_some (y := η) (Option.some_get _).symm; omega)⟩

private theorem eIter_eq_some_iStringHead (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : TauCeti.LSPath P b lam) :
    (normalCrystal hlam).eIter i ((normalCrystal hlam).ε i π) π =
      some (iStringHead hlam i π).1 :=
  (Option.some_get _).symm

private theorem fIter_iStringHead_eq_some (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : TauCeti.LSPath P b lam) :
    (normalCrystal hlam).fIter i ((normalCrystal hlam).ε i π) (iStringHead hlam i π).1 =
      some π :=
  (normalCrystal hlam).fIter_eq_some_iff.mpr (eIter_eq_some_iStringHead hlam i π)

/-- When `⟨w λ, αᵢ^∨⟩ ≤ 0`, `demazureSet lam w` is closed under crystal lowering `fᵢ`. -/
theorem mem_demazureSet_of_f_eq_some_of_coroot'_nonpos (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : P.coroot' i (w • lam) ≤ 0)
    {π η : TauCeti.LSPath P b lam} (hπ : π ∈ demazureSet lam w)
    (hf : (normalCrystal hlam).f i π = some η) :
    η ∈ demazureSet lam w := by
  have := P.flip_isReduced
  set cs := weylCoxeterSystem P b
  set J := P.wallIndices b lam
  set u := cs.minimalCosetRep J w
  have hu_smul : u • lam = w • lam :=
    (inv_mul_mem_parabolic_wallIndices_iff hlam).mp (cs.inv_mul_minimalCosetRep_mem J w)
  have hu_cor : P.coroot' i (u • lam) ≤ 0 := hu_smul ▸ hw
  set π₀ := (iStringHead hlam i π).1
  have hπ₀_u : cs.BruhatLE (π₀.dir 0).1 u := mem_demazureSet_iff.mp
    (mem_demazureSet_of_eIter_eq_some hlam hπ (eIter_eq_some_iStringHead hlam i π))
  have hfIter_η : (normalCrystal hlam).fIter i ((normalCrystal hlam).ε i π + 1) π₀ = some η := by
    rw [NormalCrystal.fIter_succ', fIter_iStringHead_eq_some hlam i π, Option.bind_some, hf]
  rw [mem_demazureSet_iff]
  rcases dir_zero_fIter_of_e_eq_none hlam (iStringHead hlam i π).2 with hsame | ⟨hpos, hrefl⟩
  · rwa [hsame _ (by omega) η hfIter_η]
  · rw [hrefl _ (by omega) η hfIter_η]
    by_cases hdesc : cs.IsLeftDescent u i
    · exact hπ₀_u.simple_mul_of_isLeftDescent i hdesc
    · have hzero : P.coroot' i (u • lam) = 0 :=
        le_antisymm hu_cor (coroot'_smul_nonneg_of_not_isLeftDescent hlam hdesc)
      have hmem : u⁻¹ * (cs.simple i * u) ∈ cs.parabolic J := by
        rw [inv_mul_mem_parabolic_wallIndices_iff hlam, simple_mul_smul_eq_reflection,
          P.reflection_apply, hzero, zero_smul, sub_zero]
      refine (isMinimalCosetRep_simple_mul_of_coroot'_ne_zero (π₀.dir 0).2
        hpos.ne').bruhatLE_of_bruhatLE_mul cs hmem ?_
      rw [mul_inv_cancel_left]
      exact hπ₀_u.simple_mul_of_not_isLeftDescent i hdesc

/-- When `⟨w λ, αᵢ^∨⟩ ≤ 0`, `demazureSet lam w` is closed under iterated crystal lowering
`fᵢ^k`. -/
theorem mem_demazureSet_of_fIter_eq_some_of_coroot'_nonpos (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : P.coroot' i (w • lam) ≤ 0) {k : ℕ}
    {π η : TauCeti.LSPath P b lam} (hπ : π ∈ demazureSet lam w)
    (hf : (normalCrystal hlam).fIter i k π = some η) :
    η ∈ demazureSet lam w := by
  induction k generalizing π with
  | zero => rw [NormalCrystal.fIter_zero, Option.some.injEq] at hf; exact hf ▸ hπ
  | succ k ih =>
    rw [NormalCrystal.fIter_succ, Option.bind_eq_some_iff] at hf
    obtain ⟨ρ, hρ, hk⟩ := hf
    exact ih (mem_demazureSet_of_f_eq_some_of_coroot'_nonpos hlam hw hπ hρ) hk

private theorem coroot'_dir_zero_nonneg_of_e_eq_none (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {π₀ : TauCeti.LSPath P b lam} (h0 : (normalCrystal hlam).e i π₀ = none) :
    0 ≤ P.coroot' i ((π₀.dir 0).1 • lam) := by
  have hε0 : (normalCrystal hlam).ε i π₀ = 0 := (normalCrystal hlam).ε_eq_zero_iff.mpr h0
  have hmin0 : 0 ≤ (toRatPLPath π₀).minHeight (ratCorootForm P i) := by
    have h1 := natCast_crystalEps hlam i π₀
    rw [← normalCrystal_ε, hε0, Nat.cast_zero] at h1; linarith
  have hle := π₀.minHeight_le_duration_mul_dir_zero (ratWeightMap P) (ratCorootForm P i)
  rw [← toRatPLPath_def, ratCorootForm_apply_ratWeightMap P] at hle
  have hd0 : (0 : ℚ) < π₀.duration 0 := π₀.duration_pos 0
  exact_mod_cast nonneg_of_mul_nonneg_right (hmin0.trans hle) hd0

private theorem not_isLeftDescent_of_isMinimalCosetRep_of_coroot'_nonneg [P.flip.IsReduced]
    (hlam : lam ∈ P.dominantChamber b) {u : P.weylGroup}
    (hu : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) u) {i : b.support}
    (hcor : 0 ≤ P.coroot' i (u • lam)) :
    ¬ (weylCoxeterSystem P b).IsLeftDescent u i := by
  set cs := weylCoxeterSystem P b
  intro hd
  have hzero : P.coroot' i (u • lam) = 0 :=
    le_antisymm (coroot'_smul_nonpos_of_isLeftDescent hlam hd) hcor
  have heq : cs.simple i * u = u :=
    eq_of_isMinimalCosetRep_of_smul_eq hlam (hu.simple_mul_of_isLeftDescent cs hd) hu
      (by rw [simple_mul_smul_eq_reflection, P.reflection_apply, hzero, zero_smul, sub_zero])
  have hlen := cs.isLeftDescent_iff.mp hd
  rw [heq] at hlen; omega

/-- **Demazure string recursion**: when `⟨w λ, αᵢ^∨⟩ ≥ 0`, `demazureSet lam (sᵢ * w)` is the
set of paths obtained from `demazureSet lam w` by iterated crystal lowering `fᵢ^k`. -/
theorem demazureSet_simple_mul_of_coroot'_nonneg (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : 0 ≤ P.coroot' i (w • lam)) :
    demazureSet lam ((weylCoxeterSystem P b).simple i * w) =
      {η | ∃ π ∈ demazureSet lam w, ∃ k : ℕ, (normalCrystal hlam).fIter i k π = some η} := by
  have := P.flip_isReduced
  set cs := weylCoxeterSystem P b
  set J := P.wallIndices b lam
  set u := cs.minimalCosetRep J w
  have hu_smul : u • lam = w • lam :=
    (inv_mul_mem_parabolic_wallIndices_iff hlam).mp (cs.inv_mul_minimalCosetRep_mem J w)
  have hsw_smul : (cs.simple i * w) • lam = (cs.simple i * u) • lam := by
    rw [simple_mul_smul_eq_reflection, simple_mul_smul_eq_reflection, hu_smul]
  have hsw_nonpos : P.coroot' i ((cs.simple i * w) • lam) ≤ 0 := by
    rw [coroot'_simple_mul_smul_eq_neg]; linarith
  ext η
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hη
    set π₀ := (iStringHead hlam i η).1
    have hπ₀_sw : π₀ ∈ demazureSet lam (cs.simple i * w) :=
      mem_demazureSet_of_eIter_eq_some hlam hη (eIter_eq_some_iStringHead hlam i η)
    rw [demazureSet_eq_of_smul_eq hlam hsw_smul, mem_demazureSet_iff_bruhatLE] at hπ₀_sw
    have hnot_desc : ¬ cs.IsLeftDescent (π₀.dir 0).1 i :=
      not_isLeftDescent_of_isMinimalCosetRep_of_coroot'_nonneg hlam (π₀.dir 0).2
        (coroot'_dir_zero_nonneg_of_e_eq_none hlam (iStringHead hlam i η).2)
    have hπ₀_u : cs.BruhatLE (π₀.dir 0).1 u := by
      have h1 := hπ₀_sw.bruhatLE_simple_mul hnot_desc
      rwa [cs.simple_mul_simple_cancel_left] at h1
    exact ⟨π₀, mem_demazureSet_iff.mpr hπ₀_u, (normalCrystal hlam).ε i η,
      fIter_iStringHead_eq_some hlam i η⟩
  · rintro ⟨π, hπ, k, hk⟩
    have hu_desc : ¬ cs.IsLeftDescent u i :=
      not_isLeftDescent_of_isMinimalCosetRep_of_coroot'_nonneg hlam
        (cs.isMinimalCosetRep_minimalCosetRep J w) (hu_smul ▸ hw)
    have hu_lt : cs.length u < cs.length (cs.simple i * u) := by
      have := cs.not_isLeftDescent_iff.mp hu_desc; omega
    have hπ_sw : π ∈ demazureSet lam (cs.simple i * w) := by
      rw [demazureSet_eq_of_smul_eq hlam hsw_smul, mem_demazureSet_iff_bruhatLE]
      exact (mem_demazureSet_iff.mp hπ).trans (cs.bruhatStep_simple_mul i hu_lt).bruhatLE
    exact mem_demazureSet_of_fIter_eq_some_of_coroot'_nonpos hlam hsw_nonpos hπ_sw hk

end DemazureString

/-! ### 3. Demazure and combinatorial Weyl character formulas -/

section DemazureCharacterFormula

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

private theorem iStringHead_of_fIter_eq_some (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π₀ η : TauCeti.LSPath P b lam} (h0 : (normalCrystal hlam).e i π₀ = none) {k : ℕ}
    (hk : (normalCrystal hlam).fIter i k π₀ = some η) :
    iStringHead hlam i η = ⟨π₀, h0⟩ ∧ (normalCrystal hlam).ε i η = k := by
  have hε0 : (normalCrystal hlam).ε i π₀ = 0 := (normalCrystal hlam).ε_eq_zero_iff.mpr h0
  have hεk : (normalCrystal hlam).ε i η = k := by
    have := (normalCrystal hlam).ε_of_fIter_eq_some hk; omega
  have he : (normalCrystal hlam).eIter i ((normalCrystal hlam).ε i η) η = some π₀ :=
    hεk ▸ (normalCrystal hlam).fIter_eq_some_iff.mp hk
  have hget := eIter_eq_some_iStringHead hlam i η
  rw [he, Option.some.injEq] at hget
  exact ⟨Subtype.ext hget.symm, hεk⟩

private noncomputable def iStringEquiv (hlam : lam ∈ P.dominantChamber b) (i : b.support) :
    TauCeti.LSPath P b lam ≃
      Σ π₀ : {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none},
        Fin ((normalCrystal hlam).φ i π₀.1 + 1) where
  toFun π :=
    ⟨iStringHead hlam i π, ⟨(normalCrystal hlam).ε i π, by
      have hf := fIter_iStringHead_eq_some hlam i π
      have hs : ((normalCrystal hlam).fIter i ((normalCrystal hlam).ε i π)
          (iStringHead hlam i π).1).isSome := by rw [hf]; rfl
      have hk := (normalCrystal hlam).isSome_fIter_iff.mp hs; omega⟩⟩
  invFun p :=
    ((normalCrystal hlam).fIter i p.2.1 p.1.1).get
      ((normalCrystal hlam).isSome_fIter_iff.mpr (Nat.le_of_lt_succ p.2.2))
  left_inv π := Option.get_of_eq_some _ (fIter_iStringHead_eq_some hlam i π)
  right_inv := fun ⟨π₀, ⟨k, hk⟩⟩ => by
    dsimp only
    have hf : (normalCrystal hlam).fIter i k π₀.1 =
        some (((normalCrystal hlam).fIter i k π₀.1).get
          ((normalCrystal hlam).isSome_fIter_iff.mpr (Nat.le_of_lt_succ hk))) :=
      (Option.some_get _).symm
    obtain ⟨hhead, hε⟩ := iStringHead_of_fIter_eq_some hlam π₀.2 hf
    exact Sigma.ext hhead ((Fin.heq_ext_iff (by dsimp only; rw [hhead])).mpr hε)

private theorem fIter_eq_some_iStringEquiv_symm (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (π₀ : {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none})
    (k : Fin ((normalCrystal hlam).φ i π₀.1 + 1)) :
    (normalCrystal hlam).fIter i k.1 π₀.1 =
      some ((iStringEquiv hlam i).symm ⟨π₀, k⟩) :=
  (Option.some_get _).symm

private theorem demazureOperator_single_iStringHead (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (π₀ : {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none}) :
    P.demazureOperator i (single (wt hlam π₀.1) 1) =
      ∑ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        single (wt hlam ((iStringEquiv hlam i).symm ⟨π₀, k⟩)) 1 := by
  have hε0 : (normalCrystal hlam).ε i π₀.1 = 0 := (normalCrystal hlam).ε_eq_zero_iff.mpr π₀.2
  have hcor : P.coroot' i (wt hlam π₀.1) = (normalCrystal hlam).φ i π₀.1 := by
    have hsub := (normalCrystal hlam).φ_sub_ε i π₀.1
    simp only [normalCrystal_wt, hε0, Nat.cast_zero, sub_zero] at hsub
    exact hsub.symm
  rw [P.demazureOperator_single_of_coroot'_eq_natCast i hcor, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwt := (normalCrystal hlam).wt_of_fIter_eq_some
    (fIter_eq_some_iStringEquiv_symm hlam i π₀ k)
  simp only [normalCrystal_wt] at hwt; rw [hwt]

private theorem demazureCharacter_eq_sum_iString (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (w : P.weylGroup)
    [Fintype {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none}]
    [DecidablePred (· ∈ demazureSet (P := P) (b := b) lam w)] :
    demazureCharacter hlam w =
      ∑ π₀ : {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none},
        ∑ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
          if (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam w then
            single (wt hlam ((iStringEquiv hlam i).symm ⟨π₀, k⟩)) 1
          else 0 := by
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (TauCeti.LSPath P b lam)
  rw [demazureCharacter_eq_sum_filter hlam w, Finset.sum_filter,
    ← (iStringEquiv hlam i).symm.sum_comp, Fintype.sum_sigma]

private theorem sum_fiber_demazureSet_eq (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (w : P.weylGroup) (π₀ : {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none})
    [DecidablePred (· ∈ demazureSet (P := P) (b := b) lam w)] :
    (∑ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
      if (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam w then
        single (wt hlam ((iStringEquiv hlam i).symm ⟨π₀, k⟩)) (1 : ℤ)
      else 0) =
    if π₀.1 ∉ demazureSet lam w then 0
    else if ∀ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam w then
      ∑ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        single (wt hlam ((iStringEquiv hlam i).symm ⟨π₀, k⟩)) (1 : ℤ)
    else single (wt hlam π₀.1) 1 := by
  set S : Set (TauCeti.LSPath P b lam) :=
    {η | ∃ k, (normalCrystal hlam).fIter i k π₀.1 = some η}
  have hmem_S (k : Fin ((normalCrystal hlam).φ i π₀.1 + 1)) :
      (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ S :=
    ⟨k.1, fIter_eq_some_iStringEquiv_symm hlam i π₀ k⟩
  have hzero_eq : (iStringEquiv hlam i).symm ⟨π₀, 0⟩ = π₀.1 := by
    have hf := fIter_eq_some_iStringEquiv_symm hlam i π₀ 0
    rw [Fin.val_zero, NormalCrystal.fIter_zero, Option.some.injEq] at hf; exact hf.symm
  by_cases hπ₀ : π₀.1 ∈ demazureSet lam w
  · rw [ite_eq_right (not_not.mpr hπ₀)]
    by_cases hall : ∀ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam w
    · rw [ite_eq_left hall]
      exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left (hall k)
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨k_out, hk_out⟩ := hall
      have hnot_empty : S ∩ demazureSet lam w ≠ ∅ := by
        intro hemp
        have hm : π₀.1 ∈ S ∩ demazureSet lam w := ⟨⟨0, NormalCrystal.fIter_zero _ _⟩, hπ₀⟩
        rwa [hemp] at hm
      have hnot_full : S ∩ demazureSet lam w ≠ S := fun hfull ↦
        hk_out (hfull.symm ▸ hmem_S k_out).2
      have hsingle : S ∩ demazureSet lam w = {π₀.1} :=
        ((demazureSet_string_dichotomy hlam w π₀.2).resolve_left hnot_empty).resolve_right hnot_full
      rw [Fintype.sum_eq_single (0 : Fin ((normalCrystal hlam).φ i π₀.1 + 1))]
      · rw [hzero_eq, ite_eq_left hπ₀]
      · refine fun k hk0 ↦ ite_eq_right fun hkm ↦ hk0 ?_
        have hmem_inter : (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ S ∩ demazureSet lam w :=
          ⟨hmem_S k, hkm⟩
        rw [hsingle, Set.mem_singleton_iff, ← hzero_eq] at hmem_inter
        exact eq_of_heq (Sigma.mk.inj ((iStringEquiv hlam i).symm.injective hmem_inter)).2
  · rw [ite_eq_left hπ₀]
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hkm ↦ hπ₀ ?_
    exact mem_demazureSet_of_eIter_eq_some hlam hkm
      ((normalCrystal hlam).fIter_eq_some_iff.mp (fIter_eq_some_iStringEquiv_symm hlam i π₀ k))

/-- **One-step Demazure operator formula (nonnegative pairing)**: if `0 ≤ ⟨w λ, αᵢ^∨⟩`, then
`Dᵢ(ch B_w(λ)) = ch B_{sᵢ w}(λ)`. -/
theorem demazureOperator_demazureCharacter_of_coroot'_nonneg (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : 0 ≤ P.coroot' i (w • lam)) :
    P.demazureOperator i (demazureCharacter hlam w) =
      demazureCharacter hlam ((weylCoxeterSystem P b).simple i * w) := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none}
  set cs := weylCoxeterSystem P b
  rw [demazureCharacter_eq_sum_iString hlam i w,
    demazureCharacter_eq_sum_iString hlam i (cs.simple i * w), map_sum]
  refine Finset.sum_congr rfl fun π₀ _ ↦ ?_
  have hrec := demazureSet_simple_mul_of_coroot'_nonneg hlam hw
  have hfull_eq := (demazureOperator_single_iStringHead hlam i π₀).symm
  rw [sum_fiber_demazureSet_eq hlam i w π₀]
  by_cases hπ₀ : π₀.1 ∈ demazureSet lam w
  · rw [ite_eq_right (not_not.mpr hπ₀)]
    have hall_sw : ∀ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam (cs.simple i * w) := fun k ↦ by
      rw [hrec]; exact ⟨π₀.1, hπ₀, k.1, fIter_eq_some_iStringEquiv_symm hlam i π₀ k⟩
    have hrhs : (∑ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        if (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam (cs.simple i * w) then
          single (wt hlam ((iStringEquiv hlam i).symm ⟨π₀, k⟩)) (1 : ℤ)
        else 0) = P.demazureOperator i (single (wt hlam π₀.1) 1) := by
      rw [← hfull_eq]; exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left (hall_sw k)
    rw [hrhs]
    split_ifs with hall
    · rw [hfull_eq, P.demazureOperator_demazureOperator]
    · rfl
  · rw [ite_eq_left hπ₀, map_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hkm ↦ hπ₀ ?_
    have hπ₀_sw : π₀.1 ∈ demazureSet lam (cs.simple i * w) :=
      mem_demazureSet_of_eIter_eq_some hlam hkm
        ((normalCrystal hlam).fIter_eq_some_iff.mp (fIter_eq_some_iStringEquiv_symm hlam i π₀ k))
    rw [hrec] at hπ₀_sw
    obtain ⟨π, hπ, m, hm⟩ := hπ₀_sw
    have he := (normalCrystal hlam).fIter_eq_some_iff.mp hm
    have hε0 : (normalCrystal hlam).ε i π₀.1 = 0 := (normalCrystal hlam).ε_eq_zero_iff.mpr π₀.2
    have hm0 : m = 0 := by have := (normalCrystal hlam).ε_of_eIter_eq_some he; omega
    rw [hm0, NormalCrystal.eIter_zero, Option.some.injEq] at he
    exact he ▸ hπ

/-- **One-step Demazure operator formula (nonpositive pairing)**: if `⟨w λ, αᵢ^∨⟩ ≤ 0`, then
`Dᵢ(ch B_w(λ)) = ch B_w(λ)`. -/
theorem demazureOperator_demazureCharacter_of_coroot'_nonpos (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : P.coroot' i (w • lam) ≤ 0) :
    P.demazureOperator i (demazureCharacter hlam w) = demazureCharacter hlam w := by
  classical
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite {π₀ : TauCeti.LSPath P b lam // (normalCrystal hlam).e i π₀ = none}
  rw [demazureCharacter_eq_sum_iString hlam i w, map_sum]
  refine Finset.sum_congr rfl fun π₀ _ ↦ ?_
  have hfull_eq := (demazureOperator_single_iStringHead hlam i π₀).symm
  rw [sum_fiber_demazureSet_eq hlam i w π₀]
  by_cases hπ₀ : π₀.1 ∈ demazureSet lam w
  · have hall : ∀ k : Fin ((normalCrystal hlam).φ i π₀.1 + 1),
        (iStringEquiv hlam i).symm ⟨π₀, k⟩ ∈ demazureSet lam w := fun k ↦
      mem_demazureSet_of_fIter_eq_some_of_coroot'_nonpos hlam hw hπ₀
        (fIter_eq_some_iStringEquiv_symm hlam i π₀ k)
    rw [ite_eq_right (not_not.mpr hπ₀), ite_eq_left hall, hfull_eq,
      P.demazureOperator_demazureOperator]
  · rw [ite_eq_left hπ₀, map_zero]

/-- **Demazure's character formula for Lakshmibai–Seshadri paths (word product form)**: for a
dominant weight `λ` and any reduced word `ω : List b.support` in `weylCoxeterSystem P b`,
`ch B_{wordProd ω}(λ) = D_{i₁} ⋯ D_{iᵣ}(e^λ)`. -/
theorem demazureCharacter_wordProd_eq_prod_demazureOperator
    (hlam : lam ∈ P.dominantChamber b) {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) :
    demazureCharacter hlam ((weylCoxeterSystem P b).wordProd ω) =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) := by
  set cs := weylCoxeterSystem P b
  induction ω with
  | nil =>
    rw [cs.wordProd_nil, demazureCharacter_one, List.map_nil, List.prod_nil, one_apply_eq_self]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by
      have hlen1 := hω.eq
      have hlen_le := cs.length_wordProd_le ω
      obtain h1 | h1 := cs.length_simple_mul (cs.wordProd ω) i <;>
        rw [cs.wordProd_cons, List.length_cons] at hlen1 <;>
        exact le_antisymm hlen_le (by omega)
    have hnot_desc : ¬ cs.IsLeftDescent (cs.wordProd ω) i := fun hd ↦ by
      have hlen1 := hω.eq
      have hlen2 := hω'.eq
      have hlen3 := cs.isLeftDescent_iff.mp hd
      rw [cs.wordProd_cons, List.length_cons] at hlen1; omega
    have hnonneg : 0 ≤ P.coroot' i (cs.wordProd ω • lam) :=
      coroot'_smul_nonneg_of_not_isLeftDescent hlam hnot_desc
    rw [cs.wordProd_cons, ← demazureOperator_demazureCharacter_of_coroot'_nonneg hlam hnonneg,
      ih hω', List.map_cons, List.prod_cons, mul_apply_eq_comp]

/-- **Demazure's character formula for Lakshmibai–Seshadri paths**: for a dominant weight `λ`,
every `w : P.weylGroup`, and every reduced word `ω : List b.support` spelling `w`,
`ch B_w(λ) = D_{i₁} ⋯ D_{iᵣ}(e^λ)`. -/
theorem demazureCharacter_eq_prod_demazureOperator (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {ω : List b.support} (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hprod : (weylCoxeterSystem P b).wordProd ω = w) :
    demazureCharacter hlam w =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) :=
  hprod ▸ demazureCharacter_wordProd_eq_prod_demazureOperator hlam hω

/-- **Combinatorial Weyl character formula for Lakshmibai–Seshadri paths (dot-alternatization
form)**: for any finite reduced integral root pairing with base `b` and dominant weight `λ`,
multiplying `PaperLib.LSPath.formalCharacter hlam` by the Weyl denominator `weylDenominator P b`
yields `RootPairing.dotAlternatization P b (single lam 1)`, with no root-spanning or `Invertible 2`
assumption. -/
theorem weylDenominator_mul_formalCharacter_eq_dotAlternatization
    [Fintype P.weylGroup] (hlam : lam ∈ P.dominantChamber b) :
    weylDenominator P b * formalCharacter hlam = dotAlternatization P b (single lam 1) := by
  obtain ⟨ω, hω, hdesc⟩ := P.exists_isReduced_forall_isLeftDescent b
  have huniv := demazureSet_eq_univ_of_forall_isLeftDescent (lam := lam) hdesc
  rw [← demazureCharacter_eq_formalCharacter_of_demazureSet_eq_univ hlam huniv,
    demazureCharacter_wordProd_eq_prod_demazureOperator hlam hω,
    P.weylDenominator_mul_prod_map_demazureOperator b hω hdesc]

/-- **Combinatorial Weyl character formula for Lakshmibai–Seshadri paths**: for any finite reduced
integral root pairing with base `b` and dominant weight `λ`,
`(∏_{α ∈ Φ⁺} (1 - e^{-α})) · ch B(λ) = ∑_{w ∈ W} (-1)^{ℓ(w)} e^{w · λ}`,
where `w · λ = w • λ - ∑_{β ∈ Φ⁺, w⁻¹ β ∈ -Φ⁺} β`. -/
theorem weylDenominator_mul_formalCharacter [Fintype P.weylGroup]
    (hlam : lam ∈ P.dominantChamber b) :
    weylDenominator P b * formalCharacter hlam =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        single (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 := by
  rw [weylDenominator_mul_formalCharacter_eq_dotAlternatization hlam, dotAlternatization_single]

end DemazureCharacterFormula

/-! ### 4. Domain-authentic rank-one Demazure witnesses -/

section WitnessA1

open TauCeti.DynkinType

/-- Positive non-vacuity witness on `A₁` at dominant weight `2 ω₁`: the straight path lies in
`demazureSet typeAOneTwoOmega 1`. -/
theorem straight_mem_demazureSet_typeAOne_one :
    (straight typeAOneTwoOmega : TauCeti.LSPath
      (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneTwoOmega) ∈
      demazureSet typeAOneTwoOmega 1 :=
  straight_mem_demazureSet 1

/-- Negative non-vacuity witness on `A₁` at dominant weight `2 ω₁`: the two-direction path
`typeAOneSimplePath = (s₀, 1; 0, 1/2, 1)` does not lie in `demazureSet typeAOneTwoOmega 1`. -/
theorem typeAOneSimplePath_notMem_demazureSet_one :
    typeAOneSimplePath ∉
      demazureSet (P := typeASimplyConnectedRootDatum 1) (b := typeASimplyConnectedBase 1)
        typeAOneTwoOmega 1 := by
  intro h
  rw [demazureSet_one, Set.mem_singleton_iff] at h
  have h1 := normalCrystal_e_typeAOneSimplePath
  rw [h, normalCrystal_e_straight_typeAOne] at h1
  cases h1

/-- Combined positive and negative non-vacuity witness for `PaperLib.LSPath.demazureSet` on the
simply connected `A₁` root datum at dominant weight `2 ω₁`. -/
theorem exists_mem_and_exists_notMem_demazureSet_typeAOne :
    (∃ π : TauCeti.LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
        typeAOneTwoOmega, π ∈ demazureSet typeAOneTwoOmega 1) ∧
    (∃ π : TauCeti.LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
        typeAOneTwoOmega, π ∉ demazureSet typeAOneTwoOmega 1) :=
  ⟨⟨straight typeAOneTwoOmega, straight_mem_demazureSet_typeAOne_one⟩,
    ⟨typeAOneSimplePath, typeAOneSimplePath_notMem_demazureSet_one⟩⟩

end WitnessA1

end PaperLib.LSPath

end
