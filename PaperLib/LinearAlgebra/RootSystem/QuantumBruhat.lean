module

public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.Weyl.RootWeight
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The Quantum Bruhat Graph of a Finite Weyl Group

This module introduces the quantum Bruhat graph $\mathrm{QBG}(W)$ of a finite reduced
crystallographic root pairing `P : RootPairing ι R M N` with base `b : P.Base`, together with
the positive-root representative `|α|`, the Bruhat/length/sign correspondence (`lem:ell`), the
symmetry of Cartan pairings in simply-laced types, the reflection length formula
$\ell(s_\gamma) = 2\mathrm{ht}(\gamma^\vee) - 1$, and the simply-laced quantum-edge
characterization $\ell(x s_\gamma) = \ell(x) - \ell(s_\gamma)$.

## Main declarations

* `TauCeti.posRootAbs`, `TauCeti.posRootAbs_def`, `TauCeti.posRootAbs_of_isPos`,
  `TauCeti.posRootAbs_of_isNeg`, `TauCeti.isPos_posRootAbs`, `TauCeti.ofIdx_posRootAbs`,
  `TauCeti.posRootAbs_posRootAbs`, `TauCeti.posRootAbs_reflectionPerm_self`,
  `TauCeti.height_posRootAbs`, `TauCeti.height_flip_posRootAbs`.
* `TauCeti.IsBruhatEdge`, `TauCeti.isBruhatEdge_iff`, `TauCeti.isBruhatEdge_iff_bruhatCovBy`,
  `TauCeti.IsQuantumEdge`, `TauCeti.isQuantumEdge_iff`, `TauCeti.not_isQuantumEdge_of_isBruhatEdge`,
  `TauCeti.QBGEdge`, `TauCeti.qbgEdge_iff`.
* `TauCeti.length_lt_length_mul_ofIdx_iff`, `TauCeti.length_mul_ofIdx_lt_length_iff`,
  `TauCeti.bruhatStep_mul_ofIdx_iff`, `TauCeti.bruhatStep_mul_ofIdx_left_iff`,
  `TauCeti.bruhatLE_mul_ofIdx_iff`, `TauCeti.bruhatLE_mul_ofIdx_left_iff`,
  `TauCeti.IsBruhatEdge.isPos_weylGroupToPerm`, `TauCeti.IsQuantumEdge.not_isPos_weylGroupToPerm`,
  `TauCeti.length_mul_ofIdx_ge_sub`.
* `TauCeti.pairingIn_comm_of_isSymm_cartanMatrix`,
  `TauCeti.pairingIn_comm_of_isSimplyLaced_cartanMatrix`,
  `TauCeti.pairingIn_comm_of_isSimplyLaced`,
  `TauCeti.pairingIn_mem_neg_one_zero_one_of_comm`,
  `TauCeti.pairingIn_mem_neg_one_zero_one_of_isSimplyLaced`,
  `TauCeti.height_flip_eq_height_of_comm`,
  `TauCeti.intCast_length_ofIdx_eq_two_mul_height_flip_sub_one`,
  `TauCeti.length_reflection_eq_two_mul_height_sub_one`,
  `TauCeti.isQuantumEdge_iff_length_add_eq`,
  `TauCeti.isQuantumEdge_iff_length_eq_sub`.
* Non-vacuity and non-tautology witnesses on `A₂`: `TauCeti.exists_isBruhatEdge_typeA_two`,
  `TauCeti.exists_isQuantumEdge_typeA_two`, `TauCeti.exists_not_qbgEdge_typeA_two`.
-/

public section

namespace TauCeti

universe u v w x

/-! ### Positive root representative `|α|` -/

section PosRootAbs

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [CharZero R] (b : P.Base)

/-- The positive root representative `|α|` of a root index `α` relative to a base `b`: `α` itself
when `α` is positive, and `-α = P.reflectionPerm α α` when `α` is negative. -/
noncomputable def posRootAbs (i : ι) : ι :=
  @ite ι (b.IsPos i) (Classical.propDecidable _) i (P.reflectionPerm i i)

theorem posRootAbs_def (i : ι) :
    posRootAbs P b i = @ite ι (b.IsPos i) (Classical.propDecidable _) i (P.reflectionPerm i i) := by
  rw [posRootAbs]

@[simp, grind =]
theorem posRootAbs_of_isPos {i : ι} (hi : b.IsPos i) : posRootAbs P b i = i := by
  rw [posRootAbs_def]
  simp [hi]

@[simp, grind =]
theorem posRootAbs_of_isNeg {i : ι} (hi : ¬ b.IsPos i) :
    posRootAbs P b i = P.reflectionPerm i i := by
  rw [posRootAbs_def]
  simp [hi]

@[simp]
theorem isPos_posRootAbs (i : ι) : b.IsPos (posRootAbs P b i) := by
  by_cases hi : b.IsPos i
  · rwa [posRootAbs_of_isPos P b hi]
  · rw [posRootAbs_of_isNeg P b hi]
    let _ := P.indexNeg
    rw [← RootPairing.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
    exact hi

theorem posRootAbs_posRootAbs (i : ι) :
    posRootAbs P b (posRootAbs P b i) = posRootAbs P b i :=
  posRootAbs_of_isPos P b (isPos_posRootAbs P b i)

@[simp]
theorem posRootAbs_reflectionPerm_self (i : ι) :
    posRootAbs P b (P.reflectionPerm i i) = posRootAbs P b i := by
  let _ := P.indexNeg
  by_cases hi : b.IsPos i
  · have hneg : ¬ b.IsPos (P.reflectionPerm i i) := by
      rw [← RootPairing.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
      exact hi
    rw [posRootAbs_of_isNeg P b hneg, posRootAbs_of_isPos P b hi]
    exact reflectionPerm_self_involutive P i
  · have hpos : b.IsPos (P.reflectionPerm i i) := by
      rw [← RootPairing.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
      exact hi
    rw [posRootAbs_of_isPos P b hpos, posRootAbs_of_isNeg P b hi]

omit [CharZero R] in
private lemma ofIdx_reflectionPerm_self_aux (i : ι) :
    RootPairing.weylGroup.ofIdx P (P.reflectionPerm i i) = RootPairing.weylGroup.ofIdx P i := by
  have hconj := RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj P
    (RootPairing.weylGroup.ofIdx P i) i
  rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroup.ofIdx_inv_eq,
    mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one] at hconj
  exact hconj

@[simp]
theorem ofIdx_posRootAbs (i : ι) :
    RootPairing.weylGroup.ofIdx P (posRootAbs P b i) = RootPairing.weylGroup.ofIdx P i := by
  by_cases hi : b.IsPos i
  · rw [posRootAbs_of_isPos P b hi]
  · rw [posRootAbs_of_isNeg P b hi, ofIdx_reflectionPerm_self_aux]

/-- Negating a root index negates its height relative to `b`. -/
@[simp]
theorem height_reflectionPerm_self (i : ι) :
    b.height (P.reflectionPerm i i) = -b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have hneg : P.root (P.reflectionPerm i i) = ∑ j ∈ b.support, (-f j) • P.root j := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hf,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (neg_zsmul (P.root j) (f j)).symm
  rw [b.height_eq_sum hneg, b.height_eq_sum hf, Finset.sum_neg_distrib]

/-- The height of `|α|` equals `|ht(α)|`. -/
@[simp]
theorem height_posRootAbs (i : ι) : b.height (posRootAbs P b i) = |b.height i| := by
  by_cases hi : b.IsPos i
  · rw [posRootAbs_of_isPos P b hi, abs_of_pos (b.isPos_iff.mp hi)]
  · have hneg : b.height i < 0 := height_neg_of_mem_negRoots P b ((mem_negRoots P b i).mpr hi)
    rw [posRootAbs_of_isNeg P b hi, height_reflectionPerm_self P b i, abs_of_neg hneg]

/-- The height of a positive root is at least `1`. -/
theorem one_le_height_of_isPos {i : ι} (hi : b.IsPos i) : 1 ≤ b.height i :=
  one_le_height_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi)

/-- The height of `|α|` is at least `1`. -/
theorem one_le_height_posRootAbs (i : ι) : 1 ≤ b.height (posRootAbs P b i) :=
  one_le_height_of_isPos P b (isPos_posRootAbs P b i)

/-- A root index is positive for `b` if and only if its negation is not positive. -/
theorem isPos_reflectionPerm_self_iff (i : ι) :
    b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i := by
  let _ := P.indexNeg
  rw [← RootPairing.indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]

omit [CharZero R] in
/-- The Weyl group action commutes with self-reflection (root negation). -/
theorem weylGroupToPerm_reflectionPerm_self (w : P.weylGroup) (i : ι) :
    P.weylGroupToPerm w (P.reflectionPerm i i) =
      P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i) := by
  let _ := P.indexNeg
  simpa only [← RootPairing.indexNeg_neg] using P.weylGroupToPerm_neg w i

/-- The coroot height of `|α|` equals `|ht(α^∨)|`. -/
@[simp]
theorem height_flip_posRootAbs [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    (i : ι) : b.flip.height (posRootAbs P b i) = |b.flip.height i| := by
  have := P.flip_isReduced
  have hflip : b.flip.IsPos i ↔ b.IsPos i := RootPairing.Base.isPos_flip_iff P b i
  by_cases hi : b.IsPos i
  · rw [posRootAbs_of_isPos P b hi, abs_of_pos (b.flip.isPos_iff.mp (hflip.mpr hi))]
  · have hneg : b.flip.height i < 0 :=
      height_neg_of_mem_negRoots P.flip b.flip ((mem_negRoots P.flip b.flip i).mpr (mt hflip.mp hi))
    rw [posRootAbs_of_isNeg P b hi, ← P.flip_reflectionPerm,
      height_reflectionPerm_self P.flip b.flip i, abs_of_neg hneg]

/-- Every positive root has coroot height at least `1`. -/
theorem one_le_height_flip_of_isPos [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    {i : ι} (hi : b.IsPos i) : 1 ≤ b.flip.height i := by
  have := P.flip_isReduced
  exact one_le_height_of_mem_posRoots P.flip b.flip
    ((mem_posRoots P.flip b.flip i).mpr ((RootPairing.Base.isPos_flip_iff P b i).mpr hi))

/-- Every positive root representative `|α|` has coroot height at least `1`. -/
theorem one_le_height_flip_posRootAbs [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    (i : ι) : 1 ≤ b.flip.height (posRootAbs P b i) :=
  one_le_height_flip_of_isPos P b (isPos_posRootAbs P b i)

end PosRootAbs

/-! ### Quantum Bruhat graph edges and the Bruhat–length–sign correspondence -/

section QuantumBruhatGraph

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- A Bruhat edge `x → x s_α` in the quantum Bruhat graph $\mathrm{QBG}(W)$: `α` is a positive
root and $\ell(x s_\alpha) = \ell(x) + 1$. -/
def IsBruhatEdge (x : P.weylGroup) (α : ι) : Prop :=
  b.IsPos α ∧
    (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) =
      (weylCoxeterSystem P b).length x + 1

theorem isBruhatEdge_def (x : P.weylGroup) (α : ι) :
    IsBruhatEdge P b x α ↔
      b.IsPos α ∧
        (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) =
          (weylCoxeterSystem P b).length x + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isBruhatEdge_iff (x : P.weylGroup) (α : ι) :
    IsBruhatEdge P b x α ↔
      b.IsPos α ∧
        (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) =
          (weylCoxeterSystem P b).length x + 1 :=
  Iff.rfl

/-- A quantum edge `x → x s_α` in the quantum Bruhat graph $\mathrm{QBG}(W)$: `α` is a positive
root and $\ell(x s_\alpha) = \ell(x) - 2\mathrm{ht}(\alpha^\vee) + 1$. -/
def IsQuantumEdge (x : P.weylGroup) (α : ι) : Prop :=
  b.IsPos α ∧
    ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) : ℤ) =
      ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.flip.height α + 1

theorem isQuantumEdge_def (x : P.weylGroup) (α : ι) :
    IsQuantumEdge P b x α ↔
      b.IsPos α ∧
        ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) : ℤ) =
          ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.flip.height α + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isQuantumEdge_iff (x : P.weylGroup) (α : ι) :
    IsQuantumEdge P b x α ↔
      b.IsPos α ∧
        ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) : ℤ) =
          ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.flip.height α + 1 :=
  Iff.rfl

/-- A directed edge `x → x s_α` in the quantum Bruhat graph $\mathrm{QBG}(W)$ is either a Bruhat
edge or a quantum edge. -/
def QBGEdge (x : P.weylGroup) (α : ι) : Prop :=
  IsBruhatEdge P b x α ∨ IsQuantumEdge P b x α

theorem qbgEdge_def (x : P.weylGroup) (α : ι) :
    QBGEdge P b x α ↔ IsBruhatEdge P b x α ∨ IsQuantumEdge P b x α :=
  Iff.rfl

@[simp, grind =]
theorem qbgEdge_iff (x : P.weylGroup) (α : ι) :
    QBGEdge P b x α ↔ IsBruhatEdge P b x α ∨ IsQuantumEdge P b x α :=
  Iff.rfl

section EdgeProjections

variable {P b}

theorem IsBruhatEdge.isPos {x : P.weylGroup} {α : ι} (h : IsBruhatEdge P b x α) : b.IsPos α :=
  h.1

theorem IsBruhatEdge.length_eq {x : P.weylGroup} {α : ι} (h : IsBruhatEdge P b x α) :
    (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) =
      (weylCoxeterSystem P b).length x + 1 :=
  h.2

theorem IsBruhatEdge.ne {x : P.weylGroup} {α : ι} (h : IsBruhatEdge P b x α) :
    x ≠ x * RootPairing.weylGroup.ofIdx P α := by
  intro heq
  have hlen := h.length_eq
  rw [← heq] at hlen
  omega

theorem IsQuantumEdge.isPos {x : P.weylGroup} {α : ι} (h : IsQuantumEdge P b x α) : b.IsPos α :=
  h.1

theorem IsQuantumEdge.length_eq {x : P.weylGroup} {α : ι} (h : IsQuantumEdge P b x α) :
    ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) : ℤ) =
      ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.flip.height α + 1 :=
  h.2

theorem IsQuantumEdge.length_lt {x : P.weylGroup} {α : ι} (h : IsQuantumEdge P b x α) :
    (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) <
      (weylCoxeterSystem P b).length x := by
  have hht := one_le_height_flip_of_isPos P b h.1
  have hlen := h.2
  omega

theorem QBGEdge.isPos {x : P.weylGroup} {α : ι} (h : QBGEdge P b x α) : b.IsPos α :=
  h.elim IsBruhatEdge.isPos IsQuantumEdge.isPos

end EdgeProjections

/-- Bruhat edges and quantum edges are disjoint, since `b.flip.height α ≥ 1` for positive `α`. -/
theorem not_isQuantumEdge_of_isBruhatEdge {x : P.weylGroup} {α : ι}
    (h : IsBruhatEdge P b x α) : ¬ IsQuantumEdge P b x α := by
  intro hq
  have hht := one_le_height_flip_of_isPos P b h.1
  have hb := h.length_eq
  have hql := hq.length_eq
  omega

/-- A Bruhat edge in $\mathrm{QBG}(W)$ is equivalently a positive root `α` such that `x s_α`
covers `x` in the strong Bruhat order. -/
theorem isBruhatEdge_iff_bruhatCovBy (x : P.weylGroup) (α : ι) :
    IsBruhatEdge P b x α ↔
      b.IsPos α ∧
        (weylCoxeterSystem P b).BruhatCovBy x (x * RootPairing.weylGroup.ofIdx P α) := by
  rw [isBruhatEdge_iff, CoxeterSystem.bruhatCovBy_iff_bruhatStep]
  refine and_congr_right fun _ ↦ ⟨fun hlen ↦ ?_, fun h ↦ h.2.symm⟩
  refine ⟨(weylCoxeterSystem P b).bruhatStep_iff.mpr
    ⟨x * RootPairing.weylGroup.ofIdx P α * x⁻¹,
      (P.weylCoxeterSystem_isReflection_ofIdx b α).conj x, by group, by omega⟩, hlen.symm⟩

/-- Right multiplication by a reflection `s_γ` satisfies the Coxeter triangle inequality
`ℓ(w) - ℓ(s_γ) ≤ ℓ(w s_γ)` (written additively in `ℕ` without clamping). -/
theorem length_le_length_mul_ofIdx_add (w : P.weylGroup) (γ : ι) :
    (weylCoxeterSystem P b).length w ≤
      (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P γ) +
        (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) := by
  simpa only [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one] using
    (weylCoxeterSystem P b).length_mul_le (w * RootPairing.weylGroup.ofIdx P γ)
      (RootPairing.weylGroup.ofIdx P γ)

/-- Integer form of the Coxeter lower bound: `ℓ(w) - ℓ(s_γ) ≤ ℓ(w s_γ)`. -/
theorem length_mul_ofIdx_ge_sub (w : P.weylGroup) (γ : ι) :
    ((weylCoxeterSystem P b).length w : ℤ) -
        ((weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) : ℤ) ≤
      ((weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P γ) : ℤ) := by
  have h := length_le_length_mul_ofIdx_add P b w γ
  omega

/-- **Length–sign correspondence (ascent half):** for any Weyl group element `w` and any root `α`
(positive or negative), `ℓ(w) < ℓ(w s_α)` if and only if `w α` and `α` have the same sign. -/
theorem length_lt_length_mul_ofIdx_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).length w <
        (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P α) ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) := by
  by_cases hα : b.IsPos α
  · rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      lt_ncard_inversions_mul_ofIdx_iff P b w hα, mem_inversions]
    simp [hα]
  · have hneg_pos : b.IsPos (P.reflectionPerm α α) :=
      (isPos_reflectionPerm_self_iff P b α).mpr hα
    rw [← ofIdx_reflectionPerm_self_aux P α, length_weylCoxeterSystem_eq,
      length_weylCoxeterSystem_eq, lt_ncard_inversions_mul_ofIdx_iff P b w hneg_pos,
      mem_inversions, weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff]
    simp [hα]

/-- **Length–sign correspondence (descent half):** for any Weyl group element `w` and any root `α`
(positive or negative), `ℓ(w s_α) < ℓ(w)` if and only if `w α` and `α` have opposite signs. -/
theorem length_mul_ofIdx_lt_length_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P α) <
        (weylCoxeterSystem P b).length w ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) := by
  by_cases hα : b.IsPos α
  · rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      ncard_inversions_mul_ofIdx_lt_iff P b w hα, mem_inversions]
    simp [hα]
  · have hneg_pos : b.IsPos (P.reflectionPerm α α) :=
      (isPos_reflectionPerm_self_iff P b α).mpr hα
    rw [← ofIdx_reflectionPerm_self_aux P α, length_weylCoxeterSystem_eq,
      length_weylCoxeterSystem_eq, ncard_inversions_mul_ofIdx_lt_iff P b w hneg_pos,
      mem_inversions, weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff]
    simp [hα]

/-- **Bruhat–sign correspondence (ascent step):** `w → w s_α` is a Bruhat step if and only if
`w α` and `α` have the same sign. -/
theorem bruhatStep_mul_ofIdx_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).BruhatStep w (w * RootPairing.weylGroup.ofIdx P α) ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) := by
  rw [← length_lt_length_mul_ofIdx_iff P b w α]
  refine ⟨CoxeterSystem.BruhatStep.length_lt, fun hlt ↦
    (weylCoxeterSystem P b).bruhatStep_iff.mpr
      ⟨w * RootPairing.weylGroup.ofIdx P α * w⁻¹,
        (P.weylCoxeterSystem_isReflection_ofIdx b α).conj w, by group, hlt⟩⟩

/-- **Bruhat–sign correspondence (descent step):** `w s_α → w` is a Bruhat step if and only if
`w α` and `α` have opposite signs. -/
theorem bruhatStep_mul_ofIdx_left_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).BruhatStep (w * RootPairing.weylGroup.ofIdx P α) w ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) := by
  rw [← length_mul_ofIdx_lt_length_iff P b w α]
  refine ⟨CoxeterSystem.BruhatStep.length_lt, fun hlt ↦
    (weylCoxeterSystem P b).bruhatStep_iff.mpr
      ⟨w * RootPairing.weylGroup.ofIdx P α * w⁻¹,
        (P.weylCoxeterSystem_isReflection_ofIdx b α).conj w, by
          rw [mul_assoc, mul_assoc, inv_mul_cancel_left, RootPairing.weylGroup.ofIdx_mul_self,
            mul_one], hlt⟩⟩

/-- **Bruhat order–sign correspondence (ascent):** `w ≤ w s_α` in Bruhat order if and only if
`w α` and `α` have the same sign. -/
theorem bruhatLE_mul_ofIdx_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).BruhatLE w (w * RootPairing.weylGroup.ofIdx P α) ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ b.IsPos α) := by
  rw [← bruhatStep_mul_ofIdx_iff P b w α]
  refine ⟨fun hle ↦ ?_, CoxeterSystem.BruhatStep.bruhatLE⟩
  have hne : w ≠ w * RootPairing.weylGroup.ofIdx P α := fun heq ↦
    RootPairing.weylGroup.ofIdx_ne_one P α
      (mul_left_cancel (a := w) (by rw [mul_one]; exact heq.symm))
  have hlt := hle.length_lt_of_ne hne
  exact (bruhatStep_mul_ofIdx_iff P b w α).mpr ((length_lt_length_mul_ofIdx_iff P b w α).mp hlt)

/-- **Bruhat order–sign correspondence (descent):** `w s_α ≤ w` in Bruhat order if and only if
`w α` and `α` have opposite signs. -/
theorem bruhatLE_mul_ofIdx_left_iff (w : P.weylGroup) (α : ι) :
    (weylCoxeterSystem P b).BruhatLE (w * RootPairing.weylGroup.ofIdx P α) w ↔
      (b.IsPos (P.weylGroupToPerm w α) ↔ ¬ b.IsPos α) := by
  rw [← bruhatStep_mul_ofIdx_left_iff P b w α]
  refine ⟨fun hle ↦ ?_, CoxeterSystem.BruhatStep.bruhatLE⟩
  have hne : w * RootPairing.weylGroup.ofIdx P α ≠ w := fun heq ↦
    RootPairing.weylGroup.ofIdx_ne_one P α
      (mul_left_cancel (a := w) (by rw [mul_one]; exact heq))
  have hlt := hle.length_lt_of_ne hne
  exact (bruhatStep_mul_ofIdx_left_iff P b w α).mpr
    ((length_mul_ofIdx_lt_length_iff P b w α).mp hlt)

/-- Along a Bruhat edge `x → x s_α` (with `α` positive), the image `x α` is positive. -/
theorem IsBruhatEdge.isPos_weylGroupToPerm {x : P.weylGroup} {α : ι}
    (h : IsBruhatEdge P b x α) : b.IsPos (P.weylGroupToPerm x α) :=
  ((length_lt_length_mul_ofIdx_iff P b x α).mp (by have := h.length_eq; omega)).mpr h.isPos

/-- Along a quantum edge `x → x s_α` (with `α` positive), the image `x α` is negative. -/
theorem IsQuantumEdge.not_isPos_weylGroupToPerm {x : P.weylGroup} {α : ι}
    (h : IsQuantumEdge P b x α) : ¬ b.IsPos (P.weylGroupToPerm x α) :=
  fun hpos ↦ ((length_mul_ofIdx_lt_length_iff P b x α).mp h.length_lt).mp hpos h.isPos

/-- Along a Bruhat edge labeled by `|α|`, `x α` has the same sign as `α`. -/
theorem IsBruhatEdge.isPos_weylGroupToPerm_iff {x : P.weylGroup} {α : ι}
    (h : IsBruhatEdge P b x (posRootAbs P b α)) :
    b.IsPos (P.weylGroupToPerm x α) ↔ b.IsPos α := by
  have hlt : (weylCoxeterSystem P b).length x <
      (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) := by
    have := h.length_eq
    rw [ofIdx_posRootAbs] at this
    omega
  exact (length_lt_length_mul_ofIdx_iff P b x α).mp hlt

/-- Along a quantum edge labeled by `|α|`, `x α` has the opposite sign to `α`. -/
theorem IsQuantumEdge.isPos_weylGroupToPerm_iff_not {x : P.weylGroup} {α : ι}
    (h : IsQuantumEdge P b x (posRootAbs P b α)) :
    b.IsPos (P.weylGroupToPerm x α) ↔ ¬ b.IsPos α := by
  have hlt : (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) <
      (weylCoxeterSystem P b).length x := by
    simpa only [ofIdx_posRootAbs] using h.length_lt
  exact (length_mul_ofIdx_lt_length_iff P b x α).mp hlt

/-- For a simple root `α ∈ b.support`, right multiplication by `s_α` is a Bruhat edge if and only
if `x α` is positive. -/
theorem isBruhatEdge_of_mem_support_iff (x : P.weylGroup) {α : ι} (hα : α ∈ b.support) :
    IsBruhatEdge P b x α ↔ b.IsPos (P.weylGroupToPerm x α) := by
  refine ⟨IsBruhatEdge.isPos_weylGroupToPerm P b, fun hpos ↦ ⟨b.isPos_of_mem_support hα, ?_⟩⟩
  have hstep := ncard_inversions_mul_ofIdx P x b hα
  have hlt : (weylCoxeterSystem P b).length x <
      (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) :=
    (length_lt_length_mul_ofIdx_iff P b x α).mpr
      ⟨fun _ ↦ b.isPos_of_mem_support hα, fun _ ↦ hpos⟩
  rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq] at hlt ⊢
  omega

/-- For a simple root `α ∈ b.support`, right multiplication by `s_α` is a quantum edge if and only
if `x α` is negative. -/
theorem isQuantumEdge_of_mem_support_iff (x : P.weylGroup) {α : ι} (hα : α ∈ b.support) :
    IsQuantumEdge P b x α ↔ ¬ b.IsPos (P.weylGroupToPerm x α) := by
  refine ⟨IsQuantumEdge.not_isPos_weylGroupToPerm P b, fun hneg ↦ ⟨b.isPos_of_mem_support hα, ?_⟩⟩
  have hht : b.flip.height α = 1 :=
    b.flip.height_one_of_mem_support (by simpa [RootPairing.Base.flip_support] using hα)
  have hstep := ncard_inversions_mul_ofIdx P x b hα
  have hlt : (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P α) <
      (weylCoxeterSystem P b).length x :=
    (length_mul_ofIdx_lt_length_iff P b x α).mpr
      ⟨fun h ↦ absurd h hneg, fun h ↦ absurd (b.isPos_of_mem_support hα) h⟩
  rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq] at hlt ⊢
  omega

end QuantumBruhatGraph

/-! ### Simply-laced symmetry and reflection length formula -/

section SimplyLaced

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

omit [Finite ι] in
/-- A simply-laced Cartan matrix of a crystallographic root pairing is symmetric. -/
theorem isSymm_cartanMatrix_of_isSimplyLaced_cartanMatrix (b : P.Base)
    (hsl : b.cartanMatrix.IsSimplyLaced) : b.cartanMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · rfl
  · have hzero : b.cartanMatrix j i = 0 ↔ b.cartanMatrix i j = 0 :=
      b.cartanMatrix_apply_eq_zero_iff_symm
    rcases hsl hji with h | h <;> rcases hsl hji.symm with h' | h' <;> omega

private lemma pairingIn_comm_simple_left [P.IsReduced] (b : P.Base)
    (hsym : b.cartanMatrix.IsSymm) (β : ι) :
    ∀ k ∈ b.support, P.pairingIn ℤ k β = P.pairingIn ℤ β k := by
  refine b.induction_reflect β (p := fun β ↦ ∀ k ∈ b.support, P.pairingIn ℤ k β = P.pairingIn ℤ β k)
    (fun i hi k hk ↦ ?_) (fun i hi k hk ↦ ?_) (fun i m hi hm k hk ↦ ?_)
  · rw [P.pairingIn_reflectionPerm_self_right, P.pairingIn_reflectionPerm_self_left, hi k hk]
  · have h := congrFun₂ hsym ⟨i, hi⟩ ⟨k, hk⟩
    simpa only [Matrix.transpose_apply, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def] using h
  · rw [P.pairingIn_reflectionPerm ℤ m k i, P.pairingIn_reflectionPerm_left_eq_sub ℤ,
      P.pairingIn_reflectionPerm_left_eq_sub ℤ, hi k hk, hi m hm]
    have hkm : P.pairingIn ℤ k m = P.pairingIn ℤ m k := by
      have h := congrFun₂ hsym ⟨m, hm⟩ ⟨k, hk⟩
      simpa only [Matrix.transpose_apply, RootPairing.Base.cartanMatrix,
        RootPairing.Base.cartanMatrixIn_def] using h
    rw [hkm]
    ring

/-- **Symmetry of the Cartan pairing from a symmetric Cartan matrix:** if `b.cartanMatrix` is
symmetric, then `P.pairingIn ℤ i j = P.pairingIn ℤ j i` for all root indices `i, j`. -/
theorem pairingIn_comm_of_isSymm_cartanMatrix [P.IsReduced] (b : P.Base)
    (hsym : b.cartanMatrix.IsSymm) (i j : ι) :
    P.pairingIn ℤ i j = P.pairingIn ℤ j i := by
  revert j
  refine b.induction_reflect i (p := fun i ↦ ∀ j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (fun k hk j ↦ ?_) (fun k hk j ↦ pairingIn_comm_simple_left P b hsym j k hk)
    (fun k m hk _ j ↦ ?_)
  · rw [P.pairingIn_reflectionPerm_self_left, P.pairingIn_reflectionPerm_self_right, hk j]
  · calc
      P.pairingIn ℤ (P.reflectionPerm m k) j
          = P.pairingIn ℤ k (P.reflectionPerm m j) :=
            (P.pairingIn_reflectionPerm ℤ m k j).symm
      _ = P.pairingIn ℤ (P.reflectionPerm m j) k := hk (P.reflectionPerm m j)
      _ = P.pairingIn ℤ j (P.reflectionPerm m k) :=
            (P.pairingIn_reflectionPerm ℤ m j k).symm

/-- If the Cartan matrix of `b` is simply laced, the integer Cartan pairing is symmetric. -/
theorem pairingIn_comm_of_isSimplyLaced_cartanMatrix [P.IsReduced] (b : P.Base)
    (hsl : b.cartanMatrix.IsSimplyLaced) (i j : ι) :
    P.pairingIn ℤ i j = P.pairingIn ℤ j i :=
  pairingIn_comm_of_isSymm_cartanMatrix P b
    (isSymm_cartanMatrix_of_isSimplyLaced_cartanMatrix P b hsl) i j

/-- **Symmetry of the Cartan pairing in irreducible simply-laced type:** if the classified Dynkin
type of `(P, b)` is simply laced (`A`, `D`, or `E`), then `P.pairingIn ℤ i j = P.pairingIn ℤ j i`
for all roots `i, j`. -/
theorem pairingIn_comm_of_isSimplyLaced [P.IsRootSystem] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (hsl : (classifiedDynkinType b).IsSimplyLaced) (i j : ι) :
    P.pairingIn ℤ i j = P.pairingIn ℤ j i :=
  pairingIn_comm_of_isSimplyLaced_cartanMatrix P b
    (((hasCartanType_classifiedDynkinType b).isSimplyLaced_iff_of_valid
      (valid_classifiedDynkinType b)).mpr hsl) i j

/-- When the integer Cartan pairing is symmetric, any two non-proportional roots pair to
`-1`, `0`, or `1`. -/
theorem pairingIn_mem_neg_one_zero_one_of_comm [P.IsReduced]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {i j : ι}
    (hne : P.root i ≠ P.root j) (hneg : P.root i ≠ -P.root j) :
    P.pairingIn ℤ i j ∈ ({-1, 0, 1} : Set ℤ) := by
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i j hne hneg
  have heq := hcomm i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- In irreducible simply-laced type, any two non-proportional roots pair to `-1`, `0`, or `1`. -/
theorem pairingIn_mem_neg_one_zero_one_of_isSimplyLaced [P.IsRootSystem]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) (hsl : (classifiedDynkinType b).IsSimplyLaced)
    {i j : ι} (hne : P.root i ≠ P.root j) (hneg : P.root i ≠ -P.root j) :
    P.pairingIn ℤ i j ∈ ({-1, 0, 1} : Set ℤ) :=
  pairingIn_mem_neg_one_zero_one_of_comm P (pairingIn_comm_of_isSimplyLaced P b hsl) hne hneg

/-- When the integer Cartan pairing is symmetric, root height and coroot height coincide for every
root index `i`. -/
theorem height_flip_eq_height_of_comm [P.IsReduced] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (i : ι) :
    b.flip.height i = b.height i := by
  refine b.induction_reflect i (p := fun i ↦ b.flip.height i = b.height i)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k m hk hm ↦ ?_)
  · rw [← P.flip_reflectionPerm, height_reflectionPerm_self P.flip b.flip k,
      P.flip_reflectionPerm, height_reflectionPerm_self P b k, hk]
  · rw [b.height_one_of_mem_support hk,
      b.flip.height_one_of_mem_support (by simpa [RootPairing.Base.flip_support] using hk)]
  · have hfp : P.flip.pairingIn ℤ k m = P.pairingIn ℤ m k :=
      FaithfulSMul.algebraMap_injective ℤ R (by
        rw [P.flip.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ]
        rfl)
    rw [b.height_reflectionPerm m k, ← P.flip_reflectionPerm, b.flip.height_reflectionPerm m k,
      hk, b.height_one_of_mem_support hm,
      b.flip.height_one_of_mem_support (by simpa [RootPairing.Base.flip_support] using hm),
      mul_one, mul_one, hfp, hcomm m k]

private lemma sum_posRootsFinset_pairingIn_eq_two_mul_height_flip
    [P.IsReduced] (b : P.Base) (γ : ι) :
    ∑ α ∈ posRootsFinset P b, P.pairingIn ℤ α γ = 2 * b.flip.height γ := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  have h1 := coroot'_twoWeylVector_eq_two_mul_height_flip P b γ
  rw [twoWeylVector_def, map_sum] at h1
  simp only [RootPairing.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ] at h1
  simpa only [map_sum, map_mul, map_ofNat, eq_intCast] using h1

/-- **Reflection length formula (integer form):** for a finite reduced crystallographic root pairing
with symmetric integer Cartan pairing and any positive root `γ`,
`(ℓ(s_γ) : ℤ) = 2 * ht(γ^∨) - 1`. -/
theorem intCast_length_ofIdx_eq_two_mul_height_flip_sub_one [P.IsReduced]
    (b : P.Base) (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {γ : ι} (hγ : b.IsPos γ) :
    ((weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) : ℤ) =
      2 * b.flip.height γ - 1 := by
  classical
  set sγ := RootPairing.weylGroup.ofIdx P γ
  set I := inversionsFinset P b sγ
  set J := posRootsFinset P b \ I
  have hI_sub : I ⊆ posRootsFinset P b := fun α hα ↦ by
    rw [mem_inversionsFinset, mem_inversions] at hα
    exact (mem_posRootsFinset P b α).mpr ((mem_posRoots P b α).mpr hα.1)
  have hγ_mem_I : γ ∈ I := by
    rw [mem_inversionsFinset, mem_inversions, RootPairing.weylGroupToPerm_ofIdx_apply]
    exact ⟨hγ, (isPos_reflectionPerm_self_iff P b γ).not.mpr (not_not.mpr hγ)⟩
  have hpart : ∑ α ∈ posRootsFinset P b, P.pairingIn ℤ α γ =
      (∑ α ∈ I, P.pairingIn ℤ α γ) + ∑ α ∈ J, P.pairingIn ℤ α γ := by
    rw [← Finset.sum_sdiff hI_sub, add_comm]
  have hmemJ : ∀ α, α ∈ J ↔ b.IsPos α ∧ b.IsPos (P.reflectionPerm γ α) := fun α ↦ by
    dsimp only [J, I, sγ]
    simp only [Finset.mem_sdiff, mem_posRootsFinset, mem_inversionsFinset, mem_posRoots,
      mem_inversions, RootPairing.weylGroupToPerm_ofIdx_apply, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
  have hsumJ : ∑ α ∈ J, P.pairingIn ℤ α γ = 0 := by
    have hbij : ∑ α ∈ J, P.pairingIn ℤ (P.reflectionPerm γ α) γ =
        ∑ α ∈ J, P.pairingIn ℤ α γ := by
      refine Finset.sum_nbij (P.reflectionPerm γ) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro α hα
        rw [hmemJ] at hα ⊢
        exact ⟨hα.2, by simpa using hα.1⟩
      · intro α₁ _ α₂ _ h
        exact (P.reflectionPerm γ).injective h
      · intro α hα
        rw [Finset.mem_coe, hmemJ] at hα
        refine ⟨P.reflectionPerm γ α, ?_, by simp⟩
        rw [Finset.mem_coe, hmemJ]
        exact ⟨hα.2, by simpa using hα.1⟩
    have hneg : ∑ α ∈ J, P.pairingIn ℤ (P.reflectionPerm γ α) γ =
        -∑ α ∈ J, P.pairingIn ℤ α γ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← P.pairingIn_reflectionPerm ℤ γ α γ, P.pairingIn_reflectionPerm_self_right]
    have hself : ∑ α ∈ J, P.pairingIn ℤ α γ = -∑ α ∈ J, P.pairingIn ℤ α γ := hbij.symm.trans hneg
    omega
  have hsumI : ∑ α ∈ I, P.pairingIn ℤ α γ = (I.card : ℤ) + 1 := by
    rw [← Finset.add_sum_erase _ _ hγ_mem_I, P.pairingIn_same]
    have hones : ∀ α ∈ I.erase γ, P.pairingIn ℤ α γ = 1 := by
      intro α hα
      obtain ⟨hαne, hαI⟩ := Finset.mem_erase.mp hα
      dsimp only [I, sγ] at hαI
      rw [mem_inversionsFinset, mem_inversions, RootPairing.weylGroupToPerm_ofIdx_apply] at hαI
      have hne_root : P.root α ≠ P.root γ := fun h ↦ hαne (P.root.injective h)
      have hneg_root : P.root α ≠ -P.root γ := by
        intro h
        have hpos_neg : b.IsPos (P.reflectionPerm γ γ) := by
          have : α = P.reflectionPerm γ γ := P.root.injective (by
            rw [h, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
          exact this ▸ hαI.1
        exact (isPos_reflectionPerm_self_iff P b γ).mp hpos_neg hγ
      have hmem := pairingIn_mem_neg_one_zero_one_of_comm P hcomm hne_root hneg_root
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h
      · exfalso
        have hadd : P.root (P.reflectionPerm γ α) = P.root α + P.root γ := by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, h]
          module
        exact hαI.2 (hαI.1.add hγ hadd)
      · exfalso
        have hfix : P.reflectionPerm γ α = α := P.root.injective (by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, h, zero_smul,
            sub_zero])
        exact hαI.2 (hfix.symm ▸ hαI.1)
      · exact h
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hγ_mem_I]
    have hcard_pos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨γ, hγ_mem_I⟩
    omega
  have htot := sum_posRootsFinset_pairingIn_eq_two_mul_height_flip P b γ
  rw [hpart, hsumI, hsumJ, add_zero] at htot
  have hlen : (weylCoxeterSystem P b).length sγ = I.card := by
    rw [length_weylCoxeterSystem_eq, card_inversionsFinset]
  omega

/-- **Reflection length formula (natural-number form):** for a finite reduced crystallographic root
pairing with symmetric integer Cartan pairing and any positive root `γ`,
`ℓ(s_γ) = 2 * ht(γ^∨).toNat - 1`. -/
theorem length_reflection_eq_two_mul_height_sub_one_of_comm [P.IsReduced]
    (b : P.Base) (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {γ : ι} (hγ : b.IsPos γ) :
    (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) =
      2 * (b.flip.height γ).toNat - 1 := by
  have h1 := intCast_length_ofIdx_eq_two_mul_height_flip_sub_one P b hcomm hγ
  have h2 := one_le_height_flip_of_isPos P b hγ
  omega

/-- **Reflection length formula in irreducible simply-laced type:** for any positive root `γ`,
`ℓ(s_γ) = 2 * ht(γ^∨).toNat - 1`. -/
theorem length_reflection_eq_two_mul_height_sub_one [P.IsRootSystem]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) (hsl : (classifiedDynkinType b).IsSimplyLaced)
    {γ : ι} (hγ : b.IsPos γ) :
    (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) =
      2 * (b.flip.height γ).toNat - 1 :=
  length_reflection_eq_two_mul_height_sub_one_of_comm P b
    (pairingIn_comm_of_isSimplyLaced P b hsl) hγ

/-- **Simply-laced quantum-edge characterization (additive `ℕ` form):** when `P.pairingIn ℤ` is
symmetric and `γ` is positive, `x → x s_γ` is a quantum edge if and only if
`ℓ(x s_γ) + ℓ(s_γ) = ℓ(x)`. -/
theorem isQuantumEdge_iff_length_add_eq [P.IsReduced] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (x : P.weylGroup) {γ : ι}
    (hγ : b.IsPos γ) :
    IsQuantumEdge P b x γ ↔
      (weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P γ) +
        (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) =
      (weylCoxeterSystem P b).length x := by
  rw [isQuantumEdge_iff]
  have hlen := intCast_length_ofIdx_eq_two_mul_height_flip_sub_one P b hcomm hγ
  simp only [hγ, true_and]
  omega

/-- **Simply-laced quantum-edge characterization (integer form):** when `P.pairingIn ℤ` is
symmetric and `γ` is positive, `x → x s_γ` is a quantum edge if and only if
`(ℓ(x s_γ) : ℤ) = ℓ(x) - ℓ(s_γ)`. -/
theorem isQuantumEdge_iff_length_eq_sub [P.IsReduced] (b : P.Base)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (x : P.weylGroup) {γ : ι}
    (hγ : b.IsPos γ) :
    IsQuantumEdge P b x γ ↔
      ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P γ) : ℤ) =
        ((weylCoxeterSystem P b).length x : ℤ) -
          ((weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) : ℤ) := by
  rw [isQuantumEdge_iff_length_add_eq P b hcomm x hγ]
  omega

/-- **Simply-laced length lower bound for any root `γ`:**
`(ℓ(x) : ℤ) - 2 * ht(|γ|) + 1 ≤ ℓ(x s_γ)`. -/
theorem intCast_length_sub_two_mul_height_add_one_le_mul_ofIdx
    [P.IsReduced] (b : P.Base) (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (x : P.weylGroup) (γ : ι) :
    ((weylCoxeterSystem P b).length x : ℤ) - 2 * b.height (posRootAbs P b γ) + 1 ≤
      ((weylCoxeterSystem P b).length (x * RootPairing.weylGroup.ofIdx P γ) : ℤ) := by
  have hge := length_mul_ofIdx_ge_sub P b x (posRootAbs P b γ)
  rw [intCast_length_ofIdx_eq_two_mul_height_flip_sub_one P b hcomm (isPos_posRootAbs P b γ),
    height_flip_eq_height_of_comm P b hcomm, ofIdx_posRootAbs] at hge
  omega

end SimplyLaced

/-! ### Non-vacuity and non-tautology witnesses on `A₂` -/

section Witnesses

private lemma mem_support_simpleIndex_typeA_two (ht : (DynkinType.A 2).Valid)
    (k : Fin (DynkinType.A 2).rank) :
    (DynkinType.A 2).simpleIndex ht k ∈ ((DynkinType.A 2).simplyConnectedBase ht).support :=
  (DynkinType.mem_support_simplyConnectedBase (DynkinType.A 2) ht).mpr
    (by rw [DynkinType.simpleIndex_val]; exact k.isLt)

/-- Non-vacuity witness for `IsBruhatEdge`: in type `A₂`, `1 → s₀` is a Bruhat edge. -/
theorem exists_isBruhatEdge_typeA_two :
    let ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (DynkinType.A 2).simplyConnectedRootDatum ht
    let b := (DynkinType.A 2).simplyConnectedBase ht
    have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
    ∃ (x : P.weylGroup) (α : Fin (DynkinType.A 2).numRoots), IsBruhatEdge P b x α := by
  dsimp only
  have ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
  let α₀ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  have hα₀ := mem_support_simpleIndex_typeA_two ht ⟨0, by decide⟩
  refine ⟨1, α₀, (isBruhatEdge_of_mem_support_iff _ _ 1 hα₀).mpr ?_⟩
  simpa only [map_one, Equiv.Perm.coe_one, id_eq] using
    ((DynkinType.A 2).simplyConnectedBase ht).isPos_of_mem_support hα₀

/-- Non-vacuity witness for `IsQuantumEdge`: in type `A₂`, `s₀ → 1` is a quantum edge. -/
theorem exists_isQuantumEdge_typeA_two :
    let ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (DynkinType.A 2).simplyConnectedRootDatum ht
    let b := (DynkinType.A 2).simplyConnectedBase ht
    have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
    ∃ (x : P.weylGroup) (α : Fin (DynkinType.A 2).numRoots), IsQuantumEdge P b x α := by
  dsimp only
  have ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
  let α₀ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  have hα₀ := mem_support_simpleIndex_typeA_two ht ⟨0, by decide⟩
  refine ⟨RootPairing.weylGroup.ofIdx _ α₀, α₀,
    (isQuantumEdge_of_mem_support_iff _ _ _ hα₀).mpr ?_⟩
  rw [RootPairing.weylGroupToPerm_ofIdx_apply, isPos_reflectionPerm_self_iff, not_not]
  exact ((DynkinType.A 2).simplyConnectedBase ht).isPos_of_mem_support hα₀

/-- Non-tautology witness for `QBGEdge`: in type `A₂`, `1 → s_{α₀ + α₁}` is neither a Bruhat edge
nor a quantum edge, since `ℓ(s_{α₀ + α₁}) = 3`. -/
theorem exists_not_qbgEdge_typeA_two :
    let ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
    let P := (DynkinType.A 2).simplyConnectedRootDatum ht
    let b := (DynkinType.A 2).simplyConnectedBase ht
    have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
    ∃ (x : P.weylGroup) (α : Fin (DynkinType.A 2).numRoots),
      b.IsPos α ∧ ¬ QBGEdge P b x α := by
  dsimp only
  have ht := DynkinType.valid_A.mpr (by decide : 1 ≤ 2)
  set P := (DynkinType.A 2).simplyConnectedRootDatum ht
  set b := (DynkinType.A 2).simplyConnectedBase ht
  have := (DynkinType.A 2).isReduced_simplyConnectedRootDatum ht
  let α₀ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  let α₁ := (DynkinType.A 2).simpleIndex ht ⟨1, by decide⟩
  have hα₀ := mem_support_simpleIndex_typeA_two ht ⟨0, by decide⟩
  have hα₁ := mem_support_simpleIndex_typeA_two ht ⟨1, by decide⟩
  have hpair : P.pairingIn ℤ α₁ α₀ = -1 := by
    have h1 : P.pairingIn ℤ α₁ α₀ = P.pairing α₁ α₀ := by
      simpa using P.algebraMap_pairingIn ℤ α₁ α₀
    rw [h1, (DynkinType.A 2).pairing_simpleIndex ht ⟨1, by decide⟩ ⟨0, by decide⟩,
      DynkinType.cartanMatrix_A]
    simp [CartanMatrix.A]
  let γ := P.reflectionPerm α₀ α₁
  have hht : b.height γ = 2 := by
    rw [b.height_reflectionPerm α₀ α₁, b.height_one_of_mem_support hα₁,
      b.height_one_of_mem_support hα₀, hpair]
    norm_num
  have hγ : b.IsPos γ := b.isPos_iff.mpr (by omega)
  have hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i := fun i j ↦ by
    have h1 : P.pairingIn ℤ i j = P.pairing i j := by simpa using P.algebraMap_pairingIn ℤ i j
    have h2 : P.pairingIn ℤ j i = P.pairing j i := by simpa using P.algebraMap_pairingIn ℤ j i
    rw [h1, h2]
    exact (DynkinType.A 2).pairing_simplyConnectedRootDatum_comm ht
      (DynkinType.isSimplyLaced_A 2) i j
  have hlen : (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P γ) = 3 := by
    have h1 := intCast_length_ofIdx_eq_two_mul_height_flip_sub_one P b hcomm hγ
    rw [height_flip_eq_height_of_comm P b hcomm, hht] at h1
    omega
  refine ⟨1, γ, hγ, ?_⟩
  rw [qbgEdge_iff, isBruhatEdge_iff, isQuantumEdge_iff, one_mul, (weylCoxeterSystem P b).length_one,
    hlen, height_flip_eq_height_of_comm P b hcomm, hht]
  omega

end Witnesses

end TauCeti
