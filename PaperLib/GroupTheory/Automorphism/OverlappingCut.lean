module

public import PaperLib.GroupTheory.Automorphism.RoseNorm

import PaperLib.GroupTheory.Automorphism.WhiteheadAlgebra
import PaperLib.GroupTheory.Automorphism.WhiteheadCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group

/-!
# Weighted Rose-Norm Additivity, Submodularity, and Overlapping Whitehead Cut Reduction

This module combines Hoare's cut-capacity formula (`FreeGroup.cyclicNorm_whiteheadAut_mk_eq`),
turn-cut Boolean submodularity (`FreeGroup.turnCutCap_inter_add_compl_le`), and complement and
geometricity properties of Whitehead cut automorphisms
(`FreeGroup.roseNorm_trans_whiteheadAut_compl`,
`FreeGroup.IsWhiteheadCut.isGeometric_of_roseNorm_ne`) to establish weighted rose-norm identities
and the overlapping cut reduction principle on `MulAut (FreeGroup (Fin g))` (`g : ℕ`):

1. **Cyclic-to-rose norm transfer and disjoint additivity**: two-term `FreeGroup.cyclicNorm`
   bounds and identities lift to `FreeGroup.roseNorm` under pre-composition with any
   $\Phi \in \mathrm{Aut}(F_g)$ (`FreeGroup.roseNorm_add_le_of_cyclicNorm_add_le`,
   `FreeGroup.roseNorm_add_eq_of_cyclicNorm_add_eq`), yielding disjoint Whitehead `roseNorm`
   additivity (`FreeGroup.roseNorm_disjoint_whiteheadAut_add_eq`).
2. **Opposite-letter exchange closure and conservation**: for disjoint Whitehead cuts $(A, a)$ and
   $(B, b)$ with $\bar{a} \in B$ and $\bar{b} \in A$, $(B, \bar{a})$ and $(A, \bar{b})$ remain
   Whitehead cuts (and geometric when the ambient cuts are geometric) and conserve cyclic and rose
   norm sums (`FreeGroup.IsWhiteheadCut.bar_of_disjoint`,
   `FreeGroup.IsGeometricWhiteheadCut.bar_of_disjoint`, `FreeGroup.cyclicNorm_change_letter_add_eq`,
   `FreeGroup.roseNorm_change_letter_add_eq`).
3. **Submodular bounds and overlapping Whitehead cut reduction**: intersection and union-complement
   Whitehead cuts satisfy submodular cyclic and rose norm inequalities
   (`FreeGroup.cyclicNorm_submodular_le`, `FreeGroup.roseNorm_submodular_le`), implying
   `FreeGroup.exists_overlapping_whitehead_cut_lt`, with nontrivial genus-$3$ witnesses.

## Main declarations

- `FreeGroup.roseNorm_add_le_of_cyclicNorm_add_le`,
  `FreeGroup.roseNorm_add_eq_of_cyclicNorm_add_eq`,
  `FreeGroup.roseNorm_disjoint_whiteheadAut_add_eq`
- `FreeGroup.IsWhiteheadCut.bar_of_disjoint`,
  `FreeGroup.IsGeometricWhiteheadCut.bar_of_disjoint`,
  `FreeGroup.cyclicNorm_change_letter_add_eq`,
  `FreeGroup.roseNorm_change_letter_add_eq`
- `FreeGroup.cyclicNorm_submodular_le`, `FreeGroup.roseNorm_submodular_le`,
  `FreeGroup.exists_overlapping_whitehead_cut_lt`
- `FreeGroup.roseNorm_disjoint_whiteheadAut_witness_fin_three`,
  `FreeGroup.roseNorm_change_letter_witness_fin_three`,
  `FreeGroup.overlapping_cut_submodular_witness_fin_three`
-/

@[expose] public section

namespace FreeGroup

/-! ### Cyclic-to-Rose Norm Transfer and Disjoint Whitehead Additivity -/

section CyclicToRoseNormTransfer

private lemma exists_isCyclicallyReduced_cyclicNorm_aut {α : Type*} (x : FreeGroup α) :
    ∃ w : List (α × Bool), IsCyclicallyReduced w ∧
      ∀ Ψ : MulAut (FreeGroup α), (Ψ x).cyclicNorm = (Ψ (mk w)).cyclicNorm := by
  obtain ⟨w, z, hw, _, hzx⟩ := exists_isCyclicallyReduced_conj x
  have hconj_x : x = z⁻¹ * mk w * z := by rw [← hzx]; group
  refine ⟨w, hw, fun Ψ ↦ ?_⟩
  rw [hconj_x, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  simpa using cyclicNorm_conj (Ψ z)⁻¹ (Ψ (mk w))

/-- Pointwise two-term `FreeGroup.cyclicNorm` inequalities between four automorphisms of
`FreeGroup (Fin g)` lift to `FreeGroup.roseNorm` after pre-composing with any
$\Phi \in \mathrm{Aut}(F_g)$. -/
theorem roseNorm_add_le_of_cyclicNorm_add_le {g : ℕ}
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ Φ : MulAut (FreeGroup (Fin g)))
    (hle : ∀ x : FreeGroup (Fin g),
      (Ψ₁ x).cyclicNorm + (Ψ₂ x).cyclicNorm ≤ (Ψ₃ x).cyclicNorm + (Ψ₄ x).cyclicNorm) :
    roseNorm (Φ.trans Ψ₁) + roseNorm (Φ.trans Ψ₂) ≤
      roseNorm (Φ.trans Ψ₃) + roseNorm (Φ.trans Ψ₄) := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin g))) ↦ hle (Φ (of i))
  have h2 := Finset.sum_le_sum fun p (_ : p ∈ rosePairs g) ↦ hle (Φ (of p.1 * of p.2))
  simp only [Finset.sum_add_distrib] at h1 h2
  have hw1 := Nat.mul_le_mul_left (roseWeight g) h1
  rw [Nat.mul_add, Nat.mul_add] at hw1
  rw [roseNorm_def, roseNorm_def, roseNorm_def, roseNorm_def]
  simp only [MulEquiv.trans_apply]; omega

/-- Pointwise two-term `FreeGroup.cyclicNorm` identities between four automorphisms of
`FreeGroup (Fin g)` lift to `FreeGroup.roseNorm` after pre-composing with any
$\Phi \in \mathrm{Aut}(F_g)$. -/
theorem roseNorm_add_eq_of_cyclicNorm_add_eq {g : ℕ}
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ Φ : MulAut (FreeGroup (Fin g)))
    (heq : ∀ x : FreeGroup (Fin g),
      (Ψ₁ x).cyclicNorm + (Ψ₂ x).cyclicNorm = (Ψ₃ x).cyclicNorm + (Ψ₄ x).cyclicNorm) :
    roseNorm (Φ.trans Ψ₁) + roseNorm (Φ.trans Ψ₂) =
      roseNorm (Φ.trans Ψ₃) + roseNorm (Φ.trans Ψ₄) :=
  le_antisymm
    (roseNorm_add_le_of_cyclicNorm_add_le Ψ₁ Ψ₂ Ψ₃ Ψ₄ Φ fun x ↦ (heq x).le)
    (roseNorm_add_le_of_cyclicNorm_add_le Ψ₃ Ψ₄ Ψ₁ Ψ₂ Φ fun x ↦ (heq x).symm.le)

/-- **Disjoint `roseNorm` additivity**: if $(A, a)$ and $(B, b)$ are disjoint Whitehead cuts in
rank $g$ satisfying $\bar{a} \notin B$, then for every $\Phi \in \mathrm{Aut}(F_g)$,
$\|W(B, b) \circ W(A, a) \circ \Phi\|_{\mathrm{rose}} + \|\Phi\|_{\mathrm{rose}} =
\|W(A, a) \circ \Phi\|_{\mathrm{rose}} + \|W(B, b) \circ \Phi\|_{\mathrm{rose}}$. -/
theorem roseNorm_disjoint_whiteheadAut_add_eq {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm ((Φ.trans (whiteheadAut A a)).trans (whiteheadAut B b)) + roseNorm Φ =
      roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) :=
  roseNorm_add_eq_of_cyclicNorm_add_eq
    ((whiteheadAut A a).trans (whiteheadAut B b)) (MulEquiv.refl _)
    (whiteheadAut A a) (whiteheadAut B b) Φ
    (cyclicNorm_disjoint_whiteheadAut_add_eq ha hb hdisj haB)

end CyclicToRoseNormTransfer

/-! ### Opposite-Letter Exchange Closure and Conservation -/

section LetterExchangeConservation

namespace IsWhiteheadCut

/-- If $(A, a)$ is a Whitehead cut disjoint from $B$ and $\bar{a} \in B$, then $(B, \bar{a})$ is a
Whitehead cut. -/
theorem bar_of_disjoint {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a : Fin g × Bool} (ha : IsWhiteheadCut A a) (hdisj : Disjoint A B)
    (haB : SignedGen.bar a ∈ B) : IsWhiteheadCut B (SignedGen.bar a) := by
  obtain ⟨ha_in, _⟩ := (isWhiteheadCut_iff A a).mp ha
  rw [isWhiteheadCut_iff, SignedGen.bar_bar]
  exact ⟨haB, fun h ↦ Finset.disjoint_left.mp hdisj ha_in h⟩

end IsWhiteheadCut

namespace IsGeometricWhiteheadCut

/-- If $(B, b)$ is a geometric Whitehead cut disjoint from a Whitehead cut $(A, a)$ and
$\bar{a} \in B$, then $(B, \bar{a})$ is a geometric Whitehead cut. -/
theorem bar_of_disjoint {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (hb : IsGeometricWhiteheadCut B b) (ha : IsWhiteheadCut A a)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∈ B) :
    IsGeometricWhiteheadCut B (SignedGen.bar a) := by
  obtain ⟨_, hb_ge, hb_le⟩ := (isGeometricWhiteheadCut_iff B b).mp hb
  exact (isGeometricWhiteheadCut_iff B (SignedGen.bar a)).mpr
    ⟨ha.bar_of_disjoint hdisj haB, hb_ge, hb_le⟩

end IsGeometricWhiteheadCut

/-- **Opposite-letter exchange `cyclicNorm` conservation**: if $(A, a)$ and $(B, b)$ are disjoint
Whitehead cuts in rank $g$ with $\bar{a} \in B$ and $\bar{b} \in A$, then for every
$x \in \mathrm{FreeGroup}(\mathrm{Fin}\,g)$,
$\|W(B, \bar{a})(x)\|_{\mathrm{cyc}} + \|W(A, \bar{b})(x)\|_{\mathrm{cyc}} =
\|W(A, a)(x)\|_{\mathrm{cyc}} + \|W(B, b)(x)\|_{\mathrm{cyc}}$. -/
theorem cyclicNorm_change_letter_add_eq {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∈ B) (hbA : SignedGen.bar b ∈ A)
    (x : FreeGroup (Fin g)) :
    (whiteheadAut B (SignedGen.bar a) x).cyclicNorm +
        (whiteheadAut A (SignedGen.bar b) x).cyclicNorm =
      (whiteheadAut A a x).cyclicNorm + (whiteheadAut B b x).cyclicNorm := by
  obtain ⟨w, hw, hnorm⟩ := exists_isCyclicallyReduced_cyclicNorm_aut x
  rw [hnorm (whiteheadAut B (SignedGen.bar a)), hnorm (whiteheadAut A (SignedGen.bar b)),
    hnorm (whiteheadAut A a), hnorm (whiteheadAut B b)]
  have h1 := cyclicNorm_whiteheadAut_mk_eq ha hw
  have h2 := cyclicNorm_whiteheadAut_mk_eq hb hw
  have h3 := cyclicNorm_whiteheadAut_mk_eq (hb.bar_of_disjoint hdisj.symm hbA) hw
  have h4 := cyclicNorm_whiteheadAut_mk_eq (ha.bar_of_disjoint hdisj haB) hw
  rw [SignedGen.bar_fst] at h3 h4; omega

/-- **Opposite-letter exchange `roseNorm` conservation**: if $(A, a)$ and $(B, b)$ are disjoint
Whitehead cuts in rank $g$ with $\bar{a} \in B$ and $\bar{b} \in A$, then for every
$\Phi \in \mathrm{Aut}(F_g)$,
$\|W(B, \bar{a}) \circ \Phi\|_{\mathrm{rose}} + \|W(A, \bar{b}) \circ \Phi\|_{\mathrm{rose}} =
\|W(A, a) \circ \Phi\|_{\mathrm{rose}} + \|W(B, b) \circ \Phi\|_{\mathrm{rose}}$. -/
theorem roseNorm_change_letter_add_eq {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∈ B) (hbA : SignedGen.bar b ∈ A)
    (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (Φ.trans (whiteheadAut B (SignedGen.bar a))) +
        roseNorm (Φ.trans (whiteheadAut A (SignedGen.bar b))) =
      roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) :=
  roseNorm_add_eq_of_cyclicNorm_add_eq
    (whiteheadAut B (SignedGen.bar a)) (whiteheadAut A (SignedGen.bar b))
    (whiteheadAut A a) (whiteheadAut B b) Φ
    (cyclicNorm_change_letter_add_eq ha hb hdisj haB hbA)

end LetterExchangeConservation

/-! ### Submodular Rose-Norm Bounds and Overlapping Whitehead Cut Reduction -/

section OverlappingCutSubmodularity

/-- **Submodular `cyclicNorm` inequality**: if $(A, a)$, $(B, b)$, $(A \cap B, u)$, and
$((A \cup B)^c, v)$ are Whitehead cuts in rank $g$ whose cut-letter generator indices $(u.1, v.1)$
agree with $(a.1, b.1)$ up to transposition, then for all
$x \in \mathrm{FreeGroup}(\mathrm{Fin}\,g)$,
$\|W(A \cap B, u)(x)\|_{\mathrm{cyc}} + \|W((A \cup B)^c, v)(x)\|_{\mathrm{cyc}} \le
\|W(A, a)(x)\|_{\mathrm{cyc}} + \|W(B, b)(x)\|_{\mathrm{cyc}}$. -/
theorem cyclicNorm_submodular_le {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b u v : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hu : IsWhiteheadCut (A ∩ B) u) (hv : IsWhiteheadCut ((A ∪ B)ᶜ) v)
    (hidx : (u.1 = a.1 ∧ v.1 = b.1) ∨ (u.1 = b.1 ∧ v.1 = a.1))
    (x : FreeGroup (Fin g)) :
    (whiteheadAut (A ∩ B) u x).cyclicNorm + (whiteheadAut ((A ∪ B)ᶜ) v x).cyclicNorm ≤
      (whiteheadAut A a x).cyclicNorm + (whiteheadAut B b x).cyclicNorm := by
  obtain ⟨w, hw, hnorm⟩ := exists_isCyclicallyReduced_cyclicNorm_aut x
  rw [hnorm (whiteheadAut (A ∩ B) u), hnorm (whiteheadAut ((A ∪ B)ᶜ) v),
    hnorm (whiteheadAut A a), hnorm (whiteheadAut B b)]
  have hA := cyclicNorm_whiteheadAut_mk_eq ha hw
  have hB := cyclicNorm_whiteheadAut_mk_eq hb hw
  have hU := cyclicNorm_whiteheadAut_mk_eq hu hw
  have hV := cyclicNorm_whiteheadAut_mk_eq hv hw
  have hsub := turnCutCap_inter_add_compl_le w A B
  rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at hU; rw [h2] at hV; omega)

/-- **Submodular `roseNorm` inequality**: if $(A, a)$, $(B, b)$, $(A \cap B, u)$, and
$((A \cup B)^c, v)$ are Whitehead cuts in rank $g$ whose cut-letter generator indices $(u.1, v.1)$
agree with $(a.1, b.1)$ up to transposition, then for all $\Phi \in \mathrm{Aut}(F_g)$,
$\|W(A \cap B, u) \circ \Phi\|_{\mathrm{rose}} +
\|W((A \cup B)^c, v) \circ \Phi\|_{\mathrm{rose}} \le
\|W(A, a) \circ \Phi\|_{\mathrm{rose}} + \|W(B, b) \circ \Phi\|_{\mathrm{rose}}$. -/
theorem roseNorm_submodular_le {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b u v : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hu : IsWhiteheadCut (A ∩ B) u) (hv : IsWhiteheadCut ((A ∪ B)ᶜ) v)
    (hidx : (u.1 = a.1 ∧ v.1 = b.1) ∨ (u.1 = b.1 ∧ v.1 = a.1))
    (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (Φ.trans (whiteheadAut (A ∩ B) u)) +
        roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) v)) ≤
      roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) :=
  roseNorm_add_le_of_cyclicNorm_add_le
    (whiteheadAut (A ∩ B) u) (whiteheadAut ((A ∪ B)ᶜ) v)
    (whiteheadAut A a) (whiteheadAut B b) Φ
    (cyclicNorm_submodular_le ha hb hu hv hidx)

private lemma cyclicNorm_submodular_four_le {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (ha_inter : IsWhiteheadCut (A ∩ B) a)
    (hba_compl : IsWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar a))
    (hbb_diff : IsWhiteheadCut (A ∩ Bᶜ) (SignedGen.bar b))
    (hb_diff : IsWhiteheadCut ((A ∪ Bᶜ)ᶜ) b) (x : FreeGroup (Fin g)) :
    (whiteheadAut (A ∩ B) a x).cyclicNorm +
      (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a) x).cyclicNorm +
      (whiteheadAut (A ∩ Bᶜ) (SignedGen.bar b) x).cyclicNorm +
      (whiteheadAut ((A ∪ Bᶜ)ᶜ) b x).cyclicNorm ≤
      2 * ((whiteheadAut A a x).cyclicNorm + (whiteheadAut B b x).cyclicNorm) := by
  obtain ⟨w, hw, hnorm⟩ := exists_isCyclicallyReduced_cyclicNorm_aut x
  rw [hnorm (whiteheadAut (A ∩ B) a), hnorm (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a)),
    hnorm (whiteheadAut (A ∩ Bᶜ) (SignedGen.bar b)), hnorm (whiteheadAut ((A ∪ Bᶜ)ᶜ) b),
    hnorm (whiteheadAut A a), hnorm (whiteheadAut B b)]
  have hA := cyclicNorm_whiteheadAut_mk_eq ha hw
  have hB := cyclicNorm_whiteheadAut_mk_eq hb hw
  have h1 := cyclicNorm_whiteheadAut_mk_eq ha_inter hw
  have h2 := cyclicNorm_whiteheadAut_mk_eq hba_compl hw
  have h3 := cyclicNorm_whiteheadAut_mk_eq hbb_diff hw
  have h4 := cyclicNorm_whiteheadAut_mk_eq hb_diff hw
  have hsub1 := turnCutCap_inter_add_compl_le w A B
  have hsub2 := turnCutCap_inter_add_compl_le w A (Bᶜ)
  rw [turnCutCap_compl w B] at hsub2; rw [SignedGen.bar_fst] at h2 h3; omega

private lemma roseNorm_submodular_four_le {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (ha_inter : IsWhiteheadCut (A ∩ B) a)
    (hba_compl : IsWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar a))
    (hbb_diff : IsWhiteheadCut (A ∩ Bᶜ) (SignedGen.bar b))
    (hb_diff : IsWhiteheadCut ((A ∪ Bᶜ)ᶜ) b) (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm (Φ.trans (whiteheadAut (A ∩ B) a)) +
      roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a))) +
      roseNorm (Φ.trans (whiteheadAut (A ∩ Bᶜ) (SignedGen.bar b))) +
      roseNorm (Φ.trans (whiteheadAut ((A ∪ Bᶜ)ᶜ) b)) ≤
      2 * (roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b))) := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin g))) ↦
    cyclicNorm_submodular_four_le ha hb ha_inter hba_compl hbb_diff hb_diff (Φ (of i))
  have h2 := Finset.sum_le_sum fun p (_ : p ∈ rosePairs g) ↦
    cyclicNorm_submodular_four_le ha hb ha_inter hba_compl hbb_diff hb_diff (Φ (of p.1 * of p.2))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 h2
  have hw1 := Nat.mul_le_mul_left (roseWeight g) h1
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (roseWeight g) 2,
    Nat.mul_add (roseWeight g)] at hw1
  rw [roseNorm_def, roseNorm_def, roseNorm_def, roseNorm_def, roseNorm_def, roseNorm_def]
  simp only [MulEquiv.trans_apply]; omega

private lemma isWhiteheadCut_inter_left {g : ℕ} {A B : Finset (Fin g × Bool)}
    {u : Fin g × Bool} (huA : IsWhiteheadCut A u) (huB : u ∈ B) : IsWhiteheadCut (A ∩ B) u := by
  obtain ⟨hu_in, hu_out⟩ := (isWhiteheadCut_iff A u).mp huA
  exact (isWhiteheadCut_iff (A ∩ B) u).mpr
    ⟨Finset.mem_inter.mpr ⟨hu_in, huB⟩, fun h ↦ hu_out (Finset.mem_inter.mp h).1⟩

private lemma isWhiteheadCut_inter_right {g : ℕ} {A B : Finset (Fin g × Bool)}
    {u : Fin g × Bool} (huA : u ∈ A) (huB : IsWhiteheadCut B u) : IsWhiteheadCut (A ∩ B) u := by
  obtain ⟨hu_in, hu_out⟩ := (isWhiteheadCut_iff B u).mp huB
  exact (isWhiteheadCut_iff (A ∩ B) u).mpr
    ⟨Finset.mem_inter.mpr ⟨huA, hu_in⟩, fun h ↦ hu_out (Finset.mem_inter.mp h).2⟩

private lemma isWhiteheadCut_union_compl_left {g : ℕ} {A B : Finset (Fin g × Bool)}
    {u : Fin g × Bool} (huA : IsWhiteheadCut A u) (hbuB : SignedGen.bar u ∉ B) :
    IsWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar u) := by
  obtain ⟨hu_in, hu_out⟩ := (isWhiteheadCut_iff A u).mp huA
  rw [isWhiteheadCut_iff, SignedGen.bar_bar]
  exact ⟨Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hu_out, hbuB⟩),
    fun h ↦ (Finset.mem_compl.mp h) (Finset.mem_union_left B hu_in)⟩

private lemma isWhiteheadCut_union_compl_right {g : ℕ} {A B : Finset (Fin g × Bool)}
    {u : Fin g × Bool} (hbuA : SignedGen.bar u ∉ A) (huB : IsWhiteheadCut B u) :
    IsWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar u) := by
  obtain ⟨hu_in, hu_out⟩ := (isWhiteheadCut_iff B u).mp huB
  rw [isWhiteheadCut_iff, SignedGen.bar_bar]
  exact ⟨Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hbuA, hu_out⟩),
    fun h ↦ (Finset.mem_compl.mp h) (Finset.mem_union_right A hu_in)⟩

private lemma exists_geometricWhiteheadCut_lt_of_mem {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b) (haB : a ∈ B)
    (Φ : MulAut (FreeGroup (Fin g)))
    (hsum : roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) <
      2 * roseNorm Φ) :
    ∃ (D : Finset (Fin g × Bool)) (d : Fin g × Bool),
      IsGeometricWhiteheadCut D d ∧ roseNorm (Φ.trans (whiteheadAut D d)) < roseNorm Φ ∧
        (Disjoint D A ∨ Disjoint D (Aᶜ)) ∧ (Disjoint D B ∨ Disjoint D (Bᶜ)) := by
  have hdisj_inter : (Disjoint (A ∩ B) A ∨ Disjoint (A ∩ B) (Aᶜ)) ∧
      (Disjoint (A ∩ B) B ∨ Disjoint (A ∩ B) (Bᶜ)) :=
    ⟨Or.inr (disjoint_compl_right.mono_left Finset.inter_subset_left),
     Or.inr (disjoint_compl_right.mono_left Finset.inter_subset_right)⟩
  have hdisj_compl : (Disjoint ((A ∪ B)ᶜ) A ∨ Disjoint ((A ∪ B)ᶜ) (Aᶜ)) ∧
      (Disjoint ((A ∪ B)ᶜ) B ∨ Disjoint ((A ∪ B)ᶜ) (Bᶜ)) :=
    ⟨Or.inl (disjoint_compl_left.mono_right Finset.subset_union_left),
     Or.inl (disjoint_compl_left.mono_right Finset.subset_union_right)⟩
  have hu_a : IsWhiteheadCut (A ∩ B) a := isWhiteheadCut_inter_left ha haB
  by_cases hbb_out : SignedGen.bar b ∉ A
  · have hv_b := isWhiteheadCut_union_compl_right hbb_out hb
    have hle := roseNorm_submodular_le ha hb hu_a hv_b (Or.inl ⟨rfl, SignedGen.bar_fst b⟩) Φ
    rcases (by omega : roseNorm (Φ.trans (whiteheadAut (A ∩ B) a)) < roseNorm Φ ∨
        roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar b))) < roseNorm Φ) with
      hlt | hlt
    · exact ⟨A ∩ B, a, hu_a.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
        hdisj_inter.1, hdisj_inter.2⟩
    · exact ⟨(A ∪ B)ᶜ, SignedGen.bar b, hv_b.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
        hdisj_compl.1, hdisj_compl.2⟩
  · push Not at hbb_out
    by_cases hba_out : SignedGen.bar a ∉ B
    · have hv_a := isWhiteheadCut_union_compl_left ha hba_out
      by_cases hbA : b ∈ A
      · have hu_b := isWhiteheadCut_inter_right hbA hb
        have hle := roseNorm_submodular_le ha hb hu_b hv_a (Or.inr ⟨rfl, SignedGen.bar_fst a⟩) Φ
        rcases (by omega : roseNorm (Φ.trans (whiteheadAut (A ∩ B) b)) < roseNorm Φ ∨
            roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a))) < roseNorm Φ) with
          hlt | hlt
        · exact ⟨A ∩ B, b, hu_b.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            hdisj_inter.1, hdisj_inter.2⟩
        · exact ⟨(A ∪ B)ᶜ, SignedGen.bar a, hv_a.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            hdisj_compl.1, hdisj_compl.2⟩
      · have hb' : IsWhiteheadCut (Bᶜ) (SignedGen.bar b) := hb.compl_bar
        have hbb_diff := isWhiteheadCut_inter_right hbb_out hb'
        have hb_diff : IsWhiteheadCut ((A ∪ Bᶜ)ᶜ) b := by
          simpa only [SignedGen.bar_bar] using
            isWhiteheadCut_union_compl_right (by simpa only [SignedGen.bar_bar] using hbA) hb'
        have h4 := roseNorm_submodular_four_le ha hb hu_a hv_a hbb_diff hb_diff Φ
        rcases (by omega :
            roseNorm (Φ.trans (whiteheadAut (A ∩ B) a)) < roseNorm Φ ∨
            roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a))) < roseNorm Φ ∨
            roseNorm (Φ.trans (whiteheadAut (A ∩ Bᶜ) (SignedGen.bar b))) < roseNorm Φ ∨
            roseNorm (Φ.trans (whiteheadAut ((A ∪ Bᶜ)ᶜ) b)) < roseNorm Φ)
          with hlt | hlt | hlt | hlt
        · exact ⟨A ∩ B, a, hu_a.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            hdisj_inter.1, hdisj_inter.2⟩
        · exact ⟨(A ∪ B)ᶜ, SignedGen.bar a, hv_a.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            hdisj_compl.1, hdisj_compl.2⟩
        · exact ⟨A ∩ Bᶜ, SignedGen.bar b, hbb_diff.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            Or.inr (disjoint_compl_right.mono_left Finset.inter_subset_left),
            Or.inl (disjoint_compl_left.mono_left Finset.inter_subset_right)⟩
        · exact ⟨(A ∪ Bᶜ)ᶜ, b, hb_diff.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
            Or.inl (disjoint_compl_left.mono_right Finset.subset_union_left),
            Or.inr (disjoint_compl_left.mono_right Finset.subset_union_right)⟩
    · push Not at hba_out
      have ha' : IsWhiteheadCut (Aᶜ) (SignedGen.bar a) := ha.compl_bar
      have hu' := isWhiteheadCut_inter_left ha' hba_out
      have hv' := isWhiteheadCut_union_compl_right (fun h ↦ (Finset.mem_compl.mp h) hbb_out) hb
      have hsum' : roseNorm (Φ.trans (whiteheadAut (Aᶜ) (SignedGen.bar a))) +
          roseNorm (Φ.trans (whiteheadAut B b)) < 2 * roseNorm Φ := by
        rwa [roseNorm_trans_whiteheadAut_compl]
      have hle := roseNorm_submodular_le ha' hb hu' hv' (Or.inl ⟨rfl, SignedGen.bar_fst b⟩) Φ
      rcases (by omega :
          roseNorm (Φ.trans (whiteheadAut (Aᶜ ∩ B) (SignedGen.bar a))) < roseNorm Φ ∨
          roseNorm (Φ.trans (whiteheadAut ((Aᶜ ∪ B)ᶜ) (SignedGen.bar b))) < roseNorm Φ) with
        hlt | hlt
      · exact ⟨Aᶜ ∩ B, SignedGen.bar a, hu'.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
          Or.inl (disjoint_compl_left.mono_left Finset.inter_subset_left),
          Or.inr (disjoint_compl_right.mono_left Finset.inter_subset_right)⟩
      · exact ⟨(Aᶜ ∪ B)ᶜ, SignedGen.bar b, hv'.isGeometric_of_roseNorm_ne (ne_of_lt hlt), hlt,
          Or.inr (disjoint_compl_left.mono_right Finset.subset_union_left),
          Or.inl (disjoint_compl_left.mono_right Finset.subset_union_right)⟩

/-- **Overlapping Whitehead cut reduction**: if $(A, a)$ and $(B, b)$ are Whitehead cuts in rank $g$
satisfying $\|W(A, a) \circ \Phi\|_{\mathrm{rose}} + \|W(B, b) \circ \Phi\|_{\mathrm{rose}} <
2\|\Phi\|_{\mathrm{rose}}$, then either at least one of $A \cap B$, $A \cap B^c$, $A^c \cap B$,
$A^c \cap B^c$ is empty, or there exists a geometric Whitehead cut $(D, d)$ strictly reducing
`roseNorm Φ` such that $D$ is disjoint from $A$ or $A^c$ and disjoint from $B$ or $B^c$. -/
theorem exists_overlapping_whitehead_cut_lt {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (Φ : MulAut (FreeGroup (Fin g)))
    (hsum : roseNorm (Φ.trans (whiteheadAut A a)) + roseNorm (Φ.trans (whiteheadAut B b)) <
      2 * roseNorm Φ) :
    (Disjoint A B ∨ Disjoint A (Bᶜ) ∨ Disjoint (Aᶜ) B ∨ Disjoint (Aᶜ) (Bᶜ)) ∨
      ∃ (D : Finset (Fin g × Bool)) (d : Fin g × Bool),
        IsGeometricWhiteheadCut D d ∧
        roseNorm (Φ.trans (whiteheadAut D d)) < roseNorm Φ ∧
        (Disjoint D A ∨ Disjoint D (Aᶜ)) ∧
        (Disjoint D B ∨ Disjoint D (Bᶜ)) := by
  refine Or.inr ?_
  by_cases haB : a ∈ B
  · exact exists_geometricWhiteheadCut_lt_of_mem ha hb haB Φ hsum
  · have hsum_c : roseNorm (Φ.trans (whiteheadAut A a)) +
        roseNorm (Φ.trans (whiteheadAut (Bᶜ) (SignedGen.bar b))) < 2 * roseNorm Φ := by
      rwa [roseNorm_trans_whiteheadAut_compl]
    obtain ⟨D, d, hD, hlt, hdA, hdBc⟩ :=
      exists_geometricWhiteheadCut_lt_of_mem ha hb.compl_bar (Finset.mem_compl.mpr haB) Φ hsum_c
    rw [compl_compl] at hdBc
    exact ⟨D, d, hD, hlt, hdA, hdBc.symm⟩

end OverlappingCutSubmodularity

/-! ### Concrete Nontrivial Evaluation Witnesses in Genus $3$ -/

section GenusThreeWitnesses

private lemma rosePairs_three_eq :
    rosePairs 3 = ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [mem_rosePairs, Fin.lt_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

private lemma isReduced_of_all_true {α : Type*} :
    ∀ {w : List (α × Bool)}, (∀ s ∈ w, s.2 = true) → IsReduced w
  | [], _ => IsReduced.nil
  | [_], _ => IsReduced.singleton
  | s₁ :: s₂ :: xs, ht =>
      (isReduced_cons_cons_iff s₁ s₂ xs).mpr
        ⟨fun h ↦ by
          have h1 := ht s₁ List.mem_cons_self
          have h2 := ht s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self)
          have hb := congrArg Prod.snd h; simp [h1, h2] at hb,
         isReduced_of_all_true fun s hs ↦ ht s (List.mem_cons_of_mem s₁ hs)⟩

private lemma isCyclicallyReduced_of_all_true {α : Type*} {w : List (α × Bool)}
    (ht : ∀ s ∈ w, s.2 = true) : IsCyclicallyReduced w := by
  refine (isCyclicallyReduced_iff_head_getLast w).mpr
    ⟨isReduced_of_all_true ht, fun u v hu hv h ↦ ?_⟩
  cases w with
  | nil => simp at hu
  | cons s₀ rest =>
    rw [List.head?_cons, Option.some.injEq] at hu
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil s₀ rest), Option.some.injEq] at hv
    have h1 := ht u (hu ▸ List.mem_cons_self)
    have h2 := ht v (hv ▸ List.getLast_mem (List.cons_ne_nil s₀ rest))
    have hb := congrArg Prod.snd h; simp [h1, h2] at hb

private def witnessOccSumThree (i : Fin 3) : ℕ :=
  10 * (genOccCount [(0, true)] i + genOccCount [(0, true), (1, true)] i +
      genOccCount [(2, true)] i) +
    (genOccCount [(0, true), (0, true), (1, true)] i + genOccCount [(0, true), (2, true)] i +
      genOccCount [(0, true), (1, true), (2, true)] i)

private def witnessCapSumThree (S : Finset (Fin 3 × Bool)) : ℕ :=
  10 * (turnCutCap [(0, true)] S + turnCutCap [(0, true), (1, true)] S +
      turnCutCap [(2, true)] S) +
    (turnCutCap [(0, true), (0, true), (1, true)] S + turnCutCap [(0, true), (2, true)] S +
      turnCutCap [(0, true), (1, true), (2, true)] S)

private lemma witnessPhiThree_images :
    let Φ := whiteheadAut ({(0, true), (1, true)} : Finset (Fin 3 × Bool)) (0, true)
    Φ (of 0) = mk [(0, true)] ∧ Φ (of 1) = mk [(0, true), (1, true)] ∧
      Φ (of 2) = mk [(2, true)] ∧ Φ (of 0 * of 1) = mk [(0, true), (0, true), (1, true)] ∧
      Φ (of 0 * of 2) = mk [(0, true), (2, true)] ∧
      Φ (of 1 * of 2) = mk [(0, true), (1, true), (2, true)] := by
  intro Φ
  have hcut : IsWhiteheadCut ({(0, true), (1, true)} : Finset (Fin 3 × Bool)) (0, true) := by
    decide
  have hof : ∀ i : Fin 3, of i = mk [(i, true)] := fun i ↦ by simp [mk_singleton_eq]
  have h0 : Φ (of 0) = mk [(0, true)] := by rw [hof 0]; exact whiteheadAut_mk_singleton_cut _ _
  have h1 : Φ (of 1) = mk [(0, true), (1, true)] := by
    rw [hof 1, whiteheadAut_mk_singleton hcut (1, true)]
    have hm1 : ((1, true) : Fin 3 × Bool) ∈
        ({(0, true), (1, true)} : Finset (Fin 3 × Bool)).erase (0, true) := by decide
    have hm2 : SignedGen.bar ((1, true) : Fin 3 × Bool) ∉
        ({(0, true), (1, true)} : Finset (Fin 3 × Bool)).erase (0, true) := by decide
    simp only [hm1, hm2, ↓reduceIte, mul_one, mul_mk, List.singleton_append]
  have h2 : Φ (of 2) = mk [(2, true)] := by
    rw [hof 2, whiteheadAut_mk_singleton hcut (2, true)]
    have hm1 : ((2, true) : Fin 3 × Bool) ∉
        ({(0, true), (1, true)} : Finset (Fin 3 × Bool)).erase (0, true) := by decide
    have hm2 : SignedGen.bar ((2, true) : Fin 3 × Bool) ∉
        ({(0, true), (1, true)} : Finset (Fin 3 × Bool)).erase (0, true) := by decide
    simp only [hm1, hm2, ↓reduceIte, one_mul, mul_one]
  exact ⟨h0, h1, h2, by rw [_root_.map_mul, h0, h1, mul_mk]; rfl,
    by rw [_root_.map_mul, h0, h2, mul_mk]; rfl, by rw [_root_.map_mul, h1, h2, mul_mk]; rfl⟩

private lemma roseNorm_witnessPhiThree_eq :
    roseNorm (whiteheadAut ({(0, true), (1, true)} : Finset (Fin 3 × Bool)) (0, true)) = 48 := by
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := witnessPhiThree_images
  rw [roseNorm_def, roseWeight_def, Fin.sum_univ_three, rosePairs_three_eq,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [h0, h1, h2, h01, h02, h12,
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide)),
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide)),
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide)),
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide)),
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide)),
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_of_all_true (by decide))]
  rfl

private lemma eval_roseNorm_witnessPhiThree_trans {S : Finset (Fin 3 × Bool)} {s : Fin 3 × Bool}
    (hS : IsWhiteheadCut S s) {n : ℕ}
    (hcalc : 48 + witnessCapSumThree S = n + witnessOccSumThree s.1) :
    roseNorm ((whiteheadAut ({(0, true), (1, true)} : Finset (Fin 3 × Bool)) (0, true)).trans
      (whiteheadAut S s)) = n := by
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := witnessPhiThree_images
  rw [roseNorm_def, roseWeight_def, Fin.sum_univ_three, rosePairs_three_eq,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [MulEquiv.trans_apply, h0, h1, h2, h01, h02, h12]
  have e0 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(0, true)]) (by decide))
  have e1 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(0, true), (1, true)]) (by decide))
  have e2 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(2, true)]) (by decide))
  have e01 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(0, true), (0, true), (1, true)]) (by decide))
  have e02 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(0, true), (2, true)]) (by decide))
  have e12 := cyclicNorm_whiteheadAut_mk_eq hS
    (isCyclicallyReduced_of_all_true (w := [(0, true), (1, true), (2, true)]) (by decide))
  simp only [List.length_cons, List.length_nil] at e0 e1 e2 e01 e02 e12
  dsimp only [witnessCapSumThree, witnessOccSumThree] at hcalc; omega

/-- Concrete genus-$3$ evaluation witness for `FreeGroup.roseNorm_disjoint_whiteheadAut_add_eq` on
a nontrivial automorphism $\Phi \in \mathrm{Aut}(F_3)$ (`roseNorm Φ = 48 > 36 = roseNorm 1`) and
disjoint geometric Whitehead cuts `C₁ = {(0, false), (1, true)}`, `c₁ = (0, false)` and
`C₂ = {(2, false), (1, false)}`, `c₂ = (2, false)` satisfying `SignedGen.bar c₁ ∉ C₂`, with strict
individual norm changes (`36 < 48 < 60`) and exact additivity (`48 + 48 = 36 + 60`). -/
theorem roseNorm_disjoint_whiteheadAut_witness_fin_three :
    let Φ : MulAut (FreeGroup (Fin 3)) := whiteheadAut {(0, true), (1, true)} (0, true)
    let C₁ : Finset (Fin 3 × Bool) := {(0, false), (1, true)}
    let c₁ : Fin 3 × Bool := (0, false)
    let C₂ : Finset (Fin 3 × Bool) := {(2, false), (1, false)}
    let c₂ : Fin 3 × Bool := (2, false)
    Φ ≠ MulEquiv.refl (FreeGroup (Fin 3)) ∧
      IsGeometricWhiteheadCut C₁ c₁ ∧ IsGeometricWhiteheadCut C₂ c₂ ∧
      Disjoint C₁ C₂ ∧ SignedGen.bar c₁ ∉ C₂ ∧
      roseNorm Φ = 48 ∧ roseNorm (Φ.trans (whiteheadAut C₁ c₁)) = 36 ∧
      roseNorm (Φ.trans (whiteheadAut C₂ c₂)) = 60 ∧
      roseNorm ((Φ.trans (whiteheadAut C₁ c₁)).trans (whiteheadAut C₂ c₂)) = 48 := by
  intro Φ C₁ c₁ C₂ c₂
  have hΦ_norm : roseNorm Φ = 48 := roseNorm_witnessPhiThree_eq
  have hrefl_norm : roseNorm (MulEquiv.refl (FreeGroup (Fin 3))) = 36 := by
    rw [roseNorm_refl, roseWeight_def, rosePairs_three_eq]; decide
  have hC₁ : IsGeometricWhiteheadCut C₁ c₁ := by decide
  have hC₂ : IsGeometricWhiteheadCut C₂ c₂ := by decide
  have hdisj : Disjoint C₁ C₂ := by decide
  have hbar : SignedGen.bar c₁ ∉ C₂ := by decide
  have hn1 : roseNorm (Φ.trans (whiteheadAut C₁ c₁)) = 36 :=
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hC₁).1 (by decide)
  have hn2 : roseNorm (Φ.trans (whiteheadAut C₂ c₂)) = 60 :=
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hC₂).1 (by decide)
  have hadd := roseNorm_disjoint_whiteheadAut_add_eq ((isGeometricWhiteheadCut_iff _ _).mp hC₁).1
    ((isGeometricWhiteheadCut_iff _ _).mp hC₂).1 hdisj hbar Φ
  exact ⟨fun h ↦ by have := congrArg roseNorm h; omega, hC₁, hC₂, hdisj, hbar, hΦ_norm, hn1, hn2,
    by omega⟩

/-- Concrete genus-$3$ evaluation witness for `FreeGroup.IsGeometricWhiteheadCut.bar_of_disjoint`
and `FreeGroup.roseNorm_change_letter_add_eq`: disjoint geometric Whitehead cuts
`E₁ = {(0, false), (2, true)}` at `a = (0, false)` and
`E₂ = {(2, false), (0, true), (1, true)}` at `b = (2, false)` satisfy `SignedGen.bar a ∈ E₂` and
`SignedGen.bar b ∈ E₁` with four distinct `roseNorm` values conserving `68 + 70 = 58 + 80`. -/
theorem roseNorm_change_letter_witness_fin_three :
    let Φ : MulAut (FreeGroup (Fin 3)) := whiteheadAut {(0, true), (1, true)} (0, true)
    let E₁ : Finset (Fin 3 × Bool) := {(0, false), (2, true)}
    let a : Fin 3 × Bool := (0, false)
    let E₂ : Finset (Fin 3 × Bool) := {(2, false), (0, true), (1, true)}
    let b : Fin 3 × Bool := (2, false)
    IsGeometricWhiteheadCut E₁ a ∧ IsGeometricWhiteheadCut E₂ b ∧
      Disjoint E₁ E₂ ∧ SignedGen.bar a ∈ E₂ ∧ SignedGen.bar b ∈ E₁ ∧
      IsGeometricWhiteheadCut E₂ (SignedGen.bar a) ∧
      IsGeometricWhiteheadCut E₁ (SignedGen.bar b) ∧
      roseNorm (Φ.trans (whiteheadAut E₁ a)) = 58 ∧
      roseNorm (Φ.trans (whiteheadAut E₂ b)) = 80 ∧
      roseNorm (Φ.trans (whiteheadAut E₂ (SignedGen.bar a))) = 68 ∧
      roseNorm (Φ.trans (whiteheadAut E₁ (SignedGen.bar b))) = 70 := by
  intro Φ E₁ a E₂ b
  have hE₁ : IsGeometricWhiteheadCut E₁ a := by decide
  have hE₂ : IsGeometricWhiteheadCut E₂ b := by decide
  have hdisj : Disjoint E₁ E₂ := by decide
  have haE₂ : SignedGen.bar a ∈ E₂ := by decide
  have hbE₁ : SignedGen.bar b ∈ E₁ := by decide
  have hE₁_cut := ((isGeometricWhiteheadCut_iff _ _).mp hE₁).1
  have hE₂_cut := ((isGeometricWhiteheadCut_iff _ _).mp hE₂).1
  exact ⟨hE₁, hE₂, hdisj, haE₂, hbE₁,
    hE₂.bar_of_disjoint hE₁_cut hdisj haE₂, hE₁.bar_of_disjoint hE₂_cut hdisj.symm hbE₁,
    eval_roseNorm_witnessPhiThree_trans hE₁_cut (by decide),
    eval_roseNorm_witnessPhiThree_trans hE₂_cut (by decide),
    eval_roseNorm_witnessPhiThree_trans (hE₁_cut.bar_of_disjoint hdisj haE₂) (by decide),
    eval_roseNorm_witnessPhiThree_trans (hE₂_cut.bar_of_disjoint hdisj.symm hbE₁) (by decide)⟩

/-- Active four-quadrant genus-$3$ witness for `FreeGroup.roseNorm_submodular_le` and
`FreeGroup.exists_overlapping_whitehead_cut_lt`: the overlapping geometric Whitehead cuts
`A = {(0, false), (1, true), (2, true)}` and `B = {(0, false), (1, true), (2, false)}` at
`a = (0, false)` have all four Venn quadrants nonempty, satisfy the peak inequality
`46 + 48 < 2 * 48`, and exhibit strict `roseNorm` submodularity (`36 + 38 < 46 + 48`) with
intersection cut `(A ∩ B, a)` strictly reducing `roseNorm Φ` from `48` to `36`. -/
theorem overlapping_cut_submodular_witness_fin_three :
    let Φ : MulAut (FreeGroup (Fin 3)) := whiteheadAut {(0, true), (1, true)} (0, true)
    let A : Finset (Fin 3 × Bool) := {(0, false), (1, true), (2, true)}
    let B : Finset (Fin 3 × Bool) := {(0, false), (1, true), (2, false)}
    let a : Fin 3 × Bool := (0, false)
    IsGeometricWhiteheadCut A a ∧ IsGeometricWhiteheadCut B a ∧
      ¬ (Disjoint A B ∨ Disjoint A (Bᶜ) ∨ Disjoint (Aᶜ) B ∨ Disjoint (Aᶜ) (Bᶜ)) ∧
      roseNorm Φ = 48 ∧ roseNorm (Φ.trans (whiteheadAut A a)) = 46 ∧
      roseNorm (Φ.trans (whiteheadAut B a)) = 48 ∧
      IsGeometricWhiteheadCut (A ∩ B) a ∧
      IsGeometricWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar a) ∧
      roseNorm (Φ.trans (whiteheadAut (A ∩ B) a)) = 36 ∧
      roseNorm (Φ.trans (whiteheadAut ((A ∪ B)ᶜ) (SignedGen.bar a))) = 38 := by
  intro Φ A B a
  have hA : IsGeometricWhiteheadCut A a := by decide
  have hB : IsGeometricWhiteheadCut B a := by decide
  have hAB : IsGeometricWhiteheadCut (A ∩ B) a := by decide
  have hcompl : IsGeometricWhiteheadCut ((A ∪ B)ᶜ) (SignedGen.bar a) := by decide
  exact ⟨hA, hB, by decide, roseNorm_witnessPhiThree_eq,
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hA).1 (by decide),
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hB).1 (by decide),
    hAB, hcompl,
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hAB).1 (by decide),
    eval_roseNorm_witnessPhiThree_trans ((isGeometricWhiteheadCut_iff _ _).mp hcompl).1 (by decide)⟩

end GenusThreeWitnesses

end FreeGroup
