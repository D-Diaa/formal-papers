/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Symplectic Graphs and Their Strongly Regular Parameters

This module constructs the canonical alternating nondegenerate bilinear form
`PaperLib.SimpleGraph.symplecticForm m K` on `Fin (2 * m) → K` and the associated symplectic graph
`PaperLib.SimpleGraph.symplecticGraph m K` on the projective space `ℙ K (Fin (2 * m) → K)` over
any field `K`, where distinct projective points are adjacent iff they are orthogonal under
`PaperLib.SimpleGraph.symplecticForm m K`.

Over any finite field `K` of order `q = Fintype.card K`, we compute the projective point count
`Fintype.card (ℙ K (Fin (2 * m) → K)) = (q ^ (2 * m) - 1) / (q - 1)`, show
`symplecticGraph 1 K = ⊥`, establish the exact strongly regular graph parameters of
`symplecticGraph m K` for `2 ≤ m` and of its complement `(symplecticGraph m K)ᶜ` for `1 ≤ m`,
prove connectedness for `2 ≤ m` (and for the complement for `1 ≤ m`), and record concrete
strongly regular graph parameter realizations over `ZMod 2` and `ZMod 3`.

## Main definitions

- `PaperLib.SimpleGraph.symplecticForm`: the standard alternating nondegenerate bilinear form on
  `Fin (2 * m) → K` over any commutative ring `K`.
- `PaperLib.SimpleGraph.symplecticGraph`: the symplectic graph `Sp(2 * m, K)` on
  `ℙ K (Fin (2 * m) → K)` over any field `K`.
- `PaperLib.SimpleGraph.instFintypeProjectivizationFinMulTwo`,
  `PaperLib.SimpleGraph.instDecidableRelSymplecticGraphAdj`,
  `PaperLib.SimpleGraph.instDecidableRelComplSymplecticGraphAdj`: finiteness and decidable
  adjacency instances for `PaperLib.SimpleGraph.symplecticGraph` and its complement.

## Main results

- `PaperLib.SimpleGraph.isAlt_symplecticForm`, `PaperLib.SimpleGraph.symplecticForm_skew`,
  `PaperLib.SimpleGraph.nondegenerate_symplecticForm`,
  `PaperLib.SimpleGraph.finrank_symplecticOrthogonal_add`,
  `PaperLib.SimpleGraph.finrank_symplecticOrthogonal`: alternating, skew-symmetric, and
  nondegenerate properties of `symplecticForm m K` together with orthogonal dimension duality.
- `PaperLib.SimpleGraph.symplecticGraph_adj`,
  `PaperLib.SimpleGraph.symplecticGraph_adj_iff_submodule`,
  `PaperLib.SimpleGraph.symplecticGraph_adj_mk`,
  `PaperLib.SimpleGraph.compl_symplecticGraph_adj`,
  `PaperLib.SimpleGraph.compl_symplecticGraph_adj_mk`: adjacency characterizations for the
  symplectic graph and its complement via orthogonal submodules and vector representatives.
- `PaperLib.SimpleGraph.mul_card_projectivization_fin_mul_two`,
  `PaperLib.SimpleGraph.card_projectivization_fin_mul_two`,
  `PaperLib.SimpleGraph.symplecticGraph_one_eq_bot`: projective point counts and `m = 1`
  edgelessness.
- `PaperLib.SimpleGraph.isSRGWith_symplecticGraph`,
  `PaperLib.SimpleGraph.isSRGWith_compl_symplecticGraph`,
  `PaperLib.SimpleGraph.symplecticGraph_connected`,
  `PaperLib.SimpleGraph.compl_symplecticGraph_connected`: exact strongly regular graph parameters
  and connectedness for `symplecticGraph m K` and `(symplecticGraph m K)ᶜ`.
- `PaperLib.SimpleGraph.isSRGWith_compl_symplecticGraph_one_zmod3`,
  `PaperLib.SimpleGraph.isSRGWith_symplecticGraph_two_zmod3`,
  `PaperLib.SimpleGraph.isSRGWith_compl_symplecticGraph_two_zmod3`,
  `PaperLib.SimpleGraph.isSRGWith_symplecticGraph_two_zmod2`,
  `PaperLib.SimpleGraph.isSRGWith_compl_symplecticGraph_two_zmod2`: concrete strongly regular
  parameters over `ZMod 3` and `ZMod 2`.

## References

- [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  §9.1](https://doi.org/10.1007/978-1-4614-1939-6)
- [A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022,
  §2.5](https://doi.org/10.1017/9781009057226)
- [Z. Tang and Z.-X. Wan, *Symplectic graphs and their automorphisms*, European J. Combin. 27
  (2006), no. 1, 38–50](https://doi.org/10.1016/j.ejc.2004.08.002)
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped LinearAlgebra.Projectivization

section SymplecticForm

/-- The standard alternating bilinear form on `Fin (2 * m) → K` over any commutative ring `K`,
defined by `∑ i : Fin m, (x (2 * i) * y (2 * i + 1) - x (2 * i + 1) * y (2 * i))`. -/
@[expose] def symplecticForm (m : ℕ) (K : Type*) [CommRing K] :
    LinearMap.BilinForm K (Fin (2 * m) → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ ∑ i : Fin m,
      (x ⟨2 * i.1, by omega⟩ * y ⟨2 * i.1 + 1, by omega⟩ -
        x ⟨2 * i.1 + 1, by omega⟩ * y ⟨2 * i.1, by omega⟩))
    (fun x y z ↦ by
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y z ↦ by
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Definitional unfolding of `PaperLib.SimpleGraph.symplecticForm`. -/
lemma symplecticForm_def (m : ℕ) (K : Type*) [CommRing K] :
    symplecticForm m K = LinearMap.mk₂ K
      (fun x y ↦ ∑ i : Fin m,
        (x ⟨2 * i.1, by omega⟩ * y ⟨2 * i.1 + 1, by omega⟩ -
          x ⟨2 * i.1 + 1, by omega⟩ * y ⟨2 * i.1, by omega⟩))
      (fun x y z ↦ by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
      (fun c x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
      (fun x y z ↦ by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
      (fun c x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring) := rfl

/-- Coordinate evaluation of `PaperLib.SimpleGraph.symplecticForm`. -/
@[simp, grind =] lemma symplecticForm_apply {m : ℕ} {K : Type*} [CommRing K]
    (x y : Fin (2 * m) → K) :
    symplecticForm m K x y = ∑ i : Fin m,
      (x ⟨2 * i.1, by omega⟩ * y ⟨2 * i.1 + 1, by omega⟩ -
        x ⟨2 * i.1 + 1, by omega⟩ * y ⟨2 * i.1, by omega⟩) := rfl

/-- `symplecticForm m K` is alternating (`symplecticForm m K x x = 0`). -/
theorem isAlt_symplecticForm (m : ℕ) (K : Type*) [CommRing K] : (symplecticForm m K).IsAlt :=
  fun x ↦ by
    simp only [symplecticForm_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Diagonal vanishing `symplecticForm m K x x = 0`. -/
@[grind =] lemma symplecticForm_self {m : ℕ} {K : Type*} [CommRing K] (x : Fin (2 * m) → K) :
    symplecticForm m K x x = 0 :=
  isAlt_symplecticForm m K x

/-- Skew-symmetry `symplecticForm m K x y = -symplecticForm m K y x`. -/
theorem symplecticForm_skew {m : ℕ} {K : Type*} [CommRing K] (x y : Fin (2 * m) → K) :
    symplecticForm m K x y = -symplecticForm m K y x := by
  simp only [symplecticForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Orthogonality under `symplecticForm m K` is symmetric. -/
lemma symplecticForm_eq_zero_comm {m : ℕ} {K : Type*} [CommRing K] {x y : Fin (2 * m) → K} :
    symplecticForm m K x y = 0 ↔ symplecticForm m K y x = 0 :=
  (isAlt_symplecticForm m K).eq_iff

/-- Every vector orthogonal to all vectors under `symplecticForm m K` is zero. -/
theorem eq_zero_of_forall_symplecticForm_eq_zero {m : ℕ} {K : Type*} [CommRing K]
    {x : Fin (2 * m) → K} (hx : ∀ y : Fin (2 * m) → K, symplecticForm m K x y = 0) :
    x = 0 := by
  ext j
  let i : Fin m := ⟨j.1 / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj2 | hj2
  · let e : Fin (2 * m) := ⟨2 * i.1 + 1, by omega⟩
    have hj : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp [i]; omega)
    have hsum := hx (Pi.single e 1)
    rw [symplecticForm_apply, Finset.sum_eq_single i] at hsum
    · have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ e := by simp [e, Fin.ext_iff]
      simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, sub_zero] at hsum
      simpa [hj] using hsum
    · intro k _ hki
      have hne1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)) ≠ e := by
        simp only [e, ne_eq, Fin.ext_iff]
        intro heq
        exact hki (Fin.ext (by omega))
      have hne2 : (⟨2 * k.1, by omega⟩ : Fin (2 * m)) ≠ e := by
        simp only [e, ne_eq, Fin.ext_iff]
        omega
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · intro hi_not
      exact (hi_not (Finset.mem_univ i)).elim
  · let e : Fin (2 * m) := ⟨2 * i.1, by omega⟩
    have hj : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp [i]; omega)
    have hsum := hx (Pi.single e 1)
    rw [symplecticForm_apply, Finset.sum_eq_single i] at hsum
    · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ≠ e := by simp [e, Fin.ext_iff]
      simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, mul_one, zero_sub,
        neg_eq_zero] at hsum
      simpa [hj] using hsum
    · intro k _ hki
      have hne1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)) ≠ e := by
        simp only [e, ne_eq, Fin.ext_iff]
        omega
      have hne2 : (⟨2 * k.1, by omega⟩ : Fin (2 * m)) ≠ e := by
        simp only [e, ne_eq, Fin.ext_iff]
        intro heq
        exact hki (Fin.ext (by omega))
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · intro hi_not
      exact (hi_not (Finset.mem_univ i)).elim

/-- `symplecticForm m K` is nondegenerate on `Fin (2 * m) → K`. -/
theorem nondegenerate_symplecticForm (m : ℕ) (K : Type*) [CommRing K] :
    (symplecticForm m K).Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_symplecticForm_eq_zero hx,
   fun _ hy ↦ eq_zero_of_forall_symplecticForm_eq_zero fun z ↦
     symplecticForm_eq_zero_comm.mp (hy z)⟩

/-- Dimension duality for `symplecticForm m K`:
`Module.finrank K ((symplecticForm m K).orthogonal S) + Module.finrank K S = 2 * m`. -/
theorem finrank_symplecticOrthogonal_add {m : ℕ} {K : Type*} [Field K]
    (S : Submodule K (Fin (2 * m) → K)) :
    Module.finrank K ((symplecticForm m K).orthogonal S) + Module.finrank K S = 2 * m := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := symplecticForm m K) S
  rw [(nondegenerate_symplecticForm m K).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_fin_fun] at h
  omega

/-- Explicit dimension formula for the symplectic orthogonal complement:
`Module.finrank K ((symplecticForm m K).orthogonal S) = 2 * m - Module.finrank K S`. -/
theorem finrank_symplecticOrthogonal {m : ℕ} {K : Type*} [Field K]
    (S : Submodule K (Fin (2 * m) → K)) :
    Module.finrank K ((symplecticForm m K).orthogonal S) = 2 * m - Module.finrank K S := by
  have h := finrank_symplecticOrthogonal_add S
  omega

/-- Orthogonal complement of a supremum under `symplecticForm m K` equals the infimum of the
orthogonal complements. -/
lemma symplecticForm_orthogonal_sup {m : ℕ} {K : Type*} [CommRing K]
    (S T : Submodule K (Fin (2 * m) → K)) :
    (symplecticForm m K).orthogonal (S ⊔ T) =
      (symplecticForm m K).orthogonal S ⊓ (symplecticForm m K).orthogonal T := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun y hy ↦ h y (Submodule.mem_sup_left hy),
      fun y hy ↦ h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨hS, hT⟩ y hy
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨s, hs, t, ht, rfl⟩
    rw [LinearMap.map_add, LinearMap.add_apply, hS s hs, hT t ht, add_zero]

/-- Membership in `(symplecticForm m K).orthogonal p.submodule` is equivalent to orthogonality
against `p.rep`. -/
lemma mem_symplecticOrthogonal_submodule_iff {m : ℕ} {K : Type*} [Field K]
    {p : ℙ K (Fin (2 * m) → K)} {x : Fin (2 * m) → K} :
    x ∈ (symplecticForm m K).orthogonal p.submodule ↔ symplecticForm m K p.rep x = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff, p.submodule_eq]
  refine ⟨fun h ↦ h p.rep (Submodule.mem_span_singleton_self p.rep), fun hx y hy ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Containment `p.submodule ≤ (symplecticForm m K).orthogonal q.submodule` is equivalent to
`symplecticForm m K p.rep q.rep = 0`. -/
lemma submodule_le_symplecticOrthogonal_iff {m : ℕ} {K : Type*} [Field K]
    {p q : ℙ K (Fin (2 * m) → K)} :
    p.submodule ≤ (symplecticForm m K).orthogonal q.submodule ↔
      symplecticForm m K p.rep q.rep = 0 := by
  rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem,
    mem_symplecticOrthogonal_submodule_iff, symplecticForm_eq_zero_comm]

/-- Every projective point's line lies inside its own symplectic orthogonal complement. -/
lemma submodule_le_symplecticOrthogonal_self {m : ℕ} {K : Type*} [Field K]
    (p : ℙ K (Fin (2 * m) → K)) :
    p.submodule ≤ (symplecticForm m K).orthogonal p.submodule :=
  submodule_le_symplecticOrthogonal_iff.mpr (symplecticForm_self p.rep)

end SymplecticForm

section SymplecticGraph

/-- The symplectic graph `Sp(2 * m, K)` on `ℙ K (Fin (2 * m) → K)`, in which distinct projective
points `p` and `q` are adjacent iff `symplecticForm m K p.rep q.rep = 0`. -/
@[expose] def symplecticGraph (m : ℕ) (K : Type*) [Field K] :
    SimpleGraph (ℙ K (Fin (2 * m) → K)) where
  Adj p q := p ≠ q ∧ symplecticForm m K p.rep q.rep = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, symplecticForm_eq_zero_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.symplecticGraph`. -/
lemma symplecticGraph_def (m : ℕ) (K : Type*) [Field K] :
    (symplecticGraph m K).Adj =
      fun p q ↦ p ≠ q ∧ symplecticForm m K p.rep q.rep = 0 := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.symplecticGraph`. -/
@[simp, grind =] lemma symplecticGraph_adj {m : ℕ} {K : Type*} [Field K]
    {p q : ℙ K (Fin (2 * m) → K)} :
    (symplecticGraph m K).Adj p q ↔ p ≠ q ∧ symplecticForm m K p.rep q.rep = 0 :=
  Iff.rfl

/-- Submodule-orthogonality characterization of adjacency in
`PaperLib.SimpleGraph.symplecticGraph`. -/
theorem symplecticGraph_adj_iff_submodule {m : ℕ} {K : Type*} [Field K]
    {p q : ℙ K (Fin (2 * m) → K)} :
    (symplecticGraph m K).Adj p q ↔
      p ≠ q ∧ p.submodule ≤ (symplecticForm m K).orthogonal q.submodule := by
  rw [symplecticGraph_adj, submodule_le_symplecticOrthogonal_iff]

private lemma symplecticForm_mk_rep_eq_zero_iff {m : ℕ} {K : Type*} [Field K]
    {u v : Fin (2 * m) → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    symplecticForm m K (Projectivization.mk K u hu).rep (Projectivization.mk K v hv).rep = 0 ↔
      symplecticForm m K u v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  simp only [← ha, ← hb, Units.smul_def, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, Units.ne_zero, false_or]

/-- Representative `Projectivization.mk` characterization of adjacency in
`PaperLib.SimpleGraph.symplecticGraph`. -/
theorem symplecticGraph_adj_mk {m : ℕ} {K : Type*} [Field K] {u v : Fin (2 * m) → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (symplecticGraph m K).Adj (Projectivization.mk K u hu) (Projectivization.mk K v hv) ↔
      Projectivization.mk K u hu ≠ Projectivization.mk K v hv ∧ symplecticForm m K u v = 0 := by
  rw [symplecticGraph_adj, symplecticForm_mk_rep_eq_zero_iff hu hv]

/-- Adjacency characterization in the complement `(symplecticGraph m K)ᶜ`: two points are
adjacent iff `symplecticForm m K p.rep q.rep ≠ 0`. -/
theorem compl_symplecticGraph_adj {m : ℕ} {K : Type*} [Field K]
    {p q : ℙ K (Fin (2 * m) → K)} :
    ((symplecticGraph m K)ᶜ).Adj p q ↔ symplecticForm m K p.rep q.rep ≠ 0 := by
  rw [compl_adj, symplecticGraph_adj]
  refine ⟨fun ⟨hne, h⟩ h0 ↦ h ⟨hne, h0⟩, fun h ↦ ⟨fun hpq ↦ h ?_, fun h0 ↦ h h0.2⟩⟩
  rw [hpq]
  exact symplecticForm_self q.rep

/-- Representative `Projectivization.mk` characterization of adjacency in
`(symplecticGraph m K)ᶜ`. -/
theorem compl_symplecticGraph_adj_mk {m : ℕ} {K : Type*} [Field K] {u v : Fin (2 * m) → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ((symplecticGraph m K)ᶜ).Adj (Projectivization.mk K u hu) (Projectivization.mk K v hv) ↔
      symplecticForm m K u v ≠ 0 := by
  rw [compl_symplecticGraph_adj, ne_eq, symplecticForm_mk_rep_eq_zero_iff hu hv]

end SymplecticGraph

section CardinalityAndSRG

/-- Canonical noncomputable `Fintype` instance on `ℙ K (Fin (2 * m) → K)` for a finite field
`K`. -/
noncomputable scoped instance instFintypeProjectivizationFinMulTwo (m : ℕ) (K : Type*)
    [Field K] [Fintype K] : Fintype (ℙ K (Fin (2 * m) → K)) :=
  Fintype.ofFinite _

/-- Classical decidable adjacency for `PaperLib.SimpleGraph.symplecticGraph m K`. -/
noncomputable instance instDecidableRelSymplecticGraphAdj (m : ℕ) (K : Type*) [Field K] :
    DecidableRel (symplecticGraph m K).Adj :=
  Classical.decRel _

/-- Classical decidable adjacency for `(PaperLib.SimpleGraph.symplecticGraph m K)ᶜ`. -/
noncomputable instance instDecidableRelComplSymplecticGraphAdj (m : ℕ) (K : Type*) [Field K] :
    DecidableRel (symplecticGraph m K)ᶜ.Adj :=
  Classical.decRel _

/-- Fraction-free cardinality identity for `ℙ K (Fin (2 * m) → K)` over a finite field `K`:
`(Fintype.card K - 1) * Fintype.card (ℙ K (Fin (2 * m) → K)) = Fintype.card K ^ (2 * m) - 1`. -/
theorem mul_card_projectivization_fin_mul_two (m : ℕ) (K : Type*) [Field K] [Fintype K] :
    (Fintype.card K - 1) * Fintype.card (ℙ K (Fin (2 * m) → K)) =
      Fintype.card K ^ (2 * m) - 1 := by
  have h := Projectivization.card K (Fin (2 * m) → K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] at h
  rw [mul_comm, ← h]

/-- Projective point count over a finite field `K`:
`Fintype.card (ℙ K (Fin (2 * m) → K)) = (Fintype.card K ^ (2 * m) - 1) / (Fintype.card K - 1)`.
-/
theorem card_projectivization_fin_mul_two (m : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype.card (ℙ K (Fin (2 * m) → K)) =
      (Fintype.card K ^ (2 * m) - 1) / (Fintype.card K - 1) := by
  have h := Projectivization.card'' K (Fin (2 * m) → K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] at h
  exact h

/-- When `m = 1`, `symplecticGraph 1 K` is the empty graph `⊥` over any field `K`. -/
theorem symplecticGraph_one_eq_bot (K : Type*) [Field K] : symplecticGraph 1 K = ⊥ := by
  ext p q
  simp only [symplecticGraph_adj, bot_adj, iff_false, not_and]
  intro hpq hform
  have hp_le : p.submodule ≤ (symplecticForm 1 K).orthogonal q.submodule :=
    submodule_le_symplecticOrthogonal_iff.mpr hform
  have hq_le : q.submodule ≤ (symplecticForm 1 K).orthogonal q.submodule :=
    submodule_le_symplecticOrthogonal_self q
  have hdim_orth : Module.finrank K ((symplecticForm 1 K).orthogonal q.submodule) = 1 := by
    have hadd := finrank_symplecticOrthogonal_add q.submodule
    rw [q.finrank_submodule] at hadd
    omega
  have hp_eq : p.submodule = (symplecticForm 1 K).orthogonal q.submodule :=
    Submodule.eq_of_le_of_finrank_le hp_le (by rw [p.finrank_submodule, hdim_orth])
  have hq_eq : q.submodule = (symplecticForm 1 K).orthogonal q.submodule :=
    Submodule.eq_of_le_of_finrank_le hq_le (by rw [q.finrank_submodule, hdim_orth])
  exact hpq (Projectivization.submodule_injective (hp_eq.trans hq_eq.symm))

private lemma pow_sub_one_div_sub_one {q : ℕ} (d : ℕ) (hq : 1 < q) :
    (q ^ d - 1) / (q - 1) = ∑ i ∈ Finset.range d, q ^ i := by
  have hmul : (∑ i ∈ Finset.range d, q ^ i) * (q - 1) = q ^ d - 1 := by
    have hq1 : 1 ≤ q := hq.le
    have hqd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    zify [hq1, hqd]
    exact geom_sum_mul (q : ℤ) d
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

private lemma projSubmoduleEquiv_left_inv_aux {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {S : Submodule K V} {p : ℙ K V} (hp : p.submodule ≤ S) : p.rep ∈ S :=
  hp (p.submodule_eq ▸ Submodule.mem_span_singleton_self p.rep)

private noncomputable def projSubmoduleEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (S : Submodule K V) :
    { p : ℙ K V // p.submodule ≤ S } ≃ ℙ K S where
  toFun p :=
    Projectivization.mk K ⟨p.1.rep, projSubmoduleEquiv_left_inv_aux p.2⟩
      (fun h ↦ p.1.rep_ne_zero (congrArg Subtype.val h))
  invFun v :=
    ⟨Projectivization.map S.subtype Subtype.val_injective v, by
      induction v using Projectivization.ind with | h w hw =>
      have hmap : Projectivization.map S.subtype Subtype.val_injective
          (Projectivization.mk K w hw) =
          Projectivization.mk K (w : V) (fun h ↦ hw (Subtype.ext h)) := rfl
      rw [hmap, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact w.2⟩
  left_inv p := by
    ext
    dsimp only
    have hmap : Projectivization.map S.subtype Subtype.val_injective
        (Projectivization.mk K ⟨p.1.rep, projSubmoduleEquiv_left_inv_aux p.2⟩
          (fun h ↦ p.1.rep_ne_zero (congrArg Subtype.val h))) =
        Projectivization.mk K p.1.rep p.1.rep_ne_zero := rfl
    rw [hmap]
    exact p.1.mk_rep
  right_inv v := by
    induction v using Projectivization.ind with | h w hw =>
    dsimp only
    have hw_ne : (w : V) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    rw [Projectivization.mk_eq_mk_iff]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (w : V) hw_ne
    exact ⟨a, Subtype.ext ha⟩

private lemma card_filter_submodule_le {m : ℕ} {K : Type*} [Field K] [Fintype K]
    (S : Submodule K (Fin (2 * m) → K))
    [DecidablePred (fun p : ℙ K (Fin (2 * m) → K) ↦ p.submodule ≤ S)] :
    (Finset.univ.filter (fun p : ℙ K (Fin (2 * m) → K) ↦ p.submodule ≤ S)).card =
      (Fintype.card K ^ Module.finrank K S - 1) / (Fintype.card K - 1) := by
  have h1 : (Finset.univ.filter (fun p : ℙ K (Fin (2 * m) → K) ↦ p.submodule ≤ S)).card =
      Nat.card (ℙ K S) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (projSubmoduleEquiv S)
  rw [h1, Projectivization.card_of_finrank K S rfl, Nat.card_eq_fintype_card,
    pow_sub_one_div_sub_one _ Fintype.one_lt_card]

private lemma finrank_sup_submodule_eq_two {m : ℕ} {K : Type*} [Field K]
    {p r : ℙ K (Fin (2 * m) → K)} (hne : p ≠ r) :
    Module.finrank K (p.submodule ⊔ r.submodule : Submodule K (Fin (2 * m) → K)) = 2 := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hne
  have hsup : (p.submodule ⊔ r.submodule : Submodule K (Fin (2 * m) → K)) =
      Submodule.span K (Set.range ![p.rep, r.rep]) := by
    rw [p.submodule_eq, r.submodule_eq, ← Submodule.span_union]
    congr 1
    ext x
    simp [or_comm]
  rw [hsup, finrank_span_eq_card hli, Fintype.card_fin]

private lemma degree_symplecticGraph {m : ℕ} {K : Type*} [Field K] [Fintype K]
    [DecidableRel (symplecticGraph m K).Adj] (hm : 1 ≤ m) (p : ℙ K (Fin (2 * m) → K)) :
    (symplecticGraph m K).degree p =
      Fintype.card K * ((Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1)) := by
  classical
  let S : Submodule K (Fin (2 * m) → K) := (symplecticForm m K).orthogonal p.submodule
  let F : Finset (ℙ K (Fin (2 * m) → K)) := Finset.univ.filter (fun x ↦ x.submodule ≤ S)
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ p,
    submodule_le_symplecticOrthogonal_self p⟩
  have hnf : (symplecticGraph m K).neighborFinset p = F.erase p := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, F, S]
    rw [adj_comm, symplecticGraph_adj_iff_submodule, ne_comm]
  have hdim : Module.finrank K S = (2 * m - 2) + 1 := by
    have hadd := finrank_symplecticOrthogonal_add p.submodule
    rw [p.finrank_submodule] at hadd
    change Module.finrank K S + 1 = 2 * m at hadd
    omega
  rw [← (symplecticGraph m K).card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hpF,
    card_filter_submodule_le S, hdim, pow_sub_one_div_sub_one _ Fintype.one_lt_card,
    pow_sub_one_div_sub_one _ Fintype.one_lt_card, Finset.sum_range_succ']
  simp [pow_zero, pow_succ, mul_comm, ← Finset.mul_sum]

private lemma card_commonNeighbors_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (p r : V) :
    Fintype.card (G.commonNeighbors p r) = (G.neighborFinset p ∩ G.neighborFinset r).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp [mem_commonNeighbors, Finset.mem_inter, mem_neighborFinset]

private lemma card_commonNeighbors_symplecticGraph_of_adj {m : ℕ} {K : Type*} [Field K]
    [Fintype K] [DecidableRel (symplecticGraph m K).Adj] {p r : ℙ K (Fin (2 * m) → K)}
    (hadj : (symplecticGraph m K).Adj p r) :
    Fintype.card ((symplecticGraph m K).commonNeighbors p r) =
      (Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1) - 2 := by
  classical
  let S : Submodule K (Fin (2 * m) → K) :=
    (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule)
  let F : Finset (ℙ K (Fin (2 * m) → K)) := Finset.univ.filter (fun x ↦ x.submodule ≤ S)
  have hS : S = (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule) := rfl
  have hne : p ≠ r := hadj.ne
  have hpr : symplecticForm m K p.rep r.rep = 0 := (symplecticGraph_adj.mp hadj).2
  have hpS : p.submodule ≤ S := by
    rw [hS, symplecticForm_orthogonal_sup, le_inf_iff]
    exact ⟨submodule_le_symplecticOrthogonal_self p,
      submodule_le_symplecticOrthogonal_iff.mpr hpr⟩
  have hrS : r.submodule ≤ S := by
    rw [hS, symplecticForm_orthogonal_sup, le_inf_iff]
    exact ⟨submodule_le_symplecticOrthogonal_iff.mpr (symplecticForm_eq_zero_comm.mp hpr),
      submodule_le_symplecticOrthogonal_self r⟩
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpS⟩
  have hrF : r ∈ F.erase p :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrS⟩⟩
  have hinter : (symplecticGraph m K).neighborFinset p ∩ (symplecticGraph m K).neighborFinset r =
      (F.erase p).erase r := by
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, F, hS, symplecticForm_orthogonal_sup, le_inf_iff]
    rw [adj_comm (symplecticGraph m K) p x, adj_comm (symplecticGraph m K) r x,
      symplecticGraph_adj_iff_submodule, symplecticGraph_adj_iff_submodule]
    tauto
  have hdim : Module.finrank K S = 2 * m - 2 := by
    rw [hS, finrank_symplecticOrthogonal, finrank_sup_submodule_eq_two hne]
  rw [card_commonNeighbors_eq_card_inter, hinter, Finset.card_erase_of_mem hrF,
    Finset.card_erase_of_mem hpF, card_filter_submodule_le S, hdim, Nat.sub_sub]

private lemma card_commonNeighbors_symplecticGraph_of_not_adj {m : ℕ} {K : Type*} [Field K]
    [Fintype K] [DecidableRel (symplecticGraph m K).Adj] {p r : ℙ K (Fin (2 * m) → K)}
    (hne : p ≠ r) (hnadj : ¬ (symplecticGraph m K).Adj p r) :
    Fintype.card ((symplecticGraph m K).commonNeighbors p r) =
      (Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1) := by
  classical
  let S : Submodule K (Fin (2 * m) → K) :=
    (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule)
  let F : Finset (ℙ K (Fin (2 * m) → K)) := Finset.univ.filter (fun x ↦ x.submodule ≤ S)
  have hS : S = (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule) := rfl
  have hform : symplecticForm m K p.rep r.rep ≠ 0 :=
    fun h ↦ hnadj ⟨hne, h⟩
  have hp_not : ¬ p.submodule ≤ S := fun h ↦ by
    rw [hS, symplecticForm_orthogonal_sup, le_inf_iff] at h
    exact hform (submodule_le_symplecticOrthogonal_iff.mp h.2)
  have hr_not : ¬ r.submodule ≤ S := fun h ↦ by
    rw [hS, symplecticForm_orthogonal_sup, le_inf_iff] at h
    exact hform (symplecticForm_eq_zero_comm.mp (submodule_le_symplecticOrthogonal_iff.mp h.1))
  have hinter : (symplecticGraph m K).neighborFinset p ∩ (symplecticGraph m K).neighborFinset r =
      F := by
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, F, hS, symplecticForm_orthogonal_sup, le_inf_iff]
    rw [adj_comm (symplecticGraph m K) p x, adj_comm (symplecticGraph m K) r x,
      symplecticGraph_adj_iff_submodule, symplecticGraph_adj_iff_submodule]
    refine ⟨fun ⟨⟨_, hxp⟩, ⟨_, hxr⟩⟩ ↦ ⟨hxp, hxr⟩, fun ⟨hxp, hxr⟩ ↦ ?_⟩
    refine ⟨⟨fun h ↦ hp_not ?_, hxp⟩, ⟨fun h ↦ hr_not ?_, hxr⟩⟩
    · rw [← h, hS, symplecticForm_orthogonal_sup, le_inf_iff]
      exact ⟨hxp, hxr⟩
    · rw [← h, hS, symplecticForm_orthogonal_sup, le_inf_iff]
      exact ⟨hxp, hxr⟩
  have hdim : Module.finrank K S = 2 * m - 2 := by
    rw [hS, finrank_symplecticOrthogonal, finrank_sup_submodule_eq_two hne]
  rw [card_commonNeighbors_eq_card_inter, hinter, card_filter_submodule_le S, hdim]

private lemma isSRGWith_congr_decidable {V : Type*} [Fintype V] {G H : SimpleGraph V}
    {instG : DecidableRel G.Adj} (instH : DecidableRel H.Adj) {n k ℓ μ : ℕ}
    (hGH : G = H) (h : @IsSRGWith V _ G instG n k ℓ μ) : @IsSRGWith V _ H instH n k ℓ μ := by
  subst hGH
  have hdec : instG = instH := Subsingleton.elim _ _
  subst hdec
  exact h

/-- For `2 ≤ m` and any finite field `K` of order `q = Fintype.card K`, `symplecticGraph m K` is
strongly regular with parameters
`((q ^ (2 * m) - 1) / (q - 1), q * ((q ^ (2 * m - 2) - 1) / (q - 1)),
(q ^ (2 * m - 2) - 1) / (q - 1) - 2, (q ^ (2 * m - 2) - 1) / (q - 1))`. -/
theorem isSRGWith_symplecticGraph {m : ℕ} {K : Type*} [Field K] [Fintype K]
    [DecidableRel (symplecticGraph m K).Adj] (hm : 2 ≤ m) :
    (symplecticGraph m K).IsSRGWith
      ((Fintype.card K ^ (2 * m) - 1) / (Fintype.card K - 1))
      (Fintype.card K * ((Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1)))
      ((Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1) - 2)
      ((Fintype.card K ^ (2 * m - 2) - 1) / (Fintype.card K - 1)) where
  card := card_projectivization_fin_mul_two m K
  regular p := degree_symplecticGraph (by omega) p
  of_adj _ _ h := card_commonNeighbors_symplecticGraph_of_adj h
  of_not_adj _ _ hne hnadj := card_commonNeighbors_symplecticGraph_of_not_adj hne hnadj

private lemma srg_param_sum_split {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) :
    (q ^ (2 * m) - 1) / (q - 1) =
      1 + q + q ^ 2 * ((q ^ (2 * m - 2) - 1) / (q - 1)) := by
  have h2m : 2 * m = (2 * m - 2) + 2 := by omega
  conv_lhs => rw [h2m]
  rw [pow_sub_one_div_sub_one _ hq, pow_sub_one_div_sub_one _ hq,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero]
  have hshift : ∑ i ∈ Finset.range (2 * m - 2), q ^ (i + 1 + 1) =
      q ^ 2 * ∑ i ∈ Finset.range (2 * m - 2), q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hshift, pow_one]
  omega

private lemma pow_sub_two_eq_add_mul_sum {q m : ℕ} (hq : 1 < q) :
    q ^ (2 * m - 2) = 1 + (q - 1) * ((q ^ (2 * m - 2) - 1) / (q - 1)) := by
  rw [pow_sub_one_div_sub_one _ hq]
  have hmul : (∑ i ∈ Finset.range (2 * m - 2), q ^ i) * (q - 1) = q ^ (2 * m - 2) - 1 := by
    have hq1 : 1 ≤ q := hq.le
    have hqd : 1 ≤ q ^ (2 * m - 2) := Nat.one_le_pow _ _ (by omega)
    zify [hq1, hqd]
    exact geom_sum_mul (q : ℤ) (2 * m - 2)
  have hqd : 1 ≤ q ^ (2 * m - 2) := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm (q - 1), hmul, add_comm, Nat.sub_add_cancel hqd]

/-- For `1 ≤ m` and any finite field `K` of order `q = Fintype.card K`, the complement
`(symplecticGraph m K)ᶜ` is strongly regular with parameters
`((q ^ (2 * m) - 1) / (q - 1), q ^ (2 * m - 1), q ^ (2 * m - 2) * (q - 1),
q ^ (2 * m - 2) * (q - 1))`. -/
theorem isSRGWith_compl_symplecticGraph {m : ℕ} {K : Type*} [Field K] [Fintype K]
    [instCompl : DecidableRel (symplecticGraph m K)ᶜ.Adj] (hm : 1 ≤ m) :
    ((symplecticGraph m K)ᶜ).IsSRGWith
      ((Fintype.card K ^ (2 * m) - 1) / (Fintype.card K - 1))
      (Fintype.card K ^ (2 * m - 1))
      (Fintype.card K ^ (2 * m - 2) * (Fintype.card K - 1))
      (Fintype.card K ^ (2 * m - 2) * (Fintype.card K - 1)) := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hcompl : (symplecticGraph 1 K)ᶜ = ⊤ := by
      rw [symplecticGraph_one_eq_bot, compl_bot]
    have htop := IsSRGWith.top (V := ℙ K (Fin (2 * 1) → K))
      (μ := q ^ (2 * 1 - 2) * (q - 1))
    have hcard : Fintype.card (ℙ K (Fin (2 * 1) → K)) = q + 1 := by
      rw [card_projectivization_fin_mul_two, pow_sub_one_div_sub_one _ hq]
      simp [Finset.sum_range_succ, add_comm]
    have hk : Fintype.card (ℙ K (Fin (2 * 1) → K)) - 1 = q ^ (2 * 1 - 1) := by
      rw [hcard]; simp
    have hl : Fintype.card (ℙ K (Fin (2 * 1) → K)) - 2 = q ^ (2 * 1 - 2) * (q - 1) := by
      rw [hcard]
      simp only [Nat.reduceMul, Nat.sub_self, pow_zero, one_mul]
      omega
    have hcard2 : Fintype.card (ℙ K (Fin (2 * 1) → K)) = (q ^ (2 * 1) - 1) / (q - 1) :=
      card_projectivization_fin_mul_two 1 K
    rw [hk, hl, hcard2] at htop
    exact isSRGWith_congr_decidable instCompl hcompl.symm htop
  · have hm2' : 2 ≤ m := hm2
    have hbase := (isSRGWith_symplecticGraph (m := m) (K := K) hm2').compl
    let A := (q ^ (2 * m - 2) - 1) / (q - 1)
    have hA_ge : 3 ≤ A := by
      change 3 ≤ (q ^ (2 * m - 2) - 1) / (q - 1)
      rw [pow_sub_one_div_sub_one _ hq]
      have h2r : 2 ≤ 2 * m - 2 := by omega
      have hsub : Finset.range 2 ⊆ Finset.range (2 * m - 2) := Finset.range_mono h2r
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hle
      omega
    have hn : (q ^ (2 * m) - 1) / (q - 1) = 1 + q + q ^ 2 * A :=
      srg_param_sum_split hq hm2'
    have hpow : q ^ (2 * m - 2) = 1 + (q - 1) * A :=
      pow_sub_two_eq_add_mul_sum hq
    have hpow1 : q ^ (2 * m - 1) = q * q ^ (2 * m - 2) := by
      rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ']
    have hqq : 2 * (q * A) ≤ q ^ 2 * A + A := by
      have hq2 : 2 * q ≤ q ^ 2 + 1 := by
        zify
        nlinarith
      nlinarith
    have hk_le : q * A + 1 ≤ 1 + q + q ^ 2 * A := by
      have hqle : q ≤ q ^ 2 := by nlinarith
      nlinarith
    have hk_eq : (q ^ (2 * m) - 1) / (q - 1) - q * A - 1 = q ^ (2 * m - 1) := by
      rw [hn, hpow1, hpow, Nat.sub_sub]
      zify [hk_le, hq.le]
      ring
    have hμ_le : A ≤ 2 * (q * A) := by nlinarith
    have hμ_sub_le : 2 * (q * A) - A + 2 ≤ 1 + q + q ^ 2 * A := by omega
    have hℓ_eq : (q ^ (2 * m) - 1) / (q - 1) - (2 * (q * A) - A) - 2 =
        q ^ (2 * m - 2) * (q - 1) := by
      rw [hn, hpow, Nat.sub_sub]
      zify [hμ_le, hμ_sub_le, hq.le]
      ring
    have hℓ_le : A - 2 ≤ 2 * (q * A) := by omega
    have hℓ_sub_le : 2 * (q * A) - (A - 2) ≤ 1 + q + q ^ 2 * A := by omega
    have hμ_eq : (q ^ (2 * m) - 1) / (q - 1) - (2 * (q * A) - (A - 2)) =
        q ^ (2 * m - 2) * (q - 1) := by
      rw [hn, hpow]
      zify [hℓ_le, hℓ_sub_le, (by omega : 2 ≤ A), hq.le]
      ring
    dsimp only [q, A] at hk_eq hℓ_eq hμ_eq
    rw [hk_eq, hℓ_eq, hμ_eq] at hbase
    exact isSRGWith_congr_decidable instCompl rfl hbase

/-- For `2 ≤ m` and any field `K`, `symplecticGraph m K` is connected (of diameter `2`). -/
theorem symplecticGraph_connected {m : ℕ} {K : Type*} [Field K] (hm : 2 ≤ m) :
    (symplecticGraph m K).Connected := by
  have hne0 : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin (2 * m) → K) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have : Nonempty (ℙ K (Fin (2 * m) → K)) :=
    ⟨Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) hne0⟩
  refine ⟨fun p r ↦ ?_⟩
  by_cases hpr : p = r
  · subst hpr
    exact Reachable.refl p
  · by_cases hadj : (symplecticGraph m K).Adj p r
    · exact hadj.reachable
    · have hform : symplecticForm m K p.rep r.rep ≠ 0 := fun h ↦ hadj ⟨hpr, h⟩
      let S : Submodule K (Fin (2 * m) → K) :=
        (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule)
      have hS : S = (symplecticForm m K).orthogonal (p.submodule ⊔ r.submodule) := rfl
      have hdim_pos : 0 < Module.finrank K S := by
        rw [hS, finrank_symplecticOrthogonal, finrank_sup_submodule_eq_two hpr]
        omega
      have hS_ne : S ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hdim_pos
        omega
      obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
      let x := Projectivization.mk K w hw0
      have hw_inf : w ∈ (symplecticForm m K).orthogonal p.submodule ∧
          w ∈ (symplecticForm m K).orthogonal r.submodule := by
        rwa [hS, symplecticForm_orthogonal_sup, Submodule.mem_inf] at hwS
      have hxp_sub : x.submodule ≤ (symplecticForm m K).orthogonal p.submodule := by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact hw_inf.1
      have hxr_sub : x.submodule ≤ (symplecticForm m K).orthogonal r.submodule := by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact hw_inf.2
      have hx_ne_p : x ≠ p := fun h ↦ by
        rw [h] at hxr_sub
        exact hform (submodule_le_symplecticOrthogonal_iff.mp hxr_sub)
      have hx_ne_r : x ≠ r := fun h ↦ by
        rw [h] at hxp_sub
        exact hform (symplecticForm_eq_zero_comm.mp
          (submodule_le_symplecticOrthogonal_iff.mp hxp_sub))
      have hpx : (symplecticGraph m K).Adj p x :=
        (symplecticGraph_adj_iff_submodule.mpr ⟨hx_ne_p, hxp_sub⟩).symm
      have hxr : (symplecticGraph m K).Adj x r :=
        symplecticGraph_adj_iff_submodule.mpr ⟨hx_ne_r, hxr_sub⟩
      exact hpx.reachable.trans hxr.reachable

/-- For `1 ≤ m` and any field `K`, the complement `(symplecticGraph m K)ᶜ` is connected. -/
theorem compl_symplecticGraph_connected {m : ℕ} {K : Type*} [Field K] (hm : 1 ≤ m) :
    ((symplecticGraph m K)ᶜ).Connected := by
  have hne0 : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin (2 * m) → K) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have : Nonempty (ℙ K (Fin (2 * m) → K)) :=
    ⟨Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) hne0⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [symplecticGraph_one_eq_bot, compl_bot]
    exact connected_top
  · refine ⟨fun p r ↦ ?_⟩
    by_cases hpr : p = r
    · subst hpr
      exact Reachable.refl p
    · by_cases hadj : ((symplecticGraph m K)ᶜ).Adj p r
      · exact hadj.reachable
      · let Hp := (symplecticForm m K).orthogonal p.submodule
        let Hr := (symplecticForm m K).orthogonal r.submodule
        have hHp_ne : Hp ≠ ⊤ := fun htop ↦ by
          have hdim := finrank_symplecticOrthogonal p.submodule
          change Module.finrank K Hp = 2 * m - Module.finrank K p.submodule at hdim
          rw [htop, finrank_top, Module.finrank_fin_fun, p.finrank_submodule] at hdim
          omega
        have hHr_ne : Hr ≠ ⊤ := fun htop ↦ by
          have hdim := finrank_symplecticOrthogonal r.submodule
          change Module.finrank K Hr = 2 * m - Module.finrank K r.submodule at hdim
          rw [htop, finrank_top, Module.finrank_fin_fun, r.finrank_submodule] at hdim
          omega
        obtain ⟨a, ha⟩ : ∃ a : Fin (2 * m) → K, a ∉ Hp := by
          by_contra h
          push Not at h
          exact hHp_ne (eq_top_iff.mpr fun v _ ↦ h v)
        obtain ⟨b, hb⟩ : ∃ b : Fin (2 * m) → K, b ∉ Hr := by
          by_contra h
          push Not at h
          exact hHr_ne (eq_top_iff.mpr fun v _ ↦ h v)
        have hex : ∃ w : Fin (2 * m) → K, w ∉ Hp ∧ w ∉ Hr := by
          by_cases ha_r : a ∉ Hr
          · exact ⟨a, ha, ha_r⟩
          · by_cases hb_p : b ∉ Hp
            · exact ⟨b, hb_p, hb⟩
            · refine ⟨a + b, fun hap ↦ ha ?_, fun hbr ↦ hb ?_⟩
              · have hb_mem : b ∈ Hp := by simpa using hb_p
                simpa using Hp.sub_mem hap hb_mem
              · have ha_mem : a ∈ Hr := by simpa using ha_r
                simpa using Hr.sub_mem hbr ha_mem
        obtain ⟨w, hw_p, hw_r⟩ := hex
        have hw0 : w ≠ 0 := fun h ↦ hw_p (h ▸ Hp.zero_mem)
        let x := Projectivization.mk K w hw0
        have hw_p' : symplecticForm m K p.rep w ≠ 0 :=
          fun h ↦ hw_p (mem_symplecticOrthogonal_submodule_iff.mpr h)
        have hw_r' : symplecticForm m K r.rep w ≠ 0 :=
          fun h ↦ hw_r (mem_symplecticOrthogonal_submodule_iff.mpr h)
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K w hw0
        have hpx : ((symplecticGraph m K)ᶜ).Adj p x := by
          rw [compl_symplecticGraph_adj, ← hc, Units.smul_def, LinearMap.map_smul, smul_eq_mul]
          exact mul_ne_zero c.ne_zero hw_p'
        have hxr : ((symplecticGraph m K)ᶜ).Adj x r := by
          rw [adj_comm, compl_symplecticGraph_adj, ← hc, Units.smul_def, LinearMap.map_smul,
            smul_eq_mul]
          exact mul_ne_zero c.ne_zero hw_r'
        exact hpx.reachable.trans hxr.reachable

end CardinalityAndSRG

section ConcreteRealizations

/-- Over `ZMod 3` with `m = 1`, `(symplecticGraph 1 (ZMod 3))ᶜ` is strongly regular with
parameters `(4, 3, 2, 2)`. -/
theorem isSRGWith_compl_symplecticGraph_one_zmod3 :
    ((symplecticGraph 1 (ZMod 3))ᶜ).IsSRGWith 4 3 2 2 := by
  have h := isSRGWith_compl_symplecticGraph (m := 1) (K := ZMod 3) (by decide)
  rw [ZMod.card] at h
  norm_num at h
  exact h

private theorem symplecticGraph_one_zmod3_witness :
    Nontrivial (ℙ (ZMod 3) (Fin (2 * 1) → ZMod 3)) ∧
    symplecticGraph 1 (ZMod 3) = ⊥ ∧
    ¬ (symplecticGraph 1 (ZMod 3)).Connected ∧
    ((symplecticGraph 1 (ZMod 3))ᶜ).IsSRGWith 4 3 2 2 ∧
    ((symplecticGraph 1 (ZMod 3))ᶜ).Connected := by
  have hcard : Fintype.card (ℙ (ZMod 3) (Fin (2 * 1) → ZMod 3)) = 4 := by
    rw [card_projectivization_fin_mul_two, ZMod.card]
    norm_num
  have hnt : Nontrivial (ℙ (ZMod 3) (Fin (2 * 1) → ZMod 3)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnotconn : ¬ (symplecticGraph 1 (ZMod 3)).Connected := by
    rw [symplecticGraph_one_eq_bot]
    exact not_connected_bot
  exact ⟨hnt, symplecticGraph_one_eq_bot (ZMod 3), hnotconn,
    isSRGWith_compl_symplecticGraph_one_zmod3,
    compl_symplecticGraph_connected (m := 1) (K := ZMod 3) (by decide)⟩

/-- Over `ZMod 3` with `m = 2`, `symplecticGraph 2 (ZMod 3)` is strongly regular with parameters
`(40, 12, 2, 4)`. -/
theorem isSRGWith_symplecticGraph_two_zmod3 :
    (symplecticGraph 2 (ZMod 3)).IsSRGWith 40 12 2 4 := by
  have h := isSRGWith_symplecticGraph (m := 2) (K := ZMod 3) (by decide)
  rw [ZMod.card] at h
  norm_num at h
  exact h

/-- Over `ZMod 3` with `m = 2`, `(symplecticGraph 2 (ZMod 3))ᶜ` is strongly regular with
parameters `(40, 27, 18, 18)`. -/
theorem isSRGWith_compl_symplecticGraph_two_zmod3 :
    ((symplecticGraph 2 (ZMod 3))ᶜ).IsSRGWith 40 27 18 18 := by
  have h := isSRGWith_compl_symplecticGraph (m := 2) (K := ZMod 3) (by decide)
  rw [ZMod.card] at h
  norm_num at h
  exact h

private theorem symplecticGraph_two_zmod3_witness :
    Nontrivial (ℙ (ZMod 3) (Fin (2 * 2) → ZMod 3)) ∧
    (symplecticGraph 2 (ZMod 3)).IsSRGWith 40 12 2 4 ∧
    ((symplecticGraph 2 (ZMod 3))ᶜ).IsSRGWith 40 27 18 18 ∧
    (symplecticGraph 2 (ZMod 3)).Connected ∧
    ((symplecticGraph 2 (ZMod 3))ᶜ).Connected := by
  have hcard : Fintype.card (ℙ (ZMod 3) (Fin (2 * 2) → ZMod 3)) = 40 := by
    rw [card_projectivization_fin_mul_two, ZMod.card]
    norm_num
  exact ⟨Fintype.one_lt_card_iff_nontrivial.mp (by omega),
    isSRGWith_symplecticGraph_two_zmod3,
    isSRGWith_compl_symplecticGraph_two_zmod3,
    symplecticGraph_connected (m := 2) (K := ZMod 3) (by decide),
    compl_symplecticGraph_connected (m := 2) (K := ZMod 3) (by decide)⟩

/-- Over `ZMod 2` with `m = 2`, `symplecticGraph 2 (ZMod 2)` is strongly regular with parameters
`(15, 6, 1, 3)`. -/
theorem isSRGWith_symplecticGraph_two_zmod2 :
    (symplecticGraph 2 (ZMod 2)).IsSRGWith 15 6 1 3 := by
  have h := isSRGWith_symplecticGraph (m := 2) (K := ZMod 2) (by decide)
  rw [ZMod.card] at h
  norm_num at h
  exact h

/-- Over `ZMod 2` with `m = 2`, `(symplecticGraph 2 (ZMod 2))ᶜ` is strongly regular with
parameters `(15, 8, 4, 4)`. -/
theorem isSRGWith_compl_symplecticGraph_two_zmod2 :
    ((symplecticGraph 2 (ZMod 2))ᶜ).IsSRGWith 15 8 4 4 := by
  have h := isSRGWith_compl_symplecticGraph (m := 2) (K := ZMod 2) (by decide)
  rw [ZMod.card] at h
  norm_num at h
  exact h

private theorem symplecticGraph_two_zmod2_witness :
    Nontrivial (ℙ (ZMod 2) (Fin (2 * 2) → ZMod 2)) ∧
    (symplecticGraph 2 (ZMod 2)).IsSRGWith 15 6 1 3 ∧
    ((symplecticGraph 2 (ZMod 2))ᶜ).IsSRGWith 15 8 4 4 ∧
    (symplecticGraph 2 (ZMod 2)).Connected ∧
    ((symplecticGraph 2 (ZMod 2))ᶜ).Connected := by
  have hcard : Fintype.card (ℙ (ZMod 2) (Fin (2 * 2) → ZMod 2)) = 15 := by
    rw [card_projectivization_fin_mul_two, ZMod.card]
    norm_num
  exact ⟨Fintype.one_lt_card_iff_nontrivial.mp (by omega),
    isSRGWith_symplecticGraph_two_zmod2,
    isSRGWith_compl_symplecticGraph_two_zmod2,
    symplecticGraph_connected (m := 2) (K := ZMod 2) (by decide),
    compl_symplecticGraph_connected (m := 2) (K := ZMod 2) (by decide)⟩

end ConcreteRealizations

end PaperLib.SimpleGraph
