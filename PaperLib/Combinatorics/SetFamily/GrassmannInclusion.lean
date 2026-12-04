/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.GrassmannIncidence

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Grassmann Step-One Inclusion Eigenvalues and Bipartite Expander Mixing

This module extends the Grassmann spectral framework (`GrassmannSpace` and `GrassmannIncidence`)
under standard Lean axioms to the adjacent step-one inclusion operator $W_{k, k + 1}^{\top} =
D_{k, k + 1} : \mathbb{R}^{\binom{V}{k}_q} \to \mathbb{R}^{\binom{V}{k + 1}_q}$ and its adjoint
$W_{k, k + 1} = U_{k + 1, k}$ without requiring $2(k + 1) \le \dim_F V$ (covering in particular
the middle layer $k = n$ in $(2n + 1)$-dimensional vector spaces):

1. **Inclusion-Gram eigenvalues and norm-square expansion (`PaperLib.Submodule`)**:
   invariance of `Grassmann.inclSubspace F V k m` under `inclOpAdj k (k + 1) ∘ inclOp k (k + 1)`,
   the exact eigenvalue of `inclOpAdj k (k + 1) ∘ inclOp k (k + 1)` on `harmonicSubspace F V k i`
   for $i \le k$ and $i + k \le \dim_F V$, and the Parseval norm-square expansion of
   `‖inclOp F V k (k + 1) v‖ ^ 2`.
2. **Eigenvalue monotonicity and degree variance (`PaperLib.Submodule`)**:
   monotonicity of the nontrivial eigenvalues ($1 \le i \le k$) against the $i = 1$ eigenvalue
   $q \binom{k}{1}_q \binom{\dim_F V - k - 1}{1}_q$, the resulting spectral upper bound on
   `‖inclOp F V k (k + 1) (sliceIndicator k 𝒜)‖ ^ 2`, double counting for $(k + 1)$-superset
   degrees, and the second-moment bound on `∑ B, (Nat.card {A ∈ 𝒜 | A ≤ B}) ^ 2`.
3. **Bipartite expander mixing for $(k, k + 1)$-flags (`PaperLib.Submodule`)**:
   exact pair-count identity `natCard_incl_pairs_eq` and the bipartite expander mixing inequality
   `abs_natCard_incl_sub_le` bounding
   `||{(A, B) ∈ 𝒜 × ℬ | A ≤ B}| - [k + 1]_q |𝒜| |ℬ| / \binom{\dim_F V}{k}_q|`.

## Main results

- `PaperLib.Submodule.inclOpAdj_succ_comp_inclOp_succ_mem_inclSubspace`
- `PaperLib.Submodule.inclOpAdj_succ_comp_inclOp_succ_apply_of_mem_harmonicSubspace`
- `PaperLib.Submodule.norm_sq_inclOp_succ_eq_sum_harmonicProj`
- `PaperLib.Submodule.inclOp_succ_eigenvalue_le`
- `PaperLib.Submodule.norm_sq_inclOp_succ_sub_harmonicProj_zero_le`
- `PaperLib.Submodule.norm_sq_inclOp_succ_le`
- `PaperLib.Submodule.inclOp_sliceIndicator_apply`
- `PaperLib.Submodule.sum_sq_subspaceDeg_succ_le`
- `PaperLib.Submodule.sum_subspaceDeg_succ_eq`
- `PaperLib.Submodule.natCard_incl_pairs_eq`
- `PaperLib.Submodule.abs_natCard_incl_sub_le`

## References

* C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches* (2016), Cambridge
  University Press, Ch. 9 (The Grassmann Scheme), ISBN 978-1-107-12844-6.
-/

public section

namespace PaperLib

section PrivateHelpers

open Finset
open scoped RealInnerProductSpace

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma space_sum_apply {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} {k : ℕ} (s : Finset ι) (v : ι → Grassmann.Space F V k)
    (A : Grassmann.Slice F V k) : (∑ j ∈ s, v j) A = ∑ j ∈ s, v j A := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hj ih => simp [hj, ih]

private lemma qBinom_one_right_add_eq {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    qBinom q (a + b) 1 = qBinom q a 1 + q ^ a * qBinom q b 1 := by
  simp only [qBinom_one_right, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ pow_add q a j

private lemma natCast_qBinom_one_right_sub {q n a : ℕ} (ha : a ≤ n) :
    (qBinom q n 1 : ℝ) - (qBinom q a 1 : ℝ) = (q : ℝ) ^ a * (qBinom q (n - a) 1 : ℝ) := by
  have h := qBinom_one_right_add_eq (q : ℝ) a (n - a)
  rw [Nat.add_sub_of_le ha] at h
  linarith

private lemma symmetric_eigenvalue_of_sub_mem {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k m : ℕ}
    {T : Grassmann.Space F V k →ₗ[ℝ] Grassmann.Space F V k} (hSymm : T.IsSymmetric)
    (hInv : ∀ w ∈ Grassmann.inclSubspace F V k m, T w ∈ Grassmann.inclSubspace F V k m)
    {g : Grassmann.Space F V k} (hg_orth : g ∈ (Grassmann.inclSubspace F V k m)ᗮ) {c : ℝ}
    (hsub : T g - c • g ∈ Grassmann.inclSubspace F V k m) : T g = c • g := by
  have hTg_orth : T g ∈ (Grassmann.inclSubspace F V k m)ᗮ := fun w hw ↦ by
    rw [← hSymm w g]
    exact hg_orth (T w) (hInv w hw)
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp
    (Submodule.sub_mem _ hTg_orth (Submodule.smul_mem _ c hg_orth) _ hsub))

private lemma natCard_slice_le_succ {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} (A : Grassmann.Slice F V k) :
    Nat.card {B : Grassmann.Slice F V (k + 1) // A.1 ≤ B.1} =
      qBinom (Nat.card F) (Module.finrank F V - k) 1 := by
  have hcnt := Grassmann.natCard_slice_le_and_disjoint (F := F) (V := V) (b := k + 1)
    (Nat.le_succ k) A.2 (finrank_bot F V) disjoint_bot_right
  have hbij : Nat.card {B : Grassmann.Slice F V (k + 1) // A.1 ≤ B.1} =
      Nat.card {B : Grassmann.Slice F V (k + 1) //
        A.1 ≤ B.1 ∧ Disjoint B.1 (⊥ : Submodule F V)} :=
    Nat.card_congr
      { toFun := fun B ↦ ⟨B.1, B.2, disjoint_bot_right⟩
        invFun := fun B ↦ ⟨B.1, B.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, hcnt]
  simp

private lemma natCard_slice_le_sub {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) (m : ℕ) :
    Nat.card {J : Grassmann.Slice F V m // J.1 ≤ U} =
      qBinom (Nat.card F) (Module.finrank F U) m := by
  classical
  have hsum := Submodule.sum_subspaceDeg_slice (F := F) (V := V)
    (ℱ := ({U} : Set (Submodule F V))) (k := Module.finrank F U) (d := m)
    fun _ hA ↦ by rw [Set.mem_singleton_iff.mp hA]
  have hdeg : ∀ S : Grassmann.Slice F V m,
      Submodule.subspaceDeg ({U} : Set (Submodule F V)) S.1 = if S.1 ≤ U then 1 else 0 :=
    fun S ↦ by
      rw [Submodule.subspaceDeg_def]
      by_cases hSU : S.1 ≤ U
      · let _ : Unique {A : Submodule F V // A ∈ ({U} : Set (Submodule F V)) ∧ S.1 ≤ A} :=
          { default := ⟨U, Set.mem_singleton U, hSU⟩
            uniq := fun A ↦ Subtype.ext (Set.mem_singleton_iff.mp A.2.1) }
        simp only [hSU, ↓reduceIte, Nat.card_unique]
      · have hempty : IsEmpty {A : Submodule F V //
            A ∈ ({U} : Set (Submodule F V)) ∧ S.1 ≤ A} :=
          ⟨fun A ↦ hSU ((Set.mem_singleton_iff.mp A.2.1) ▸ A.2.2)⟩
        simp only [hSU, ↓reduceIte, Nat.card_eq_zero.mpr (Or.inl hempty)]
  have hcard1 : Nat.card ({U} : Set (Submodule F V)) = 1 := by
    let _ : Unique ↥({U} : Set (Submodule F V)) :=
      { default := ⟨U, Set.mem_singleton U⟩
        uniq := fun A ↦ Subtype.ext (Set.mem_singleton_iff.mp A.2) }
    exact Nat.card_unique
  simp_rw [hdeg, hcard1, mul_one] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    card_filter_univ_eq_natCard] at hsum
  exact hsum

private lemma natCard_slice_le_of_succ {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} (B : Grassmann.Slice F V (k + 1)) :
    Nat.card {A : Grassmann.Slice F V k // A.1 ≤ B.1} = qBinom (Nat.card F) (k + 1) 1 := by
  rw [natCard_slice_le_sub B.1 k, B.2,
    ← qBinom_symm (Nat.card F) (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]

private lemma natCard_slice_sup_le_succ {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k m : ℕ} (A : Grassmann.Slice F V k) (I : Grassmann.Slice F V (m + 1)) :
    (Nat.card {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} : ℝ) =
      ((qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) -
        (qBinom (Nat.card F) (m + 1) 1 : ℝ)) *
          (@ite ℝ (I.1 ≤ A.1) (Classical.propDecidable _) 1 0) +
        ∑ J : Grassmann.Slice F V m,
          @ite ℝ (J.1 ≤ I.1 ∧ J.1 ≤ A.1) (Classical.propDecidable _) 1 0 := by
  classical
  set u := Module.finrank F ↥(A.1 ⊓ I.1)
  have hu_le : u ≤ m + 1 := I.2 ▸ Submodule.finrank_mono inf_le_right
  have hJ : (∑ J : Grassmann.Slice F V m,
      @ite ℝ (J.1 ≤ I.1 ∧ J.1 ≤ A.1) (Classical.propDecidable _) 1 0) =
      (qBinom (Nat.card F) u m : ℝ) := by
    have hsplit : (∑ J : Grassmann.Slice F V m,
        @ite ℝ (J.1 ≤ I.1 ∧ J.1 ≤ A.1) (Classical.propDecidable _) 1 0) =
        ∑ J : Grassmann.Slice F V m, if J.1 ≤ I.1 ∧ J.1 ≤ A.1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> rfl
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_univ_eq_natCard]
    have hbij : Nat.card {J : Grassmann.Slice F V m // J.1 ≤ I.1 ∧ J.1 ≤ A.1} =
        Nat.card {J : Grassmann.Slice F V m // J.1 ≤ A.1 ⊓ I.1} :=
      Nat.card_congr
        { toFun := fun J ↦ ⟨J.1, le_inf J.2.2 J.2.1⟩
          invFun := fun J ↦ ⟨J.1, (le_inf_iff.mp J.2).2, (le_inf_iff.mp J.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij, natCard_slice_le_sub (A.1 ⊓ I.1) m, qBinom_natCast]
  rw [hJ]
  by_cases hIA : I.1 ≤ A.1
  · have hu_eq : u = m + 1 := by
      dsimp only [u]
      rw [inf_eq_right.mpr hIA, I.2]
    have hsup_eq : A.1 ⊔ I.1 = A.1 := sup_eq_left.mpr hIA
    have hcard : Nat.card {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} =
        qBinom (Nat.card F) (Module.finrank F V - k) 1 := by
      rw [hsup_eq, natCard_slice_le_succ A]
    rw [hcard, qBinom_natCast, hu_eq, ← qBinom_symm (Nat.card F : ℝ) (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    simp only [hIA, ↓reduceIte, mul_one]
    ring
  · have hu_lt : u < m + 1 := by
      refine lt_of_le_of_ne hu_le fun heq ↦ hIA ?_
      have hinf_eq : A.1 ⊓ I.1 = I.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by dsimp only [u] at heq; rw [heq, I.2])
      exact hinf_eq ▸ inf_le_left
    have hsup_dim : Module.finrank F ↥(A.1 ⊔ I.1) = k + (m + 1) - u := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A.1 I.1
      rw [A.2, I.2] at hgrass
      change _ + u = k + (m + 1) at hgrass
      omega
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu_lt) with hum | hum
    · have hdim1 : Module.finrank F ↥(A.1 ⊔ I.1) = k + 1 := by rw [hsup_dim, hum]; omega
      let B₀ : {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} :=
        ⟨⟨A.1 ⊔ I.1, hdim1⟩, le_rfl⟩
      have huniq : ∀ B : {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1}, B = B₀ :=
        fun B ↦ Subtype.ext (Subtype.ext
          (Submodule.eq_of_le_of_finrank_eq B.2 (by rw [B.1.2, hdim1])).symm)
      have : Fintype {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} := Fintype.ofFinite _
      have hcard1 : Nat.card {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        exact ⟨B₀, huniq⟩
      rw [hcard1, hum, qBinom_self]
      simp [hIA]
    · have hempty : IsEmpty {B : Grassmann.Slice F V (k + 1) // A.1 ⊔ I.1 ≤ B.1} := ⟨fun B ↦ by
        have hle := Submodule.finrank_mono B.2
        rw [B.1.2, hsup_dim] at hle
        omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), qBinom_eq_zero_of_lt _ hum]
      simp [hIA]

private lemma inclOpAdj_succ_comp_inclOp_succ_zero {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ)
    (f : Grassmann.Space F V 0) :
    Grassmann.inclOpAdj F V k (k + 1)
        (Grassmann.inclOp F V k (k + 1) (Grassmann.inclOp F V 0 k f)) =
      ((qBinom (Nat.card F) (k + 1) 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ)) •
        Grassmann.inclOp F V 0 k f := by
  rw [Grassmann.inclOp_comp_inclOp F V (Nat.zero_le k), map_smul]
  simp only [Nat.sub_zero]
  rw [show qBinom (Nat.card F : ℝ) (k + 1) k = qBinom (Nat.card F : ℝ) (k + 1) 1 from by
    rw [← qBinom_symm (Nat.card F : ℝ) (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]]
  ext A
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Grassmann.inclOpAdj_apply,
    Grassmann.inclOp_zero_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard,
    natCard_slice_le_succ A, qBinom_natCast]
  ring

private lemma inclOpAdj_succ_comp_inclOp_succ_aux {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k m : ℕ)
    (f : Grassmann.Space F V (m + 1)) :
    Grassmann.inclOpAdj F V k (k + 1) (Grassmann.inclOp F V (m + 1) (k + 1) f) =
      ((qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) -
        (qBinom (Nat.card F) (m + 1) 1 : ℝ)) • Grassmann.inclOp F V (m + 1) k f +
        Grassmann.inclOp F V m k (Grassmann.inclOpAdj F V m (m + 1) f) := by
  classical
  ext A
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Grassmann.inclOpAdj_apply]
  have hswap : ∀ B : Grassmann.Slice F V (k + 1),
      @ite ℝ (A.1 ≤ B.1) (Classical.propDecidable _)
          (Grassmann.inclOp F V (m + 1) (k + 1) f B) 0 =
        ∑ I : Grassmann.Slice F V (m + 1), if A.1 ⊔ I.1 ≤ B.1 then f I else 0 := fun B ↦ by
    rw [Grassmann.inclOp_apply]
    by_cases hAB : A.1 ≤ B.1
    · simp only [hAB, ↓reduceIte]
      exact Finset.sum_congr rfl fun I _ ↦ by
        by_cases hIB : I.1 ≤ B.1 <;> simp [hAB, hIB, sup_le_iff]
    · simp only [hAB, ↓reduceIte]
      exact (Finset.sum_eq_zero fun I _ ↦ by
        simp [show ¬ A.1 ⊔ I.1 ≤ B.1 from fun h ↦ hAB (le_sup_left.trans h)]).symm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hterm : ∀ I : Grassmann.Slice F V (m + 1),
      (∑ B : Grassmann.Slice F V (k + 1), if A.1 ⊔ I.1 ≤ B.1 then f I else 0) =
        (((qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) -
          (qBinom (Nat.card F) (m + 1) 1 : ℝ)) *
            (@ite ℝ (I.1 ≤ A.1) (Classical.propDecidable _) 1 0) +
          ∑ J : Grassmann.Slice F V m,
            @ite ℝ (J.1 ≤ I.1 ∧ J.1 ≤ A.1) (Classical.propDecidable _) 1 0) * f I := fun I ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard,
      natCard_slice_sup_le_succ]
  simp_rw [hterm, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Grassmann.inclOp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hIA : I.1 ≤ A.1 <;> simp [hIA]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Grassmann.inclOp_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hJA : J.1 ≤ A.1
    · simp only [hJA, ↓reduceIte, Grassmann.inclOpAdj_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hJI : J.1 ≤ I.1 <;> simp [hJI]
    · simp only [hJA, ↓reduceIte]
      exact Finset.sum_eq_zero fun I _ ↦ by simp

private lemma inclOpAdj_succ_comp_inclOp_succ_succ {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k m : ℕ} (hm : m + 1 ≤ k)
    (f : Grassmann.Space F V (m + 1)) :
    Grassmann.inclOpAdj F V k (k + 1)
        (Grassmann.inclOp F V k (k + 1) (Grassmann.inclOp F V (m + 1) k f)) =
      ((qBinom (Nat.card F) (k + 1 - (m + 1)) 1 : ℝ) *
        ((qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) -
          (qBinom (Nat.card F) (m + 1) 1 : ℝ))) • Grassmann.inclOp F V (m + 1) k f +
        (qBinom (Nat.card F) (k + 1 - (m + 1)) 1 : ℝ) •
          Grassmann.inclOp F V m k (Grassmann.inclOpAdj F V m (m + 1) f) := by
  rw [Grassmann.inclOp_comp_inclOp F V hm, map_smul, inclOpAdj_succ_comp_inclOp_succ_aux,
    smul_add, smul_smul, ← qBinom_symm (Nat.card F : ℝ) (by omega : 1 ≤ k + 1 - (m + 1)),
    show k + 1 - (m + 1) - 1 = k - (m + 1) by omega]

end PrivateHelpers

namespace Submodule

open Finset
open scoped RealInnerProductSpace

section SpectralAndMixing

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- The step-one inclusion-Gram operator `inclOpAdj F V k (k + 1) ∘ inclOp F V k (k + 1)`
preserves every lower inclusion subspace `Grassmann.inclSubspace F V k m` (`m ≤ k`). -/
theorem inclOpAdj_succ_comp_inclOp_succ_mem_inclSubspace {k m : ℕ} (hmk : m ≤ k)
    {w : Grassmann.Space F V k} (hw : w ∈ Grassmann.inclSubspace F V k m) :
    Grassmann.inclOpAdj F V k (k + 1) (Grassmann.inclOp F V k (k + 1) w) ∈
      Grassmann.inclSubspace F V k m := by
  obtain ⟨f, rfl⟩ := hw
  cases m with
  | zero =>
    rw [inclOpAdj_succ_comp_inclOp_succ_zero]
    exact _root_.Submodule.smul_mem _ _ ⟨f, rfl⟩
  | succ r =>
    rw [inclOpAdj_succ_comp_inclOp_succ_succ hmk]
    exact _root_.Submodule.add_mem _
      (_root_.Submodule.smul_mem _ _ ⟨f, rfl⟩)
      (_root_.Submodule.smul_mem _ _
        (Grassmann.inclSubspace_mono (Nat.le_succ r) hmk ⟨Grassmann.inclOpAdj F V r (r +
          1) f, rfl⟩))

/-- Exact eigenvalue of the step-one inclusion-Gram operator
`inclOpAdj F V k (k + 1) ∘ inclOp F V k (k + 1)` on `Grassmann.harmonicSubspace F V k i`
for `i ≤ k` and `i + k ≤ Module.finrank F V`. -/
theorem inclOpAdj_succ_comp_inclOp_succ_apply_of_mem_harmonicSubspace {k i : ℕ}
    (hik : i ≤ k) (hiv : i + k ≤ Module.finrank F V) {g : Grassmann.Space F V k}
    (hg : g ∈ Grassmann.harmonicSubspace F V k i) :
    Grassmann.inclOpAdj F V k (k + 1) (Grassmann.inclOp F V k (k + 1) g) =
      ((Nat.card F : ℝ) ^ i *
        (qBinom (Nat.card F) (k + 1 - i) 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k - i) 1 : ℝ)) • g := by
  cases i with
  | zero =>
    obtain ⟨f, rfl⟩ := hg
    rw [inclOpAdj_succ_comp_inclOp_succ_zero]
    simp
  | succ m =>
    obtain ⟨⟨f, rfl⟩, hg_orth⟩ := hg
    let T : Grassmann.Space F V k →ₗ[ℝ] Grassmann.Space F V k :=
      (Grassmann.inclOpAdj F V k (k + 1)).comp (Grassmann.inclOp F V k (k + 1))
    have hSymm : T.IsSymmetric := fun x y ↦ by
      simp only [T, LinearMap.comp_apply]
      rw [real_inner_comm, ← Grassmann.inner_inclOp_eq_inner_inclOpAdj, real_inner_comm,
        ← Grassmann.inner_inclOp_eq_inner_inclOpAdj]
    have hInv : ∀ w ∈ Grassmann.inclSubspace F V k m,
        T w ∈ Grassmann.inclSubspace F V k m := fun w hw ↦
      inclOpAdj_succ_comp_inclOp_succ_mem_inclSubspace (Nat.le_of_succ_le hik) hw
    let c : ℝ := (qBinom (Nat.card F) (k + 1 - (m + 1)) 1 : ℝ) *
      ((qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) -
        (qBinom (Nat.card F) (m + 1) 1 : ℝ))
    have hsub : T (Grassmann.inclOp F V (m + 1) k f) - c • Grassmann.inclOp F V (m + 1) k f ∈
        Grassmann.inclSubspace F V k m := by
      simp only [T, LinearMap.comp_apply, inclOpAdj_succ_comp_inclOp_succ_succ hik, c,
        add_sub_cancel_left]
      exact _root_.Submodule.smul_mem _ _ ⟨Grassmann.inclOpAdj F V m (m + 1) f, rfl⟩
    have heig := symmetric_eigenvalue_of_sub_mem hSymm hInv hg_orth hsub
    change Grassmann.inclOpAdj F V k (k + 1)
      (Grassmann.inclOp F V k (k + 1) (Grassmann.inclOp F V (m + 1) k f)) = _
    rw [show Grassmann.inclOpAdj F V k (k + 1)
      (Grassmann.inclOp F V k (k + 1) (Grassmann.inclOp F V (m + 1) k f)) =
      T (Grassmann.inclOp F V (m + 1) k f) from rfl, heig]
    congr 1
    dsimp only [c]
    rw [natCast_qBinom_one_right_sub (by omega : m + 1 ≤ Module.finrank F V - k)]
    ring

/-- Spectral expansion of `‖Grassmann.inclOp F V k (k + 1) v‖ ^ 2` across harmonic
projections when `2 * k ≤ Module.finrank F V`. -/
theorem norm_sq_inclOp_succ_eq_sum_harmonicProj {k : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (v : Grassmann.Space F V k) :
    ‖Grassmann.inclOp F V k (k + 1) v‖ ^ 2 =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.card F : ℝ) ^ i * (qBinom (Nat.card F) (k + 1 - i) 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k - i) 1 : ℝ) *
          ‖Grassmann.harmonicProj k i v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Grassmann.inner_inclOp_eq_inner_inclOpAdj, real_inner_comm]
  conv_lhs => rw [← Grassmann.sum_harmonicProj_eq k v]
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inclOpAdj_succ_comp_inclOp_succ_apply_of_mem_harmonicSubspace hik
        (by omega : i + k ≤ Module.finrank F V) (Grassmann.harmonicProj_mem k i v),
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  · intro j hj hji
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [inclOpAdj_succ_comp_inclOp_succ_apply_of_mem_harmonicSubspace hik
        (by omega : i + k ≤ Module.finrank F V) (Grassmann.harmonicProj_mem k i v),
      inner_smul_left, conj_trivial,
      Grassmann.harmonicSubspace_orthogonal hik hjk (Ne.symm hji)
        (Grassmann.harmonicProj_mem k i v) (Grassmann.harmonicProj_mem k j v), mul_zero]
  · intro h
    exact absurd hi h

/-- Nontrivial step-one inclusion eigenvalues (`1 ≤ i ≤ k`) are maximized at `i = 1`. -/
theorem inclOp_succ_eigenvalue_le {q k v i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i)
    (hik : i ≤ k) (hkv : k + 1 ≤ v) (hiv : i + k ≤ v) :
    (q : ℝ) ^ i * (qBinom q (k + 1 - i) 1 : ℝ) * (qBinom q (v - k - i) 1 : ℝ) ≤
      (q : ℝ) * (qBinom q k 1 : ℝ) * (qBinom q (v - k - 1) 1 : ℝ) := by
  have h1vk : 1 ≤ v - k := Nat.le_sub_of_add_le' hkv
  have hnat : q ^ i * qBinom q (k + 1 - i) 1 * qBinom q (v - k - i) 1 ≤
      q * qBinom q k 1 * qBinom q (v - k - 1) 1 := by
    have hqm1_pos : 0 < (q - 1) ^ 2 := sq_pos_of_pos (Nat.sub_pos_of_lt hq)
    apply Nat.le_of_mul_le_mul_right _ hqm1_pos
    have hlhs : q ^ i * qBinom q (k + 1 - i) 1 * qBinom q (v - k - i) 1 * (q - 1) ^ 2 =
        q ^ i * (q ^ (k + 1 - i) - 1) * (q ^ (v - k - i) - 1) := by
      calc q ^ i * qBinom q (k + 1 - i) 1 * qBinom q (v - k - i) 1 * (q - 1) ^ 2
          = q ^ i * (qBinom q (k + 1 - i) 1 * (q - 1)) *
              (qBinom q (v - k - i) 1 * (q - 1)) := by ring
        _ = q ^ i * (q ^ (k + 1 - i) - 1) * (q ^ (v - k - i) - 1) := by
            rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
    have hrhs : q * qBinom q k 1 * qBinom q (v - k - 1) 1 * (q - 1) ^ 2 =
        q * (q ^ k - 1) * (q ^ (v - k - 1) - 1) := by
      calc q * qBinom q k 1 * qBinom q (v - k - 1) 1 * (q - 1) ^ 2
          = q * (qBinom q k 1 * (q - 1)) * (qBinom q (v - k - 1) 1 * (q - 1)) := by ring
        _ = q * (q ^ k - 1) * (q ^ (v - k - 1) - 1) := by
            rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
    rw [hlhs, hrhs]
    have hq1 : 1 ≤ q := by omega
    zify [Nat.one_le_pow (k + 1 - i) q hq1, Nat.one_le_pow (v - k - i) q hq1,
      Nat.one_le_pow k q hq1, Nat.one_le_pow (v - k - 1) q hq1]
    set qZ : ℤ := (q : ℤ)
    have hL : qZ ^ i * (qZ ^ (k + 1 - i) - 1) * (qZ ^ (v - k - i) - 1) =
        qZ ^ (v + 1 - i) + qZ ^ i - (qZ ^ (k + 1) + qZ ^ (v - k)) := by
      have he1 : qZ ^ i * qZ ^ (k + 1 - i) = qZ ^ (k + 1) := by
        rw [← pow_add, show i + (k + 1 - i) = k + 1 by omega]
      have he2 : qZ ^ (k + 1) * qZ ^ (v - k - i) = qZ ^ (v + 1 - i) := by
        rw [← pow_add, show k + 1 + (v - k - i) = v + 1 - i by omega]
      have he3 : qZ ^ i * qZ ^ (v - k - i) = qZ ^ (v - k) := by
        rw [← pow_add, show i + (v - k - i) = v - k by omega]
      calc qZ ^ i * (qZ ^ (k + 1 - i) - 1) * (qZ ^ (v - k - i) - 1)
          = (qZ ^ i * qZ ^ (k + 1 - i) - qZ ^ i) * (qZ ^ (v - k - i) - 1) := by ring
        _ = qZ ^ (k + 1) * qZ ^ (v - k - i) - qZ ^ (k + 1) -
              qZ ^ i * qZ ^ (v - k - i) + qZ ^ i := by rw [he1]; ring
        _ = qZ ^ (v + 1 - i) + qZ ^ i - (qZ ^ (k + 1) + qZ ^ (v - k)) := by
            rw [he2, he3]; ring
    have hR : qZ * (qZ ^ k - 1) * (qZ ^ (v - k - 1) - 1) =
        qZ ^ v + qZ - (qZ ^ (k + 1) + qZ ^ (v - k)) := by
      have he1 : qZ * qZ ^ k = qZ ^ (k + 1) := (pow_succ' qZ k).symm
      have he2 : qZ ^ (k + 1) * qZ ^ (v - k - 1) = qZ ^ v := by
        rw [← pow_add, Nat.add_assoc, Nat.add_sub_of_le h1vk,
          Nat.add_sub_cancel' (Nat.le_of_succ_le hkv)]
      have he3 : qZ * qZ ^ (v - k - 1) = qZ ^ (v - k) := by
        rw [← pow_succ', Nat.sub_add_cancel h1vk]
      calc qZ * (qZ ^ k - 1) * (qZ ^ (v - k - 1) - 1)
          = (qZ * qZ ^ k - qZ) * (qZ ^ (v - k - 1) - 1) := by ring
        _ = qZ ^ (k + 1) * qZ ^ (v - k - 1) - qZ ^ (k + 1) -
              qZ * qZ ^ (v - k - 1) + qZ := by rw [he1]; ring
        _ = qZ ^ v + qZ - (qZ ^ (k + 1) + qZ ^ (v - k)) := by rw [he2, he3]; ring
    rw [hL, hR]
    have hpow1 : qZ ≤ qZ ^ (v + 1 - i) := by
      have hiv_le : i ≤ v := Nat.le_of_lt (lt_of_le_of_lt hik hkv)
      have : (1 : ℤ) * qZ ≤ qZ ^ (v - i) * qZ :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by omega : (1 : ℤ) ≤ qZ)) (by omega)
      rw [one_mul, ← pow_succ, show v - i + 1 = v + 1 - i by omega] at this
      exact this
    have hpow2 : 1 ≤ qZ ^ (i - 1) := one_le_pow₀ (by omega : (1 : ℤ) ≤ qZ)
    have hprod_nonneg : 0 ≤ (qZ ^ (v + 1 - i) - qZ) * (qZ ^ (i - 1) - 1) :=
      mul_nonneg (sub_nonneg.mpr hpow1) (sub_nonneg.mpr hpow2)
    have hid : (qZ ^ (v + 1 - i) - qZ) * (qZ ^ (i - 1) - 1) =
        qZ ^ v + qZ - (qZ ^ (v + 1 - i) + qZ ^ i) := by
      have hev : qZ ^ (v + 1 - i) * qZ ^ (i - 1) = qZ ^ v := by
        rw [← pow_add, show v + 1 - i + (i - 1) = v by omega]
      have hei : qZ * qZ ^ (i - 1) = qZ ^ i := by
        rw [← pow_succ', show i - 1 + 1 = i by omega]
      calc (qZ ^ (v + 1 - i) - qZ) * (qZ ^ (i - 1) - 1)
          = qZ ^ (v + 1 - i) * qZ ^ (i - 1) - qZ ^ (v + 1 - i) - qZ * qZ ^ (i - 1) + qZ := by
            ring
        _ = qZ ^ v + qZ - (qZ ^ (v + 1 - i) + qZ ^ i) := by rw [hev, hei]; ring
    linarith
  have hreal : ((q ^ i * qBinom q (k + 1 - i) 1 * qBinom q (v - k - i) 1 : ℕ) : ℝ) ≤
      ((q * qBinom q k 1 * qBinom q (v - k - 1) 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, qBinom_natCast] using hreal

/-- Spectral upper bound on
`‖Grassmann.inclOp F V k (k + 1) (u - Grassmann.harmonicProj k 0 u)‖ ^ 2`
for any `u : Grassmann.Space F V k` (`2 * k ≤ finrank F V`, `k + 1 ≤ finrank F V`). -/
theorem norm_sq_inclOp_succ_sub_harmonicProj_zero_le {k : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (hkv : k + 1 ≤ Module.finrank F V)
    (u : Grassmann.Space F V k) :
    ‖Grassmann.inclOp F V k (k + 1) (u - Grassmann.harmonicProj k 0 u)‖ ^ 2 ≤
      (Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ) * ‖u‖ ^ 2 := by
  have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  set u_perp := u - Grassmann.harmonicProj k 0 u
  have hp0 : Grassmann.harmonicProj k 0 u_perp = 0 := by
    rw [map_sub, Grassmann.harmonicProj_eq_of_mem (Nat.zero_le k) (Nat.zero_le k)
      (Grassmann.harmonicProj_mem k 0 u)]
    simp only [↓reduceIte, sub_self]
  have hpi : ∀ i ∈ Finset.Ico 1 (k + 1),
      Grassmann.harmonicProj k i u_perp = Grassmann.harmonicProj k i u := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [map_sub, Grassmann.harmonicProj_eq_of_mem hik (Nat.zero_le k)
      (Grassmann.harmonicProj_mem k 0 u), ite_eq_right (by omega), sub_zero]
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [norm_sq_inclOp_succ_eq_sum_harmonicProj h2k u_perp, hsplit,
    Finset.sum_insert (by simp), hp0, norm_zero, sq, mul_zero, mul_zero, zero_add]
  set lam1 : ℝ := (Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
    (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ)
  have hlam1_nonneg : 0 ≤ lam1 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (qBinom_nonneg (Nat.cast_nonneg _) _ _))
      (qBinom_nonneg (Nat.cast_nonneg _) _ _)
  calc ∑ i ∈ Finset.Ico 1 (k + 1),
        (Nat.card F : ℝ) ^ i * (qBinom (Nat.card F) (k + 1 - i) 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k - i) 1 : ℝ) *
          ‖Grassmann.harmonicProj k i u_perp‖ ^ 2
      ≤ ∑ i ∈ Finset.Ico 1 (k + 1), lam1 * ‖Grassmann.harmonicProj k i u‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
        rw [hpi i hi]
        exact mul_le_mul_of_nonneg_right
          (inclOp_succ_eigenvalue_le hq2 hi1 hik hkv (by omega)) (sq_nonneg _)
    _ = lam1 * ∑ i ∈ Finset.Ico 1 (k + 1), ‖Grassmann.harmonicProj k i u‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ lam1 * ∑ i ∈ Finset.range (k + 1), ‖Grassmann.harmonicProj k i u‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hlam1_nonneg
        rw [hsplit, Finset.sum_insert (by simp)]
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ = lam1 * ‖u‖ ^ 2 := by rw [← Grassmann.norm_sq_eq_sum_harmonicProj]

/-- Second-moment spectral upper bound for `Grassmann.inclOp F V k (k + 1)` on the indicator
vector `Grassmann.sliceIndicator k 𝒜` of a `k`-uniform subspace family `𝒜`. -/
theorem norm_sq_inclOp_succ_le {k : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (hkv : k + 1 ≤ Module.finrank F V)
    {𝒜 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = k) :
    ‖Grassmann.inclOp F V k (k + 1) (Grassmann.sliceIndicator k 𝒜)‖ ^ 2 ≤
      (qBinom (Nat.card F) (k + 1) 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) *
          (Nat.card 𝒜 : ℝ) ^ 2 / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) +
        (Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) := by
  have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  set u := Grassmann.sliceIndicator (F := F) (V := V) k 𝒜
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [norm_sq_inclOp_succ_eq_sum_harmonicProj h2k u, hsplit, Finset.sum_insert (by simp)]
  have h0 : (Nat.card F : ℝ) ^ 0 * (qBinom (Nat.card F) (k + 1 - 0) 1 : ℝ) *
      (qBinom (Nat.card F) (Module.finrank F V - k - 0) 1 : ℝ) *
      ‖Grassmann.harmonicProj k 0 u‖ ^ 2 =
      (qBinom (Nat.card F) (k + 1) 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) *
        (Nat.card 𝒜 : ℝ) ^ 2 / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [Grassmann.norm_sq_harmonicProj_zero (by omega) u, Grassmann.sum_sliceIndicator h𝒜]
    simp [mul_div_assoc']
  set lam1 : ℝ := (Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
    (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ)
  have hlam1_nonneg : 0 ≤ lam1 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (qBinom_nonneg (Nat.cast_nonneg _) _ _))
      (qBinom_nonneg (Nat.cast_nonneg _) _ _)
  have htail : ∑ i ∈ Finset.Ico 1 (k + 1),
      (Nat.card F : ℝ) ^ i * (qBinom (Nat.card F) (k + 1 - i) 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k - i) 1 : ℝ) *
        ‖Grassmann.harmonicProj k i u‖ ^ 2 ≤ lam1 * (Nat.card 𝒜 : ℝ) := by
    calc ∑ i ∈ Finset.Ico 1 (k + 1),
          (Nat.card F : ℝ) ^ i * (qBinom (Nat.card F) (k + 1 - i) 1 : ℝ) *
            (qBinom (Nat.card F) (Module.finrank F V - k - i) 1 : ℝ) *
            ‖Grassmann.harmonicProj k i u‖ ^ 2
        ≤ ∑ i ∈ Finset.Ico 1 (k + 1), lam1 * ‖Grassmann.harmonicProj k i u‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
          exact mul_le_mul_of_nonneg_right
            (inclOp_succ_eigenvalue_le hq2 hi1 hik hkv (by omega)) (sq_nonneg _)
      _ = lam1 * ∑ i ∈ Finset.Ico 1 (k + 1), ‖Grassmann.harmonicProj k i u‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ lam1 * ∑ i ∈ Finset.range (k + 1), ‖Grassmann.harmonicProj k i u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hlam1_nonneg
          rw [hsplit, Finset.sum_insert (by simp)]
          exact le_add_of_nonneg_left (sq_nonneg _)
      _ = lam1 * (Nat.card 𝒜 : ℝ) := by
          rw [← Grassmann.norm_sq_eq_sum_harmonicProj, Grassmann.norm_sq_sliceIndicator h𝒜]
  linarith

/-- Coordinate evaluation of `Grassmann.inclOp F V a b (Grassmann.sliceIndicator a 𝒜)` at
`B : Grassmann.Slice F V b`. -/
theorem inclOp_sliceIndicator_apply {a b : ℕ} {𝒜 : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a) (B : Grassmann.Slice F V b) :
    Grassmann.inclOp F V a b (Grassmann.sliceIndicator a 𝒜) B =
      (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) := by
  classical
  rw [Grassmann.inclOp_apply]
  have hterm : ∀ A : Grassmann.Slice F V a,
      @ite ℝ (A.1 ≤ B.1) (Classical.propDecidable _) (Grassmann.sliceIndicator a 𝒜 A) 0 =
        if A.1 ∈ 𝒜 ∧ A.1 ≤ B.1 then (1 : ℝ) else 0 := fun A ↦ by
    rw [Grassmann.sliceIndicator_apply]
    by_cases hAB : A.1 ≤ B.1 <;> by_cases hA : A.1 ∈ 𝒜 <;> simp [hAB, hA]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_univ_eq_natCard]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, h𝒜 y.1 y.2.1⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })

/-- Second-moment upper bound on `(k + 1)`-superset degrees of a `k`-uniform family `𝒜`. -/
theorem sum_sq_subspaceDeg_succ_le {k : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (hkv : k + 1 ≤ Module.finrank F V)
    {𝒜 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = k) :
    ∑ B : Grassmann.Slice F V (k + 1),
        (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) ^ 2 ≤
      (qBinom (Nat.card F) (k + 1) 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) *
          (Nat.card 𝒜 : ℝ) ^ 2 / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) +
        (Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) := by
  have hsq : ∑ B : Grassmann.Slice F V (k + 1),
      (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) ^ 2 =
      ‖Grassmann.inclOp F V k (k + 1) (Grassmann.sliceIndicator k 𝒜)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Grassmann.inner_space_eq]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [inclOp_sliceIndicator_apply h𝒜 B, sq]
  rw [hsq]
  exact norm_sq_inclOp_succ_le h2k hkv h𝒜

/-- First-moment double counting of `(k + 1)`-superset degrees for a `k`-uniform family `𝒜`. -/
theorem sum_subspaceDeg_succ_eq {k : ℕ} {𝒜 : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = k) :
    ∑ B : Grassmann.Slice F V (k + 1),
        (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) =
      (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) * (Nat.card 𝒜 : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype ↥𝒜 := Fintype.ofFinite ↥𝒜
  have hterm : ∀ B : Grassmann.Slice F V (k + 1),
      (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) =
        ∑ A : ↥𝒜, if A.1 ≤ B.1 then (1 : ℝ) else 0 := fun B ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_univ_eq_natCard]
    exact congr_arg Nat.cast (Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ A : ↥𝒜,
      (∑ B : Grassmann.Slice F V (k + 1), if A.1 ≤ B.1 then (1 : ℝ) else 0) =
        (qBinom (Nat.card F) (Module.finrank F V - k) 1 : ℝ) := fun A ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_univ_eq_natCard]
    let A' : Grassmann.Slice F V k := ⟨A.1, h𝒜 A.1 A.2⟩
    change (Nat.card {B : Grassmann.Slice F V (k + 1) // A'.1 ≤ B.1} : ℝ) = _
    rw [natCard_slice_le_succ A', qBinom_natCast]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_comm]

/-- Inner-product representation of the inclusion pair count `Nat.card {p : 𝒜 × ℬ // p.1.1 ≤ p.2.1}`
between uniform subspace families `𝒜` (of rank `a`) and `ℬ` (of rank `b`). -/
theorem natCard_incl_pairs_eq {a b : ℕ} {𝒜 ℬ : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a)
    (hℬ : ∀ B ∈ ℬ, Module.finrank F B = b) :
    ((Nat.card {p : 𝒜 × ℬ // p.1.1 ≤ p.2.1} : ℕ) : ℝ) =
      ⟪Grassmann.inclOp F V a b (Grassmann.sliceIndicator a 𝒜),
        Grassmann.sliceIndicator b ℬ⟫ := by
  classical
  rw [Grassmann.inner_space_eq]
  have hterm : ∀ B : Grassmann.Slice F V b,
      Grassmann.inclOp F V a b (Grassmann.sliceIndicator a 𝒜) B *
          Grassmann.sliceIndicator b ℬ B =
        if B.1 ∈ ℬ then (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) else 0 :=
      fun B ↦ by
    rw [inclOp_sliceIndicator_apply h𝒜 B, Grassmann.sliceIndicator_apply]
    by_cases hB : B.1 ∈ ℬ <;> simp [hB]
  simp_rw [hterm]
  have hswap : (∑ B : Grassmann.Slice F V b,
      if B.1 ∈ ℬ then (Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ A ≤ B.1} : ℝ) else 0) =
      ∑ B : Grassmann.Slice F V b, ∑ A : Grassmann.Slice F V a,
        if A.1 ∈ 𝒜 ∧ B.1 ∈ ℬ ∧ A.1 ≤ B.1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B.1 ∈ ℬ
    · simp only [hB, ↓reduceIte, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_filter_univ_eq_natCard]
      exact congr_arg Nat.cast (Nat.card_congr
        { toFun := fun y ↦ ⟨⟨y.1, h𝒜 y.1 y.2.1⟩, y.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
    · simp [hB]
  rw [hswap]
  have : Finite V := Module.finite_of_finite F
  have : Fintype (↥𝒜 × ↥ℬ) := Fintype.ofFinite _
  have hprod : (∑ B : Grassmann.Slice F V b, ∑ A : Grassmann.Slice F V a,
      if A.1 ∈ 𝒜 ∧ B.1 ∈ ℬ ∧ A.1 ≤ B.1 then (1 : ℝ) else 0) =
      ∑ p : Grassmann.Slice F V a × Grassmann.Slice F V b,
        if p.1.1 ∈ 𝒜 ∧ p.2.1 ∈ ℬ ∧ p.1.1 ≤ p.2.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type' _).symm
  rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_univ_eq_natCard]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun q ↦
        ⟨(⟨q.1.1.1, q.2.1⟩, ⟨q.1.2.1, q.2.2.1⟩), q.2.2.2⟩
      invFun := fun p ↦
        ⟨(⟨p.1.1.1, h𝒜 p.1.1.1 p.1.1.2⟩, ⟨p.1.2.1, hℬ p.1.2.1 p.1.2.2⟩),
          p.1.1.2, p.1.2.2, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).symm

/-- **Bipartite Expander Mixing Lemma for `(k, k + 1)`-Flags**: for
`2 * k ≤ Module.finrank F V`, `k + 1 ≤ Module.finrank F V`, and uniform subspace families
`𝒜` (rank `k`) and `ℬ` (rank `k + 1`),
`|#{(A, B) ∈ 𝒜 × ℬ | A ≤ B} - [k + 1]_q * |𝒜| * |ℬ| / \binom{\dim_F V}{k}_q| ≤
Real.sqrt (q * [k]_q * [\dim_F V - k - 1]_q * |𝒜| * |ℬ|)`. -/
theorem abs_natCard_incl_sub_le {k : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (hkv : k + 1 ≤ Module.finrank F V)
    {𝒜 ℬ : Set (Submodule F V)}
    (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = k)
    (hℬ : ∀ B ∈ ℬ, Module.finrank F B = k + 1) :
    |((Nat.card {p : 𝒜 × ℬ // p.1.1 ≤ p.2.1} : ℕ) : ℝ) -
        (qBinom (Nat.card F) (k + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) /
          (qBinom (Nat.card F) (Module.finrank F V) k : ℝ)| ≤
      Real.sqrt ((Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ) *
        (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ)) := by
  classical
  set u := Grassmann.sliceIndicator (F := F) (V := V) k 𝒜
  set w := Grassmann.sliceIndicator (F := F) (V := V) (k + 1) ℬ
  let u₀ : Grassmann.Space F V k := Grassmann.harmonicProj k 0 u
  let e₀ : Grassmann.Space F V k := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he₀_mem : e₀ ∈ Grassmann.harmonicSubspace F V k 0 :=
    Grassmann.mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩
  have hu_orth : ⟪e₀, u - u₀⟫ = 0 := by
    have hsplit : u - u₀ = ∑ i ∈ Finset.Ico 1 (k + 1), Grassmann.harmonicProj k i u := by
      have hs := Grassmann.sum_harmonicProj_eq k u
      have hr : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hr, Finset.sum_insert (by simp)] at hs
      exact (eq_sub_iff_add_eq'.mpr hs).symm
    rw [hsplit, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    exact Grassmann.harmonicSubspace_orthogonal (Nat.zero_le k) hik (by omega)
      he₀_mem (Grassmann.harmonicProj_mem k i u)
  obtain ⟨c, hc⟩ := Grassmann.mem_inclSubspace_zero_iff.mp (Grassmann.harmonicProj_mem k 0 u)
  have he₀_u₀ : ⟪e₀, u₀⟫ = c * (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [Grassmann.inner_space_eq]
    have hconst : ∀ A : Grassmann.Slice F V k, e₀ A * u₀ A = c := fun A ↦ by
      change (1 : ℝ) * Grassmann.harmonicProj k 0 u A = c
      rw [hc A, one_mul]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Grassmann.card_slice,
      qBinom_natCast, mul_comm]
  have he₀_u : ⟪e₀, u⟫ = (Nat.card 𝒜 : ℝ) := by
    rw [Grassmann.inner_space_eq, ← Grassmann.sum_sliceIndicator h𝒜]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    change (1 : ℝ) * u A = u A
    rw [one_mul]
  have hN_pos : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [← qBinom_natCast (R := ℝ)]
    exact_mod_cast Nat.qBinom_pos (Nat.card F) (by omega : k ≤ Module.finrank F V)
  have hc_val : c = (Nat.card 𝒜 : ℝ) / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    have heq : ⟪e₀, u₀⟫ = ⟪e₀, u⟫ := by rw [inner_sub_right] at hu_orth; linarith
    rw [he₀_u₀, he₀_u] at heq
    exact (eq_div_iff hN_pos.ne').mpr heq
  have hproj_apply : ∀ B : Grassmann.Slice F V (k + 1),
      Grassmann.inclOp F V k (k + 1) u₀ B = (qBinom (Nat.card F) (k + 1) 1 : ℝ) * c := fun B ↦ by
    rw [Grassmann.inclOp_apply]
    have hconst : ∀ A : Grassmann.Slice F V k,
        @ite ℝ (A.1 ≤ B.1) (Classical.propDecidable _) (u₀ A) 0 =
          if A.1 ≤ B.1 then c else 0 := fun A ↦ by
      change @ite ℝ (A.1 ≤ B.1) (Classical.propDecidable _) (Grassmann.harmonicProj k 0 u A) 0 = _
      by_cases h : A.1 ≤ B.1 <;> simp [h, hc A]
    simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_univ_eq_natCard, natCard_slice_le_of_succ B, qBinom_natCast]
  have hmean : ⟪Grassmann.inclOp F V k (k + 1) u₀, w⟫ =
      (qBinom (Nat.card F) (k + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) /
        (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [Grassmann.inner_space_eq]
    simp_rw [hproj_apply]
    rw [← Finset.mul_sum, Grassmann.sum_sliceIndicator hℬ, hc_val]
    ring
  have hdiff : ((Nat.card {p : 𝒜 × ℬ // p.1.1 ≤ p.2.1} : ℕ) : ℝ) -
      (qBinom (Nat.card F) (k + 1) 1 : ℝ) * (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ) /
        (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) =
      ⟪Grassmann.inclOp F V k (k + 1) (u - u₀), w⟫ := by
    rw [natCard_incl_pairs_eq h𝒜 hℬ, ← hmean, map_sub, inner_sub_left]
  rw [hdiff]
  calc |⟪Grassmann.inclOp F V k (k + 1) (u - u₀), w⟫|
      ≤ ‖Grassmann.inclOp F V k (k + 1) (u - u₀)‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (‖Grassmann.inclOp F V k (k + 1) (u - u₀)‖ ^ 2 * ‖w‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt ((Nat.card F : ℝ) * (qBinom (Nat.card F) k 1 : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k - 1) 1 : ℝ) *
          (Nat.card 𝒜 : ℝ) * (Nat.card ℬ : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have h1 := norm_sq_inclOp_succ_sub_harmonicProj_zero_le h2k hkv u
        rw [Grassmann.norm_sq_sliceIndicator h𝒜] at h1
        rw [Grassmann.norm_sq_sliceIndicator hℬ]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

end SpectralAndMixing

-- Concrete middle-layer witness on `Fin 5 → ZMod 2` (`v = 5, k = 2, i = 1`).
example : ∃ v : Grassmann.Space (ZMod 2) (Fin 5 → ZMod 2) 2, v ≠ 0 ∧
    Grassmann.inclOpAdj (ZMod 2) (Fin 5 → ZMod 2) 2 3
      (Grassmann.inclOp (ZMod 2) (Fin 5 → ZMod 2) 2 3 v) = (18 : ℝ) • v := by
  obtain ⟨v, hv_ne, hv_mem, -⟩ :=
    Grassmann.kneserOp_inclOp_comp_inclOpAdj_witness_fin_five_zmod_two
  refine ⟨v, hv_ne, ?_⟩
  rw [inclOpAdj_succ_comp_inclOp_succ_apply_of_mem_harmonicSubspace (by decide : 1 ≤ 2)
    (by rw [Module.finrank_fin_fun]; decide) hv_mem,
    Nat.card_zmod, Module.finrank_fin_fun, ← qBinom_natCast (R := ℝ),
    show qBinom 2 (2 + 1 - 1) 1 = 3 by decide]
  norm_num

end Submodule

end PaperLib
