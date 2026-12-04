/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.HarishChandraAsymptotics.OsborneSpan
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicHarishChandra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# All-Rank Gelfand Trace Casimirs, `𝔤𝔩ₙ(ℂ)` Osborne Finiteness, and Cayley–Hamilton Annihilation

For every rank `n : ℕ`, we construct the Gelfand power-sum Casimir elements
`gelfandCasimir n k = tr(M^k) ∈ Z(U(𝔤𝔩ₙ(ℂ)))`, establish the unconditional Osborne enveloping
algebra decomposition `U(𝔤𝔩ₙ(ℂ)) = osborneSpan (glUpperNil n) (glOrthogCompact n)
(gelfandCenterSubalgebra n) (cartanBoxFinset n)` via Newton's symmetric polynomial identities, and
deduce monic Cayley–Hamilton polynomial annihilation of diagonal Cartan operators modulo
`glUpperNilImage n W` on finite-dimensional `glOrthogCompact n`-invariant subspaces.
-/

public section

namespace PaperLib


namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin

open Matrix OsborneWeyl
open TauCeti.UniversalEnvelopingAlgebra

/-! ### Section 1: All-Rank Gelfand Trace Casimirs and `𝔤𝔩ₙ(ℂ)` Osborne Finiteness -/

section GelfandCasimirAndOsborne

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complex general linear Lie algebra `𝔤𝔩ₙ(ℂ) = Matrix (Fin n) (Fin n) ℂ`. -/
abbrev glLie (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

open ParabolicCapelli (GlMat GlUEA)
private abbrev glPbw (n d : ℕ) : Submodule ℂ (GlUEA n) := pbwFiltration ℂ (GlMat n) d

/-- The `n × n` generator matrix `M` over `U(𝔤𝔩ₙ(ℂ))` with `(i, j)`-entry `ι(E_{i, j})`. -/
@[expose] noncomputable def ueaGenMat (n : ℕ) :
    Matrix (Fin n) (Fin n) (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Matrix.of fun i j ↦ UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j (1 : ℂ))

@[simp] theorem ueaGenMat_apply (n : ℕ) (i j : Fin n) :
    ueaGenMat n i j = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j (1 : ℂ)) := rfl

/-- The `k`-th Gelfand power-sum Casimir element `P_k = tr(M^k)` in `U(𝔤𝔩ₙ(ℂ))`. -/
@[expose] noncomputable def gelfandCasimir (n k : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.trace ((ueaGenMat n) ^ k)

theorem gelfandCasimir_def (n k : ℕ) : gelfandCasimir n k = Matrix.trace ((ueaGenMat n) ^ k) := rfl

private theorem single_bracket_single {n : ℕ} (a b i j : Fin n) :
    ⁅Matrix.single a b (1 : ℂ), Matrix.single i j (1 : ℂ)⁆ =
      (if b = i then Matrix.single a j 1 else 0) - (if j = a then Matrix.single i b 1 else 0) := by
  change Matrix.single a b 1 * Matrix.single i j 1 - Matrix.single i j 1 * Matrix.single a b 1 = _
  congr 1
  · exact if h : b = i then by simp [h, single_mul_single_same]
      else by simp [h, single_mul_single_of_ne]
  · exact if h : j = a then by simp [h, single_mul_single_same]
      else by simp [h, single_mul_single_of_ne]

/-- Entrywise commutator of `ι(E_{a, b})` with `((ueaGenMat n) ^ k) i j` in `U(𝔤𝔩ₙ(ℂ))`. -/
theorem ι_single_comm_ueaGenMat_pow (n : ℕ) (a b i j : Fin n) :
    ∀ k : ℕ, UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) * ((ueaGenMat n) ^ k) i j -
        ((ueaGenMat n) ^ k) i j * UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) =
      (if b = i then ((ueaGenMat n) ^ k) a j else 0) -
        (if j = a then ((ueaGenMat n) ^ k) i b else 0)
  | 0 => by
      simp only [pow_zero, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, sub_self]
      rcases eq_or_ne b i with rfl | hbi
      · exact if hja : j = a then by simp [hja] else by simp [hja, Ne.symm hja]
      · exact if hja : j = a then by simp [hja, hbi, Ne.symm hbi] else by simp [hbi, hja]
  | k + 1 => by
      let E := UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ))
      let M := ueaGenMat n
      conv_lhs => rw [pow_succ, Matrix.mul_apply]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hterm : ∀ m : Fin n, E * ((M ^ k) i m * M m j) - ((M ^ k) i m * M m j) * E =
          ((if b = i then (M ^ k) a m else 0) * M m j -
            (M ^ k) i m * (if j = a then M m b else 0)) +
          ((M ^ k) i m * (if b = m then M a j else 0) -
            (if m = a then (M ^ k) i b else 0) * M m j) := fun m ↦ by
        have h1 : E * M m j - M m j * E =
            (if b = m then M a j else 0) - (if j = a then M m b else 0) := by
          have hbr := mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ (GlUEA n))
            (Matrix.single a b (1 : ℂ)) (Matrix.single m j (1 : ℂ))
          simp only [AlgHom.id_apply, single_bracket_single, map_sub] at hbr
          change E * M m j - M m j * E = _ at hbr
          rw [hbr]
          congr 1
          · exact if h : b = m then by simp [h, M] else by simp [h]
          · exact if h : j = a then by simp [h, M] else by simp [h]
        rw [show E * ((M ^ k) i m * M m j) - ((M ^ k) i m * M m j) * E =
          (E * (M ^ k) i m - (M ^ k) i m * E) * M m j + (M ^ k) i m * (E * M m j - M m j * E) by
            noncomm_ring, ι_single_comm_ueaGenMat_pow n a b i m k, h1]
        noncomm_ring
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, show ∑ m : Fin n, (M ^ k) i m * (if b = m then M a j else 0) =
          (M ^ k) i b * M a j by simp [mul_ite],
        show ∑ m : Fin n, (if m = a then (M ^ k) i b else 0) * M m j = (M ^ k) i b * M a j by
          simp [ite_mul], sub_self, add_zero,
        show ∑ m : Fin n, (if b = i then (M ^ k) a m else 0) * M m j =
          if b = i then (M ^ (k + 1)) a j else 0 from
            if h : b = i then by simp [h, pow_succ, Matrix.mul_apply, M] else by simp [h],
        show ∑ m : Fin n, (M ^ k) i m * (if j = a then M m b else 0) =
          if j = a then (M ^ (k + 1)) i b else 0 from
            if h : j = a then by simp [h, pow_succ, Matrix.mul_apply, M] else by simp [h]]

/-- Every Gelfand power-sum Casimir `gelfandCasimir n k = tr(M^k)` belongs to `Z(U(𝔤𝔩ₙ(ℂ)))`. -/
theorem gelfandCasimir_mem_center (n k : ℕ) :
    gelfandCasimir n k ∈
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
  have hsingle : ∀ a b : Fin n, Commute (gelfandCasimir n k)
      (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ))) := fun a b ↦ by
    rw [commute_iff_eq, ← sub_eq_zero, ← neg_sub, gelfandCasimir_def, trace, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [diag_apply, ι_single_comm_ueaGenMat_pow, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, neg_zero]
  refine Subalgebra.mem_center_iff.mpr fun u ↦ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (adjoin_range_ι ℂ (GlMat n) ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨A, rfl⟩
  rw [matrix_eq_sum_single A, map_sum]
  refine Commute.sum_right _ _ _ fun i _ ↦ ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun j _ ↦ ?_
  rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) from
    Matrix.ext fun r s ↦ by simp [Matrix.single], map_smul]
  exact (hsingle i j).smul_right (A i j)

/-- Central subalgebra `Z₀ = ℂ[P₁, …, Pₙ]` generated by `gelfandCasimir n k` (`1 ≤ k ≤ n`). -/
@[expose] noncomputable def gelfandCenterSubalgebra (n : ℕ) :
    Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Algebra.adjoin ℂ ((gelfandCasimir n) '' (Finset.Icc 1 n : Set ℕ))

theorem gelfandCenterSubalgebra_le_center (n : ℕ) :
    gelfandCenterSubalgebra n ≤
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Algebra.adjoin_le fun _ ⟨k, _, hk⟩ ↦ hk ▸ gelfandCasimir_mem_center n k

theorem gelfandCasimir_mem_gelfandCenterSubalgebra {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    gelfandCasimir n k ∈ gelfandCenterSubalgebra n :=
  Algebra.subset_adjoin ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hkn⟩), rfl⟩

/-- Strictly upper triangular nilpotent Iwasawa Lie subalgebra `𝔫` of `𝔤𝔩ₙ(ℂ)`. -/
@[expose] def glUpperNil (n : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j : Fin n, j ≤ i → A i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB i j hij := by
    have hmul : ∀ X Y : GlMat n, (∀ r s, s ≤ r → X r s = 0) → (∀ r s, s ≤ r → Y r s = 0) →
        (X * Y) i j = 0 := fun X Y hX hY ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ ↦
        if hmi : m ≤ i then by rw [hX i m hmi, zero_mul]
        else by rw [hY m j (le_trans hij (le_of_not_ge hmi)), mul_zero]
    change (A * B - B * A) i j = 0
    simp [Matrix.sub_apply, hmul A B hA hB, hmul B A hB hA]

theorem mem_glUpperNil_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ glUpperNil n ↔ ∀ i j : Fin n, j ≤ i → A i j = 0 := Iff.rfl

/-- Diagonal abelian Iwasawa Cartan Lie subalgebra `𝔞` of `𝔤𝔩ₙ(ℂ)`. -/
@[expose] def glDiagCartan (n : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j : Fin n, i ≠ j → A i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {A} hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB i j _ := by
    change (A * B - B * A) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_single i (fun m _ h ↦ by rw [hA i m (Ne.symm h), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single i
        (fun m _ h ↦ by rw [hB i m (Ne.symm h), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h), mul_comm, sub_self]
    · have h0 : ∀ X Y : GlMat n, (∀ r s, r ≠ s → X r s = 0) → (∀ r s, r ≠ s → Y r s = 0) →
          ∑ m : Fin n, X i m * Y m j = 0 := fun X Y hX hY ↦ Finset.sum_eq_zero fun m _ ↦
        if him : i = m then by rw [← him, hY i j hij, mul_zero] else by rw [hX i m him, zero_mul]
      rw [h0 A B hA hB, h0 B A hB hA, sub_self]

theorem mem_glDiagCartan_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ glDiagCartan n ↔ ∀ i j : Fin n, i ≠ j → A i j = 0 := Iff.rfl

/-- Skew-symmetric orthogonal compact Iwasawa Lie subalgebra `𝔨 = 𝔰𝔬ₙ(ℂ)` of `𝔤𝔩ₙ(ℂ)`. -/
@[expose] def glOrthogCompact (n : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LieAlgebra.Orthogonal.so (Fin n) ℂ

@[simp] theorem mem_glOrthogCompact_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ glOrthogCompact n ↔ Aᵀ = -A := LieAlgebra.Orthogonal.mem_so (Fin n) ℂ A

theorem glOrthogCompact_eq_span_skewSingle (n : ℕ) :
    (glOrthogCompact n : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) = Submodule.span ℂ
      {X | ∃ j l : Fin n, j < l ∧ Matrix.single l j (1 : ℂ) - Matrix.single j l (1 : ℂ) = X} := by
  let S := Submodule.span ℂ
    {X | ∃ j l : Fin n, j < l ∧ Matrix.single l j (1 : ℂ) - Matrix.single j l (1 : ℂ) = X}
  refine le_antisymm (fun A hA ↦ ?_) (Submodule.span_le.mpr fun _ ⟨j, l, _, hX⟩ ↦ ?_)
  · have hAT : Aᵀ = -A := (mem_glOrthogCompact_iff (A := A)).mp hA
    have hexp : A - Aᵀ = ∑ i : Fin n, ∑ j : Fin n,
        A i j • (Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ)) := by
      conv_lhs => rw [matrix_eq_sum_single A]
      rw [transpose_sum]
      simp_rw [transpose_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Matrix.ext fun r s ↦ by
        simp [Matrix.single, and_comm, mul_sub, mul_ite, mul_one, mul_zero]
    rw [show A = (2⁻¹ : ℂ) • (A - Aᵀ) by
      rw [hAT, sub_neg_eq_add, ← two_smul ℂ A, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)], hexp]
    refine S.smul_mem _ (S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem _ ?_)
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact Submodule.subset_span ⟨j, i, hji, rfl⟩
    · simp [S.zero_mem]
    · exact neg_sub (Matrix.single j i (1 : ℂ)) _ ▸
        S.neg_mem (Submodule.subset_span ⟨i, j, hij, rfl⟩)
  · subst hX
    change Matrix.single l j (1 : ℂ) - Matrix.single j l (1 : ℂ) ∈ glOrthogCompact n
    rw [mem_glOrthogCompact_iff, transpose_sub, transpose_single, transpose_single, neg_sub]

theorem gl_iwasawa_sum_eq_top (n : ℕ) :
    (glUpperNil n : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) +
      (glDiagCartan n : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) +
      (glOrthogCompact n : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) = ⊤ := by
  refine eq_top_iff.mpr fun A _ ↦ ?_
  let A_n : GlMat n := of fun i j ↦ if i < j then A i j + A j i else 0
  let A_a : GlMat n := of fun i j ↦ if i = j then A i i else 0
  let A_k : GlMat n := of fun i j ↦ if i < j then -A j i else if j < i then A i j else 0
  have hn : A_n ∈ (glUpperNil n : Submodule ℂ _) := fun i j hij ↦ by simp [A_n, not_lt_of_ge hij]
  have ha : A_a ∈ (glDiagCartan n : Submodule ℂ _) := fun i j hij ↦ by simp [A_a, hij]
  have hk : A_k ∈ (glOrthogCompact n : Submodule ℂ _) :=
    (mem_glOrthogCompact_iff (A := A_k)).mpr (Matrix.ext fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [A_k, hij, lt_asymm hij]
      · simp [A_k]
      · simp [A_k, hji, lt_asymm hji])
  rw [show A = A_n + A_a + A_k from Matrix.ext fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [A_n, A_a, A_k, hij, ne_of_lt hij]
    · simp [A_n, A_a, A_k]
    · simp [A_n, A_a, A_k, hji, lt_asymm hji, ne_of_gt hji]]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
    (Submodule.mem_sup_left hn) (Submodule.mem_sup_right ha))) (Submodule.mem_sup_right hk)

/-- Commutative ring structure on `envelopingSubalgebra ℂ (glDiagCartan n)` since `𝔞` is abelian. -/
local instance instCommRingEnvelopingGlDiagCartan (n : ℕ) :
    CommRing (envelopingSubalgebra ℂ (glDiagCartan n)) :=
  { (inferInstance : Ring (envelopingSubalgebra ℂ (glDiagCartan n))) with
    mul_comm := fun u v ↦ Subtype.ext <| by
      let u₀ : GlUEA n := u.1
      let v₀ : GlUEA n := v.1
      change Commute u₀ v₀
      have hu : u₀ ∈ envelopingSubalgebra ℂ (glDiagCartan n) := u.2
      have hv : v₀ ∈ envelopingSubalgebra ℂ (glDiagCartan n) := v.2
      rw [envelopingSubalgebra_eq_adjoin] at hu hv
      refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hv fun _ ⟨B, hB, hBv⟩ ↦ ?_
      subst hBv
      refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hu fun _ ⟨A, hA, hAu⟩ ↦ ?_).symm
      subst hAu
      rw [commute_iff_eq, ← sub_eq_zero]
      have hbr := mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ (GlUEA n)) B A
      have hlie : ⁅B, A⁆ = 0 := Matrix.ext fun i j ↦ if hij : i = j then by
          subst hij
          change (B * A - A * B) i i = 0
          rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
            Finset.sum_eq_single i (fun m _ h ↦ by rw [hB i m (Ne.symm h), zero_mul])
              (fun h ↦ absurd (Finset.mem_univ i) h),
            Finset.sum_eq_single i (fun m _ h ↦ by rw [hA i m (Ne.symm h), zero_mul])
              (fun h ↦ absurd (Finset.mem_univ i) h), mul_comm, sub_self]
        else (glDiagCartan n).lie_mem hB hA i j hij
      simpa [hlie] using hbr }

private theorem single_diag_mem_glDiagCartan {n : ℕ} (i : Fin n) :
    Matrix.single i i (1 : ℂ) ∈ glDiagCartan n := fun r s hrs ↦ by
  simp only [Matrix.single, of_apply, ite_eq_right_iff]
  exact fun ⟨hr, hs⟩ ↦ False.elim (hrs (hr.symm.trans hs))

private noncomputable def cartanSubEval (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] envelopingSubalgebra ℂ (glDiagCartan n) :=
  MvPolynomial.aeval fun i ↦
    ⟨ueaGenMat n i i, ι_mem_envelopingSubalgebra ℂ (single_diag_mem_glDiagCartan i)⟩

private noncomputable def cartanEval (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] GlUEA n :=
  (envelopingSubalgebra ℂ (glDiagCartan n)).val.comp (cartanSubEval n)

private theorem cartanEval_X (n : ℕ) (i : Fin n) :
    cartanEval n (MvPolynomial.X i) = ueaGenMat n i i := by simp [cartanEval, cartanSubEval]

/-- Ordered diagonal monomial `∏ i, E_{i, i}^{r_i}` in `U(𝔤𝔩ₙ(ℂ))`. -/
@[expose] noncomputable def cartanMonomial (n : ℕ) (r : Fin n → ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  (List.ofFn fun i : Fin n ↦ (ueaGenMat n i i) ^ (r i)).prod

private theorem cartanMonomial_eq_cartanEval (n : ℕ) (r : Fin n → ℕ) :
    cartanMonomial n r = cartanEval n (∏ i : Fin n, (MvPolynomial.X i) ^ (r i)) := by
  let f : Fin n → envelopingSubalgebra ℂ (glDiagCartan n) := fun i ↦
    ⟨ueaGenMat n i i, ι_mem_envelopingSubalgebra ℂ (single_diag_mem_glDiagCartan i)⟩ ^ (r i)
  have hval : ∀ l : List (envelopingSubalgebra ℂ (glDiagCartan n)),
      ((l.prod : envelopingSubalgebra ℂ (glDiagCartan n)) : GlUEA n) = (l.map Subtype.val).prod :=
    fun l ↦ by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.prod_cons, List.map_cons, List.prod_cons, MulMemClass.coe_mul, ih]
  change (List.ofFn fun i : Fin n ↦ (ueaGenMat n i i) ^ (r i)).prod =
    ((cartanSubEval n (∏ i : Fin n, (MvPolynomial.X i) ^ (r i)) :
      envelopingSubalgebra ℂ (glDiagCartan n)) : GlUEA n)
  rw [show cartanSubEval n (∏ i : Fin n, (MvPolynomial.X i) ^ (r i)) = ∏ i : Fin n, f i by
    simp [cartanSubEval, f, map_prod], ← Fin.prod_ofFn f, hval]
  simp [f, List.ofFn_eq_map, Function.comp_def]

/-- The finite box `F = {∏ i, E_{i, i}^{r_i} | ∀ i, r_i < n}` of size at most `n ^ n`. -/
@[expose] noncomputable def cartanBoxFinset (n : ℕ) :
    Finset (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  exact Finset.univ.image fun r : Fin n → Fin n ↦ cartanMonomial n fun i ↦ (r i : ℕ)

theorem card_cartanBoxFinset_le (n : ℕ) : (cartanBoxFinset n).card ≤ n ^ n := by
  classical
  simpa [cartanBoxFinset, Fintype.card_fun, Fintype.card_fin] using (Finset.card_image_le
    (f := fun r : Fin n → Fin n ↦ cartanMonomial n fun i ↦ (r i : ℕ)) (s := Finset.univ))

theorem one_mem_cartanBoxFinset (n : ℕ) :
    (1 : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) ∈ cartanBoxFinset n := by
  classical
  rw [cartanBoxFinset, Finset.mem_image]
  cases n with
  | zero => exact ⟨Fin.elim0, Finset.mem_univ _, by simp [cartanMonomial]⟩
  | succ _ => exact ⟨fun _ ↦ 0, Finset.mem_univ _, by simp [cartanMonomial]⟩

theorem cartanMonomial_mem_cartanBoxFinset {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i < n) :
    cartanMonomial n r ∈ cartanBoxFinset n := by
  classical
  exact Finset.mem_image.mpr ⟨fun i ↦ ⟨r i, hr i⟩, Finset.mem_univ _, rfl⟩

private noncomputable abbrev glOsborne (n : ℕ) : Submodule ℂ (GlUEA n) :=
  osborneSpan (glUpperNil n) (glOrthogCompact n) (gelfandCenterSubalgebra n) (cartanBoxFinset n)

private theorem ueaGenMat_pow_mem_pbw (n : ℕ) :
    ∀ (k : ℕ) (i j : Fin n), ((ueaGenMat n) ^ k) i j ∈ glPbw n k
  | 0, i, j => by
      rw [pow_zero, Matrix.one_apply]
      exact if h : i = j then by simpa [h] using one_mem_pbwFiltration ℂ (GlMat n) 0
        else by simp [h]
  | k + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      refine Submodule.sum_mem _ fun a _ ↦ mul_mem_pbwFiltration ℂ _
        (ueaGenMat_pow_mem_pbw n k i a) ?_
      simpa using ι_pow_mem_pbwFiltration ℂ (GlMat n) (Matrix.single a j (1 : ℂ)) 1

private theorem ueaGenMat_comm_mul_mem_osborne {n d k : ℕ} (hk : k < d)
    (ih : ∀ t < d, glPbw n t ≤ glOsborne n) (a b i j : Fin n) {u : GlUEA n}
    (hu : u ∈ glPbw n (d - (k + 1))) :
    (ueaGenMat n a b * ((ueaGenMat n) ^ k) i j -
      ((ueaGenMat n) ^ k) i j * ueaGenMat n a b) * u ∈ glOsborne n := by
  have hc : ueaGenMat n a b * ((ueaGenMat n) ^ k) i j -
      ((ueaGenMat n) ^ k) i j * ueaGenMat n a b ∈ glPbw n k := by
    rw [ueaGenMat_apply n a b, ι_single_comm_ueaGenMat_pow]
    exact Submodule.sub_mem _
      (if h : b = i then by simpa [h] using ueaGenMat_pow_mem_pbw n k a j else by simp [h])
      (if h : j = a then by simpa [h] using ueaGenMat_pow_mem_pbw n k i b else by simp [h])
  have hp := mul_mem_pbwFiltration ℂ _ hc hu
  rw [show k + (d - (k + 1)) = d - 1 by omega] at hp
  exact ih (d - 1) (by omega) hp

private theorem ueaGenMat_pow_lt_mul_mem_osborne {n d : ℕ}
    (ih : ∀ t < d, glPbw n t ≤ glOsborne n) :
    ∀ (k : ℕ), k ≤ d → ∀ {i j : Fin n}, i < j → ∀ {u : GlUEA n}, u ∈ glPbw n (d - k) →
      ((ueaGenMat n) ^ k) i j * u ∈ glOsborne n
  | 0, _, _, _, hij, _, _ => by simp [Matrix.one_apply_ne (ne_of_lt hij)]
  | k + 1, hkd, i, j, hij, u, hu => by
      rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      rcases lt_or_ge i a with hia | hai
      · have hnil : Matrix.single i a (1 : ℂ) ∈ glUpperNil n := fun r s hrs ↦ by
          simp only [Matrix.single, of_apply, ite_eq_right_iff]
          exact fun ⟨hr, hs⟩ ↦ absurd hia (not_lt_of_ge (hr ▸ hs ▸ hrs))
        have hp := mul_mem_pbwFiltration ℂ _ (ueaGenMat_pow_mem_pbw n k a j) hu
        rw [show k + (d - (k + 1)) = d - 1 by omega] at hp
        rw [mul_assoc]
        exact mul_mem_osborneSpan_left (ι_mem_envelopingSubalgebra ℂ hnil)
          (ih (d - 1) (by omega) hp)
      · have h1 : ueaGenMat n i a ∈ glPbw n 1 := by
          simpa using ι_pow_mem_pbwFiltration ℂ (GlMat n) (Matrix.single i a (1 : ℂ)) 1
        have hu' := mul_mem_pbwFiltration ℂ _ h1 hu
        rw [show 1 + (d - (k + 1)) = d - k by omega] at hu'
        rw [show (ueaGenMat n i a * ((ueaGenMat n) ^ k) a j) * u =
          ((ueaGenMat n) ^ k) a j * (ueaGenMat n i a * u) +
            (ueaGenMat n i a * ((ueaGenMat n) ^ k) a j -
              ((ueaGenMat n) ^ k) a j * ueaGenMat n i a) * u by noncomm_ring]
        exact Submodule.add_mem _ (ueaGenMat_pow_lt_mul_mem_osborne ih k (by omega)
          (lt_of_le_of_lt hai hij) hu') (ueaGenMat_comm_mul_mem_osborne (by omega) ih i a a j hu)

private theorem ueaGenMat_diag_sub_mul_mem_osborne {n d : ℕ}
    (ih : ∀ t < d, glPbw n t ≤ glOsborne n) :
    ∀ (m : ℕ), m ≤ d → ∀ (i : Fin n) {u : GlUEA n}, u ∈ glPbw n (d - m) →
      (((ueaGenMat n) ^ m) i i - (ueaGenMat n i i) ^ m) * u ∈ glOsborne n
  | 0, _, _, _, _ => by simp
  | k + 1, hkd, i, u, hu => by
      classical
      let M := ueaGenMat n
      have h1 : ∀ a : Fin n, M i a ∈ glPbw n 1 := fun a ↦ by
        simpa [M] using ι_pow_mem_pbwFiltration ℂ (GlMat n) (Matrix.single i a (1 : ℂ)) 1
      have hsplit : ((M ^ (k + 1)) i i - (M i i) ^ (k + 1)) * u =
          (∑ a ∈ Finset.univ.erase i, M i a * (M ^ k) a i) * u +
            (((M ^ k) i i - (M i i) ^ k) * (M i i * u) +
              (M i i * (M ^ k) i i - (M ^ k) i i * M i i) * u) := by
        rw [pow_succ' M, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          pow_succ (M i i)]
        noncomm_ring
      rw [hsplit, Finset.sum_mul]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a ha ↦ ?_) ?_
      · rcases lt_trichotomy i a with hia | rfl | hai
        · have hnil : Matrix.single i a (1 : ℂ) ∈ glUpperNil n := fun r s hrs ↦ by
            simp only [Matrix.single, of_apply, ite_eq_right_iff]
            exact fun ⟨hr, hs⟩ ↦ absurd hia (not_lt_of_ge (hr ▸ hs ▸ hrs))
          have hp := mul_mem_pbwFiltration ℂ _ (ueaGenMat_pow_mem_pbw n k a i) hu
          rw [show k + (d - (k + 1)) = d - 1 by omega] at hp
          rw [mul_assoc]
          exact mul_mem_osborneSpan_left (ι_mem_envelopingSubalgebra ℂ hnil)
            (ih (d - 1) (by omega) hp)
        · exact absurd rfl (Finset.mem_erase.mp ha).1
        · have hu' := mul_mem_pbwFiltration ℂ _ (h1 a) hu
          rw [show 1 + (d - (k + 1)) = d - k by omega] at hu'
          rw [show (M i a * (M ^ k) a i) * u = (M ^ k) a i * (M i a * u) +
            (M i a * (M ^ k) a i - (M ^ k) a i * M i a) * u by noncomm_ring]
          exact Submodule.add_mem _ (ueaGenMat_pow_lt_mul_mem_osborne ih k (by omega) hai hu')
            (ueaGenMat_comm_mul_mem_osborne (by omega) ih i a a i hu)
      · have hu' := mul_mem_pbwFiltration ℂ _ (h1 i) hu
        rw [show 1 + (d - (k + 1)) = d - k by omega] at hu'
        exact Submodule.add_mem _ (ueaGenMat_diag_sub_mul_mem_osborne ih k (by omega) i hu')
          (ueaGenMat_comm_mul_mem_osborne (by omega) ih i i i i hu)

private theorem psum_cartanEval_eq_sum_pow (n m : ℕ) :
    cartanEval n (MvPolynomial.psum (Fin n) ℂ m) = ∑ i : Fin n, (ueaGenMat n i i) ^ m := by
  change (envelopingSubalgebra ℂ (glDiagCartan n)).val
    (cartanSubEval n (MvPolynomial.psum (Fin n) ℂ m)) = _
  rw [show cartanSubEval n (MvPolynomial.psum (Fin n) ℂ m) = ∑ i : Fin n,
    (⟨ueaGenMat n i i, ι_mem_envelopingSubalgebra ℂ (single_diag_mem_glDiagCartan i)⟩ :
      envelopingSubalgebra ℂ (glDiagCartan n)) ^ m by
    simp [cartanSubEval, MvPolynomial.psum, map_sum, map_pow], map_sum]
  rfl

private theorem psum_cartanEval_mul_mem_osborne {n d m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hmd : m ≤ d) (ih : ∀ t < d, glPbw n t ≤ glOsborne n) {u : GlUEA n}
    (hu : u ∈ glPbw n (d - m)) :
    cartanEval n (MvPolynomial.psum (Fin n) ℂ m) * u ∈ glOsborne n := by
  have hcas := mul_mem_osborneSpan_center_left (gelfandCenterSubalgebra_le_center n)
    (gelfandCasimir_mem_gelfandCenterSubalgebra hm1 hmn) (ih (d - m) (by omega) hu)
  have hdiff : (gelfandCasimir n m - cartanEval n (MvPolynomial.psum (Fin n) ℂ m)) * u ∈
      glOsborne n := by
    rw [gelfandCasimir_def, psum_cartanEval_eq_sum_pow, trace, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ ↦ ueaGenMat_diag_sub_mul_mem_osborne ih m hmd i hu
  rw [show cartanEval n (MvPolynomial.psum (Fin n) ℂ m) * u = gelfandCasimir n m * u -
    (gelfandCasimir n m - cartanEval n (MvPolynomial.psum (Fin n) ℂ m)) * u by noncomm_ring]
  exact Submodule.sub_mem _ hcas hdiff

private theorem esymm_cartanEval_mul_mem_osborne {n d : ℕ}
    (ih : ∀ t < d, glPbw n t ≤ glOsborne n) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → k ≤ d → ∀ {u : GlUEA n}, u ∈ glPbw n (d - k) →
      cartanEval n (MvPolynomial.esymm (Fin n) ℂ k) * u ∈ glOsborne n := by
  let Φ := cartanEval n
  let es := MvPolynomial.esymm (Fin n) ℂ
  let ps := MvPolynomial.psum (Fin n) ℂ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
      intro hk1 hkn hkd u hu
      have hnewton := congrArg Φ (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ k)
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlhs : Φ ((k : MvPolynomial (Fin n) ℂ) * es k) * u = (k : ℂ) • (Φ (es k) * u) := by
        rw [map_mul, show Φ (k : MvPolynomial (Fin n) ℂ) = algebraMap ℂ _ (k : ℂ) by simp,
          ← Algebra.smul_def, smul_mul_assoc]
      have hrhs : (Φ ((-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1) ^ a.1 * es a.1 * ps a.2)) * u ∈ glOsborne n := by
        rw [map_mul, map_sum, mul_assoc, Finset.sum_mul,
          show Φ ((-1 : MvPolynomial (Fin n) ℂ) ^ (k + 1)) = algebraMap ℂ _ ((-1 : ℂ) ^ (k + 1)) by
            simp, ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a ha ↦ ?_)
        rcases Finset.mem_filter.mp ha with ⟨hasum, halt⟩
        rw [Finset.mem_antidiagonal] at hasum
        rw [map_mul, map_mul, mul_assoc, mul_assoc,
          show Φ ((-1 : MvPolynomial (Fin n) ℂ) ^ a.1) = algebraMap ℂ _ ((-1 : ℂ) ^ a.1) by simp,
          ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ ?_
        rcases eq_or_ne a.1 0 with ha0 | ha_pos
        · rw [ha0, show a.2 = k by omega, show es 0 = 1 from MvPolynomial.esymm_zero .., map_one,
            one_mul]
          exact psum_cartanEval_mul_mem_osborne hk1 hkn hkd ih hu
        · have hp_deg : Φ (ps a.2) ∈ glPbw n a.2 := by
            rw [show Φ (ps a.2) = ∑ i : Fin n, (ueaGenMat n i i) ^ a.2 from
              psum_cartanEval_eq_sum_pow n a.2]
            exact Submodule.sum_mem _ fun i _ ↦
              ι_pow_mem_pbwFiltration ℂ _ (Matrix.single i i (1 : ℂ)) a.2
          have hu' := mul_mem_pbwFiltration ℂ _ hp_deg hu
          rw [show a.2 + (d - k) = d - a.1 by omega] at hu'
          exact ihk a.1 halt (Nat.pos_of_ne_zero ha_pos) (by omega) (by omega) hu'
      rw [hnewton] at hlhs
      have hsm := Submodule.smul_mem (glOsborne n) (k : ℂ)⁻¹ (hlhs ▸ hrhs)
      rwa [smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at hsm

private theorem mvPoly_X_pow_n_eq_sum_esymm {n : ℕ} (j₀ : Fin n) :
    (MvPolynomial.X j₀ : MvPolynomial (Fin n) ℂ) ^ n = ∑ k ∈ Finset.range n,
      (-1 : MvPolynomial (Fin n) ℂ) ^ k * MvPolynomial.esymm (Fin n) ℂ (k + 1) *
        (MvPolynomial.X j₀) ^ (n - (k + 1)) := by
  classical
  let X : Fin n → MvPolynomial (Fin n) ℂ := MvPolynomial.X
  have h0 : ∏ i : Fin n, (X j₀ - X i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self _)
  have hexp : ∏ i : Fin n, (X j₀ - X i) = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (X j₀) ^ (n - s.card) * ((-1) ^ s.card * ∏ i ∈ s, X i) := by
    simp_rw [show ∀ i : Fin n, X j₀ - X i = -(X i) + X j₀ from fun _ ↦ by ring]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [show ∀ i : Fin n, -(X i) = (-1) * X i from fun _ ↦ by ring]
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  have hbi : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion fun k ↦ Finset.powersetCard k Finset.univ :=
    Finset.ext fun s ↦ ⟨fun _ ↦ Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using s.card_le_univ)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩⟩,
      fun _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ s)⟩
  rw [hexp, hbi, Finset.sum_biUnion (fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun s ha hb ↦
    hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2))] at h0
  have hes : (∑ x ∈ Finset.range (n + 1), ∑ s ∈ Finset.powersetCard x Finset.univ,
      (X j₀) ^ (n - s.card) * ((-1) ^ s.card * ∏ i ∈ s, X i)) = ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * MvPolynomial.esymm (Fin n) ℂ k * (X j₀) ^ (n - k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hin : ∑ s ∈ Finset.powersetCard k Finset.univ,
          (X j₀) ^ (n - s.card) * ((-1) ^ s.card * ∏ i ∈ s, X i) =
        ∑ s ∈ Finset.powersetCard k Finset.univ, ((-1) ^ k * (X j₀) ^ (n - k)) * ∏ i ∈ s, X i :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [(Finset.mem_powersetCard.mp hs).2]
          ring
      dsimp [X] at hin ⊢
      rw [hin, ← Finset.mul_sum, ← MvPolynomial.esymm]
      ring
  rw [hes, Finset.sum_range_succ'] at h0
  simp only [pow_zero, MvPolynomial.esymm_zero, mul_one, Nat.sub_zero] at h0
  have hneg : ∑ k ∈ Finset.range n, (-1 : MvPolynomial (Fin n) ℂ) ^ (k + 1) *
      MvPolynomial.esymm (Fin n) ℂ (k + 1) * (X j₀) ^ (n - (k + 1)) =
      -∑ k ∈ Finset.range n, (-1 : MvPolynomial (Fin n) ℂ) ^ k *
        MvPolynomial.esymm (Fin n) ℂ (k + 1) * (X j₀) ^ (n - (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hneg] at h0
  linear_combination h0

private theorem cartanMonomial_mem_pbwFiltration (n : ℕ) (r : Fin n → ℕ) :
    cartanMonomial n r ∈ glPbw n (∑ i : Fin n, r i) := by
  have hlist : ∀ l : List (Fin n),
      (l.map fun i ↦ (ueaGenMat n i i) ^ (r i)).prod ∈ glPbw n (l.map r).sum := fun l ↦ by
    induction l with
    | nil => exact one_mem_pbwFiltration ℂ _ 0
    | cons i _ ihtl =>
        exact mul_mem_pbwFiltration ℂ _
          (ι_pow_mem_pbwFiltration ℂ _ (Matrix.single i i (1 : ℂ)) (r i)) ihtl
  have hfn := hlist (List.finRange n)
  rwa [show ((List.finRange n).map fun i ↦ (ueaGenMat n i i) ^ (r i)).prod = cartanMonomial n r by
    simp [cartanMonomial, List.ofFn_eq_map],
    show ((List.finRange n).map r).sum = ∑ i : Fin n, r i by
      rw [← List.ofFn_eq_map, Fin.sum_ofFn]] at hfn

private theorem sum_update_fin {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (v : ℕ) :
    (∑ i : Fin n, Function.update r j v i) + r j = (∑ i : Fin n, r i) + v := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update r j v) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
  have hsum_eq : ∑ i ∈ Finset.univ.erase j, Function.update r j v i =
      ∑ i ∈ Finset.univ.erase j, r i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 v r
  rw [Function.update_self, hsum_eq] at h1
  rw [← h1, ← h2]
  ring

private theorem mvPoly_monomial_update_mul {n : ℕ} (r : Fin n → ℕ) (j₀ : Fin n) (a : ℕ) :
    (MvPolynomial.X j₀ : MvPolynomial (Fin n) ℂ) ^ a * (∏ i : Fin n, (MvPolynomial.X i) ^ (r i)) =
      ∏ i : Fin n, (MvPolynomial.X i) ^ (Function.update r j₀ (r j₀ + a) i) := by
  classical
  let r_up := Function.update r j₀ (r j₀ + a)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ (r i)) (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ (r_up i)) (Finset.mem_univ j₀),
    Finset.prod_congr rfl fun i hi ↦ congrArg (MvPolynomial.X i ^ ·)
      (Function.update_of_ne (Finset.mem_erase.mp hi).1 (r j₀ + a) r).symm,
    show r_up j₀ = r j₀ + a from Function.update_self j₀ (r j₀ + a) r, pow_add]
  ring

private theorem cartanMonomial_mem_osborne {n d : ℕ}
    (ih : ∀ t < d, glPbw n t ≤ glOsborne n) (r : Fin n → ℕ) (hr_sum : ∑ i : Fin n, r i = d) :
    cartanMonomial n r ∈ glOsborne n := by
  classical
  by_cases hall : ∀ i : Fin n, r i < n
  · exact Submodule.subset_span ⟨1, (envelopingSubalgebra ℂ _).one_mem, cartanMonomial n r,
      cartanMonomial_mem_cartanBoxFinset hall, 1, (gelfandCenterSubalgebra n).one_mem,
      1, (envelopingSubalgebra ℂ _).one_mem, by simp⟩
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hnd : n ≤ d := by
      have hle := Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      omega
    let r' : Fin n → ℕ := Function.update r j₀ (r j₀ - n)
    have hsplit : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ (r i)) =
        (MvPolynomial.X j₀) ^ n * ∏ i : Fin n, (MvPolynomial.X i) ^ (r' i) := by
      rw [mvPoly_monomial_update_mul r' j₀ n]
      refine Finset.prod_congr rfl fun i _ ↦ congrArg (MvPolynomial.X i ^ ·) ?_
      rcases eq_or_ne i j₀ with rfl | hij
      · dsimp [r']
        rw [Function.update_self, Function.update_self, Nat.sub_add_cancel hj₀]
      · dsimp [r']
        rw [Function.update_of_ne hij, Function.update_of_ne hij]
    rw [cartanMonomial_eq_cartanEval, hsplit, mvPoly_X_pow_n_eq_sum_esymm j₀, Finset.sum_mul,
      map_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let r'' := Function.update r' j₀ (r' j₀ + (n - (k + 1)))
    rw [show ((-1 : MvPolynomial (Fin n) ℂ) ^ k * MvPolynomial.esymm (Fin n) ℂ (k + 1) *
        (MvPolynomial.X j₀) ^ (n - (k + 1))) * (∏ i : Fin n, (MvPolynomial.X i) ^ (r' i)) =
        (-1) ^ k * (MvPolynomial.esymm (Fin n) ℂ (k + 1) *
          ∏ i : Fin n, (MvPolynomial.X i) ^ (r'' i)) by
        rw [mul_assoc, mvPoly_monomial_update_mul r' j₀ (n - (k + 1)), ← mul_assoc],
      map_mul, map_mul, ← cartanMonomial_eq_cartanEval,
      show cartanEval n ((-1 : MvPolynomial (Fin n) ℂ) ^ k) = algebraMap ℂ _ ((-1 : ℂ) ^ k) by
        simp, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hs1 := sum_update_fin r j₀ (r j₀ - n)
    change (∑ i : Fin n, r' i) + r j₀ = (∑ i : Fin n, r i) + (r j₀ - n) at hs1
    have hs2 := sum_update_fin r' j₀ (r' j₀ + (n - (k + 1)))
    change (∑ i : Fin n, r'' i) + r' j₀ = (∑ i : Fin n, r' i) + (r' j₀ + (n - (k + 1))) at hs2
    have hr'j : r' j₀ = r j₀ - n := Function.update_self j₀ (r j₀ - n) r
    have hr''_sum : ∑ i : Fin n, r'' i = d - (k + 1) := by omega
    exact esymm_cartanEval_mul_mem_osborne ih (k + 1) (Nat.succ_pos k) hkn (by omega)
      (hr''_sum ▸ cartanMonomial_mem_pbwFiltration n r'')

private theorem glDiagCartan_wordProd_mem_span_monomials (n : ℕ) :
    ∀ {d : ℕ} (y : Fin d → glDiagCartan n), lieSubalgebraWordProd (glDiagCartan n) y ∈
      Submodule.span ℂ {u | ∃ r : Fin n → ℕ, (∑ i : Fin n, r i) = d ∧ cartanMonomial n r = u}
  | 0, y => by
      rw [show lieSubalgebraWordProd (glDiagCartan n) y = 1 by simp [lieSubalgebraWordProd_def]]
      exact Submodule.subset_span ⟨fun _ ↦ 0, by simp, by simp [cartanMonomial]⟩
  | d + 1, y => by
      classical
      have ih := glDiagCartan_wordProd_mem_span_monomials n (fun i : Fin d ↦ y i.succ)
      rw [lieSubalgebraWordProd_def, List.ofFn_succ, List.prod_cons, ← lieSubalgebraWordProd_def,
        show (y 0 : GlMat n) = ∑ i : Fin n, (y 0 : GlMat n) i i • Matrix.single i i (1 : ℂ) from
          Matrix.ext fun r s ↦ by
            rw [Matrix.sum_apply]
            simp only [Matrix.smul_apply, Matrix.single, of_apply, smul_eq_mul, mul_ite, mul_one,
              mul_zero]
            rcases eq_or_ne r s with rfl | hrs
            · simp
            · rw [(y 0).2 r s hrs]
              exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨hr, hs⟩ ↦
                absurd (hr.symm.trans hs) hrs).symm,
        map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i₀ _ ↦ ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      let T := Submodule.span ℂ
        {u | ∃ r : Fin n → ℕ, (∑ i : Fin n, r i) = d + 1 ∧ cartanMonomial n r = u}
      change lieSubalgebraWordProd (glDiagCartan n) (fun i : Fin d ↦ y i.succ) ∈
        T.comap (LinearMap.mulLeft ℂ (ueaGenMat n i₀ i₀))
      refine Submodule.span_le.mpr ?_ ih
      rintro _ ⟨r, hr_sum, rfl⟩
      have hsu := sum_update_fin r i₀ (r i₀ + 1)
      refine Submodule.subset_span ⟨Function.update r i₀ (r i₀ + 1), by omega, ?_⟩
      rw [LinearMap.mulLeft_apply, cartanMonomial_eq_cartanEval, cartanMonomial_eq_cartanEval,
        ← cartanEval_X n i₀, ← map_mul]
      exact congrArg (cartanEval n)
        (by simpa [pow_one] using (mvPoly_monomial_update_mul r i₀ 1).symm)

theorem gl_pbwFiltration_le_osborneSpan (n d : ℕ) :
    pbwFiltration ℂ (Matrix (Fin n) (Fin n) ℂ) d ≤
      osborneSpan (glUpperNil n) (glOrthogCompact n)
        (gelfandCenterSubalgebra n) (cartanBoxFinset n) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      cases d with
      | zero =>
          rw [pbwFiltration_zero, Submodule.one_le]
          exact Submodule.subset_span ⟨1, (envelopingSubalgebra ℂ _).one_mem,
            1, one_mem_cartanBoxFinset n, 1, (gelfandCenterSubalgebra n).one_mem,
            1, (envelopingSubalgebra ℂ _).one_mem, by simp⟩
      | succ m =>
          have ihm := ih m (Nat.lt_succ_self m)
          refine (pbwFiltration_succ_le_iwasawaFiltered_sup (gl_iwasawa_sum_eq_top n) m).trans
            (sup_le (Submodule.span_le.mpr ?_) ihm)
          rintro _ ⟨d_n, d_a, d_k, hsum, y_n, y_a, y_k, rfl⟩
          cases d_n with
          | succ q =>
              rw [lieSubalgebraWordProd_def (glUpperNil n) y_n, List.ofFn_succ, List.prod_cons,
                ← lieSubalgebraWordProd_def, mul_assoc, mul_assoc]
              have hp := mul_mem_pbwFiltration ℂ _
                (lieSubalgebraWordProd_mem_pbwFiltration (glUpperNil n) (fun i ↦ y_n i.succ))
                (mul_mem_pbwFiltration ℂ _ (lieSubalgebraWordProd_mem_pbwFiltration _ y_a)
                  (lieSubalgebraWordProd_mem_pbwFiltration _ y_k))
              rw [show q + (d_a + d_k) = m by omega] at hp
              exact mul_mem_osborneSpan_left (ι_mem_envelopingSubalgebra ℂ (y_n 0).2) (ihm hp)
          | zero =>
              rw [show lieSubalgebraWordProd (glUpperNil n) y_n = 1 by
                simp [lieSubalgebraWordProd_def], one_mul]
              cases d_k with
              | succ q =>
                  rw [lieSubalgebraWordProd_def (glOrthogCompact n) y_k, List.ofFn_succ',
                    List.prod_concat, ← lieSubalgebraWordProd_def, ← mul_assoc]
                  have hp := mul_mem_pbwFiltration ℂ _
                    (lieSubalgebraWordProd_mem_pbwFiltration (glDiagCartan n) y_a)
                    (lieSubalgebraWordProd_mem_pbwFiltration (glOrthogCompact n)
                      fun i ↦ y_k i.castSucc)
                  rw [show d_a + q = m by omega] at hp
                  exact mul_mem_osborneSpan_right (ihm hp)
                    (ι_mem_envelopingSubalgebra ℂ (y_k (Fin.last q)).2)
              | zero =>
                  rw [show lieSubalgebraWordProd (glOrthogCompact n) y_k = 1 by
                    simp [lieSubalgebraWordProd_def], mul_one]
                  have hda : d_a = m + 1 := by omega
                  subst hda
                  refine Submodule.span_le.mpr ?_ (glDiagCartan_wordProd_mem_span_monomials n y_a)
                  rintro _ ⟨r, hr_sum, rfl⟩
                  exact cartanMonomial_mem_osborne ih r hr_sum

/-- **All-Rank Osborne Enveloping Finiteness for `𝔤𝔩ₙ(ℂ)`.** -/
theorem gl_enveloping_eq_osborneSpan (n : ℕ) :
    osborneSpan (glUpperNil n) (glOrthogCompact n)
      (gelfandCenterSubalgebra n) (cartanBoxFinset n) = ⊤ :=
  eq_top_iff.mpr fun u _ ↦
    let ⟨d, hd⟩ := exists_mem_pbwFiltration ℂ (GlMat n) u
    gl_pbwFiltration_le_osborneSpan n d hd

theorem gl_isOsborneSymbol (n : ℕ) :
    IsOsborneSymbol (glUpperNil n) (glDiagCartan n) (glOrthogCompact n)
      (gelfandCenterSubalgebra n) (cartanBoxFinset n) where
  central_le := gelfandCenterSubalgebra_le_center n
  one_mem := one_mem_cartanBoxFinset n
  iwasawa_span := gl_iwasawa_sum_eq_top n
  symbol_decomp _ _ y := Submodule.mem_sup_left ⟨gl_enveloping_eq_osborneSpan n ▸ Submodule.mem_top,
    lieSubalgebraWordProd_mem_pbwFiltration (glDiagCartan n) y⟩

/-! ### Section 2: Finite-Dimensional Cartan Box Quotient and Cayley–Hamilton Annihilator -/

/-- The `ℂ`-subspace `𝔫 · W = span { ι(X) • u | X ∈ glUpperNil n, u ∈ W }`. -/
@[expose] def glUpperNilImage (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W] : Submodule ℂ W :=
  Submodule.span ℂ {w : W | ∃ X ∈ glUpperNil n, ∃ u : W, UniversalEnvelopingAlgebra.ι ℂ X • u = w}

/-- The Cartan box subspace `V_box = span { (∏ i, E_{i,i}^{r_i}) • v | r_i < n, v ∈ V₀ }`. -/
@[expose] def cartanBoxSubspace (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W]
    (V₀ : Submodule ℂ W) : Submodule ℂ W :=
  Submodule.span ℂ
    {w : W | ∃ r : Fin n → Fin n, ∃ v ∈ V₀, cartanMonomial n (fun i ↦ (r i : ℕ)) • v = w}

section CartanBoxRep

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [Module (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W]

private theorem biSup_cartan_finrank_aux (V₀ : Submodule ℂ W) [FiniteDimensional ℂ V₀] :
    cartanBoxSubspace n V₀ = ⨆ f ∈ cartanBoxFinset n, V₀.map (Algebra.lsmul ℂ ℂ W f) ∧
      ∀ s : Finset (GlUEA n),
        FiniteDimensional ℂ (⨆ f ∈ s, V₀.map (Algebra.lsmul ℂ ℂ W f) : Submodule ℂ W) ∧
        Module.finrank ℂ (⨆ f ∈ s, V₀.map (Algebra.lsmul ℂ ℂ W f) : Submodule ℂ W) ≤
          s.card * Module.finrank ℂ V₀ := by
  classical
  refine ⟨le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le fun f hf ↦ ?_), fun s ↦ ?_⟩
  · rintro _ ⟨r, v, hv, rfl⟩
    exact Submodule.mem_iSup_of_mem (cartanMonomial n fun i ↦ (r i : ℕ))
      (Submodule.mem_iSup_of_mem (cartanMonomial_mem_cartanBoxFinset fun i ↦ (r i).2) ⟨v, hv, rfl⟩)
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
    exact fun _ ⟨v, hv, hfv⟩ ↦ hfv ▸ Submodule.subset_span ⟨r, v, hv, rfl⟩
  · induction s using Finset.induction with
    | empty =>
        rw [show (⨆ f ∈ (∅ : Finset (GlUEA n)), V₀.map (Algebra.lsmul ℂ ℂ W f) : Submodule ℂ W) =
          ⊥ by simp]
        exact ⟨inferInstance, by simp⟩
    | insert a s ha ihs =>
        rcases ihs with ⟨_, hle_s⟩
        rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
        refine ⟨Submodule.finiteDimensional_sup (V₀.map (Algebra.lsmul ℂ ℂ W a)) _, ?_⟩
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V₀.map (Algebra.lsmul ℂ ℂ W a))
          (⨆ f ∈ s, V₀.map (Algebra.lsmul ℂ ℂ W f) : Submodule ℂ W)
        have hmap := Submodule.finrank_map_le (Algebra.lsmul ℂ ℂ W a) V₀
        omega

theorem finiteDimensional_cartanBoxSubspace (V₀ : Submodule ℂ W) [FiniteDimensional ℂ V₀] :
    FiniteDimensional ℂ (cartanBoxSubspace n V₀) :=
  (biSup_cartan_finrank_aux (n := n) V₀).1 ▸
    ((biSup_cartan_finrank_aux (n := n) V₀).2 (cartanBoxFinset n)).1

theorem finrank_cartanBoxSubspace_le (V₀ : Submodule ℂ W) [FiniteDimensional ℂ V₀] :
    Module.finrank ℂ (cartanBoxSubspace n V₀) ≤ n ^ n * Module.finrank ℂ V₀ :=
  (biSup_cartan_finrank_aux (n := n) V₀).1 ▸
    ((biSup_cartan_finrank_aux (n := n) V₀).2 (cartanBoxFinset n)).2.trans
      (Nat.mul_le_mul_right _ (card_cartanBoxFinset_le n))

private theorem envelopingSubalgebra_smul_mem {L : LieSubalgebra ℂ (GlMat n)} (S : Submodule ℂ W)
    (hL : ∀ X ∈ L, ∀ w ∈ S, UniversalEnvelopingAlgebra.ι ℂ X • w ∈ S) {u : GlUEA n}
    (hu : u ∈ envelopingSubalgebra ℂ L) : ∀ w ∈ S, u • w ∈ S := by
  rw [envelopingSubalgebra_eq_adjoin] at hu
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
  · exact fun _ ⟨X, hXm, hXu⟩ w hw ↦ hXu ▸ hL X hXm w hw
  · exact fun c w hw ↦ (algebraMap_smul (GlUEA n) c w).symm ▸ S.smul_mem c hw
  · exact fun a b _ _ iha ihb w hw ↦ (add_smul a b w).symm ▸ S.add_mem (iha w hw) (ihb w hw)
  · exact fun a b _ _ iha ihb w hw ↦ (mul_smul a b w).symm ▸ iha _ (ihb w hw)

theorem smul_mem_cartanBoxSubspace_sup_glUpperNilImage {χ : ℕ → ℂ}
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ w : W, gelfandCasimir n k • w = χ k • w)
    {V₀ : Submodule ℂ W}
    (hK : ∀ K ∈ glOrthogCompact n, ∀ v ∈ V₀, UniversalEnvelopingAlgebra.ι ℂ K • v ∈ V₀)
    (D : Matrix (Fin n) (Fin n) ℂ) {v : W} (hv : v ∈ cartanBoxSubspace n V₀) :
    UniversalEnvelopingAlgebra.ι ℂ D • v ∈ cartanBoxSubspace n V₀ ⊔ glUpperNilImage n W := by
  have hz_sc : ∀ z ∈ gelfandCenterSubalgebra n, ∃ c : ℂ, ∀ w : W, z • w = c • w := fun z hz ↦
    Algebra.adjoin_induction
      (fun _ ⟨k, hk, hkz⟩ ↦ ⟨χ k, hkz ▸ hcas k (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1
        (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).2⟩)
      (fun c ↦ ⟨c, fun w ↦ algebraMap_smul (GlUEA n) c w⟩)
      (fun a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩ ↦
        ⟨ca + cb, fun w ↦ by rw [add_smul, hca w, hcb w, add_smul]⟩)
      (fun a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩ ↦ ⟨ca * cb, fun w ↦ by
        rw [mul_smul, hcb w, smul_comm a cb, hca w, smul_smul, mul_comm]⟩) hz
  let T := cartanBoxSubspace n V₀ ⊔ glUpperNilImage n W
  change v ∈ T.comap (Algebra.lsmul ℂ ℂ W (UniversalEnvelopingAlgebra.ι ℂ D : GlUEA n))
  refine Submodule.span_le.mpr ?_ hv
  rintro _ ⟨r, v₀, hv₀, rfl⟩
  change UniversalEnvelopingAlgebra.ι ℂ D • (cartanMonomial n (fun i ↦ (r i : ℕ)) • v₀) ∈ T
  rw [← mul_smul]
  let act : GlUEA n →ₗ[ℂ] W :=
    { toFun := (· • v₀), map_add' := fun a b ↦ add_smul a b v₀,
      map_smul' := fun c a ↦ smul_assoc c a v₀ }
  change UniversalEnvelopingAlgebra.ι ℂ D * cartanMonomial n (fun i ↦ (r i : ℕ)) ∈ T.comap act
  refine Submodule.span_le.mpr ?_ (gl_enveloping_eq_osborneSpan n ▸ Submodule.mem_top)
  rintro _ ⟨u_n, hun, f, hf, z, hz, u_k, huk, rfl⟩
  change (u_n * f * z * u_k) • v₀ ∈ T
  rw [mul_smul, mul_smul, mul_smul]
  obtain ⟨cz, hcz⟩ := hz_sc z hz
  rw [hcz (u_k • v₀)]
  classical
  obtain ⟨rf, _, rfl⟩ := Finset.mem_image.mp hf
  exact envelopingSubalgebra_smul_mem T
    (fun X hX w _ ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨X, hX, w, rfl⟩)) hun _
    (Submodule.mem_sup_left (Submodule.subset_span
      ⟨rf, cz • (u_k • v₀), V₀.smul_mem cz (envelopingSubalgebra_smul_mem V₀ hK huk v₀ hv₀), rfl⟩))

private theorem map_aeval_end_comm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (π : M₁ →ₗ[ℂ] M₂) (A : Module.End ℂ M₁)
    (B : Module.End ℂ M₂) (hcomm : ∀ x : M₁, π (A x) = B (π x)) (P : Polynomial ℂ) (x : M₁) :
    π ((Polynomial.aeval A P) x) = (Polynomial.aeval B P) (π x) := by
  have hpow : ∀ (m : ℕ) (y : M₁), π ((A ^ m) y) = (B ^ m) (π y) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ihm =>
        intro y
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact (hcomm ((A ^ m) y)).trans (congrArg B (ihm y))
  exact Polynomial.induction_on' P (fun p q ihp ihq ↦ by simp [map_add, ihp, ihq])
    fun m c ↦ by simp [Polynomial.aeval_monomial, hpow]

/-- **Cayley–Hamilton Quotient Polynomial Annihilation on `cartanBoxSubspace`.** -/
theorem exists_monic_cartan_aeval_mem_glUpperNilImage {χ : ℕ → ℂ}
    (hcas : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ w : W, gelfandCasimir n k • w = χ k • w)
    (V₀ : Submodule ℂ W) [FiniteDimensional ℂ V₀]
    (hK : ∀ K ∈ glOrthogCompact n, ∀ v ∈ V₀, UniversalEnvelopingAlgebra.ι ℂ K • v ∈ V₀)
    {D : Matrix (Fin n) (Fin n) ℂ} (hD : D ∈ glDiagCartan n) :
    ∃ P_D : Polynomial ℂ, P_D.Monic ∧ P_D.natDegree = Module.finrank ℂ (cartanBoxSubspace n V₀) ∧
      ∀ v ∈ cartanBoxSubspace n V₀, (Polynomial.aeval (Algebra.lsmul ℂ ℂ W
        (UniversalEnvelopingAlgebra.ι ℂ D :
          UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) P_D) v ∈
        glUpperNilImage n W := by
  let Vb := cartanBoxSubspace n V₀
  let _ : FiniteDimensional ℂ Vb := finiteDimensional_cartanBoxSubspace V₀
  let N := glUpperNilImage n W
  let D_op : Module.End ℂ W := Algebra.lsmul ℂ ℂ W (UniversalEnvelopingAlgebra.ι ℂ D : GlUEA n)
  have hN_inv : N ≤ N.comap D_op := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, hX, u, rfl⟩
    change UniversalEnvelopingAlgebra.ι ℂ D • (UniversalEnvelopingAlgebra.ι ℂ X • u) ∈ N
    have hbr := mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ (GlUEA n)) D X
    simp only [AlgHom.id_apply] at hbr
    have hDX : ⁅D, X⁆ ∈ glUpperNil n := fun i j hij ↦ by
      change (D * X - X * D) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_zero fun m _ ↦ if him : i = m then by rw [← him, hX i j hij, mul_zero]
          else by rw [hD i m him, zero_mul],
        Finset.sum_eq_zero fun m _ ↦ if hmj : m = j then by rw [hmj, hX i j hij, zero_mul]
          else by rw [hD m j hmj, mul_zero], sub_self]
    rw [← mul_smul, show UniversalEnvelopingAlgebra.ι ℂ D * UniversalEnvelopingAlgebra.ι ℂ X =
      UniversalEnvelopingAlgebra.ι ℂ X * UniversalEnvelopingAlgebra.ι ℂ D +
        UniversalEnvelopingAlgebra.ι ℂ ⁅D, X⁆ by
      rw [← hbr]
      abel, add_smul, mul_smul]
    exact N.add_mem (Submodule.subset_span ⟨X, hX, UniversalEnvelopingAlgebra.ι ℂ D • u, rfl⟩)
      (Submodule.subset_span ⟨⁅D, X⁆, hDX, u, rfl⟩)
  let D_bar : Module.End ℂ (W ⧸ N) := Submodule.mapQ N N D_op hN_inv
  have hV_inv : ∀ x ∈ Vb.map N.mkQ, D_bar x ∈ Vb.map N.mkQ := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v', hv', n', hn', hsum⟩ := Submodule.mem_sup.mp
      (smul_mem_cartanBoxSubspace_sup_glUpperNilImage hcas hK D hv)
    change N.mkQ (UniversalEnvelopingAlgebra.ι ℂ D • v) ∈ Vb.map N.mkQ
    have hn0 : N.mkQ n' = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [← hsum, map_add, hn0, add_zero]
    exact ⟨v', hv', rfl⟩
  let D_res : Module.End ℂ (Vb.map N.mkQ) := D_bar.restrict hV_inv
  let Q : Polynomial ℂ := D_res.charpoly
  let k_pad : ℕ := Module.finrank ℂ Vb - Module.finrank ℂ (Vb.map N.mkQ)
  have hfin_le := Submodule.finrank_map_le N.mkQ Vb
  refine ⟨Polynomial.X ^ k_pad * Q,
    (Polynomial.monic_X_pow k_pad).mul (LinearMap.charpoly_monic D_res), ?_, fun v hv ↦ ?_⟩
  · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (LinearMap.charpoly_monic D_res).ne_zero]
    simp only [Polynomial.natDegree_X_pow, LinearMap.charpoly_natDegree, k_pad]
    change _ + _ = Module.finrank ℂ Vb
    omega
  · change (Polynomial.aeval D_op (Polynomial.X ^ k_pad * Q)) v ∈ N
    rw [← Submodule.ker_mkQ N, LinearMap.mem_ker,
      map_aeval_end_comm N.mkQ D_op D_bar (fun _ ↦ rfl), map_mul, mul_apply_eq_comp]
    let xv : Vb.map N.mkQ := ⟨N.mkQ v, ⟨v, hv, rfl⟩⟩
    have hQ0 : (Polynomial.aeval D_bar Q) (N.mkQ v) = 0 := by
      change (Polynomial.aeval D_bar Q) ((Vb.map N.mkQ).subtype xv) = 0
      rw [← map_aeval_end_comm _ D_res D_bar (fun _ ↦ rfl) Q xv,
        LinearMap.aeval_self_charpoly D_res, LinearMap.zero_apply, map_zero]
    change (Polynomial.aeval D_bar (Polynomial.X ^ k_pad))
      ((Polynomial.aeval D_bar Q) (N.mkQ v)) = 0
    rw [hQ0, map_zero]

end CartanBoxRep

end GelfandCasimirAndOsborne

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin

end PaperLib
