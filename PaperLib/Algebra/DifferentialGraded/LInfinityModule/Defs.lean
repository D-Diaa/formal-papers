/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# $L_\infty$-Modules over Lie Algebras: Definitions and Lie-Module Embedding

Defines internally $\mathbb{Z}$-graded $L_\infty$-modules over a Lie algebra over an arbitrary
commutative ring `R`, together with the embedding of strict differential graded Lie modules
concentrated in arity `1`.

## Main declarations

* `DifferentialGraded.linfPairTuple`, `DifferentialGraded.unshufflePerm`,
  `DifferentialGraded.unshuffleSign`, `DifferentialGraded.linfChevalleyTerm`,
  `DifferentialGraded.linfUnshuffleTerm`, `DifferentialGraded.IsLInfinityModule`.
* `DifferentialGraded.IsLInfinityModule.rel_one`,
  `DifferentialGraded.IsLInfinityModule.rel_two`.
* `DifferentialGraded.lieHomToUnaryAlt`, `DifferentialGraded.lieHomAction`,
  `DifferentialGraded.isLInfinityModule_of_lieHom`.
-/

@[expose] public section

namespace DifferentialGraded

section LInfinityDefs

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- Tuple formed from `x : Fin (n + 2) → L` by placing the Lie bracket `⁅x i, x j⁆` (`i < j`)
in the first slot followed by the remaining `n` entries in order. -/
def linfPairTuple {n : ℕ} (x : Fin (n + 2) → L) (i j : Fin (n + 2)) (hij : i < j) :
    Fin (n + 1) → L :=
  let i' : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
  Fin.cons ⁅x i, x j⁆ (i'.removeNth (j.removeNth x))

/-- Definitional formula for `linfPairTuple`. -/
theorem linfPairTuple_def {n : ℕ} (x : Fin (n + 2) → L) (i j : Fin (n + 2)) (hij : i < j) :
    linfPairTuple x i j hij =
      let i' : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
      Fin.cons ⁅x i, x j⁆ (i'.removeNth (j.removeNth x)) := rfl

/-- Head evaluation of `linfPairTuple` is the Lie bracket `⁅x i, x j⁆`. -/
@[simp, grind =]
theorem linfPairTuple_zero {n : ℕ} (x : Fin (n + 2) → L) (i j : Fin (n + 2)) (hij : i < j) :
    linfPairTuple x i j hij 0 = ⁅x i, x j⁆ := rfl

private lemma card_le_add_two {n m : ℕ} (I : Finset (Fin (n + 2))) (hI : I.card = m) :
    m ≤ n + 2 := by
  simpa [hI, Fintype.card_fin] using I.card_le_univ

/-- The canonical `(m, n + 2 - m)`-unshuffle permutation associated to an `m`-element subset
`I ⊆ Fin (n + 2)`. -/
noncomputable def unshufflePerm {n m : ℕ} (I : Finset (Fin (n + 2)))
    (hI : I.card = m) : Equiv.Perm (Fin (n + 2)) :=
  let f : Fin (n + 2) → Fin (n + 2) := fun k ↦
    if hk : k.val < m then
      I.orderEmbOfFin hI ⟨k.val, hk⟩
    else
      Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])
        ⟨k.val - m, by omega⟩
  Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    dsimp only [f] at hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hval := congrArg Fin.val ((I.orderEmbOfFin hI).injective hab)
      exact Fin.ext hval
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hmem : I.orderEmbOfFin hI ⟨a.val, ha⟩ ∈ I := Finset.orderEmbOfFin_mem I hI _
      have hmemc : Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])
          ⟨b.val - m, by omega⟩ ∈ Iᶜ := Finset.orderEmbOfFin_mem Iᶜ _ _
      rw [hab] at hmem
      exact False.elim ((Finset.mem_compl.mp hmemc) hmem)
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hmem : I.orderEmbOfFin hI ⟨b.val, hb⟩ ∈ I := Finset.orderEmbOfFin_mem I hI _
      have hmemc : Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])
          ⟨a.val - m, by omega⟩ ∈ Iᶜ := Finset.orderEmbOfFin_mem Iᶜ _ _
      rw [← hab] at hmem
      exact False.elim ((Finset.mem_compl.mp hmemc) hmem)
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hval := congrArg Fin.val
        ((Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])).injective hab)
      dsimp only at hval
      exact Fin.ext (by omega))

/-- On prefix indices `k < m`, `unshufflePerm I hI` reads the sorted elements of `I`. -/
@[simp, grind =]
theorem unshufflePerm_castLE {n m : ℕ} (I : Finset (Fin (n + 2)))
    (hI : I.card = m) (hm : m ≤ n + 2) (k : Fin m) :
    unshufflePerm I hI (Fin.castLE hm k) = I.orderEmbOfFin hI k := by
  rw [unshufflePerm, Equiv.ofBijective_apply]
  simp only [Fin.val_castLE, k.isLt, ↓reduceDIte, Fin.eta]

/-- On suffix indices `m + k`, `unshufflePerm I hI` reads the sorted elements of `Iᶜ`. -/
@[simp, grind =]
theorem unshufflePerm_add_right {n m : ℕ} (I : Finset (Fin (n + 2)))
    (hI : I.card = m) (k : Fin (n + 2 - m)) :
    unshufflePerm I hI ⟨m + k.val, by have := card_le_add_two I hI; omega⟩ =
      Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) k := by
  rw [unshufflePerm, Equiv.ofBijective_apply]
  have hnot : ¬ (m + k.val < m) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1
  ext
  simp

/-- Sign of the canonical `(m, n + 2 - m)`-unshuffle permutation associated to `I`. -/
noncomputable def unshuffleSign {n m : ℕ} (I : Finset (Fin (n + 2)))
    (hI : I.card = m) : ℤˣ :=
  Equiv.Perm.sign (unshufflePerm I hI)

/-- Definitional formula for `unshuffleSign`. -/
theorem unshuffleSign_def {n m : ℕ} (I : Finset (Fin (n + 2)))
    (hI : I.card = m) :
    unshuffleSign I hI = Equiv.Perm.sign (unshufflePerm I hI) := rfl

/-- The Chevalley–Eilenberg bracket term in the arity-`(n + 2)` $L_\infty$-module relation:
`∑_{i < j} (-1)^{i + j - 1} • T n (linfPairTuple x i j)`. -/
def linfChevalleyTerm (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) : M →ₗ[R] M :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
    if hij : i < j then
      (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) - 1) • T n (linfPairTuple x i j hij)
    else 0

/-- Definitional formula for `linfChevalleyTerm`. -/
theorem linfChevalleyTerm_def (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) :
    linfChevalleyTerm T n x =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        if hij : i < j then
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) - 1) • T n (linfPairTuple x i j hij)
        else 0 := rfl

/-- The unshuffle composition term in the arity-`(n + 2)` $L_\infty$-module relation:
`∑_{r : Fin (n + 1)} (-1)^r • ∑_{|I| = r + 1} sign(I) • (T r (x|_I) ∘ₗ T (n - r) (x|_{Iᶜ}))`. -/
noncomputable def linfUnshuffleTerm (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) : M →ₗ[R] M :=
  ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r : ℕ) •
    ∑ I : Finset (Fin (n + 2)),
      if hI : I.card = r.val + 1 then
        have hIc : Iᶜ.card = n - r.val + 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hI]; omega
        unshuffleSign I hI •
          (T r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
            T (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
      else 0

/-- Definitional formula for `linfUnshuffleTerm`. -/
theorem linfUnshuffleTerm_def (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) :
    linfUnshuffleTerm T n x =
      ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r : ℕ) •
        ∑ I : Finset (Fin (n + 2)),
          if hI : I.card = r.val + 1 then
            have hIc : Iᶜ.card = n - r.val + 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hI]; omega
            unshuffleSign I hI •
              (T r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
                T (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
          else 0 := rfl

/-- For `n = 0` (`Fin 2`), `linfChevalleyTerm T 0 ![a, b]` reduces to `T 0 ![⁅a, b⁆]`. -/
@[simp, grind =]
theorem linfChevalleyTerm_zero (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (a b : L) :
    linfChevalleyTerm T 0 ![a, b] = T 0 ![⁅a, b⁆] := by
  rw [linfChevalleyTerm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : ¬ ((1 : Fin 2) < 0) := by decide
  have h00 : ¬ ((0 : Fin 2) < 0) := by decide
  have h11 : ¬ ((1 : Fin 2) < 1) := by decide
  simp only [h01, h00, h10, h11, ↓reduceDIte, add_zero, zero_add, Fin.val_zero, Fin.val_one,
    Nat.sub_self, pow_zero, one_zsmul]
  refine congrArg (T 0) ?_
  ext k
  fin_cases k
  rfl

/-- For `n = 0` (`Fin 2`), `linfUnshuffleTerm T 0 ![a, b]` reduces to the commutator
`T 0 ![a] ∘ₗ T 0 ![b] - T 0 ![b] ∘ₗ T 0 ![a]`. -/
@[simp, grind =]
theorem linfUnshuffleTerm_zero (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1)))
    (a b : L) :
    linfUnshuffleTerm T 0 ![a, b] = T 0 ![a] ∘ₗ T 0 ![b] - T 0 ![b] ∘ₗ T 0 ![a] := by
  rw [linfUnshuffleTerm_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul, zero_add, Nat.sub_zero]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv]
  have h0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have h1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have h0_0 : unshufflePerm ({0} : Finset (Fin 2)) h0 0 = 0 := by
    change unshufflePerm ({0} : Finset (Fin 2)) h0 (Fin.castLE (by omega) (0 : Fin 1)) = 0
    rw [unshufflePerm_castLE]
    simp [Finset.orderEmbOfFin_singleton]
  have h0_1 : unshufflePerm ({0} : Finset (Fin 2)) h0 1 = 1 := by
    change unshufflePerm ({0} : Finset (Fin 2)) h0 ⟨1 + (0 : Fin (0 + 2 - 1)).val, by omega⟩ = 1
    rw [unshufflePerm_add_right]
    simp [hc0, Finset.orderEmbOfFin_singleton]
  have h0_perm : unshufflePerm ({0} : Finset (Fin 2)) h0 = (1 : Equiv.Perm (Fin 2)) := by
    ext k
    fin_cases k
    · exact congrArg Fin.val h0_0
    · exact congrArg Fin.val h0_1
  have h1_0 : unshufflePerm ({1} : Finset (Fin 2)) h1 0 = 1 := by
    change unshufflePerm ({1} : Finset (Fin 2)) h1 (Fin.castLE (by omega) (0 : Fin 1)) = 1
    rw [unshufflePerm_castLE]
    simp [Finset.orderEmbOfFin_singleton]
  have h1_1 : unshufflePerm ({1} : Finset (Fin 2)) h1 1 = 0 := by
    change unshufflePerm ({1} : Finset (Fin 2)) h1 ⟨1 + (0 : Fin (0 + 2 - 1)).val, by omega⟩ = 0
    rw [unshufflePerm_add_right]
    simp [hc1, Finset.orderEmbOfFin_singleton]
  have h1_perm : unshufflePerm ({1} : Finset (Fin 2)) h1 = Equiv.swap (0 : Fin 2) 1 := by
    ext k
    fin_cases k
    · exact congrArg Fin.val h1_0
    · exact congrArg Fin.val h1_1
  have hs0 : unshuffleSign ({0} : Finset (Fin 2)) h0 = 1 := by
    rw [unshuffleSign_def, h0_perm, Equiv.Perm.sign_one]
  have hs1 : unshuffleSign ({1} : Finset (Fin 2)) h1 = -1 := by
    rw [unshuffleSign_def, h1_perm, Equiv.Perm.sign_swap (by decide)]
  have hle0 : (fun k : Fin 1 ↦ ![a, b] (({0} : Finset (Fin 2)).orderEmbOfFin h0 k)) = ![a] := by
    ext k; fin_cases k
    simp [Finset.orderEmbOfFin_singleton]
  have hre0 : (fun k : Fin 1 ↦ ![a, b] (({0} : Finset (Fin 2))ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, h0]) k)) = ![b] := by
    ext k; fin_cases k
    simp [hc0, Finset.orderEmbOfFin_singleton]
  have hle1 : (fun k : Fin 1 ↦ ![a, b] (({1} : Finset (Fin 2)).orderEmbOfFin h1 k)) = ![b] := by
    ext k; fin_cases k
    simp [Finset.orderEmbOfFin_singleton]
  have hre1 : (fun k : Fin 1 ↦ ![a, b] (({1} : Finset (Fin 2))ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, h1]) k)) = ![a] := by
    ext k; fin_cases k
    simp [hc1, Finset.orderEmbOfFin_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have he : ¬ (∅ : Finset (Fin 2)).card = 1 := by decide
  have h01 : ¬ ({0, 1} : Finset (Fin 2)).card = 1 := by decide
  simp only [he, h0, h1, h01, ↓reduceDIte, zero_add, add_zero]
  rw [hs0, hs1, hle0, hre0, hle1, hre1, one_smul, Units.neg_smul, one_smul, ← sub_eq_add_neg]

/-- An **$L_\infty$-module over a Lie algebra `L`**: an internally `ℤ`-graded `R`-module `(M, ℳ)`
equipped with a degree-`+1` square-zero differential `d` and alternating multilinear action maps
`T p : AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1))` of degree `-(p : ℤ)` satisfying the full
hierarchy of quadratic $L_\infty$-module identities. -/
class IsLInfinityModule (ℳ : ℤ → Submodule R M)
    (d : M →ₗ[R] M) (T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1))) : Prop where
  /-- The differential raises homogeneous degree by `1`. -/
  d_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)
  /-- The differential squares to zero. -/
  d_sq_zero : d ∘ₗ d = 0
  /-- Each `(p + 1)`-ary action map has degree `-p`. -/
  bracket_mem : ∀ (p : ℕ) ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄, m ∈ ℳ q →
    T p x m ∈ ℳ (q - (p : ℤ))
  /-- Arity-`1` relation: `T 0 ![x]` is a chain map for `d`. -/
  rel_zero : ∀ x : L, d ∘ₗ T 0 ![x] = T 0 ![x] ∘ₗ d
  /-- Arity-`(n + 2)` quadratic $L_\infty$-module relation. -/
  rel_succ : ∀ (n : ℕ) (x : Fin (n + 2) → L),
    d ∘ₗ T (n + 1) x - (-1 : ℤ) ^ (n + 1) • (T (n + 1) x ∘ₗ d) =
      linfChevalleyTerm T n x - linfUnshuffleTerm T n x

/-- Characterization of `IsLInfinityModule` by its five defining axioms. -/
@[simp, grind =]
theorem isLInfinityModule_iff {ℳ : ℤ → Submodule R M} {d : M →ₗ[R] M}
    {T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1))} :
    IsLInfinityModule ℳ d T ↔
      (∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)) ∧
      d ∘ₗ d = 0 ∧
      (∀ (p : ℕ) ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄, m ∈ ℳ q →
        T p x m ∈ ℳ (q - (p : ℤ))) ∧
      (∀ x : L, d ∘ₗ T 0 ![x] = T 0 ![x] ∘ₗ d) ∧
      (∀ (n : ℕ) (x : Fin (n + 2) → L),
        d ∘ₗ T (n + 1) x - (-1 : ℤ) ^ (n + 1) • (T (n + 1) x ∘ₗ d) =
          linfChevalleyTerm T n x - linfUnshuffleTerm T n x) :=
  ⟨fun h ↦ ⟨h.d_mem, h.d_sq_zero, h.bracket_mem, h.rel_zero, h.rel_succ⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsLInfinityModule

variable {ℳ : ℤ → Submodule R M} {d : M →ₗ[R] M}
  {T : ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1))}

/-- Arity-`2` $L_\infty$-module relation: `T 1 ![a, b]` is a chain homotopy witnessing the failure
of `T 0` to be a strict Lie homomorphism:
`d ∘ T 1 ![a, b] + T 1 ![a, b] ∘ d = T 0 ![⁅a, b⁆] - [T 0 ![a], T 0 ![b]]`. -/
theorem rel_one (hT : IsLInfinityModule ℳ d T) (a b : L) :
    d ∘ₗ T 1 ![a, b] + T 1 ![a, b] ∘ₗ d =
      T 0 ![⁅a, b⁆] - (T 0 ![a] ∘ₗ T 0 ![b] - T 0 ![b] ∘ₗ T 0 ![a]) := by
  have h := hT.rel_succ 0 ![a, b]
  simp only [zero_add, pow_one, neg_smul, one_smul, sub_neg_eq_add, linfChevalleyTerm_zero,
    linfUnshuffleTerm_zero] at h
  exact h

/-- Arity-`3` $L_\infty$-module relation at `n = 1` (`Fin 3`). -/
theorem rel_two (hT : IsLInfinityModule ℳ d T) (x : Fin 3 → L) :
    d ∘ₗ T 2 x - (T 2 x ∘ₗ d) = linfChevalleyTerm T 1 x - linfUnshuffleTerm T 1 x := by
  have h := hT.rel_succ 1 x
  simpa only [show (-1 : ℤ) ^ (1 + 1) = 1 from by norm_num, one_zsmul] using h

end IsLInfinityModule

/-- The `1`-ary alternating map `![x] ↦ ρ x` associated to a Lie algebra representation
`ρ : L →ₗ⁅R⁆ Module.End R M`. -/
def lieHomToUnaryAlt (ρ : L →ₗ⁅R⁆ Module.End R M) :
    AlternatingMap R L (M →ₗ[R] M) (Fin 1) :=
  AlternatingMap.ofSubsingleton R L (M →ₗ[R] M) (0 : Fin 1) ρ.toLinearMap

/-- Evaluation of `lieHomToUnaryAlt ρ` on a `1`-tuple. -/
@[simp, grind =]
theorem lieHomToUnaryAlt_apply (ρ : L →ₗ⁅R⁆ Module.End R M) (x : Fin 1 → L) :
    lieHomToUnaryAlt ρ x = ρ (x 0) := rfl

/-- The family of `L_\infty`-module action brackets concentrated in arity `1` induced by a Lie
algebra representation `ρ : L →ₗ⁅R⁆ Module.End R M`. -/
def lieHomAction (ρ : L →ₗ⁅R⁆ Module.End R M) :
    ∀ p : ℕ, AlternatingMap R L (M →ₗ[R] M) (Fin (p + 1))
  | 0 => lieHomToUnaryAlt ρ
  | _ + 1 => 0

/-- At `p = 0`, `lieHomAction ρ 0` equals `lieHomToUnaryAlt ρ`. -/
@[simp, grind =]
theorem lieHomAction_zero (ρ : L →ₗ⁅R⁆ Module.End R M) :
    lieHomAction ρ 0 = lieHomToUnaryAlt ρ := rfl

/-- For `p ≥ 1`, `lieHomAction ρ (p + 1)` vanishes identically. -/
@[simp, grind =]
theorem lieHomAction_succ (ρ : L →ₗ⁅R⁆ Module.End R M) (p : ℕ) :
    lieHomAction ρ (p + 1) = 0 := rfl

private lemma comp_lieHomAction_eq_zero (ρ : L →ₗ⁅R⁆ Module.End R M) {p q : ℕ}
    (hpq : p ≠ 0 ∨ q ≠ 0) (v₁ : Fin (p + 1) → L) (v₂ : Fin (q + 1) → L) :
    lieHomAction ρ p v₁ ∘ₗ lieHomAction ρ q v₂ = 0 := by
  rcases hpq with hp | hq
  · cases p with
    | zero => exact False.elim (hp rfl)
    | succ _ => simp
  · cases q with
    | zero => exact False.elim (hq rfl)
    | succ _ => simp

/-- Any degree-`0` Lie algebra representation `ρ : L →ₗ⁅R⁆ Module.End R M` commuting with `d`
yields a strict `IsLInfinityModule` concentrated in arity `1` (`lieHomAction ρ`). -/
theorem isLInfinityModule_of_lieHom {ℳ : ℤ → Submodule R M} {d : M →ₗ[R] M}
    (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)) (hd_sq : d ∘ₗ d = 0)
    (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hρ_mem : ∀ (x : L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → ρ x m ∈ ℳ q)
    (hρ_comm : ∀ x : L, d ∘ₗ ρ x = ρ x ∘ₗ d) :
    IsLInfinityModule ℳ d (lieHomAction ρ) := by
  refine
    { d_mem := hd_mem
      d_sq_zero := hd_sq
      bracket_mem := fun p q x m hm ↦ ?_
      rel_zero := fun x ↦ hρ_comm x
      rel_succ := fun n x ↦ ?_ }
  · cases p with
    | zero => simpa using hρ_mem (x 0) hm
    | succ k => simp [zero_mem]
  · cases n with
    | zero =>
      have hx : x = ![x 0, x 1] := by
        ext i; fin_cases i <;> rfl
      rw [hx]
      simp only [zero_add, pow_one, neg_smul, one_smul, sub_neg_eq_add, lieHomAction_succ,
        zero_apply, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
      rw [linfChevalleyTerm_zero, linfUnshuffleTerm_zero]
      change 0 = ρ ⁅x 0, x 1⁆ - (ρ (x 0) ∘ₗ ρ (x 1) - ρ (x 1) ∘ₗ ρ (x 0))
      rw [ρ.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, sub_self]
    | succ k =>
      simp only [lieHomAction_succ, zero_apply, LinearMap.comp_zero,
        LinearMap.zero_comp, smul_zero, sub_self]
      have hchev : linfChevalleyTerm (lieHomAction ρ) (k + 1) x = 0 := by
        rw [linfChevalleyTerm_def]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs <;> simp
      have hunsh : linfUnshuffleTerm (lieHomAction ρ) (k + 1) x = 0 := by
        rw [linfUnshuffleTerm_def]
        refine Finset.sum_eq_zero fun r _ ↦
          smul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ ↦ ?_)
        split_ifs with hI
        · dsimp only
          have hpq : r.val ≠ 0 ∨ k + 1 - r.val ≠ 0 := by
            by_cases hr : r.val = 0
            · exact Or.inr (by rw [hr, Nat.sub_zero]; exact Nat.succ_ne_zero k)
            · exact Or.inl hr
          rw [comp_lieHomAction_eq_zero ρ hpq, smul_zero]
        · rfl
      rw [hchev, hunsh, sub_zero]

end LInfinityDefs

end DifferentialGraded
