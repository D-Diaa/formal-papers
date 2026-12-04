/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.PureBraidOrderability
public import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Infinite-Strand Artin Braid Groups and Stabilized Pure Braid Bi-Orderability

This module constructs the infinite-strand Artin braid group `Braid.InfiniteBraidGroup` ($B_\infty$)
as the directed colimit of `TauCeti.BraidGroup n` along prefix strand inclusions
`TauCeti.BraidGroup.prefixIncl`, together with its stabilized strand-permutation homomorphism onto
finitely supported permutations of `ℕ`, its infinite pure braid subgroup
`Braid.InfiniteBraidGroup.pureSubgroup` ($P_\infty$), the induced bi-orderability of $P_\infty$
under standard Lean axioms, and the Garside conjugation-swap obstruction showing that
`Braid.InfiniteBraidGroup` is not bi-orderable.

## Main definitions

- `TauCeti.BraidGroup.instDirectedSystemPrefixIncl`: directed-system instance for
  `TauCeti.BraidGroup n` along `TauCeti.BraidGroup.prefixIncl`.
- `Braid.InfiniteBraidGroup`, `Braid.extendPerm`, `Braid.InfiniteBraidGroup.of`,
  `Braid.InfiniteBraidGroup.sigma`, `Braid.InfiniteBraidGroup.exponentSum`,
  `Braid.InfiniteBraidGroup.permHom`: the infinite-strand Artin braid group $B_\infty$, elementary
  crossings, stabilized exponent sum, and stabilized strand-permutation homomorphism onto finitely
  supported permutations of `ℕ`.
- `Braid.InfiniteBraidGroup.pureSubgroup`, `Braid.InfiniteBraidGroup.pureOf`,
  `Braid.InfiniteBraidGroup.pureBiPositiveCone`: the infinite pure braid subgroup $P_\infty$,
  finite-strand pure embeddings, and the stabilized combing bi-positive cone.

## Main results

- `Braid.extendPerm_injective`, `Braid.extendPerm_permHom_prefixIncl`,
  `Braid.InfiniteBraidGroup.of_injective`, `Braid.InfiniteBraidGroup.exists_of`,
  `Braid.InfiniteBraidGroup.exists_of_ge`, `Braid.InfiniteBraidGroup.sigma_mul_sigma_comm`,
  `Braid.InfiniteBraidGroup.sigma_braid`, `Braid.InfiniteBraidGroup.sigma_ne_one`,
  `Braid.InfiniteBraidGroup.closure_range_sigma`, `Braid.InfiniteBraidGroup.orderOf_sigma`:
  injective colimit stabilization and Artin presentation properties of $B_\infty$.
- `Braid.InfiniteBraidGroup.mem_range_permHom_iff`,
  `Braid.InfiniteBraidGroup.mem_pureSubgroup_of_iff`, `Braid.InfiniteBraidGroup.pureOf_injective`,
  `Braid.InfiniteBraidGroup.exists_pureOf`, `Braid.InfiniteBraidGroup.exists_pureOf_ge`:
  identification of `permHom.range` with finitely supported permutations of `ℕ` and exhaustion of
  $P_\infty$ by finite pure braid groups.
- `Braid.InfiniteBraidGroup.mem_pureBiPositiveCone_pureOf_iff`,
  `Braid.InfiniteBraidGroup.isBiPositiveCone_pureBiPositiveCone`,
  `Braid.InfiniteBraidGroup.isBiOrderable_pureSubgroup`,
  `Braid.InfiniteBraidGroup.isLeftOrderable_pureSubgroup`,
  `Braid.InfiniteBraidGroup.isLocallyIndicable_pureSubgroup`,
  `Braid.InfiniteBraidGroup.hasUniqueRoots_pureSubgroup`,
  `Braid.InfiniteBraidGroup.isMulTorsionFree_pureSubgroup`,
  `Braid.InfiniteBraidGroup.not_isBiOrderable`,
  `Braid.InfiniteBraidGroup.nontrivial_nonabelian_biOrderable_pureSubgroup`:
  bi-orderability, local indicability, unique roots, and torsion-freeness of $P_\infty$ contrasted
  with non-bi-orderability of $B_\infty$, together with a nontrivial nonabelian witness.

## References

- P. Dehornoy, I. Dynnikov, D. Rolfsen, and B. Wiest, *Ordering Braids*, Mathematical Surveys and
  Monographs, Vol. 148, American Mathematical Society, 2008, `doi:10.1090/surv/148`.
- D. M. Kim and D. Rolfsen, *An ordering for groups of pure braids and fibre-type hyperplane
  arrangements*, Canadian Journal of Mathematics 55 (2003), 822–838,
  `doi:10.4153/cjm-2003-034-2`.
-/

public section

/-! ### 1. Directed System of Finite-Strand Braid Groups -/

namespace TauCeti.BraidGroup

/-- The prefix strand inclusions `prefixIncl m n h : BraidGroup m →* BraidGroup n` (`m ≤ n`) form
a directed system indexed by `ℕ`. -/
instance instDirectedSystemPrefixIncl :
    DirectedSystem (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h) where
  map_self {_} b := prefixIncl_refl _ b
  map_map {_ _ _} hlm hmn b := prefixIncl_trans hlm hmn b

end TauCeti.BraidGroup

/-! ### 2. The Infinite-Strand Braid Group $B_\infty$ and Pure Subgroup $P_\infty$ -/

namespace Braid

open TauCeti TauCeti.BraidGroup

/-- The **infinite-strand Artin braid group** $B_\infty$, realized as the directed colimit of
`TauCeti.BraidGroup n` along prefix strand inclusions `TauCeti.BraidGroup.prefixIncl m n h`. -/
abbrev InfiniteBraidGroup : Type :=
  DirectLimit (fun n : ℕ ↦ TauCeti.BraidGroup n)
    (fun m n h ↦ TauCeti.BraidGroup.prefixIncl m n h)

/-- Canonical extension of a finite-strand permutation `σ : Equiv.Perm (Fin n)` to `Equiv.Perm ℕ`,
acting by `σ` on `{0, …, n - 1}` and fixing all `k ≥ n`. -/
def extendPerm (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm ℕ where
  toFun σ :=
    { toFun k := if hk : k < n then (σ ⟨k, hk⟩).1 else k
      invFun k := if hk : k < n then (σ.symm ⟨k, hk⟩).1 else k
      left_inv k := by
        by_cases hk : k < n
        · have hlt := (σ ⟨k, hk⟩).2
          simp [hk, hlt]
        · simp [hk]
      right_inv k := by
        by_cases hk : k < n
        · have hlt := (σ.symm ⟨k, hk⟩).2
          simp [hk, hlt]
        · simp [hk] }
  map_one' := by
    ext k
    by_cases hk : k < n <;> simp
  map_mul' σ τ := by
    ext k
    by_cases hk : k < n
    · have hlt := (τ ⟨k, hk⟩).2
      simp [hk, hlt]
    · simp [hk]

/-- Pointwise evaluation formula for `Braid.extendPerm n σ` on `k : ℕ`. -/
theorem extendPerm_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    extendPerm n σ k = if hk : k < n then (σ ⟨k, hk⟩).1 else k :=
  (rfl)

/-- Evaluating `Braid.extendPerm n σ` on `k < n` gives `(σ ⟨k, hk⟩).1`. -/
@[simp, grind =] theorem extendPerm_apply_of_lt {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k < n) :
    extendPerm n σ k = (σ ⟨k, hk⟩).1 :=
  dite_eq_left_of_eq_true (eq_true hk)

/-- Evaluating `Braid.extendPerm n σ` on `k ≥ n` fixes `k`. -/
@[simp, grind =] theorem extendPerm_apply_of_ge {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : n ≤ k) :
    extendPerm n σ k = k :=
  dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hk))

/-- The permutation-extension homomorphism `Braid.extendPerm n` into `Equiv.Perm ℕ` is injective.
-/
theorem extendPerm_injective (n : ℕ) : Function.Injective (extendPerm n) := by
  intro σ τ h
  ext ⟨k, hk⟩
  have hk_eq := Equiv.Perm.ext_iff.mp h k
  simpa only [extendPerm_apply_of_lt _ hk] using hk_eq

/-- Compatibility of `Braid.extendPerm` with `permHom` along prefix strand inclusions
`prefixIncl`. -/
theorem extendPerm_permHom_prefixIncl {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) :
    extendPerm n (permHom n (prefixIncl m n h b)) = extendPerm m (permHom m b) := by
  ext k
  by_cases hkm : k < m
  · have hkn : k < n := Nat.lt_of_lt_of_le hkm h
    rw [extendPerm_apply_of_lt _ hkn, extendPerm_apply_of_lt _ hkm, permHom_prefixIncl]
    simp [hkm]
  · rw [extendPerm_apply_of_ge _ (Nat.le_of_not_lt hkm)]
    by_cases hkn : k < n
    · rw [extendPerm_apply_of_lt _ hkn, permHom_prefixIncl]
      simp [hkm]
    · rw [extendPerm_apply_of_ge _ (Nat.le_of_not_lt hkn)]

namespace InfiniteBraidGroup

/-- Canonical group homomorphism `BraidGroup n →* InfiniteBraidGroup` into the colimit. -/
noncomputable def of (n : ℕ) : BraidGroup n →* InfiniteBraidGroup :=
  TauCeti.DirectLimit.Monoid.of (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h) n

/-- Definitional formula for `Braid.InfiniteBraidGroup.of`. -/
theorem of_def (n : ℕ) :
    of n =
      TauCeti.DirectLimit.Monoid.of (fun n : ℕ ↦ BraidGroup n)
        (fun m n h ↦ prefixIncl m n h) n :=
  (rfl)

/-- Colimit compatibility of `Braid.InfiniteBraidGroup.of` with `prefixIncl`. -/
@[simp, grind =] theorem of_prefixIncl {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) :
    of n (prefixIncl m n h b) = of m b :=
  TauCeti.DirectLimit.Monoid.of_f h b

/-- Compatibility of `Braid.InfiniteBraidGroup.of` with `castSuccHom`. -/
@[grind =] theorem of_castSuccHom (n : ℕ) (b : BraidGroup n) :
    of (n + 1) (castSuccHom n b) = of n b := by
  have hsucc : prefixIncl n (n + 1) (Nat.le_succ n) = castSuccHom n :=
    BraidGroup.hom_ext fun i ↦ by rw [prefixIncl_sigma, castSuccHom_sigma]
  rw [← hsucc, of_prefixIncl]

/-- Compatibility of `Braid.InfiniteBraidGroup.of` with `strandIncl`. -/
@[simp, grind =] theorem of_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    of (n + 2) (strandIncl b) = of (n + 1) b := by
  rw [← castSuccHom_succ, of_castSuccHom]

/-- Every finite-strand embedding `Braid.InfiniteBraidGroup.of n : BraidGroup n →*
InfiniteBraidGroup` is injective. -/
theorem of_injective (n : ℕ) : Function.Injective (of n) := by
  intro a b hab
  rw [of_def, TauCeti.DirectLimit.Monoid.of_apply, TauCeti.DirectLimit.Monoid.of_apply] at hab
  exact DirectLimit.mk_injective (fun m k h ↦ prefixIncl m k h)
    (fun _ _ hij ↦ prefixIncl_injective hij) n hab

/-- Every element of `Braid.InfiniteBraidGroup` comes from `BraidGroup n` for some `n : ℕ`. -/
theorem exists_of (x : InfiniteBraidGroup) :
    ∃ n : ℕ, ∃ b : BraidGroup n, of n b = x := by
  obtain ⟨n, b, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, b, TauCeti.DirectLimit.Monoid.of_apply n b⟩

/-- Every element of `Braid.InfiniteBraidGroup` has a representative in `BraidGroup n` for some
`n ≥ m`. -/
theorem exists_of_ge (x : InfiniteBraidGroup) (m : ℕ) :
    ∃ n ≥ m, ∃ b : BraidGroup n, of n b = x := by
  obtain ⟨k, b₀, rfl⟩ := exists_of x
  exact ⟨max k m, le_max_right k m, prefixIncl k (max k m) (le_max_left k m) b₀,
    of_prefixIncl _ b₀⟩

/-- The `i`-th elementary Artin crossing `σ_i` in `Braid.InfiniteBraidGroup`, crossing strands `i`
and `i + 1`. -/
noncomputable def sigma (i : ℕ) : InfiniteBraidGroup :=
  of (i + 2) (BraidGroup.sigma ⟨i, by omega⟩)

/-- Definitional formula for `Braid.InfiniteBraidGroup.sigma`. -/
theorem sigma_def (i : ℕ) :
    sigma i = of (i + 2) (BraidGroup.sigma ⟨i, by omega⟩) :=
  (rfl)

/-- Every finite-strand elementary crossing `BraidGroup.sigma i` maps to `sigma i.1` in
`Braid.InfiniteBraidGroup`. -/
@[simp, grind =] theorem of_sigma {n : ℕ} (i : Fin (n - 1)) :
    of n (BraidGroup.sigma i) = sigma i.1 := by
  have hn : i.1 + 2 ≤ n := by have := i.2; omega
  rw [sigma_def, ← of_prefixIncl hn, prefixIncl_sigma]

/-- Distant elementary crossings in `Braid.InfiniteBraidGroup` commute (`i + 2 ≤ j ∨ j + 2 ≤ i`).
-/
theorem sigma_mul_sigma_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    sigma i * sigma j = sigma j * sigma i := by
  let N := max i j + 2
  have hi : i < N - 1 := by omega
  have hj : j < N - 1 := by omega
  rw [← of_sigma ⟨i, hi⟩, ← of_sigma ⟨j, hj⟩, ← map_mul, ← map_mul]
  exact congrArg (of N) (BraidGroup.sigma_mul_sigma_comm (by simpa using h))

/-- Adjacent elementary crossings in `Braid.InfiniteBraidGroup` satisfy the Artin braid relation.
-/
theorem sigma_braid {i j : ℕ} (h : i + 1 = j ∨ j + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  let N := max i j + 2
  have hi : i < N - 1 := by omega
  have hj : j < N - 1 := by omega
  rw [← of_sigma ⟨i, hi⟩, ← of_sigma ⟨j, hj⟩, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg (of N) (BraidGroup.sigma_braid (by simpa using h))

/-- Every elementary crossing `sigma i` in `Braid.InfiniteBraidGroup` is nontrivial. -/
@[simp] theorem sigma_ne_one (i : ℕ) : sigma i ≠ 1 := fun h ↦
  BraidGroup.sigma_ne_one ⟨i, by omega⟩
    (of_injective (i + 2) (h.trans (map_one (of (i + 2))).symm))

/-- The elementary crossings `{sigma i | i : ℕ}` generate `Braid.InfiniteBraidGroup`. -/
theorem closure_range_sigma : Subgroup.closure (Set.range sigma) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨n, b, rfl⟩ := exists_of x
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => rw [of_sigma]; exact Subgroup.subset_closure ⟨i.1, rfl⟩
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  | inv _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- Stabilized Artin exponent-sum homomorphism `InfiniteBraidGroup →* Multiplicative ℤ`. -/
noncomputable def exponentSum : InfiniteBraidGroup →* Multiplicative ℤ :=
  TauCeti.DirectLimit.Monoid.lift
    (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h)
    (fun n ↦ ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)))
    fun _ _ h b ↦ exponentSum_prefixIncl h b

/-- Definitional formula for `Braid.InfiniteBraidGroup.exponentSum`. -/
theorem exponentSum_def :
    exponentSum =
      TauCeti.DirectLimit.Monoid.lift
        (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h)
        (fun n ↦ ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)))
        fun _ _ h b ↦ exponentSum_prefixIncl h b :=
  (rfl)

/-- `Braid.InfiniteBraidGroup.exponentSum` restricts to `ArtinGroup.exponentSum` on
`BraidGroup n`. -/
@[simp, grind =] theorem exponentSum_of (n : ℕ) (b : BraidGroup n) :
    exponentSum (of n b) = ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b :=
  TauCeti.DirectLimit.Monoid.lift_of _ _ n b

/-- Each elementary crossing `sigma i` has Artin exponent sum `1`. -/
@[simp, grind =] theorem exponentSum_sigma (i : ℕ) :
    exponentSum (sigma i) = Multiplicative.ofAdd 1 := by
  rw [sigma_def, exponentSum_of, BraidGroup.exponentSum_sigma]

/-- Every elementary crossing `sigma i` in `Braid.InfiniteBraidGroup` has infinite order. -/
@[simp] theorem orderOf_sigma (i : ℕ) : orderOf (sigma i) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk hpow
  have hexp := congrArg (Multiplicative.toAdd ∘ exponentSum) hpow
  simp only [Function.comp_apply, map_pow, exponentSum_sigma, ← ofAdd_nsmul, nsmul_eq_mul,
    mul_one, toAdd_ofAdd, map_one, toAdd_one] at hexp
  omega

/-- `Braid.InfiniteBraidGroup` is nontrivial. -/
instance instNontrivial : Nontrivial InfiniteBraidGroup :=
  ⟨⟨sigma 0, 1, sigma_ne_one 0⟩⟩

/-- Stabilized strand-permutation homomorphism `InfiniteBraidGroup →* Equiv.Perm ℕ` induced by
`Braid.extendPerm n ∘ BraidGroup.permHom n`. -/
noncomputable def permHom : InfiniteBraidGroup →* Equiv.Perm ℕ :=
  TauCeti.DirectLimit.Monoid.lift
    (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h)
    (fun n ↦ (extendPerm n).comp (BraidGroup.permHom n))
    fun _ _ h b ↦ extendPerm_permHom_prefixIncl h b

/-- Definitional formula for `Braid.InfiniteBraidGroup.permHom`. -/
theorem permHom_def :
    permHom =
      TauCeti.DirectLimit.Monoid.lift
        (fun n : ℕ ↦ BraidGroup n) (fun m n h ↦ prefixIncl m n h)
        (fun n ↦ (extendPerm n).comp (BraidGroup.permHom n))
        fun _ _ h b ↦ extendPerm_permHom_prefixIncl h b :=
  (rfl)

/-- Evaluating `Braid.InfiniteBraidGroup.permHom` on `of n b` gives `extendPerm n (permHom n b)`.
-/
@[simp, grind =] theorem permHom_of (n : ℕ) (b : BraidGroup n) :
    permHom (of n b) = extendPerm n (BraidGroup.permHom n b) :=
  TauCeti.DirectLimit.Monoid.lift_of _ _ n b

/-- Under `Braid.InfiniteBraidGroup.permHom`, `sigma i` maps to the adjacent transposition
`Equiv.swap i (i + 1)`. -/
@[simp, grind =] theorem permHom_sigma (i : ℕ) :
    permHom (sigma i) = Equiv.swap i (i + 1) := by
  ext k
  rw [sigma_def, permHom_of, BraidGroup.permHom_sigma]
  by_cases hk : k < i + 2
  · rw [extendPerm_apply_of_lt _ hk, val_transposition_apply, Equiv.swap_apply_def]
  · rw [extendPerm_apply_of_ge _ (Nat.le_of_not_lt hk),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The image of `Braid.InfiniteBraidGroup.permHom` is precisely the subgroup of finitely
supported permutations of `ℕ`. -/
theorem mem_range_permHom_iff {π : Equiv.Perm ℕ} :
    π ∈ permHom.range ↔ {k : ℕ | π k ≠ k}.Finite := by
  refine ⟨?_, fun hfin ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨n, b, rfl⟩ := exists_of x
    refine (Finset.finite_toSet (Finset.range n)).subset fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (by rw [permHom_of, extendPerm_apply_of_ge _ (Nat.le_of_not_lt hge)])
  · let N := hfin.toFinset.sup id + 1
    have hfix : ∀ k : ℕ, N ≤ k → π k = k := by
      intro k hk
      by_contra hne
      have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
      have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    have hlt_map :
        ∀ (τ : Equiv.Perm ℕ), (∀ k, N ≤ k → τ k = k) → ∀ i : Fin N, τ i.1 < N := by
      intro τ hτ i
      by_contra hge
      have h1 := hτ (τ i.1) (Nat.le_of_not_lt hge)
      have h2 : τ i.1 = i.1 := τ.injective h1
      have := i.2
      omega
    have hfix_symm : ∀ k : ℕ, N ≤ k → π.symm k = k := fun k hk ↦
      (π.symm_apply_eq).mpr (hfix k hk).symm
    let σ : Equiv.Perm (Fin N) :=
      { toFun i := ⟨π i.1, hlt_map π hfix i⟩
        invFun i := ⟨π.symm i.1, hlt_map π.symm hfix_symm i⟩
        left_inv i := Fin.ext (π.symm_apply_apply i.1)
        right_inv i := Fin.ext (π.apply_symm_apply i.1) }
    obtain ⟨b, hb⟩ := BraidGroup.permHom_surjective N σ
    refine ⟨of N b, ?_⟩
    ext k
    rw [permHom_of, hb]
    by_cases hk : k < N
    · rw [extendPerm_apply_of_lt _ hk]
      rfl
    · rw [extendPerm_apply_of_ge _ (Nat.le_of_not_lt hk), hfix k (Nat.le_of_not_lt hk)]

/-- The **infinite pure braid subgroup** $P_\infty = \ker(\pi_\infty) \le B_\infty$. -/
noncomputable def pureSubgroup : Subgroup InfiniteBraidGroup :=
  permHom.ker

/-- Definitional formula for `Braid.InfiniteBraidGroup.pureSubgroup`. -/
theorem pureSubgroup_def : pureSubgroup = permHom.ker :=
  (rfl)

/-- Membership in `Braid.InfiniteBraidGroup.pureSubgroup` means triviality under `permHom`. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {x : InfiniteBraidGroup} :
    x ∈ pureSubgroup ↔ permHom x = 1 := Iff.rfl

/-- `Braid.InfiniteBraidGroup.pureSubgroup` is a normal subgroup of `InfiniteBraidGroup`. -/
instance instNormalPureSubgroup : pureSubgroup.Normal :=
  permHom.normal_ker

/-- A finite-strand braid `b : BraidGroup n` maps into `Braid.InfiniteBraidGroup.pureSubgroup` if
and only if `b ∈ BraidGroup.pureSubgroup n`. -/
@[grind =] theorem mem_pureSubgroup_of_iff {n : ℕ} {b : BraidGroup n} :
    of n b ∈ pureSubgroup ↔ b ∈ BraidGroup.pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_of, ← map_one (extendPerm n),
    (extendPerm_injective n).eq_iff, BraidGroup.mem_pureSubgroup]

/-- No elementary crossing `sigma i` lies in `Braid.InfiniteBraidGroup.pureSubgroup`. -/
theorem sigma_notMem_pureSubgroup (i : ℕ) : sigma i ∉ pureSubgroup := by
  rw [sigma_def, mem_pureSubgroup_of_iff]
  exact BraidGroup.sigma_not_mem_pureSubgroup ⟨i, by omega⟩

/-- Every squared crossing `sigma i ^ 2` lies in `Braid.InfiniteBraidGroup.pureSubgroup`. -/
theorem sigma_sq_mem_pureSubgroup (i : ℕ) : sigma i ^ 2 ∈ pureSubgroup := by
  rw [sigma_def, ← map_pow, mem_pureSubgroup_of_iff]
  exact BraidGroup.sigma_sq_mem_pureSubgroup ⟨i, by omega⟩

/-- Canonical embedding `BraidGroup.pureSubgroup n →* InfiniteBraidGroup.pureSubgroup`. -/
noncomputable def pureOf (n : ℕ) : BraidGroup.pureSubgroup n →* pureSubgroup where
  toFun p := ⟨of n p.1, mem_pureSubgroup_of_iff.mpr p.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p.1 q.1)

/-- Definitional formula for `Braid.InfiniteBraidGroup.pureOf`. -/
theorem pureOf_def (n : ℕ) (p : BraidGroup.pureSubgroup n) :
    pureOf n p = ⟨of n p.1, mem_pureSubgroup_of_iff.mpr p.2⟩ :=
  (rfl)

/-- Coercing `pureOf n p` to `InfiniteBraidGroup` equals `of n p.1`. -/
@[simp, grind =] theorem coe_pureOf_apply (n : ℕ) (p : BraidGroup.pureSubgroup n) :
    (pureOf n p : InfiniteBraidGroup) = of n p.1 := (rfl)

/-- Compatibility of `pureOf` with `purePrefixIncl`. -/
@[simp, grind =] theorem pureOf_purePrefixIncl {m n : ℕ} (h : m ≤ n)
    (p : BraidGroup.pureSubgroup m) :
    pureOf n (purePrefixIncl m n h p) = pureOf m p :=
  Subtype.ext <| by rw [coe_pureOf_apply, coe_purePrefixIncl_apply, of_prefixIncl, coe_pureOf_apply]

/-- Compatibility of `pureOf` with `pureCastSuccHom`. -/
@[grind =] theorem pureOf_pureCastSuccHom (n : ℕ) (p : BraidGroup.pureSubgroup n) :
    pureOf (n + 1) (pureCastSuccHom n p) = pureOf n p := by
  ext
  rw [coe_pureOf_apply, coe_pureCastSuccHom_apply, of_castSuccHom, coe_pureOf_apply]

/-- Every finite pure braid embedding `pureOf n` into `Braid.InfiniteBraidGroup.pureSubgroup` is
injective. -/
theorem pureOf_injective (n : ℕ) : Function.Injective (pureOf n) :=
  fun _ _ h ↦ Subtype.ext (of_injective n (congrArg Subtype.val h))

/-- Every element of `Braid.InfiniteBraidGroup.pureSubgroup` lies in the image of `pureOf n` for
some `n`. -/
theorem exists_pureOf (x : pureSubgroup) :
    ∃ n : ℕ, ∃ p : BraidGroup.pureSubgroup n, pureOf n p = x := by
  obtain ⟨n, b, hb⟩ := exists_of x.1
  have hp : b ∈ BraidGroup.pureSubgroup n :=
    mem_pureSubgroup_of_iff.mp (hb.symm ▸ x.2)
  exact ⟨n, ⟨b, hp⟩, Subtype.ext hb⟩

/-- Every element of `Braid.InfiniteBraidGroup.pureSubgroup` lies in the image of `pureOf n` for
some `n ≥ m`. -/
theorem exists_pureOf_ge (x : pureSubgroup) (m : ℕ) :
    ∃ n ≥ m, ∃ p : BraidGroup.pureSubgroup n, pureOf n p = x := by
  obtain ⟨n, hm, b, hb⟩ := exists_of_ge x.1 m
  have hp : b ∈ BraidGroup.pureSubgroup n :=
    mem_pureSubgroup_of_iff.mp (hb.symm ▸ x.2)
  exact ⟨n, hm, ⟨b, hp⟩, Subtype.ext hb⟩

/-- Stabilized bi-positive cone on `Braid.InfiniteBraidGroup.pureSubgroup`, formed as the directed
union of the inclusion-compatible cones `BraidGroup.pureBiPositiveCone n`. -/
noncomputable def pureBiPositiveCone : Set pureSubgroup :=
  ⋃ n : ℕ, pureOf n '' BraidGroup.pureBiPositiveCone n

/-- Definitional formula for `Braid.InfiniteBraidGroup.pureBiPositiveCone`. -/
theorem pureBiPositiveCone_def :
    pureBiPositiveCone = ⋃ n : ℕ, pureOf n '' BraidGroup.pureBiPositiveCone n :=
  (rfl)

/-- `pureOf n` strictly reflects and preserves membership in `pureBiPositiveCone`. -/
@[simp, grind =] theorem mem_pureBiPositiveCone_pureOf_iff {n : ℕ}
    {p : BraidGroup.pureSubgroup n} :
    pureOf n p ∈ pureBiPositiveCone ↔ p ∈ BraidGroup.pureBiPositiveCone n := by
  rw [pureBiPositiveCone_def, Set.mem_iUnion]
  refine ⟨?_, fun hp ↦ ⟨n, p, hp, rfl⟩⟩
  rintro ⟨m, q, hq, hqp⟩
  let N := max m n
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have heq : purePrefixIncl m N hmN q = purePrefixIncl n N hnN p :=
    pureOf_injective N (by rw [pureOf_purePrefixIncl, pureOf_purePrefixIncl, hqp])
  have hqN : purePrefixIncl m N hmN q ∈ BraidGroup.pureBiPositiveCone N :=
    (mem_pureBiPositiveCone_purePrefixIncl_iff hmN).mpr hq
  exact (mem_pureBiPositiveCone_purePrefixIncl_iff hnN).mp (heq ▸ hqN)

/-- `Braid.InfiniteBraidGroup.pureBiPositiveCone` is a bi-positive cone on
`Braid.InfiniteBraidGroup.pureSubgroup`. -/
theorem isBiPositiveCone_pureBiPositiveCone :
    Group.IsBiPositiveCone pureBiPositiveCone := by
  refine ⟨⟨fun {x y} hx hy ↦ ?_, ?_, fun x ↦ ?_⟩, fun g {x} hx ↦ ?_⟩
  · obtain ⟨m, p, rfl⟩ := exists_pureOf x
    obtain ⟨n, q, rfl⟩ := exists_pureOf y
    rw [mem_pureBiPositiveCone_pureOf_iff] at hx hy
    let N := max m n
    have hpN : purePrefixIncl m N (le_max_left m n) p ∈ BraidGroup.pureBiPositiveCone N :=
      (mem_pureBiPositiveCone_purePrefixIncl_iff _).mpr hx
    have hqN : purePrefixIncl n N (le_max_right m n) q ∈ BraidGroup.pureBiPositiveCone N :=
      (mem_pureBiPositiveCone_purePrefixIncl_iff _).mpr hy
    rw [← pureOf_purePrefixIncl (le_max_left m n) p, ← pureOf_purePrefixIncl (le_max_right m n) q,
      ← map_mul, mem_pureBiPositiveCone_pureOf_iff]
    exact (BraidGroup.isBiPositiveCone_pureBiPositiveCone N).isLeftPositiveCone.mul_mem hpN hqN
  · rw [← map_one (pureOf 0), mem_pureBiPositiveCone_pureOf_iff,
      BraidGroup.pureBiPositiveCone_zero]
    exact Set.notMem_empty _
  · obtain ⟨n, p, rfl⟩ := exists_pureOf x
    rcases (BraidGroup.isBiPositiveCone_pureBiPositiveCone n).isLeftPositiveCone.trichotomy p with
      rfl | hp | hpinv
    · exact Or.inl (map_one _)
    · exact Or.inr (Or.inl (mem_pureBiPositiveCone_pureOf_iff.mpr hp))
    · refine Or.inr (Or.inr ?_)
      rw [← map_inv, mem_pureBiPositiveCone_pureOf_iff]
      exact hpinv
  · obtain ⟨m, r, rfl⟩ := exists_pureOf g
    obtain ⟨n, p, rfl⟩ := exists_pureOf x
    rw [mem_pureBiPositiveCone_pureOf_iff] at hx
    let N := max m n
    let rN := purePrefixIncl m N (le_max_left m n) r
    have hpN : purePrefixIncl n N (le_max_right m n) p ∈ BraidGroup.pureBiPositiveCone N :=
      (mem_pureBiPositiveCone_purePrefixIncl_iff _).mpr hx
    rw [← pureOf_purePrefixIncl (le_max_left m n) r, ← pureOf_purePrefixIncl (le_max_right m n) p,
      ← map_inv, ← map_mul, ← map_mul, mem_pureBiPositiveCone_pureOf_iff]
    exact (BraidGroup.isBiPositiveCone_pureBiPositiveCone N).conj_mem rN hpN

/-- The infinite pure braid group `Braid.InfiniteBraidGroup.pureSubgroup` ($P_\infty$) is
bi-orderable. -/
theorem isBiOrderable_pureSubgroup : Group.IsBiOrderable pureSubgroup :=
  Group.isBiOrderable_iff_exists_biPositiveCone.mpr
    ⟨pureBiPositiveCone, isBiPositiveCone_pureBiPositiveCone⟩

/-- The infinite pure braid group `Braid.InfiniteBraidGroup.pureSubgroup` is left-orderable. -/
theorem isLeftOrderable_pureSubgroup : Group.IsLeftOrderable pureSubgroup :=
  isBiOrderable_pureSubgroup.isLeftOrderable

/-- The infinite pure braid group `Braid.InfiniteBraidGroup.pureSubgroup` is locally indicable. -/
theorem isLocallyIndicable_pureSubgroup : Group.IsLocallyIndicable pureSubgroup :=
  isBiOrderable_pureSubgroup.isLocallyIndicable

/-- The infinite pure braid group `Braid.InfiniteBraidGroup.pureSubgroup` has unique roots. -/
theorem hasUniqueRoots_pureSubgroup : HasUniqueRoots pureSubgroup :=
  isBiOrderable_pureSubgroup.hasUniqueRoots

/-- The infinite pure braid group `Braid.InfiniteBraidGroup.pureSubgroup` is torsion-free. -/
theorem isMulTorsionFree_pureSubgroup : IsMulTorsionFree pureSubgroup :=
  isBiOrderable_pureSubgroup.isMulTorsionFree

/-- The full infinite-strand Artin braid group `Braid.InfiniteBraidGroup` ($B_\infty$) is not
bi-orderable. -/
theorem not_isBiOrderable : ¬ Group.IsBiOrderable InfiniteBraidGroup := fun h ↦
  not_isBiOrderable_braidGroup_of_three_le le_rfl (h.of_injective (of 3) (of_injective 3))

/-- Domain-authentic non-vacuity witness: `Braid.InfiniteBraidGroup.pureSubgroup` ($P_\infty$) is
nontrivial, nonabelian, and bi-orderable. -/
theorem nontrivial_nonabelian_biOrderable_pureSubgroup :
    Nontrivial pureSubgroup ∧ ¬ IsMulCommutative pureSubgroup ∧
      Group.IsBiOrderable pureSubgroup := by
  let p₀₁ : BraidGroup.pureSubgroup 3 :=
    ⟨pureBraidGen 0 1 (by decide), pureBraidGen_mem_pureSubgroup 0 1 (by decide)⟩
  let p₁₂ : BraidGroup.pureSubgroup 3 :=
    ⟨pureBraidGen 1 2 (by decide), pureBraidGen_mem_pureSubgroup 1 2 (by decide)⟩
  refine ⟨⟨⟨⟨sigma 0 ^ 2, sigma_sq_mem_pureSubgroup 0⟩, 1, fun h ↦ ?_⟩⟩, fun hcomm ↦ ?_,
    isBiOrderable_pureSubgroup⟩
  · have hexp := congrArg (Multiplicative.toAdd ∘ exponentSum ∘ Subtype.val) h
    simp [← ofAdd_nsmul] at hexp
  · have heq : pureOf 3 p₀₁ * pureOf 3 p₁₂ = pureOf 3 p₁₂ * pureOf 3 p₀₁ :=
      hcomm.is_comm.comm _ _
    have hp := pureOf_injective 3 (by simpa only [← map_mul] using heq)
    exact not_commute_pureBraidGen_three (congrArg Subtype.val hp)

end InfiniteBraidGroup

end Braid
