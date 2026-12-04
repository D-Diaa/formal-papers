module

public import PaperLib.RepresentationTheory.CategoryO.Sl2VermaBGG.VermaCasimir
public import Mathlib.Data.Rat.Defs
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.Algebra.Lie.Weights.FormalCharacter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.Sl2.HighestWeight
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.RingTheory.CompositionSeries.Multiplicity

/-!
# Irreducibility, BGG Resolution, Weyl Character, and BGG Reciprocity for `sl₂`

Building on `PaperLib.RepresentationTheory.CategoryO.Sl2VermaBGG.VermaCasimir`, this module
establishes the exact submodule structure, Bernstein--Gelfand--Gelfand (BGG) resolution, Weyl
character identity, indecomposable projective covers, and BGG reciprocity for `sl₂(K)` over any
characteristic-zero field `K`:

1. **Casimir action on `L(n)` and irreducibility criterion** (`representation_sl2Casimir_sl2Std`,
   `sl2VermaMaxSubmodule`, `sl2Verma_irreducible_iff_notNat`): the Casimir operator acts on
   `TauCeti.Sl2Std K n` by `n(n + 2)`, and `M(λ)` is irreducible if and only if `λ ∉ ℕ`.
2. **Unique maximal submodule and BGG short exact sequence**
   (`sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top`, `isIrreducible_sl2VermaMaxSubmodule`,
   `sl2VermaIncl`, `sl2VermaProj`, `sl2Verma_bggShortExact_natWeight`): for every `n : ℕ`,
   `M(n)` has a unique nonzero proper submodule `M(-n - 2)` and an exact sequence
   `0 → M(-n - 2) → M(n) → L(n) → 0` onto the `(n + 1)`-dimensional simple module
   `L(n) = TauCeti.Sl2Std K n`.
3. **Weight-space exactness and exact Weyl character identity** (`finrank_weightSpace_bgg_exact`,
   `formalCharacter_sl2Std_eq_sum`, `sl2WeylCharacter_eq`): proves
   `dim M(n)_μ = dim M(-n - 2)_μ + dim L(n)_μ` and derives `ch L(n) · Δ = e^n - e^{-n - 2}`.
4. **Jordan--Hölder composition multiplicities, projective covers, and BGG reciprocity**
   (`sl2VermaCompMult`, `sl2VermaCompMult_eq`, `sl2ProjCover`, `sl2ProjCover_vermaShortExact`,
   `sl2ProjVermaMult`, `sl2ProjVermaMult_eq`, `sl2BggReciprocity`): computes `[M(λ) : L(μ)]`,
   constructs the indecomposable projective covers `P(μ)` (with non-split Verma extension
   `0 → M(n) → P(-n - 2) → M(-n - 2) → 0`), computes `(P(μ) : M(λ))`, and proves
   `(P(μ) : M(λ)) = [M(λ) : L(μ)]`.
5. **Concrete non-vacuity witnesses over `ℚ`** (`sl2Verma_rat_half_witness`,
   `sl2Verma_rat_one_bgg_witness`, `sl2Verma_rat_two_witness`).

All proofs use standard Lean axioms.
-/

namespace RepresentationTheory.TateVermaBurnside

public section

open LieAlgebra LieModule Module

universe u w

/-! ### Section 1: Casimir action on `L(n)`, submodule classification, and BGG exact sequence -/

section SubmodulesAndBGG

/-- `sl2Casimir K` acts on `TauCeti.Sl2Std K n` as the scalar `n(n + 2)`. -/
theorem representation_sl2Casimir_sl2Std (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (m : TauCeti.Sl2Std K n) :
    TauCeti.UniversalEnvelopingAlgebra.representation K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.Sl2Std K n) (sl2Casimir K) m = ((n : K) * ((n : K) + 2)) • m := by
  refine representation_sl2Casimir_of_highestWeight K (v := TauCeti.Sl2Std.basis K n 0) ?_ ?_ ?_ m
  · rw [sl2H_def, TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]; simp
  · rw [sl2E_def, TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis_zero]
  · refine (eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
    have hmem : TauCeti.Sl2Std.basis K n 0 ∈
        LieSubmodule.lieSpan K (SpecialLinear.sl (Fin 2) K) {TauCeti.Sl2Std.basis K n 0} :=
      LieSubmodule.subset_lieSpan (Set.mem_singleton _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (TauCeti.Sl2Std.basis K n).ne_zero 0 hmem

/-- For `n : ℕ`, the unique nonzero proper `sl₂(K)`-submodule of `sl2VermaModule K (n : K)`,
spanned by `{v_j | n + 1 ≤ j}`. -/
noncomputable def sl2VermaMaxSubmodule (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K (n : K)) where
  toSubmodule := Submodule.span K (sl2VermaBasis K (n : K) '' {j : ℕ | n + 1 ≤ j})
  lie_mem {x m} hm := by
    obtain ⟨a, b, c, rfl⟩ := eq_smul_sl2E_add_smul_sl2F_add_smul_sl2H K x
    simp only [add_lie, smul_lie]
    have hact : ∀ (y : SpecialLinear.sl (Fin 2) K),
        (∀ j, n + 1 ≤ j → ⁅y, sl2VermaBasis K (n : K) j⁆ ∈
            Submodule.span K (sl2VermaBasis K (n : K) '' {i : ℕ | n + 1 ≤ i})) →
        ⁅y, m⁆ ∈ Submodule.span K (sl2VermaBasis K (n : K) '' {i : ℕ | n + 1 ≤ i}) := fun y hy ↦
      Submodule.span_induction (fun z hz ↦ by rcases hz with ⟨j, hj, rfl⟩; exact hy j hj) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [lie_add]; exact Submodule.add_mem _ hu hv)
        (fun _ _ _ hu ↦ by rw [lie_smul]; exact Submodule.smul_mem _ _ hu) hm
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hact (sl2E K) fun j hj ↦ ?_))
      (Submodule.smul_mem _ _ (hact (sl2F K) fun j hj ↦ ?_)))
      (Submodule.smul_mem _ _ (hact (sl2H K) fun j hj ↦ ?_))
    · rcases j with _ | k
      · omega
      · rw [lie_sl2E_sl2VermaBasis_succ]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · simp
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hlt, rfl⟩)
    · rw [lie_sl2F_sl2VermaBasis]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 1, Nat.le_succ_of_le hj, rfl⟩)
    · rw [lie_sl2H_sl2VermaBasis]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff (K : Type u) [Field K] [CharZero K] (n j : ℕ) :
    sl2VermaBasis K (n : K) j ∈ sl2VermaMaxSubmodule K n ↔ n + 1 ≤ j := by
  refine ⟨fun hj ↦ ?_, fun hj ↦ Submodule.subset_span ⟨j, hj, rfl⟩⟩
  by_contra hlt
  have h0 : (sl2VermaBasis K (n : K)).repr (sl2VermaBasis K (n : K) j) j = 0 :=
    Submodule.span_induction (fun z ⟨i, hi, hzi⟩ ↦ by
      have hi' : n + 1 ≤ i := hi
      subst hzi; rw [Basis.repr_self, Finsupp.single_apply]; split_ifs <;> [omega; rfl])
      (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) hj
  exact one_ne_zero (by simpa only [Basis.repr_self, Finsupp.single_eq_same] using h0)

theorem sl2VermaMaxSubmodule_ne_bot (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaMaxSubmodule K n ≠ ⊥ := fun hbot ↦ by
  have hmem := (sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff K n (n + 1)).mpr (le_refl _)
  rw [hbot, LieSubmodule.mem_bot] at hmem; exact (sl2VermaBasis K (n : K)).ne_zero (n + 1) hmem

theorem sl2VermaMaxSubmodule_ne_top (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaMaxSubmodule K n ≠ ⊤ := fun htop ↦ by
  have hmem : sl2VermaBasis K (n : K) 0 ∈ sl2VermaMaxSubmodule K n := htop ▸ trivial
  rw [sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff] at hmem; omega

/-- **Irreducibility criterion for `sl₂(K)` Verma modules**: `M(λ)` is irreducible if and only
if `λ ∉ ℕ`. -/
theorem sl2Verma_irreducible_iff_notNat (K : Type u) [Field K] [CharZero K] (lam : K) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K lam) ↔
      ∀ n : ℕ, lam ≠ (n : K) := by
  refine ⟨fun hirr n hlam ↦ ?_, fun hlam ↦ ⟨fun N ↦ ?_⟩⟩
  · subst hlam
    rcases hirr.eq_bot_or_eq_top (sl2VermaMaxSubmodule K n) with hbot | htop
    · exact sl2VermaMaxSubmodule_ne_bot K n hbot
    · exact sl2VermaMaxSubmodule_ne_top K n htop
  · by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨j, hj⟩ := exists_sl2VermaBasis_mem_of_ne_bot hbot
      have h0 : sl2VermaBasis K lam 0 ∈ N := sl2VermaBasis_zero_mem_of_notNat hlam N hj
      rw [sl2VermaBasis_zero] at h0
      rw [eq_top_iff, ← lieSpan_sl2VermaGen_eq_top K lam, LieSubmodule.lieSpan_le]
      rintro _ rfl; exact h0

private theorem basis_le_nat_notMem_of_ne_top {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (N : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K (n : K)))
    (htop : N ≠ ⊤) {j : ℕ} (hj : j ≤ n) : sl2VermaBasis K (n : K) j ∉ N := by
  intro hmem
  have h0 : sl2VermaBasis K (n : K) 0 ∈ N := by
    induction j with
    | zero => exact hmem
    | succ k ih =>
      have h1 : ⁅sl2E K, sl2VermaBasis K (n : K) (k + 1)⁆ ∈ N := N.lie_mem hmem
      rw [lie_sl2E_sl2VermaBasis_succ] at h1
      exact ih (by omega)
        (mem_lieSubmodule_of_smul_mem N
          (sub_ne_zero.mpr (by exact_mod_cast (by omega : k < n).ne')) h1)
  rw [sl2VermaBasis_zero] at h0; apply htop
  rw [eq_top_iff, ← lieSpan_sl2VermaGen_eq_top K (n : K), LieSubmodule.lieSpan_le]
  rintro _ rfl; exact h0

private theorem basis_succ_nat_mem_of_ge {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (N : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K (n : K)))
    {j : ℕ} (hj : n + 1 ≤ j) (hmem : sl2VermaBasis K (n : K) j ∈ N) :
    sl2VermaBasis K (n : K) (n + 1) ∈ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => simpa using hmem
  | succ k ih =>
    have h1 : ⁅sl2E K, sl2VermaBasis K (n : K) ((n + 1 + k) + 1)⁆ ∈ N :=
      (show (n + 1 + k) + 1 = n + 1 + (k + 1) by omega) ▸ N.lie_mem hmem
    rw [lie_sl2E_sl2VermaBasis_succ] at h1
    exact ih (by omega)
      (mem_lieSubmodule_of_smul_mem N
        (sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ n + 1 + k))) h1)

/-- **Uniqueness of the maximal submodule of `M(n)`**: for `n : ℕ`, `sl2VermaMaxSubmodule K n`
is the unique nonzero proper `sl₂(K)`-submodule of `sl2VermaModule K (n : K)`. -/
theorem sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (N : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K (n : K)))
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) : N = sl2VermaMaxSubmodule K n := by
  refine le_antisymm ?_ ?_
  · intro m hm
    set b := sl2VermaBasis K (n : K)
    have hm_eq := sum_sl2VermaBasis_repr_support (n : K) m
    have hm' : (∑ i ∈ (b.repr m).support, b.repr m i • sl2VermaBasis K (n : K) i) ∈ N := by
      rwa [hm_eq]
    rw [← hm_eq]; refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have himem := mem_support_sl2VermaBasis_mem_lieSubmodule N hm' i hi
      (Finsupp.mem_support_iff.mp hi)
    exact (sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff K n i).mpr
      (by by_contra hle; exact basis_le_nat_notMem_of_ne_top N htop (by omega) himem)
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨j₀, hj₀⟩ := exists_sl2VermaBasis_mem_of_ne_bot hbot
    have hj₀_ge : n + 1 ≤ j₀ := by
      by_contra hle; exact basis_le_nat_notMem_of_ne_top N htop (by omega) hj₀
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact sl2VermaBasis_add_mem_of_mem N (basis_succ_nat_mem_of_ge N hj₀_ge hj₀) k

private instance instNontrivialSl2VermaMaxSubmodule (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Nontrivial (sl2VermaMaxSubmodule K n) :=
  ⟨⟨⟨sl2VermaBasis K (n : K) (n + 1),
      (sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff K n (n + 1)).mpr (le_refl _)⟩,
    0, fun h ↦ (sl2VermaBasis K (n : K)).ne_zero (n + 1) (congrArg Subtype.val h)⟩⟩

/-- `sl2VermaMaxSubmodule K n` is irreducible as an `sl₂(K)`-module. -/
theorem isIrreducible_sl2VermaMaxSubmodule (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (sl2VermaMaxSubmodule K n) := by
  refine { eq_bot_or_eq_top := fun P ↦ ?_ }
  let Pamb : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K (n : K)) :=
    P.map (sl2VermaMaxSubmodule K n).incl
  have hle : Pamb ≤ sl2VermaMaxSubmodule K n := by rintro _ ⟨x, _, rfl⟩; exact x.2
  by_cases hbot : Pamb = ⊥
  · left; rw [eq_bot_iff]; intro x hx
    have hx' : (x : sl2VermaModule K (n : K)) ∈ Pamb := ⟨x, hx, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hx'; exact Subtype.ext hx'
  · right
    have htop : Pamb ≠ ⊤ := fun h ↦ sl2VermaMaxSubmodule_ne_top K n (top_le_iff.mp (h ▸ hle))
    have heq := sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n Pamb hbot htop
    rw [eq_top_iff]; intro x _
    have hxmem : (x : sl2VermaModule K (n : K)) ∈ Pamb := by rw [heq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := (LieSubmodule.mem_map _).mp hxmem
    exact (Subtype.ext hyx : y = x) ▸ hy

private theorem neg_nat_sub_two_ne_nat (K : Type u) [Field K] [CharZero K] (n m : ℕ) :
    -(n : K) - 2 ≠ (m : K) := fun hm ↦ by
  have : ((n + m + 2 : ℕ) : K) = 0 := by push_cast; linear_combination -hm
  exact Nat.succ_ne_zero (n + m + 1) (by exact_mod_cast this)

private theorem sl2VermaIncl_hh (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅sl2H K, sl2VermaBasis K (n : K) (n + 1)⁆ =
      (-(n : K) - 2) • sl2VermaBasis K (n : K) (n + 1) := by
  rw [lie_sl2H_sl2VermaBasis]; congr 1; push_cast; ring

private theorem sl2VermaIncl_he (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅sl2E K, sl2VermaBasis K (n : K) (n + 1)⁆ = 0 := by
  rw [lie_sl2E_sl2VermaBasis_succ, sub_self, zero_smul]

/-- The canonical Verma embedding `M(-n - 2) → M(n)` sending `v_0` to `v_{n + 1}`. -/
noncomputable def sl2VermaIncl (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaModule K (-(n : K) - 2) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ sl2VermaModule K (n : K) :=
  (existsUnique_lieModuleHom_sl2Verma K (-(n : K) - 2) (sl2VermaBasis K (n : K) (n + 1))
    (sl2VermaIncl_hh K n) (sl2VermaIncl_he K n)).choose

@[simp]
theorem sl2VermaIncl_apply_gen (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaIncl K n (sl2VermaGen K (-(n : K) - 2)) = sl2VermaBasis K (n : K) (n + 1) :=
  (existsUnique_lieModuleHom_sl2Verma K (-(n : K) - 2) (sl2VermaBasis K (n : K) (n + 1))
    (sl2VermaIncl_hh K n) (sl2VermaIncl_he K n)).choose_spec.1

private theorem choose_succ_mul_eq (a k : ℕ) :
    (a + k).choose k * (a + k + 1) = (a + (k + 1)).choose (k + 1) * (k + 1) := by
  have h1 : (a + k).choose k = (a + k).choose a := by
    rw [← Nat.choose_symm (by omega : k ≤ a + k)]; congr 1; omega
  have h2 : (a + (k + 1)).choose (k + 1) = (a + (k + 1)).choose a := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ a + (k + 1))]; congr 1; omega
  rw [h1, h2]
  have hmul := Nat.choose_mul_succ_eq (a + k) a
  rwa [show a + k + 1 - a = k + 1 by omega] at hmul

theorem sl2VermaIncl_apply_basis (K : Type u) [Field K] [CharZero K] (n k : ℕ) :
    sl2VermaIncl K n (sl2VermaBasis K (-(n : K) - 2) k) =
      ((Nat.choose (n + 1 + k) k : ℕ) : K) • sl2VermaBasis K (n : K) (n + 1 + k) := by
  induction k with
  | zero => simp [sl2VermaIncl_apply_gen]
  | succ k ih =>
    have hsucc : sl2VermaBasis K (-(n : K) - 2) (k + 1) =
        ((k : K) + 1)⁻¹ • ⁅sl2F K, sl2VermaBasis K (-(n : K) - 2) k⁆ := by
      rw [lie_sl2F_sl2VermaBasis, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k),
        one_smul]
    rw [hsucc, map_smul, LieModuleHom.map_lie, ih, lie_smul, lie_sl2F_sl2VermaBasis,
      smul_smul, smul_smul]
    have hchoose : ((k : K) + 1)⁻¹ * ((Nat.choose (n + 1 + k) k : ℕ) : K) *
        (((n + 1 + k : ℕ) : K) + 1) = ((Nat.choose (n + 1 + (k + 1)) (k + 1) : ℕ) : K) := by
      have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hcast : ((Nat.choose (n + 1 + k) k : ℕ) : K) * (((n + 1 + k : ℕ) : K) + 1) =
          ((Nat.choose (n + 1 + (k + 1)) (k + 1) : ℕ) : K) * ((k : K) + 1) := by
        exact_mod_cast choose_succ_mul_eq (n + 1) k
      rw [mul_assoc, hcast]; field_simp [hk1]
    rw [hchoose, ← Nat.add_assoc]

theorem sl2VermaIncl_injective (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Function.Injective (sl2VermaIncl K n) := by
  have hirr := (sl2Verma_irreducible_iff_notNat K (-(n : K) - 2)).mpr (neg_nat_sub_two_ne_nat K n)
  rw [← LieModuleHom.ker_eq_bot]
  refine (hirr.eq_bot_or_eq_top (sl2VermaIncl K n).ker).resolve_right fun htop ↦ ?_
  have h0 : sl2VermaIncl K n (sl2VermaGen K (-(n : K) - 2)) = 0 :=
    LieModuleHom.mem_ker.mp (htop ▸ trivial)
  rw [sl2VermaIncl_apply_gen] at h0
  exact (sl2VermaBasis K (n : K)).ne_zero (n + 1) h0

theorem range_sl2VermaIncl (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LinearMap.range (sl2VermaIncl K n).toLinearMap = (sl2VermaMaxSubmodule K n).toSubmodule := by
  have hle : (sl2VermaIncl K n).range ≤ sl2VermaMaxSubmodule K n := by
    rintro _ ⟨m, rfl⟩
    rw [← sum_sl2VermaBasis_repr_support (-(n : K) - 2) m, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, sl2VermaIncl_apply_basis]
    exact (sl2VermaMaxSubmodule K n).smul_mem _ ((sl2VermaMaxSubmodule K n).smul_mem _
      ((sl2VermaBasis_mem_sl2VermaMaxSubmodule_iff K n (n + 1 + k)).mpr (by omega)))
  have hne_bot : (sl2VermaIncl K n).range ≠ ⊥ := fun hbot ↦ by
    have hmem : sl2VermaBasis K (n : K) (n + 1) ∈ (sl2VermaIncl K n).range :=
      ⟨sl2VermaGen K (-(n : K) - 2), sl2VermaIncl_apply_gen K n⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (sl2VermaBasis K (n : K)).ne_zero (n + 1) hmem
  exact congrArg LieSubmodule.toSubmodule (sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n _
    hne_bot fun htop ↦ sl2VermaMaxSubmodule_ne_top K n (top_le_iff.mp (htop ▸ hle)))

private theorem sl2VermaProj_hh (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅sl2H K, TauCeti.Sl2Std.basis K n 0⁆ = (n : K) • TauCeti.Sl2Std.basis K n 0 := by
  rw [sl2H_def, TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]; simp

private theorem sl2VermaProj_he (K : Type u) [Field K] (n : ℕ) :
    ⁅sl2E K, TauCeti.Sl2Std.basis K n 0⁆ = 0 := by
  rw [sl2E_def, TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis_zero]

/-- The canonical projection `M(n) → TauCeti.Sl2Std K n` sending `v_0` to `Sl2Std.basis K n 0`. -/
noncomputable def sl2VermaProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaModule K (n : K) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ TauCeti.Sl2Std K n :=
  (existsUnique_lieModuleHom_sl2Verma K (n : K) (TauCeti.Sl2Std.basis K n 0)
    (sl2VermaProj_hh K n) (sl2VermaProj_he K n)).choose

@[simp]
theorem sl2VermaProj_apply_gen (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaProj K n (sl2VermaGen K (n : K)) = TauCeti.Sl2Std.basis K n 0 :=
  (existsUnique_lieModuleHom_sl2Verma K (n : K) (TauCeti.Sl2Std.basis K n 0)
    (sl2VermaProj_hh K n) (sl2VermaProj_he K n)).choose_spec.1

theorem sl2VermaProj_apply_basis_of_le (K : Type u) [Field K] [CharZero K] (n j : ℕ) (hj : j ≤ n) :
    sl2VermaProj K n (sl2VermaBasis K (n : K) j) =
      ((Nat.choose n j : ℕ) : K) • TauCeti.Sl2Std.basis K n ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rw [sl2VermaBasis_apply, map_smul, map_pow_toEnd_sl2, sl2VermaProj_apply_gen, sl2F_def,
    TauCeti.Sl2Std.toEnd_slFinTwoBasis_one,
    TauCeti.Sl2Std.lower_pow_basis_zero (K := K) (n := n) ⟨j, Nat.lt_succ_of_le hj⟩, smul_smul]
  congr 1
  have hnat : ∏ m ∈ Finset.range j, (n - m) = n.choose j * j.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hcast : ((∏ m ∈ Finset.range j, (n - m) : ℕ) : K) =
      ((n.choose j * j.factorial : ℕ) : K) := by exact_mod_cast hnat
  push_cast at hcast
  rw [Finset.prod_congr rfl fun m hm ↦
    (Nat.cast_sub (lt_of_lt_of_le (Finset.mem_range.mp hm) hj).le).symm, hcast]
  have hjf : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hjf]

theorem sl2VermaProj_apply_basis_of_lt (K : Type u) [Field K] [CharZero K] (n j : ℕ) (hj : n < j) :
    sl2VermaProj K n (sl2VermaBasis K (n : K) j) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  induction k with
  | zero =>
    have hsucc : sl2VermaBasis K (n : K) (n + 1) =
        ((n : K) + 1)⁻¹ • ⁅sl2F K, sl2VermaBasis K (n : K) n⁆ := by
      rw [lie_sl2F_sl2VermaBasis, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),
        one_smul]
    rw [Nat.add_zero, hsucc, map_smul, LieModuleHom.map_lie,
      sl2VermaProj_apply_basis_of_le K n n (le_refl _), Nat.choose_self, Nat.cast_one, one_smul,
      sl2F_def, TauCeti.Sl2Std.lie_slFinTwoBasis_one]
    exact (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl) ▸
      by rw [TauCeti.Sl2Std.lower_basis_last, smul_zero]
  | succ k ih =>
    have hsucc : sl2VermaBasis K (n : K) (n + 1 + (k + 1)) =
        ((n + 1 + k : ℕ) + 1 : K)⁻¹ • ⁅sl2F K, sl2VermaBasis K (n : K) (n + 1 + k)⁆ := by
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, lie_sl2F_sl2VermaBasis, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (n + 1 + k)), one_smul]
    rw [hsucc, map_smul, LieModuleHom.map_lie, ih (by omega), lie_zero, smul_zero]

theorem sl2VermaProj_surjective (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Function.Surjective (sl2VermaProj K n) := by
  have htop : (sl2VermaProj K n).range = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun hbot ↦ by
      have hmem : TauCeti.Sl2Std.basis K n 0 ∈ (sl2VermaProj K n).range :=
        ⟨sl2VermaGen K (n : K), sl2VermaProj_apply_gen K n⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact (TauCeti.Sl2Std.basis K n).ne_zero 0 hmem
  intro w; exact (LieModuleHom.mem_range _ w).mp (htop ▸ trivial)

theorem ker_sl2VermaProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LinearMap.ker (sl2VermaProj K n).toLinearMap = (sl2VermaMaxSubmodule K n).toSubmodule := by
  have hne_bot : (sl2VermaProj K n).ker ≠ ⊥ := fun hbot ↦ by
    have hmem : sl2VermaBasis K (n : K) (n + 1) ∈ (sl2VermaProj K n).ker :=
      LieModuleHom.mem_ker.mpr (sl2VermaProj_apply_basis_of_lt K n (n + 1) (Nat.lt_succ_self n))
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (sl2VermaBasis K (n : K)).ne_zero (n + 1) hmem
  have hne_top : (sl2VermaProj K n).ker ≠ ⊤ := fun htop ↦ by
    have h0 : sl2VermaProj K n (sl2VermaGen K (n : K)) = 0 :=
      LieModuleHom.mem_ker.mp (htop ▸ trivial)
    rw [sl2VermaProj_apply_gen] at h0
    exact (TauCeti.Sl2Std.basis K n).ne_zero 0 h0
  exact congrArg LieSubmodule.toSubmodule
    (sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n _ hne_bot hne_top)

/-- **BGG short exact sequence for dominant integral weights**: for every `n : ℕ`,
`0 → M(-n - 2) → M(n) → L(n) → 0` is an exact sequence of `sl₂(K)`-modules onto the
`(n + 1)`-dimensional simple module `L(n) = TauCeti.Sl2Std K n`. -/
theorem sl2Verma_bggShortExact_natWeight (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Function.Injective (sl2VermaIncl K n) ∧
      Function.Surjective (sl2VermaProj K n) ∧
      LinearMap.ker (sl2VermaProj K n).toLinearMap =
        LinearMap.range (sl2VermaIncl K n).toLinearMap ∧
      Module.finrank K (TauCeti.Sl2Std K n) = n + 1 ∧
      LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K n) :=
  ⟨sl2VermaIncl_injective K n,
    sl2VermaProj_surjective K n,
    (ker_sl2VermaProj K n).trans (range_sl2VermaIncl K n).symm,
    TauCeti.Sl2Std.finrank_eq (K := K) (n := n),
    TauCeti.Sl2Std.isIrreducible⟩

end SubmodulesAndBGG

/-! ### Section 2: Weyl character identity, composition multiplicities, and BGG reciprocity -/

section WeylCharacterAndBGG

private theorem weightSpace_sl2Std_eq_eigenspace (K : Type u) [Field K] (n : ℕ)
    (mu : K) :
    (LieModule.weightSpace (TauCeti.Sl2Std K n) (TauCeti.slTwoWeight mu)).toSubmodule =
      Module.End.eigenspace (TauCeti.Sl2Std.diag K n) mu := by
  ext v; simp only [LieSubmodule.mem_toSubmodule, Module.End.mem_eigenspace_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ mem_weightSpace_of_lie_sl2H ?_⟩
  · have h := lie_sl2H_of_mem_weightSpace hv
    rwa [sl2H_def, TauCeti.Sl2Std.lie_slFinTwoBasis_two] at h
  · rwa [sl2H_def, TauCeti.Sl2Std.lie_slFinTwoBasis_two]

private theorem finrank_weightSpace_sl2Std (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (i : Fin (n + 1)) :
    Module.finrank K (LieModule.weightSpace (TauCeti.Sl2Std K n)
      (TauCeti.slTwoWeight ((n : K) - 2 * (i : ℕ)))) = 1 := by
  change Module.finrank K (LieModule.weightSpace (TauCeti.Sl2Std K n)
      (TauCeti.slTwoWeight ((n : K) - 2 * (i : ℕ)))).toSubmodule = 1
  rw [weightSpace_sl2Std_eq_eigenspace]
  exact TauCeti.Sl2Std.finrank_eigenspace_diag (K := K) (n := n) i

private theorem finrank_weightSpace_sl2Std_eq_zero_of_ne (K : Type u) [Field K]
    (n : ℕ) (mu : K) (hmu : ∀ i : Fin (n + 1), mu ≠ (n : K) - 2 * (i : ℕ)) :
    Module.finrank K (LieModule.weightSpace (TauCeti.Sl2Std K n)
      (TauCeti.slTwoWeight mu)) = 0 := by
  change Module.finrank K (LieModule.weightSpace (TauCeti.Sl2Std K n)
      (TauCeti.slTwoWeight mu)).toSubmodule = 0
  rw [weightSpace_sl2Std_eq_eigenspace,
    TauCeti.Sl2Std.eigenspace_diag_eq_bot (K := K) (n := n) hmu, finrank_bot]

/-- Weight-space exactness of the BGG short exact sequence `0 → M(-n - 2) → M(n) → L(n) → 0`:
for every weight `μ`, `dim M(n)_μ = dim M(-n - 2)_μ + dim L(n)_μ`. -/
theorem finrank_weightSpace_bgg_exact (K : Type u) [Field K] [CharZero K] (n : ℕ) (mu : K) :
    Module.finrank K (LieModule.weightSpace (sl2VermaModule K (n : K)) (TauCeti.slTwoWeight mu)) =
      Module.finrank K (LieModule.weightSpace (sl2VermaModule K (-(n : K) - 2))
        (TauCeti.slTwoWeight mu)) +
      Module.finrank K (LieModule.weightSpace (TauCeti.Sl2Std K n) (TauCeti.slTwoWeight mu)) := by
  by_cases h : ∃ j : ℕ, mu = (n : K) - 2 * (j : K)
  · obtain ⟨j, rfl⟩ := h
    rw [finrank_weightSpace_sl2VermaModule]
    rcases le_or_gt j n with hj | hj
    · have hne : ∀ k : ℕ, (n : K) - 2 * (j : K) ≠ -(n : K) - 2 - 2 * (k : K) := fun k heq ↦ by
        have hsum : (2 : K) * ((n + 1 + k : ℕ) : K) = (2 : K) * (j : K) := by
          push_cast; linear_combination heq
        have : n + 1 + k = j := by
          exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hsum
        omega
      rw [finrank_weightSpace_sl2VermaModule_eq_zero_of_ne K (-(n : K) - 2) _ hne, zero_add]
      exact (finrank_weightSpace_sl2Std K n ⟨j, Nat.lt_succ_of_le hj⟩).symm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
      have heq : (n : K) - 2 * (j : K) = -(n : K) - 2 - 2 * (k : K) := by rw [hk]; push_cast; ring
      have hne : ∀ i : Fin (n + 1), (n : K) - 2 * (j : K) ≠ (n : K) - 2 * (i : ℕ) := fun i hi ↦ by
        have : j = (i : ℕ) := by
          exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
            (show (2 : K) * (j : K) = (2 : K) * (i : ℕ) by linear_combination -hi)
        omega
      rw [finrank_weightSpace_sl2Std_eq_zero_of_ne K n _ hne, add_zero, heq,
        finrank_weightSpace_sl2VermaModule]
  · push Not at h
    have hne1 : ∀ k : ℕ, mu ≠ -(n : K) - 2 - 2 * (k : K) := fun k heq ↦
      h (n + 1 + k) (by push_cast; linear_combination heq)
    rw [finrank_weightSpace_sl2VermaModule_eq_zero_of_ne K (n : K) mu h,
      finrank_weightSpace_sl2VermaModule_eq_zero_of_ne K (-(n : K) - 2) mu hne1,
      finrank_weightSpace_sl2Std_eq_zero_of_ne K n mu (fun i ↦ h (i : ℕ))]

/-- Explicit weight expansion of the formal character of `L(n) = TauCeti.Sl2Std K n`. -/
theorem formalCharacter_sl2Std_eq_sum (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    TauCeti.formalCharacter K (TauCeti.slTwoDiagonalCartan K) (TauCeti.Sl2Std K n) =
      ∑ i : Fin (n + 1),
        AddMonoidAlgebra.single (TauCeti.slTwoWeight ((n : K) - 2 * (i : ℕ))) (1 : ℤ) :=
  TauCeti.Sl2Std.formalCharacter_eq_sum (K := K) (n := n)

/-- **Exact Weyl character identity for `sl₂(K)`**:
`ch L(n) · Δ = e^n - e^{-n - 2}` in `AddMonoidAlgebra ℤ (Dual K h)`. -/
theorem sl2WeylCharacter_eq (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    TauCeti.formalCharacter K (TauCeti.slTwoDiagonalCartan K) (TauCeti.Sl2Std K n) *
      TauCeti.weylDenominator (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan K))
        (TauCeti.slTwoPositiveBase K) =
      AddMonoidAlgebra.single (TauCeti.slTwoWeight (n : K)) (1 : ℤ) -
        AddMonoidAlgebra.single (TauCeti.slTwoWeight (-(n : K) - 2)) (1 : ℤ) := by
  rw [formalCharacter_sl2Std_eq_sum, TauCeti.weylDenominator_slTwoPositiveBase, mul_sub, mul_one,
    Finset.sum_mul]
  let f : ℕ → AddMonoidAlgebra ℤ (Dual K (TauCeti.slTwoDiagonalCartan K)) := fun k ↦
    AddMonoidAlgebra.single (TauCeti.slTwoWeight ((n : K) - 2 * (k : K))) (1 : ℤ)
  have hshift : (∑ i : Fin (n + 1), f i *
      AddMonoidAlgebra.single (TauCeti.slTwoWeight (-2 : K)) (1 : ℤ)) =
      ∑ i : Fin (n + 1), f (i + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, AddMonoidAlgebra.single_mul_single, one_mul, ← TauCeti.slTwoWeight_add]
    congr 2; push_cast; ring
  rw [hshift, Fin.sum_univ_eq_sum_range f (n + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1)) (n + 1)]
  have hteles : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, f k) - (∑ k ∈ Finset.range m, f (k + 1)) = f 0 - f m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ k ∈ Finset.range m, f k) + f m - ((∑ k ∈ Finset.range m, f (k + 1)) + f (m + 1))
          = ((∑ k ∈ Finset.range m, f k) - (∑ k ∈ Finset.range m, f (k + 1))) + f m - f (m + 1) :=
            by abel
        _ = f 0 - f (m + 1) := by rw [ih]; abel
  rw [hteles (n + 1)]
  simp only [f, Nat.cast_zero, mul_zero, sub_zero]
  congr 3; push_cast; ring

/-! #### Jordan--Hölder composition multiplicities `[M(λ) : L(μ)]` -/

private theorem finite_submodule_sl2Verma (K : Type u) [Field K] [CharZero K] (lam : K) :
    Finite (Submodule (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))
      (sl2VermaModule K lam)) := by
  classical
  let e := TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
    (TauCeti.vermaModule_ι_smul (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam))
  suffices h : Finite (LieSubmodule K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K lam)) from
    Finite.of_equiv _ e.toEquiv
  by_cases hnat : ∃ n : ℕ, lam = (n : K)
  · obtain ⟨n, rfl⟩ := hnat
    refine Finite.of_injective (fun N : LieSubmodule K (SpecialLinear.sl (Fin 2) K)
        (sl2VermaModule K (n : K)) ↦
      (if N = ⊥ then (0 : Fin 3) else if N = ⊤ then 1 else 2)) ?_
    intro N₁ N₂ h
    by_cases h1b : N₁ = ⊥ <;> by_cases h2b : N₂ = ⊥
    · rw [h1b, h2b]
    · simp only [h1b, h2b, ↓reduceIte] at h; split_ifs at h <;> simp at h
    · simp only [h1b, h2b, ↓reduceIte] at h; split_ifs at h <;> simp at h
    · by_cases h1t : N₁ = ⊤ <;> by_cases h2t : N₂ = ⊤
      · rw [h1t, h2t]
      · simp only [h2b, h1t, h2t, ↓reduceIte] at h; simp at h
      · simp only [h1b, h1t, h2t, ↓reduceIte] at h; simp at h
      · rw [sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n N₁ h1b h1t,
          sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n N₂ h2b h2t]
  · push Not at hnat
    have hirr := (sl2Verma_irreducible_iff_notNat K lam).mpr hnat
    refine Finite.of_injective (fun N : LieSubmodule K (SpecialLinear.sl (Fin 2) K)
        (sl2VermaModule K lam) ↦ if N = ⊥ then (0 : Fin 2) else 1) ?_
    intro N₁ N₂ h
    rcases hirr.eq_bot_or_eq_top N₁ with rfl | rfl <;>
      rcases hirr.eq_bot_or_eq_top N₂ with rfl | rfl <;>
      simp [top_ne_bot] at h ⊢

private theorem isNoetherian_sl2Verma (K : Type u) [Field K] [CharZero K] (lam : K) :
    IsNoetherian (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))
      (sl2VermaModule K lam) := by
  let _ := finite_submodule_sl2Verma K lam
  rw [isNoetherian_iff]; exact Finite.wellFounded_of_trans_of_irrefl _

private theorem isArtinian_sl2Verma (K : Type u) [Field K] [CharZero K] (lam : K) :
    IsArtinian (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))
      (sl2VermaModule K lam) := by
  let _ := finite_submodule_sl2Verma K lam
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- The Jordan--Hölder composition multiplicity `[M(λ) : L(μ)]` of the simple highest-weight
module `L(μ)` in the Verma module `M(λ)` as `U(sl₂(K))`-modules. -/
noncomputable def sl2VermaCompMult (K : Type u) [Field K] [CharZero K] (lam mu : K) : ℕ :=
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
    (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu))
  let _ := isNoetherian_sl2Verma K lam
  let _ := isArtinian_sl2Verma K lam
  TauCeti.jordanHolderMultiplicity
    (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))
    (sl2VermaModule K lam)
    (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu))

private theorem sl2VermaEquivIrreducibleQuotient (K : Type u) [Field K] [CharZero K] (lam : K)
    (hlam : ∀ n : ℕ, lam ≠ (n : K)) :
    Nonempty (sl2VermaModule K lam ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
      TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)) := by
  have hirr := (sl2Verma_irreducible_iff_notNat K lam).mpr hlam
  let π := TauCeti.irreducibleQuotientMk (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)
  have hker_ne_top : π.ker ≠ ⊤ := fun htop ↦ by
    have h0 : π (sl2VermaGen K lam) = 0 := LieModuleHom.mem_ker.mp (htop ▸ trivial)
    rw [sl2VermaGen_def, TauCeti.irreducibleQuotientMk_vermaGenerator] at h0
    exact (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator
      (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)).ne_zero h0
  have hinj : Function.Injective π := by
    rw [← LieModuleHom.ker_eq_bot]
    exact (hirr.eq_bot_or_eq_top π.ker).resolve_right hker_ne_top
  let eLin := LinearEquiv.ofBijective π.toLinearMap
    ⟨hinj, TauCeti.irreducibleQuotientMk_surjective _ _⟩
  exact ⟨{ eLin with map_lie' := fun {x m} ↦ π.map_lie x m }⟩

private theorem eq_of_lieModuleEquiv_irreducibleQuotient (K : Type u) [Field K] [CharZero K]
    {mu1 mu2 : K}
    (e : TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu1)
      ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
      TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu2)) :
    mu1 = mu2 :=
  TauCeti.slTwoWeight_injective
    ((TauCeti.nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator _ _)
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator _ _)).mp ⟨e⟩)

private noncomputable abbrev sl2VermaNatCompSeries (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    CompositionSeries (Submodule (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K))
      (sl2VermaModule K (n : K))) :=
  RelSeries.mk 2 ![⊥, TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
      (TauCeti.vermaModule_ι_smul (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K)))
      (sl2VermaMaxSubmodule K n), ⊤] fun i ↦ by
    let eOrd := TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
      (TauCeti.vermaModule_ι_smul (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K)))
    set Mmax := eOrd (sl2VermaMaxSubmodule K n)
    have hbot : Mmax ≠ ⊥ := fun h ↦
      sl2VermaMaxSubmodule_ne_bot K n (eOrd.injective (h.trans (map_bot eOrd).symm))
    have htop : Mmax ≠ ⊤ := fun h ↦
      sl2VermaMaxSubmodule_ne_top K n (eOrd.injective (h.trans (map_top eOrd).symm))
    have huniq : ∀ Q, Q ≠ ⊥ → Q ≠ ⊤ → Q = Mmax := fun Q hQb hQt ↦ by
      have h1 : eOrd.symm Q ≠ ⊥ :=
        fun h ↦ hQb (eOrd.symm.injective (h.trans (map_bot eOrd.symm).symm))
      have h2 : eOrd.symm Q ≠ ⊤ :=
        fun h ↦ hQt (eOrd.symm.injective (h.trans (map_top eOrd.symm).symm))
      simpa [Mmax] using congrArg eOrd
        (sl2Verma_eq_maxSubmodule_of_ne_bot_of_ne_top K n (eOrd.symm Q) h1 h2)
    fin_cases i
    · refine ⟨bot_lt_iff_ne_bot.mpr hbot, fun Q h1 h2 ↦ ?_⟩
      exact h2.ne (huniq Q (ne_of_gt h1) (ne_of_lt (h2.trans (lt_top_iff_ne_top.mpr htop))))
    · refine ⟨lt_top_iff_ne_top.mpr htop, fun Q h1 h2 ↦ ?_⟩
      exact h1.ne' (huniq Q (ne_of_gt ((bot_lt_iff_ne_bot.mpr hbot).trans h1)) (ne_of_lt h2))

private theorem sl2VermaMax_linearEquiv_irred (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (-(n : K) - 2)))
    Nonempty ((↥((sl2VermaNatCompSeries K n) (0 : Fin 2).succ) ⧸
        Submodule.comap ((sl2VermaNatCompSeries K n) (0 : Fin 2).succ).subtype
          ((sl2VermaNatCompSeries K n) (0 : Fin 2).castSucc)) ≃ₗ[
        UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)]
      TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (-(n : K) - 2))) := by
  let U := UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)
  let L0 := TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
    (TauCeti.slTwoWeight (-(n : K) - 2))
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K) L0
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
    (SpecialLinear.sl (Fin 2) K) L0
  obtain ⟨eIrr⟩ := sl2VermaEquivIrreducibleQuotient K (-(n : K) - 2) (neg_nat_sub_two_ne_nat K n)
  let fU : sl2VermaModule K (-(n : K) - 2) →ₗ[U] sl2VermaModule K (n : K) :=
    TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv
      (TauCeti.vermaModule_ι_smul _ _) (TauCeti.vermaModule_ι_smul _ _) (sl2VermaIncl K n)
  have hfU : ⇑fU = ⇑(sl2VermaIncl K n) :=
    TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv ..
  have hrange : LinearMap.range fU = (sl2VermaNatCompSeries K n) (0 : Fin 2).succ := by
    ext x; simp only [LinearMap.mem_range, hfU]
    change x ∈ LinearMap.range (sl2VermaIncl K n).toLinearMap ↔
      x ∈ TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
        (TauCeti.vermaModule_ι_smul _ _) (sl2VermaMaxSubmodule K n)
    rw [range_sl2VermaIncl, LieSubmodule.mem_toSubmodule,
      TauCeti.UniversalEnvelopingAlgebra.mem_lieSubmoduleOrderIso]
  let eSub := (LinearEquiv.ofInjective fU (hfU.symm ▸ sl2VermaIncl_injective K n)).trans
    (LinearEquiv.ofEq _ _ hrange)
  let eIrrU := TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
    (TauCeti.vermaModule_ι_smul _ _)
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _) eIrr
  have hbot : Submodule.comap ((sl2VermaNatCompSeries K n) (0 : Fin 2).succ).subtype
      ((sl2VermaNatCompSeries K n) (0 : Fin 2).castSucc) = ⊥ := by
    change Submodule.comap ((sl2VermaNatCompSeries K n) (0 : Fin 2).succ).subtype ⊥ = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨((Submodule.quotEquivOfEqBot _ hbot).trans eSub.symm).trans eIrrU⟩

private theorem sl2VermaQuot_linearEquiv_irred (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
      (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K)))
    Nonempty ((↥((sl2VermaNatCompSeries K n) (1 : Fin 2).succ) ⧸
        Submodule.comap ((sl2VermaNatCompSeries K n) (1 : Fin 2).succ).subtype
          ((sl2VermaNatCompSeries K n) (1 : Fin 2).castSucc)) ≃ₗ[
        UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)]
      TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K))) := by
  let U := UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)
  let L1 := TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K))
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
    (TauCeti.Sl2Std K n)
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
    (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K n)
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K) L1
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
    (SpecialLinear.sl (Fin 2) K) L1
  let pU : sl2VermaModule K (n : K) →ₗ[U] TauCeti.Sl2Std K n :=
    TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv (TauCeti.vermaModule_ι_smul _ _)
      (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _)
      (sl2VermaProj K n)
  have hpU : ⇑pU = ⇑(sl2VermaProj K n) :=
    TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv ..
  have hker : LinearMap.ker pU = (sl2VermaNatCompSeries K n) (1 : Fin 2).castSucc := by
    ext x; simp only [LinearMap.mem_ker, hpU]
    change x ∈ LinearMap.ker (sl2VermaProj K n).toLinearMap ↔
      x ∈ TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
        (TauCeti.vermaModule_ι_smul _ _) (sl2VermaMaxSubmodule K n)
    rw [ker_sl2VermaProj, LieSubmodule.mem_toSubmodule,
      TauCeti.UniversalEnvelopingAlgebra.mem_lieSubmoduleOrderIso]
  obtain ⟨eStd⟩ := TauCeti.Sl2Std.nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := n)
  let eStdU := TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _)
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _) eStd
  let eTop : (↥((sl2VermaNatCompSeries K n) (1 : Fin 2).succ) ⧸
      Submodule.comap ((sl2VermaNatCompSeries K n) (1 : Fin 2).succ).subtype
        ((sl2VermaNatCompSeries K n) (1 : Fin 2).castSucc)) ≃ₗ[U]
      (sl2VermaModule K (n : K) ⧸ LinearMap.ker pU) :=
    Submodule.Quotient.equiv _ _ (Submodule.topEquiv (R := U) (M := sl2VermaModule K (n : K)))
      (by ext x; rw [hker, Submodule.mem_map]
          exact ⟨fun ⟨⟨a, _⟩, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩)
  exact ⟨(eTop.trans
    (pU.quotKerEquivOfSurjective (hpU.symm ▸ sl2VermaProj_surjective K n))).trans eStdU⟩

private theorem eq_of_nonempty_linearEquiv_asModule_irred (K : Type u) [Field K] [CharZero K]
    {mu1 mu2 : K}
    (h : let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
           (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu1))
         let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
           (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu2))
         Nonempty (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
             (TauCeti.slTwoWeight mu1) ≃ₗ[UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)]
           TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K)
             (TauCeti.slTwoWeight mu2))) :
    mu1 = mu2 := by
  let L1 := TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu1)
  let L2 := TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu2)
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K) L1
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K) L2
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
    (SpecialLinear.sl (Fin 2) K) L1
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
    (SpecialLinear.sl (Fin 2) K) L2
  obtain ⟨eU⟩ := h
  exact eq_of_lieModuleEquiv_irreducibleQuotient K
    ((TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
      (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _)
      (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _)).symm
      eU)

/-- Exact formula for Jordan--Hölder composition multiplicities `[M(λ) : L(μ)]` of `sl₂(K)` Verma
modules: `[M(λ) : L(μ)] = 1` if `μ = λ` or if `λ = n ∈ ℕ` and `μ = -n - 2`, and `0` otherwise. -/
theorem sl2VermaCompMult_eq (K : Type u) [Field K] [CharZero K] (lam mu : K) :
    sl2VermaCompMult K lam mu =
      (@ite ℕ (mu = lam) (Classical.propDecidable _) 1 0) +
      (@ite ℕ (∃ n : ℕ, lam = (n : K) ∧ mu = -(n : K) - 2) (Classical.propDecidable _) 1 0) := by
  classical
  let U := UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
    (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu))
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K (SpecialLinear.sl (Fin 2) K)
    (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu))
  let _ := isNoetherian_sl2Verma K lam
  let _ := isArtinian_sl2Verma K lam
  change TauCeti.jordanHolderMultiplicity U (sl2VermaModule K lam)
    (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu)) = _
  by_cases hnat : ∃ n : ℕ, lam = (n : K)
  · obtain ⟨n, rfl⟩ := hnat
    have hcond : (∃ m : ℕ, (n : K) = (m : K) ∧ mu = -(m : K) - 2) ↔ mu = -(n : K) - 2 :=
      ⟨fun ⟨m, hnm, hm⟩ ↦ (show n = m by exact_mod_cast hnm) ▸ hm, fun h ↦ ⟨n, rfl, h⟩⟩
    simp only [hcond]
    rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity (sl2VermaNatCompSeries K n)
        rfl rfl,
      TauCeti.compositionMultiplicity_eq_sum_ite, Fin.sum_univ_two]
    have h_f0 : TauCeti.IsCompositionFactorAt (sl2VermaNatCompSeries K n) 0
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu)) ↔
        mu = -(n : K) - 2 := by
      rw [TauCeti.isCompositionFactorAt_iff]
      constructor
      · rintro ⟨eQ⟩
        obtain ⟨e0⟩ := sl2VermaMax_linearEquiv_irred K n
        exact (eq_of_nonempty_linearEquiv_asModule_irred K ⟨e0.symm.trans eQ⟩).symm
      · rintro rfl; exact sl2VermaMax_linearEquiv_irred K n
    have h_f1 : TauCeti.IsCompositionFactorAt (sl2VermaNatCompSeries K n) 1
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight mu)) ↔
        mu = (n : K) := by
      rw [TauCeti.isCompositionFactorAt_iff]
      constructor
      · rintro ⟨eQ⟩
        obtain ⟨e1⟩ := sl2VermaQuot_linearEquiv_irred K n
        exact (eq_of_nonempty_linearEquiv_asModule_irred K ⟨e1.symm.trans eQ⟩).symm
      · rintro rfl; exact sl2VermaQuot_linearEquiv_irred K n
    simp only [h_f0, h_f1, add_comm]
  · push Not at hnat
    have hno : ¬ ∃ n : ℕ, lam = (n : K) ∧ mu = -(n : K) - 2 := fun ⟨n, hn, _⟩ ↦ hnat n hn
    simp only [hno, ↓reduceIte, add_zero]
    have hsimp : IsSimpleModule U (sl2VermaModule K lam) :=
      (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule
        (TauCeti.vermaModule_ι_smul _ _)).mp ((sl2Verma_irreducible_iff_notNat K lam).mpr hnat)
    obtain ⟨eIrr⟩ := sl2VermaEquivIrreducibleQuotient K lam hnat
    by_cases hEq : mu = lam
    · subst hEq; simp only [↓reduceIte]
      let eU := TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
        (TauCeti.vermaModule_ι_smul _ _)
        (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _) eIrr
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ eU
    · simp only [hEq, ↓reduceIte]
      refine TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun eM ↦ hEq ?_⟩
      let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (SpecialLinear.sl (Fin 2) K)
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam))
      let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K
        (SpecialLinear.sl (Fin 2) K)
        (TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam))
      let eIrrU := TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
        (TauCeti.vermaModule_ι_smul _ _)
        (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul K (SpecialLinear.sl (Fin 2) K) _) eIrr
      exact (eq_of_nonempty_linearEquiv_asModule_irred K ⟨eIrrU.symm.trans eM⟩).symm

/-! #### Indecomposable projective covers `P(μ)` and BGG reciprocity -/

section BigProjective

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Explicit indecomposable projective cover `P(-n - 2)` of `L(-n - 2)` in Category `O(sl₂)`,
realized as a non-split `sl₂(K)`-extension `0 → M(n) → P(-n - 2) → M(-n - 2) → 0`. -/
private structure Sl2BigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) where
  fst : sl2VermaModule K (n : K)
  snd : sl2VermaModule K (-(n : K) - 2)

private theorem Sl2BigProj.ext {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {p q : Sl2BigProj K n} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; congr

private noncomputable instance instZeroBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Zero (Sl2BigProj K n) := ⟨⟨0, 0⟩⟩
private noncomputable instance instAddBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Add (Sl2BigProj K n) := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
private noncomputable instance instNegBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Neg (Sl2BigProj K n) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
private noncomputable instance instSubBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Sub (Sl2BigProj K n) := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
private noncomputable instance instSMulBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    SMul K (Sl2BigProj K n) := ⟨fun c p ↦ ⟨c • p.fst, c • p.snd⟩⟩

private noncomputable instance instAddCommGroupBigProj (K : Type u) [Field K] [CharZero K]
    (n : ℕ) : AddCommGroup (Sl2BigProj K n) where
  add_assoc _ _ _ := Sl2BigProj.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Sl2BigProj.ext (zero_add _) (zero_add _)
  add_zero _ := Sl2BigProj.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := Sl2BigProj.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Sl2BigProj.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Sl2BigProj.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private noncomputable instance instModuleBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Module K (Sl2BigProj K n) where
  one_smul _ := Sl2BigProj.ext (one_smul K _) (one_smul K _)
  mul_smul _ _ _ := Sl2BigProj.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Sl2BigProj.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Sl2BigProj.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Sl2BigProj.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Sl2BigProj.ext (zero_smul K _) (zero_smul K _)

private noncomputable def bigProjShift (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaModule K (-(n : K) - 2) →ₗ[K] sl2VermaModule K (n : K) :=
  (sl2VermaBasis K (-(n : K) - 2)).constr K fun k ↦
    ((Nat.choose (n + k) k : ℕ) : K) • sl2VermaBasis K (n : K) (n + k)

private theorem bigProjShift_basis (K : Type u) [Field K] [CharZero K] (n k : ℕ) :
    bigProjShift K n (sl2VermaBasis K (-(n : K) - 2) k) =
      ((Nat.choose (n + k) k : ℕ) : K) • sl2VermaBasis K (n : K) (n + k) := by simp [bigProjShift]

private theorem bigProjShift_lie_F (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (w : sl2VermaModule K (-(n : K) - 2)) :
    bigProjShift K n ⁅sl2F K, w⁆ = ⁅sl2F K, bigProjShift K n w⁆ := by
  have heq : (bigProjShift K n).comp
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) _ (sl2F K)) =
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) _ (sl2F K)).comp (bigProjShift K n) := by
    refine (sl2VermaBasis K (-(n : K) - 2)).ext fun k ↦ ?_
    simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_sl2F_sl2VermaBasis,
      map_smul, bigProjShift_basis, smul_smul]
    rw [show n + (k + 1) = n + k + 1 by omega]
    congr 1
    have hnat : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + k).choose k * (n + k + 1) := by
      rw [mul_comm]; exact (choose_succ_mul_eq n k).symm
    exact_mod_cast (show (k + 1) * (n + k + 1).choose (k + 1) = (n + k).choose k * (n + k + 1)
      from by rwa [show n + (k + 1) = n + k + 1 by omega] at hnat)
  exact LinearMap.congr_fun heq w

private theorem bigProjShift_lie_H (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (w : sl2VermaModule K (-(n : K) - 2)) :
    ⁅sl2H K, bigProjShift K n w⁆ - bigProjShift K n ⁅sl2H K, w⁆ =
      (2 : K) • bigProjShift K n w := by
  have heq : (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) _ (sl2H K)).comp (bigProjShift K n) -
      (bigProjShift K n).comp (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) _ (sl2H K)) =
      (2 : K) • bigProjShift K n := by
    refine (sl2VermaBasis K (-(n : K) - 2)).ext fun k ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply, bigProjShift_basis, lie_sl2H_sl2VermaBasis,
      map_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  exact LinearMap.congr_fun heq w

private noncomputable def bigProjDiagOp (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (y : SpecialLinear.sl (Fin 2) K) : Module.End K (Sl2BigProj K n) where
  toFun p := ⟨⁅y, p.fst⁆, ⁅y, p.snd⁆⟩
  map_add' _ _ := Sl2BigProj.ext (lie_add _ _ _) (lie_add _ _ _)
  map_smul' _ _ := Sl2BigProj.ext (lie_smul _ _ _) (lie_smul _ _ _)

private noncomputable def bigProjEOp (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Module.End K (Sl2BigProj K n) where
  toFun p := ⟨⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd, ⁅sl2E K, p.snd⁆⟩
  map_add' p q := Sl2BigProj.ext
    (by change ⁅sl2E K, p.fst + q.fst⁆ + bigProjShift K n (p.snd + q.snd) =
          (⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd) + (⁅sl2E K, q.fst⁆ + bigProjShift K n q.snd)
        rw [lie_add, map_add]; abel)
    (lie_add _ _ _)
  map_smul' c p := Sl2BigProj.ext
    (by change ⁅sl2E K, c • p.fst⁆ + bigProjShift K n (c • p.snd) =
          c • (⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd)
        rw [lie_smul, map_smul, smul_add])
    (lie_smul _ _ _)

private theorem lie_bigProjEOp_FOp (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅bigProjEOp K n, bigProjDiagOp K n (sl2F K)⁆ = bigProjDiagOp K n (sl2H K) := by
  change bigProjEOp K n * bigProjDiagOp K n (sl2F K) -
    bigProjDiagOp K n (sl2F K) * bigProjEOp K n = bigProjDiagOp K n (sl2H K)
  refine LinearMap.ext fun p ↦ Sl2BigProj.ext ?_ ?_
  · change ⁅sl2E K, ⁅sl2F K, p.fst⁆⁆ + bigProjShift K n ⁅sl2F K, p.snd⁆ -
        ⁅sl2F K, ⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd⁆ = ⁅sl2H K, p.fst⁆
    rw [leibniz_lie, lie_sl2E_sl2F, lie_add, bigProjShift_lie_F]; abel
  · change ⁅sl2E K, ⁅sl2F K, p.snd⁆⁆ - ⁅sl2F K, ⁅sl2E K, p.snd⁆⁆ = ⁅sl2H K, p.snd⁆
    rw [leibniz_lie, lie_sl2E_sl2F]; abel

private theorem lie_bigProjHOp_EOp (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅bigProjDiagOp K n (sl2H K), bigProjEOp K n⁆ = (2 : K) • bigProjEOp K n := by
  change bigProjDiagOp K n (sl2H K) * bigProjEOp K n -
    bigProjEOp K n * bigProjDiagOp K n (sl2H K) = (2 : K) • bigProjEOp K n
  refine LinearMap.ext fun p ↦ Sl2BigProj.ext ?_ ?_
  · change ⁅sl2H K, ⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd⁆ -
        (⁅sl2E K, ⁅sl2H K, p.fst⁆⁆ + bigProjShift K n ⁅sl2H K, p.snd⁆) =
        (2 : K) • (⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd)
    have hS := bigProjShift_lie_H K n p.snd
    rw [lie_add, leibniz_lie, lie_sl2H_sl2E, smul_lie, smul_add]
    calc (2 : K) • ⁅sl2E K, p.fst⁆ + ⁅sl2E K, ⁅sl2H K, p.fst⁆⁆ + ⁅sl2H K, bigProjShift K n p.snd⁆ -
          (⁅sl2E K, ⁅sl2H K, p.fst⁆⁆ + bigProjShift K n ⁅sl2H K, p.snd⁆)
        = (2 : K) • ⁅sl2E K, p.fst⁆ +
            (⁅sl2H K, bigProjShift K n p.snd⁆ - bigProjShift K n ⁅sl2H K, p.snd⁆) := by abel
      _ = (2 : K) • ⁅sl2E K, p.fst⁆ + (2 : K) • bigProjShift K n p.snd := by rw [hS]
  · change ⁅sl2H K, ⁅sl2E K, p.snd⁆⁆ - ⁅sl2E K, ⁅sl2H K, p.snd⁆⁆ = (2 : K) • ⁅sl2E K, p.snd⁆
    rw [leibniz_lie, lie_sl2H_sl2E, smul_lie]; abel

private theorem lie_bigProjHOp_FOp (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ⁅bigProjDiagOp K n (sl2H K), bigProjDiagOp K n (sl2F K)⁆ =
      -((2 : K) • bigProjDiagOp K n (sl2F K)) := by
  change bigProjDiagOp K n (sl2H K) * bigProjDiagOp K n (sl2F K) -
    bigProjDiagOp K n (sl2F K) * bigProjDiagOp K n (sl2H K) =
      -((2 : K) • bigProjDiagOp K n (sl2F K))
  refine LinearMap.ext fun p ↦ Sl2BigProj.ext ?_ ?_
  · change ⁅sl2H K, ⁅sl2F K, p.fst⁆⁆ - ⁅sl2F K, ⁅sl2H K, p.fst⁆⁆ = -((2 : K) • ⁅sl2F K, p.fst⁆)
    rw [leibniz_lie, lie_sl2H_sl2F, neg_lie, smul_lie]; abel
  · change ⁅sl2H K, ⁅sl2F K, p.snd⁆⁆ - ⁅sl2F K, ⁅sl2H K, p.snd⁆⁆ = -((2 : K) • ⁅sl2F K, p.snd⁆)
    rw [leibniz_lie, lie_sl2H_sl2F, neg_lie, smul_lie]; abel

private noncomputable def bigProjRep (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K (Sl2BigProj K n) :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis K)
    (TauCeti.lie_slFinTwoBasis_zero_one K) (TauCeti.lie_slFinTwoBasis_two_zero K)
    (TauCeti.lie_slFinTwoBasis_two_one K) (bigProjEOp K n) (bigProjDiagOp K n (sl2F K))
    (bigProjDiagOp K n (sl2H K)) (lie_bigProjEOp_FOp K n) (lie_bigProjHOp_EOp K n)
    (lie_bigProjHOp_FOp K n)

private noncomputable instance instLieRingModuleBigProj (K : Type u) [Field K] [CharZero K]
    (n : ℕ) : LieRingModule (SpecialLinear.sl (Fin 2) K) (Sl2BigProj K n) :=
  LieRingModule.compLieHom (Sl2BigProj K n) (bigProjRep K n)

private noncomputable instance instLieModuleBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LieModule K (SpecialLinear.sl (Fin 2) K) (Sl2BigProj K n) :=
  LieModule.compLieHom (Sl2BigProj K n) (bigProjRep K n)

private theorem bigProj_lie_E (K : Type u) [Field K] [CharZero K] (n : ℕ) (p : Sl2BigProj K n) :
    ⁅sl2E K, p⁆ = bigProjEOp K n p := by
  conv_lhs => rw [sl2E_def]
  change bigProjRep K n (TauCeti.slFinTwoBasis K 0) p = _
  rw [bigProjRep, TauCeti.lieHomOfSl2Basis_apply]; rfl

private theorem bigProj_lie_F (K : Type u) [Field K] [CharZero K] (n : ℕ) (p : Sl2BigProj K n) :
    ⁅sl2F K, p⁆ = bigProjDiagOp K n (sl2F K) p := by
  conv_lhs => rw [sl2F_def]
  change bigProjRep K n (TauCeti.slFinTwoBasis K 1) p = _
  rw [bigProjRep, TauCeti.lieHomOfSl2Basis_apply]; rfl

private theorem bigProj_lie_H (K : Type u) [Field K] [CharZero K] (n : ℕ) (p : Sl2BigProj K n) :
    ⁅sl2H K, p⁆ = bigProjDiagOp K n (sl2H K) p := by
  conv_lhs => rw [sl2H_def]
  change bigProjRep K n (TauCeti.slFinTwoBasis K 2) p = _
  rw [bigProjRep, TauCeti.lieHomOfSl2Basis_apply]; rfl

private noncomputable def bigProjIncl (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2VermaModule K (n : K) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2BigProj K n where
  toFun u := ⟨u, 0⟩
  map_add' _ _ := Sl2BigProj.ext rfl (add_zero 0).symm
  map_smul' _ _ := Sl2BigProj.ext rfl (smul_zero _).symm
  map_lie' {x u} := by
    obtain ⟨a, b, c, rfl⟩ := eq_smul_sl2E_add_smul_sl2F_add_smul_sl2H K x
    simp only [add_lie, smul_lie, bigProj_lie_E, bigProj_lie_F, bigProj_lie_H]
    exact Sl2BigProj.ext
      (by change _ = a • (⁅sl2E K, u⁆ + bigProjShift K n 0) + b • ⁅sl2F K, u⁆ + c • ⁅sl2H K, u⁆
          simp)
      (by change 0 = a • ⁅sl2E K, (0 : sl2VermaModule K (-(n : K) - 2))⁆ +
          b • ⁅sl2F K, (0 : sl2VermaModule K (-(n : K) - 2))⁆ +
          c • ⁅sl2H K, (0 : sl2VermaModule K (-(n : K) - 2))⁆; simp)

private noncomputable def bigProjProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Sl2BigProj K n →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ sl2VermaModule K (-(n : K) - 2) where
  toFun p := p.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x p} := by
    obtain ⟨a, b, c, rfl⟩ := eq_smul_sl2E_add_smul_sl2F_add_smul_sl2H K x
    simp only [add_lie, smul_lie, bigProj_lie_E, bigProj_lie_F, bigProj_lie_H]; rfl

private theorem finrank_weightSpace_bigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) (mu : K) :
    Module.finrank K (LieModule.weightSpace (Sl2BigProj K n) (TauCeti.slTwoWeight mu)) =
      Module.finrank K (LieModule.weightSpace (sl2VermaModule K (n : K)) (TauCeti.slTwoWeight mu)) +
      Module.finrank K (LieModule.weightSpace (sl2VermaModule K (-(n : K) - 2))
        (TauCeti.slTwoWeight mu)) := by
  have hfin : ∀ (lam : K), Module.Finite K
      (LieModule.weightSpace (sl2VermaModule K lam) (TauCeti.slTwoWeight mu)) := fun lam ↦ by
    by_cases h : ∃ j : ℕ, mu = lam - 2 * (j : K)
    · obtain ⟨j, rfl⟩ := h
      exact Module.Finite.iff_fg.mpr
        (weightSpace_sl2VermaModule_eq_span K lam j ▸ Submodule.fg_span_singleton _)
    · push Not at h
      have : Subsingleton (LieModule.weightSpace (sl2VermaModule K lam) (TauCeti.slTwoWeight mu)) :=
        by rw [weightSpace_sl2VermaModule_eq_bot_of_ne K lam mu h]; infer_instance
      infer_instance
  let _ := hfin (n : K); let _ := hfin (-(n : K) - 2)
  let e : LieModule.weightSpace (Sl2BigProj K n) (TauCeti.slTwoWeight mu) ≃ₗ[K]
      LieModule.weightSpace (sl2VermaModule K (n : K)) (TauCeti.slTwoWeight mu) ×
      LieModule.weightSpace (sl2VermaModule K (-(n : K) - 2)) (TauCeti.slTwoWeight mu) :=
    { toFun := fun ⟨p, hp⟩ ↦
        (⟨p.fst, mem_weightSpace_of_lie_sl2H
            (congrArg Sl2BigProj.fst (bigProj_lie_H K n p ▸ lie_sl2H_of_mem_weightSpace hp))⟩,
         ⟨p.snd, mem_weightSpace_of_lie_sl2H
            (congrArg Sl2BigProj.snd (bigProj_lie_H K n p ▸ lie_sl2H_of_mem_weightSpace hp))⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ ⟨⟨u, w⟩, mem_weightSpace_of_lie_sl2H (by
        rw [bigProj_lie_H]
        exact Sl2BigProj.ext (lie_sl2H_of_mem_weightSpace hu) (lie_sl2H_of_mem_weightSpace hw))⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Sl2BigProj.ext rfl rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' :=
        fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

private theorem bigProj_nonSplit (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ¬ ∃ s : sl2VermaModule K (-(n : K) - 2) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2BigProj K n,
      ∀ m, bigProjProj K n (s m) = m := by
  rintro ⟨s, hs⟩
  set p := s (sl2VermaGen K (-(n : K) - 2))
  have hsnd : p.snd = sl2VermaBasis K (-(n : K) - 2) 0 := by
    rw [sl2VermaBasis_zero]; exact hs (sl2VermaGen K (-(n : K) - 2))
  have hH : ⁅sl2H K, p⁆ = (-(n : K) - 2) • p := by
    change ⁅sl2H K, s (sl2VermaGen K (-(n : K) - 2))⁆ = _
    rw [← LieModuleHom.map_lie, lie_sl2H_sl2VermaGen, map_smul]
  rw [bigProj_lie_H] at hH
  have hfstH : ⁅sl2H K, p.fst⁆ = ((n : K) - 2 * ((n + 1 : ℕ) : K)) • p.fst := by
    rw [show ⁅sl2H K, p.fst⁆ = (-(n : K) - 2) • p.fst from congrArg Sl2BigProj.fst hH]
    congr 1; push_cast; ring
  have hfst_span : p.fst ∈ K ∙ sl2VermaBasis K (n : K) (n + 1) := by
    rw [← weightSpace_sl2VermaModule_eq_span]; exact mem_weightSpace_of_lie_sl2H hfstH
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfst_span
  have hE : ⁅sl2E K, p⁆ = 0 := by
    change ⁅sl2E K, s (sl2VermaGen K (-(n : K) - 2))⁆ = 0
    rw [← LieModuleHom.map_lie, lie_sl2E_sl2VermaGen, map_zero]
  rw [bigProj_lie_E] at hE
  have hE1 : ⁅sl2E K, p.fst⁆ + bigProjShift K n p.snd = 0 := congrArg Sl2BigProj.fst hE
  rw [← hc, lie_smul, lie_sl2E_sl2VermaBasis_succ, sub_self, zero_smul, smul_zero, zero_add,
    hsnd, bigProjShift_basis, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_smul] at hE1
  exact (sl2VermaBasis K (n : K)).ne_zero n hE1

private noncomputable def conjLieRep {K : Type u} [Field K] {A B : Type u}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) (ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K B) :
    SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K A where
  toFun x := e.symm.toLinearMap.comp ((ρ x).comp e.toLinearMap)
  map_add' x y := LinearMap.ext fun a ↦ by simp
  map_smul' c x := LinearMap.ext fun a ↦ by simp
  map_lie' {x y} := LinearMap.ext fun a ↦ by
    change e.symm (ρ ⁅x, y⁆ (e a)) =
      e.symm (ρ x (e (e.symm (ρ y (e a))))) - e.symm (ρ y (e (e.symm (ρ x (e a)))))
    rw [e.apply_symm_apply, e.apply_symm_apply, ρ.map_lie]
    change e.symm (ρ x (ρ y (e a)) - ρ y (ρ x (e a))) = _; rw [map_sub]

/-- Auxiliary weight `n` when `μ = -n - 2` (`n : ℕ`) and `0` otherwise. -/
noncomputable def sl2ProjCoverWeight (K : Type u) [Field K] (mu : K) : K :=
  @dite K (∃ n : ℕ, mu = -(n : K) - 2) (Classical.propDecidable _)
    (fun h ↦ (h.choose : K)) (fun _ ↦ 0)

/-- Auxiliary `K`-subspace `⊤ ⊆ M(n)` when `μ = -n - 2` and `⊥ ⊆ M(0)` otherwise. -/
noncomputable def sl2ProjCoverSub (K : Type u) [Field K] [CharZero K] (mu : K) :
    Submodule K (sl2VermaModule K (sl2ProjCoverWeight K mu)) :=
  @dite _ (∃ n : ℕ, mu = -(n : K) - 2) (Classical.propDecidable _)
    (fun _ ↦ ⊤) (fun _ ↦ ⊥)

/-- The indecomposable projective cover `P(μ)` of `L(μ)` in Category `O(sl₂)`:
equals `M(μ)` unless `μ = -n - 2` (`n : ℕ`), in which case it is the unique non-split
extension `0 → M(n) → P(-n - 2) → M(-n - 2) → 0`. -/
noncomputable def sl2ProjCover (K : Type u) [Field K] [CharZero K] (mu : K) : Type u :=
  ↥(sl2ProjCoverSub K mu) × sl2VermaModule K mu

noncomputable instance instAddCommGroupSl2ProjCover (K : Type u) [Field K] [CharZero K] (mu : K) :
    AddCommGroup (sl2ProjCover K mu) :=
  inferInstanceAs (AddCommGroup (↥(sl2ProjCoverSub K mu) × sl2VermaModule K mu))

noncomputable instance instModuleSl2ProjCover (K : Type u) [Field K] [CharZero K] (mu : K) :
    Module K (sl2ProjCover K mu) :=
  inferInstanceAs (Module K (↥(sl2ProjCoverSub K mu) × sl2VermaModule K mu))

private noncomputable def sl2VermaEquivOfEq {K : Type u} [Field K] [CharZero K] {a b : K}
    (h : a = b) : sl2VermaModule K a ≃ₗ[K] sl2VermaModule K b := by
  subst h; exact LinearEquiv.refl K _

private noncomputable def sl2BigProjEquivOfEq {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (h : a = b) : Sl2BigProj K a ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2BigProj K b := by
  subst h; exact LieModuleEquiv.refl

private noncomputable def sl2ProjCoverLinEquivBigProj (K : Type u) [Field K] [CharZero K]
    (mu : K) (h : ∃ n : ℕ, mu = -(n : K) - 2) :
    sl2ProjCover K mu ≃ₗ[K] Sl2BigProj K h.choose := by
  have hw : sl2ProjCoverWeight K mu = (h.choose : K) := by
    classical
    unfold sl2ProjCoverWeight; split_ifs with h'
    · exact congrArg (Nat.cast : ℕ → K) (by
        have : (h'.choose : K) = (h.choose : K) := by
          linear_combination h.choose_spec - h'.choose_spec
        exact_mod_cast this)
    · exact absurd h h'
  have hsub : sl2ProjCoverSub K mu = ⊤ := by
    classical
    unfold sl2ProjCoverSub; split_ifs with h'
    · rfl
    · exact absurd h h'
  let e1 : ↥(sl2ProjCoverSub K mu) ≃ₗ[K] sl2VermaModule K (h.choose : K) :=
    ((LinearEquiv.ofEq _ _ hsub).trans (Submodule.topEquiv (R := K))).trans (sl2VermaEquivOfEq hw)
  let eProd : Sl2BigProj K h.choose ≃ₗ[K]
      sl2VermaModule K (h.choose : K) × sl2VermaModule K (-(h.choose : K) - 2) :=
    { toFun := fun p ↦ (p.fst, p.snd), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (LinearEquiv.prodCongr e1 (sl2VermaEquivOfEq h.choose_spec)).trans eProd.symm

private noncomputable def sl2ProjCoverLinEquivVerma (K : Type u) [Field K] [CharZero K]
    (mu : K) (hno : ¬ ∃ n : ℕ, mu = -(n : K) - 2) :
    sl2ProjCover K mu ≃ₗ[K] sl2VermaModule K mu := by
  have hsub : sl2ProjCoverSub K mu = ⊥ := by
    classical
    unfold sl2ProjCoverSub; split_ifs with h'
    · exact absurd h' hno
    · rfl
  have hsub0 : ∀ x : ↥(sl2ProjCoverSub K mu), x = 0 := fun ⟨_, hv⟩ ↦ by
    rw [hsub, Submodule.mem_bot] at hv; exact Subtype.ext hv
  exact
    { toFun := fun p ↦ p.2, invFun := fun w ↦ (0, w),
      left_inv := fun ⟨x, _⟩ ↦ Prod.ext (hsub0 x).symm rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The `sl₂(K)`-representation on `sl2ProjCover K mu`. -/
noncomputable def sl2ProjCoverRep (K : Type u) [Field K] [CharZero K] (mu : K) :
    SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K (sl2ProjCover K mu) :=
  @dite _ (∃ n : ℕ, mu = -(n : K) - 2) (Classical.propDecidable _)
    (fun h ↦ conjLieRep (sl2ProjCoverLinEquivBigProj K mu h) (bigProjRep K h.choose))
    (fun hno ↦ conjLieRep (sl2ProjCoverLinEquivVerma K mu hno)
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K mu)))

noncomputable instance instLieRingModuleSl2ProjCover (K : Type u) [Field K] [CharZero K] (mu : K) :
    LieRingModule (SpecialLinear.sl (Fin 2) K) (sl2ProjCover K mu) :=
  LieRingModule.compLieHom (sl2ProjCover K mu) (sl2ProjCoverRep K mu)

noncomputable instance instLieModuleSl2ProjCover (K : Type u) [Field K] [CharZero K] (mu : K) :
    LieModule K (SpecialLinear.sl (Fin 2) K) (sl2ProjCover K mu) :=
  LieModule.compLieHom (sl2ProjCover K mu) (sl2ProjCoverRep K mu)

private noncomputable def sl2ProjCoverEquivBigProj (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    sl2ProjCover K (-(n : K) - 2) ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2BigProj K n := by
  have hex : ∃ m : ℕ, (-(n : K) - 2) = -(m : K) - 2 := ⟨n, rfl⟩
  have hch : hex.choose = n := by
    have : (hex.choose : K) = (n : K) := by linear_combination hex.choose_spec
    exact_mod_cast this
  let e0 := sl2ProjCoverLinEquivBigProj K (-(n : K) - 2) hex
  have hrep : sl2ProjCoverRep K (-(n : K) - 2) = conjLieRep e0 (bigProjRep K hex.choose) := by
    classical
    unfold sl2ProjCoverRep; split_ifs with h'
    · rfl
    · exact absurd hex h'
  let eLie : sl2ProjCover K (-(n : K) - 2) ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
      Sl2BigProj K hex.choose :=
    { e0 with
      map_lie' := fun {x p} ↦ by
        change e0 (sl2ProjCoverRep K (-(n : K) - 2) x p) = bigProjRep K hex.choose x (e0 p)
        rw [hrep]; change e0 (e0.symm (bigProjRep K hex.choose x (e0 p))) = _
        exact e0.apply_symm_apply _ }
  exact eLie.trans (sl2BigProjEquivOfEq hch)

private noncomputable def sl2ProjCoverEquivVerma (K : Type u) [Field K] [CharZero K] (mu : K)
    (hno : ¬ ∃ n : ℕ, mu = -(n : K) - 2) :
    sl2ProjCover K mu ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ sl2VermaModule K mu := by
  let e0 := sl2ProjCoverLinEquivVerma K mu hno
  have hrep : sl2ProjCoverRep K mu =
      conjLieRep e0 (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (sl2VermaModule K mu)) := by
    classical
    unfold sl2ProjCoverRep; split_ifs with h'
    · exact absurd h' hno
    · rfl
  exact
    { e0 with
      map_lie' := fun {x p} ↦ by
        change e0 (sl2ProjCoverRep K mu x p) = ⁅x, e0 p⁆
        rw [hrep]; change e0 (e0.symm ⁅x, e0 p⁆) = _; exact e0.apply_symm_apply _ }

end BigProjective

/-- For every `n : ℕ`, `sl2ProjCover K (-n - 2)` fits into a non-split Verma filtration short
exact sequence `0 → M(n) → P(-n - 2) → M(-n - 2) → 0`. -/
theorem sl2ProjCover_vermaShortExact (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ∃ (ι : sl2VermaModule K (n : K) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
        sl2ProjCover K (-(n : K) - 2))
      (π : sl2ProjCover K (-(n : K) - 2) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
        sl2VermaModule K (-(n : K) - 2)),
      Function.Injective ι ∧ Function.Surjective π ∧
        LinearMap.ker π.toLinearMap = LinearMap.range ι.toLinearMap ∧
        (¬ ∃ s : sl2VermaModule K (-(n : K) - 2) →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
          sl2ProjCover K (-(n : K) - 2), ∀ m, π (s m) = m) := by
  let e := sl2ProjCoverEquivBigProj K n
  refine ⟨e.symm.toLieModuleHom.comp (bigProjIncl K n),
    (bigProjProj K n).comp e.toLieModuleHom,
    e.symm.injective.comp (fun _ _ h ↦ congrArg Sl2BigProj.fst h),
    fun m ↦ ⟨e.symm ⟨0, m⟩, by change (e (e.symm ⟨0, m⟩)).snd = m; rw [e.apply_symm_apply]⟩,
    ?_, fun ⟨s, hs⟩ ↦ bigProj_nonSplit K n ⟨e.toLieModuleHom.comp s, hs⟩⟩
  ext p; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  change (e p).snd = 0 ↔ ∃ m, e.symm ⟨m, 0⟩ = p
  exact ⟨fun h ↦ ⟨(e p).fst,
    e.injective (by rw [e.apply_symm_apply]; exact Sl2BigProj.ext rfl h.symm)⟩,
    fun ⟨m, hm⟩ ↦ by rw [← hm, e.apply_symm_apply]⟩

/-- The Verma filtration multiplicity `(P(μ) : M(λ))`, extracted directly from the weight spaces
of `sl2ProjCover K mu` via `dim P(μ)_λ - dim P(μ)_{λ + 2}`. -/
noncomputable def sl2ProjVermaMult (K : Type u) [Field K] [CharZero K] (mu lam : K) : ℕ :=
  Module.finrank K (LieModule.weightSpace (sl2ProjCover K mu) (TauCeti.slTwoWeight lam)) -
    Module.finrank K (LieModule.weightSpace (sl2ProjCover K mu) (TauCeti.slTwoWeight (lam + 2)))

/-- Exact Verma filtration multiplicity `(P(μ) : M(λ))`. -/
theorem sl2ProjVermaMult_eq (K : Type u) [Field K] [CharZero K] (mu lam : K) :
    sl2ProjVermaMult K mu lam =
      (@ite ℕ (mu = lam) (Classical.propDecidable _) 1 0) +
      (@ite ℕ (∃ n : ℕ, lam = (n : K) ∧ mu = -(n : K) - 2) (Classical.propDecidable _) 1 0) := by
  classical
  unfold sl2ProjVermaMult
  by_cases h : ∃ n : ℕ, mu = -(n : K) - 2
  · obtain ⟨n, rfl⟩ := h
    have hcond : (∃ m : ℕ, lam = (m : K) ∧ (-(n : K) - 2) = -(m : K) - 2) ↔ lam = (n : K) :=
      ⟨fun ⟨m, hm1, hm2⟩ ↦ by subst hm1; linear_combination hm2, fun h' ↦ ⟨n, h', rfl⟩⟩
    have e := sl2ProjCoverEquivBigProj K n
    have hle1 := finrank_weightSpace_verma_shift_le K (n : K) lam
    have hle2 := finrank_weightSpace_verma_shift_le K (-(n : K) - 2) lam
    have hsub1 := finrank_weightSpace_verma_sub_shift K (n : K) lam
    have hsub2 := finrank_weightSpace_verma_sub_shift K (-(n : K) - 2) lam
    rw [finrank_weightSpace_congr e lam, finrank_weightSpace_congr e (lam + 2),
      finrank_weightSpace_bigProj, finrank_weightSpace_bigProj]
    simp only [hcond, show (-(n : K) - 2 = lam) ↔ (lam = -(n : K) - 2) from eq_comm]; omega
  · have hno : ¬ ∃ n : ℕ, lam = (n : K) ∧ mu = -(n : K) - 2 := fun ⟨n, _, hm⟩ ↦ h ⟨n, hm⟩
    have e := sl2ProjCoverEquivVerma K mu h
    rw [finrank_weightSpace_congr e lam, finrank_weightSpace_congr e (lam + 2),
      finrank_weightSpace_verma_sub_shift]
    simp only [hno, ↓reduceIte, add_zero, eq_comm]

/-- **BGG Reciprocity for `sl₂(K)`**: for all weights `λ, μ : K`, the Verma filtration
multiplicity `(P(μ) : M(λ))` of `M(λ)` in the indecomposable projective cover `P(μ)` equals
the Jordan--Hölder composition multiplicity `[M(λ) : L(μ)]` of `L(μ)` in `M(λ)`. -/
theorem sl2BggReciprocity (K : Type u) [Field K] [CharZero K] (lam mu : K) :
    sl2ProjVermaMult K mu lam = sl2VermaCompMult K lam mu := by
  rw [sl2ProjVermaMult_eq, sl2VermaCompMult_eq]

end WeylCharacterAndBGG

/-! ### Section 3: Concrete non-vacuity witnesses over `ℚ` -/

section RationalWitnesses

/-- Non-integral weight witness over `ℚ`: `M(1/2)` is irreducible with Casimir eigenvalue `5/4`,
no nonzero maps to `M(1)`, and `[M(1/2) : L(1/2)] = (P(1/2) : M(1/2)) = 1`. -/
theorem sl2Verma_rat_half_witness :
    LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (sl2VermaModule ℚ (1 / 2 : ℚ)) ∧
      sl2CasimirScalar ℚ (1 / 2 : ℚ) = 5 / 4 ∧
      (∀ φ : sl2VermaModule ℚ (1 / 2 : ℚ) →ₗ⁅ℚ,SpecialLinear.sl (Fin 2) ℚ⁆
        sl2VermaModule ℚ (1 : ℚ), φ = 0) ∧
      sl2VermaCompMult ℚ (1 / 2 : ℚ) (1 / 2 : ℚ) = 1 ∧
      sl2ProjVermaMult ℚ (1 / 2 : ℚ) (1 / 2 : ℚ) = 1 := by
  have hcomp : sl2VermaCompMult ℚ (1 / 2 : ℚ) (1 / 2 : ℚ) = 1 := by
    rw [sl2VermaCompMult_eq]
    have hno : ¬ ∃ n : ℕ, (1 / 2 : ℚ) = (n : ℚ) ∧ (1 / 2 : ℚ) = -(n : ℚ) - 2 := fun ⟨n, h1, h2⟩ ↦
      by linarith
    simp only [↓reduceIte, hno, add_zero]
  refine ⟨(sl2Verma_irreducible_iff_notNat ℚ (1 / 2 : ℚ)).mpr (fun n hn ↦ by
      have : (1 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast (show (1 : ℚ) = 2 * (n : ℚ) by linarith)
      omega), by rw [sl2CasimirScalar_apply]; norm_num,
    fun φ ↦ lieModuleHom_eq_zero_of_casimirScalar_ne (by norm_num) φ,
    hcomp, (sl2BggReciprocity ℚ (1 / 2 : ℚ) (1 / 2 : ℚ)).trans hcomp⟩

/-- Dominant integral weight `n = 1` BGG witness over `ℚ`: `0 → M(-3) → M(1) → L(1) → 0` is
exact onto the 2-dimensional standard module, `C` acts as `3`, `[M(1) : L(-3)] = 1`,
`(P(-3) : M(1)) = 1`, and `ch L(1) · Δ = e¹ - e⁻³`. -/
theorem sl2Verma_rat_one_bgg_witness :
    ¬ LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (sl2VermaModule ℚ (1 : ℚ)) ∧
      sl2CasimirScalar ℚ (1 : ℚ) = 3 ∧ sl2CasimirScalar ℚ (-3 : ℚ) = 3 ∧
      Module.finrank ℚ (TauCeti.Sl2Std ℚ 1) = 2 ∧
      sl2VermaCompMult ℚ (1 : ℚ) (-3 : ℚ) = 1 ∧ sl2ProjVermaMult ℚ (-3 : ℚ) (1 : ℚ) = 1 ∧
      TauCeti.formalCharacter ℚ (TauCeti.slTwoDiagonalCartan ℚ) (TauCeti.Sl2Std ℚ 1) *
        TauCeti.weylDenominator (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℚ))
          (TauCeti.slTwoPositiveBase ℚ) =
        AddMonoidAlgebra.single (TauCeti.slTwoWeight (1 : ℚ)) (1 : ℤ) -
          AddMonoidAlgebra.single (TauCeti.slTwoWeight (-3 : ℚ)) (1 : ℤ) := by
  have hcomp : sl2VermaCompMult ℚ (1 : ℚ) (-3 : ℚ) = 1 := by
    rw [sl2VermaCompMult_eq]
    have h1 : (-3 : ℚ) ≠ (1 : ℚ) := by norm_num
    have h2 : ∃ n : ℕ, (1 : ℚ) = (n : ℚ) ∧ (-3 : ℚ) = -(n : ℚ) - 2 := ⟨1, by norm_num, by norm_num⟩
    simp only [h1, h2, ↓reduceIte, zero_add]
  refine ⟨fun hirr ↦ (sl2Verma_irreducible_iff_notNat ℚ (1 : ℚ)).mp hirr 1 (by norm_num),
    by rw [sl2CasimirScalar_apply]; norm_num, by rw [sl2CasimirScalar_apply]; norm_num,
    (sl2Verma_bggShortExact_natWeight ℚ 1).2.2.2.1, hcomp,
    (sl2BggReciprocity ℚ (1 : ℚ) (-3 : ℚ)).trans hcomp,
    by simpa [show (-(1 : ℚ) - 2 : ℚ) = (-3 : ℚ) by norm_num] using sl2WeylCharacter_eq ℚ 1⟩

/-- Dominant integral weight `n = 2` witness over `ℚ`: `C` acts as `8` on `M(2)` and `M(-4)`,
`L(2)` has dimension `3`, `[M(2) : L(2)] = [M(2) : L(-4)] = 1`, `[M(2) : L(0)] = 0`, and
`(P(-4) : M(2)) = 1`. -/
theorem sl2Verma_rat_two_witness :
    sl2CasimirScalar ℚ (2 : ℚ) = 8 ∧ sl2CasimirScalar ℚ (-4 : ℚ) = 8 ∧
      Module.finrank ℚ (TauCeti.Sl2Std ℚ 2) = 3 ∧
      sl2VermaCompMult ℚ (2 : ℚ) (2 : ℚ) = 1 ∧ sl2VermaCompMult ℚ (2 : ℚ) (-4 : ℚ) = 1 ∧
      sl2VermaCompMult ℚ (2 : ℚ) (0 : ℚ) = 0 ∧ sl2ProjVermaMult ℚ (-4 : ℚ) (2 : ℚ) = 1 := by
  have hcomp_m4 : sl2VermaCompMult ℚ (2 : ℚ) (-4 : ℚ) = 1 := by
    rw [sl2VermaCompMult_eq]
    have h1 : (-4 : ℚ) ≠ (2 : ℚ) := by norm_num
    have h2 : ∃ n : ℕ, (2 : ℚ) = (n : ℚ) ∧ (-4 : ℚ) = -(n : ℚ) - 2 := ⟨2, by norm_num, by norm_num⟩
    simp only [h1, h2, ↓reduceIte, zero_add]
  refine ⟨by rw [sl2CasimirScalar_apply]; norm_num, by rw [sl2CasimirScalar_apply]; norm_num,
    (sl2Verma_bggShortExact_natWeight ℚ 2).2.2.2.1, ?_, hcomp_m4, ?_,
    (sl2BggReciprocity ℚ (2 : ℚ) (-4 : ℚ)).trans hcomp_m4⟩
  · rw [sl2VermaCompMult_eq]
    have hno : ¬ ∃ n : ℕ, (2 : ℚ) = (n : ℚ) ∧ (2 : ℚ) = -(n : ℚ) - 2 := fun ⟨n, h1, h2⟩ ↦ by
      linarith
    simp only [↓reduceIte, hno, add_zero]
  · rw [sl2VermaCompMult_eq]
    have h1 : (0 : ℚ) ≠ (2 : ℚ) := by norm_num
    have hno : ¬ ∃ n : ℕ, (2 : ℚ) = (n : ℚ) ∧ (0 : ℚ) = -(n : ℚ) - 2 := fun ⟨n, h1, h2⟩ ↦ by
      linarith
    simp only [h1, hno, ↓reduceIte, add_zero]

end RationalWitnesses

end

end RepresentationTheory.TateVermaBurnside
