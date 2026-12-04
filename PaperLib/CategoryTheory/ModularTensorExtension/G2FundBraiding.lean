module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2FundamentalRep
public import PaperLib.CategoryTheory.ModularTensorExtension.G2MatrixSpec

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental Braiding Algebra and Adjoint Projector for $U_v(\mathfrak{g}_2)$

This module establishes the algebraic structure of `g2Braiding V V` on the $7$-dimensional
fundamental representation $V = V(\omega_1)$ of $U_v(\mathfrak{g}_2)$:

- `HasBlockMats`: block-diagonal algebra on the 19 weight blocks of $V \otimes V$ (6 one-dim,
  6 two-dim, 4 type-A four-dim, 2 type-B four-dim, 1 seven-dim).
- Exact rank-1 and rank-2 factorizations of `(M - v^2 I)(M + I)` on the 4×4 and 7×7 blocks,
  yielding the quartic minimal polynomial `(R - v^2)(R + 1)(R + v^{-6})(R - v^{-12}) = 0`,
  Laurent integrality and specialization of `g2Braiding V V` and `g2BraidingInv V V`.
- The Lagrange adjoint idempotent `g2AdjProj` onto the $14$-dimensional adjoint summand
  $V(\omega_2)$, its specialization along ring homomorphisms, and its exact block traces
  `(0, 1, 1, 1, 2)`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section FundBraiding

/-! ### 1. Block-Diagonal Algebra on $V \otimes V$ -/

section BlockAlgebra

variable {F : Type*} [Field F]

/-- Product weight on `Fin 7 × Fin 7` for $V(\omega_1) \otimes V(\omega_1)$. -/
def g2FundProdWt (p : Fin 7 × Fin 7) : ℤ × ℤ :=
  g2FundWt p.1 + g2FundWt p.2

lemma g2FundProdWt_def (p : Fin 7 × Fin 7) :
    g2FundProdWt p = g2FundWt p.1 + g2FundWt p.2 := rfl

/-- 2×2 block matrix of `g2Braiding V V` on the 6 long-root blocks. -/
def g2Mat2Entry (t : F) (r c : Fin 2) : F :=
  match r.1, c.1 with
  | 0, 0 => t ^ 2 - 1 | 0, 1 => t | 1, 0 => t | _, _ => 0

/-- 4×4 type-B block matrix of `g2Braiding V V`. -/
def g2Mat4BEntry (t : F) (r c : Fin 4) : F :=
  t ^ (-6 : ℤ) * match r.1, c.1 with
    | 0, 0 => -1 + t ^ 2 - t ^ 6 + t ^ 8 | 0, 1 => t ^ 2 - t ^ 4
    | 0, 2 => -t ^ 5 + t ^ 7 | 0, 3 => t ^ 6
    | 1, 0 => 1 - t ^ 4 | 1, 1 => -t ^ 2 + t ^ 8 | 1, 2 => t ^ 5
    | 2, 0 => -t ^ 3 + t ^ 7 | 2, 1 => t ^ 5 | 3, 0 => t ^ 6 | _, _ => 0

/-- Uniform block-diagonal representation of an endomorphism of $V \otimes V$ on the 19 weight
blocks (`6 × 1`, `6 × 2`, `4 × 4A`, `2 × 4B`, `1 × 7`). -/
structure HasBlockMats (f : Module.End F (Fin 7 × Fin 7 → F)) (c1 : F)
    (M2 : Fin 2 → Fin 2 → F) (M4A M4B : Fin 4 → Fin 4 → F)
    (M7 : Fin 7 → Fin 7 → F) : Prop where
  wt : ∀ p q, g2FundProdWt p ≠ g2FundProdWt q → f (Pi.single p 1) q = 0
  b1 : ∀ k : Fin 6, f (Pi.single (g2B1Idx k) 1) (g2B1Idx k) = c1
  b2 : ∀ (k : Fin 6) (r c : Fin 2), f (Pi.single (g2B2Idx k c) 1) (g2B2Idx k r) = M2 r c
  b4A : ∀ (k : Fin 4) (r c : Fin 4), f (Pi.single (g2B4AIdx k c) 1) (g2B4AIdx k r) = M4A r c
  b4B : ∀ (k : Fin 2) (r c : Fin 4), f (Pi.single (g2B4BIdx k c) 1) (g2B4BIdx k r) = M4B r c
  b7 : ∀ r c : Fin 7, f (Pi.single (g2B7Idx c) 1) (g2B7Idx r) = M7 r c

private lemma g2B2Idx_inj (k : Fin 6) : Function.Injective (g2B2Idx k) := by
  intro a b h; fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [g2B2Idx_def] at h ⊢

private lemma g2B4AIdx_inj (k : Fin 4) : Function.Injective (g2B4AIdx k) := by
  intro a b h; fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [g2B4AIdx_def] at h ⊢

private lemma g2B4BIdx_inj (k : Fin 2) : Function.Injective (g2B4BIdx k) := by
  intro a b h; fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [g2B4BIdx_def] at h ⊢

private lemma g2B7Idx_inj : Function.Injective g2B7Idx := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [g2B7Idx_def] at h ⊢

private lemma filter_wt_b1 (k : Fin 6) :
    Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B1Idx k)) = {g2B1Idx k} := by
  revert k; decide

private lemma filter_wt_b2 (k : Fin 6) (j : Fin 2) :
    Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B2Idx k j)) =
      Finset.univ.image (g2B2Idx k) := by
  revert k j; decide

private lemma filter_wt_b4A (k : Fin 4) (j : Fin 4) :
    Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4AIdx k j)) =
      Finset.univ.image (g2B4AIdx k) := by
  revert k j; decide

private lemma filter_wt_b4B (k : Fin 2) (j : Fin 4) :
    Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4BIdx k j)) =
      Finset.univ.image (g2B4BIdx k) := by
  revert k j; decide

private lemma filter_wt_b7 (j : Fin 7) :
    Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B7Idx j)) =
      Finset.univ.image g2B7Idx := by
  revert j; decide

private lemma g2FundProd_partition (p : Fin 7 × Fin 7) :
    (∃ k : Fin 6, p = g2B1Idx k) ∨
    (∃ k : Fin 6, ∃ j : Fin 2, p = g2B2Idx k j) ∨
    (∃ k : Fin 4, ∃ j : Fin 4, p = g2B4AIdx k j) ∨
    (∃ k : Fin 2, ∃ j : Fin 4, p = g2B4BIdx k j) ∨
    (∃ j : Fin 7, p = g2B7Idx j) := by
  revert p; decide

/-- Standard `n × n` identity matrix entry `δ_{r, c}`. -/
def matId (n : ℕ) (r c : Fin n) : F := if r = c then 1 else 0

/-- Standard `n × n` matrix product. -/
def matMul {n : ℕ} (A B : Fin n → Fin n → F) (r c : Fin n) : F :=
  ∑ m : Fin n, A r m * B m c

/-- Standard `n × n` matrix trace. -/
def matTrace {n : ℕ} (A : Fin n → Fin n → F) : F :=
  ∑ r : Fin n, A r r

lemma hasBlockMats_id :
    HasBlockMats (LinearMap.id (R := F) (M := Fin 7 × Fin 7 → F))
      1 (matId 2) (matId 4) (matId 4) (matId 7) where
  wt p q h := by
    simp only [LinearMap.id_apply, Pi.single_apply]
    split_ifs with heq
    · subst heq; exact (h rfl).elim
    · rfl
  b1 k := by simp
  b2 k r c := by
    simp only [LinearMap.id_apply, Pi.single_apply, matId]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show g2B2Idx k r ≠ g2B2Idx k c from fun e ↦ h (g2B2Idx_inj k e)]
  b4A k r c := by
    simp only [LinearMap.id_apply, Pi.single_apply, matId]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show g2B4AIdx k r ≠ g2B4AIdx k c from fun e ↦ h (g2B4AIdx_inj k e)]
  b4B k r c := by
    simp only [LinearMap.id_apply, Pi.single_apply, matId]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show g2B4BIdx k r ≠ g2B4BIdx k c from fun e ↦ h (g2B4BIdx_inj k e)]
  b7 r c := by
    simp only [LinearMap.id_apply, Pi.single_apply, matId]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show g2B7Idx r ≠ g2B7Idx c from fun e ↦ h (g2B7Idx_inj e)]

lemma HasBlockMats.add {f g : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 c1' : F} {M2 M2' : Fin 2 → Fin 2 → F}
    {M4A M4A' M4B M4B' : Fin 4 → Fin 4 → F} {M7 M7' : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7) (hg : HasBlockMats g c1' M2' M4A' M4B' M7') :
    HasBlockMats (f + g) (c1 + c1') (fun r c ↦ M2 r c + M2' r c)
      (fun r c ↦ M4A r c + M4A' r c) (fun r c ↦ M4B r c + M4B' r c)
      (fun r c ↦ M7 r c + M7' r c) where
  wt p q h := by simp [hf.wt p q h, hg.wt p q h]
  b1 k := by simp [hf.b1 k, hg.b1 k]
  b2 k r c := by simp [hf.b2 k r c, hg.b2 k r c]
  b4A k r c := by simp [hf.b4A k r c, hg.b4A k r c]
  b4B k r c := by simp [hf.b4B k r c, hg.b4B k r c]
  b7 r c := by simp [hf.b7 r c, hg.b7 r c]

lemma HasBlockMats.sub {f g : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 c1' : F} {M2 M2' : Fin 2 → Fin 2 → F}
    {M4A M4A' M4B M4B' : Fin 4 → Fin 4 → F} {M7 M7' : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7) (hg : HasBlockMats g c1' M2' M4A' M4B' M7') :
    HasBlockMats (f - g) (c1 - c1') (fun r c ↦ M2 r c - M2' r c)
      (fun r c ↦ M4A r c - M4A' r c) (fun r c ↦ M4B r c - M4B' r c)
      (fun r c ↦ M7 r c - M7' r c) where
  wt p q h := by simp [hf.wt p q h, hg.wt p q h]
  b1 k := by simp [hf.b1 k, hg.b1 k]
  b2 k r c := by simp [hf.b2 k r c, hg.b2 k r c]
  b4A k r c := by simp [hf.b4A k r c, hg.b4A k r c]
  b4B k r c := by simp [hf.b4B k r c, hg.b4B k r c]
  b7 r c := by simp [hf.b7 r c, hg.b7 r c]

lemma HasBlockMats.smul {f : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 : F} {M2 : Fin 2 → Fin 2 → F}
    {M4A M4B : Fin 4 → Fin 4 → F} {M7 : Fin 7 → Fin 7 → F}
    (s : F) (hf : HasBlockMats f c1 M2 M4A M4B M7) :
    HasBlockMats (s • f) (s * c1) (fun r c ↦ s * M2 r c)
      (fun r c ↦ s * M4A r c) (fun r c ↦ s * M4B r c) (fun r c ↦ s * M7 r c) where
  wt p q h := by simp [hf.wt p q h]
  b1 k := by simp [hf.b1 k]
  b2 k r c := by simp [hf.b2 k r c]
  b4A k r c := by simp [hf.b4A k r c]
  b4B k r c := by simp [hf.b4B k r c]
  b7 r c := by simp [hf.b7 r c]

private lemma comp_single_sum (f g : Module.End F (Fin 7 × Fin 7 → F)) (p q : Fin 7 × Fin 7) :
    (f ∘ₗ g) (Pi.single p 1) q =
      ∑ m : Fin 7 × Fin 7, f (Pi.single m 1) q * g (Pi.single p 1) m := by
  have hg : g (Pi.single p 1) = ∑ m : Fin 7 × Fin 7, g (Pi.single p 1) m • Pi.single m 1 := by
    funext m; simp [Pi.single_apply]
  conv_lhs => rw [LinearMap.comp_apply, hg, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma HasBlockMats.comp {f g : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 c1' : F} {M2 M2' : Fin 2 → Fin 2 → F}
    {M4A M4A' M4B M4B' : Fin 4 → Fin 4 → F} {M7 M7' : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7) (hg : HasBlockMats g c1' M2' M4A' M4B' M7') :
    HasBlockMats (f ∘ₗ g) (c1 * c1') (matMul M2 M2')
      (matMul M4A M4A') (matMul M4B M4B') (matMul M7 M7') := by
  have hfilt (p q : Fin 7 × Fin 7) :
      (f ∘ₗ g) (Pi.single p 1) q =
        ∑ m ∈ Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt p),
          f (Pi.single m 1) q * g (Pi.single p 1) m := by
    rw [comp_single_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m ↦ g2FundProdWt m = g2FundProdWt p)]
    have h0 : ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ g2FundProdWt m = g2FundProdWt p),
        f (Pi.single m 1) q * g (Pi.single p 1) m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hg.wt p m (Ne.symm (Finset.mem_filter.mp hm).2), mul_zero]
    rw [h0, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hne; rw [hfilt]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hf.wt m q (by rw [(Finset.mem_filter.mp hm).2]; exact hne), zero_mul]
  · intro k; rw [hfilt, filter_wt_b1, Finset.sum_singleton, hf.b1 k, hg.b1 k]
  · intro k r c
    rw [hfilt, filter_wt_b2, Finset.sum_image (fun _ _ _ _ h ↦ g2B2Idx_inj k h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hf.b2 k r m, hg.b2 k m c]
  · intro k r c
    rw [hfilt, filter_wt_b4A, Finset.sum_image (fun _ _ _ _ h ↦ g2B4AIdx_inj k h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hf.b4A k r m, hg.b4A k m c]
  · intro k r c
    rw [hfilt, filter_wt_b4B, Finset.sum_image (fun _ _ _ _ h ↦ g2B4BIdx_inj k h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hf.b4B k r m, hg.b4B k m c]
  · intro r c
    rw [hfilt, filter_wt_b7, Finset.sum_image (fun _ _ _ _ h ↦ g2B7Idx_inj h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hf.b7 r m, hg.b7 m c]

lemma HasBlockMats.eq_zero {f : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 : F} {M2 : Fin 2 → Fin 2 → F}
    {M4A M4B : Fin 4 → Fin 4 → F} {M7 : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7)
    (h1 : c1 = 0) (h2 : ∀ r c, M2 r c = 0) (h4A : ∀ r c, M4A r c = 0)
    (h4B : ∀ r c, M4B r c = 0) (h7 : ∀ r c, M7 r c = 0) : f = 0 := by
  refine linMap_ext_single fun p q ↦ ?_
  by_cases hwt : g2FundProdWt p = g2FundProdWt q
  · rcases g2FundProd_partition p with
      ⟨k, rfl⟩ | ⟨k, c, rfl⟩ | ⟨k, c, rfl⟩ | ⟨k, c, rfl⟩ |
      ⟨c, rfl⟩
    · have hmem : q ∈ Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B1Idx k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b1, Finset.mem_singleton] at hmem
      subst hmem; rw [hf.b1 k, h1]; rfl
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B2Idx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b2, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b2 k r c, h2 r c]; rfl
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4AIdx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b4A, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b4A k r c, h4A r c]; rfl
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4BIdx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b4B, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b4B k r c, h4B r c]; rfl
    · have hmem : q ∈ Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B7Idx c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b7, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b7 r c, h7 r c]; rfl
  · rw [hf.wt p q hwt]; rfl

lemma HasBlockMats.hasMatEntries {R : Subring F} {f : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 : F} {M2 : Fin 2 → Fin 2 → F}
    {M4A M4B : Fin 4 → Fin 4 → F} {M7 : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7)
    (h1 : c1 ∈ R) (h2 : ∀ r c, M2 r c ∈ R) (h4A : ∀ r c, M4A r c ∈ R)
    (h4B : ∀ r c, M4B r c ∈ R) (h7 : ∀ r c, M7 r c ∈ R) : HasMatEntries R f := by
  intro p q
  by_cases hwt : g2FundProdWt p = g2FundProdWt q
  · rcases g2FundProd_partition p with
      ⟨k, rfl⟩ | ⟨k, c, rfl⟩ | ⟨k, c, rfl⟩ | ⟨k, c, rfl⟩ |
      ⟨c, rfl⟩
    · have hmem : q ∈ Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B1Idx k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b1, Finset.mem_singleton] at hmem; subst hmem; rw [hf.b1 k]; exact h1
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B2Idx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b2, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b2 k r c]; exact h2 r c
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4AIdx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b4A, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b4A k r c]; exact h4A r c
    · have hmem : q ∈ Finset.univ.filter
          (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B4BIdx k c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b4B, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b4B k r c]; exact h4B r c
    · have hmem : q ∈ Finset.univ.filter (fun m ↦ g2FundProdWt m = g2FundProdWt (g2B7Idx c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt.symm⟩
      rw [filter_wt_b7, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem; rw [hf.b7 r c]; exact h7 r c
  · rw [hf.wt p q hwt]; exact R.zero_mem

lemma HasBlockMats.sum_diag_weight {f : Module.End F (Fin 7 × Fin 7 → F)}
    {c1 : F} {M2 : Fin 2 → Fin 2 → F}
    {M4A M4B : Fin 4 → Fin 4 → F} {M7 : Fin 7 → Fin 7 → F}
    (hf : HasBlockMats f c1 M2 M4A M4B M7) (w : ℤ × ℤ → F) :
    (∑ p : Fin 7 × Fin 7, f (Pi.single p 1) p * w (g2FundProdWt p)) =
      (∑ k : Fin 6, c1 * w (g2FundProdWt (g2B1Idx k))) +
      (∑ k : Fin 6, matTrace M2 * w (g2FundProdWt (g2B2Idx k 0))) +
      (∑ k : Fin 4, matTrace M4A * w (g2FundProdWt (g2B4AIdx k 0))) +
      (∑ k : Fin 2, matTrace M4B * w (g2FundProdWt (g2B4BIdx k 0))) +
      matTrace M7 * w (0, 0) := by
  have hwt2 (k : Fin 6) (r : Fin 2) :
      g2FundProdWt (g2B2Idx k r) = g2FundProdWt (g2B2Idx k 0) := by revert k r; decide
  have hwt4A (k : Fin 4) (r : Fin 4) :
      g2FundProdWt (g2B4AIdx k r) = g2FundProdWt (g2B4AIdx k 0) := by revert k r; decide
  have hwt4B (k : Fin 2) (r : Fin 4) :
      g2FundProdWt (g2B4BIdx k r) = g2FundProdWt (g2B4BIdx k 0) := by revert k r; decide
  have hwt7 (r : Fin 7) : g2FundProdWt (g2B7Idx r) = (0, 0) := by revert r; decide
  have hb1 (k : Fin 6) :
      c1 * w (g2FundProdWt (g2B1Idx k)) =
        f (Pi.single (g2B1Idx k) 1) (g2B1Idx k) * w (g2FundProdWt (g2B1Idx k)) := by
    rw [hf.b1]
  have hb2 (k : Fin 6) :
      matTrace M2 * w (g2FundProdWt (g2B2Idx k 0)) =
        ∑ r : Fin 2, f (Pi.single (g2B2Idx k r) 1) (g2B2Idx k r) *
          w (g2FundProdWt (g2B2Idx k r)) := by
    rw [matTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hf.b2, hwt2 k r]
  have hb4A (k : Fin 4) :
      matTrace M4A * w (g2FundProdWt (g2B4AIdx k 0)) =
        ∑ r : Fin 4, f (Pi.single (g2B4AIdx k r) 1) (g2B4AIdx k r) *
          w (g2FundProdWt (g2B4AIdx k r)) := by
    rw [matTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hf.b4A, hwt4A k r]
  have hb4B (k : Fin 2) :
      matTrace M4B * w (g2FundProdWt (g2B4BIdx k 0)) =
        ∑ r : Fin 4, f (Pi.single (g2B4BIdx k r) 1) (g2B4BIdx k r) *
          w (g2FundProdWt (g2B4BIdx k r)) := by
    rw [matTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hf.b4B, hwt4B k r]
  have hb7 :
      matTrace M7 * w (0, 0) =
        ∑ r : Fin 7, f (Pi.single (g2B7Idx r) 1) (g2B7Idx r) *
          w (g2FundProdWt (g2B7Idx r)) := by
    rw [matTrace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hf.b7, hwt7 r]
  simp_rw [hb1, hb2, hb4A, hb4B, hb7]
  simp only [Fin.sum_univ_seven, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_two,
    Fintype.sum_prod_type]
  simp only [g2B1Idx_def, g2B2Idx_def, g2B4AIdx_def, g2B4BIdx_def, g2B7Idx_def,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ring

/-- The braiding `g2Braiding V V` has the exact uniform block-diagonal decomposition. -/
theorem g2Braiding_fund_hasBlockMats {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    HasBlockMats (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2))
      ((v : F) ^ 2) (g2Mat2Entry (v : F)) (g2Mat4AEntry (v : F))
      (g2Mat4BEntry (v : F)) (g2Mat7Entry (v : F)) where
  wt p q hne := by
    by_contra h0
    have hwt := (g2BraidingHom hv (g2FundMod v hv hv2) (g2FundMod v hv hv2)).map_wt p q h0
    exact hne hwt.symm
  b1 k := g2Braiding_fund_block1 hv hv2 k
  b2 k r c := g2Braiding_fund_block2 hv hv2 k r c
  b4A k r c := g2Braiding_fund_block4A hv hv2 k r c
  b4B k r c := g2Braiding_fund_block4B hv hv2 k r c
  b7 r c := g2Braiding_fund_block7 hv hv2 r c

private def g2Mat2Poly {A : Type*} [CommRing A] (t : A) (r c : Fin 2) : A :=
  match r.1, c.1 with | 0, 0 => t ^ 2 - 1 | 0, 1 => t | 1, 0 => t | _, _ => 0

private def g2Mat4APoly {A : Type*} [CommRing A] (t : A) (r c : Fin 4) : A :=
  match r.1, c.1 with
  | 0, 0 => -1 + t ^ 4 - t ^ 6 + t ^ 8 | 0, 1 => t - t ^ 5
  | 0, 2 => -t ^ 3 + t ^ 7 | 0, 3 => t ^ 5
  | 1, 0 => t ^ 3 - t ^ 5 | 1, 1 => -t ^ 4 + t ^ 8 | 1, 2 => t ^ 6
  | 2, 0 => -t ^ 5 + t ^ 7 | 2, 1 => t ^ 6 | 3, 0 => t ^ 5 | _, _ => 0

private def g2Mat4BPoly {A : Type*} [CommRing A] (t : A) (r c : Fin 4) : A :=
  match r.1, c.1 with
  | 0, 0 => -1 + t ^ 2 - t ^ 6 + t ^ 8 | 0, 1 => t ^ 2 - t ^ 4
  | 0, 2 => -t ^ 5 + t ^ 7 | 0, 3 => t ^ 6
  | 1, 0 => 1 - t ^ 4 | 1, 1 => -t ^ 2 + t ^ 8 | 1, 2 => t ^ 5
  | 2, 0 => -t ^ 3 + t ^ 7 | 2, 1 => t ^ 5 | 3, 0 => t ^ 6 | _, _ => 0

private def g2Mat7Poly {A : Type*} [CommRing A] (t : A) (r c : Fin 7) : A :=
  match r.1, c.1 with
  | 0, 0 => 1 - t ^ 2 + t ^ 4 - t ^ 6 - t ^ 8 + t ^ 10 - t ^ 12 + t ^ 14
  | 0, 1 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 0, 2 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12
  | 0, 3 => -t ^ 3 + t ^ 7 - t ^ 9 + t ^ 13 | 0, 4 => t ^ 6 - t ^ 8
  | 0, 5 => -t ^ 9 + t ^ 11 | 0, 6 => t ^ 10
  | 1, 0 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 1, 1 => t ^ 2 - t ^ 4 - t ^ 12 + t ^ 14
  | 1, 2 => -t ^ 5 + t ^ 7 | 1, 3 => t ^ 4 + t ^ 6 - t ^ 8 - t ^ 10
  | 1, 4 => -t ^ 7 + t ^ 13 | 1, 5 => t ^ 10
  | 2, 0 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12 | 2, 1 => -t ^ 5 + t ^ 7
  | 2, 2 => t ^ 8 - t ^ 10 - t ^ 12 + t ^ 14 | 2, 3 => -t ^ 7 - t ^ 9 + t ^ 11 + t ^ 13
  | 2, 4 => t ^ 10 | 3, 0 => -t ^ 7 + 2 * t ^ 9 - 2 * t ^ 11 + t ^ 13
  | 3, 1 => t ^ 8 - t ^ 10 | 3, 2 => -t ^ 11 + t ^ 13 | 3, 3 => t ^ 12
  | 4, 0 => t ^ 6 - t ^ 8 | 4, 1 => -t ^ 7 + t ^ 13 | 4, 2 => t ^ 10
  | 5, 0 => -t ^ 9 + t ^ 11 | 5, 1 => t ^ 10 | 6, 0 => t ^ 10 | _, _ => 0

private lemma map_g2Mat2Poly {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r c : Fin 2) :
    f (g2Mat2Poly t r c) = g2Mat2Poly (f t) r c := by
  fin_cases r <;> fin_cases c <;> simp [g2Mat2Poly]

private lemma map_g2Mat4APoly {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r c : Fin 4) :
    f (g2Mat4APoly t r c) = g2Mat4APoly (f t) r c := by
  fin_cases r <;> fin_cases c <;> simp [g2Mat4APoly]

private lemma map_g2Mat4BPoly {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r c : Fin 4) :
    f (g2Mat4BPoly t r c) = g2Mat4BPoly (f t) r c := by
  fin_cases r <;> fin_cases c <;> simp [g2Mat4BPoly]

private lemma map_g2Mat7Poly_lo {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r : Fin 3) (c : Fin 7) :
    f (g2Mat7Poly t ⟨r.1, by omega⟩ c) = g2Mat7Poly (f t) ⟨r.1, by omega⟩ c := by
  fin_cases r <;> fin_cases c <;> simp [g2Mat7Poly]

private lemma map_g2Mat7Poly_hi {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r : Fin 4) (c : Fin 7) :
    f (g2Mat7Poly t ⟨r.1 + 3, by omega⟩ c) = g2Mat7Poly (f t) ⟨r.1 + 3, by omega⟩ c := by
  fin_cases r <;> fin_cases c <;> simp [g2Mat7Poly, map_ofNat]

private lemma map_g2Mat7Poly {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (r c : Fin 7) :
    f (g2Mat7Poly t r c) = g2Mat7Poly (f t) r c := by
  fin_cases r
  exacts [map_g2Mat7Poly_lo f t 0 c, map_g2Mat7Poly_lo f t 1 c, map_g2Mat7Poly_lo f t 2 c,
    map_g2Mat7Poly_hi f t 0 c, map_g2Mat7Poly_hi f t 1 c, map_g2Mat7Poly_hi f t 2 c,
    map_g2Mat7Poly_hi f t 3 c]

/-- `g2Braiding V V` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem g2Braiding_fund_laurent {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsLaurentMap v (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)) := by
  let L := laurentSubring v
  let tv : L := ⟨(v : F), mem_laurentSubring_v v⟩
  have htv : L.subtype tv = (v : F) := rfl
  have hz (n : ℤ) : (v : F) ^ n ∈ L := mem_laurentSubring_zpow v n
  have hp2 : (v : F) ^ 2 ∈ L := by simpa [zpow_natCast] using hz 2
  refine (g2Braiding_fund_hasBlockMats hv hv2).hasMatEntries hp2 ?_ ?_ ?_ ?_
  · intro r c
    change g2Mat2Poly (v : F) r c ∈ L
    rw [← htv, ← map_g2Mat2Poly L.subtype tv r c]
    exact (g2Mat2Poly tv r c).2
  · intro r c
    rw [g2Mat4AEntry_def]
    refine L.mul_mem (hz (-6)) ?_
    change g2Mat4APoly (v : F) r c ∈ L
    rw [← htv, ← map_g2Mat4APoly L.subtype tv r c]
    exact (g2Mat4APoly tv r c).2
  · intro r c
    change (v : F) ^ (-6 : ℤ) * g2Mat4BPoly (v : F) r c ∈ L
    refine L.mul_mem (hz (-6)) ?_
    rw [← htv, ← map_g2Mat4BPoly L.subtype tv r c]
    exact (g2Mat4BPoly tv r c).2
  · intro r c
    rw [g2Mat7Entry_def]
    refine L.mul_mem (hz (-12)) ?_
    change g2Mat7Poly (v : F) r c ∈ L
    rw [← htv, ← map_g2Mat7Poly L.subtype tv r c]
    exact (g2Mat7Poly tv r c).2

private lemma map_g2Mat2Entry {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hφ : φ ⟨(v : F), hv⟩ = (v' : F'))
    (r c : Fin 2) (hmem : g2Mat2Entry (v : F) r c ∈ R) :
    φ ⟨g2Mat2Entry (v : F) r c, hmem⟩ = g2Mat2Entry (v' : F') r c := by
  have hval : (⟨g2Mat2Entry (v : F) r c, hmem⟩ : R) = g2Mat2Poly ⟨(v : F), hv⟩ r c :=
    Subtype.ext (map_g2Mat2Poly R.subtype ⟨(v : F), hv⟩ r c).symm
  rw [hval, map_g2Mat2Poly φ, hφ]; rfl

private lemma map_g2Mat4AEntry {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvInv : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (r c : Fin 4) (hmem : g2Mat4AEntry (v : F) r c ∈ R) :
    φ ⟨g2Mat4AEntry (v : F) r c, hmem⟩ = g2Mat4AEntry (v' : F') r c := by
  let t6 : R := ⟨(v : F) ^ (-6 : ℤ),
    laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v (-6))⟩
  have hval : (⟨g2Mat4AEntry (v : F) r c, hmem⟩ : R) =
      t6 * g2Mat4APoly ⟨(v : F), hv⟩ r c := by
    refine Subtype.ext ?_
    change g2Mat4AEntry (v : F) r c =
      (v : F) ^ (-6 : ℤ) * R.subtype (g2Mat4APoly ⟨(v : F), hv⟩ r c)
    rw [g2Mat4AEntry_def, map_g2Mat4APoly]; rfl
  rw [hval, map_mul, map_zpow_of_map_v φ hv hvInv hφ (-6), map_g2Mat4APoly φ, hφ,
    g2Mat4AEntry_def]
  rfl

private lemma map_g2Mat4BEntry {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvInv : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (r c : Fin 4) (hmem : g2Mat4BEntry (v : F) r c ∈ R) :
    φ ⟨g2Mat4BEntry (v : F) r c, hmem⟩ = g2Mat4BEntry (v' : F') r c := by
  let t6 : R := ⟨(v : F) ^ (-6 : ℤ),
    laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v (-6))⟩
  have hval : (⟨g2Mat4BEntry (v : F) r c, hmem⟩ : R) =
      t6 * g2Mat4BPoly ⟨(v : F), hv⟩ r c := by
    refine Subtype.ext ?_
    change g2Mat4BEntry (v : F) r c =
      (v : F) ^ (-6 : ℤ) * R.subtype (g2Mat4BPoly ⟨(v : F), hv⟩ r c)
    rw [map_g2Mat4BPoly]; rfl
  rw [hval, map_mul, map_zpow_of_map_v φ hv hvInv hφ (-6), map_g2Mat4BPoly φ, hφ]; rfl

private lemma map_g2Mat7Entry {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvInv : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F')) (r c : Fin 7) (hmem : g2Mat7Entry (v : F) r c ∈ R) :
    φ ⟨g2Mat7Entry (v : F) r c, hmem⟩ = g2Mat7Entry (v' : F') r c := by
  let t12 : R := ⟨(v : F) ^ (-12 : ℤ),
    laurentSubring_le_of_mem hv hvInv (mem_laurentSubring_zpow v (-12))⟩
  have hval : (⟨g2Mat7Entry (v : F) r c, hmem⟩ : R) =
      t12 * g2Mat7Poly ⟨(v : F), hv⟩ r c := by
    refine Subtype.ext ?_
    change g2Mat7Entry (v : F) r c =
      (v : F) ^ (-12 : ℤ) * R.subtype (g2Mat7Poly ⟨(v : F), hv⟩ r c)
    rw [g2Mat7Entry_def, map_g2Mat7Poly]; rfl
  rw [hval, map_mul, map_zpow_of_map_v φ hv hvInv hφ (-12), map_g2Mat7Poly φ, hφ,
    g2Mat7Entry_def]
  rfl

/-- Specialization of `g2Braiding V V` along any ring hom `φ : R →+* F'` mapping `v ↦ v'`. -/
theorem mapMat_g2Braiding_fund {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    mapMat φ (g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2))
        ((g2Braiding_fund_laurent hv hv2).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
      g2Braiding (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2') := by
  let R1 : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  have hL1 : HasMatEntries R R1 :=
    (g2Braiding_fund_laurent hv hv2).of_le (laurentSubring_le_of_mem hvR hvInvR)
  let f1 : Module.End F' (Fin 7 × Fin 7 → F') := mapMat φ R1 hL1
  let f2 : Module.End F' (Fin 7 × Fin 7 → F') :=
    g2Braiding (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
  have hB : HasBlockMats R1 ((v : F) ^ 2) (g2Mat2Entry (v : F)) (g2Mat4AEntry (v : F))
      (g2Mat4BEntry (v : F)) (g2Mat7Entry (v : F)) := g2Braiding_fund_hasBlockMats hv hv2
  have hB' : HasBlockMats f2 ((v' : F') ^ 2) (g2Mat2Entry (v' : F')) (g2Mat4AEntry (v' : F'))
      (g2Mat4BEntry (v' : F')) (g2Mat7Entry (v' : F')) := g2Braiding_fund_hasBlockMats hv' hv2'
  have hdiff : HasBlockMats (f1 - f2)
      (0 : F') (fun _ _ ↦ (0 : F')) (fun _ _ ↦ (0 : F'))
      (fun _ _ ↦ (0 : F')) (fun _ _ ↦ (0 : F')) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hne
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.wt p q hne, sub_zero]
      have h0 : (⟨R1 (Pi.single p 1) q, hL1 p q⟩ : R) = 0 := Subtype.ext (hB.wt p q hne)
      rw [h0, map_zero]
    · intro k
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.b1 k, sub_eq_zero]
      have h1 : (⟨R1 (Pi.single (g2B1Idx k) 1) (g2B1Idx k), hL1 _ _⟩ : R) =
          ⟨(v : F), hvR⟩ ^ 2 := Subtype.ext (hB.b1 k)
      rw [h1, map_pow, hφ]
    · intro k r c
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.b2 k r c, sub_eq_zero]
      have hmem : g2Mat2Entry (v : F) r c ∈ R := by rw [← hB.b2 k r c]; exact hL1 _ _
      have heq : (⟨R1 (Pi.single (g2B2Idx k c) 1) (g2B2Idx k r), hL1 _ _⟩ : R) =
          ⟨g2Mat2Entry (v : F) r c, hmem⟩ := Subtype.ext (hB.b2 k r c)
      rw [heq]; exact map_g2Mat2Entry φ hvR hφ r c hmem
    · intro k r c
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.b4A k r c, sub_eq_zero]
      have hmem : g2Mat4AEntry (v : F) r c ∈ R := by rw [← hB.b4A k r c]; exact hL1 _ _
      have heq : (⟨R1 (Pi.single (g2B4AIdx k c) 1) (g2B4AIdx k r), hL1 _ _⟩ : R) =
          ⟨g2Mat4AEntry (v : F) r c, hmem⟩ := Subtype.ext (hB.b4A k r c)
      rw [heq]; exact map_g2Mat4AEntry φ hvR hvInvR hφ r c hmem
    · intro k r c
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.b4B k r c, sub_eq_zero]
      have hmem : g2Mat4BEntry (v : F) r c ∈ R := by rw [← hB.b4B k r c]; exact hL1 _ _
      have heq : (⟨R1 (Pi.single (g2B4BIdx k c) 1) (g2B4BIdx k r), hL1 _ _⟩ : R) =
          ⟨g2Mat4BEntry (v : F) r c, hmem⟩ := Subtype.ext (hB.b4B k r c)
      rw [heq]; exact map_g2Mat4BEntry φ hvR hvInvR hφ r c hmem
    · intro r c
      rw [LinearMap.sub_apply, Pi.sub_apply]; dsimp only [f1]
      rw [mapMat_single, hB'.b7 r c, sub_eq_zero]
      have hmem : g2Mat7Entry (v : F) r c ∈ R := by rw [← hB.b7 r c]; exact hL1 _ _
      have heq : (⟨R1 (Pi.single (g2B7Idx c) 1) (g2B7Idx r), hL1 _ _⟩ : R) =
          ⟨g2Mat7Entry (v : F) r c, hmem⟩ := Subtype.ext (hB.b7 r c)
      rw [heq]; exact map_g2Mat7Entry φ hvR hvInvR hφ r c hmem
  exact sub_eq_zero.mp (hdiff.eq_zero rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

/-! ### 4. Rank-1 / Rank-2 Factorizations, Minimal Polynomial, Inverse, and Adjoint Projector -/

private def u4A (t : F) (i : Fin 4) : F :=
  match i.1 with | 0 => 1 + t ^ 2 | 1 => -(t ^ 3) | 2 => t ^ 5 | _ => -(t ^ 5) - t ^ 7

private def r4A (t : F) (j : Fin 4) : F :=
  t ^ (-12 : ℤ) * match j.1 with
    | 0 => 1 - t ^ 2 | 1 => -t + t ^ 3 | 2 => t ^ 3 - t ^ 5 | _ => -(t ^ 5) + t ^ 7

private def u4B (t : F) (i : Fin 4) : F :=
  match i.1 with | 0 => 1 | 1 => -1 - t ^ 2 | 2 => t ^ 3 + t ^ 5 | _ => -(t ^ 6)

private def r4B (t : F) (j : Fin 4) : F :=
  t ^ (-12 : ℤ) * match j.1 with
    | 0 => 1 - t ^ 2 | 1 => -(t ^ 2) + t ^ 4 | 2 => t ^ 5 - t ^ 7 | _ => -(t ^ 6) + t ^ 8

private def u7One (t : F) (i : Fin 7) : F :=
  match i.1 with
  | 0 => t + t ^ 3 | 1 => 1 + t ^ 2 | 2 => -(t ^ 3) - t ^ 5 | 3 => -(t ^ 4) + t ^ 6
  | 4 => t ^ 3 + t ^ 5 | 5 => -(t ^ 6) - t ^ 8 | _ => -(t ^ 5) - t ^ 7

private def r7One (t : F) (j : Fin 7) : F :=
  match j.1 with
  | 0 => t ^ (-1 : ℤ) | 1 => t ^ (-2 : ℤ) | 2 => -t | 3 => -(t ^ (-2 : ℤ)) + t ^ 2
  | 4 => t | 5 => -(t ^ 4) | _ => -(t ^ 3)

private def u7Two (t : F) (i : Fin 7) : F :=
  match i.1 with
  | 0 => 1 + t ^ 2 | 1 => -t - t ^ 3 | 2 => t ^ 4 + t ^ 6 | 3 => -(t ^ 7)
  | 4 => t ^ 6 + t ^ 8 | 5 => -(t ^ 9) - t ^ 11 | _ => t ^ 10 + t ^ 12

/-- Self-duality evaluation coefficients on $V(\omega_1)$:
`[v⁻⁵, -v⁻⁴, v⁻¹, -(1 + v⁻²), v, -v⁴, v⁵]`. -/
def g2FundEvCoeff (v : Fˣ) (a : Fin 7) : F :=
  let t : F := (v : F)
  match a.1 with
  | 0 => t ^ (-5 : ℤ) | 1 => -(t ^ (-4 : ℤ)) | 2 => t ^ (-1 : ℤ)
  | 3 => -(1 + t ^ (-2 : ℤ)) | 4 => t | 5 => -(t ^ 4) | _ => t ^ 5

lemma g2FundEvCoeff_def (v : Fˣ) (a : Fin 7) :
    g2FundEvCoeff v a =
      match a.1 with
      | 0 => (v : F) ^ (-5 : ℤ) | 1 => -((v : F) ^ (-4 : ℤ)) | 2 => (v : F) ^ (-1 : ℤ)
      | 3 => -(1 + (v : F) ^ (-2 : ℤ)) | 4 => (v : F) | 5 => -((v : F) ^ 4)
      | _ => (v : F) ^ 5 := rfl

/-- Self-duality coevaluation coefficients on $V(\omega_1)$:
`[v⁻⁵, -v⁻⁴, v⁻¹, -(1 + v⁻²)⁻¹, v, -v⁴, v⁵]`. -/
def g2FundCoevCoeff (v : Fˣ) (a : Fin 7) : F :=
  let t : F := (v : F)
  match a.1 with
  | 0 => t ^ (-5 : ℤ) | 1 => -(t ^ (-4 : ℤ)) | 2 => t ^ (-1 : ℤ)
  | 3 => -((1 + t ^ (-2 : ℤ))⁻¹) | 4 => t | 5 => -(t ^ 4) | _ => t ^ 5

lemma g2FundCoevCoeff_def (v : Fˣ) (a : Fin 7) :
    g2FundCoevCoeff v a =
      match a.1 with
      | 0 => (v : F) ^ (-5 : ℤ) | 1 => -((v : F) ^ (-4 : ℤ)) | 2 => (v : F) ^ (-1 : ℤ)
      | 3 => -((1 + (v : F) ^ (-2 : ℤ))⁻¹) | 4 => (v : F) | 5 => -((v : F) ^ 4)
      | _ => (v : F) ^ 5 := rfl

private lemma mat2_quad (t : F) (r c : Fin 2) :
    matMul (fun i j ↦ g2Mat2Entry t i j - t ^ 2 * matId 2 i j)
      (fun i j ↦ g2Mat2Entry t i j + matId 2 i j) r c = 0 := by
  fin_cases r <;> fin_cases c <;>
    simp only [matMul, Fin.sum_univ_two, g2Mat2Entry, matId, Fin.ext_iff, Fin.val_zero,
      Fin.val_one] <;>
    norm_num <;> ring

private lemma mat4A_eig (v : Fˣ) (r : Fin 4) :
    ∑ m : Fin 4, g2Mat4AEntry (v : F) r m * u4A (v : F) m =
      -((v : F) ^ (-6 : ℤ)) * u4A (v : F) r := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;>
    simp only [Fin.sum_univ_four, g2Mat4AEntry_def, u4A,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    (field_simp; ring)

private lemma mat4A_rank1 (v : Fˣ) (r c : Fin 4) :
    matMul (fun i j ↦ g2Mat4AEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
      (fun i j ↦ g2Mat4AEntry (v : F) i j + matId 4 i j) r c =
      u4A (v : F) r * r4A (v : F) c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;> fin_cases c <;>
    simp only [matMul, Fin.sum_univ_four, g2Mat4AEntry_def, matId, u4A, r4A, Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    norm_num <;> field_simp <;> ring

private lemma mat4B_eig (v : Fˣ) (r : Fin 4) :
    ∑ m : Fin 4, g2Mat4BEntry (v : F) r m * u4B (v : F) m =
      -((v : F) ^ (-6 : ℤ)) * u4B (v : F) r := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;>
    simp only [Fin.sum_univ_four, g2Mat4BEntry, u4B,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    (field_simp; ring)

private lemma mat4B_rank1 (v : Fˣ) (r c : Fin 4) :
    matMul (fun i j ↦ g2Mat4BEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
      (fun i j ↦ g2Mat4BEntry (v : F) i j + matId 4 i j) r c =
      u4B (v : F) r * r4B (v : F) c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;> fin_cases c <;>
    simp only [matMul, Fin.sum_univ_four, g2Mat4BEntry, matId, u4B, r4B, Fin.ext_iff,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    norm_num <;> field_simp <;> ring

private lemma mat7_eig1 (v : Fˣ) (r : Fin 7) :
    ∑ m : Fin 7, g2Mat7Entry (v : F) r m * u7One (v : F) m =
      -((v : F) ^ (-6 : ℤ)) * u7One (v : F) r := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;>
    simp only [Fin.sum_univ_seven, g2Mat7Entry_def, u7One,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    (field_simp; ring)

private lemma mat7_eig2 (v : Fˣ) (r : Fin 7) :
    ∑ m : Fin 7, g2Mat7Entry (v : F) r m * u7Two (v : F) m =
      (v : F) ^ (-12 : ℤ) * u7Two (v : F) r := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases r <;>
    simp only [Fin.sum_univ_seven, g2Mat7Entry_def, u7Two,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    (field_simp; ring)

private lemma mat7_left_eig2 (v : Fˣ) (c : Fin 7) :
    ∑ m : Fin 7, g2FundEvCoeff v m * g2Mat7Entry (v : F) m c =
      (v : F) ^ (-12 : ℤ) * g2FundEvCoeff v c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;>
    simp only [Fin.sum_univ_seven, g2Mat7Entry_def, g2FundEvCoeff,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
    (field_simp; ring)

private def Mat7Rank2At (v : Fˣ) (r c : Fin 7) : Prop :=
  ((v : F) ^ 2 + 1) *
    matMul (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ 2 * matId 7 i j)
      (fun i j ↦ g2Mat7Entry (v : F) i j + matId 7 i j) r c =
    ((v : F) ^ (-10 : ℤ) - (v : F) ^ (-8 : ℤ)) * u7One (v : F) r * r7One (v : F) c +
    ((v : F) ^ (-19 : ℤ) - (v : F) ^ (-17 : ℤ) +
      (v : F) ^ (-15 : ℤ) - (v : F) ^ (-13 : ℤ)) * u7Two (v : F) r * g2FundEvCoeff v c

private lemma mat7_rank2_0 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 0 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_1 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 1 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_2 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 2 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_3 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 3 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_4 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 4 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_5 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 5 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2_6 (v : Fˣ) (c : Fin 7) : Mat7Rank2At v 6 c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  fin_cases c <;> simp only [Mat7Rank2At, matMul, Fin.sum_univ_seven, g2Mat7Entry_def, matId,
    u7One, r7One, u7Two, g2FundEvCoeff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zpow_neg, zpow_ofNat] <;> norm_num <;> field_simp <;> ring

private lemma mat7_rank2 (v : Fˣ) (r c : Fin 7) :
    ((v : F) ^ 2 + 1) *
      matMul (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ 2 * matId 7 i j)
        (fun i j ↦ g2Mat7Entry (v : F) i j + matId 7 i j) r c =
      ((v : F) ^ (-10 : ℤ) - (v : F) ^ (-8 : ℤ)) * u7One (v : F) r * r7One (v : F) c +
      ((v : F) ^ (-19 : ℤ) - (v : F) ^ (-17 : ℤ) +
        (v : F) ^ (-15 : ℤ) - (v : F) ^ (-13 : ℤ)) *
        u7Two (v : F) r * g2FundEvCoeff v c := by
  change Mat7Rank2At v r c
  fin_cases r
  exacts [mat7_rank2_0 v c, mat7_rank2_1 v c, mat7_rank2_2 v c,
    mat7_rank2_3 v c, mat7_rank2_4 v c, mat7_rank2_5 v c, mat7_rank2_6 v c]

/-- **Quartic minimal polynomial of `g2Braiding V V`**:
$(R - v^2)(R + 1)(R + v^{-6})(R - v^{-12}) = 0$ on $V(\omega_1) \otimes V(\omega_1)$. -/
theorem g2Braiding_fund_minpoly {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    let R : Module.End F (Fin 7 × Fin 7 → F) :=
      g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
    (R - (v : F) ^ (-12 : ℤ) • LinearMap.id) ∘ₗ
      (R + (v : F) ^ (-6 : ℤ) • LinearMap.id) ∘ₗ
      (R - (v : F) ^ 2 • LinearMap.id) ∘ₗ
      (R + LinearMap.id) = 0 := by
  intro R
  have hB := g2Braiding_fund_hasBlockMats hv hv2
  have hI := hasBlockMats_id (F := F)
  have hA := (hB.sub (hI.smul ((v : F) ^ 2))).comp (hB.add hI)
  have hC := (hB.add (hI.smul ((v : F) ^ (-6 : ℤ)))).comp hA
  have hQ := (hB.sub (hI.smul ((v : F) ^ (-12 : ℤ)))).comp hC
  refine hQ.eq_zero (by ring) ?_ ?_ ?_ ?_
  · intro r c
    have h0 : ∀ i j, matMul (fun i j ↦ g2Mat2Entry (v : F) i j - (v : F) ^ 2 * matId 2 i j)
        (fun i j ↦ g2Mat2Entry (v : F) i j + matId 2 i j) i j = 0 := mat2_quad (v : F)
    change ∑ m : Fin 2, _ * ∑ k : Fin 2, _ * matMul _ _ k c = 0
    simp [h0]
  · intro r c
    have hC0 : ∀ i j, matMul
        (fun a b ↦ g2Mat4AEntry (v : F) a b + (v : F) ^ (-6 : ℤ) * matId 4 a b)
        (matMul (fun a b ↦ g2Mat4AEntry (v : F) a b - (v : F) ^ 2 * matId 4 a b)
          (fun a b ↦ g2Mat4AEntry (v : F) a b + matId 4 a b)) i j = 0 := by
      intro i j
      change ∑ m : Fin 4, _ * matMul _ _ m j = 0
      simp_rw [mat4A_rank1]
      calc ∑ m : Fin 4,
            (g2Mat4AEntry (v : F) i m + (v : F) ^ (-6 : ℤ) * matId 4 i m) *
              (u4A (v : F) m * r4A (v : F) j)
          = ((∑ m : Fin 4, g2Mat4AEntry (v : F) i m * u4A (v : F) m) +
              (v : F) ^ (-6 : ℤ) * u4A (v : F) i) * r4A (v : F) j := by
            simp only [add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, matId,
              mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
        _ = 0 := by rw [mat4A_eig]; ring
    change ∑ m : Fin 4, _ * matMul _ _ m c = 0
    simp only [hC0, mul_zero, Finset.sum_const_zero]
  · intro r c
    have hC0 : ∀ i j, matMul
        (fun a b ↦ g2Mat4BEntry (v : F) a b + (v : F) ^ (-6 : ℤ) * matId 4 a b)
        (matMul (fun a b ↦ g2Mat4BEntry (v : F) a b - (v : F) ^ 2 * matId 4 a b)
          (fun a b ↦ g2Mat4BEntry (v : F) a b + matId 4 a b)) i j = 0 := by
      intro i j
      change ∑ m : Fin 4, _ * matMul _ _ m j = 0
      simp_rw [mat4B_rank1]
      calc ∑ m : Fin 4,
            (g2Mat4BEntry (v : F) i m + (v : F) ^ (-6 : ℤ) * matId 4 i m) *
              (u4B (v : F) m * r4B (v : F) j)
          = ((∑ m : Fin 4, g2Mat4BEntry (v : F) i m * u4B (v : F) m) +
              (v : F) ^ (-6 : ℤ) * u4B (v : F) i) * r4B (v : F) j := by
            simp only [add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, matId,
              mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
        _ = 0 := by rw [mat4B_eig]; ring
    change ∑ m : Fin 4, _ * matMul _ _ m c = 0
    simp only [hC0, mul_zero, Finset.sum_const_zero]
  · intro r c
    apply mul_left_cancel₀ hv2
    rw [mul_zero]
    let d1 := (v : F) ^ (-10 : ℤ) - (v : F) ^ (-8 : ℤ)
    let d2 := (v : F) ^ (-19 : ℤ) - (v : F) ^ (-17 : ℤ) +
      (v : F) ^ (-15 : ℤ) - (v : F) ^ (-13 : ℤ)
    have hC7 (i j : Fin 7) :
        ((v : F) ^ 2 + 1) *
          matMul (fun a b ↦ g2Mat7Entry (v : F) a b + (v : F) ^ (-6 : ℤ) * matId 7 a b)
            (matMul (fun a b ↦ g2Mat7Entry (v : F) a b - (v : F) ^ 2 * matId 7 a b)
              (fun a b ↦ g2Mat7Entry (v : F) a b + matId 7 a b)) i j =
        ((v : F) ^ (-12 : ℤ) + (v : F) ^ (-6 : ℤ)) * d2 *
          u7Two (v : F) i * g2FundEvCoeff v j := by
      rw [matMul, Finset.mul_sum]
      calc ∑ m : Fin 7,
            ((v : F) ^ 2 + 1) *
              ((g2Mat7Entry (v : F) i m + (v : F) ^ (-6 : ℤ) * matId 7 i m) *
                matMul (fun a b ↦ g2Mat7Entry (v : F) a b - (v : F) ^ 2 * matId 7 a b)
                  (fun a b ↦ g2Mat7Entry (v : F) a b + matId 7 a b) m j)
          = ∑ m : Fin 7,
              (g2Mat7Entry (v : F) i m + (v : F) ^ (-6 : ℤ) * matId 7 i m) *
                (d1 * u7One (v : F) m * r7One (v : F) j +
                  d2 * u7Two (v : F) m * g2FundEvCoeff v j) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mat7_rank2 v m j]; ring
        _ = d1 * ((∑ m : Fin 7, g2Mat7Entry (v : F) i m * u7One (v : F) m) +
              (v : F) ^ (-6 : ℤ) * u7One (v : F) i) * r7One (v : F) j +
            d2 * ((∑ m : Fin 7, g2Mat7Entry (v : F) i m * u7Two (v : F) m) +
              (v : F) ^ (-6 : ℤ) * u7Two (v : F) i) * g2FundEvCoeff v j := by
            simp only [mul_add, add_mul, Finset.sum_add_distrib, matId, mul_ite, mul_one, mul_zero,
              ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
              Finset.sum_mul]
            refine congrArg₂ (· + ·)
              (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by ring) (by ring))
              (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by ring) (by ring))
        _ = _ := by rw [mat7_eig1, mat7_eig2]; ring
    rw [matMul, Finset.mul_sum]
    calc ∑ m : Fin 7,
          ((v : F) ^ 2 + 1) *
            ((g2Mat7Entry (v : F) r m - (v : F) ^ (-12 : ℤ) * matId 7 r m) *
              matMul (fun a b ↦ g2Mat7Entry (v : F) a b + (v : F) ^ (-6 : ℤ) * matId 7 a b)
                (matMul (fun a b ↦ g2Mat7Entry (v : F) a b - (v : F) ^ 2 * matId 7 a b)
                  (fun a b ↦ g2Mat7Entry (v : F) a b + matId 7 a b)) m c)
        = ∑ m : Fin 7,
            (g2Mat7Entry (v : F) r m - (v : F) ^ (-12 : ℤ) * matId 7 r m) *
              (((v : F) ^ (-12 : ℤ) + (v : F) ^ (-6 : ℤ)) * d2 *
                u7Two (v : F) m * g2FundEvCoeff v c) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← hC7 m c]; ring
      _ = ((v : F) ^ (-12 : ℤ) + (v : F) ^ (-6 : ℤ)) * d2 *
            ((∑ m : Fin 7, g2Mat7Entry (v : F) r m * u7Two (v : F) m) -
              (v : F) ^ (-12 : ℤ) * u7Two (v : F) r) * g2FundEvCoeff v c := by
          simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, matId, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
            Finset.sum_mul]
          refine congrArg₂ (· - ·)
            (Finset.sum_congr rfl fun m _ ↦ by ring) (by ring)
      _ = 0 := by rw [mat7_eig2]; ring

/-- Closed-form polynomial expression for `g2BraidingInv V V` in terms of `R = g2Braiding V V`. -/
theorem g2BraidingInv_fund_eq_poly {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    let R : Module.End F (Fin 7 × Fin 7 → F) :=
      g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
    let r₁ : F := (v : F) ^ 2
    let r₂ : F := -1
    let r₃ : F := -((v : F) ^ (-6 : ℤ))
    let r₄ : F := (v : F) ^ (-12 : ℤ)
    let e₁ : F := r₁ + r₂ + r₃ + r₄
    let e₂ : F :=
      r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄
    let e₃ : F :=
      r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄
    (g2BraidingInv (g2FundMod v hv hv2) (g2FundMod v hv hv2) :
        Module.End F (Fin 7 × Fin 7 → F)) =
      (-((v : F) ^ 16)) • (R ^ 3 - e₁ • R ^ 2 + e₂ • R - e₃ • LinearMap.id) := by
  intro R r₁ r₂ r₃ r₄ e₁ e₂ e₃
  have hmin := g2Braiding_fund_minpoly hv hv2
  let P : Module.End F (Fin 7 × Fin 7 → F) :=
    (-((v : F) ^ 16)) • (R ^ 3 - e₁ • R ^ 2 + e₂ • R - e₃ • LinearMap.id)
  have hRP : R ∘ₗ P = LinearMap.id := by
    let p : Polynomial F :=
      (Polynomial.X - Polynomial.C r₄) * (Polynomial.X - Polynomial.C r₃) *
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    let q : Polynomial F :=
      Polynomial.C (-((v : F) ^ 16)) *
        (Polynomial.X ^ 3 - Polynomial.C e₁ * Polynomial.X ^ 2 +
          Polynomial.C e₂ * Polynomial.X - Polynomial.C e₃)
    have hconst : r₁ * r₂ * r₃ * r₄ = (v : F) ^ (-16 : ℤ) := by
      have hv0 : (v : F) ≠ 0 := v.ne_zero
      dsimp only [r₁, r₂, r₃, r₄]; simp only [zpow_neg, zpow_ofNat]; field_simp
    have hpoly : Polynomial.X * q - 1 = Polynomial.C (-((v : F) ^ 16)) * p := by
      have hv16 : (v : F) ^ 16 * (v : F) ^ (-16 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ v.ne_zero]; simp
      dsimp only [p, q, e₁, e₂, e₃]
      have hexp :
          Polynomial.C (-((v : F) ^ 16)) *
            ((Polynomial.X - Polynomial.C r₄) * (Polynomial.X - Polynomial.C r₃) *
              (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) =
          Polynomial.X *
            (Polynomial.C (-((v : F) ^ 16)) *
              (Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃ + r₄) * Polynomial.X ^ 2 +
                Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ +
                  r₂ * r₃ + r₂ * r₄ + r₃ * r₄) *
                  Polynomial.X -
                Polynomial.C (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ +
                  r₁ * r₃ * r₄ + r₂ * r₃ * r₄))) -
          Polynomial.C ((v : F) ^ 16 * (r₁ * r₂ * r₃ * r₄)) := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg]
        ring
      rw [hexp, hconst, hv16, map_one]
    have haeval_p : Polynomial.aeval R p = 0 := by
      dsimp only [p]
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Module.End.mul_eq_comp, Module.End.one_eq_id,
        LinearMap.comp_assoc]
      dsimp only [r₁, r₂, r₃, r₄]
      simp only [neg_smul, one_smul, sub_neg_eq_add]
      exact hmin
    have hRP0 := congrArg (Polynomial.aeval R) hpoly
    rw [map_mul, haeval_p, mul_zero, map_sub, map_mul, Polynomial.aeval_X, map_one] at hRP0
    have hq_eq : Polynomial.aeval R q = P := by
      dsimp only [q, P]
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    rw [hq_eq] at hRP0
    exact sub_eq_zero.mp hRP0
  let Rinv : Module.End F (Fin 7 × Fin 7 → F) :=
    g2BraidingInv (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  have hinv : Rinv ∘ₗ R = LinearMap.id := g2BraidingInv_comp _ _
  calc Rinv = Rinv ∘ₗ (R ∘ₗ P) := by rw [hRP, LinearMap.comp_id]
    _ = (Rinv ∘ₗ R) ∘ₗ P := by rw [LinearMap.comp_assoc]
    _ = P := by rw [hinv, LinearMap.id_comp]

/-- `g2BraidingInv V V` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem g2BraidingInv_fund_laurent {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsLaurentMap v (g2BraidingInv (g2FundMod v hv hv2) (g2FundMod v hv hv2)) := by
  rw [g2BraidingInv_fund_eq_poly hv hv2]
  have hR := g2Braiding_fund_laurent hv hv2
  have hI := hasMatEntries_id (α := Fin 7 × Fin 7) (laurentSubring v)
  have hz (n : ℤ) : (v : F) ^ n ∈ laurentSubring v := mem_laurentSubring_zpow v n
  have h1 : (v : F) ^ 2 ∈ laurentSubring v := by simpa [zpow_natCast] using hz 2
  have h2 : (-1 : F) ∈ laurentSubring v := (laurentSubring v).neg_mem (laurentSubring v).one_mem
  have h3 : -((v : F) ^ (-6 : ℤ)) ∈ laurentSubring v := (laurentSubring v).neg_mem (hz (-6))
  have h4 : (v : F) ^ (-12 : ℤ) ∈ laurentSubring v := hz (-12)
  have h16 : -((v : F) ^ 16) ∈ laurentSubring v :=
    (laurentSubring v).neg_mem (by simpa [zpow_natCast] using hz 16)
  have he1 : (v : F) ^ 2 + (-1 : F) + -((v : F) ^ (-6 : ℤ)) + (v : F) ^ (-12 : ℤ) ∈
      laurentSubring v :=
    (laurentSubring v).add_mem ((laurentSubring v).add_mem ((laurentSubring v).add_mem h1 h2) h3) h4
  have he2 : (v : F) ^ 2 * (-1 : F) + (v : F) ^ 2 * -((v : F) ^ (-6 : ℤ)) +
      (v : F) ^ 2 * (v : F) ^ (-12 : ℤ) + (-1 : F) * -((v : F) ^ (-6 : ℤ)) +
      (-1 : F) * (v : F) ^ (-12 : ℤ) + -((v : F) ^ (-6 : ℤ)) * (v : F) ^ (-12 : ℤ) ∈
      laurentSubring v := by
    refine (laurentSubring v).add_mem ((laurentSubring v).add_mem ((laurentSubring v).add_mem
      ((laurentSubring v).add_mem ((laurentSubring v).add_mem ?_ ?_) ?_) ?_) ?_) ?_
    all_goals exact (laurentSubring v).mul_mem ‹_› ‹_›
  have he3 : (v : F) ^ 2 * (-1 : F) * -((v : F) ^ (-6 : ℤ)) +
      (v : F) ^ 2 * (-1 : F) * (v : F) ^ (-12 : ℤ) +
      (v : F) ^ 2 * -((v : F) ^ (-6 : ℤ)) * (v : F) ^ (-12 : ℤ) +
      (-1 : F) * -((v : F) ^ (-6 : ℤ)) * (v : F) ^ (-12 : ℤ) ∈ laurentSubring v := by
    refine (laurentSubring v).add_mem ((laurentSubring v).add_mem ((laurentSubring v).add_mem
      ?_ ?_) ?_) ?_
    all_goals exact (laurentSubring v).mul_mem ((laurentSubring v).mul_mem ‹_› ‹_›) ‹_›
  exact ((((hR.pow 3).sub ((hR.pow 2).smul he1)).add (hR.smul he2)).sub (hI.smul he3)).smul h16

/-- Specialization of `g2BraidingInv V V` along any `φ : R →+* F'` mapping `v ↦ v'`. -/
theorem mapMat_g2BraidingInv_fund {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    mapMat φ (g2BraidingInv (g2FundMod v hv hv2) (g2FundMod v hv hv2))
        ((g2BraidingInv_fund_laurent hv hv2).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
      g2BraidingInv (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2') := by
  let R1 : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  let R1inv : Module.End F (Fin 7 × Fin 7 → F) :=
    g2BraidingInv (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  let R2 : Module.End F' (Fin 7 × Fin 7 → F') :=
    g2Braiding (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
  let R2inv : Module.End F' (Fin 7 × Fin 7 → F') :=
    g2BraidingInv (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
  have hL1 : HasMatEntries R R1 :=
    (g2Braiding_fund_laurent hv hv2).of_le (laurentSubring_le_of_mem hvR hvInvR)
  have hL1inv : HasMatEntries R R1inv :=
    (g2BraidingInv_fund_laurent hv hv2).of_le (laurentSubring_le_of_mem hvR hvInvR)
  have hcomp : mapMat φ R1 hL1 ∘ₗ mapMat φ R1inv hL1inv = LinearMap.id := by
    rw [← mapMat_comp]
    refine mapMat_eq_of_entries φ _ _ LinearMap.id fun a b ↦ ?_
    have hid : (R1 ∘ₗ R1inv) (Pi.single a 1) b =
        (LinearMap.id (R := F) (M := Fin 7 × Fin 7 → F)) (Pi.single a 1) b := by
      rw [show R1 ∘ₗ R1inv = LinearMap.id from g2Braiding_comp_inv _ _]
    simp only [LinearMap.id_apply, Pi.single_apply] at hid ⊢
    have hmem : (R1 ∘ₗ R1inv) (Pi.single a 1) b ∈ R := (hL1.comp hL1inv) a b
    split_ifs with h
    · have h1 : (⟨(R1 ∘ₗ R1inv) (Pi.single a 1) b, hmem⟩ : R) = 1 :=
        Subtype.ext (by simpa [h] using hid)
      rw [h1, map_one]
    · have h0 : (⟨(R1 ∘ₗ R1inv) (Pi.single a 1) b, hmem⟩ : R) = 0 :=
        Subtype.ext (by simpa [h] using hid)
      rw [h0, map_zero]
  have hmapR : mapMat φ R1 hL1 = R2 :=
    mapMat_g2Braiding_fund φ hv hv2 hv' hv2' hvR hvInvR hφ
  rw [hmapR] at hcomp
  have hinv2 : R2inv ∘ₗ R2 = LinearMap.id := g2BraidingInv_comp _ _
  calc mapMat φ R1inv hL1inv
      = (R2inv ∘ₗ R2) ∘ₗ mapMat φ R1inv hL1inv := by rw [hinv2, LinearMap.id_comp]
    _ = R2inv ∘ₗ (R2 ∘ₗ mapMat φ R1inv hL1inv) := by rw [LinearMap.comp_assoc]
    _ = R2inv := by rw [hcomp, LinearMap.comp_id]

/-- Denominator `(-1 - v^2)(-1 + v^{-6})(-1 - v^{-12})` of the Lagrange adjoint projector. -/
def g2AdjProjDenom (v : Fˣ) : F :=
  (-1 - (v : F) ^ 2) * (-1 + (v : F) ^ (-6 : ℤ)) * (-1 - (v : F) ^ (-12 : ℤ))

lemma g2AdjProjDenom_ne_zero {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (hv12 : (v : F) ^ 12 + 1 ≠ 0) :
    g2AdjProjDenom v ≠ 0 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  unfold g2AdjProjDenom
  have h1 : -1 - (v : F) ^ 2 ≠ 0 := fun h ↦ hv2 (by linear_combination -h)
  have h2 : -1 + (v : F) ^ (-6 : ℤ) ≠ 0 := by
    intro h
    have hd1 : (v : F) ^ 3 - ((v : F) ^ 3)⁻¹ ≠ 0 := by
      have h' : (v : F) ^ (3 : ℤ) - (v : F) ^ (-3 : ℤ) ≠ 0 := hv.denom_ne_zero 1
      simpa [zpow_neg, zpow_ofNat] using h'
    apply hd1; field_simp
    have h6 : (v : F) ^ 6 = 1 := by
      have h' : (v : F) ^ (-6 : ℤ) = 1 := by linear_combination h
      simp only [zpow_neg, zpow_ofNat] at h'
      have := congrArg ((v : F) ^ 6 * ·) h'
      rwa [mul_inv_cancel₀ (pow_ne_zero 6 hv0), mul_one, eq_comm] at this
    linear_combination h6
  have h3 : -1 - (v : F) ^ (-12 : ℤ) ≠ 0 := by
    intro h; apply hv12
    have h' : (v : F) ^ (-12 : ℤ) = -1 := by linear_combination -h
    simp only [zpow_neg, zpow_ofNat] at h'
    have := congrArg ((v : F) ^ 12 * ·) h'
    rw [mul_inv_cancel₀ (pow_ne_zero 12 hv0)] at this
    linear_combination this
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- The Lagrange idempotent projecting $V(\omega_1) \otimes V(\omega_1)$ onto the $14$-dimensional
adjoint summand $V(\omega_2)$ (eigenspace `-1` of `g2Braiding V V`). -/
noncomputable def g2AdjProj {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    Module.End F (Fin 7 × Fin 7 → F) :=
  let R : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  (g2AdjProjDenom v)⁻¹ •
    ((R - (v : F) ^ 2 • LinearMap.id) ∘ₗ
      (R + (v : F) ^ (-6 : ℤ) • LinearMap.id) ∘ₗ
      (R - (v : F) ^ (-12 : ℤ) • LinearMap.id))

/-- `g2AdjProj` as a $U_v(\mathfrak{g}_2)$-module endomorphism of $V \otimes V$. -/
noncomputable def g2AdjProjHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
      ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) :=
  let Rh := g2BraidingHom hv (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  let Ih := G2ModHom.id ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))
  g2ModHomSmul (g2AdjProjDenom v)⁻¹
    ((g2ModHomSub Rh (g2ModHomSmul ((v : F) ^ 2) Ih)).comp
      ((g2ModHomAdd Rh (g2ModHomSmul ((v : F) ^ (-6 : ℤ)) Ih)).comp
        (g2ModHomSub Rh (g2ModHomSmul ((v : F) ^ (-12 : ℤ)) Ih))))

@[simp] lemma g2AdjProjHom_toFun {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    (g2AdjProjHom hv hv2).toFun = g2AdjProj hv hv2 := rfl

/-- `g2AdjProj` is an idempotent whenever `v^{12} + 1 ≠ 0`. -/
theorem g2AdjProj_idem {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hv12 : (v : F) ^ 12 + 1 ≠ 0) :
    g2AdjProj hv hv2 ∘ₗ g2AdjProj hv hv2 = g2AdjProj hv hv2 := by
  let R : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  let r₁ : F := (v : F) ^ 2
  let r₃ : F := -((v : F) ^ (-6 : ℤ))
  let r₄ : F := (v : F) ^ (-12 : ℤ)
  let d : F := g2AdjProjDenom v
  have hd : d ≠ 0 := g2AdjProjDenom_ne_zero hv hv2 hv12
  let pAdj : Polynomial F :=
    (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₃) *
      (Polynomial.X - Polynomial.C r₄)
  let pMin : Polynomial F := pAdj * (Polynomial.X + 1)
  have hdiv : pAdj * pAdj - Polynomial.C d * pAdj =
      pMin * (Polynomial.X ^ 2 - Polynomial.C (r₁ + r₃ + r₄ + 1) * Polynomial.X +
        Polynomial.C (r₁ * r₃ + r₁ * r₄ + r₃ * r₄ + r₁ + r₃ + r₄ + 1)) := by
    dsimp only [pMin, pAdj, d, g2AdjProjDenom, r₁, r₃, r₄]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg, map_one]
    ring
  have hpMin0 : Polynomial.aeval R pMin = 0 := by
    have hreorder : pMin =
        (Polynomial.X - Polynomial.C r₄) * (Polynomial.X - Polynomial.C r₃) *
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X + 1) := by
      dsimp only [pMin, pAdj]; ring
    rw [hreorder]
    simp only [map_mul, map_sub, map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_eq_comp, Module.End.one_eq_id,
      LinearMap.comp_assoc]
    dsimp only [r₁, r₃, r₄]
    simp only [neg_smul, sub_neg_eq_add]
    exact g2Braiding_fund_minpoly hv hv2
  have hsq : Polynomial.aeval R pAdj * Polynomial.aeval R pAdj = d • Polynomial.aeval R pAdj := by
    have h0 := congrArg (Polynomial.aeval R) hdiv
    rw [map_sub, map_mul (f := Polynomial.aeval R) pAdj pAdj,
      map_mul (f := Polynomial.aeval R) (Polynomial.C d) pAdj,
      map_mul (f := Polynomial.aeval R) pMin, hpMin0, zero_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h0
    exact sub_eq_zero.mp h0
  have hP : g2AdjProj hv hv2 = d⁻¹ • Polynomial.aeval R pAdj := by
    change d⁻¹ • ((R - (v : F) ^ 2 • LinearMap.id) ∘ₗ
      (R + (v : F) ^ (-6 : ℤ) • LinearMap.id) ∘ₗ
      (R - (v : F) ^ (-12 : ℤ) • LinearMap.id)) = _
    dsimp only [pAdj, r₁, r₃, r₄]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_eq_comp, Module.End.one_eq_id,
      LinearMap.comp_assoc, neg_smul, sub_neg_eq_add]
  rw [hP, LinearMap.smul_comp, LinearMap.comp_smul, ← Module.End.mul_eq_comp, hsq,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]

private lemma matMul_shift3 {n : ℕ} (M : Fin n → Fin n → F) (u s t : F) (r c : Fin n) :
    matMul (fun i j ↦ M i j + u * matId n i j)
      (matMul (fun i j ↦ M i j + s * matId n i j) (fun i j ↦ M i j + t * matId n i j)) r c =
      matMul M (matMul M M) r c + (u + s + t) * matMul M M r c +
      (u * s + u * t + s * t) * M r c + u * s * t * matId n r c := by
  have h2 (i j : Fin n) :
      matMul (fun p q ↦ M p q + s * matId n p q) (fun p q ↦ M p q + t * matId n p q) i j =
        matMul M M i j + (s + t) * M i j + s * t * matId n i j := by
    simp only [matMul, add_mul, mul_add, Finset.sum_add_distrib, matId, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    split_ifs <;> ring
  have hsum (k : F) : ∑ m : Fin n, M r m * (k * M m c) = k * matMul M M r c := by
    simp only [matMul, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum2 : ∑ m : Fin n, M r m * (s * t * matId n m c) = s * t * M r c := by
    simp only [matId, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  conv_lhs => rw [matMul]; simp only [h2]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, hsum, hsum2]
  rw [show (∑ m : Fin n, M r m * matMul M M m c) = matMul M (matMul M M) r c from rfl]
  simp only [matId, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private lemma matTrace_adj_num {n : ℕ} (M : Fin n → Fin n → F) (a b c : F) :
    matTrace (matMul (fun i j ↦ M i j - a * matId n i j)
      (matMul (fun i j ↦ M i j + b * matId n i j) (fun i j ↦ M i j - c * matId n i j))) =
    matTrace (matMul (fun i j ↦ M i j + (b - c - 1) * matId n i j)
      (matMul (fun i j ↦ M i j - a * matId n i j) (fun i j ↦ M i j + matId n i j))) +
    (1 - b) * (1 + c) * (matTrace M - (n : F) * a) := by
  have hpt (r : Fin n) :
      matMul (fun i j ↦ M i j - a * matId n i j)
        (matMul (fun i j ↦ M i j + b * matId n i j) (fun i j ↦ M i j - c * matId n i j)) r r =
      matMul (fun i j ↦ M i j + (b - c - 1) * matId n i j)
        (matMul (fun i j ↦ M i j - a * matId n i j) (fun i j ↦ M i j + matId n i j)) r r +
      (1 - b) * (1 + c) * (M r r - a) := by
    have hL := matMul_shift3 M (-a) b (-c) r r
    have hR := matMul_shift3 M (b - c - 1) (-a) 1 r r
    simp only [neg_mul, ← sub_eq_add_neg, one_mul] at hL hR
    rw [hL, hR]; simp only [matId, ↓reduceIte]; ring
  simp only [matTrace, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma matTrace_shift_rank1 {n : ℕ} (M : Fin n → Fin n → F)
    (u w : Fin n → F) (s μ : F)
    (heig : ∀ r, ∑ m : Fin n, M r m * u m = μ * u r) :
    matTrace (matMul (fun i j ↦ M i j + s * matId n i j) (fun i j ↦ u i * w j)) =
      (μ + s) * ∑ r : Fin n, u r * w r := by
  have hrow (r : Fin n) :
      matMul (fun i j ↦ M i j + s * matId n i j) (fun i j ↦ u i * w j) r r =
        (μ + s) * (u r * w r) := by
    simp only [matMul, add_mul, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, heig,
      matId, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simp only [matTrace, hrow, Finset.mul_sum]

/-- Exact block traces `(0, 1, 1, 1, 2)` of `g2AdjProj` on the 5 block types. -/
theorem g2AdjProj_hasBlockMats_traces {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (hv12 : (v : F) ^ 12 + 1 ≠ 0) :
    ∃ (M2 : Fin 2 → Fin 2 → F) (M4A M4B : Fin 4 → Fin 4 → F) (M7 : Fin 7 → Fin 7 → F),
      HasBlockMats (g2AdjProj hv hv2) 0 M2 M4A M4B M7 ∧
      matTrace M2 = 1 ∧ matTrace M4A = 1 ∧ matTrace M4B = 1 ∧ matTrace M7 = 2 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hd : g2AdjProjDenom v ≠ 0 := g2AdjProjDenom_ne_zero hv hv2 hv12
  have hB := g2Braiding_fund_hasBlockMats hv hv2
  have hI := hasBlockMats_id (F := F)
  have hP := ((hB.sub (hI.smul ((v : F) ^ 2))).comp
    ((hB.add (hI.smul ((v : F) ^ (-6 : ℤ)))).comp
      (hB.sub (hI.smul ((v : F) ^ (-12 : ℤ)))))).smul (g2AdjProjDenom v)⁻¹
  let polyMat {n : ℕ} (M : Fin n → Fin n → F) : Fin n → Fin n → F :=
    fun r c ↦ (g2AdjProjDenom v)⁻¹ *
      matMul (fun i j ↦ M i j - (v : F) ^ 2 * matId n i j)
        (matMul (fun i j ↦ M i j + (v : F) ^ (-6 : ℤ) * matId n i j)
          (fun i j ↦ M i j - (v : F) ^ (-12 : ℤ) * matId n i j)) r c
  refine ⟨polyMat (g2Mat2Entry (v : F)), polyMat (g2Mat4AEntry (v : F)),
    polyMat (g2Mat4BEntry (v : F)), polyMat (g2Mat7Entry (v : F)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [g2AdjProj, polyMat, mul_one, sub_self, zero_mul, mul_zero] using hP
  · rw [show matTrace (polyMat (g2Mat2Entry (v : F))) =
        (g2AdjProjDenom v)⁻¹ * matTrace
          (matMul (fun i j ↦ g2Mat2Entry (v : F) i j - (v : F) ^ 2 * matId 2 i j)
            (matMul (fun i j ↦ g2Mat2Entry (v : F) i j + (v : F) ^ (-6 : ℤ) * matId 2 i j)
              (fun i j ↦ g2Mat2Entry (v : F) i j - (v : F) ^ (-12 : ℤ) * matId 2 i j)))
      from by simp only [polyMat, matTrace, Finset.mul_sum]]
    rw [inv_mul_eq_one₀ hd, matTrace_adj_num]
    have h0 : matTrace (matMul
        (fun i j ↦ g2Mat2Entry (v : F) i j +
          ((v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1) * matId 2 i j)
        (matMul (fun i j ↦ g2Mat2Entry (v : F) i j - (v : F) ^ 2 * matId 2 i j)
          (fun i j ↦ g2Mat2Entry (v : F) i j + matId 2 i j))) = 0 := by
      simp only [matTrace]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [matMul]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [mat2_quad, mul_zero]
    rw [h0, zero_add]
    simp only [matTrace, Fin.sum_univ_two, g2Mat2Entry, g2AdjProjDenom, Nat.cast_ofNat,
      Fin.val_zero, Fin.val_one]
    ring
  · rw [show matTrace (polyMat (g2Mat4AEntry (v : F))) =
        (g2AdjProjDenom v)⁻¹ * matTrace
          (matMul (fun i j ↦ g2Mat4AEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
            (matMul (fun i j ↦ g2Mat4AEntry (v : F) i j + (v : F) ^ (-6 : ℤ) * matId 4 i j)
              (fun i j ↦ g2Mat4AEntry (v : F) i j - (v : F) ^ (-12 : ℤ) * matId 4 i j)))
      from by simp only [polyMat, matTrace, Finset.mul_sum]]
    rw [inv_mul_eq_one₀ hd, matTrace_adj_num]
    have hrk : matTrace (matMul
        (fun i j ↦ g2Mat4AEntry (v : F) i j +
          ((v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1) * matId 4 i j)
        (matMul (fun i j ↦ g2Mat4AEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
          (fun i j ↦ g2Mat4AEntry (v : F) i j + matId 4 i j))) =
        (-((v : F) ^ (-6 : ℤ)) + ((v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1)) *
          ∑ r : Fin 4, u4A (v : F) r * r4A (v : F) r := by
      have hcongr : matMul (fun i j ↦ g2Mat4AEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
          (fun i j ↦ g2Mat4AEntry (v : F) i j + matId 4 i j) =
          fun i j ↦ u4A (v : F) i * r4A (v : F) j := by
        funext i j; exact mat4A_rank1 v i j
      rw [hcongr]; exact matTrace_shift_rank1 _ _ _ _ _ (mat4A_eig v)
    rw [hrk]
    simp only [matTrace, Fin.sum_univ_four, g2Mat4AEntry_def, u4A, r4A, g2AdjProjDenom,
      Nat.cast_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat]
    field_simp; ring
  · rw [show matTrace (polyMat (g2Mat4BEntry (v : F))) =
        (g2AdjProjDenom v)⁻¹ * matTrace
          (matMul (fun i j ↦ g2Mat4BEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
            (matMul (fun i j ↦ g2Mat4BEntry (v : F) i j + (v : F) ^ (-6 : ℤ) * matId 4 i j)
              (fun i j ↦ g2Mat4BEntry (v : F) i j - (v : F) ^ (-12 : ℤ) * matId 4 i j)))
      from by simp only [polyMat, matTrace, Finset.mul_sum]]
    rw [inv_mul_eq_one₀ hd, matTrace_adj_num]
    have hrk : matTrace (matMul
        (fun i j ↦ g2Mat4BEntry (v : F) i j +
          ((v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1) * matId 4 i j)
        (matMul (fun i j ↦ g2Mat4BEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
          (fun i j ↦ g2Mat4BEntry (v : F) i j + matId 4 i j))) =
        (-((v : F) ^ (-6 : ℤ)) + ((v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1)) *
          ∑ r : Fin 4, u4B (v : F) r * r4B (v : F) r := by
      have hcongr : matMul (fun i j ↦ g2Mat4BEntry (v : F) i j - (v : F) ^ 2 * matId 4 i j)
          (fun i j ↦ g2Mat4BEntry (v : F) i j + matId 4 i j) =
          fun i j ↦ u4B (v : F) i * r4B (v : F) j := by
        funext i j; exact mat4B_rank1 v i j
      rw [hcongr]; exact matTrace_shift_rank1 _ _ _ _ _ (mat4B_eig v)
    rw [hrk]
    simp only [matTrace, Fin.sum_univ_four, g2Mat4BEntry, u4B, r4B, g2AdjProjDenom,
      Nat.cast_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat]
    field_simp; ring
  · rw [show matTrace (polyMat (g2Mat7Entry (v : F))) =
        (g2AdjProjDenom v)⁻¹ * matTrace
          (matMul (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ 2 * matId 7 i j)
            (matMul (fun i j ↦ g2Mat7Entry (v : F) i j + (v : F) ^ (-6 : ℤ) * matId 7 i j)
              (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ (-12 : ℤ) * matId 7 i j)))
      from by simp only [polyMat, matTrace, Finset.mul_sum]]
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    apply mul_left_cancel₀ hv2
    rw [matTrace_adj_num, mul_add]
    let d1 := (v : F) ^ (-10 : ℤ) - (v : F) ^ (-8 : ℤ)
    let d2 := (v : F) ^ (-19 : ℤ) - (v : F) ^ (-17 : ℤ) +
      (v : F) ^ (-15 : ℤ) - (v : F) ^ (-13 : ℤ)
    let s : F := (v : F) ^ (-6 : ℤ) - (v : F) ^ (-12 : ℤ) - 1
    have h7rk : ((v : F) ^ 2 + 1) *
        matTrace (matMul (fun i j ↦ g2Mat7Entry (v : F) i j + s * matId 7 i j)
          (matMul (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ 2 * matId 7 i j)
            (fun i j ↦ g2Mat7Entry (v : F) i j + matId 7 i j))) =
        d1 * (-((v : F) ^ (-6 : ℤ)) + s) * (∑ r : Fin 7, u7One (v : F) r * r7One (v : F) r) +
        d2 * ((v : F) ^ (-12 : ℤ) + s) *
          (∑ r : Fin 7, u7Two (v : F) r * g2FundEvCoeff v r) := by
      have h1 := matTrace_shift_rank1 (g2Mat7Entry (v : F)) (u7One (v : F)) (r7One (v : F)) s
        (-((v : F) ^ (-6 : ℤ))) (mat7_eig1 v)
      have h2 := matTrace_shift_rank1 (g2Mat7Entry (v : F)) (u7Two (v : F)) (g2FundEvCoeff v) s
        ((v : F) ^ (-12 : ℤ)) (mat7_eig2 v)
      calc ((v : F) ^ 2 + 1) *
            matTrace (matMul (fun i j ↦ g2Mat7Entry (v : F) i j + s * matId 7 i j)
              (matMul (fun i j ↦ g2Mat7Entry (v : F) i j - (v : F) ^ 2 * matId 7 i j)
                (fun i j ↦ g2Mat7Entry (v : F) i j + matId 7 i j)))
          = d1 * matTrace (matMul (fun i j ↦ g2Mat7Entry (v : F) i j + s * matId 7 i j)
              (fun i j ↦ u7One (v : F) i * r7One (v : F) j)) +
            d2 * matTrace (matMul (fun i j ↦ g2Mat7Entry (v : F) i j + s * matId 7 i j)
              (fun i j ↦ u7Two (v : F) i * g2FundEvCoeff v j)) := by
            rw [matTrace, matTrace, matTrace, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [matMul, matMul, matMul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hrk := mat7_rank2 v m r
            dsimp only [d1, d2]; linear_combination
              (g2Mat7Entry (v : F) r m + s * matId 7 r m) * hrk
        _ = _ := by rw [h1, h2]; ring
    rw [h7rk]
    simp only [d1, d2, s, matTrace, Fin.sum_univ_seven, g2Mat7Entry_def, u7One, r7One, u7Two,
      g2FundEvCoeff, g2AdjProjDenom, Nat.cast_ofNat,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat]
    field_simp; ring

/-- `g2AdjProj` has all matrix entries in any subring `R` containing `v`, `v⁻¹`, and
`(g2AdjProjDenom v)⁻¹`. -/
theorem g2AdjProj_hasMatEntries {R : Subring F} {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R) :
    HasMatEntries R (g2AdjProj hv hv2) := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hR := (g2Braiding_fund_laurent hv hv2).of_le hle
  have hI := hasMatEntries_id (α := Fin 7 × Fin 7) R
  have hz (n : ℤ) : (v : F) ^ n ∈ R := hle (mem_laurentSubring_zpow v n)
  have h2 : (v : F) ^ 2 ∈ R := by simpa [zpow_natCast] using hz 2
  exact ((hR.sub (hI.smul h2)).comp
    ((hR.add (hI.smul (hz (-6)))).comp (hR.sub (hI.smul (hz (-12)))))).smul hdInvR

/-- Base-change specialization of `g2AdjProj` along any ring homomorphism `φ : R →+* F'`
mapping `v ↦ v'`. -/
theorem mapMat_g2AdjProj {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hv12' : (v' : F') ^ 12 + 1 ≠ 0) (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hdInvR : (g2AdjProjDenom v)⁻¹ ∈ R) (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    mapMat φ (g2AdjProj hv hv2) (g2AdjProj_hasMatEntries hv hv2 hvR hvInvR hdInvR) =
      g2AdjProj hv' hv2' := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hz (n : ℤ) : (v : F) ^ n ∈ R := hle (mem_laurentSubring_zpow v n)
  have h2 : (v : F) ^ 2 ∈ R := by simpa [zpow_natCast] using hz 2
  have hdR : g2AdjProjDenom v ∈ R :=
    R.mul_mem (R.mul_mem (R.sub_mem (R.neg_mem R.one_mem) h2)
      (R.add_mem (R.neg_mem R.one_mem) (hz (-6))))
      (R.sub_mem (R.neg_mem R.one_mem) (hz (-12)))
  have hφd : φ ⟨g2AdjProjDenom v, hdR⟩ = g2AdjProjDenom v' := by
    let t2 : R := ⟨(v : F) ^ 2, h2⟩
    let t6 : R := ⟨(v : F) ^ (-6 : ℤ), hz (-6)⟩
    let t12 : R := ⟨(v : F) ^ (-12 : ℤ), hz (-12)⟩
    have hval : (⟨g2AdjProjDenom v, hdR⟩ : R) = (-1 - t2) * (-1 + t6) * (-1 - t12) :=
      Subtype.ext rfl
    have ht2 : φ t2 = (v' : F') ^ 2 := by
      have : t2 = ⟨(v : F), hvR⟩ ^ 2 := Subtype.ext rfl
      rw [this, map_pow, hφ]
    have ht6 : φ t6 = (v' : F') ^ (-6 : ℤ) := map_zpow_of_map_v φ hvR hvInvR hφ (-6)
    have ht12 : φ t12 = (v' : F') ^ (-12 : ℤ) := map_zpow_of_map_v φ hvR hvInvR hφ (-12)
    rw [hval, map_mul, map_mul, map_sub, map_add, map_sub, map_neg, map_one, ht2, ht6, ht12]
    rfl
  have hφdInv : φ ⟨(g2AdjProjDenom v)⁻¹, hdInvR⟩ = (g2AdjProjDenom v')⁻¹ := by
    have hdne : g2AdjProjDenom v ≠ 0 := by
      intro h0
      have h1 : φ ⟨g2AdjProjDenom v, hdR⟩ = 0 := by
        have : (⟨g2AdjProjDenom v, hdR⟩ : R) = 0 := Subtype.ext h0
        rw [this, map_zero]
      rw [hφd] at h1
      exact g2AdjProjDenom_ne_zero hv' hv2' hv12' h1
    have hmul : φ ⟨g2AdjProjDenom v, hdR⟩ * φ ⟨(g2AdjProjDenom v)⁻¹, hdInvR⟩ = 1 := by
      have h1 : (⟨g2AdjProjDenom v, hdR⟩ : R) * ⟨(g2AdjProjDenom v)⁻¹, hdInvR⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hdne)
      rw [← map_mul, h1, map_one]
    rw [hφd] at hmul; exact eq_inv_of_mul_eq_one_right hmul
  have hφ2 : φ ⟨(v : F) ^ 2, h2⟩ = (v' : F') ^ 2 := by
    have : (⟨(v : F) ^ 2, h2⟩ : R) = ⟨(v : F), hvR⟩ ^ 2 := Subtype.ext rfl
    rw [this, map_pow, hφ]
  have hφ6 := map_zpow_of_map_v φ hvR hvInvR hφ (-6)
  have hφ12 := map_zpow_of_map_v φ hvR hvInvR hφ (-12)
  let R1 : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  let R2 : Module.End F' (Fin 7 × Fin 7 → F') :=
    g2Braiding (g2FundMod v' hv' hv2') (g2FundMod v' hv' hv2')
  have hL1 : HasMatEntries R R1 := (g2Braiding_fund_laurent hv hv2).of_le hle
  have hI : HasMatEntries R (LinearMap.id (R := F) (M := Fin 7 × Fin 7 → F)) :=
    hasMatEntries_id R
  have h1 : HasMatEntries R (R1 - (v : F) ^ 2 • LinearMap.id) := hL1.sub (hI.smul h2)
  have h3 : HasMatEntries R (R1 + (v : F) ^ (-6 : ℤ) • LinearMap.id) :=
    hL1.add (hI.smul (hz (-6)))
  have h4 : HasMatEntries R (R1 - (v : F) ^ (-12 : ℤ) • LinearMap.id) :=
    hL1.sub (hI.smul (hz (-12)))
  have hmapR : mapMat φ R1 hL1 = R2 :=
    mapMat_g2Braiding_fund φ hv hv2 hv' hv2' hvR hvInvR hφ
  change mapMat φ ((g2AdjProjDenom v)⁻¹ •
      ((R1 - (v : F) ^ 2 • LinearMap.id) ∘ₗ
        (R1 + (v : F) ^ (-6 : ℤ) • LinearMap.id) ∘ₗ
        (R1 - (v : F) ^ (-12 : ℤ) • LinearMap.id)))
      ((h1.comp (h3.comp h4)).smul hdInvR) =
    (g2AdjProjDenom v')⁻¹ •
      ((R2 - (v' : F') ^ 2 • LinearMap.id) ∘ₗ
        (R2 + (v' : F') ^ (-6 : ℤ) • LinearMap.id) ∘ₗ
        (R2 - (v' : F') ^ (-12 : ℤ) • LinearMap.id))
  rw [mapMat_smul φ hdInvR (h1.comp (h3.comp h4)), mapMat_comp φ h1 (h3.comp h4),
    mapMat_comp φ h3 h4, mapMat_sub φ hL1 (hI.smul h2), mapMat_add φ hL1 (hI.smul (hz (-6))),
    mapMat_sub φ hL1 (hI.smul (hz (-12))), mapMat_smul φ h2 hI, mapMat_smul φ (hz (-6)) hI,
    mapMat_smul φ (hz (-12)) hI, mapMat_id, hφdInv, hφ2, hφ6, hφ12, hmapR]

end BlockAlgebra

end FundBraiding

end G2Quantum

end CategoryTheory
