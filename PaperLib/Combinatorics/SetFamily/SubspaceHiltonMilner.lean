module

public import PaperLib.Combinatorics.SetFamily.SubspaceExtremal

import PaperLib.Combinatorics.SetFamily.GrassmannExtremal
import PaperLib.Combinatorics.SetFamily.ProjectiveFiveHyperplane
import PaperLib.Combinatorics.SetFamily.ProjectiveFivePencil
import PaperLib.Combinatorics.SetFamily.HiltonMilnerBound
import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic
import Mathlib.FieldTheory.Finiteness

/-!
# Hilton–Milner and Even-Dimensional Subspace Stability Theorems

This module proves unconditionally under standard Lean axioms the vector-space Hilton–Milner
theorem of Blokhuis–Brouwer–Chowdhury–Frankl–Mussche–Patkós–Szőnyi (2010), the
Blokhuis–Brouwer–Szőnyi non-star intersecting plane bound in $\mathrm{PG}(5, q)$, and Ihringer's
even-dimensional non-star Hilton–Milner bound in $\mathrm{PG}(2n - 1, q)$ ($n \ge 4$, $q \ge 4$),
derives the odd-dimensional, projective dual, and unified even-dimensional consequences, and
records the $k = 2$ base case and hypothesis-sharpness witnesses:

1. **Main Hilton–Milner and even-dimensional stability theorems**:
   - `Submodule.hiltonMilner_finrank_two`: unconditional proof of the $k = 2$ Hilton–Milner
     dichotomy over every finite division ring $F$ and every space $V$ with $\dim_F V \ge 3$.
   - `Submodule.blokhuis_subspace_hiltonMilner`: Blokhuis–Brouwer–Chowdhury–Frankl–Mussche–
     Patkós–Szőnyi (2010), *Electron. J. Combin.* **17**(1), Research Paper 71, Theorem 1.2
     ($k \ge 2$, $\dim_F V \ge 2k + 1$, $|F| \ge 3$).
   - `Submodule.blokhuisBrouwerSzonyi_evenDim_three`: Blokhuis–Brouwer–Szőnyi (2012),
     *Des. Codes Cryptogr.* **65**(3), 187–197, Theorem 6.1 ($n = 3$, $\dim_F W = 6$, all finite
     fields).
   - `Submodule.ihringer_evenDim_hiltonMilner`: Ihringer (2019), *Electron. J. Combin.* **26**,
     DOI `10.37236/7907`, Theorem 6 ($n \ge 4$, $|F| \ge 4$, $\dim_F W = 2n$).
2. **Odd-dimensional, projective dual, and unified corollaries**:
   - `Submodule.blokhuis_subspace_hiltonMilner_oddDim`: specialization to $\dim_F V = 2n + 1$,
     matching the exact cardinality of
     `PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily`.
   - `Submodule.blokhuis_subspace_hiltonMilner_dual`: projective dual for $(n + 1)$-subspaces
     whose pairwise joins are proper in $\mathrm{PG}(2n, q)$.
   - `Submodule.evenDim_hiltonMilner_sharp` and `Submodule.evenDim_hiltonMilner_le`: unified
     classification for all $n \ge 3$ against
     `PaperLib.Combinatorics.SetFamily.ihringerBBSBound` (with $q \ge 4$ when $n \ge 4$).
3. **Hypothesis-sharpness witnesses**:
   - `Submodule.hyperplaneStar_exceeds_hiltonMilner_fin_six_zmod_three`: hypothesis-sharpness
     counterexample on $\mathbb{F}_3^6$ ($k = 3$, $\dim W = 6 < 7$) refuting the Hilton–Milner
     bound when $\dim_F V \ge 2k + 1$ is dropped ($1210 > 508$).
   - `Submodule.hiltonMilnerSubspaceFamily_exceeds_bbs_fin_seven_zmod_two`: hypothesis-sharpness
     counterexample on $\mathbb{F}_2^7$ ($n = 3$, $\dim V = 7 \ne 6$) refuting the BBS non-star
     bound when $\dim_F W = 2n$ is dropped ($211 > 99$).

## Main declarations

- `Submodule.hiltonMilner_finrank_two`
- `Submodule.blokhuis_subspace_hiltonMilner`
- `Submodule.blokhuisBrouwerSzonyi_evenDim_three`
- `Submodule.ihringer_evenDim_hiltonMilner`
- `Submodule.blokhuis_subspace_hiltonMilner_oddDim`
- `Submodule.blokhuis_subspace_hiltonMilner_dual`
- `Submodule.evenDim_hiltonMilner_sharp`
- `Submodule.evenDim_hiltonMilner_le`
- `Submodule.hyperplaneStar_exceeds_hiltonMilner_fin_six_zmod_three`
- `Submodule.hiltonMilnerSubspaceFamily_exceeds_bbs_fin_seven_zmod_two`
-/

public section

namespace Submodule

/-! ### 1. Hilton–Milner and Even-Dimensional Subspace Stability Theorems -/

section MainTheorems

/-- **Unconditional Hilton–Milner Base Case ($k = 2$)**: over any finite division ring $F$ and any
vector space $V$ of dimension $v \ge 3$, every pairwise non-disjoint family $\mathcal{C}$ of
$2$-dimensional subspaces of $V$ either contains a common $1$-dimensional subspace $P$ or lies in
a $3$-dimensional subspace and satisfies
$|\mathcal{C}| \le \binom{v - 1}{1}_q - q^2 \binom{v - 3}{1}_q + q^2 = q^2 + q + 1$. -/
theorem hiltonMilner_finrank_two
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : 3 ≤ Module.finrank F V)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 2)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      ((∃ S : Submodule F V, Module.finrank F S = 3 ∧ ∀ A ∈ 𝒞, A ≤ S) ∧
        Nat.card 𝒞 ≤
          qBinom (Nat.card F) (Module.finrank F V - 1) 1 -
            Nat.card F ^ (2 * (2 - 1)) *
              qBinom (Nat.card F) (Module.finrank F V - 2 - 1) 1 +
            Nat.card F ^ 2 ∧
        qBinom (Nat.card F) (Module.finrank F V - 1) 1 -
            Nat.card F ^ (2 * (2 - 1)) *
              qBinom (Nat.card F) (Module.finrank F V - 2 - 1) 1 +
            Nat.card F ^ 2 =
          Nat.card F ^ 2 + Nat.card F + 1) := by
  by_cases hsub : 𝒞.Subsingleton
  · left
    rcases hsub.eq_empty_or_singleton with rfl | ⟨A₀, rfl⟩
    · obtain ⟨P, -, hP⟩ :=
        Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := 1) (by simp; omega)
      exact ⟨P, hP, fun _ h ↦ False.elim h⟩
    · obtain ⟨P, hPA₀, hP⟩ :=
        Submodule.exists_le_and_finrank_eq A₀ (h := 1) (by rw [hdim A₀ rfl]; omega)
      exact ⟨P, hP, fun A hA ↦ hA ▸ hPA₀⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := hsub
    have hP_pos : 0 < Module.finrank F ↥(A₁ ⊓ A₂) := by
      by_contra h0
      exact hinter A₁ hA₁ A₂ hA₂ (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))
    have hP_lt : Module.finrank F ↥(A₁ ⊓ A₂) < 2 := by
      by_contra hge
      have h1 : A₁ ⊓ A₂ = A₁ := eq_of_le_of_finrank_eq inf_le_left (by
        have := finrank_mono (inf_le_left : A₁ ⊓ A₂ ≤ A₁); have := hdim A₁ hA₁; omega)
      have h2 : A₁ ⊓ A₂ = A₂ := eq_of_le_of_finrank_eq inf_le_right (by
        have := finrank_mono (inf_le_right : A₁ ⊓ A₂ ≤ A₂); have := hdim A₂ hA₂; omega)
      exact hne (h1.symm.trans h2)
    have hP_dim : Module.finrank F ↥(A₁ ⊓ A₂) = 1 := by omega
    have hH_dim : Module.finrank F ↥(A₁ ⊔ A₂) = 3 := by
      have hgrass := finrank_sup_add_finrank_inf_eq A₁ A₂
      have := hdim A₁ hA₁
      have := hdim A₂ hA₂
      omega
    by_cases hallP : ∀ A ∈ 𝒞, A₁ ⊓ A₂ ≤ A
    · exact Or.inl ⟨A₁ ⊓ A₂, hP_dim, hallP⟩
    · right
      push Not at hallP
      obtain ⟨B, hB, hPB⟩ := hallP
      have hspan_le_of_mem : ∀ {U : Submodule F V} {v : V}, v ∈ U → F ∙ v ≤ U := fun hv ↦
        span_le.mpr (Set.singleton_subset_iff.mpr hv)
      have hleH_of_not_le : ∀ A ∈ 𝒞, ¬ A₁ ⊓ A₂ ≤ A → A ≤ A₁ ⊔ A₂ := fun A hA hPA ↦ by
        have h1ne : A ⊓ A₁ ≠ ⊥ := fun h ↦ hinter A hA A₁ hA₁ (disjoint_iff.mpr h)
        have h2ne : A ⊓ A₂ ≠ ⊥ := fun h ↦ hinter A hA A₂ hA₂ (disjoint_iff.mpr h)
        obtain ⟨v₁, hv₁, hv₁0⟩ := exists_mem_ne_zero_of_ne_bot h1ne
        obtain ⟨v₂, hv₂, hv₂0⟩ := exists_mem_ne_zero_of_ne_bot h2ne
        have hv₁_not : v₁ ∉ F ∙ v₂ := by
          intro hmem
          obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
          have hv₁A₂ : v₁ ∈ A₂ := hc ▸ smul_mem A₂ c hv₂.2
          have hspanP : F ∙ v₁ = A₁ ⊓ A₂ := eq_of_le_of_finrank_eq
            (hspan_le_of_mem ⟨hv₁.2, hv₁A₂⟩) (by rw [finrank_span_singleton hv₁0, hP_dim])
          exact hPA (hspanP ▸ hspan_le_of_mem hv₁.1)
        have hspan_eq : (F ∙ v₂) ⊔ (F ∙ v₁) = A := eq_of_le_of_finrank_eq
          (sup_le (hspan_le_of_mem hv₂.1) (hspan_le_of_mem hv₁.1))
          (by rw [finrank_sup_span_singleton hv₁_not, finrank_span_singleton hv₂0, hdim A hA])
        rw [← hspan_eq]
        exact sup_le (hspan_le_of_mem (mem_sup_right hv₂.2))
          (hspan_le_of_mem (mem_sup_left hv₁.2))
      have hBH : B ≤ A₁ ⊔ A₂ := hleH_of_not_le B hB hPB
      have hle_all : ∀ A ∈ 𝒞, A ≤ A₁ ⊔ A₂ := fun A hA ↦ by
        by_cases hPA : A₁ ⊓ A₂ ≤ A
        · have hABne : A ⊓ B ≠ ⊥ := fun h ↦ hinter A hA B hB (disjoint_iff.mpr h)
          obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hABne
          have hwP : w ∉ A₁ ⊓ A₂ := fun hmem ↦ by
            have hspanP : F ∙ w = A₁ ⊓ A₂ := eq_of_le_of_finrank_eq (hspan_le_of_mem hmem)
              (by rw [finrank_span_singleton hw0, hP_dim])
            exact hPB (hspanP ▸ hspan_le_of_mem hw.2)
          have hspan_eq : (A₁ ⊓ A₂) ⊔ (F ∙ w) = A := eq_of_le_of_finrank_eq
            (sup_le hPA (hspan_le_of_mem hw.1))
            (by rw [finrank_sup_span_singleton hwP, hP_dim, hdim A hA])
          rw [← hspan_eq]
          exact sup_le (inf_le_left.trans le_sup_left) (hspan_le_of_mem (hBH hw.2))
        · exact hleH_of_not_le A hA hPA
      have : Finite V := Module.finite_of_finite F
      have hle_card :
          Nat.card 𝒞 ≤ Nat.card {A : Submodule F V // A ≤ A₁ ⊔ A₂ ∧ Module.finrank F A = 2} :=
        Nat.card_le_card_of_injective (fun A : 𝒞 ↦ ⟨A.1, hle_all A.1 A.2, hdim A.1 A.2⟩)
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      rw [natCard_le_and_finrank_eq (A₁ ⊔ A₂) 2, hH_dim,
        ← qBinom_symm (Nat.card F) (by omega : 2 ≤ 3),
        show (3 - 2 : ℕ) = 1 by rfl] at hle_card
      have hadd : qBinom (Nat.card F) (Module.finrank F V - 1) 1 =
          Nat.card F ^ 2 * qBinom (Nat.card F) (Module.finrank F V - 2 - 1) 1 +
            qBinom (Nat.card F) 2 1 := by
        rw [show Module.finrank F V - 1 = 2 + (Module.finrank F V - 2 - 1) by omega]
        exact qBinom_one_right_add (Nat.card F) 2 (Module.finrank F V - 2 - 1)
      have hq3 : qBinom (Nat.card F) 3 1 = Nat.card F ^ 2 + qBinom (Nat.card F) 2 1 := by
        simpa [qBinom_two_one] using qBinom_one_right_succ (Nat.card F) 2
      have heq_rhs :
          qBinom (Nat.card F) (Module.finrank F V - 1) 1 -
              Nat.card F ^ (2 * (2 - 1)) *
                qBinom (Nat.card F) (Module.finrank F V - 2 - 1) 1 +
              Nat.card F ^ 2 =
            Nat.card F ^ 2 + Nat.card F + 1 := by
        rw [show 2 * (2 - 1) = 2 by rfl, hadd, Nat.add_sub_cancel_left, qBinom_two_one]
        ring
      refine ⟨⟨A₁ ⊔ A₂, hH_dim, hle_all⟩, ?_, heq_rhs⟩
      rw [show 2 * (2 - 1) = 2 by rfl, hadd, Nat.add_sub_cancel_left]
      rwa [hq3, add_comm] at hle_card

/-- **Hilton–Milner Theorem for Vector Spaces** (Blokhuis–Brouwer–Chowdhury–Frankl–Mussche–
Patkós–Szőnyi 2010, *Electron. J. Combin.* **17**(1), Research Paper 71, Theorem 1.2):
over any finite field $F$ of order $q = \mathrm{Nat.card}\,F \ge 3$ and any finite-dimensional
$F$-vector space $V$ of dimension $v \ge 2k + 1$ ($k \ge 2$), every pairwise non-disjoint family
$\mathcal{C}$ of $k$-dimensional subspaces of $V$ either has a common $1$-dimensional subspace or
satisfies $|\mathcal{C}| \le \binom{v - 1}{k - 1}_q - q^{k(k - 1)} \binom{v - k - 1}{k - 1}_q +
q^k$. -/
theorem blokhuis_subspace_hiltonMilner
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} (hk : 2 ≤ k) (hkv : 2 * k + 1 ≤ Module.finrank F V) (hq : 3 ≤ Nat.card F)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      Nat.card 𝒞 ≤
        qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) -
          Nat.card F ^ (k * (k - 1)) *
            qBinom (Nat.card F) (Module.finrank F V - k - 1) (k - 1) +
          Nat.card F ^ k := by
  by_cases hstar : ∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A
  · exact Or.inl hstar
  · right
    rcases eq_or_lt_of_le hk with rfl | hk3
    · exact ((hiltonMilner_finrank_two (by omega) hdim hinter).resolve_left hstar).2.1
    · exact PaperLib.Combinatorics.SetFamily.natCard_le_hiltonMilner_of_three_le
        (by omega) hkv hq hdim hinter hstar

private theorem bbs_of_exists_line_not_in_solid
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoL : ¬ ∃ L : Submodule F W, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L)
    (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1)
    (hpoint : ∀ P : Submodule F W, Module.finrank F P = 1 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    (hhyp : ∀ H : Submodule F W, Module.finrank F H = 5 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    {L : Submodule F W} (hL : Module.finrank F L = 2)
    (hnoS : ¬ ∃ S : Submodule F W, Module.finrank F S = 4 ∧ L ≤ S ∧ ∀ A ∈ 𝒞, L ≤ A → A ≤ S) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have hexB₀ : ∃ B₀ ∈ 𝒞, Disjoint B₀ L := by
    by_contra hall; push Not at hall; exact hnoL ⟨L, hL, hall⟩
  obtain ⟨B₀, hB₀, hB₀L⟩ := hexB₀
  let H : Submodule F W := B₀ ⊔ L
  have hH : Module.finrank F H = 5 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq B₀ L
    rw [hB₀L.eq_bot, finrank_bot, hdim B₀ hB₀, hL] at hg
    omega
  have hLH : L ≤ H := le_sup_right
  have hsup_eq_of_disj : ∀ {A B : Submodule F W}, A ∈ 𝒞 → L ≤ A → B ∈ 𝒞 → Disjoint B L →
      L ⊔ (A ⊓ B) = A := by
    intro A B hA hLA hB hBL
    have hpos : 0 < Module.finrank F ↥(A ⊓ B) := by
      by_contra h0
      exact hinter A hA B hB (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))
    have hdisj : Disjoint L (A ⊓ B) := hBL.symm.mono_right inf_le_right
    have hg := Submodule.finrank_sup_add_finrank_inf_eq L (A ⊓ B)
    rw [hdisj.eq_bot, finrank_bot, hL] at hg
    have hle : Module.finrank F ↥(L ⊔ (A ⊓ B)) ≤ 3 :=
      (hdim A hA) ▸ Submodule.finrank_mono (sup_le hLA inf_le_left)
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hLA inf_le_left) (by rw [hdim A hA]; omega)
  have hL_in_H : ∀ A ∈ 𝒞, L ≤ A → A ≤ H := fun A hA hLA ↦ by
    rw [← hsup_eq_of_disj hA hLA hB₀ hB₀L]
    exact sup_le le_sup_right (inf_le_right.trans le_sup_left)
  have hdisj_in_H : ∀ B ∈ 𝒞, Disjoint B L → B ≤ H := fun B hB hBL ↦ by
    by_contra hnotH
    have hlt : B ⊓ H < B := lt_of_le_of_ne inf_le_left fun heq ↦ hnotH (heq ▸ inf_le_right)
    have hlt3 : Module.finrank F ↥(B ⊓ H) < 3 :=
      (hdim B hB) ▸ Submodule.finrank_lt_finrank_of_lt hlt
    set S₀ : Submodule F W := L ⊔ (B ⊓ H)
    have hdisj : Disjoint L (B ⊓ H) := hBL.symm.mono_right inf_le_left
    have hS₀le4 : Module.finrank F S₀ ≤ 4 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq L (B ⊓ H)
      rw [hdisj.eq_bot, finrank_bot, hL] at hg
      dsimp only [S₀]; omega
    obtain ⟨S, hSdim, hSinf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq S₀ S₀ le_rfl
      (d := 4 - Module.finrank F S₀) (by omega)
    have hS₀S : S₀ ≤ S := hSinf ▸ inf_le_left
    refine hnoS ⟨S, by omega, le_sup_left.trans hS₀S, fun A hA hLA ↦ ?_⟩
    rw [← hsup_eq_of_disj hA hLA hB hBL]
    refine (sup_le le_sup_left ?_).trans hS₀S
    exact (le_inf inf_le_right (inf_le_left.trans (hL_in_H A hA hLA))).trans le_sup_right
  exact PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_line_hyperplane_span
    hW hdim hinter hline hpoint hhyp hL hH hLH hL_in_H hdisj_in_H

private theorem bbs_of_lineDeg_gt_succ
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoL : ¬ ∃ L : Submodule F W, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L)
    (hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1)
    (hpoint : ∀ P : Submodule F W, Module.finrank F P = 1 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    (hhyp : ∀ H : Submodule F W, Module.finrank F H = 5 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2)
    {L : Submodule F W} (hL : Module.finrank F L = 2)
    (hgt : Nat.card F + 1 < Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A}) :
    Nat.card 𝒞 ≤
      Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
        2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  have hnoS : ¬ ∃ S : Submodule F W, Module.finrank F S = 4 ∧ L ≤ S ∧ ∀ A ∈ 𝒞, L ≤ A → A ≤ S := by
    rintro ⟨S, hS, hLS, hallS⟩
    have : Finite W := Module.finite_of_finite F
    have : Finite (Submodule F W) :=
      Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
    let f : {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} →
        {A : Submodule F W // L ≤ A ∧ A ≤ S ∧ Module.finrank F A = Module.finrank F L + 1} :=
      fun ⟨A, hA, hLA⟩ ↦ ⟨A, hLA, hallS A hA hLA, by rw [hdim A hA, hL]⟩
    have hle := Nat.card_le_card_of_injective f fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Submodule.natCard_le_and_le_and_finrank_eq hLS 1, hS, hL, qBinom_two_one] at hle
    omega
  exact bbs_of_exists_line_not_in_solid hW hdim hinter hnoL hline hpoint hhyp hL hnoS

private lemma dualAnnihilator_evenDim_props
    {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (hn : 1 ≤ n) (hW : Module.finrank F W = 2 * n) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hnoH : ¬ ∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H) :
    let 𝒞' : Set (Submodule F (Module.Dual F W)) := Submodule.dualAnnihilator '' 𝒞
    Module.finrank F (Module.Dual F W) = 2 * n ∧
      (∀ U ∈ 𝒞', Module.finrank F U = n) ∧
      (∀ U₁ ∈ 𝒞', ∀ U₂ ∈ 𝒞', ¬ Disjoint U₁ U₂) ∧
      (¬ ∃ P' : Submodule F (Module.Dual F W), Module.finrank F P' = 1 ∧ ∀ U ∈ 𝒞', P' ≤ U) ∧
      (¬ ∃ H' : Submodule F (Module.Dual F W),
        Module.finrank F H' = 2 * n - 1 ∧ ∀ U ∈ 𝒞', U ≤ H') ∧
      Nat.card 𝒞' = Nat.card 𝒞 := by
  dsimp only
  have hW' : Module.finrank F (Module.Dual F W) = 2 * n := by rw [Subspace.dual_finrank_eq, hW]
  have hinj : Function.Injective (Submodule.dualAnnihilator : Submodule F W → _) :=
    fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
  refine ⟨hW', ?_, ?_, ?_, ?_, Nat.card_image_of_injective hinj 𝒞⟩
  · rintro _ ⟨A, hA, rfl⟩
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq A; have := hdim A hA; omega
  · rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hdisj
    have htop : A₁ ⊔ A₂ = ⊤ := Submodule.dualAnnihilator_eq_bot_iff.mp
      (by rw [Submodule.dualAnnihilator_sup_eq]; exact disjoint_iff.mp hdisj)
    have hpos : 0 < Module.finrank F ↥(A₁ ⊓ A₂) := Nat.pos_of_ne_zero fun h0 ↦
      hinter A₁ hA₁ A₂ hA₂ (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0))
    have hg := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [htop, finrank_top, hW, hdim A₁ hA₁, hdim A₂ hA₂] at hg; omega
  · rintro ⟨P', hP'dim, hallP'⟩
    refine hnoH ⟨P'.dualCoannihilator, ?_, fun A hA ↦
      (Submodule.dualAnnihilator_gc F W A P').mp (hallP' A.dualAnnihilator ⟨A, hA, rfl⟩)⟩
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq P'
    rw [Subspace.finrank_dualCoannihilator_eq]; omega
  · rintro ⟨H', hH'dim, hallH'⟩
    refine hnoP ⟨H'.dualCoannihilator, ?_, fun A hA ↦ ?_⟩
    · have := Subspace.finrank_add_finrank_dualAnnihilator_eq H'
      rw [Subspace.finrank_dualCoannihilator_eq]; omega
    · have := Submodule.dualCoannihilator_anti (hallH' A.dualAnnihilator ⟨A, hA, rfl⟩)
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at this

/-- **Even-Dimensional Non-Star Intersecting Plane Bound in $\mathrm{PG}(5, q)$**
(Blokhuis–Brouwer–Szőnyi 2012, *Des. Codes Cryptogr.* **65**(3), 187–197, Theorem 6.1):
over any finite field $F$ of order $q = \mathrm{Nat.card}\,F$, every pairwise non-disjoint family
$\mathcal{C}$ of $3$-dimensional subspaces of a $6$-dimensional $F$-vector space $W$ either has a
common $1$-subspace, lies inside a common $5$-subspace, or satisfies
$|\mathcal{C}| \le q^5 + 2q^4 + 3q^3 + 2q^2 + q + 1$. -/
theorem blokhuisBrouwerSzonyi_evenDim_three
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hW : Module.finrank F W = 6)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = 3)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      (∃ H : Submodule F W, Module.finrank F H = 5 ∧ ∀ A ∈ 𝒞, A ≤ H) ∨
      Nat.card 𝒞 ≤
        Nat.card F ^ 5 + 2 * Nat.card F ^ 4 + 3 * Nat.card F ^ 3 +
          2 * Nat.card F ^ 2 + Nat.card F + 1 := by
  by_cases hP : ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A
  · exact Or.inl hP
  by_cases hH : ∃ H : Submodule F W, Module.finrank F H = 5 ∧ ∀ A ∈ 𝒞, A ≤ H
  · exact Or.inr (Or.inl hH)
  right; right
  have : Finite W := Module.finite_of_finite F
  have : Finite (Module.Dual F W) := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  have : Finite (Submodule F (Module.Dual F W)) :=
    Finite.of_injective (fun U : Submodule F (Module.Dual F W) ↦ (U : Set (Module.Dual F W)))
      SetLike.coe_injective
  let 𝒞' : Set (Submodule F (Module.Dual F W)) := Submodule.dualAnnihilator '' 𝒞
  obtain ⟨hW', hdim', hinter', hP', _, hcard'⟩ :=
    dualAnnihilator_evenDim_props (n := 3) (by decide) hW hdim hinter hP hH
  have hinj : Function.Injective (Submodule.dualAnnihilator : Submodule F W → _) :=
    fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
  by_cases hblock : ∃ L : Submodule F W, Module.finrank F L = 2 ∧ ∀ A ∈ 𝒞, ¬ Disjoint A L
  · obtain ⟨L, hL, hbl⟩ := hblock
    exact PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_exists_blocking_line
      hW hdim hinter hP hL hbl
  by_cases hblock' : ∃ L' : Submodule F (Module.Dual F W),
      Module.finrank F L' = 2 ∧ ∀ U ∈ 𝒞', ¬ Disjoint U L'
  · obtain ⟨L', hL', hbl'⟩ := hblock'
    rw [← hcard']
    exact PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_exists_blocking_line
      hW' hdim' hinter' hP' hL' hbl'
  have hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F ^ 2 + Nat.card F + 1 :=
    fun _ hL ↦ PaperLib.Combinatorics.SetFamily.lineDeg_le_of_no_blocking_line
      hdim hinter hblock hL
  have hpoint : ∀ P : Submodule F W, Module.finrank F P = 1 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
    intro P hPdim
    have h := PaperLib.Combinatorics.SetFamily.pointDeg_le_of_lineDeg_le hdim hinter hP hline hPdim
    rwa [← sq] at h
  have hline' : ∀ L' : Submodule F (Module.Dual F W), Module.finrank F L' = 2 →
      Nat.card {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ L' ≤ U} ≤
        Nat.card F ^ 2 + Nat.card F + 1 :=
    fun _ hL' ↦ PaperLib.Combinatorics.SetFamily.lineDeg_le_of_no_blocking_line
      hdim' hinter' hblock' hL'
  have hpoint' : ∀ P' : Submodule F (Module.Dual F W), Module.finrank F P' = 1 →
      Nat.card {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ P' ≤ U} ≤
        (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
    intro P' hP'dim
    have h := PaperLib.Combinatorics.SetFamily.pointDeg_le_of_lineDeg_le
      hdim' hinter' hP' hline' hP'dim
    rwa [← sq] at h
  have hhyp : ∀ H : Submodule F W, Module.finrank F H = 5 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} ≤ (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
    intro H hHdim
    have hHann : Module.finrank F H.dualAnnihilator = 1 := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq H; omega
    let f : {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ H} →
        {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ H.dualAnnihilator ≤ U} :=
      fun ⟨A, hA, hAH⟩ ↦ ⟨A.dualAnnihilator, ⟨A, hA, rfl⟩, Submodule.dualAnnihilator_anti hAH⟩
    exact (Nat.card_le_card_of_injective f fun _ _ h ↦
      Subtype.ext (hinj (Subtype.mk.inj h))).trans (hpoint' H.dualAnnihilator hHann)
  have hhyp' : ∀ H' : Submodule F (Module.Dual F W), Module.finrank F H' = 5 →
      Nat.card {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ U ≤ H'} ≤
        (Nat.card F ^ 2 + Nat.card F + 1) ^ 2 := by
    intro H' hH'dim
    have hH'co : Module.finrank F H'.dualCoannihilator = 1 := by
      have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq H'
      rw [Subspace.finrank_dualCoannihilator_eq]; omega
    let g : {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ U ≤ H'} →
        {A : Submodule F W // A ∈ 𝒞 ∧ H'.dualCoannihilator ≤ A} :=
      fun ⟨U, hU, hUH'⟩ ↦ ⟨U.dualCoannihilator, by
        rcases hU with ⟨A, hA, rfl⟩
        rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
        exact hA, Submodule.dualCoannihilator_anti hUH'⟩
    have hginj : Function.Injective g := by
      rintro ⟨U₁, ⟨A₁, _, rfl⟩, _⟩ ⟨U₂, ⟨A₂, _, rfl⟩, _⟩ h
      have hco : A₁.dualAnnihilator.dualCoannihilator = A₂.dualAnnihilator.dualCoannihilator :=
        Subtype.mk.inj h
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
        Subspace.dualAnnihilator_dualCoannihilator_eq] at hco
      exact Subtype.ext (congrArg Submodule.dualAnnihilator hco)
    exact (Nat.card_le_card_of_injective g hginj).trans (hpoint H'.dualCoannihilator hH'co)
  by_cases hgt : ∃ L : Submodule F W, Module.finrank F L = 2 ∧
      Nat.card F + 1 < Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A}
  · obtain ⟨L, hL, hLgt⟩ := hgt
    exact bbs_of_lineDeg_gt_succ hW hdim hinter hblock hline hpoint hhyp hL hLgt
  by_cases hgt' : ∃ L' : Submodule F (Module.Dual F W), Module.finrank F L' = 2 ∧
      Nat.card F + 1 < Nat.card {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ L' ≤ U}
  · obtain ⟨L', hL', hL'gt⟩ := hgt'
    rw [← hcard']
    exact bbs_of_lineDeg_gt_succ hW' hdim' hinter' hblock' hline' hpoint' hhyp' hL' hL'gt
  push Not at hgt hgt'
  by_cases hle_q : ∀ L : Submodule F W, Module.finrank F L = 2 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ Nat.card F
  · exact PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_lineDeg_le hdim hinter hP hle_q
  push Not at hle_q
  obtain ⟨L, hL, hLgtq⟩ := hle_q
  have hcardL : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} = Nat.card F + 1 :=
    le_antisymm (hgt L hL) hLgtq
  have hsolid : ∀ S : Submodule F W, Module.finrank F S = 4 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ S} ≤ Nat.card F + 1 := by
    intro S hSdim
    have hSann : Module.finrank F S.dualAnnihilator = 2 := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq S; omega
    let f : {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ S} →
        {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ S.dualAnnihilator ≤ U} :=
      fun ⟨A, hA, hAS⟩ ↦ ⟨A.dualAnnihilator, ⟨A, hA, rfl⟩, Submodule.dualAnnihilator_anti hAS⟩
    exact (Nat.card_le_card_of_injective f fun _ _ h ↦
      Subtype.ext (hinj (Subtype.mk.inj h))).trans (hgt' S.dualAnnihilator hSann)
  by_cases hexS : ∃ S : Submodule F W, Module.finrank F S = 4 ∧ L ≤ S ∧ ∀ A ∈ 𝒞, L ≤ A → A ≤ S
  · obtain ⟨S, hS, hLS, hleS⟩ := hexS
    exact PaperLib.Combinatorics.SetFamily.natCard_planes_le_of_collinear_pencil
      hW hdim hinter hP hgt hsolid hL hS hLS hcardL hleS
  · exact bbs_of_exists_line_not_in_solid hW hdim hinter hblock hline hpoint hhyp hL hexS

private lemma sixtyfour_mul_qBinom_sq_le {q n : ℕ} (hq : 4 ≤ q) (hn : 4 ≤ n) :
    64 * qBinom q (2 * n - 1) (n - 1) ^ 2 ≤
      81 * q ^ (2 * n) * qBinom q (2 * n - 2) (n - 2) ^ 2 := by
  have h1 := qBinom_succ_succ q (2 * n - 2) (n - 2)
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show n - 2 + 1 = n - 1 by omega] at h1
  have h2 := qBinom_mul_pow_sub_one q (2 * n - 2) (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show 2 * n - 2 - (n - 2) = n by omega] at h2
  have hpow : q ^ (n - 1) * q ^ n = q ^ (2 * n - 1) := by
    rw [← pow_add, show n - 1 + n = 2 * n - 1 by omega]
  have hfactor : q ^ (n - 1) * (q ^ n - 1) + (q ^ (n - 1) - 1) = q ^ (2 * n - 1) - 1 := by
    have hq1 : 1 ≤ q := by omega
    zify [Nat.one_le_pow (n - 1) q hq1, Nat.one_le_pow n q hq1, Nat.one_le_pow (2 * n - 1) q hq1]
    have hpowZ : (q : ℤ) ^ (n - 1) * (q : ℤ) ^ n = (q : ℤ) ^ (2 * n - 1) := by exact_mod_cast hpow
    linarith
  have heq : qBinom q (2 * n - 1) (n - 1) * (q ^ (n - 1) - 1) =
      qBinom q (2 * n - 2) (n - 2) * (q ^ (2 * n - 1) - 1) := calc
    qBinom q (2 * n - 1) (n - 1) * (q ^ (n - 1) - 1)
        = q ^ (n - 1) * (qBinom q (2 * n - 2) (n - 1) * (q ^ (n - 1) - 1)) +
            qBinom q (2 * n - 2) (n - 2) * (q ^ (n - 1) - 1) := by rw [h1]; ring
      _ = qBinom q (2 * n - 2) (n - 2) * (q ^ (n - 1) * (q ^ n - 1) + (q ^ (n - 1) - 1)) := by
            rw [h2]; ring
      _ = qBinom q (2 * n - 2) (n - 2) * (q ^ (2 * n - 1) - 1) := by rw [hfactor]
  have h64 : 64 ≤ q ^ (n - 1) := ((show 64 = 4 ^ 3 by decide).trans_le
    (Nat.pow_le_pow_left hq 3)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h89 : 8 * qBinom q (2 * n - 1) (n - 1) ≤ 9 * q ^ n * qBinom q (2 * n - 2) (n - 2) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega) : 0 < q ^ (n - 1))
    calc q ^ (n - 1) * (8 * qBinom q (2 * n - 1) (n - 1))
        = (8 * q ^ (n - 1)) * qBinom q (2 * n - 1) (n - 1) := by ring
      _ ≤ 9 * (q ^ (n - 1) - 1) * qBinom q (2 * n - 1) (n - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 9 * (qBinom q (2 * n - 1) (n - 1) * (q ^ (n - 1) - 1)) := by ring
      _ = 9 * (qBinom q (2 * n - 2) (n - 2) * (q ^ (2 * n - 1) - 1)) := by rw [heq]
      _ ≤ 9 * (qBinom q (2 * n - 2) (n - 2) * q ^ (2 * n - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = q ^ (n - 1) * (9 * q ^ n * qBinom q (2 * n - 2) (n - 2)) := by rw [← hpow]; ring
  have hp : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add, show n + n = 2 * n by omega]
  calc 64 * qBinom q (2 * n - 1) (n - 1) ^ 2
      = (8 * qBinom q (2 * n - 1) (n - 1)) * (8 * qBinom q (2 * n - 1) (n - 1)) := by ring
    _ ≤ (9 * q ^ n * qBinom q (2 * n - 2) (n - 2)) *
          (9 * q ^ n * qBinom q (2 * n - 2) (n - 2)) := Nat.mul_le_mul h89 h89
    _ = 81 * (q ^ n * q ^ n) * qBinom q (2 * n - 2) (n - 2) ^ 2 := by ring
    _ = 81 * q ^ (2 * n) * qBinom q (2 * n - 2) (n - 2) ^ 2 := by rw [hp]

private lemma add_one_mul_qBinom_two_eq {q n : ℕ} (hq : 2 ≤ q) :
    (q + 1) * qBinom q (n + 1) 2 = qBinom q (n + 1) 1 * qBinom q n 1 := by
  have h1 := qBinom_mul_pow_sub_one q (n + 1) 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, show n + 1 - 1 = n by omega] at h1
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
  rw [hsq, ← qBinom_one_right_mul_sub_one q n] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (by linarith)

private lemma three_mul_qBinom_one_le_four_mul_pow {q m : ℕ} (hq : 4 ≤ q) (hm : 1 ≤ m) :
    3 * qBinom q m 1 ≤ 4 * q ^ (m - 1) := by
  have hpow : q ^ m = q * q ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q - 1)
  calc (3 * qBinom q m 1) * (q - 1) = 3 * (qBinom q m 1 * (q - 1)) := by ring
    _ = 3 * (q ^ m - 1) := by rw [qBinom_one_right_mul_sub_one]
    _ ≤ 3 * q ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 3 * q * q ^ (m - 1) := by rw [hpow]; ring
    _ ≤ (4 * (q - 1)) * q ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (4 * q ^ (m - 1)) * (q - 1) := by ring

private lemma pow_pred_le_qBinom_one {q m : ℕ} (hm : 1 ≤ m) : q ^ (m - 1) ≤ qBinom q m 1 := by
  rw [show m = (m - 1) + 1 by omega, qBinom_one_right, Finset.sum_range_succ]
  exact Nat.le_add_left _ _

private lemma disjoint_of_finrank_one_not_le
    {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {P A : Submodule F W} (hP : Module.finrank F P = 1) (hnot : ¬ P ≤ A) : Disjoint P A := by
  rw [disjoint_iff]; by_contra hne
  have hpos : 0 < Module.finrank F ↥(P ⊓ A) :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
  have heq : P ⊓ A = P := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (by have := Submodule.finrank_mono (inf_le_left : P ⊓ A ≤ P); omega)
  exact hnot (heq ▸ inf_le_right)

private lemma natCard_split_prop {α : Type*} [Finite α] (𝒮 : Set α) (p : α → Prop) :
    Nat.card {x // x ∈ 𝒮 ∧ p x} + Nat.card {x // x ∈ 𝒮 ∧ ¬ p x} = Nat.card 𝒮 := by
  classical
  let _ : Fintype 𝒮 := Fintype.ofFinite 𝒮
  let _ : Fintype {x // x ∈ 𝒮 ∧ p x} := Fintype.ofFinite _
  let _ : Fintype {x // x ∈ 𝒮 ∧ ¬ p x} := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]; rw [← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun s ↦ s.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if h : p x.1 then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, h⟩
      left_inv := by rintro (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩) <;> simp [hp]
      right_inv := by rintro ⟨x, hx⟩; by_cases h : p x <;> simp [h] }

private lemma natCard_split_point
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (𝒞 : Set (Submodule F W)) {P : Submodule F W}
    (hP : Module.finrank F P = 1) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} +
      Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B P} = Nat.card 𝒞 := by
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  have hiff : ∀ A : Submodule F W, Disjoint A P ↔ ¬ P ≤ A := fun A ↦
    ⟨fun hd hle ↦ by
      have : Module.finrank F P = 0 := by
        rw [le_bot_iff.mp (hd.symm.le_bot.trans' (le_inf le_rfl hle)), finrank_bot]
      omega, fun hnot ↦ (disjoint_of_finrank_one_not_le hP hnot).symm⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ and_congr_right fun _ ↦ hiff B)]
  exact natCard_split_prop 𝒞 (fun A ↦ P ≤ A)

private lemma natCard_le_qBinom_mul_of_not_disjoint
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {𝒮 : Set (Submodule F W)} {K : Submodule F W} {D : ℕ}
    (hK : ∀ A ∈ 𝒮, ¬ Disjoint A K)
    (hD : ∀ P : Submodule F W, Module.finrank F P = 1 → P ≤ K →
      Nat.card {A : Submodule F W // A ∈ 𝒮 ∧ P ≤ A} ≤ D) :
    Nat.card 𝒮 ≤ qBinom (Nat.card F) (Module.finrank F K) 1 * D := by
  classical
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  let Pts := {P : Submodule F W // P ≤ K ∧ Module.finrank F P = 1}
  have hexP : ∀ A : 𝒮, ∃ P : Pts, P.1 ≤ A.1 := fun A ↦ by
    have hne : A.1 ⊓ K ≠ ⊥ := fun h ↦ hK A.1 A.2 (disjoint_iff.mpr h)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨⟨F ∙ v, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.2),
      finrank_span_singleton hv0⟩, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1)⟩
  choose f hf using hexP
  let _ : Fintype Pts := Fintype.ofFinite Pts
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc ∑ P : Pts, Nat.card {A : 𝒮 // f A = P}
      ≤ ∑ _P : Pts, D := Finset.sum_le_sum fun P _ ↦ by
        let g : {A : 𝒮 // f A = P} → {A : Submodule F W // A ∈ 𝒮 ∧ P.1 ≤ A} :=
          fun x ↦ ⟨x.1.1, x.1.2, by have h := hf x.1; rw [x.2] at h; exact h⟩
        exact (Nat.card_le_card_of_injective g fun _ _ h ↦
          Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans (hD P.1 P.2.2 P.2.1)
    _ = Nat.card Pts * D := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ = qBinom (Nat.card F) (Module.finrank F K) 1 * D := by
        rw [Submodule.natCard_le_and_finrank_eq K 1]

private lemma pointDeg_le_qBinom_mul_lineDeg
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {𝒞 : Set (Submodule F W)} {P B₀ : Submodule F W} {D₂ : ℕ}
    (hP : Module.finrank F P = 1) (hB₀ : B₀ ∈ 𝒞) (hPB₀ : ¬ P ≤ B₀)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hD₂ : ∀ L : Submodule F W, Module.finrank F L = 2 → P ≤ L →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤ D₂) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤
      qBinom (Nat.card F) (Module.finrank F B₀) 1 * D₂ := by
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  let 𝒮 : Set (Submodule F W) := {A | A ∈ 𝒞 ∧ P ≤ A}
  have hdisjPB₀ : Disjoint P B₀ := disjoint_of_finrank_one_not_le hP hPB₀
  exact natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒮) (K := B₀) (D := D₂)
    (fun A hA ↦ hinter A hA.1 B₀ hB₀) fun Q hQ hQB₀ ↦ by
      have hdisjPQ : Disjoint P Q := hdisjPB₀.mono_right hQB₀
      have hdimL : Module.finrank F ↥(P ⊔ Q) = 2 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq P Q
        rw [hdisjPQ.eq_bot, finrank_bot, hP, hQ] at hg; omega
      let g : {A : Submodule F W // A ∈ 𝒮 ∧ Q ≤ A} →
          {A : Submodule F W // A ∈ 𝒞 ∧ P ⊔ Q ≤ A} :=
        fun x ↦ ⟨x.1, x.2.1.1, sup_le x.2.1.2 x.2.2⟩
      exact (Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans
        (hD₂ (P ⊔ Q) hdimL le_sup_left)

private lemma hoffman_quot_subspace_bound
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {n d : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hW : Module.finrank F W = 2 * n) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    {S : Submodule F W} (hS : Module.finrank F S = d) {Ffib : ℕ}
    (hfib : ∀ U : Submodule F W, S ≤ U → Module.finrank F U = n + d →
      Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} ≤ Ffib) :
    Nat.card F ^ (2 * n - d) *
        Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ S ≤ A} *
        Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S} ≤
      Ffib * qBinom (Nat.card F) (2 * n - d) (n - d) ^ 2 := by
  classical
  have : Finite W := Module.finite_of_finite F
  have : Finite (W ⧸ S) := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  have : Finite (Submodule F (W ⧸ S)) :=
    Finite.of_injective (fun U : Submodule F (W ⧸ S) ↦ (U : Set (W ⧸ S))) SetLike.coe_injective
  set q := Nat.card F
  have hdimQ : Module.finrank F (W ⧸ S) = 2 * n - d := by
    have := Submodule.finrank_quotient_add_finrank S; omega
  let 𝒜 : Set (Submodule F (W ⧸ S)) :=
    (fun A : Submodule F W ↦ A.map S.mkQ) '' {A | A ∈ 𝒞 ∧ S ≤ A}
  let ℬ : Set (Submodule F (W ⧸ S)) :=
    (fun B : Submodule F W ↦ B.map S.mkQ) '' {B | B ∈ 𝒞 ∧ Disjoint B S}
  have h𝒜_dim : ∀ A' ∈ 𝒜, Module.finrank F A' = n - d := by
    rintro _ ⟨A, ⟨hA, hSA⟩, rfl⟩; dsimp only
    have hker : LinearMap.ker (S.mkQ.domRestrict A) = S.comap A.subtype := by
      ext ⟨x, hx⟩; simp [Submodule.mkQ_apply]
    have hrg : LinearMap.range (S.mkQ.domRestrict A) = A.map S.mkQ := by
      ext y; simp [Submodule.mem_map]
    have hrank := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict A)
    rw [hrg, hker, (Submodule.comapSubtypeEquivOfLe hSA).finrank_eq, hS, hdim A hA] at hrank; omega
  have hℬ_dim : ∀ B' ∈ ℬ, Module.finrank F B' = n := by
    rintro _ ⟨B, ⟨hB, hBS⟩, rfl⟩; dsimp only
    have hinj : Function.Injective (S.mkQ.domRestrict B) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x, hx⟩ h0
      exact Subtype.ext (hBS.le_bot ⟨hx, (Submodule.Quotient.mk_eq_zero S).mp h0⟩)
    have hrg : LinearMap.range (S.mkQ.domRestrict B) = B.map S.mkQ := by
      ext y; simp [Submodule.mem_map]
    have := LinearMap.finrank_range_of_inj hinj
    rw [hrg, hdim B hB] at this; exact this
  have hCross : ∀ A' ∈ 𝒜, ∀ B' ∈ ℬ, ¬ Disjoint A' B' := by
    rintro _ ⟨A, ⟨hA, _⟩, rfl⟩ _ ⟨B, ⟨hB, hBS⟩, rfl⟩ hdisj
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ hinter A hA B hB (disjoint_iff.mpr h))
    have hmk0 : S.mkQ v ≠ 0 := fun h0 ↦
      hv0 (hBS.le_bot ⟨hv.2, (Submodule.Quotient.mk_eq_zero S).mp h0⟩)
    exact hmk0 (hdisj.le_bot ⟨Submodule.mem_map_of_mem hv.1, Submodule.mem_map_of_mem hv.2⟩)
  have hcard𝒜 : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ S ≤ A} = Nat.card 𝒜 := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : {A : Submodule F W // A ∈ 𝒞 ∧ S ≤ A} ↦ (⟨x.1.map S.mkQ, x.1, x.2, rfl⟩ : 𝒜))
      ⟨?_, ?_⟩)
    · rintro ⟨A₁, _, hSA₁⟩ ⟨A₂, _, hSA₂⟩ h
      have h1 : (A₁.map S.mkQ).comap S.mkQ = A₁ := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hSA₁]
      have h2 : (A₂.map S.mkQ).comap S.mkQ = A₂ := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hSA₂]
      exact Subtype.ext
        (h1.symm.trans ((congrArg (Submodule.comap S.mkQ) (Subtype.mk.inj h)).trans h2))
    · rintro ⟨_, A, hA, rfl⟩; exact ⟨⟨A, hA⟩, rfl⟩
  have hcardℬ : Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S} ≤ Ffib * Nat.card ℬ := by
    let f : {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S} → ℬ :=
      fun x ↦ ⟨x.1.map S.mkQ, x.1, x.2, rfl⟩
    let _ : Fintype ℬ := Fintype.ofFinite ℬ
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    calc ∑ G : ℬ, Nat.card {x : {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S} // f x = G}
        ≤ ∑ _G : ℬ, Ffib := Finset.sum_le_sum fun G _ ↦ by
          let U : Submodule F W := G.1.comap S.mkQ
          have hSU : S ≤ U := fun x hx ↦ by
            change S.mkQ x ∈ G.1
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
            exact G.1.zero_mem
          have hdimU : Module.finrank F U = n + d := by
            have hker : LinearMap.ker (S.mkQ.domRestrict U) = S.comap U.subtype := by
              ext ⟨x, hx⟩; simp [Submodule.mkQ_apply]
            have hrg : LinearMap.range (S.mkQ.domRestrict U) = G.1 := by
              ext y
              exact ⟨by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx, fun hy ↦ by
                obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S y; exact ⟨⟨x, hy⟩, rfl⟩⟩
            have hrank := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict U)
            rw [hrg, hker, (Submodule.comapSubtypeEquivOfLe hSU).finrank_eq, hS, hℬ_dim G.1 G.2]
              at hrank
            omega
          let g : {x : {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S} // f x = G} →
              {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} :=
            fun x ↦ ⟨x.1.1, x.1.2.1, fun v hv ↦ by
              change S.mkQ v ∈ G.1
              rw [← congrArg Subtype.val x.2]
              exact Submodule.mem_map_of_mem hv⟩
          exact (Nat.card_le_card_of_injective g fun _ _ h ↦
            Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans (hfib U hSU hdimU)
      _ = Ffib * Nat.card ℬ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  have hhoff := Submodule.mul_natCard_mul_natCard_le_of_cross_not_disjoint (F := F) (V := W ⧸ S)
    (a := n - d) (b := n) (by omega) (by omega) (by omega) h𝒜_dim hℬ_dim hCross
  rw [hdimQ] at hhoff
  set v' := 2 * n - d
  have hsubA : qBinom q v' (n - d) - qBinom q (v' - 1) (n - d - 1) =
      q ^ (n - d) * qBinom q (v' - 1) (n - d) := by
    have h := qBinom_succ_succ q (v' - 1) (n - d - 1)
    rw [show v' - 1 + 1 = v' by omega, show n - d - 1 + 1 = n - d by omega] at h; omega
  have hsubB : qBinom q v' n - qBinom q (v' - 1) (n - 1) = q ^ n * qBinom q (v' - 1) n := by
    have h := qBinom_succ_succ q (v' - 1) (n - 1)
    rw [show v' - 1 + 1 = v' by omega, show n - 1 + 1 = n by omega] at h; omega
  have hsym1 : qBinom q (v' - 1) (n - d) = qBinom q (v' - 1) (n - 1) := by
    have h := qBinom_symm q (n := v' - 1) (k := n - d) (by omega)
    rw [show v' - 1 - (n - d) = n - 1 by omega] at h; exact h.symm
  have hsym2 : qBinom q (v' - 1) n = qBinom q (v' - 1) (n - d - 1) := by
    have h := qBinom_symm q (n := v' - 1) (k := n) (by omega)
    rw [show v' - 1 - n = n - d - 1 by omega] at h; exact h.symm
  have hsym3 : qBinom q v' n = qBinom q v' (n - d) := by
    have h := qBinom_symm q (n := v') (k := n) (by omega)
    rw [show v' - n = n - d by omega] at h; exact h.symm
  rw [hsubA, hsubB, hsym1, hsym2, hsym3] at hhoff
  have hcomb : q ^ (n - d) * qBinom q (v' - 1) (n - 1) *
        (q ^ n * qBinom q (v' - 1) (n - d - 1)) * (Nat.card 𝒜 * Nat.card ℬ) ≤
      qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) * qBinom q v' (n - d) ^ 2 := by
    refine hhoff.trans ?_
    calc qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) *
            (qBinom q v' (n - d) - Nat.card 𝒜) * (qBinom q v' (n - d) - Nat.card ℬ)
        = (qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1)) *
            ((qBinom q v' (n - d) - Nat.card 𝒜) * (qBinom q v' (n - d) - Nat.card ℬ)) := by ring
      _ ≤ (qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1)) *
            (qBinom q v' (n - d) * qBinom q v' (n - d)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      _ = qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) *
            qBinom q v' (n - d) ^ 2 := by ring
  have hposC : 0 < qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) :=
    Nat.mul_pos (Nat.qBinom_pos q (by omega)) (Nat.qBinom_pos q (by omega))
  have hpow : q ^ (n - d) * q ^ n = q ^ v' := by rw [← pow_add, show n - d + n = v' by omega]
  have hsimpl : q ^ v' * (Nat.card 𝒜 * Nat.card ℬ) ≤ qBinom q v' (n - d) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hposC
    calc qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) *
            (q ^ v' * (Nat.card 𝒜 * Nat.card ℬ))
        = q ^ (n - d) * qBinom q (v' - 1) (n - 1) * (q ^ n * qBinom q (v' - 1) (n - d - 1)) *
            (Nat.card 𝒜 * Nat.card ℬ) := by rw [← hpow]; ring
      _ ≤ qBinom q (v' - 1) (n - d - 1) * qBinom q (v' - 1) (n - 1) *
            qBinom q v' (n - d) ^ 2 := hcomb
  rw [hcard𝒜]
  calc q ^ v' * Nat.card 𝒜 * Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B S}
      ≤ q ^ v' * Nat.card 𝒜 * (Ffib * Nat.card ℬ) := Nat.mul_le_mul_left _ hcardℬ
    _ = Ffib * (q ^ v' * (Nat.card 𝒜 * Nat.card ℬ)) := by ring
    _ ≤ Ffib * qBinom q v' (n - d) ^ 2 := Nat.mul_le_mul_left _ hsimpl

private lemma ihringer_pointDeg_le_sq_mul
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {n : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ Nat.card F)
    (hW : Module.finrank F W = 2 * n) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hge : 3 * qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (2 * n - 2) (n - 2) ≤ Nat.card 𝒞)
    {P : Submodule F W} (hP : Module.finrank F P = 1) :
    Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤
      Nat.card F ^ 2 * qBinom (Nat.card F) (2 * n - 2) (n - 2) := by
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  set q := Nat.card F
  set Sa := qBinom q (2 * n - 2) (n - 2)
  set M := qBinom q n 1 * Sa
  set N := qBinom q (2 * n - 1) (n - 1)
  have hd_triv : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ M := by
    have hexB : ∃ B₀ ∈ 𝒞, ¬ P ≤ B₀ := by
      by_contra hall; push Not at hall; exact hnoP ⟨P, hP, hall⟩
    obtain ⟨B₀, hB₀, hPB₀⟩ := hexB
    have hpt := pointDeg_le_qBinom_mul_lineDeg hP hB₀ hPB₀ hinter fun L hL _ ↦ by
      let g : {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} →
          {A : Submodule F W // L ≤ A ∧ A ≤ (⊤ : Submodule F W) ∧
            Module.finrank F A = Module.finrank F L + (n - 2)} :=
        fun x ↦ ⟨x.1, x.2.2, le_top, by rw [hdim x.1 x.2.1, hL]; omega⟩
      have hle := Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      rwa [Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (n - 2), finrank_top, hW,
        hL] at hle
    rwa [hdim B₀ hB₀] at hpt
  have hsplit := natCard_split_point 𝒞 hP
  have hdisj_ge : 2 * M ≤ Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B P} := by
    have : 3 * M ≤ Nat.card 𝒞 := by simpa [M, mul_assoc] using hge
    omega
  have hfib : ∀ U : Submodule F W, P ≤ U → Module.finrank F U = n + 1 →
      Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} ≤ qBinom q (n + 1) 1 := fun U _ hU ↦ by
    let g : {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} →
        {B : Submodule F W // B ≤ U ∧ Module.finrank F B = n} :=
      fun x ↦ ⟨x.1, x.2.2, hdim x.1 x.2.1⟩
    have hle := Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Submodule.natCard_le_and_finrank_eq U n, hU] at hle
    have hsym := qBinom_symm q (by omega : 1 ≤ n + 1)
    rw [show n + 1 - 1 = n by omega] at hsym
    exact hle.trans_eq hsym
  have h1 : q ^ (2 * n - 1) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} * (2 * M) ≤
      qBinom q (n + 1) 1 * N ^ 2 :=
    (Nat.mul_le_mul_left _ hdisj_ge).trans
      (hoffman_quot_subspace_bound (d := 1) le_rfl (by omega) hW hdim hinter hP hfib)
  have h64 := sixtyfour_mul_qBinom_sq_le hq hn
  have h34 := three_mul_qBinom_one_le_four_mul_pow (m := n + 1) hq (by omega)
  rw [show n + 1 - 1 = n by omega] at h34
  have hq1 : q ^ (n - 1) ≤ qBinom q n 1 := pow_pred_le_qBinom_one (by omega)
  have hpowL : q ^ (2 * n - 1) * q ^ (n - 1) = q ^ (3 * n - 2) := by
    rw [← pow_add, show 2 * n - 1 + (n - 1) = 3 * n - 2 by omega]
  have hpowR : q ^ n * q ^ (2 * n) = q ^ (3 * n - 2) * q ^ 2 := by
    rw [← pow_add, ← pow_add, show n + 2 * n = 3 * n - 2 + 2 by omega]
  have hpos : 0 < q ^ (3 * n - 2) * Sa :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos q (by omega))
  have h384 : 384 * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ 324 * q ^ 2 * Sa := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (q ^ (3 * n - 2) * Sa) * (384 * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A})
        = 192 * (q ^ (2 * n - 1) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} *
            (2 * (q ^ (n - 1) * Sa))) := by rw [← hpowL]; ring
      _ ≤ 192 * (q ^ (2 * n - 1) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} * (2 * M)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq1)))
      _ ≤ 192 * (qBinom q (n + 1) 1 * N ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (3 * qBinom q (n + 1) 1) * (64 * N ^ 2) := by ring
      _ ≤ (4 * q ^ n) * (81 * q ^ (2 * n) * Sa ^ 2) := Nat.mul_le_mul h34 h64
      _ = 324 * (q ^ n * q ^ (2 * n)) * Sa ^ 2 := by ring
      _ = (q ^ (3 * n - 2) * Sa) * (324 * q ^ 2 * Sa) := by rw [hpowR]; ring
  nlinarith

private lemma ihringer_no_blocking_sub_two
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {n : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ Nat.card F)
    (hW : Module.finrank F W = 2 * n) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hge : 3 * qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (2 * n - 2) (n - 2) ≤ Nat.card 𝒞)
    {K : Submodule F W} (hK : Module.finrank F K = n - 2) :
    ∃ B ∈ 𝒞, Disjoint B K := by
  by_contra hall
  push Not at hall
  set q := Nat.card F
  set Sa := qBinom q (2 * n - 2) (n - 2)
  have hle := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒞) (K := K) (D := q ^ 2 * Sa) hall
    fun P hP _ ↦ ihringer_pointDeg_le_sq_mul hn hq hW hdim hinter hnoP hge hP
  rw [hK] at hle
  change Nat.card 𝒞 ≤ qBinom q (n - 2) 1 * (q ^ 2 * Sa) at hle
  have hq2 : q ^ 2 * qBinom q (n - 2) 1 < qBinom q n 1 := by
    have hadd := qBinom_one_right_add q 2 (n - 2)
    rw [show 2 + (n - 2) = n by omega, qBinom_two_one] at hadd; omega
  have hlt : qBinom q (n - 2) 1 * (q ^ 2 * Sa) < qBinom q n 1 * Sa := calc
    qBinom q (n - 2) 1 * (q ^ 2 * Sa) = (q ^ 2 * qBinom q (n - 2) 1) * Sa := by ring
    _ < qBinom q n 1 * Sa := Nat.mul_lt_mul_of_pos_right hq2 (Nat.qBinom_pos q (by omega))
  have : 3 * (qBinom q n 1 * Sa) ≤ Nat.card 𝒞 := by simpa [mul_assoc] using hge
  omega

private lemma ihringer_refined_pointDeg_bound
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {n : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ Nat.card F)
    (hW : Module.finrank F W = 2 * n) {𝒞 : Set (Submodule F W)}
    (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hnoP : ¬ ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A)
    (hnoH : ¬ ∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H)
    (hge : 3 * qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (2 * n - 2) (n - 2) ≤ Nat.card 𝒞)
    {P : Submodule F W} (hP : Module.finrank F P = 1) :
    2 * Nat.card F ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤
      qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (n + 1) 1 *
        qBinom (Nat.card F) (2 * n - 2) (n - 2) := by
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  set q := Nat.card F
  set Sa := qBinom q (2 * n - 2) (n - 2)
  set M := qBinom q n 1 * Sa
  let 𝒞' : Set (Submodule F (Module.Dual F W)) := Submodule.dualAnnihilator '' 𝒞
  obtain ⟨hW', hdim', hinter', hnoP', _, hcard'⟩ :=
    dualAnnihilator_evenDim_props (by omega) hW hdim hinter hnoP hnoH
  have hge' : 3 * qBinom q n 1 * Sa ≤ Nat.card 𝒞' := by rwa [hcard']
  have hfib_L : ∀ V₂ : Submodule F W, Module.finrank F V₂ = n + 2 →
      Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ V₂} ≤ qBinom q (n + 1) 1 * qBinom q n 1 := by
    intro V₂ hV₂
    have hKdim : Module.finrank F V₂.dualAnnihilator = n - 2 := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq V₂; omega
    obtain ⟨_, ⟨B₀, hB₀, rfl⟩, hdisj⟩ :=
      ihringer_no_blocking_sub_two hn hq hW' hdim' hinter' hnoP' hge' hKdim
    have htop : V₂ ⊔ B₀ = ⊤ := Submodule.dualAnnihilator_eq_bot_iff.mp
      (by rw [Submodule.dualAnnihilator_sup_eq]; exact disjoint_iff.mp hdisj.symm)
    have hM0dim : Module.finrank F ↥(V₂ ⊓ B₀) = 2 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq V₂ B₀
      rw [htop, finrank_top, hW, hV₂, hdim B₀ hB₀] at hg; omega
    let 𝒮 : Set (Submodule F W) := {B | B ∈ 𝒞 ∧ B ≤ V₂}
    have hmeet : ∀ B ∈ 𝒮, ¬ Disjoint B (V₂ ⊓ B₀) := fun B hB hd ↦
      hinter B hB.1 B₀ hB₀ (disjoint_iff.mpr (by
        rw [show B ⊓ B₀ = B ⊓ (V₂ ⊓ B₀) by
          rw [← inf_assoc, inf_eq_left.mpr hB.2], disjoint_iff.mp hd]))
    have hbound := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒮) (K := V₂ ⊓ B₀)
      (D := qBinom q (n + 1) 2) hmeet fun Q hQ hQle ↦ by
        let g : {B : Submodule F W // B ∈ 𝒮 ∧ Q ≤ B} →
            {B : Submodule F W // Q ≤ B ∧ B ≤ V₂ ∧
              Module.finrank F B = Module.finrank F Q + (n - 1)} :=
          fun x ↦ ⟨x.1, x.2.2, x.2.1.2, by rw [hdim x.1 x.2.1.1, hQ]; omega⟩
        have hle := Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        rw [Submodule.natCard_le_and_le_and_finrank_eq (hQle.trans inf_le_left) (n - 1), hV₂, hQ,
          show n + 2 - 1 = n + 1 by omega] at hle
        have hsym := qBinom_symm q (by omega : 2 ≤ n + 1)
        rw [show n + 1 - 2 = n - 1 by omega] at hsym; exact hle.trans_eq hsym
    rwa [hM0dim, qBinom_two_one, add_one_mul_qBinom_two_eq (by omega)] at hbound
  have hline : ∀ L : Submodule F W, Module.finrank F L = 2 →
      2 * q ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} ≤
        qBinom q (n + 1) 1 * Sa := fun L hL ↦ by
    have hmeet_le : Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ ¬ Disjoint B L} ≤ M := by
      let 𝒮 : Set (Submodule F W) := {B | B ∈ 𝒞 ∧ ¬ Disjoint B L}
      have hb := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒮) (K := L) (D := q ^ 2 * Sa)
        (fun _ hB ↦ hB.2) fun Q hQ _ ↦ by
          let g : {B : Submodule F W // B ∈ 𝒮 ∧ Q ≤ B} →
              {B : Submodule F W // B ∈ 𝒞 ∧ Q ≤ B} := fun x ↦ ⟨x.1, x.2.1.1, x.2.2⟩
          exact (Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans
            (ihringer_pointDeg_le_sq_mul hn hq hW hdim hinter hnoP hge hQ)
      rw [hL, qBinom_two_one] at hb
      have hq4 : (q + 1) * q ^ 2 ≤ qBinom q n 1 := by
        have h1 : qBinom q 4 1 ≤ qBinom q n 1 := by
          rw [qBinom_one_right, qBinom_one_right]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
        have h4 : qBinom q 4 1 = q ^ 3 + q ^ 2 + q + 1 := by
          rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_one]; ring
        nlinarith
      exact hb.trans (by
        calc (q + 1) * (q ^ 2 * Sa) = ((q + 1) * q ^ 2) * Sa := by ring
          _ ≤ qBinom q n 1 * Sa := Nat.mul_le_mul_right _ hq4)
    have hsplitL := natCard_split_prop 𝒞 (fun B ↦ Disjoint B L)
    have hdisj_ge : 2 * M ≤ Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B L} := by
      have : 3 * M ≤ Nat.card 𝒞 := by simpa [M, mul_assoc] using hge
      omega
    have hhoff := hoffman_quot_subspace_bound (d := 2) (by decide) (by omega) hW hdim hinter hL
      fun U _ hU ↦ hfib_L U hU
    have hMpos : 0 < M := Nat.mul_pos (Nat.qBinom_pos q (by omega)) (Nat.qBinom_pos q (by omega))
    apply Nat.le_of_mul_le_mul_left _ hMpos
    calc M * (2 * q ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A})
        = q ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} * (2 * M) := by ring
      _ ≤ q ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ L ≤ A} *
            Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B L} := Nat.mul_le_mul_left _ hdisj_ge
      _ ≤ qBinom q (n + 1) 1 * qBinom q n 1 * Sa ^ 2 := hhoff
      _ = M * (qBinom q (n + 1) 1 * Sa) := by simp only [M]; ring
  have hexB : ∃ B₀ ∈ 𝒞, ¬ P ≤ B₀ := by
    by_contra hall; push Not at hall; exact hnoP ⟨P, hP, hall⟩
  obtain ⟨B₀, hB₀, hPB₀⟩ := hexB
  have hpt := pointDeg_le_qBinom_mul_lineDeg
    (D₂ := qBinom q (n + 1) 1 * Sa / (2 * q ^ (2 * n - 2))) hP hB₀ hPB₀ hinter fun L hL _ ↦
      Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) |>.mpr
        (by rw [mul_comm]; exact hline L hL)
  rw [hdim B₀ hB₀] at hpt
  calc 2 * q ^ (2 * n - 2) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A}
      ≤ 2 * q ^ (2 * n - 2) * (qBinom q n 1 * (qBinom q (n + 1) 1 * Sa / (2 * q ^ (2 * n - 2)))) :=
        Nat.mul_le_mul_left _ hpt
    _ = qBinom q n 1 * (2 * q ^ (2 * n - 2) *
          (qBinom q (n + 1) 1 * Sa / (2 * q ^ (2 * n - 2)))) := by ring
    _ ≤ qBinom q n 1 * (qBinom q (n + 1) 1 * Sa) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = qBinom q n 1 * qBinom q (n + 1) 1 * Sa := by ring

/-- **Even-Dimensional Non-Star Hilton–Milner Bound in $\mathrm{PG}(2n - 1, q)$**
(Ihringer 2019, *Electron. J. Combin.* **26**, DOI `10.37236/7907`, Theorem 6):
for $n \ge 4$ and any finite field $F$ of order $q = \mathrm{Nat.card}\,F \ge 4$, every pairwise
non-disjoint family $\mathcal{C}$ of $n$-dimensional subspaces of a $2n$-dimensional $F$-vector
space $W$ either has a common $1$-subspace, lies inside a common $(2n - 1)$-subspace, or satisfies
$|\mathcal{C}| < 3 \binom{n}{1}_q \binom{2n - 2}{n - 2}_q$. -/
theorem ihringer_evenDim_hiltonMilner
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ Nat.card F) (hW : Module.finrank F W = 2 * n)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      (∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H) ∨
      Nat.card 𝒞 < 3 * qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (2 * n - 2) (n - 2) := by
  by_cases hP : ∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A
  · exact Or.inl hP
  by_cases hH : ∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H
  · exact Or.inr (Or.inl hH)
  right; right; by_contra hnotlt
  have hge : 3 * qBinom (Nat.card F) n 1 * qBinom (Nat.card F) (2 * n - 2) (n - 2) ≤ Nat.card 𝒞 :=
    Nat.le_of_not_lt hnotlt
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (fun U : Submodule F W ↦ (U : Set W)) SetLike.coe_injective
  have : Finite (Submodule F (Module.Dual F W)) :=
    let _ : Finite (Module.Dual F W) := Module.finite_of_finite F
    Finite.of_injective (fun U : Submodule F (Module.Dual F W) ↦ (U : Set (Module.Dual F W)))
      SetLike.coe_injective
  set q := Nat.card F
  set Sa := qBinom q (2 * n - 2) (n - 2)
  set M := qBinom q n 1 * Sa
  set N := qBinom q (2 * n - 1) (n - 1)
  have hgeM : 3 * M ≤ Nat.card 𝒞 := by rw [← mul_assoc]; exact hge
  let 𝒞' : Set (Submodule F (Module.Dual F W)) := Submodule.dualAnnihilator '' 𝒞
  obtain ⟨hW', hdim', hinter', hnoP', hnoH', hcard'⟩ :=
    dualAnnihilator_evenDim_props (by omega) hW hdim hinter hP hH
  have hinj : Function.Injective (Submodule.dualAnnihilator : Submodule F W → _) :=
    fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
  have hge' : 3 * qBinom q n 1 * Sa ≤ Nat.card 𝒞' := by rwa [hcard']
  set D1new := qBinom q n 1 * qBinom q (n + 1) 1 * Sa / (2 * q ^ (2 * n - 2))
  have hpt_new : ∀ P : Submodule F W, Module.finrank F P = 1 →
      Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ D1new := fun P hPdim ↦
    Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) |>.mpr
      (by rw [mul_comm]; exact ihringer_refined_pointDeg_bound hn hq hW hdim hinter hP hH hge hPdim)
  have hpt'_new : ∀ P' : Submodule F (Module.Dual F W), Module.finrank F P' = 1 →
      Nat.card {U : Submodule F (Module.Dual F W) // U ∈ 𝒞' ∧ P' ≤ U} ≤ D1new := fun P' hP'dim ↦
    Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) |>.mpr (by
      rw [mul_comm]
      exact ihringer_refined_pointDeg_bound hn hq hW' hdim' hinter' hnoP' hnoH' hge' hP'dim)
  have hMpos : 0 < M := Nat.mul_pos (Nat.qBinom_pos q (by omega)) (Nat.qBinom_pos q (by omega))
  have hD1new_small : (qBinom q (n - 1) 1 + 1) * D1new < Nat.card 𝒞 := by
    have h34a := three_mul_qBinom_one_le_four_mul_pow (m := n + 1) hq (by omega)
    rw [show n + 1 - 1 = n by omega] at h34a
    have h34b := three_mul_qBinom_one_le_four_mul_pow (m := n - 1) hq (by omega)
    have hpow2 : 3 ≤ q ^ (n - 1 - 1) :=
      ((show 3 ≤ q by omega).trans_eq (pow_one q).symm).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow_eq : q ^ (n - 1 - 1) * q ^ n = q ^ (2 * n - 2) := by
      rw [← pow_add, show n - 1 - 1 + n = 2 * n - 2 by omega]
    have hprod : (qBinom q (n - 1) 1 + 1) * qBinom q (n + 1) 1 < 6 * q ^ (2 * n - 2) := by
      have h9 : 9 * ((qBinom q (n - 1) 1 + 1) * qBinom q (n + 1) 1) ≤ 20 * q ^ (2 * n - 2) := calc
        9 * ((qBinom q (n - 1) 1 + 1) * qBinom q (n + 1) 1)
            = (3 * (qBinom q (n - 1) 1 + 1)) * (3 * qBinom q (n + 1) 1) := by ring
          _ ≤ (5 * q ^ (n - 1 - 1)) * (4 * q ^ n) := Nat.mul_le_mul (by omega) h34a
          _ = 20 * (q ^ (n - 1 - 1) * q ^ n) := by ring
          _ = 20 * q ^ (2 * n - 2) := by rw [hpow_eq]
      have : 0 < q ^ (2 * n - 2) := Nat.pow_pos (by omega); omega
    exact Nat.lt_of_mul_lt_mul_left (calc
      2 * q ^ (2 * n - 2) * ((qBinom q (n - 1) 1 + 1) * D1new)
          = (qBinom q (n - 1) 1 + 1) * (2 * q ^ (2 * n - 2) * D1new) := by ring
        _ ≤ (qBinom q (n - 1) 1 + 1) * (qBinom q n 1 * qBinom q (n + 1) 1 * Sa) :=
            Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ = ((qBinom q (n - 1) 1 + 1) * qBinom q (n + 1) 1) * M := by simp only [M]; ring
        _ < (6 * q ^ (2 * n - 2)) * M := Nat.mul_lt_mul_of_pos_right hprod hMpos
        _ = 2 * q ^ (2 * n - 2) * (3 * M) := by ring
        _ ≤ 2 * q ^ (2 * n - 2) * Nat.card 𝒞 :=
            Nat.mul_le_mul_left _ (by simpa [M, mul_assoc] using hge))
  have hfib_U : ∀ U : Submodule F W, Module.finrank F U = n + 1 →
      Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} ≤ qBinom q (n - 1) 1 := by
    intro U hU; by_contra hnotle
    have hgt : qBinom q (n - 1) 1 < Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ B ≤ U} :=
      Nat.lt_of_not_ge hnotle
    have hUann : Module.finrank F U.dualAnnihilator = n - 1 := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq U; omega
    have hinf_one : ∀ B ∈ 𝒞, U ⊔ B = ⊤ → Module.finrank F ↥(U ⊓ B) = 1 ∧
        ∀ A ∈ 𝒞, A ≤ U → U ⊓ B ≤ A := fun B hB hUB ↦ by
      have hdim1 : Module.finrank F ↥(U ⊓ B) = 1 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq U B
        rw [hUB, finrank_top, hW, hU, hdim B hB] at hg; omega
      refine ⟨hdim1, fun A hA hAU ↦ ?_⟩
      have hpos : 0 < Module.finrank F ↥(A ⊓ B) := Nat.pos_of_ne_zero fun h0 ↦
        hinter A hA B hB (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0))
      have hle1 : A ⊓ B ≤ U ⊓ B := inf_le_inf_right B hAU
      have heq : A ⊓ B = U ⊓ B := Submodule.eq_of_le_of_finrank_eq hle1
        (by have := Submodule.finrank_mono hle1; omega)
      exact heq ▸ inf_le_left
    by_cases hexB0 : ∃ B₀ ∈ 𝒞, U ⊔ B₀ = ⊤
    · obtain ⟨B₀, hB₀, hUB₀⟩ := hexB0
      obtain ⟨hP0dim, hP0_all⟩ := hinf_one B₀ hB₀ hUB₀
      let P₀ : Submodule F W := U ⊓ B₀
      have hnot_top : ∀ B ∈ 𝒞, ¬ P₀ ≤ B → ¬ Disjoint B.dualAnnihilator U.dualAnnihilator := by
        intro B hB hP0B hdisj
        have hUB : U ⊔ B = ⊤ := Submodule.dualAnnihilator_eq_bot_iff.mp
          (by rw [Submodule.dualAnnihilator_sup_eq]; exact disjoint_iff.mp hdisj.symm)
        obtain ⟨hQdim, hQ_all⟩ := hinf_one B hB hUB
        have hdisjP0Q : Disjoint P₀ (U ⊓ B) :=
          disjoint_of_finrank_one_not_le hP0dim fun hle ↦ hP0B (hle.trans inf_le_right)
        let L₀ : Submodule F W := P₀ ⊔ (U ⊓ B)
        have hL0dim : Module.finrank F L₀ = 2 := by
          have hg := Submodule.finrank_sup_add_finrank_inf_eq P₀ (U ⊓ B)
          rw [hdisjP0Q.eq_bot, finrank_bot, hP0dim, hQdim] at hg; omega
        let g : {A : Submodule F W // A ∈ 𝒞 ∧ A ≤ U} →
            {A : Submodule F W // L₀ ≤ A ∧ A ≤ U ∧
              Module.finrank F A = Module.finrank F L₀ + (n - 2)} :=
          fun x ↦ ⟨x.1, sup_le (hP0_all x.1 x.2.1 x.2.2) (hQ_all x.1 x.2.1 x.2.2), x.2.2,
            by rw [hdim x.1 x.2.1, hL0dim]; omega⟩
        have hle := Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        rw [Submodule.natCard_le_and_le_and_finrank_eq (sup_le inf_le_left inf_le_left) (n - 2),
          hU, hL0dim, show n + 1 - 2 = n - 1 by omega] at hle
        have hsym := qBinom_symm q (by omega : 1 ≤ n - 1)
        rw [show n - 1 - 1 = n - 2 by omega] at hsym
        have := hle.trans_eq hsym; omega
      let 𝒮 : Set (Submodule F W) := {B | B ∈ 𝒞 ∧ ¬ P₀ ≤ B}
      let 𝒮' : Set (Submodule F (Module.Dual F W)) := Submodule.dualAnnihilator '' 𝒮
      have hcard_notP0 : Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ ¬ P₀ ≤ B} ≤
          qBinom q (n - 1) 1 * D1new := by
        change Nat.card 𝒮 ≤ _
        rw [(Nat.card_image_of_injective hinj 𝒮).symm]
        have hb := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒮') (K := U.dualAnnihilator)
          (D := D1new) (by rintro _ ⟨B, ⟨hB, hP0B⟩, rfl⟩; exact hnot_top B hB hP0B)
          fun P' hP' _ ↦ by
            let g : {V : Submodule F (Module.Dual F W) // V ∈ 𝒮' ∧ P' ≤ V} →
                {V : Submodule F (Module.Dual F W) // V ∈ 𝒞' ∧ P' ≤ V} :=
              fun x ↦ ⟨x.1, by rcases x.2.1 with ⟨B, ⟨hB, _⟩, hx⟩; exact ⟨B, hB, hx⟩, x.2.2⟩
            exact (Nat.card_le_card_of_injective g fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans
              (hpt'_new P' hP')
        rwa [hUann] at hb
      have hsplitP0 := natCard_split_prop 𝒞 (fun A ↦ P₀ ≤ A)
      have hleC : Nat.card 𝒞 ≤ (qBinom q (n - 1) 1 + 1) * D1new := calc
        Nat.card 𝒞 = Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P₀ ≤ A} +
            Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ ¬ P₀ ≤ B} := hsplitP0.symm
        _ ≤ D1new + qBinom q (n - 1) 1 * D1new := Nat.add_le_add (hpt_new P₀ hP0dim) hcard_notP0
        _ = (qBinom q (n - 1) 1 + 1) * D1new := by ring
      omega
    · push Not at hexB0
      have hb := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒞') (K := U.dualAnnihilator)
        (D := D1new) (by
          rintro _ ⟨B, hB, rfl⟩ hdisj
          exact hexB0 B hB (Submodule.dualAnnihilator_eq_bot_iff.mp
            (by rw [Submodule.dualAnnihilator_sup_eq]; exact disjoint_iff.mp hdisj.symm)))
        fun P' hP' _ ↦ hpt'_new P' hP'
      rw [hcard', hUann] at hb
      change Nat.card 𝒞 ≤ qBinom q (n - 1) 1 * D1new at hb
      exact absurd (hb.trans (Nat.mul_le_mul_right D1new (Nat.le_add_right _ 1)))
        (not_le.mpr hD1new_small)
  have hfinal_pt : ∀ P : Submodule F W, Module.finrank F P = 1 →
      q ^ (2 * n - 1) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} * (2 * M) ≤
        qBinom q (n - 1) 1 * N ^ 2 := fun P hPdim ↦ by
    have hd_le : Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} ≤ M :=
      (ihringer_pointDeg_le_sq_mul hn hq hW hdim hinter hP hge hPdim).trans
        (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) (by omega)).trans
          (pow_pred_le_qBinom_one (by omega))))
    have hsplit := natCard_split_point 𝒞 hPdim
    have hdisj_ge : 2 * M ≤ Nat.card {B : Submodule F W // B ∈ 𝒞 ∧ Disjoint B P} := by omega
    exact (Nat.mul_le_mul_left _ hdisj_ge).trans
      (hoffman_quot_subspace_bound (d := 1) le_rfl (by omega) hW hdim hinter hPdim
        fun U _ hU ↦ hfib_U U hU)
  obtain ⟨A₀, hA₀⟩ := (Nat.card_pos_iff.mp (lt_of_lt_of_le (by omega : 0 < 3 * M) hgeM)).1
  set Dfin := qBinom q (n - 1) 1 * N ^ 2 / (q ^ (2 * n - 1) * (2 * M))
  have hC_le : Nat.card 𝒞 ≤ qBinom q n 1 * Dfin := by
    have hb := natCard_le_qBinom_mul_of_not_disjoint (𝒮 := 𝒞) (K := A₀) (D := Dfin)
      (fun A hA ↦ hinter A hA A₀ hA₀) fun P hPdim _ ↦
        Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) |>.mpr (by
          calc Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} * (q ^ (2 * n - 1) * (2 * M))
              = q ^ (2 * n - 1) * Nat.card {A : Submodule F W // A ∈ 𝒞 ∧ P ≤ A} * (2 * M) := by
                ring
            _ ≤ qBinom q (n - 1) 1 * N ^ 2 := hfinal_pt P hPdim)
    rwa [hdim A₀ hA₀] at hb
  have hpow : q ^ (2 * n) = q ^ (2 * n - 1) * q := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ]
  have hle_final : 384 * qBinom q n 1 ≤ 81 * q * qBinom q (n - 1) 1 := by
    have hpos : 0 < q ^ (2 * n - 1) * M * Sa :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) hMpos) (Nat.qBinom_pos q (by omega))
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (q ^ (2 * n - 1) * M * Sa) * (384 * qBinom q n 1)
        = 64 * (q ^ (2 * n - 1) * (2 * M) * (3 * M)) := by simp only [M]; ring
      _ ≤ 64 * (q ^ (2 * n - 1) * (2 * M) * Nat.card 𝒞) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgeM)
      _ ≤ 64 * (q ^ (2 * n - 1) * (2 * M) * (qBinom q n 1 * Dfin)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC_le)
      _ = 64 * qBinom q n 1 * (q ^ (2 * n - 1) * (2 * M) * Dfin) := by ring
      _ ≤ 64 * qBinom q n 1 * (qBinom q (n - 1) 1 * N ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = qBinom q n 1 * qBinom q (n - 1) 1 * (64 * N ^ 2) := by ring
      _ ≤ qBinom q n 1 * qBinom q (n - 1) 1 * (81 * q ^ (2 * n) * Sa ^ 2) :=
            Nat.mul_le_mul_left _ (sixtyfour_mul_qBinom_sq_le hq hn)
      _ = (q ^ (2 * n - 1) * M * Sa) * (81 * q * qBinom q (n - 1) 1) := by
            rw [hpow]; simp only [M]; ring
  have hrec : qBinom q n 1 = q * qBinom q (n - 1) 1 + 1 := by
    have h := qBinom_one_right_add q 1 (n - 1)
    rwa [show 1 + (n - 1) = n by omega, pow_one, qBinom_self] at h
  have hq1pos : 0 < qBinom q (n - 1) 1 := Nat.qBinom_pos q (by omega)
  nlinarith

end MainTheorems

/-! ### 2. Odd-Dimensional, Projective Dual, and Unified Stability Corollaries -/

section Corollaries

/-- **Odd-Dimensional Hilton–Milner Theorem in $\mathrm{PG}(2n, q)$**: specialization of
`Submodule.blokhuis_subspace_hiltonMilner` to $\dim_F V = 2n + 1$ ($n \ge 2$, $|F| \ge 3$),
matching the sharp cardinality of
`PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily`. -/
theorem blokhuis_subspace_hiltonMilner_oddDim
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      Nat.card 𝒞 ≤
        qBinom (Nat.card F) (2 * n) (n - 1) -
          Nat.card F ^ (n * (n - 1)) * qBinom (Nat.card F) n 1 +
          Nat.card F ^ n := by
  have h := blokhuis_subspace_hiltonMilner hn (by omega : 2 * n + 1 ≤ Module.finrank F V)
    hq hdim hinter
  have hsymm : qBinom (Nat.card F) n (n - 1) = qBinom (Nat.card F) n 1 := by
    rw [← qBinom_symm (Nat.card F) (by omega : 1 ≤ n)]
  simpa [hV, show 2 * n + 1 - 1 = 2 * n by omega,
    show 2 * n + 1 - n - 1 = n by omega, hsymm] using h

/-- **Projective Dual Hilton–Milner Theorem in $\mathrm{PG}(2n, q)$**: for $n \ge 2$, $|F| \ge 3$,
$\dim_F V = 2n + 1$, and any family $\mathcal{D}$ of $(n + 1)$-subspaces of $V$ whose pairwise
joins are proper ($B_1 \sqcup B_2 \ne \top$), either all members of $\mathcal{D}$ lie in a common
$2n$-dimensional hyperplane $H$, or
$|\mathcal{D}| \le \binom{2n}{n - 1}_q - q^{n(n - 1)} \binom{n}{1}_q + q^n$. -/
theorem blokhuis_subspace_hiltonMilner_dual
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    {𝒟 : Set (Submodule F V)} (hdim : ∀ B ∈ 𝒟, Module.finrank F B = n + 1)
    (hsup : ∀ B₁ ∈ 𝒟, ∀ B₂ ∈ 𝒟, B₁ ⊔ B₂ ≠ ⊤) :
    (∃ H : Submodule F V, Module.finrank F H = 2 * n ∧ ∀ B ∈ 𝒟, B ≤ H) ∨
      Nat.card 𝒟 ≤
        qBinom (Nat.card F) (2 * n) (n - 1) -
          Nat.card F ^ (n * (n - 1)) * qBinom (Nat.card F) n 1 +
          Nat.card F ^ n := by
  let 𝒞 : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' 𝒟
  have hVdual : Module.finrank F (Module.Dual F V) = 2 * n + 1 := by
    rw [Subspace.dual_finrank_eq, hV]
  have hdim' : ∀ A ∈ 𝒞, Module.finrank F A = n := by
    rintro A ⟨B, hB, rfl⟩
    have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq B
    have hBdim := hdim B hB
    omega
  have hinter' : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂ := by
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hdisj
    have hbot : (B₁ ⊔ B₂).dualAnnihilator = ⊥ := by
      rw [Submodule.dualAnnihilator_sup_eq]
      exact disjoint_iff.mp hdisj
    exact hsup B₁ hB₁ B₂ hB₂ (Submodule.dualAnnihilator_eq_bot_iff.mp hbot)
  rcases blokhuis_subspace_hiltonMilner_oddDim hn hq hVdual hdim' hinter' with
    ⟨P, hP, hallP⟩ | hcard
  · left
    refine ⟨P.dualCoannihilator, ?_, fun B hB ↦ ?_⟩
    · have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq P
      rw [Subspace.finrank_dualCoannihilator_eq]
      omega
    · exact (Submodule.dualAnnihilator_gc F V B P).mp (hallP B.dualAnnihilator ⟨B, hB, rfl⟩)
  · right
    have hinj : Function.Injective (Submodule.dualAnnihilator : Submodule F V → _) :=
      fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
    rwa [Nat.card_image_of_injective hinj] at hcard

/-- **Unified Sharp Even-Dimensional Hilton–Milner Theorem in $\mathrm{PG}(2n - 1, q)$**:
for all $n \ge 3$ and any finite field $F$ (requiring $|F| \ge 4$ when $n \ge 4$), every pairwise
non-disjoint family $\mathcal{C}$ of $n$-subspaces in a $2n$-dimensional space $W$ either lies
in a point star, lies in a hyperplane star, or satisfies
$|\mathcal{C}| \le \mathrm{ihringerBBSBound}(3, q)$ ($n = 3$) and
$|\mathcal{C}| < \mathrm{ihringerBBSBound}(n, q)$ ($n \ge 4$). -/
theorem evenDim_hiltonMilner_sharp
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ n → 4 ≤ Nat.card F) (hW : Module.finrank F W = 2 * n)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      (∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H) ∨
      (if n = 3 then Nat.card 𝒞 ≤ PaperLib.Combinatorics.SetFamily.ihringerBBSBound 3 (Nat.card F)
      else Nat.card 𝒞 < PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rcases blokhuisBrouwerSzonyi_evenDim_three (by simpa using hW) hdim hinter with
      hP | hH | hle
    · exact Or.inl hP
    · exact Or.inr (Or.inl hH)
    · right; right
      simpa [PaperLib.Combinatorics.SetFamily.ihringerBBSBound_three] using hle
  · have hne : n ≠ 3 := by omega
    rcases ihringer_evenDim_hiltonMilner hn4 (hq hn4) hW hdim hinter with
      hP | hH | hlt
    · exact Or.inl hP
    · exact Or.inr (Or.inl hH)
    · right; right
      simpa [hne, PaperLib.Combinatorics.SetFamily.ihringerBBSBound_of_four_le hn4] using hlt

/-- **Unified Even-Dimensional Hilton–Milner Bound in $\mathrm{PG}(2n - 1, q)$**: weak
inequality form of `Submodule.evenDim_hiltonMilner_sharp` against
`PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F)`. -/
theorem evenDim_hiltonMilner_le
    {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ n → 4 ≤ Nat.card F) (hW : Module.finrank F W = 2 * n)
    {𝒞 : Set (Submodule F W)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = n)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) :
    (∃ P : Submodule F W, Module.finrank F P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∨
      (∃ H : Submodule F W, Module.finrank F H = 2 * n - 1 ∧ ∀ A ∈ 𝒞, A ≤ H) ∨
      Nat.card 𝒞 ≤ PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) := by
  rcases evenDim_hiltonMilner_sharp hn hq hW hdim hinter with hP | hH | hcard
  · exact Or.inl hP
  · exact Or.inr (Or.inl hH)
  · right; right
    split_ifs at hcard with hn3
    · rwa [hn3]
    · exact le_of_lt hcard

end Corollaries

/-! ### 3. Hypothesis-Sharpness Witnesses -/

section StandardAxiomsBaseAndSharpness

open PaperLib.Combinatorics.SetFamily (hiltonMilnerSubspaceFamily
  mem_hiltonMilnerSubspaceFamily_iff hiltonMilnerSubspaceFamily_pairwise_not_disjoint
  not_exists_point_le_hiltonMilnerSubspaceFamily natCard_hiltonMilnerSubspaceFamily
  ihringerBBSBound ihringerBBSBound_three hyperplaneStar_pairwise_not_disjoint_and_natCard
  not_exists_point_le_hyperplaneStar)

/-- **Hypothesis-sharpness witness for `2 * k + 1 ≤ finrank F V`**: on $V = \mathbb{F}_3^6$
($k = 3$, $q = 3$, $\dim V = 6 < 7$), the hyperplane star $\{A \le H \mid \dim A = 3\}$ inside a
$5$-dimensional subspace $H$ is pairwise non-disjoint, admits no common $1$-subspace, and has
cardinality $1210 > 508 = \binom{5}{2}_3 - 3^6 \binom{2}{2}_3 + 3^3$. -/
theorem hyperplaneStar_exceeds_hiltonMilner_fin_six_zmod_three :
    ∃ (H : Submodule (ZMod 3) (Fin 6 → ZMod 3))
      (𝒞 : Set (Submodule (ZMod 3) (Fin 6 → ZMod 3))),
      Module.finrank (ZMod 3) H = 5 ∧
      𝒞 = {A : Submodule (ZMod 3) (Fin 6 → ZMod 3) |
        Module.finrank (ZMod 3) A = 3 ∧ A ≤ H} ∧
      (∀ A ∈ 𝒞, Module.finrank (ZMod 3) A = 3) ∧
      (∀ A ∈ 𝒞, A ≤ H) ∧
      (∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂) ∧
      ¬ (∃ P : Submodule (ZMod 3) (Fin 6 → ZMod 3),
          Module.finrank (ZMod 3) P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A) ∧
      Nat.card 𝒞 = 1210 ∧
      qBinom (Nat.card (ZMod 3)) (Module.finrank (ZMod 3) (Fin 6 → ZMod 3) - 1) (3 - 1) -
          Nat.card (ZMod 3) ^ (3 * (3 - 1)) *
            qBinom (Nat.card (ZMod 3)) (Module.finrank (ZMod 3) (Fin 6 → ZMod 3) - 3 - 1) (3 - 1) +
          Nat.card (ZMod 3) ^ 3 = 508 ∧
      508 < Nat.card 𝒞 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let emb : (Fin 5 → ZMod 3) →ₗ[ZMod 3] (Fin 6 → ZMod 3) :=
    { toFun := fun v i ↦ if h : i.1 < 5 then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i.1 < 5 <;> simp [h]
      map_smul' := fun c v ↦ by ext i; by_cases h : i.1 < 5 <;> simp [h] }
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    ext i
    simpa [emb, i.2] using congr_fun huv ⟨i.1, by omega⟩
  let H : Submodule (ZMod 3) (Fin 6 → ZMod 3) := LinearMap.range emb
  have hH : Module.finrank (ZMod 3) H = 5 := by
    have heq := (LinearEquiv.ofInjective emb hemb_inj).symm.finrank_eq
    simpa [Module.finrank_fin_fun] using heq
  let 𝒞 : Set (Submodule (ZMod 3) (Fin 6 → ZMod 3)) :=
    {A | Module.finrank (ZMod 3) A = 3 ∧ A ≤ H}
  obtain ⟨hinter, hcard⟩ :=
    hyperplaneStar_pairwise_not_disjoint_and_natCard (H := H) (n := 3) hH (by decide)
  have hnoP : ¬ ∃ P : Submodule (ZMod 3) (Fin 6 → ZMod 3),
      Module.finrank (ZMod 3) P = 1 ∧ ∀ A ∈ 𝒞, P ≤ A := by
    rintro ⟨P, hP, hall⟩
    exact not_exists_point_le_hyperplaneStar (H := H) (n := 3) hH (by decide)
      ⟨P, hP, fun A hA hAH ↦ hall A ⟨hA, hAH⟩⟩
  have hcard_eq : Nat.card 𝒞 = 1210 := by
    change Nat.card {A : Submodule (ZMod 3) (Fin 6 → ZMod 3) //
      Module.finrank (ZMod 3) A = 3 ∧ A ≤ H} = 1210
    rw [hcard, Nat.card_zmod]
    decide
  have hbound_eq :
      qBinom (Nat.card (ZMod 3)) (Module.finrank (ZMod 3) (Fin 6 → ZMod 3) - 1) (3 - 1) -
          Nat.card (ZMod 3) ^ (3 * (3 - 1)) *
            qBinom (Nat.card (ZMod 3)) (Module.finrank (ZMod 3) (Fin 6 → ZMod 3) - 3 - 1)
              (3 - 1) +
          Nat.card (ZMod 3) ^ 3 = 508 := by
    rw [Nat.card_zmod, Module.finrank_fin_fun]
    decide
  exact ⟨H, 𝒞, hH, rfl, fun _ hA ↦ hA.1, fun _ hA ↦ hA.2,
    fun A₁ h₁ A₂ h₂ ↦ hinter A₁ A₂ h₁.1 h₁.2 h₂.1 h₂.2,
    hnoP, hcard_eq, hbound_eq, by rw [hcard_eq]; decide⟩

/-- **Hypothesis-sharpness witness for `finrank F W = 6`**: on $V = \mathbb{F}_2^7$
($n = 3$, $q = 2$, $\dim V = 7 \ne 6$), the Hilton–Milner family
`PaperLib.Combinatorics.SetFamily.hiltonMilnerSubspaceFamily M P 3` is pairwise non-disjoint,
admits no common $1$-subspace and no common proper subspace of dimension $< 7$ (in particular no
common $5$-subspace or $6$-subspace), yet has cardinality $211 > 99 =
2^5 + 2\cdot 2^4 + 3\cdot 2^3 + 2\cdot 2^2 + 2 + 1$. -/
theorem hiltonMilnerSubspaceFamily_exceeds_bbs_fin_seven_zmod_two :
    ∃ (M P : Submodule (ZMod 2) (Fin 7 → ZMod 2)),
      P ≤ M ∧ Module.finrank (ZMod 2) P = 1 ∧ Module.finrank (ZMod 2) M = 4 ∧
      (∀ A ∈ hiltonMilnerSubspaceFamily M P 3, Module.finrank (ZMod 2) A = 3) ∧
      (∀ A₁ ∈ hiltonMilnerSubspaceFamily M P 3,
        ∀ A₂ ∈ hiltonMilnerSubspaceFamily M P 3, ¬ Disjoint A₁ A₂) ∧
      ¬ (∃ P' : Submodule (ZMod 2) (Fin 7 → ZMod 2),
          Module.finrank (ZMod 2) P' = 1 ∧
            ∀ A ∈ hiltonMilnerSubspaceFamily M P 3, P' ≤ A) ∧
      ¬ (∃ H : Submodule (ZMod 2) (Fin 7 → ZMod 2),
          Module.finrank (ZMod 2) H < 7 ∧
            ∀ A ∈ hiltonMilnerSubspaceFamily M P 3, A ≤ H) ∧
      Nat.card (hiltonMilnerSubspaceFamily M P 3) = 211 ∧
      ihringerBBSBound 3 (Nat.card (ZMod 2)) = 99 ∧
      ihringerBBSBound 3 (Nat.card (ZMod 2)) <
        Nat.card (hiltonMilnerSubspaceFamily M P 3) := by
  let emb : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) :=
    { toFun := fun v i ↦ if h : i.1 < 4 then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i.1 < 4 <;> simp [h]
      map_smul' := fun c v ↦ by ext i; by_cases h : i.1 < 4 <;> simp [h] }
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    ext i
    simpa [emb, i.2] using congr_fun huv ⟨i.1, by omega⟩
  let M : Submodule (ZMod 2) (Fin 7 → ZMod 2) := LinearMap.range emb
  let P : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
    Submodule.span (ZMod 2) {Pi.single (0 : Fin 7) (1 : ZMod 2)}
  have hPM : P ≤ M := by
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single (0 : Fin 4) 1, ?_⟩)
    ext i
    fin_cases i <;> simp [emb]
  have hP : Module.finrank (ZMod 2) P = 1 :=
    finrank_span_singleton fun h ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congr_fun h 0)
  have hM : Module.finrank (ZMod 2) M = 4 := by
    have heq := (LinearEquiv.ofInjective emb hemb_inj).symm.finrank_eq
    simpa [Module.finrank_fin_fun] using heq
  have hnoH : ¬ ∃ H : Submodule (ZMod 2) (Fin 7 → ZMod 2),
      Module.finrank (ZMod 2) H < 7 ∧ ∀ A ∈ hiltonMilnerSubspaceFamily M P 3, A ≤ H := by
    rintro ⟨H, hHlt, hallH⟩
    by_cases hMH : M ≤ H
    · have hnotTop : ¬ (⊤ : Submodule (ZMod 2) (Fin 7 → ZMod 2)) ≤ H := fun htop ↦ by
        have := Submodule.finrank_mono htop
        rw [finrank_top, Module.finrank_fin_fun] at this
        omega
      obtain ⟨x, -, hxH⟩ := IsConcreteLE.not_le_iff_exists.mp hnotTop
      obtain ⟨U, hPU, hUdim, -⟩ :=
        Submodule.exists_le_and_finrank_eq_and_disjoint (P := P.comap M.subtype)
          (A := (⊥ : Submodule (ZMod 2) M)) (r := 2) disjoint_bot_left
          (by rw [(comapSubtypeEquivOfLe hPM).finrank_eq, hP]; decide)
          (by rw [finrank_bot, hM]; decide)
      let A₂ : Submodule (ZMod 2) (Fin 7 → ZMod 2) := U.map M.subtype
      have hA₂M : A₂ ≤ M := map_subtype_le M U
      have hA₂dim : Module.finrank (ZMod 2) A₂ = 2 :=
        (equivMapOfInjective M.subtype M.injective_subtype U).symm.finrank_eq.trans hUdim
      have hPA₂ : P ≤ A₂ := by
        intro v hv
        exact ⟨⟨v, hPM hv⟩, hPU hv, rfl⟩
      have hxA₂ : x ∉ A₂ := fun hx ↦ hxH (hMH (hA₂M hx))
      let A : Submodule (ZMod 2) (Fin 7 → ZMod 2) := A₂ ⊔ (ZMod 2 ∙ x)
      have hAdim : Module.finrank (ZMod 2) A = 3 := by
        rw [finrank_sup_span_singleton hxA₂, hA₂dim]
      have hPA : P ≤ A := hPA₂.trans le_sup_left
      have hAM_dim : 2 ≤ Module.finrank (ZMod 2) ↥(A ⊓ M) := by
        have hle : A₂ ≤ A ⊓ M := le_inf le_sup_left hA₂M
        exact hA₂dim.symm.trans_le (Submodule.finrank_mono hle)
      have hAmem : A ∈ hiltonMilnerSubspaceFamily M P 3 :=
        mem_hiltonMilnerSubspaceFamily_iff.mpr ⟨hAdim, Or.inl ⟨hPA, hAM_dim⟩⟩
      exact hxH (hallH A hAmem (mem_sup_right (mem_span_singleton_self x)))
    · obtain ⟨m, hmM, hmH⟩ := IsConcreteLE.not_le_iff_exists.mp hMH
      have hm0 : m ≠ 0 := fun h0 ↦ hmH (h0 ▸ H.zero_mem)
      let Q : Submodule (ZMod 2) M := (ZMod 2 ∙ m).comap M.subtype
      have hQdim : Module.finrank (ZMod 2) Q = 1 := by
        have hm_le : ZMod 2 ∙ m ≤ M := span_le.mpr (Set.singleton_subset_iff.mpr hmM)
        exact (comapSubtypeEquivOfLe hm_le).finrank_eq.trans (finrank_span_singleton hm0)
      obtain ⟨U, hQU, hUdim, -⟩ :=
        Submodule.exists_le_and_finrank_eq_and_disjoint (P := Q)
          (A := (⊥ : Submodule (ZMod 2) M)) (r := 3) disjoint_bot_left
          (by rw [hQdim]; decide) (by rw [finrank_bot, hM]; decide)
      let A : Submodule (ZMod 2) (Fin 7 → ZMod 2) := U.map M.subtype
      have hAM : A ≤ M := map_subtype_le M U
      have hAdim : Module.finrank (ZMod 2) A = 3 :=
        (equivMapOfInjective M.subtype M.injective_subtype U).symm.finrank_eq.trans hUdim
      have hmA : m ∈ A := ⟨⟨m, hmM⟩, hQU (mem_span_singleton_self m), rfl⟩
      exact hmH (hallH A (mem_hiltonMilnerSubspaceFamily_iff.mpr ⟨hAdim, Or.inr hAM⟩) hmA)
  have hcard : Nat.card (hiltonMilnerSubspaceFamily M P 3) = 211 := by
    have h := natCard_hiltonMilnerSubspaceFamily (F := ZMod 2) (V := Fin 7 → ZMod 2)
      (M := M) (P := P) (n := 3) (by rw [Module.finrank_fin_fun]) hPM hP hM (by decide)
    rw [Nat.card_zmod] at h
    rw [h]
    decide
  have hbbs : ihringerBBSBound 3 (Nat.card (ZMod 2)) = 99 := by
    rw [Nat.card_zmod, ihringerBBSBound_three]
    decide
  exact ⟨M, P, hPM, hP, hM, fun _ hA ↦ (mem_hiltonMilnerSubspaceFamily_iff.mp hA).1,
    fun _ h₁ _ h₂ ↦ hiltonMilnerSubspaceFamily_pairwise_not_disjoint hP hM (by decide) h₁ h₂,
    not_exists_point_le_hiltonMilnerSubspaceFamily hM, hnoH, hcard, hbbs, by omega⟩

end StandardAxiomsBaseAndSharpness

end Submodule

end
