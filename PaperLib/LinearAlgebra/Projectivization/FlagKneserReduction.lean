/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
public import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic

import PaperLib.LinearAlgebra.Projectivization.FlagKneserColoring
import PaperLib.LinearAlgebra.Projectivization.FlagKneserStability

/-!
# Flag Kneser Chromatic Reduction and Exact Small-Rank Evaluations

This module proves the D'haeseleer–Metsch–Werner chromatic number reduction from maximal coclique
classification to exact chromatic number for the central subspace flag Kneser graph
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` ($\dim_F V = 2n + 1$):

1. **Classification predicate (`PaperLib.Submodule`)**:
   - `PaperLib.Submodule.IsFlagCocliqueClassified`: three-way stability classification (canonical
     hyperplane-centered / point-centered extremal structures, bounded non-star deviations
     governed by `PaperLib.Combinatorics.SetFamily.ihringerBBSBound`, or $O(q^{n^2 + n - 2})$ small
     cocliques), paired with `PaperLib.Submodule.isFlagCocliqueClassified_iff`.
2. **D'haeseleer–Metsch–Werner chromatic reduction & universe-polymorphic corollary
   (`PaperLib.SimpleGraph`)**:
   - `PaperLib.SimpleGraph.dhaeseleerMetschWerner_flagKneser_chromaticNumber`: proves that for
     $n \ge 3$, $q_0 \ge 4$, and $C \in \mathbb{N}$, whenever every maximal coclique $\mathcal{F}$
     of `subspaceFlagKneserGraph F V n (n + 1)` over all finite fields $F$ of order $q \ge q_0$
     and all $(2n + 1)$-dimensional $F$-vector spaces $V$ satisfies
     `PaperLib.Submodule.IsFlagCocliqueClassified n C ℱ`, the chromatic number equals
     $\binom{n + 2}{1}_q - q$ for all sufficiently large finite fields $F$.
   - `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_eq_of_classified`:
     universe-polymorphic corollary transporting the equality across arbitrary universes
     $V : \mathrm{Type}\,v$.
3. **Unconditional base cases & hypothesis sharpness**:
   - `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_zero_eq_one`: exact evaluation
     $\chi = 1 = \binom{2}{1}_q - q$ for $n = 0$ ($\dim_F V = 1$).
   - `PaperLib.SimpleGraph.natCard_isIndepSet_subspaceFlagKneserGraph_one_le`: unconditional sharp
     independence-number bound $|\mathcal{F}| \le 2q + 1$ for point–line flags of
     $\mathrm{PG}(2, F)$ over finite division rings $F$.
   - `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_eq_five`:
     exact base-case chromatic evaluation $\chi = 5 = \binom{3}{1}_2 - 2$ for the Fano flag Kneser
     graph ($n = 1$, $q = 2$).
   - `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_even_dim_ne`: sharpness of
     $\dim_F V = 2n + 1$, showing that for $n \ge 1$ and $\dim_F W = 2n$, the flag Kneser graph is
     nonempty and edgeless with chromatic number $1 \ne \binom{n + 2}{1}_q - q$.

## Main definitions

- `PaperLib.Submodule.IsFlagCocliqueClassified`

## Main results

- `PaperLib.Submodule.isFlagCocliqueClassified_iff`
- `PaperLib.SimpleGraph.dhaeseleerMetschWerner_flagKneser_chromaticNumber`
- `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_eq_of_classified`
- `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_zero_eq_one`
- `PaperLib.SimpleGraph.natCard_isIndepSet_subspaceFlagKneserGraph_one_le`
- `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_eq_five`
- `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_even_dim_ne`

## References

- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of some generalized Kneser
  graphs*, J. Combin. Des. **31** (2023), doi:10.1002/jcd.21875.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of two generalized Kneser
  graphs*, European J. Combin. **101** (2022), 103474, doi:10.1016/j.ejc.2021.103474.
- R. C. Bose and R. C. Burton, *A characterization of flat spaces in a finite geometry and the
  uniqueness of the Hamming and the MacDonald codes*, J. Combinatorial Theory **1** (1966), 96–104.
-/

public section

namespace PaperLib

namespace Submodule

/-- Structural stability classification for maximal cocliques $\mathcal{F}$ of the central
$(n, n+1)$-subspace flag Kneser graph in a $(2n + 1)$-dimensional vector space over a finite
division ring $F$ of order $q = \mathrm{Nat.card}\,F$: either $\mathcal{F}$ is one of the four
canonical hyperplane- or point-centered extremal families, or it contains all upper flags in a
hyperplane $H$ (or lower flags containing a point $P$) with at most
$\beta_{\mathrm{IBBS}}(n, q) q^n$ additional flags, or $|\mathcal{F}| \le C q^{n^2 + n - 2}$. -/
@[expose] def IsFlagCocliqueClassified {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (n C : ℕ) (ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1))) : Prop :=
  (∃ H P : _root_.Submodule F V,
      Module.finrank F H = 2 * n ∧ Module.finrank F P = 1 ∧ P ≤ H ∧
      ℱ = {f | f.upper ≤ H ∨ (P ≤ f.lower ∧ f.lower ≤ H)}) ∨
    (∃ H X : _root_.Submodule F V,
        Module.finrank F H = 2 * n ∧ Module.finrank F X = 2 * n - 1 ∧ X ≤ H ∧
        ℱ = {f | f.upper ≤ H ∨ (f.lower ≤ X ∧ f.lower ≤ H)}) ∨
    (∃ P H : _root_.Submodule F V,
        Module.finrank F P = 1 ∧ Module.finrank F H = 2 * n ∧ P ≤ H ∧
        ℱ = {f | P ≤ f.lower ∨ (P ≤ f.upper ∧ f.upper ≤ H)}) ∨
    (∃ P L : _root_.Submodule F V,
        Module.finrank F P = 1 ∧ Module.finrank F L = 2 ∧ P ≤ L ∧
        ℱ = {f | P ≤ f.lower ∨ (P ≤ f.upper ∧ L ≤ f.upper)}) ∨
    (Nat.card ℱ ≤
        qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 +
          PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) * Nat.card F ^ n ∧
      ((∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧
          ∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ) ∨
        (∃ P : _root_.Submodule F V, Module.finrank F P = 1 ∧
          ∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ))) ∨
    Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2)

/-- Characterization of `PaperLib.Submodule.IsFlagCocliqueClassified`. -/
theorem isFlagCocliqueClassified_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n C : ℕ} {ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1))} :
    IsFlagCocliqueClassified n C ℱ ↔
      (∃ H P : _root_.Submodule F V,
          Module.finrank F H = 2 * n ∧ Module.finrank F P = 1 ∧ P ≤ H ∧
          ℱ = {f | f.upper ≤ H ∨ (P ≤ f.lower ∧ f.lower ≤ H)}) ∨
        (∃ H X : _root_.Submodule F V,
            Module.finrank F H = 2 * n ∧ Module.finrank F X = 2 * n - 1 ∧ X ≤ H ∧
            ℱ = {f | f.upper ≤ H ∨ (f.lower ≤ X ∧ f.lower ≤ H)}) ∨
        (∃ P H : _root_.Submodule F V,
            Module.finrank F P = 1 ∧ Module.finrank F H = 2 * n ∧ P ≤ H ∧
            ℱ = {f | P ≤ f.lower ∨ (P ≤ f.upper ∧ f.upper ≤ H)}) ∨
        (∃ P L : _root_.Submodule F V,
            Module.finrank F P = 1 ∧ Module.finrank F L = 2 ∧ P ≤ L ∧
            ℱ = {f | P ≤ f.lower ∨ (P ≤ f.upper ∧ L ≤ f.upper)}) ∨
        (Nat.card ℱ ≤
            qBinom (Nat.card F) (2 * n) (n - 1) * qBinom (Nat.card F) (n + 1) 1 +
              PaperLib.Combinatorics.SetFamily.ihringerBBSBound n (Nat.card F) *
                Nat.card F ^ n ∧
          ((∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧
              ∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ) ∨
            (∃ P : _root_.Submodule F V, Module.finrank F P = 1 ∧
              ∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ))) ∨
        Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2) := Iff.rfl

end Submodule

namespace SimpleGraph

/-! ### 1. D'haeseleer–Metsch–Werner Chromatic Reduction and Universe-Polymorphic Corollary -/

section ChromaticReduction

private lemma isFlagCocliqueStabilized_of_classified {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1)
    {ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1))}
    (hmax : Maximal (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ)
    (h : PaperLib.Submodule.IsFlagCocliqueClassified n C ℱ) :
    PaperLib.Submodule.IsFlagCocliqueStabilized n C ℱ := by
  have : Finite V := Module.finite_of_finite F
  rcases h with
    ⟨H, P, hH, hP, hPH, hEq⟩ |
    ⟨H, X, hH, hX, hXH, hEq⟩ |
    ⟨P, H, hP, hH, hPH, hEq⟩ |
    ⟨P, L, hP, hL, hPL, hEq⟩ |
    ⟨hcard, ⟨H, hH, hmem⟩ | ⟨P, hP, hmem⟩⟩ |
    hcard
  · refine Or.inr (Or.inl ⟨H, hH, fun f hf ↦ by rw [hEq]; exact Or.inl hf, ?_⟩)
    have hsub : Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
        f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
        Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
          ¬ f.upper ≤ H ∧ P ≤ f.lower ∧ f.lower ≤ H} :=
      Nat.card_le_card_of_injective
        (fun f ↦ ⟨f.1, f.2.2, ((Set.ext_iff.mp hEq f.1).mp f.2.1).resolve_left f.2.2⟩)
        (fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    have hsymm : qBinom (Nat.card F) (2 * n - 1) (n - 1) = qBinom (Nat.card F) (2 * n - 1) n := by
      simpa [show 2 * n - 1 - (n - 1) = n by omega] using
        (qBinom_symm (Nat.card F) (by omega : n - 1 ≤ 2 * n - 1)).symm
    have h1 := PaperLib.ProjectiveFlag.natCard_extra_case1_le hn hV hH hP hPH
    rw [hsymm] at h1
    exact hsub.trans (h1.trans (le_max_left _ _))
  · refine Or.inr (Or.inl ⟨H, hH, fun f hf ↦ by rw [hEq]; exact Or.inl hf, ?_⟩)
    have hsub : Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
        f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
        Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
          ¬ f.upper ≤ H ∧ f.lower ≤ X} :=
      Nat.card_le_card_of_injective
        (fun f ↦ ⟨f.1, f.2.2, (((Set.ext_iff.mp hEq f.1).mp f.2.1).resolve_left f.2.2).1⟩)
        (fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
    exact hsub.trans ((PaperLib.ProjectiveFlag.natCard_extra_case2_le hV hH hX hXH).trans
      (le_max_left _ _))
  · exact Or.inl ⟨P, hP, fun f hf ↦ by rw [hEq]; exact Or.inl hf,
      Or.inl ⟨H, hH, hPH, fun f hf hnot ↦ ((Set.ext_iff.mp hEq f).mp hf).resolve_left hnot⟩⟩
  · exact Or.inl ⟨P, hP, fun f hf ↦ by rw [hEq]; exact Or.inl hf,
      Or.inr (Or.inl ⟨L, hL, hPL,
        fun f hf hnot ↦ (((Set.ext_iff.mp hEq f).mp hf).resolve_left hnot).2⟩)⟩
  · refine Or.inr (Or.inl ⟨H, hH, hmem, ?_⟩)
    exact (PaperLib.ProjectiveFlag.natCard_extra_case5H_le hn hH hmem hcard).trans
      (le_max_right _ _)
  · refine Or.inl ⟨P, hP, hmem, Or.inr (Or.inr ?_)⟩
    have hup := PaperLib.ProjectiveFlag.natCard_upper_of_pointStar_maximal hn hV hP hmax
      hmem hcard
    let Src := {B : _root_.Submodule F V //
      Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B}
    let Target := {B : _root_.Submodule F V //
      P ≤ B ∧ Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B}
    refine (Nat.card_le_card_of_injective
      (fun B : Src ↦ (⟨B.1,
        by rcases B.2.2 with ⟨f, hf, hnot, hupB⟩; rw [← hupB]; exact hup.1 f hf hnot,
        B.2.1, B.2.2⟩ : Target))
      fun _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : Target → _) heq)).trans hup.2
  · exact Or.inr (Or.inr hcard)

/-- **D'haeseleer–Metsch–Werner Chromatic Number Theorem for Central Flag Kneser Graphs**
(D'haeseleer–Metsch–Werner 2023, *J. Combin. Des.* **31**, DOI `10.1002/jcd.21875`, Theorem 1.2):
for any $n \ge 3$, $q_0 \ge 4$, and $C \in \mathbb{N}$, if every maximal coclique $\mathcal{F}$ of
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` over all finite fields $F$ of order
$q \ge q_0$ and all $(2n + 1)$-dimensional $F$-vector spaces $V$ satisfies
`PaperLib.Submodule.IsFlagCocliqueClassified n C ℱ`, then there exists $q_1 \in \mathbb{N}$ such
that for all finite fields $F$ of order $q \ge q_1$ and all $(2n + 1)$-dimensional $F$-vector
spaces $V$, $\chi(\mathrm{subspaceFlagKneserGraph}\,F\,V\,n\,(n + 1)) = \binom{n + 2}{1}_q - q$. -/
theorem dhaeseleerMetschWerner_flagKneser_chromaticNumber.{u}
    {n q₀ C : ℕ} (hn : 3 ≤ n) (hq₀ : 4 ≤ q₀)
    (hclass : ∀ {F : Type u} {V : Type u} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₀ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      ∀ ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1)),
        Maximal (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ →
        PaperLib.Submodule.IsFlagCocliqueClassified n C ℱ) :
    ∃ q₁ : ℕ, ∀ {F : Type u} {V : Type u} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₁ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).chromaticNumber =
        ((qBinom (Nat.card F) (n + 2) 1 - Nat.card F : ℕ) : ℕ∞) :=
  chromaticNumber_subspaceFlagKneserGraph_eq_of_stabilized.{u, u} hn hq₀
    fun hq hV ℱ hmax ↦ isFlagCocliqueStabilized_of_classified (by omega) hV hmax
      (hclass hq hV ℱ hmax)

/-- Universe-polymorphic corollary of
`PaperLib.SimpleGraph.dhaeseleerMetschWerner_flagKneser_chromaticNumber` for vector spaces
$V : \mathrm{Type}\,v$ over fields $F : \mathrm{Type}\,u$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_eq_of_classified.{u, v}
    {n q₀ C : ℕ} (hn : 3 ≤ n) (hq₀ : 4 ≤ q₀)
    (hclass : ∀ {F : Type u} {V : Type u} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₀ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      ∀ ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1)),
        Maximal (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ →
        PaperLib.Submodule.IsFlagCocliqueClassified n C ℱ) :
    ∃ q₁ : ℕ, ∀ {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₁ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).chromaticNumber =
        ((qBinom (Nat.card F) (n + 2) 1 - Nat.card F : ℕ) : ℕ∞) :=
  chromaticNumber_subspaceFlagKneserGraph_eq_of_stabilized.{u, v} hn hq₀
    fun hq hV ℱ hmax ↦ isFlagCocliqueStabilized_of_classified (by omega) hV hmax
      (hclass hq hV ℱ hmax)

end ChromaticReduction

/-! ### 2. Unconditional Base Cases and Dimension-Sharpness Theorems -/

section BaseAndSharpness

/-- Unconditional $n = 0$ base case: when $\dim_F V = 1$, `subspaceFlagKneserGraph F V 0 1`
has a unique vertex and chromatic number $1 = \binom{2}{1}_q - q$ over every division ring
$F$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_zero_eq_one
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : Module.finrank F V = 1) :
    (_root_.SimpleGraph.subspaceFlagKneserGraph F V 0 1).chromaticNumber =
      ((qBinom (Nat.card F) (0 + 2) 1 - Nat.card F : ℕ) : ℕ∞) ∧
      (_root_.SimpleGraph.subspaceFlagKneserGraph F V 0 1).chromaticNumber = 1 := by
  have : Unique (_root_.Submodule.SubspaceFlag F V 0 1) :=
    { default := ⟨⊥, ⊤, finrank_bot F V, by rw [finrank_top, hV], bot_le⟩
      uniq := fun f ↦ _root_.Submodule.SubspaceFlag.ext
        (_root_.Submodule.finrank_eq_zero.mp f.finrank_lower)
        (_root_.Submodule.eq_top_of_finrank_eq (f.finrank_upper.trans hV.symm)) }
  have hbot : _root_.SimpleGraph.subspaceFlagKneserGraph F V 0 1 = ⊥ := by
    ext x y
    simp [Subsingleton.elim x y]
  have hchr : (_root_.SimpleGraph.subspaceFlagKneserGraph F V 0 1).chromaticNumber = 1 := by
    rw [hbot, _root_.SimpleGraph.chromaticNumber_bot]
  have hqb : qBinom (Nat.card F) (0 + 2) 1 - Nat.card F = 1 := by
    rw [zero_add, qBinom_two_one, Nat.add_sub_cancel_left]
  exact ⟨by rw [hchr, hqb, Nat.cast_one], hchr⟩

private lemma disjoint_iff_not_le_of_finrank_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {P L : _root_.Submodule F V} (hP : Module.finrank F P = 1) :
    Disjoint P L ↔ ¬ P ≤ L := by
  refine ⟨fun hd hle ↦ ?_,
    fun hnot ↦ (_root_.Submodule.disjoint_of_finrank_eq_one_of_not_le hP hnot).symm⟩
  have hbot : P = ⊥ := le_bot_iff.mp (hd.le_bot.trans' (le_inf le_rfl hle))
  rw [hbot, finrank_bot] at hP
  exact Nat.zero_ne_one hP

private lemma sup_eq_of_finrank_one_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {P₁ P₂ L : _root_.Submodule F V}
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1) (hL : Module.finrank F L = 2)
    (hne : P₁ ≠ P₂) (h1L : P₁ ≤ L) (h2L : P₂ ≤ L) : P₁ ⊔ P₂ = L := by
  have hnot : ¬ P₂ ≤ P₁ := fun hle ↦
    hne (_root_.Submodule.eq_of_le_of_finrank_eq hle (hP₂.trans hP₁.symm)).symm
  have hdim : Module.finrank F ↥(P₁ ⊔ P₂) = 2 := by
    rw [_root_.Submodule.finrank_sup_of_finrank_eq_one hP₂ hnot, hP₁]
  exact _root_.Submodule.eq_of_le_of_finrank_eq (sup_le h1L h2L) (hdim.trans hL.symm)

private lemma inf_eq_of_finrank_two_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (hV : Module.finrank F V = 3)
    {L₁ L₂ P : _root_.Submodule F V} (hL₁ : Module.finrank F L₁ = 2)
    (hL₂ : Module.finrank F L₂ = 2) (hP : Module.finrank F P = 1) (hne : L₁ ≠ L₂)
    (hPL₁ : P ≤ L₁) (hPL₂ : P ≤ L₂) :
    L₁ ⊓ L₂ = P := by
  have hnot : ¬ L₁ ≤ L₂ := fun hle ↦
    hne (_root_.Submodule.eq_of_le_of_finrank_eq hle (hL₁.trans hL₂.symm))
  have hlt : L₂ < L₁ ⊔ L₂ := lt_of_le_of_ne le_sup_right fun heq ↦
    hnot (le_sup_left.trans_eq heq.symm)
  have hsup_gt : 2 < Module.finrank F ↥(L₁ ⊔ L₂) :=
    hL₂ ▸ _root_.Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank F ↥(L₁ ⊔ L₂) ≤ 3 := hV ▸ _root_.Submodule.finrank_le (L₁ ⊔ L₂)
  have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hinf_dim : Module.finrank F ↥(L₁ ⊓ L₂) = 1 := by omega
  exact (_root_.Submodule.eq_of_le_of_finrank_eq (le_inf hPL₁ hPL₂) (hP.trans hinf_dim.symm)).symm

private lemma natCard_option_le_pointLine {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {α : Type*} [Finite α]
    (f : α → _root_.Submodule F V) (hf_inj : Function.Injective f) (L₀ : _root_.Submodule F V)
    (hL₀ : Module.finrank F L₀ = 2) (hf_le : ∀ a, f a ≤ L₀)
    (hf_dim : ∀ a, Module.finrank F (f a) = 1) (P₀ : _root_.Submodule F V)
    (hP₀L₀ : P₀ ≤ L₀) (hP₀_dim : Module.finrank F P₀ = 1) (hf_ne : ∀ a, f a ≠ P₀) :
    Nat.card α ≤ Nat.card F := by
  have : Finite V := Module.finite_of_finite F
  let g' : Option α → {P : _root_.Submodule F V // P ≤ L₀ ∧ Module.finrank F P = 1}
    | none => ⟨P₀, hP₀L₀, hP₀_dim⟩
    | some a => ⟨f a, hf_le a, hf_dim a⟩
  have hg_inj : Function.Injective g' := by
    rintro (a | a) (b | b) h
    · rfl
    · exact absurd (congr_arg Subtype.val h).symm (hf_ne b)
    · exact absurd (congr_arg Subtype.val h) (hf_ne a)
    · congr 1; exact hf_inj (congr_arg Subtype.val h)
  have hle := Nat.card_le_card_of_injective g' hg_inj
  rw [_root_.Submodule.natCard_le_and_finrank_eq L₀ 1, hL₀, qBinom_two_one] at hle
  cases nonempty_fintype α
  simpa [Nat.card_eq_fintype_card] using hle

private lemma natCard_option_le_lineThroughPoint {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hV : Module.finrank F V = 3)
    {α : Type*} [Finite α] (f : α → _root_.Submodule F V) (hf_inj : Function.Injective f)
    (P₀ : _root_.Submodule F V) (hP₀ : Module.finrank F P₀ = 1) (hf_ge : ∀ a, P₀ ≤ f a)
    (hf_dim : ∀ a, Module.finrank F (f a) = 2) (L₀ : _root_.Submodule F V)
    (hP₀L₀ : P₀ ≤ L₀) (hL₀_dim : Module.finrank F L₀ = 2) (hf_ne : ∀ a, f a ≠ L₀) :
    Nat.card α ≤ Nat.card F := by
  have : Finite V := Module.finite_of_finite F
  let g : Option α →
      {L : _root_.Submodule F V // P₀ ≤ L ∧ L ≤ ⊤ ∧ Module.finrank F L = Module.finrank F P₀ + 1}
    | none => ⟨L₀, hP₀L₀, le_top, by rw [hP₀, hL₀_dim]⟩
    | some a => ⟨f a, hf_ge a, le_top, by rw [hP₀, hf_dim a]⟩
  have hg_inj : Function.Injective g := by
    rintro (a | a) (b | b) h
    · rfl
    · exact absurd (congr_arg Subtype.val h).symm (hf_ne b)
    · exact absurd (congr_arg Subtype.val h) (hf_ne a)
    · congr 1; exact hf_inj (congr_arg Subtype.val h)
  have hle := Nat.card_le_card_of_injective g hg_inj
  rw [_root_.Submodule.natCard_le_and_le_and_finrank_eq (le_top : P₀ ≤ ⊤) 1,
    finrank_top, hV, hP₀, show 3 - 1 = 2 by rfl, qBinom_two_one] at hle
  cases nonempty_fintype α
  simpa [Nat.card_eq_fintype_card] using hle

/-- Unconditional independence-number bound for point–line flags in $\mathrm{PG}(2, F)$ over any
finite division ring $F$: every coclique $\mathcal{F}$ of `subspaceFlagKneserGraph F V 1 2`
($\dim_F V = 3$) satisfies $|\mathcal{F}| \le 2 |F| + 1$. -/
theorem natCard_isIndepSet_subspaceFlagKneserGraph_one_le
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : Module.finrank F V = 3)
    {ℱ : Set (_root_.Submodule.SubspaceFlag F V 1 2)}
    (hℱ : (_root_.SimpleGraph.subspaceFlagKneserGraph F V 1 2).IsIndepSet ℱ) :
    Nat.card ℱ ≤ 2 * Nat.card F + 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  by_cases hemp : ℱ = ∅
  · rw [hemp]; simp
  obtain ⟨f₁, hf₁⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  have hno_opp : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f.lower ≤ g.upper ∨ g.lower ≤ f.upper := by
    intro f hf g hg
    by_contra hnot
    push Not at hnot
    exact (_root_.SimpleGraph.isIndepSet_subspaceFlagKneserGraph_iff_forall le_rfl).mp hℱ
      f hf g hg
      ⟨(disjoint_iff_not_le_of_finrank_one f.finrank_lower).mpr hnot.1,
        (disjoint_iff_not_le_of_finrank_one g.finrank_lower).mpr hnot.2⟩
  let S_U := {f : ℱ // f.1 ≠ f₁ ∧ f.1.lower = f₁.lower}
  let S_V := {f : ℱ // f.1 ≠ f₁ ∧ f.1.upper = f₁.upper}
  let S_A := {f : ℱ // f.1.lower ≠ f₁.lower ∧ f.1.upper ≠ f₁.upper ∧ f₁.lower ≤ f.1.upper}
  let S_B := {f : ℱ // f.1.lower ≠ f₁.lower ∧ f.1.upper ≠ f₁.upper ∧ ¬ f₁.lower ≤ f.1.upper}
  have hS_U_le : Nat.card S_U ≤ Nat.card F :=
    natCard_option_le_lineThroughPoint hV (fun f : S_U ↦ f.1.1.upper)
      (fun a b h ↦ Subtype.ext (Subtype.ext (_root_.Submodule.SubspaceFlag.ext
        (a.2.2.trans b.2.2.symm) h)))
      f₁.lower f₁.finrank_lower (fun f ↦ (le_of_eq f.2.2.symm).trans f.1.1.lower_le_upper)
      (fun f ↦ f.1.1.finrank_upper) f₁.upper f₁.lower_le_upper f₁.finrank_upper
      (fun f heq ↦ f.2.1 (_root_.Submodule.SubspaceFlag.ext f.2.2 heq))
  have hS_V_le : Nat.card S_V ≤ Nat.card F :=
    natCard_option_le_pointLine (fun f : S_V ↦ f.1.1.lower)
      (fun a b h ↦ Subtype.ext (Subtype.ext (_root_.Submodule.SubspaceFlag.ext h
        (a.2.2.trans b.2.2.symm))))
      f₁.upper f₁.finrank_upper (fun f ↦ f.1.1.lower_le_upper.trans (le_of_eq f.2.2))
      (fun f ↦ f.1.1.finrank_lower) f₁.lower f₁.lower_le_upper f₁.finrank_lower
      (fun f heq ↦ f.2.1 (_root_.Submodule.SubspaceFlag.ext heq f.2.2))
  have hSA_eq : ∀ f g : S_A, f.1.1.upper = g.1.1.upper := fun f g ↦ by
    have hf_span : f₁.lower ⊔ f.1.1.lower = f.1.1.upper :=
      sup_eq_of_finrank_one_ne f₁.finrank_lower f.1.1.finrank_lower f.1.1.finrank_upper
        f.2.1.symm f.2.2.2 f.1.1.lower_le_upper
    have hg_span : f₁.lower ⊔ g.1.1.lower = g.1.1.upper :=
      sup_eq_of_finrank_one_ne f₁.finrank_lower g.1.1.finrank_lower g.1.1.finrank_upper
        g.2.1.symm g.2.2.2 g.1.1.lower_le_upper
    rcases hno_opp f.1.1 f.1.2 g.1.1 g.1.2 with hfg | hgf
    · exact _root_.Submodule.eq_of_le_of_finrank_eq
        (hf_span ▸ sup_le g.2.2.2 hfg) (f.1.1.finrank_upper.trans g.1.1.finrank_upper.symm)
    · exact (_root_.Submodule.eq_of_le_of_finrank_eq
        (hg_span ▸ sup_le f.2.2.2 hgf) (g.1.1.finrank_upper.trans f.1.1.finrank_upper.symm)).symm
  have hS_A_le : Nat.card S_A ≤ Nat.card F := by
    by_cases hA_emp : IsEmpty S_A
    · simp [Nat.card_of_isEmpty]
    · obtain ⟨f₀⟩ := not_isEmpty_iff.mp hA_emp
      exact natCard_option_le_pointLine (fun f : S_A ↦ f.1.1.lower)
        (fun a b h ↦ Subtype.ext (Subtype.ext (_root_.Submodule.SubspaceFlag.ext h
          ((hSA_eq a b)))))
        f₀.1.1.upper f₀.1.1.finrank_upper (fun f ↦ hSA_eq f f₀ ▸ f.1.1.lower_le_upper)
        (fun f ↦ f.1.1.finrank_lower) f₁.lower (hSA_eq f₀ f₀ ▸ f₀.2.2.2) f₁.finrank_lower
        (fun f ↦ f.2.1)
  have hSB_low : ∀ f : S_B, f.1.1.lower ≤ f₁.upper := fun f ↦
    (hno_opp f.1.1 f.1.2 f₁ hf₁).resolve_right f.2.2.2
  have hSB_inf : ∀ f : S_B, f.1.1.upper ⊓ f₁.upper = f.1.1.lower := fun f ↦
    inf_eq_of_finrank_two_ne hV f.1.1.finrank_upper f₁.finrank_upper f.1.1.finrank_lower
      f.2.2.1 f.1.1.lower_le_upper (hSB_low f)
  have hSB_eq : ∀ f g : S_B, f.1.1.lower = g.1.1.lower := fun f g ↦ by
    rcases hno_opp f.1.1 f.1.2 g.1.1 g.1.2 with hfg | hgf
    · exact _root_.Submodule.eq_of_le_of_finrank_eq
        (hSB_inf g ▸ le_inf hfg (hSB_low f)) (f.1.1.finrank_lower.trans g.1.1.finrank_lower.symm)
    · exact (_root_.Submodule.eq_of_le_of_finrank_eq
        (hSB_inf f ▸ le_inf hgf (hSB_low g))
        (g.1.1.finrank_lower.trans f.1.1.finrank_lower.symm)).symm
  have hS_B_le : Nat.card S_B ≤ Nat.card F := by
    by_cases hB_emp : IsEmpty S_B
    · simp [Nat.card_of_isEmpty]
    · obtain ⟨f₀⟩ := not_isEmpty_iff.mp hB_emp
      exact natCard_option_le_lineThroughPoint hV (fun f : S_B ↦ f.1.1.upper)
        (fun a b h ↦ Subtype.ext (Subtype.ext (_root_.Submodule.SubspaceFlag.ext (hSB_eq a b) h)))
        f₀.1.1.lower f₀.1.1.finrank_lower (fun f ↦ hSB_eq f f₀ ▸ f.1.1.lower_le_upper)
        (fun f ↦ f.1.1.finrank_upper) f₁.upper (hSB_low f₀) f₁.finrank_upper (fun f ↦ f.2.2.1)
  have hAV : IsEmpty S_A ∨ IsEmpty S_V := by
    by_contra hboth
    rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hboth
    obtain ⟨⟨f, hfA⟩, ⟨g, hgV⟩⟩ := hboth
    have hf_span : f₁.lower ⊔ f.1.lower = f.1.upper :=
      sup_eq_of_finrank_one_ne f₁.finrank_lower f.1.finrank_lower f.1.finrank_upper
        hfA.1.symm hfA.2.2 f.1.lower_le_upper
    have hf_not : ¬ f.1.lower ≤ f₁.upper := fun hle ↦
      hfA.2.1 (_root_.Submodule.eq_of_le_of_finrank_eq
        (hf_span ▸ sup_le f₁.lower_le_upper hle) (f.1.finrank_upper.trans f₁.finrank_upper.symm))
    have hg_not : ¬ g.1.lower ≤ f.1.upper := fun hle ↦ by
      have hg_ne : g.1.lower ≠ f₁.lower := fun heq ↦
        hgV.1 (_root_.Submodule.SubspaceFlag.ext heq hgV.2)
      have hg_span : f₁.lower ⊔ g.1.lower = f₁.upper :=
        sup_eq_of_finrank_one_ne f₁.finrank_lower g.1.finrank_lower f₁.finrank_upper
          hg_ne.symm f₁.lower_le_upper (hgV.2 ▸ g.1.lower_le_upper)
      exact hfA.2.1 (_root_.Submodule.eq_of_le_of_finrank_eq (hg_span ▸ sup_le hfA.2.2 hle)
        (f₁.finrank_upper.trans f.1.finrank_upper.symm)).symm
    rcases hno_opp f.1 f.2 g.1 g.2 with h1 | h2
    · exact hf_not (hgV.2 ▸ h1)
    · exact hg_not h2
  have hBU : IsEmpty S_B ∨ IsEmpty S_U := by
    by_contra hboth
    rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hboth
    obtain ⟨⟨f, hfB⟩, ⟨g, hgU⟩⟩ := hboth
    have hg_inf : g.1.upper ⊓ f₁.upper = f₁.lower :=
      inf_eq_of_finrank_two_ne hV g.1.finrank_upper f₁.finrank_upper f₁.finrank_lower
        (fun heq ↦ hgU.1 (_root_.Submodule.SubspaceFlag.ext hgU.2 heq))
        (hgU.2 ▸ g.1.lower_le_upper) f₁.lower_le_upper
    have hf_not : ¬ f.1.lower ≤ g.1.upper := fun hle ↦
      hfB.1 (_root_.Submodule.eq_of_le_of_finrank_eq
        (hg_inf ▸ le_inf hle (hSB_low ⟨f, hfB⟩))
        (f.1.finrank_lower.trans f₁.finrank_lower.symm))
    rcases hno_opp f.1 f.2 g.1 g.2 with h1 | h2
    · exact hf_not h1
    · exact hfB.2.2 (hgU.2 ▸ h2)
  let φ : ℱ → Unit ⊕ (S_U ⊕ S_V) ⊕ (S_A ⊕ S_B) := fun f ↦
    if h1 : f.1 = f₁ then Sum.inl ()
    else if h2 : f.1.lower = f₁.lower then Sum.inr (Sum.inl (Sum.inl ⟨f, h1, h2⟩))
    else if h3 : f.1.upper = f₁.upper then Sum.inr (Sum.inl (Sum.inr ⟨f, h1, h3⟩))
    else if h4 : f₁.lower ≤ f.1.upper then Sum.inr (Sum.inr (Sum.inl ⟨f, h2, h3, h4⟩))
    else Sum.inr (Sum.inr (Sum.inr ⟨f, h2, h3, h4⟩))
  let ψ : Unit ⊕ (S_U ⊕ S_V) ⊕ (S_A ⊕ S_B) → ℱ
    | .inl () => ⟨f₁, hf₁⟩ | .inr (.inl (.inl x)) => x.1 | .inr (.inl (.inr x)) => x.1
    | .inr (.inr (.inl x)) => x.1 | .inr (.inr (.inr x)) => x.1
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun a ↦ by
    dsimp only [φ]
    split_ifs with h1 <;> first | exact Subtype.ext h1.symm | rfl
  have hcard_le := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    show Nat.card Unit = 1 from Nat.card_unique] at hcard_le
  have hUB : Nat.card S_U + Nat.card S_B ≤ Nat.card F := by
    rcases hBU with h | h
    · have : Nat.card S_B = 0 := Nat.card_of_isEmpty; omega
    · have : Nat.card S_U = 0 := Nat.card_of_isEmpty; omega
  have hVA : Nat.card S_V + Nat.card S_A ≤ Nat.card F := by
    rcases hAV with h | h
    · have : Nat.card S_A = 0 := Nat.card_of_isEmpty; omega
    · have : Nat.card S_V = 0 := Nat.card_of_isEmpty; omega
  omega

/-- Unconditional $n = 1, q = 2$ base case: for the Fano plane point–line flag Kneser graph
`subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2`,
$\chi = 5 = \binom{3}{1}_2 - 2$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_eq_five :
    (_root_.SimpleGraph.subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).chromaticNumber =
        5 ∧
      (_root_.SimpleGraph.subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).chromaticNumber =
        ((qBinom (Nat.card (ZMod 2)) (1 + 2) 1 - Nat.card (ZMod 2) : ℕ) : ℕ∞) := by
  have hle := _root_.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_fin_three_zmod_two_bounds.2
  have hge : (5 : ℕ∞) ≤
      (_root_.SimpleGraph.subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1
        2).chromaticNumber := by
    rw [← Nat.cast_ofNat, _root_.SimpleGraph.le_chromaticNumber_iff_colorable]
    intro m ⟨C⟩
    have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
    have htot : Nat.card (_root_.Submodule.SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 1 2) = 21 := by
      rw [_root_.Submodule.SubspaceFlag.natCard_eq, Nat.card_zmod, hV]; decide
    have hfib : ∀ c : Fin m,
        Nat.card {f : _root_.Submodule.SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 1 2 // C f = c} ≤
          5 := fun c ↦ by
      have hb := natCard_isIndepSet_subspaceFlagKneserGraph_one_le hV
        (fun x hx y hy _ hxy ↦ C.valid hxy (hx.trans hy.symm) :
          (_root_.SimpleGraph.subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).IsIndepSet
            {f | C f = c})
      rw [Nat.card_zmod] at hb
      exact hb
    have hsum :
        Nat.card (_root_.Submodule.SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 1 2) ≤ m * 5 := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv C), Nat.card_sigma]
      exact (Finset.sum_le_sum fun c _ ↦ hfib c).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    rw [htot] at hsum; omega
  have hchr :
      (_root_.SimpleGraph.subspaceFlagKneserGraph (ZMod 2) (Fin 3 → ZMod 2) 1 2).chromaticNumber =
        5 := le_antisymm hle hge
  have hqb : qBinom (Nat.card (ZMod 2)) (1 + 2) 1 - Nat.card (ZMod 2) = 5 := by
    rw [Nat.card_zmod]; decide
  exact ⟨hchr, by rw [hchr, hqb]; rfl⟩

/-- Hypothesis-sharpness theorem for $\dim_F V = 2n + 1$: for $n \ge 1$ over any finite division
ring $F$ and any $2n$-dimensional space $W$, the $(n, n+1)$-flag Kneser graph is nonempty and
edgeless with chromatic number $1 \ne \binom{n + 2}{1}_q - q$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_even_dim_ne
    {F W : Type*} [DivisionRing F] [Finite F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {n : ℕ} (hn : 1 ≤ n) (hW : Module.finrank F W = 2 * n) :
    (_root_.SimpleGraph.subspaceFlagKneserGraph F W n (n + 1)).chromaticNumber = 1 ∧
      (_root_.SimpleGraph.subspaceFlagKneserGraph F W n (n + 1)).chromaticNumber ≠
        ((qBinom (Nat.card F) (n + 2) 1 - Nat.card F : ℕ) : ℕ∞) := by
  obtain ⟨B, -, hB⟩ := _root_.Submodule.exists_le_and_finrank_eq (⊤ : _root_.Submodule F W)
    (h := n + 1) (by rw [finrank_top, hW]; omega)
  obtain ⟨A, hAB, hA⟩ := _root_.Submodule.exists_le_and_finrank_eq B (h := n) (by omega)
  have : Nonempty (_root_.Submodule.SubspaceFlag F W n (n + 1)) := ⟨⟨A, B, hA, hB, hAB⟩⟩
  have hbot : _root_.SimpleGraph.subspaceFlagKneserGraph F W n (n + 1) = ⊥ := by
    ext x y
    simp only [_root_.SimpleGraph.bot_adj, iff_false]
    intro hadj
    rw [_root_.SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn] at hadj
    exact _root_.Submodule.not_disjoint_of_finrank_lt_add
      (by rw [hW, x.finrank_lower, y.finrank_upper]; omega) hadj.1
  have hchr : (_root_.SimpleGraph.subspaceFlagKneserGraph F W n (n + 1)).chromaticNumber = 1 := by
    rw [hbot, _root_.SimpleGraph.chromaticNumber_bot]
  have hq : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hge : 5 ≤ qBinom (Nat.card F) (n + 2) 1 - Nat.card F := by
    have hmono : qBinom (Nat.card F) 3 1 ≤ qBinom (Nat.card F) (n + 2) 1 := by
      clear A B hAB hA hB hbot hchr
      suffices hle : ∀ m : ℕ, 3 ≤ m → qBinom (Nat.card F) 3 1 ≤ qBinom (Nat.card F) m 1 from
        hle (n + 2) (by omega)
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih => exact ih.trans (by rw [qBinom_one_right_succ]; omega)
    have hq3 : qBinom (Nat.card F) 3 1 = Nat.card F ^ 2 + Nat.card F + 1 := by
      rw [qBinom_one_right_succ (Nat.card F) 2, qBinom_two_one]
      ring
    have hsq : 4 ≤ Nat.card F ^ 2 := by nlinarith
    omega
  refine ⟨hchr, ?_⟩
  rw [hchr]
  intro heq
  have hnat : 1 = qBinom (Nat.card F) (n + 2) 1 - Nat.card F := by
    exact_mod_cast heq
  omega

end BaseAndSharpness

end SimpleGraph

end PaperLib
