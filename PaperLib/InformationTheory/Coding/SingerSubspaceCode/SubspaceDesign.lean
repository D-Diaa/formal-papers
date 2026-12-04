/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Multiset.Filter

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Minimum Subspace Distance, $q$-Designs, and Grassmannian Incidence Systems

This module develops reusable coding- and design-theoretic foundations on subspace lattices over
division rings and finite fields:

1. **Minimum subspace distance (`PaperLib.SubspaceDesign.HasMinSubspaceDist`,
   `PaperLib.SubspaceDesign.minSubspaceDist`)**: universal pairwise lower-bound predicate
   `HasMinSubspaceDist d C` ($\forall U, W \in C,\; U \ne W \to d \le d_S(U, W)$), guarded minimum
   distance `minSubspaceDist C` on `C.Nontrivial`, equivalence `d ≤ minSubspaceDist C ↔
   HasMinSubspaceDist d C`, and for constant-dimension-$k$ codes ($1 \le d \le k$), equivalence
   of `HasMinSubspaceDist (2 * d) C` with absence of a common $(k - d + 1)$-dimensional subspace.
2. **Subspace $t$-$(v, k, \lambda)$ designs and $q$-Steiner systems
   (`PaperLib.SubspaceDesign.IsSubspaceDesign`,
   `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem`)**: modeled faithfully on
   `Multiset (Submodule F V)` (so general $\lambda$-designs admit repeated $q$-blocks while every
   $q$-Steiner system $\lambda = 1$ is proved automatically multiplicity-free), Gaussian
   $q$-binomial block-counting and subdesign strength reduction ($0 \le s \le t$), and the exact
   constant-dimension code correspondence ($d_S(B_1, B_2) \ge 2(k - t + 1)$, with exact minimum
   distance $2(k - t + 1)$ and $(t - 1)$-intersection attainment whenever $1 \le t$ and $k < v$).
3. **Grassmannian subspace incidence matrix and $0/1$ Diophantine systems
   (`PaperLib.SubspaceDesign.subspaceIncidenceMatrix`,
   `PaperLib.SubspaceDesign.IsZeroOneVec`)**: the $s$-vs-$k$ subspace containment matrix
   $M_{W, U} \in \{0, 1\}$, its Gaussian $q$-binomial row and column sums, and the exact $0/1$
   linear inequality ($M x \le \mathbf{1}$) and equation ($M x = \mathbf{1}$) characterizations of
   constant-dimension codes and $q$-Steiner systems.

## Main declarations

* `PaperLib.SubspaceDesign.HasMinSubspaceDist`, `PaperLib.SubspaceDesign.minSubspaceDist`,
  `PaperLib.SubspaceDesign.le_minSubspaceDist_iff`,
  `PaperLib.SubspaceDesign.hasMinSubspaceDist_two_mul_iff_no_common_subspace`.
* `PaperLib.SubspaceDesign.IsSubspaceDesign`, `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem`,
  `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem.nodup`,
  `PaperLib.SubspaceDesign.IsSubspaceDesign.card_filter_le_mul_qBinom_eq`,
  `PaperLib.SubspaceDesign.IsSubspaceDesign.card_mul_qBinom_eq`,
  `PaperLib.SubspaceDesign.IsSubspaceDesign.of_le`,
  `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem.hasMinSubspaceDist`,
  `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem.exists_ne_and_inf_eq_of_lt`,
  `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem.minSubspaceDist_eq`.
* `PaperLib.SubspaceDesign.instFiniteGrassmannian`,
  `PaperLib.SubspaceDesign.natCard_grassmannian`,
  `PaperLib.SubspaceDesign.subspaceIncidenceMatrix`,
  `PaperLib.SubspaceDesign.sum_col_subspaceIncidenceMatrix`,
  `PaperLib.SubspaceDesign.IsZeroOneVec`,
  `PaperLib.SubspaceDesign.exists_constantDimCode_iff_finsum_subspaceIncidenceMatrix`,
  `PaperLib.SubspaceDesign.exists_constantDimCode_iff_mulVec_subspaceIncidenceMatrix`,
  `PaperLib.SubspaceDesign.exists_subspaceSteinerSystem_iff_mulVec_subspaceIncidenceMatrix`,
  `PaperLib.SubspaceDesign.ncard_mul_qBinom_le_of_hasMinSubspaceDist`.
* `PaperLib.SubspaceDesign.isSubspaceSteinerSystem_lines_fin_two`,
  `PaperLib.SubspaceDesign.not_isSubspaceSteinerSystem_empty_fin_two`: concrete positive and
  negative witnesses.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, ISBN `0-444-85193-3`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN `978-0-521-78280-7`.
* T. Etzion and A. Vardy, *Error-correcting codes in projective space*, IEEE Trans. Inform. Theory
  57 (2011), 1165–1173, `doi:10.1109/tit.2010.2095232`.
* M. Braun, T. Etzion, P. R. J. Östergård, A. Vardy, and A. Wassermann, *Existence of q-analogs of
  Steiner systems*, Forum Math. Pi 4 (2016), `doi:10.1017/fmp.2016.5`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.SubspaceDesign

/-! ### 1. Minimum subspace distance and common-subspace avoidance -/

section MinSubspaceDist

variable {F V V' : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V']

/-- A subspace code $C \subseteq \mathcal{L}(V)$ has *minimum subspace distance at least $d$* if
every pair of distinct codewords $U, W \in C$ satisfies $d \le d_S(U, W)$. -/
@[expose]
def HasMinSubspaceDist (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  ∀ U ∈ C, ∀ W ∈ C, U ≠ W → d ≤ SubspaceCode.subspaceDist U W

/-- Definitional unfolding of `PaperLib.SubspaceDesign.HasMinSubspaceDist`. -/
theorem hasMinSubspaceDist_def (d : ℕ) (C : Set (Submodule F V)) :
    HasMinSubspaceDist d C =
      (∀ U ∈ C, ∀ W ∈ C, U ≠ W → d ≤ SubspaceCode.subspaceDist U W) := rfl

/-- Unfolding equivalence for `PaperLib.SubspaceDesign.HasMinSubspaceDist`. -/
@[grind =]
theorem hasMinSubspaceDist_iff {d : ℕ} {C : Set (Submodule F V)} :
    HasMinSubspaceDist d C ↔
      ∀ U ∈ C, ∀ W ∈ C, U ≠ W → d ≤ SubspaceCode.subspaceDist U W := Iff.rfl

@[simp]
theorem hasMinSubspaceDist_empty (d : ℕ) :
    HasMinSubspaceDist d (∅ : Set (Submodule F V)) := by
  intro _ h; exact False.elim h

@[simp]
theorem hasMinSubspaceDist_singleton (d : ℕ) (U : Submodule F V) :
    HasMinSubspaceDist d ({U} : Set (Submodule F V)) := by
  intro _ h₁ _ h₂ hne
  rw [Set.mem_singleton_iff] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) hne

/-- Subset monotonicity of `PaperLib.SubspaceDesign.HasMinSubspaceDist`. -/
theorem HasMinSubspaceDist.mono {d : ℕ} {C₁ C₂ : Set (Submodule F V)}
    (h : HasMinSubspaceDist d C₂) (hsub : C₁ ⊆ C₂) : HasMinSubspaceDist d C₁ :=
  fun U hU W hW hne ↦ h U (hsub hU) W (hsub hW) hne

/-- Distance-threshold monotonicity: if `HasMinSubspaceDist d₂ C` and $d_1 \le d_2$, then
`HasMinSubspaceDist d₁ C`. -/
theorem HasMinSubspaceDist.of_le {d₁ d₂ : ℕ} {C : Set (Submodule F V)}
    (h : HasMinSubspaceDist d₂ C) (hd : d₁ ≤ d₂) : HasMinSubspaceDist d₁ C :=
  fun U hU W hW hne ↦ hd.trans (h U hU W hW hne)

/-- Transport of `HasMinSubspaceDist` along an $F$-linear equivalence. -/
theorem HasMinSubspaceDist.map {d : ℕ} {C : Set (Submodule F V)}
    (hC : HasMinSubspaceDist d C) (e : V ≃ₗ[F] V') :
    HasMinSubspaceDist d ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨W, hW, rfl⟩ hne
  rw [SubspaceCode.subspaceDist_map]
  exact hC U hU W hW fun hUW ↦ hne (congrArg _ hUW)

/-- Every constant-distance-$d$ subspace code satisfies `HasMinSubspaceDist d`. -/
theorem hasMinSubspaceDist_of_isConstantDistCode {d : ℕ} {C : Set (Submodule F V)}
    (h : SubspaceCode.IsConstantDistCode d C) : HasMinSubspaceDist d C :=
  fun U hU W hW hne ↦ (h U hU W hW hne).ge

/-- The minimum subspace distance $D_S(C) = \inf \{ d_S(U, W) \mid U, W \in C,\; U \ne W \}$ of a
subspace code $C$ (meaningful on nontrivial codes `C.Nontrivial`). -/
noncomputable def minSubspaceDist (C : Set (Submodule F V)) : ℕ :=
  sInf {d : ℕ | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d}

/-- Definitional unfolding of `PaperLib.SubspaceDesign.minSubspaceDist`. -/
theorem minSubspaceDist_def (C : Set (Submodule F V)) :
    minSubspaceDist C =
      sInf {d : ℕ | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d} := by rfl

/-- For any two distinct codewords $U \ne W$ in $C$, `minSubspaceDist C` is at most
`SubspaceCode.subspaceDist U W`. -/
theorem minSubspaceDist_le_of_mem {C : Set (Submodule F V)} {U W : Submodule F V}
    (hU : U ∈ C) (hW : W ∈ C) (hne : U ≠ W) :
    minSubspaceDist C ≤ SubspaceCode.subspaceDist U W := by
  rw [minSubspaceDist_def]
  exact Nat.sInf_le ⟨U, hU, W, hW, hne, rfl⟩

/-- On a nontrivial subspace code (`C.Nontrivial`), `d ≤ minSubspaceDist C` is equivalent to
`HasMinSubspaceDist d C`. -/
theorem le_minSubspaceDist_iff {C : Set (Submodule F V)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ minSubspaceDist C ↔ HasMinSubspaceDist d C := by
  obtain ⟨U₀, hU₀, W₀, hW₀, hne₀⟩ := hC
  have hne_set :
      ({x : ℕ | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = x}).Nonempty :=
    ⟨SubspaceCode.subspaceDist U₀ W₀, U₀, hU₀, W₀, hW₀, hne₀, rfl⟩
  rw [minSubspaceDist_def, le_csInf_iff (OrderBot.bddBelow _) hne_set]
  constructor
  · intro h U hU W hW hne
    exact h _ ⟨U, hU, W, hW, hne, rfl⟩
  · rintro h _ ⟨U, hU, W, hW, hne, rfl⟩
    exact h U hU W hW hne

/-- On a nontrivial subspace code (`C.Nontrivial`), `minSubspaceDist C = d` holds iff every
distinct pair has distance at least $d$ and some distinct pair attains distance $d$. -/
theorem minSubspaceDist_eq_iff {C : Set (Submodule F V)} (hC : C.Nontrivial) {d : ℕ} :
    minSubspaceDist C = d ↔
      HasMinSubspaceDist d C ∧
        ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d := by
  have ⟨U₀, hU₀, W₀, hW₀, hne₀⟩ := hC
  have hne_set :
      ({x : ℕ | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = x}).Nonempty :=
    ⟨SubspaceCode.subspaceDist U₀ W₀, U₀, hU₀, W₀, hW₀, hne₀, rfl⟩
  constructor
  · intro rfl
    refine ⟨(le_minSubspaceDist_iff hC).mp le_rfl, ?_⟩
    rw [minSubspaceDist_def]
    exact Nat.sInf_mem hne_set
  · rintro ⟨hmin, U, hU, W, hW, hne, hdist⟩
    exact le_antisymm (hdist ▸ minSubspaceDist_le_of_mem hU hW hne)
      ((le_minSubspaceDist_iff hC).mpr hmin)

/-- Transport of `minSubspaceDist` along an $F$-linear equivalence. -/
theorem minSubspaceDist_map (C : Set (Submodule F V)) (e : V ≃ₗ[F] V') :
    minSubspaceDist ((Submodule.map e.toLinearMap) '' C) = minSubspaceDist C := by
  rw [minSubspaceDist_def, minSubspaceDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, _, ⟨W, hW, rfl⟩, hne, hd⟩
    rw [SubspaceCode.subspaceDist_map] at hd
    exact ⟨U, hU, W, hW, fun hUW ↦ hne (congrArg _ hUW), hd⟩
  · rintro ⟨U, hU, W, hW, hne, rfl⟩
    refine ⟨U.map e.toLinearMap, ⟨U, hU, rfl⟩, W.map e.toLinearMap, ⟨W, hW, rfl⟩, ?_,
      SubspaceCode.subspaceDist_map e U W⟩
    exact fun heq ↦ hne (Submodule.map_injective_of_injective e.injective heq)

/-- For a constant-dimension-$k$ subspace code $C$ in a finite-dimensional space $V$ and
$1 \le d \le k$, `HasMinSubspaceDist (2 * d) C` holds if and only if no two distinct codewords
in $C$ contain a common $(k - d + 1)$-dimensional subspace. -/
theorem hasMinSubspaceDist_two_mul_iff_no_common_subspace [FiniteDimensional F V]
    {k d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) {C : Set (Submodule F V)}
    (hdim : SubspaceCode.IsConstantDimCode k C) :
    HasMinSubspaceDist (2 * d) C ↔
      ∀ W : Grassmannian F (k - d + 1) V,
        ∀ U₁ ∈ C, ∀ U₂ ∈ C, U₁ ≠ U₂ → ¬ (W.submodule ≤ U₁ ∧ W.submodule ≤ U₂) := by
  constructor
  · intro hmin W U₁ hU₁ U₂ hU₂ hne ⟨hW1, hW2⟩
    have hdist := hmin U₁ hU₁ U₂ hU₂ hne
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim U₁ hU₁) (hdim U₂ hU₂)]
      at hdist
    have hinf : W.submodule ≤ U₁ ⊓ U₂ := le_inf hW1 hW2
    have hfin_le : k - d + 1 ≤ Module.finrank F ↥(U₁ ⊓ U₂) := by
      rw [← W.finrank_submodule]
      exact Submodule.finrank_mono hinf
    omega
  · intro hno U₁ hU₁ U₂ hU₂ hne
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim U₁ hU₁) (hdim U₂ hU₂)]
    by_contra hlt
    have hge : k - d + 1 ≤ Module.finrank F ↥(U₁ ⊓ U₂) := by omega
    obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (U₁ ⊓ U₂) hge
    let Wg : Grassmannian F (k - d + 1) V := ⟨W, inferInstance, hW_dim⟩
    exact hno Wg U₁ hU₁ U₂ hU₂ hne ⟨hW_le.trans inf_le_left, hW_le.trans inf_le_right⟩

end MinSubspaceDist

/-! ### 2. Finteness of `Grassmannian` and subspace $t$-$(v, k, \lambda)$ designs -/

section SubspaceDesignTheory

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Over a finite division ring $F$, the Grassmannian `Grassmannian F k V` of a finite-dimensional
left vector space $V$ is finite. -/
instance instFiniteGrassmannian [Finite F] [FiniteDimensional F V] (k : ℕ) :
    Finite (Grassmannian F k V) := by
  have : Finite V := Module.finite_of_finite F
  exact Subtype.finite

/-- The cardinality of $\mathrm{Gr}_F(k, V)$ over a finite division ring $F$ is
$\binom{\dim_F V}{k}_{|F|}$. -/
theorem natCard_grassmannian [Finite F] [FiniteDimensional F V] (k : ℕ) :
    Nat.card (Grassmannian F k V) = qBinom (Nat.card F) (Module.finrank F V) k := by
  have heq : Grassmannian F k V ≃ {U : Submodule F V // Module.finrank F U = k} :=
    { toFun := fun U ↦ ⟨U.submodule, U.finrank_submodule⟩
      invFun := fun U ↦ ⟨U.1, inferInstance, U.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Submodule.natCard_finrank_eq]

/-- A multiset $B$ of subspaces of $V$ is a *subspace $t$-$(v, k, \lambda)$ design* ($q$-design) if
$\dim_F V = v$, $t \le k \le v$, every $q$-block $U \in B$ has $\dim_F U = k$, and every
$t$-dimensional subspace $T \in \mathrm{Gr}_F(t, V)$ is contained in exactly $\lambda$ $q$-blocks
of $B$ (counted with multiplicity). -/
@[expose]
def IsSubspaceDesign (t v k l : ℕ)
    (B : Multiset (Submodule F V)) : Prop :=
  Module.finrank F V = v ∧ t ≤ k ∧ k ≤ v ∧ (∀ U ∈ B, Module.finrank F U = k) ∧
    ∀ T : Grassmannian F t V,
      (by classical exact (B.filter fun U ↦ T.submodule ≤ U).card) = l

/-- Definitional unfolding of `PaperLib.SubspaceDesign.IsSubspaceDesign`. -/
theorem isSubspaceDesign_def (t v k l : ℕ)
    (B : Multiset (Submodule F V)) :
    IsSubspaceDesign t v k l B =
      (Module.finrank F V = v ∧ t ≤ k ∧ k ≤ v ∧ (∀ U ∈ B, Module.finrank F U = k) ∧
        ∀ T : Grassmannian F t V,
          (by classical exact (B.filter fun U ↦ T.submodule ≤ U).card) = l) := rfl

/-- A *subspace Steiner system* ($q$-analogue of a $t$-$(v, k, 1)$ Steiner system) is a subspace
$t$-$(v, k, 1)$ design. -/
@[expose]
def IsSubspaceSteinerSystem (t v k : ℕ)
    (B : Multiset (Submodule F V)) : Prop :=
  IsSubspaceDesign t v k 1 B

/-- Definitional unfolding of `PaperLib.SubspaceDesign.IsSubspaceSteinerSystem`. -/
theorem isSubspaceSteinerSystem_def (t v k : ℕ)
    (B : Multiset (Submodule F V)) :
    IsSubspaceSteinerSystem t v k B = IsSubspaceDesign t v k 1 B := rfl

@[simp, grind =]
theorem isSubspaceSteinerSystem_iff {t v k : ℕ}
    {B : Multiset (Submodule F V)} :
    IsSubspaceSteinerSystem t v k B ↔ IsSubspaceDesign t v k 1 B := Iff.rfl

/-- Every subspace Steiner system ($\lambda = 1$) has no repeated $q$-blocks (`B.Nodup`). -/
theorem IsSubspaceSteinerSystem.nodup [FiniteDimensional F V] {t v k : ℕ}
    {B : Multiset (Submodule F V)} (hB : IsSubspaceSteinerSystem t v k B) :
    B.Nodup := by
  classical
  obtain ⟨_, htk, _, hdim, hcov⟩ := hB
  rw [Multiset.nodup_iff_count_le_one]
  intro U
  by_cases hU : U ∈ B
  · obtain ⟨T, hTU, hTdim⟩ := Submodule.exists_le_and_finrank_eq U (htk.trans_eq (hdim U hU).symm)
    let Tg : Grassmannian F t V := ⟨T, inferInstance, hTdim⟩
    have h1 := hcov Tg
    have hcnt : B.count U = (B.filter fun W ↦ Tg.submodule ≤ W).count U := by
      rw [Multiset.count_filter_of_pos (p := fun W ↦ Tg.submodule ≤ W) hTU]
    calc B.count U
        = (B.filter fun W ↦ Tg.submodule ≤ W).count U := hcnt
      _ ≤ (B.filter fun W ↦ Tg.submodule ≤ W).card := Multiset.count_le_card U _
      _ = 1 := h1
  · rw [Multiset.count_eq_zero.mpr hU]; exact zero_le_one

/-- Double-counting identity for a subspace $t$-$(v, k, \lambda)$ design above any $s$-subspace
$S \in \mathrm{Gr}_F(s, V)$ ($s \le t$):
$\#\{U \in B \mid S \le U\} \cdot \binom{k - s}{t - s}_q = \lambda \binom{v - s}{t - s}_q$. -/
theorem IsSubspaceDesign.card_filter_le_mul_qBinom_eq [Finite F] [FiniteDimensional F V]
    {t v k l : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceDesign t v k l B)
    {s : ℕ} (hst : s ≤ t) (S : Grassmannian F s V) :
    (by classical exact (B.filter fun U ↦ S.submodule ≤ U).card) *
        qBinom (Nat.card F) (k - s) (t - s) =
      l * qBinom (Nat.card F) (v - s) (t - s) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (Grassmannian F t V) := Fintype.ofFinite _
  have ⟨hv, _, _, hdim, hcov⟩ := hB
  set q := Nat.card F
  -- Double count `(U, T)` with `U ∈ B`, `T : Grassmannian F t V`, and `S ≤ T ≤ U`.
  let f : Submodule F V → ℕ := fun U ↦
    if S.submodule ≤ U then
      (Finset.univ.filter fun T : Grassmannian F t V ↦
        S.submodule ≤ T.submodule ∧ T.submodule ≤ U).card
    else 0
  have hf_val : ∀ U ∈ B, f U =
      if S.submodule ≤ U then qBinom q (k - s) (t - s) else 0 := by
    intro U hU
    dsimp [f]
    split_ifs with hSU
    · have hcard := Submodule.natCard_le_and_le_and_finrank_eq hSU (t - s)
      rw [hdim U hU, S.finrank_submodule] at hcard
      have heqv : {T : Grassmannian F t V // S.submodule ≤ T.submodule ∧ T.submodule ≤ U} ≃
          {W : Submodule F V // S.submodule ≤ W ∧ W ≤ U ∧
            Module.finrank F W = s + (t - s)} :=
        { toFun := fun ⟨T, hST, hTU⟩ ↦ ⟨T.submodule, hST, hTU, by
            rw [T.finrank_submodule]; omega⟩
          invFun := fun ⟨W, hSW, hWU, hWdim⟩ ↦ ⟨⟨W, inferInstance, by omega⟩, hSW, hWU⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
      have h1 : (Finset.univ.filter fun T : Grassmannian F t V ↦
          S.submodule ≤ T.submodule ∧ T.submodule ≤ U).card =
          Nat.card {T : Grassmannian F t V // S.submodule ≤ T.submodule ∧ T.submodule ≤ U} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact h1.trans ((Nat.card_congr heqv).trans hcard)
    · rfl
  have hsum_B_gen : ∀ M : Multiset (Submodule F V),
      (M.map fun U ↦ if S.submodule ≤ U then qBinom q (k - s) (t - s) else 0).sum =
        (M.filter fun U ↦ S.submodule ≤ U).card * qBinom q (k - s) (t - s) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
      by_cases hSa : S.submodule ≤ a <;> simp [hSa, add_mul, add_comm]
  have hsum_B : (B.map f).sum =
      (B.filter fun U ↦ S.submodule ≤ U).card * qBinom q (k - s) (t - s) := by
    rw [Multiset.map_congr rfl hf_val, hsum_B_gen]
  have hsum_T : ∀ M : Multiset (Submodule F V), (M.map f).sum =
      ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F t V ↦ S.submodule ≤ T.submodule),
        (M.filter fun U ↦ T.submodule ≤ U).card := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      dsimp [f]
      by_cases hSa : S.submodule ≤ a
      · simp only [hSa, ↓reduceIte]
        have hsplit : ∀ T ∈ Finset.univ.filter
            (fun T : Grassmannian F t V ↦ S.submodule ≤ T.submodule),
            (Multiset.filter (fun U ↦ T.submodule ≤ U) (a ::ₘ M)).card =
              (if T.submodule ≤ a then 1 else 0) +
                (Multiset.filter (fun U ↦ T.submodule ≤ U) M).card := by
          intro T _
          rw [Multiset.filter_cons]
          by_cases hTa : T.submodule ≤ a <;> simp [hTa, add_comm]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
        congr 2
        ext T; simp
      · simp only [hSa, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hST : S.submodule ≤ T.submodule := (Finset.mem_filter.mp hT).2
        have hnot : ¬ T.submodule ≤ a := fun hTa ↦ hSa (hST.trans hTa)
        rw [Multiset.filter_cons]
        simp [hnot]
  have hT_card : (Finset.univ.filter
      (fun T : Grassmannian F t V ↦ S.submodule ≤ T.submodule)).card =
      qBinom q (v - s) (t - s) := by
    have hcard := Submodule.natCard_le_and_le_and_finrank_eq
      (hua := (le_top : S.submodule ≤ ⊤)) (t - s)
    rw [finrank_top, hv, S.finrank_submodule] at hcard
    have heqv : {T : Grassmannian F t V // S.submodule ≤ T.submodule} ≃
        {W : Submodule F V // S.submodule ≤ W ∧ W ≤ ⊤ ∧
          Module.finrank F W = s + (t - s)} :=
      { toFun := fun ⟨T, hST⟩ ↦ ⟨T.submodule, hST, le_top, by
          rw [T.finrank_submodule]; omega⟩
        invFun := fun ⟨W, hSW, _, hWdim⟩ ↦ ⟨⟨W, inferInstance, by omega⟩, hSW⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr heqv).trans hcard
  have hsum_T_eval :
      ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F t V ↦ S.submodule ≤ T.submodule),
        (B.filter fun U ↦ T.submodule ≤ U).card = l * qBinom q (v - s) (t - s) := by
    have hconst : ∀ T ∈ Finset.univ.filter
        (fun T : Grassmannian F t V ↦ S.submodule ≤ T.submodule),
        (B.filter fun U ↦ T.submodule ≤ U).card = l := fun T _ ↦ hcov T
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hT_card, smul_eq_mul, mul_comm]
  exact hsum_B.symm.trans ((hsum_T B).trans hsum_T_eval)

/-- Total block-counting identity for a subspace $t$-$(v, k, \lambda)$ design over a finite
division ring $F$ of cardinality $q$: $|B| \cdot \binom{k}{t}_q = \lambda \cdot \binom{v}{t}_q$. -/
theorem IsSubspaceDesign.card_mul_qBinom_eq [Finite F] [FiniteDimensional F V]
    {t v k l : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceDesign t v k l B) :
    B.card * qBinom (Nat.card F) k t = l * qBinom (Nat.card F) v t := by
  classical
  let S₀ : Grassmannian F 0 V := Grassmannian.defaultZero F V
  have h := hB.card_filter_le_mul_qBinom_eq (Nat.zero_le t) S₀
  have hbot : S₀.submodule = ⊥ := Grassmannian.defaultZero_submodule
  have hfilt : B.filter (fun U ↦ S₀.submodule ≤ U) = B := by
    rw [Multiset.filter_eq_self]
    intro U _; rw [hbot]; exact bot_le
  simpa [hfilt] using h

/-- Downward strength reduction for subspace designs: every $t$-$(v, k, \lambda)$ subspace design
over a finite division ring $F$ is also an $s$-$(v, k, \lambda_s)$ subspace design for any
$s \le t$, with exact replication number
$\lambda_s = \lambda \binom{v - s}{t - s}_{|F|} / \binom{k - s}{t - s}_{|F|}$. -/
theorem IsSubspaceDesign.of_le [Finite F] [FiniteDimensional F V]
    {t v k l : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceDesign t v k l B)
    {s : ℕ} (hst : s ≤ t) :
    IsSubspaceDesign s v k
      (l * qBinom (Nat.card F) (v - s) (t - s) / qBinom (Nat.card F) (k - s) (t - s)) B ∧
      qBinom (Nat.card F) (k - s) (t - s) ∣ l * qBinom (Nat.card F) (v - s) (t - s) := by
  classical
  have ⟨hv, htk, hkv, hdim, _⟩ := hB
  have hden_pos : 0 < qBinom (Nat.card F) (k - s) (t - s) :=
    Nat.qBinom_pos (Nat.card F) (by omega : t - s ≤ k - s)
  have hdvd : qBinom (Nat.card F) (k - s) (t - s) ∣ l * qBinom (Nat.card F) (v - s) (t - s) := by
    obtain ⟨S₀, _, hS₀_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
      (by rw [finrank_top, hv]; omega : s ≤ Module.finrank F (⊤ : Submodule F V))
    let Sg : Grassmannian F s V := ⟨S₀, inferInstance, hS₀_dim⟩
    exact ⟨(B.filter fun U ↦ Sg.submodule ≤ U).card,
      (hB.card_filter_le_mul_qBinom_eq hst Sg).symm.trans (mul_comm _ _)⟩
  refine ⟨⟨hv, hst.trans htk, hkv, hdim, fun S ↦ ?_⟩, hdvd⟩
  have heq := hB.card_filter_le_mul_qBinom_eq hst S
  exact (Nat.eq_div_of_mul_eq_left hden_pos.ne' heq)

/-- Every subspace $t$-$(v, k, 1)$ Steiner system induces a constant-dimension-$k$ subspace code
`{U | U ∈ B}` of cardinality `B.card` with `HasMinSubspaceDist (2 * (k - t + 1))`. -/
theorem IsSubspaceSteinerSystem.hasMinSubspaceDist [FiniteDimensional F V]
    {t v k : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceSteinerSystem t v k B) :
    SubspaceCode.IsConstantDimCode k {U | U ∈ B} ∧
      ({U | U ∈ B} : Set (Submodule F V)).ncard = B.card ∧
      HasMinSubspaceDist (2 * (k - t + 1)) {U | U ∈ B} := by
  classical
  have hnodup := hB.nodup
  obtain ⟨_, htk, _, hdim, hcov⟩ := hB
  have hset_eq : ({U | U ∈ B} : Set (Submodule F V)) = ↑B.toFinset := by ext U; simp
  refine ⟨fun U hU ↦ hdim U hU, ?_, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩
  · rw [hset_eq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup]
  · rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim U₁ hU₁) (hdim U₂ hU₂)]
    by_contra hlt
    have hinf_ge : t ≤ Module.finrank F ↥(U₁ ⊓ U₂) := by omega
    obtain ⟨T, hT_le, hT_dim⟩ := Submodule.exists_le_and_finrank_eq (U₁ ⊓ U₂) hinf_ge
    let Tg : Grassmannian F t V := ⟨T, inferInstance, hT_dim⟩
    have h1 := hcov Tg
    have hmem1 : U₁ ∈ B.filter (fun U ↦ Tg.submodule ≤ U) :=
      Multiset.mem_filter.mpr ⟨hU₁, hT_le.trans inf_le_left⟩
    have hmem2 : U₂ ∈ B.filter (fun U ↦ Tg.submodule ≤ U) :=
      Multiset.mem_filter.mpr ⟨hU₂, hT_le.trans inf_le_right⟩
    obtain ⟨W, hW⟩ := Multiset.card_eq_one.mp h1
    rw [hW, Multiset.mem_singleton] at hmem1 hmem2
    exact hne (hmem1.trans hmem2.symm)

/-- Non-degenerate intersection attainment in a subspace $t$-$(v, k, 1)$ Steiner system when
$1 \le t$ and $k < v$: for every $(t - 1)$-dimensional subspace $W \le V$, there exist
$t$-dimensional subspaces $T_1, T_2 \le V$ with $T_1 \sqcap T_2 = W$ contained in distinct blocks
$B_1 \ne B_2 \in B$ satisfying $B_1 \sqcap B_2 = W$ and $d_S(B_1, B_2) = 2(k - t + 1)$. -/
theorem IsSubspaceSteinerSystem.exists_ne_and_inf_eq_of_lt [FiniteDimensional F V]
    {t v k : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceSteinerSystem t v k B)
    (ht1 : 1 ≤ t) (hkv : k < v) {W : Submodule F V} (hW : Module.finrank F W = t - 1) :
    ∃ T₁ T₂ B₁ B₂ : Submodule F V,
      Module.finrank F T₁ = t ∧ Module.finrank F T₂ = t ∧ T₁ ⊓ T₂ = W ∧
      B₁ ∈ B ∧ B₂ ∈ B ∧ B₁ ≠ B₂ ∧ T₁ ≤ B₁ ∧ T₂ ≤ B₂ ∧ B₁ ⊓ B₂ = W ∧
      SubspaceCode.subspaceDist B₁ B₂ = 2 * (k - t + 1) := by
  classical
  have ⟨hv, htk, _, hdim, hcov⟩ := hB
  -- Step 1: Extend `W` (dimension `t - 1`) to a `t`-dimensional subspace `T₁ ≤ ⊤`.
  obtain ⟨T₁, hT₁_dim, hT₁_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq W W
    le_rfl (d := 1) (by rw [hv, hW]; omega)
  have hWT₁ : W ≤ T₁ := by rw [← hT₁_inf]; exact inf_le_left
  have hT₁_eq : Module.finrank F T₁ = t := by rw [hT₁_dim, hW]; omega
  let T₁g : Grassmannian F t V := ⟨T₁, inferInstance, hT₁_eq⟩
  obtain ⟨B₁, hB₁_filt⟩ := Multiset.card_eq_one.mp (hcov T₁g)
  have hB₁_mem_filt : B₁ ∈ B.filter (fun U ↦ T₁g.submodule ≤ U) := by
    rw [hB₁_filt]; exact Multiset.mem_singleton_self B₁
  obtain ⟨hB₁_mem, hT₁_B₁⟩ := Multiset.mem_filter.mp hB₁_mem_filt
  -- Step 2: Extend `W ≤ B₁` by `1` dimension outside `B₁` (since `dim B₁ = k < v`).
  obtain ⟨T₂, hT₂_dim, hT₂_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq B₁ W
    (hWT₁.trans hT₁_B₁) (d := 1) (by rw [hv, hdim B₁ hB₁_mem]; omega)
  have hT₂_eq : Module.finrank F T₂ = t := by rw [hT₂_dim, hW]; omega
  let T₂g : Grassmannian F t V := ⟨T₂, inferInstance, hT₂_eq⟩
  obtain ⟨B₂, hB₂_filt⟩ := Multiset.card_eq_one.mp (hcov T₂g)
  have hB₂_mem_filt : B₂ ∈ B.filter (fun U ↦ T₂g.submodule ≤ U) := by
    rw [hB₂_filt]; exact Multiset.mem_singleton_self B₂
  obtain ⟨hB₂_mem, hT₂_B₂⟩ := Multiset.mem_filter.mp hB₂_mem_filt
  have hB₁_ne_B₂ : B₁ ≠ B₂ := by
    intro heq
    rw [← heq] at hT₂_B₂
    have hT₂_eq_W : T₂ = W := (inf_eq_left.mpr hT₂_B₂).symm.trans hT₂_inf
    rw [hT₂_eq_W, hW] at hT₂_eq
    omega
  have hT₁_inf_T₂ : T₁ ⊓ T₂ = W := by
    apply le_antisymm
    · calc T₁ ⊓ T₂ ≤ B₁ ⊓ T₂ := inf_le_inf_right T₂ hT₁_B₁
        _ = W := by rw [inf_comm, hT₂_inf]
    · exact le_inf hWT₁ (hT₂_inf ▸ inf_le_left)
  have hB₁_inf_B₂ : B₁ ⊓ B₂ = W := by
    have hW_le : W ≤ B₁ ⊓ B₂ :=
      le_inf (hWT₁.trans hT₁_B₁) ((hT₂_inf ▸ inf_le_left : W ≤ T₂).trans hT₂_B₂)
    have hdist_ge := hB.hasMinSubspaceDist.2.2 B₁ hB₁_mem B₂ hB₂_mem hB₁_ne_B₂
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim B₁ hB₁_mem)
      (hdim B₂ hB₂_mem)] at hdist_ge
    have hdim_le : Module.finrank F ↥(B₁ ⊓ B₂) ≤ t - 1 := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hW_le
      (le_antisymm (Submodule.finrank_mono hW_le) (hW.symm ▸ hdim_le))).symm
  have hdist_eq : SubspaceCode.subspaceDist B₁ B₂ = 2 * (k - t + 1) := by
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim B₁ hB₁_mem)
      (hdim B₂ hB₂_mem), hB₁_inf_B₂, hW]
    omega
  exact ⟨T₁, T₂, B₁, B₂, hT₁_eq, hT₂_eq, hT₁_inf_T₂, hB₁_mem, hB₂_mem, hB₁_ne_B₂,
    hT₁_B₁, hT₂_B₂, hB₁_inf_B₂, hdist_eq⟩

/-- When $1 \le t$ and $k < v$, the block set `{U | U ∈ B}` of any subspace $t$-$(v, k, 1)$
Steiner system is nontrivial and has exact minimum subspace distance $2(k - t + 1)$. -/
theorem IsSubspaceSteinerSystem.minSubspaceDist_eq [FiniteDimensional F V]
    {t v k : ℕ} {B : Multiset (Submodule F V)} (hB : IsSubspaceSteinerSystem t v k B)
    (ht1 : 1 ≤ t) (hkv : k < v) :
    ({U | U ∈ B} : Set (Submodule F V)).Nontrivial ∧
      minSubspaceDist {U | U ∈ B} = 2 * (k - t + 1) := by
  have ⟨hv, htk, _, _, _⟩ := hB
  obtain ⟨W, _, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (h := t - 1) (by rw [finrank_top, hv]; omega)
  obtain ⟨_, _, B₁, B₂, _, _, _, hB₁, hB₂, hne, _, _, _, hdist⟩ :=
    hB.exists_ne_and_inf_eq_of_lt ht1 hkv hW_dim
  have hnt : ({U | U ∈ B} : Set (Submodule F V)).Nontrivial := ⟨B₁, hB₁, B₂, hB₂, hne⟩
  exact ⟨hnt, (minSubspaceDist_eq_iff hnt).mpr
    ⟨hB.hasMinSubspaceDist.2.2, B₁, hB₁, B₂, hB₂, hne, hdist⟩⟩

end SubspaceDesignTheory

/-! ### 3. Grassmannian subspace incidence matrix and $0/1$ Diophantine systems -/

section IncidenceDiophantine

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A vector $x : \iota \to \mathbb{N}$ is a *$(0/1)$-vector* if $x_i \in \{0, 1\}$ for all $i$. -/
@[expose]
def IsZeroOneVec {ι : Type*} (x : ι → ℕ) : Prop :=
  ∀ i : ι, x i = 0 ∨ x i = 1

/-- Definitional unfolding of `PaperLib.SubspaceDesign.IsZeroOneVec`. -/
theorem isZeroOneVec_def {ι : Type*} (x : ι → ℕ) :
    IsZeroOneVec x = ∀ i : ι, x i = 0 ∨ x i = 1 := rfl

@[grind =]
theorem isZeroOneVec_iff {ι : Type*} {x : ι → ℕ} :
    IsZeroOneVec x ↔ ∀ i : ι, x i = 0 ∨ x i = 1 := Iff.rfl

variable (F V) in
/-- The Grassmannian subspace incidence matrix
$M : \mathrm{Gr}_F(s, V) \times \mathrm{Gr}_F(k, V) \to \mathbb{N}$ with entry $M_{W, U} = 1$ if
$W \le U$ and $0$ otherwise. -/
noncomputable def subspaceIncidenceMatrix (s k : ℕ) :
    Matrix (Grassmannian F s V) (Grassmannian F k V) ℕ :=
  Matrix.of fun W U ↦ by classical exact if W.submodule ≤ U.submodule then 1 else 0

variable (F V) in
/-- Definitional unfolding of `PaperLib.SubspaceDesign.subspaceIncidenceMatrix`. -/
theorem subspaceIncidenceMatrix_def (s k : ℕ) :
    subspaceIncidenceMatrix F V s k =
      Matrix.of fun W U ↦ by classical exact if W.submodule ≤ U.submodule then 1 else 0 := by rfl

@[simp]
theorem subspaceIncidenceMatrix_apply_of_le {s k : ℕ}
    {W : Grassmannian F s V} {U : Grassmannian F k V} (h : W.submodule ≤ U.submodule) :
    subspaceIncidenceMatrix F V s k W U = 1 := by
  simp [subspaceIncidenceMatrix_def, h]

@[simp]
theorem subspaceIncidenceMatrix_apply_of_not_le {s k : ℕ}
    {W : Grassmannian F s V} {U : Grassmannian F k V} (h : ¬ W.submodule ≤ U.submodule) :
    subspaceIncidenceMatrix F V s k W U = 0 := by
  simp [subspaceIncidenceMatrix_def, h]

/-- An entry `subspaceIncidenceMatrix F V s k W U` equals $1$ if and only if $W \le U$. -/
theorem subspaceIncidenceMatrix_apply_eq_one_iff {s k : ℕ}
    (W : Grassmannian F s V) (U : Grassmannian F k V) :
    subspaceIncidenceMatrix F V s k W U = 1 ↔ W.submodule ≤ U.submodule := by
  classical
  by_cases h : W.submodule ≤ U.submodule <;> simp [h]

/-- Coordinate-free `finsum` Diophantine characterization of constant-dimension-$k$ codes with
$m$ codewords and minimum subspace distance at least $2d$ ($1 \le d \le k$). -/
theorem exists_constantDimCode_iff_finsum_subspaceIncidenceMatrix
    [Finite F] [FiniteDimensional F V] {k d m : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (∃ C : Set (Submodule F V),
      SubspaceCode.IsConstantDimCode k C ∧ C.ncard = m ∧ HasMinSubspaceDist (2 * d) C) ↔
    (∃ x : Grassmannian F k V → ℕ,
      IsZeroOneVec x ∧ (∑ᶠ U, x U) = m ∧
        ∀ W : Grassmannian F (k - d + 1) V,
          (∑ᶠ U, subspaceIncidenceMatrix F V (k - d + 1) k W U * x U) ≤ 1) := by
  classical
  have : Fintype (Grassmannian F k V) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  constructor
  · rintro ⟨C, hdim, hcard, hmin⟩
    let x : Grassmannian F k V → ℕ := fun U ↦ if U.submodule ∈ C then 1 else 0
    have hx01 : IsZeroOneVec x := fun U ↦ by dsimp [x]; split_ifs <;> simp
    have hC_eq : C = Grassmannian.submodule ''
        ((Finset.univ.filter fun U : Grassmannian F k V ↦ U.submodule ∈ C) :
          Set (Grassmannian F k V)) := by
      ext U
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hU ↦ ⟨⟨U, inferInstance, hdim U hU⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hx_sum : ∑ U : Grassmannian F k V, x U = m := by
      rw [← hcard, hC_eq, Set.ncard_image_of_injective _ Grassmannian.submodule_injective,
        Set.ncard_coe_finset]
      simp [x, Finset.sum_boole]
    refine ⟨x, hx01, hx_sum, fun W ↦ ?_⟩
    have hno := (hasMinSubspaceDist_two_mul_iff_no_common_subspace hd1 hdk hdim).mp hmin W
    have hle1 : (Finset.univ.filter fun U : Grassmannian F k V ↦
        W.submodule ≤ U.submodule ∧ U.submodule ∈ C).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro U₁ h₁ U₂ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      by_contra hne
      exact hno U₁.submodule h₁.2 U₂.submodule h₂.2
        (Grassmannian.submodule_injective.ne hne) ⟨h₁.1, h₂.1⟩
    have hsum_eq : ∑ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x U =
        (Finset.univ.filter fun U : Grassmannian F k V ↦
          W.submodule ≤ U.submodule ∧ U.submodule ∈ C).card := by
      have hterm : ∀ U : Grassmannian F k V,
          subspaceIncidenceMatrix F V (k - d + 1) k W U * x U =
            if W.submodule ≤ U.submodule ∧ U.submodule ∈ C then 1 else 0 := by
        intro U
        by_cases hWU : W.submodule ≤ U.submodule <;> by_cases hUC : U.submodule ∈ C <;>
          simp [x, hWU, hUC]
      simp [hterm, Finset.sum_boole]
    exact hsum_eq ▸ hle1
  · rintro ⟨x, hx01, hx_sum, hMx⟩
    let S : Finset (Grassmannian F k V) := Finset.univ.filter fun U ↦ x U = 1
    let C : Set (Submodule F V) := Grassmannian.submodule '' (S : Set (Grassmannian F k V))
    have hdim : SubspaceCode.IsConstantDimCode k C := by
      rintro _ ⟨U, _, rfl⟩; exact U.finrank_submodule
    have hx_ite : ∀ U : Grassmannian F k V, x U = if U ∈ S then 1 else 0 := by
      intro U
      rcases hx01 U with h | h <;> simp [S, h]
    have hcard : C.ncard = m := by
      dsimp [C]
      rw [Set.ncard_image_of_injective _ Grassmannian.submodule_injective, Set.ncard_coe_finset]
      have hsum_S : ∑ U : Grassmannian F k V, x U = S.card := by
        conv_lhs => arg 2; ext U; rw [hx_ite U]
        simp
      exact hsum_S.symm.trans hx_sum
    refine ⟨C, hdim, hcard, (hasMinSubspaceDist_two_mul_iff_no_common_subspace hd1 hdk hdim).mpr ?_⟩
    rintro W _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne ⟨hW1, hW2⟩
    have hU₁_ne_U₂ : U₁ ≠ U₂ := fun h ↦ hne (congrArg _ h)
    have h1 := hMx W
    have hpair_sub : ({U₁, U₂} : Finset (Grassmannian F k V)) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : 2 ≤ ∑ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x U := by
      calc 2 = ({U₁, U₂} : Finset (Grassmannian F k V)).sum
            (fun U ↦ subspaceIncidenceMatrix F V (k - d + 1) k W U * x U) := by
            rw [Finset.sum_pair hU₁_ne_U₂, subspaceIncidenceMatrix_apply_of_le hW1,
              subspaceIncidenceMatrix_apply_of_le hW2,
              (Finset.mem_filter.mp hU₁).2, (Finset.mem_filter.mp hU₂).2]
        _ ≤ ∑ U : Grassmannian F k V,
            subspaceIncidenceMatrix F V (k - d + 1) k W U * x U :=
          Finset.sum_le_sum_of_subset hpair_sub
    omega

/-- Matrix-vector `M *ᵥ x ≤ 1` Diophantine characterization of constant-dimension-$k$ codes with
$m$ codewords and minimum subspace distance at least $2d$ ($1 \le d \le k$). -/
theorem exists_constantDimCode_iff_mulVec_subspaceIncidenceMatrix
    [Finite F] [FiniteDimensional F V] {k d m : ℕ}
    [Fintype (Grassmannian F k V)] (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (∃ C : Set (Submodule F V),
      SubspaceCode.IsConstantDimCode k C ∧ C.ncard = m ∧ HasMinSubspaceDist (2 * d) C) ↔
    (∃ x : Grassmannian F k V → ℕ,
      IsZeroOneVec x ∧ ∑ U, x U = m ∧
        subspaceIncidenceMatrix F V (k - d + 1) k *ᵥ x ≤ 1) := by
  rw [exists_constantDimCode_iff_finsum_subspaceIncidenceMatrix hd1 hdk]
  simp only [finsum_eq_sum_of_fintype, Pi.le_def, Pi.one_apply, Matrix.mulVec, dotProduct]

/-- Matrix-vector `M *ᵥ x = 1` Diophantine characterization of subspace $(k - d + 1)$-$(v, k, 1)$
Steiner systems with $b$ blocks ($1 \le d \le k \le \dim_F V$). -/
theorem exists_subspaceSteinerSystem_iff_mulVec_subspaceIncidenceMatrix
    [FiniteDimensional F V] {k d b : ℕ}
    [Fintype (Grassmannian F k V)] (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (hkv : k ≤ Module.finrank F V) :
    (∃ B : Multiset (Submodule F V),
      IsSubspaceSteinerSystem (k - d + 1) (Module.finrank F V) k B ∧ B.card = b) ↔
    (∃ x : Grassmannian F k V → ℕ,
      IsZeroOneVec x ∧ ∑ U, x U = b ∧
        subspaceIncidenceMatrix F V (k - d + 1) k *ᵥ x = 1) := by
  classical
  constructor
  · rintro ⟨B, hSt, hcard⟩
    have hnodup := hSt.nodup
    obtain ⟨_, _, _, hdim, hcov⟩ := hSt
    let x : Grassmannian F k V → ℕ := fun U ↦ if U.submodule ∈ B then 1 else 0
    have hx01 : IsZeroOneVec x := fun U ↦ by dsimp [x]; split_ifs <;> simp
    have hbij : B.toFinset = Finset.image Grassmannian.submodule
        (Finset.univ.filter fun U : Grassmannian F k V ↦ U.submodule ∈ B) := by
      ext U
      simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun hU ↦ ⟨⟨U, inferInstance, hdim U hU⟩, hU, rfl⟩,
        fun ⟨_, hUg, hEq⟩ ↦ hEq ▸ hUg⟩
    have hx_sum : ∑ U : Grassmannian F k V, x U = b := by
      rw [← hcard, ← Multiset.toFinset_card_of_nodup hnodup, hbij,
        Finset.card_image_of_injective _ Grassmannian.submodule_injective]
      simp [x, Finset.sum_boole]
    refine ⟨x, hx01, hx_sum, funext fun W ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply]
    have hfilt_card := hcov W
    have hfilt_eq : (B.filter fun U ↦ W.submodule ≤ U).toFinset =
        Finset.image Grassmannian.submodule
          (Finset.univ.filter fun U : Grassmannian F k V ↦
            W.submodule ≤ U.submodule ∧ U.submodule ∈ B) := by
      ext U
      simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hUB, hWU⟩ ↦ ⟨⟨U, inferInstance, hdim U hUB⟩, ⟨hWU, hUB⟩, rfl⟩,
        fun ⟨Ug, ⟨hWUg, hUgB⟩, hEq⟩ ↦ hEq ▸ ⟨hUgB, hWUg⟩⟩
    have hnodup_f : (B.filter fun U ↦ W.submodule ≤ U).Nodup := hnodup.filter _
    have hcard_f : (Finset.univ.filter fun U : Grassmannian F k V ↦
        W.submodule ≤ U.submodule ∧ U.submodule ∈ B).card = 1 := by
      rw [← Finset.card_image_of_injective _ Grassmannian.submodule_injective, ← hfilt_eq,
        Multiset.toFinset_card_of_nodup hnodup_f, hfilt_card]
    have hterm : ∀ U : Grassmannian F k V,
        subspaceIncidenceMatrix F V (k - d + 1) k W U * x U =
          if W.submodule ≤ U.submodule ∧ U.submodule ∈ B then 1 else 0 := by
      intro U
      by_cases hWU : W.submodule ≤ U.submodule <;> by_cases hUB : U.submodule ∈ B <;>
        simp [x, hWU, hUB]
    simp [hterm, Finset.sum_boole, hcard_f]
  · rintro ⟨x, hx01, hx_sum, hMx⟩
    let S : Finset (Grassmannian F k V) := Finset.univ.filter fun U ↦ x U = 1
    let B : Multiset (Submodule F V) := S.val.map Grassmannian.submodule
    have hx_ite : ∀ U : Grassmannian F k V, x U = if U ∈ S then 1 else 0 := by
      intro U
      rcases hx01 U with h | h <;> simp [S, h]
    have hcard : B.card = b := by
      dsimp [B]
      rw [Multiset.card_map, ← Finset.card_def]
      have hsum_S : ∑ U : Grassmannian F k V, x U = S.card := by
        conv_lhs => arg 2; ext U; rw [hx_ite U]
        simp
      exact hsum_S.symm.trans hx_sum
    refine ⟨B, ⟨rfl, by omega, hkv, ?_, fun W ↦ ?_⟩, hcard⟩
    · intro U hU
      obtain ⟨Ug, _, rfl⟩ := Multiset.mem_map.mp hU
      exact Ug.finrank_submodule
    · have hrow := congrFun hMx W
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply] at hrow
      have hterm : ∀ U : Grassmannian F k V,
          subspaceIncidenceMatrix F V (k - d + 1) k W U * x U =
            if U ∈ S ∧ W.submodule ≤ U.submodule then 1 else 0 := by
        intro U
        rw [hx_ite U]
        by_cases hUS : U ∈ S <;> by_cases hWU : W.submodule ≤ U.submodule <;>
          simp [hUS, hWU]
      simp only [hterm, Finset.sum_boole, Nat.cast_id] at hrow
      have hfilt_map : B.filter (fun U ↦ W.submodule ≤ U) =
          (S.val.filter fun U ↦ W.submodule ≤ U.submodule).map Grassmannian.submodule := by
        dsimp [B]; rw [Multiset.filter_map]; rfl
      rw [hfilt_map, Multiset.card_map]
      have hval_eq : (S.val.filter fun U ↦ W.submodule ≤ U.submodule).card =
          (Finset.univ.filter fun U : Grassmannian F k V ↦
            U ∈ S ∧ W.submodule ≤ U.submodule).card := by
        rw [← Finset.filter_val, ← Finset.card_def]
        congr 1; ext U; simp [Finset.mem_filter]
      exact hval_eq.trans hrow

/-- Every column $U \in \mathrm{Gr}_F(k, V)$ of `subspaceIncidenceMatrix F V s k` has sum
$\binom{k}{s}_{|F|}$. -/
theorem sum_col_subspaceIncidenceMatrix [Finite F] [FiniteDimensional F V] {s k : ℕ}
    [Fintype (Grassmannian F s V)] (U : Grassmannian F k V) :
    ∑ W : Grassmannian F s V, subspaceIncidenceMatrix F V s k W U =
      qBinom (Nat.card F) k s := by
  classical
  have hterm : ∀ W : Grassmannian F s V,
      subspaceIncidenceMatrix F V s k W U = if W.submodule ≤ U.submodule then 1 else 0 := by
    intro W; by_cases h : W.submodule ≤ U.submodule <;> simp [h]
  simp only [hterm, Finset.sum_boole, Nat.cast_id]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcard := Submodule.natCard_le_and_finrank_eq U.submodule s
  rw [U.finrank_submodule] at hcard
  have heqv : {W : Grassmannian F s V // W.submodule ≤ U.submodule} ≃
      {W : Submodule F V // W ≤ U.submodule ∧ Module.finrank F W = s} :=
    { toFun := fun ⟨W, hWU⟩ ↦ ⟨W.submodule, hWU, W.finrank_submodule⟩
      invFun := fun ⟨W, hWU, hdim⟩ ↦
        ⟨⟨W, (Submodule.isGrassmannianSubspace_iff s W).mpr ⟨inferInstance, hdim⟩⟩, hWU⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact (Nat.card_congr heqv).trans hcard

/-- Grassmannian incidence-counting upper bound: over a finite division ring $F$, every
constant-dimension-$k$ code $C \subseteq \mathcal{L}(V)$ with minimum subspace distance at least
$2d$ ($1 \le d \le k$) satisfies
$|C| \cdot \binom{k}{k - d + 1}_{|F|} \le \binom{\dim_F V}{k - d + 1}_{|F|}$. -/
theorem ncard_mul_qBinom_le_of_hasMinSubspaceDist [Finite F] [FiniteDimensional F V]
    {k d : ℕ} {C : Set (Submodule F V)} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (hdim : SubspaceCode.IsConstantDimCode k C) (hmin : HasMinSubspaceDist (2 * d) C) :
    C.ncard * qBinom (Nat.card F) k (k - d + 1) ≤
      qBinom (Nat.card F) (Module.finrank F V) (k - d + 1) := by
  classical
  have : Fintype (Grassmannian F k V) := Fintype.ofFinite _
  have : Fintype (Grassmannian F (k - d + 1) V) := Fintype.ofFinite _
  obtain ⟨x, _, hx_sum, hMx⟩ :=
    (exists_constantDimCode_iff_mulVec_subspaceIncidenceMatrix hd1 hdk).mp ⟨C, hdim, rfl, hmin⟩
  calc C.ncard * qBinom (Nat.card F) k (k - d + 1)
      = (∑ U : Grassmannian F k V, x U) * qBinom (Nat.card F) k (k - d + 1) := by rw [hx_sum]
    _ = ∑ U : Grassmannian F k V,
          (∑ W : Grassmannian F (k - d + 1) V,
            subspaceIncidenceMatrix F V (k - d + 1) k W U) * x U := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [sum_col_subspaceIncidenceMatrix, mul_comm]
    _ = ∑ W : Grassmannian F (k - d + 1) V,
          ∑ U : Grassmannian F k V,
            subspaceIncidenceMatrix F V (k - d + 1) k W U * x U := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ _W : Grassmannian F (k - d + 1) V, 1 :=
        Finset.sum_le_sum fun W _ ↦ by simpa [Matrix.mulVec, dotProduct] using hMx W
    _ = qBinom (Nat.card F) (Module.finrank F V) (k - d + 1) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          natCard_grassmannian, smul_eq_mul, mul_one]

end IncidenceDiophantine

/-! ### 4. Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- Concrete positive witness: all $1$-dimensional subspaces of $\mathbb{F}_2^2$ form a
$1$-$(2, 1, 1)$ subspace Steiner system of cardinality $3$ and minimum subspace distance $2$. -/
theorem isSubspaceSteinerSystem_lines_fin_two :
    ∃ B : Multiset (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      IsSubspaceSteinerSystem 1 2 1 B ∧ B.card = 3 ∧
        minSubspaceDist {U | U ∈ B} = 2 := by
  classical
  let S : Finset (Grassmannian (ZMod 2) 1 (Fin 2 → ZMod 2)) := Finset.univ
  let B : Multiset (Submodule (ZMod 2) (Fin 2 → ZMod 2)) := S.val.map Grassmannian.submodule
  have hSt : IsSubspaceSteinerSystem 1 2 1 B := by
    refine ⟨Module.finrank_fin_fun (ZMod 2), le_rfl, by norm_num, ?_, fun T ↦ ?_⟩
    · intro U hU
      obtain ⟨Ug, _, rfl⟩ := Multiset.mem_map.mp hU
      exact Ug.finrank_submodule
    · have hfilt : B.filter (fun U ↦ T.submodule ≤ U) = {T.submodule} := by
        dsimp [B]
        rw [Multiset.filter_map]
        have hsub_eq : ∀ U : Grassmannian (ZMod 2) 1 (Fin 2 → ZMod 2),
            ((fun U ↦ T.submodule ≤ U) ∘ Grassmannian.submodule) U ↔ U = T := by
          intro U
          dsimp only [Function.comp_apply]
          constructor
          · intro hle
            exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
              (T.finrank_submodule.trans U.finrank_submodule.symm)).symm
          · rintro rfl; exact le_rfl
        rw [Multiset.filter_congr fun U _ ↦ hsub_eq U]
        have h1 : S.val.filter (fun x ↦ x = T) = {T} := by
          rw [← Finset.filter_val]
          have : (S.filter fun x ↦ x = T) = {T} := by
            ext x
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact congrArg Finset.val this
        rw [h1, Multiset.map_singleton]
      simp [hfilt]
  have hcard : B.card = 3 := by
    have hc := hSt.card_mul_qBinom_eq
    rw [Nat.card_zmod, qBinom_self, mul_one, one_mul] at hc
    rw [hc]; rfl
  have hdist := (hSt.minSubspaceDist_eq le_rfl (by norm_num)).2
  exact ⟨B, hSt, hcard, hdist⟩

/-- Concrete negative witness: the empty multiset on $\mathbb{F}_2^2$ is not a $1$-$(2, 1, 1)$
subspace Steiner system. -/
theorem not_isSubspaceSteinerSystem_empty_fin_two :
    ¬ IsSubspaceSteinerSystem 1 2 1
      (0 : Multiset (Submodule (ZMod 2) (Fin 2 → ZMod 2))) := by
  intro h
  have hc := h.card_mul_qBinom_eq
  rw [Multiset.card_zero, zero_mul, Nat.card_zmod, one_mul] at hc
  exact (Nat.qBinom_pos 2 (by norm_num : 1 ≤ 2)).ne' hc.symm

end ConcreteWitnesses

end PaperLib.SubspaceDesign
