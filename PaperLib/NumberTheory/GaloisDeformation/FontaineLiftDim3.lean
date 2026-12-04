module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarized Rank-3 Fontaine–Laffaille, Archimedean, and Taylor–Wiles Tangent Balance

This module develops the concrete rank-`3` local and global linear-algebraic tangent theory
underlying Clozel, Harris, and Taylor's polarized group scheme `G_3` automorphy lifting
framework (Clozel–Harris–Taylor, Publ. Math. IHES 108, 2008, Lemma 2.1.3, Corollary 2.2.12,
Proposition 2.3.4, Proposition 2.3.5, and Lemma 2.4.1, together with Thorne, J. Inst. Math.
Jussieu 11, 2012, Section 3):

1. **Rank-`3` Fontaine–Laffaille filtered endomorphisms and local excess `3 d_v`**:
   Regular ascending Hodge–Tate triples `IsRegularHodgeTriple3`, contragredient weight
   reflection `dualHodgeTriple3`, Hodge span `hodgeSpan3`, crystalline width condition
   `IsFontaineLaffailleRange3`, Hodge-filtered submodule `hodgeFilZeroEnd3`, Borel submodule
   `filZeroEnd3` (`finrank = 6`), strict lower complement `strictLowerEnd3` (`finrank = 3`),
   quotient dimension `3`, and Fontaine–Laffaille local excess `flLocalExcess3 = 3 * d_v`.
2. **Trace pairing, odd complex conjugation (`h^0_v = 3`), and Taylor–Wiles projectors**:
   Nondegenerate trace form `tracePairing3`, odd involution `oddArchInvolution3` with `+1` and
   `-1` eigenspaces `oddArchFixedSubspace` (`finrank = 3`) and `oddArchMinusSubspace`
   (`finrank = 6`), explicit `LinearEquiv`s `oddArchFixedEquiv` and `oddArchMinusEquiv`,
   symmetric-unit involution `polarizedInvolution3` and `polarizedFixedSubspace` (`finrank = 3`,
   specialized to `stdOddConjGL3`), and split `(1 + 2)`-block Taylor–Wiles projectors
   `twProjector0`, `twProjectorComp` with Peirce summands `twTorusLine` (`finrank = 1`),
   `twCompBlock` (`finrank = 4`), and `twOffDiagBlock` (`finrank = 4`).
3. **Global polarized `G_3` Greenberg–Wiles Euler–Poincaré tangent-obstruction balance**:
   Totally real degree `totalRealDegree`, global Euler–Poincaré functional
   `greenbergWilesExcess`, concrete local excess `chtPlaceExcess` and archimedean fixed
   dimension `chtArchH0`, Poitou–Tate Fredholm index `poitouTateIndex`, minimal Selmer–dual-Selmer
   dimension equality (`Q = ∅`), and auxiliary Taylor–Wiles excess `|Q|`.
4. **Closed ground realizations and hypothesis-sharpness counterexamples**:
   Ground triples `stdHodgeTriple3`, `shiftedHodgeTriple3`, `collapsedHodgeTriple3`,
   `wideHodgeTriple3`, rational skew generator `ratSkewGenerator3`, cubic split profile
   `quadraticSplitDegrees`, unpolarized centralizer `diagSignCentralizer3` (`finrank = 5`),
   mod-`ℓ` `ZMod` realizations, and sharpness theorems for even conjugation, unpolarized `GL_3`
   conjugation, colliding Hodge weights, Fontaine–Laffaille width, and dual Selmer obstruction.

## Main declarations

* Part I: `IsRegularHodgeTriple3`, `isRegularHodgeTriple3_iff`, `dualHodgeTriple3`,
  `dualHodgeTriple3_involutive`, `isRegularHodgeTriple3_dual`, `hodgeSpan3`, `hodgeSpan3_dual`,
  `two_le_hodgeSpan3`, `IsFontaineLaffailleRange3`, `isRegular_of_flRange3`,
  `isFontaineLaffailleRange3_dual`, `isFontaineLaffaille_shift_mono`, `hodgeFilZeroEnd3`,
  `mem_hodgeFilZeroEnd3_iff`, `mul_mem_hodgeFilZeroEnd3`, `filZeroEnd3`, `mem_filZeroEnd3_iff`,
  `hodgeFilZeroEnd3_eq_filZeroEnd3`, `strictLowerEnd3`, `mem_strictLowerEnd3_iff`,
  `isCompl_filZero_strictLower`, `finrank_filZeroEnd3`, `finrank_strictLowerEnd3`,
  `finrank_quotient_filZeroEnd3`, `finrank_hodgeFilZeroEnd3_quot`, `flTangentDim3`,
  `flInvariantDim3`, `flLocalExcess3`, `flTangentDim3_eq_add_three_mul`,
  `cht_lemma_2_4_1_local_excess`.
* Part II: `tracePairing3`, `tracePairing3_symm`, `tracePairing3_single_right`,
  `eq_zero_of_forall_tracePairing3`, `tracePairing3_strictLower_self`, `oddArchInvolution3`,
  `oddArchInvolution3_invol_lie`, `oddArchFixedSubspace`, `mem_oddArchFixedSubspace_iff`,
  `lie_mem_oddArchFixedSubspace`, `oddArchMinusSubspace`, `mem_oddArchMinusSubspace_iff`,
  `isCompl_oddArchSubspaces`, `tracePairing3_oddArch_orthog`, `oddArchFixedEquiv`,
  `oddArchFixedEquiv_entries`, `oddArchMinusEquiv`, `oddArchMinusEquiv_corners`,
  `finrank_oddArchFixedSubspace`, `finrank_oddArchMinusSubspace`, `stdOddConjMatrix3`,
  `stdOddConjGL3`, `stdOddConjGL3_properties`, `polarizedInvolution3`,
  `polarizedInvolution3_involutive`, `polarizedFixedSubspace`,
  `lie_mem_polarizedFixedSubspace`, `finrank_polarizedFixedSubspace`,
  `finrank_polarizedFixed_stdOdd`, `twProjector0`, `twProjectorComp`, `twProjector0_mul_self`,
  `twProjectors_orthog_idempotent`, `trace_twProjectors`, `twTorusLine`, `twCompBlock`,
  `twOffDiagBlock`, `twTorusLine_eq_span`, `isCompl_twPeirceDecomp`, `finrank_twPeirceBlocks`,
  `tracePairing3_twPeirce_orthog`, `finrank_twRelaxedSubspace`.
* Part III: `totalRealDegree`, `totalRealDegree_singleton`, `greenbergWilesExcess`,
  `chtPlaceExcess`, `chtPlaceExcess_cases`, `chtArchH0`, `sum_chtArchH0_eq_three_mul`,
  `poitouTateIndex`, `poitouTateIndex_eq_finrank_sub`, `cht_prop_2_3_5_tw_excess`,
  `cht_prop_2_3_5_minimal_excess`, `cht_prop_2_3_5_minimal_balance`,
  `cht_prop_2_3_5_tw_selmer_dim`, `cht_prop_2_3_5_poitou_tate_tw`.
* Part IV: `stdHodgeTriple3`, `shiftedHodgeTriple3`, `collapsedHodgeTriple3`,
  `wideHodgeTriple3`, `ratSkewGenerator3`, `quadraticSplitDegrees`,
  `isFontaineLaffaille_stdTriple3`, `isFontaineLaffaille_shiftedSeven`,
  `ratSkewGenerator3_and_cubicSplit`, `zmod_prime_tangent_dimensions`, `diagSignCentralizer3`,
  `sharpness_even_arch_conjugation`, `sharpness_unpolarized_centralizer`,
  `sharpness_collapsed_hodge_weights`, `sharpness_fl_width_bound`,
  `sharpness_nonvanishing_dual_selmer`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.FontaineLiftDim3

open Matrix

/-! ### Internal finite-index extensionality and parity cancellation helpers -/

private theorem fin3_finrank_matrix (K : Type*) [Field K] :
    Module.finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

private theorem forall_fin3_pair {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0) (h11 : P 1 1)
    (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j : Fin 3, P i j
  | 0, 0 => h00 | 0, 1 => h01 | 0, 2 => h02
  | 1, 0 => h10 | 1, 1 => h11 | 1, 2 => h12
  | 2, 0 => h20 | 2, 1 => h21 | 2, 2 => h22

private theorem matrix3_ext_of_entries {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext (forall_fin3_pair h00 h01 h02 h10 h11 h12 h20 h21 h22)

private theorem fun2_ext {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := funext fun | 0 => h0 | 1 => h1

private theorem fun3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2

private theorem fun4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3

private theorem fun5_ext {α : Type*} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g := funext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4

private theorem fun6_ext {α : Type*} {f g : Fin 6 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5

private theorem eq_zero_of_eq_neg_self {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K}
    (hx : x = -x) : x = 0 := by
  have hsum : x + x = 0 := by
    nth_rw 2 [hx]
    exact add_neg_cancel x
  rcases mul_eq_zero.mp ((two_mul x).trans hsum) with h2z | hxz
  · exact False.elim (h2 h2z)
  · exact hxz

private theorem skew_diag_zero_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {X : Matrix (Fin 3) (Fin 3) K} (hX : Xᵀ = -X) (i : Fin 3) : X i i = 0 := by
  have hii := congrFun (congrFun hX i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
  exact eq_zero_of_eq_neg_self h2 hii

private theorem skew_swap_of_transpose_eq_neg {K : Type*} [Field K]
    {X : Matrix (Fin 3) (Fin 3) K} (hX : Xᵀ = -X) (i j : Fin 3) : X j i = - X i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun hX i) j

private theorem inv_transpose_eq_of_symm {K : Type*} [Field K] {J : GL (Fin 3) K}
    (hJ : J.valᵀ = J.val) : J.invᵀ = J.inv := by
  calc
    J.invᵀ = J.invᵀ * (J.val * J.inv) := by rw [J.val_inv, mul_one]
    _ = (J.invᵀ * J.valᵀ) * J.inv := by rw [hJ, Matrix.mul_assoc]
    _ = (J.val * J.inv)ᵀ * J.inv := by rw [Matrix.transpose_mul]
    _ = J.inv := by rw [J.val_inv, Matrix.transpose_one, one_mul]

/-! ### Part I: Rank-3 Fontaine–Laffaille Filtered Endomorphisms and Local Excess -/

/-- A rank-`3` Hodge–Tate weight triple `w : Fin 3 → ℤ` is regular if `w 0 < w 1 < w 2`. -/
def IsRegularHodgeTriple3 (w : Fin 3 → ℤ) : Prop := StrictMono w

/-- Propositional characterization of `IsRegularHodgeTriple3` via adjacent inequalities. -/
theorem isRegularHodgeTriple3_iff (w : Fin 3 → ℤ) :
    IsRegularHodgeTriple3 w ↔ w 0 < w 1 ∧ w 1 < w 2 := by
  refine ⟨fun hw ↦ ⟨hw (by decide : (0 : Fin 3) < 1), hw (by decide : (1 : Fin 3) < 2)⟩, ?_⟩
  rintro ⟨h01, h12⟩
  exact forall_fin3_pair
    (fun h ↦ False.elim ((by decide : ¬ ((0 : Fin 3) < 0)) h)) (fun _ ↦ h01)
    (fun _ ↦ lt_trans h01 h12) (fun h ↦ False.elim ((by decide : ¬ ((1 : Fin 3) < 0)) h))
    (fun h ↦ False.elim ((by decide : ¬ ((1 : Fin 3) < 1)) h)) (fun _ ↦ h12)
    (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 0)) h))
    (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 1)) h))
    (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 2)) h))

/-- Order-reversing negated dual of a rank-`3` Hodge–Tate weight triple. -/
def dualHodgeTriple3 (w : Fin 3 → ℤ) : Fin 3 → ℤ := fun i ↦ - w i.rev

/-- Contragredient weight duality is an involution on rank-`3` Hodge–Tate triples. -/
@[scoped simp] theorem dualHodgeTriple3_involutive (w : Fin 3 → ℤ) :
    dualHodgeTriple3 (dualHodgeTriple3 w) = w := by
  ext i
  simp [dualHodgeTriple3, Fin.rev_rev]

/-- Contragredient weight duality preserves regularity of rank-`3` Hodge–Tate triples. -/
theorem isRegularHodgeTriple3_dual {w : Fin 3 → ℤ} (hw : IsRegularHodgeTriple3 w) :
    IsRegularHodgeTriple3 (dualHodgeTriple3 w) := by
  rw [isRegularHodgeTriple3_iff] at hw ⊢
  have h0 : (0 : Fin 3).rev = 2 := by decide
  have h1 : (1 : Fin 3).rev = 1 := by decide
  have h2 : (2 : Fin 3).rev = 0 := by decide
  simp only [dualHodgeTriple3, h0, h1, h2]
  omega

/-- The outer Hodge–Tate span `w 2 - w 0` controlling crystalline Fontaine–Laffaille width. -/
def hodgeSpan3 (w : Fin 3 → ℤ) : ℤ := w 2 - w 0

/-- Contragredient weight reflection preserves the outer Hodge–Tate span. -/
@[scoped simp] theorem hodgeSpan3_dual (w : Fin 3 → ℤ) :
    hodgeSpan3 (dualHodgeTriple3 w) = hodgeSpan3 w := by
  have h0 : (0 : Fin 3).rev = 2 := by decide
  have h2 : (2 : Fin 3).rev = 0 := by decide
  simp only [hodgeSpan3, dualHodgeTriple3, h0, h2]
  ring

/-- Every regular rank-`3` Hodge–Tate triple has outer span at least `2`. -/
theorem two_le_hodgeSpan3 {w : Fin 3 → ℤ} (hw : IsRegularHodgeTriple3 w) :
    2 ≤ hodgeSpan3 w := by
  rw [isRegularHodgeTriple3_iff] at hw
  unfold hodgeSpan3
  omega

/-- CHT rank-`3` Fontaine–Laffaille range (`5 ≤ l`, regular `w`, `w 2 - w 0 ≤ l - 2`). -/
def IsFontaineLaffailleRange3 (l : ℕ) (w : Fin 3 → ℤ) : Prop :=
  5 ≤ l ∧ StrictMono w ∧ w 2 - w 0 ≤ (l : ℤ) - 2

/-- Any triple in the Fontaine–Laffaille range is regular and satisfies `hodgeSpan3 w ≤ l - 2`. -/
theorem isRegular_of_flRange3 {l : ℕ} {w : Fin 3 → ℤ} (hfl : IsFontaineLaffailleRange3 l w) :
    IsRegularHodgeTriple3 w ∧ hodgeSpan3 w ≤ (l : ℤ) - 2 :=
  ⟨hfl.2.1, hfl.2.2⟩

/-- The Fontaine–Laffaille range is stable under contragredient weight duality. -/
theorem isFontaineLaffailleRange3_dual {l : ℕ} {w : Fin 3 → ℤ}
    (hfl : IsFontaineLaffailleRange3 l w) :
    IsFontaineLaffailleRange3 l (dualHodgeTriple3 w) := by
  rcases hfl with ⟨hl, hw, hspan⟩
  have hspanEq : dualHodgeTriple3 w 2 - dualHodgeTriple3 w 0 = w 2 - w 0 := hodgeSpan3_dual w
  exact ⟨hl, isRegularHodgeTriple3_dual hw, by linarith⟩

/-- Uniform integer shifts and prime enlargement `l ≤ l'` preserve `IsFontaineLaffailleRange3`. -/
theorem isFontaineLaffaille_shift_mono {l l' : ℕ} {w : Fin 3 → ℤ} (c : ℤ)
    (hfl : IsFontaineLaffailleRange3 l w) (hll' : l ≤ l') :
    IsFontaineLaffailleRange3 l (fun i ↦ w i + c) ∧ IsFontaineLaffailleRange3 l' w := by
  rcases hfl with ⟨hl, hw, hspan⟩
  have hcast : (l : ℤ) ≤ (l' : ℤ) := Nat.cast_le.mpr hll'
  refine ⟨⟨hl, fun i j hij ↦ ?_, by linarith⟩, ⟨le_trans hl hll', hw, by linarith⟩⟩
  have hijw := hw hij
  linarith

/-- The `Fil^0` Hodge-filtered endomorphism `K`-submodule `{M | ∀ i j, w j < w i → M i j = 0}`. -/
def hodgeFilZeroEnd3 (K : Type*) [Field K] (w : Fin 3 → ℤ) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∀ i j : Fin 3, w j < w i → M i j = 0}
  add_mem' {M N} hM hN i j hij := by simp [hM i j hij, hN i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {M} hM i j hij := by simp [hM i j hij]

/-- Membership criterion for `hodgeFilZeroEnd3`. -/
@[scoped simp] theorem mem_hodgeFilZeroEnd3_iff {K : Type*} [Field K] {w : Fin 3 → ℤ}
    {M : Matrix (Fin 3) (Fin 3) K} :
    M ∈ hodgeFilZeroEnd3 K w ↔ ∀ i j : Fin 3, w j < w i → M i j = 0 := Iff.rfl

/-- `hodgeFilZeroEnd3 K w` contains `1` and is closed under matrix multiplication. -/
theorem mul_mem_hodgeFilZeroEnd3 {K : Type*} [Field K] (w : Fin 3 → ℤ) :
    (1 : Matrix (Fin 3) (Fin 3) K) ∈ hodgeFilZeroEnd3 K w ∧
      ∀ {M N : Matrix (Fin 3) (Fin 3) K},
        M ∈ hodgeFilZeroEnd3 K w → N ∈ hodgeFilZeroEnd3 K w → M * N ∈ hodgeFilZeroEnd3 K w := by
  refine ⟨fun i j hij ↦ Matrix.one_apply_ne (fun heq ↦ lt_irrefl _ (heq ▸ hij)), ?_⟩
  intro M N hM hN i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : w k < w i
  · rw [hM i k hki, zero_mul]
  · rw [hN k j (by omega), mul_zero]

/-- Upper-triangular Borel submodule `Fil^0 End_K(K^3)` (`M i j = 0` for `j < i`). -/
def filZeroEnd3 (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∀ i j : Fin 3, j < i → M i j = 0}
  add_mem' {M N} hM hN i j hij := by simp [hM i j hij, hN i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {M} hM i j hij := by simp [hM i j hij]

/-- Membership criterion for `filZeroEnd3`. -/
@[scoped simp] theorem mem_filZeroEnd3_iff {K : Type*} [Field K] {M : Matrix (Fin 3) (Fin 3) K} :
    M ∈ filZeroEnd3 K ↔ ∀ i j : Fin 3, j < i → M i j = 0 := Iff.rfl

/-- For every regular ascending triple `w`, `hodgeFilZeroEnd3 K w = filZeroEnd3 K`. -/
theorem hodgeFilZeroEnd3_eq_filZeroEnd3 (K : Type*) [Field K] {w : Fin 3 → ℤ}
    (hw : IsRegularHodgeTriple3 w) : hodgeFilZeroEnd3 K w = filZeroEnd3 K := by
  ext M
  simp only [mem_hodgeFilZeroEnd3_iff, mem_filZeroEnd3_iff]
  exact ⟨fun h i j hij ↦ h i j (hw hij), fun h i j hij ↦ h i j (hw.lt_iff_lt.mp hij)⟩

/-- Strictly lower-triangular `K`-submodule (`M i j = 0` for `i ≤ j`) complementary to `Fil^0`. -/
def strictLowerEnd3 (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∀ i j : Fin 3, i ≤ j → M i j = 0}
  add_mem' {M N} hM hN i j hij := by simp [hM i j hij, hN i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {M} hM i j hij := by simp [hM i j hij]

/-- Membership criterion for `strictLowerEnd3`. -/
@[scoped simp] theorem mem_strictLowerEnd3_iff {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} :
    M ∈ strictLowerEnd3 K ↔ ∀ i j : Fin 3, i ≤ j → M i j = 0 := Iff.rfl

/-- `filZeroEnd3 K` and `strictLowerEnd3 K` are complementary submodules of `M_3(K)`. -/
theorem isCompl_filZero_strictLower (K : Type*) [Field K] :
    IsCompl (filZeroEnd3 K) (strictLowerEnd3 K) := by
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro M hU hL
    ext i j
    by_cases hij : i ≤ j
    · exact hL i j hij
    · exact hU i j (lt_of_not_ge hij)
  · rw [codisjoint_iff_le_sup]
    intro M _
    let U : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ if i ≤ j then M i j else 0
    let L : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ if j < i then M i j else 0
    have hU : U ∈ filZeroEnd3 K := fun i j hij ↦ by simp [U, not_le_of_gt hij]
    have hL : L ∈ strictLowerEnd3 K := fun i j hij ↦ by simp [L, not_lt_of_ge hij]
    have hsum : U + L = M := by
      ext i j
      by_cases hij : i ≤ j
      · simp [U, L, hij, not_lt_of_ge hij]
      · simp [U, L, hij, lt_of_not_ge hij]
    rw [← hsum]
    exact Submodule.add_mem_sup hU hL

/-- The Borel filtered endomorphism submodule `filZeroEnd3 K` has `K`-dimension `6`. -/
theorem finrank_filZeroEnd3 (K : Type*) [Field K] : Module.finrank K (filZeroEnd3 K) = 6 := by
  let toF : filZeroEnd3 K →ₗ[K] (Fin 6 → K) :=
    { toFun := fun M r ↦ M.1 (![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] r).1
        (![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] r).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invF : (Fin 6 → K) → filZeroEnd3 K := fun v ↦
    ⟨Matrix.of ![![v 0, v 1, v 2], ![0, v 3, v 4], ![0, 0, v 5]],
      forall_fin3_pair
        (fun h ↦ False.elim ((by decide : ¬ ((0 : Fin 3) < 0)) h))
        (fun h ↦ False.elim ((by decide : ¬ ((1 : Fin 3) < 0)) h))
        (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 0)) h)) (fun _ ↦ rfl)
        (fun h ↦ False.elim ((by decide : ¬ ((1 : Fin 3) < 1)) h))
        (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 1)) h))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) < 2)) h))⟩
  have hL : Function.LeftInverse invF toF := fun M ↦ Subtype.ext <|
    matrix3_ext_of_entries rfl rfl rfl (M.2 1 0 (by decide)).symm rfl rfl
      (M.2 2 0 (by decide)).symm (M.2 2 1 (by decide)).symm rfl
  have hR : Function.RightInverse invF toF := fun _ ↦ fun6_ext rfl rfl rfl rfl rfl rfl
  rw [(LinearEquiv.ofBijective toF ⟨hL.injective, hR.surjective⟩).finrank_eq,
    Module.finrank_fin_fun]

/-- The strictly lower-triangular tangent complement `strictLowerEnd3 K` has `K`-dimension `3`. -/
theorem finrank_strictLowerEnd3 (K : Type*) [Field K] :
    Module.finrank K (strictLowerEnd3 K) = 3 := by
  let toF : strictLowerEnd3 K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun M r ↦ M.1 (![(1, 0), (2, 0), (2, 1)] r).1 (![(1, 0), (2, 0), (2, 1)] r).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invF : (Fin 3 → K) → strictLowerEnd3 K := fun v ↦
    ⟨Matrix.of ![![0, 0, 0], ![v 0, 0, 0], ![v 1, v 2, 0]],
      forall_fin3_pair (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) h)) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) h))
        (fun h ↦ False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) h)) (fun _ ↦ rfl)⟩
  have hL : Function.LeftInverse invF toF := fun M ↦ Subtype.ext <|
    matrix3_ext_of_entries (M.2 0 0 (by decide)).symm (M.2 0 1 (by decide)).symm
      (M.2 0 2 (by decide)).symm rfl (M.2 1 1 (by decide)).symm (M.2 1 2 (by decide)).symm
      rfl rfl (M.2 2 2 (by decide)).symm
  have hR : Function.RightInverse invF toF := fun _ ↦ fun3_ext rfl rfl rfl
  rw [(LinearEquiv.ofBijective toF ⟨hL.injective, hR.surjective⟩).finrank_eq,
    Module.finrank_fin_fun]

/-- The Hodge filtration tangent quotient `M_3(K) ⧸ filZeroEnd3 K` has `K`-dimension `3`. -/
theorem finrank_quotient_filZeroEnd3 (K : Type*) [Field K] :
    Module.finrank K (Matrix (Fin 3) (Fin 3) K ⧸ filZeroEnd3 K) = 3 := by
  rw [(Submodule.quotientEquivOfIsCompl (filZeroEnd3 K) (strictLowerEnd3 K)
    (isCompl_filZero_strictLower K)).finrank_eq, finrank_strictLowerEnd3]

/-- For any regular triple `w`, `hodgeFilZeroEnd3 K w` has dimension `6` and quotient `3`. -/
theorem finrank_hodgeFilZeroEnd3_quot (K : Type*) [Field K] {w : Fin 3 → ℤ}
    (hw : IsRegularHodgeTriple3 w) :
    Module.finrank K (hodgeFilZeroEnd3 K w) = 6 ∧
      Module.finrank K (Matrix (Fin 3) (Fin 3) K ⧸ hodgeFilZeroEnd3 K w) = 3 := by
  rw [hodgeFilZeroEnd3_eq_filZeroEnd3 K hw]
  exact ⟨finrank_filZeroEnd3 K, finrank_quotient_filZeroEnd3 K⟩

/-- Dimension of the local Fontaine–Laffaille Selmer tangent space `L_v^{FL}`, realized as the
cokernel of `δ : (Fin d_v → Fil^0_w M_3(K)) →ₗ[K] (Fin d_v → M_3(K))` at local degree `d_v`. -/
noncomputable def flTangentDim3 {K : Type*} [Field K] {d_v : ℕ} {w : Fin 3 → ℤ}
    (δ : (Fin d_v → hodgeFilZeroEnd3 K w) →ₗ[K] (Fin d_v → Matrix (Fin 3) (Fin 3) K)) : ℕ :=
  Module.finrank K ((Fin d_v → Matrix (Fin 3) (Fin 3) K) ⧸ LinearMap.range δ)

/-- Dimension of the local Galois centralizer `H^0(F_v^+, ad r̄)`, realized as `ker δ`. -/
noncomputable def flInvariantDim3 {K : Type*} [Field K] {d_v : ℕ} {w : Fin 3 → ℤ}
    (δ : (Fin d_v → hodgeFilZeroEnd3 K w) →ₗ[K] (Fin d_v → Matrix (Fin 3) (Fin 3) K)) : ℕ :=
  Module.finrank K (LinearMap.ker δ)

/-- Signed local Fontaine–Laffaille tangent excess `dim_K L_v^{FL} - dim_K H^0(F_v^+, ad r̄)`. -/
noncomputable def flLocalExcess3 {K : Type*} [Field K] {d_v : ℕ} {w : Fin 3 → ℤ}
    (δ : (Fin d_v → hodgeFilZeroEnd3 K w) →ₗ[K] (Fin d_v → Matrix (Fin 3) (Fin 3) K)) : ℤ :=
  (flTangentDim3 δ : ℤ) - (flInvariantDim3 δ : ℤ)

/-- Natural-number Fontaine–Laffaille formula `flTangentDim3 δ = flInvariantDim3 δ + 3 * d_v`. -/
theorem flTangentDim3_eq_add_three_mul {K : Type*} [Field K] (d_v : ℕ) {w : Fin 3 → ℤ}
    (hw : IsRegularHodgeTriple3 w)
    (δ : (Fin d_v → hodgeFilZeroEnd3 K w) →ₗ[K] (Fin d_v → Matrix (Fin 3) (Fin 3) K)) :
    flTangentDim3 δ = flInvariantDim3 δ + 3 * d_v := by
  have hfil : Module.finrank K (hodgeFilZeroEnd3 K w) = 6 :=
    (finrank_hodgeFilZeroEnd3_quot K hw).1
  have hmat : Module.finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := fin3_finrank_matrix K
  have hdom : Module.finrank K (Fin d_v → hodgeFilZeroEnd3 K w) = 6 * d_v := by
    rw [Module.finrank_pi_fintype]
    simp [hfil, mul_comm]
  have hcod : Module.finrank K (Fin d_v → Matrix (Fin 3) (Fin 3) K) = 9 * d_v := by
    rw [Module.finrank_pi_fintype]
    simp [hmat, mul_comm]
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
  have hrk := LinearMap.finrank_range_add_finrank_ker δ
  unfold flTangentDim3 flInvariantDim3
  omega

/-- CHT Lemma 2.4.1 (rank `3`): for `w` in the Fontaine–Laffaille range at `l` and local degree
`d_v = [F_v^+ : ℚ_ℓ]`, the local tangent excess equals `3 * d_v` in both `ℤ` and guarded `ℕ`. -/
theorem cht_lemma_2_4_1_local_excess {K : Type*} [Field K] {l : ℕ} (d_v : ℕ)
    {w : Fin 3 → ℤ} (hfl : IsFontaineLaffailleRange3 l w)
    (δ : (Fin d_v → hodgeFilZeroEnd3 K w) →ₗ[K] (Fin d_v → Matrix (Fin 3) (Fin 3) K)) :
    flInvariantDim3 δ ≤ flTangentDim3 δ ∧
      flTangentDim3 δ - flInvariantDim3 δ = 3 * d_v ∧
      flLocalExcess3 δ = 3 * (d_v : ℤ) := by
  have hadd := flTangentDim3_eq_add_three_mul d_v hfl.2.1 δ
  unfold flLocalExcess3
  exact ⟨by omega, by omega, by omega⟩

/-! ### Part II: Odd Complex Conjugation (`h^0_v = 3`), Trace Pairing, and Taylor–Wiles Blocks -/

/-- The invariant trace bilinear pairing `(X, Y) ↦ tr(X Y)` on `Matrix (Fin 3) (Fin 3) K`. -/
def tracePairing3 {K : Type*} [Field K] (X Y : Matrix (Fin 3) (Fin 3) K) : K := (X * Y).trace

/-- Symmetry of the `3 × 3` matrix trace pairing. -/
theorem tracePairing3_symm {K : Type*} [Field K] (X Y : Matrix (Fin 3) (Fin 3) K) :
    tracePairing3 X Y = tracePairing3 Y X := Matrix.trace_mul_comm X Y

/-- Testing `tracePairing3 X` against matrix unit `E_{j,i}` extracts the `(i, j)` entry of `X`. -/
@[scoped simp] theorem tracePairing3_single_right {K : Type*} [Field K]
    (X : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    tracePairing3 X (Matrix.single j i (1 : K)) = X i j := by
  unfold tracePairing3
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun k _ hkj ↦ by simp [Ne.symm hkj]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j))
  · exact fun r _ hri ↦ Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hri]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))

/-- Nondegeneracy of `tracePairing3` over any field `K`. -/
theorem eq_zero_of_forall_tracePairing3 {K : Type*} [Field K] {X : Matrix (Fin 3) (Fin 3) K}
    (hX : ∀ Y : Matrix (Fin 3) (Fin 3) K, tracePairing3 X Y = 0) : X = 0 := by
  ext i j
  rw [← tracePairing3_single_right X i j]
  exact hX (Matrix.single j i 1)

/-- `strictLowerEnd3 K` is totally isotropic under `tracePairing3` (`tr(X Y) = 0`). -/
theorem tracePairing3_strictLower_self {K : Type*} [Field K] {X Y : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ strictLowerEnd3 K) (hY : Y ∈ strictLowerEnd3 K) : tracePairing3 X Y = 0 := by
  unfold tracePairing3
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i ≤ k
  · rw [hX i k hik, zero_mul]
  · rw [hY k i (le_of_not_ge hik), mul_zero]

/-- The canonical odd polarized complex-conjugation involution `X ↦ -Xᵀ` on `gl_3(K)`. -/
def oddArchInvolution3 (K : Type*) [Field K] :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun X := -Xᵀ
  map_add' X Y := by rw [Matrix.transpose_add, neg_add]
  map_smul' c X := by simp [Matrix.transpose_smul]

/-- `oddArchInvolution3` is an involution preserving the matrix Lie commutator. -/
theorem oddArchInvolution3_invol_lie {K : Type*} [Field K] (X Y : Matrix (Fin 3) (Fin 3) K) :
    oddArchInvolution3 K (oddArchInvolution3 K X) = X ∧
      oddArchInvolution3 K (X * Y - Y * X) =
        oddArchInvolution3 K X * oddArchInvolution3 K Y -
          oddArchInvolution3 K Y * oddArchInvolution3 K X := by
  refine ⟨by simp [oddArchInvolution3], ?_⟩
  simp only [oddArchInvolution3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sub,
    Matrix.transpose_mul, neg_mul, mul_neg, neg_neg, neg_sub]

/-- The `+1`-eigenspace `{X | Xᵀ = -X}` of `oddArchInvolution3`, modeling `H^0(F_v^+, ad r̄)`. -/
def oddArchFixedSubspace (K : Type*) [Field K] :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | Xᵀ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = -(c • X)
    rw [Matrix.transpose_smul, hX, smul_neg]

/-- Membership criterion for `oddArchFixedSubspace`. -/
@[scoped simp] theorem mem_oddArchFixedSubspace_iff {K : Type*} [Field K]
    {X : Matrix (Fin 3) (Fin 3) K} : X ∈ oddArchFixedSubspace K ↔ Xᵀ = -X := Iff.rfl

/-- `oddArchFixedSubspace K` is closed under the matrix Lie commutator `[X, Y] = X Y - Y X`. -/
theorem lie_mem_oddArchFixedSubspace {K : Type*} [Field K] {X Y : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ oddArchFixedSubspace K) (hY : Y ∈ oddArchFixedSubspace K) :
    X * Y - Y * X ∈ oddArchFixedSubspace K := by
  rw [mem_oddArchFixedSubspace_iff] at hX hY ⊢
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, hY]
  simp [neg_sub]

/-- The `-1`-eigenspace `{X | Xᵀ = X}` of `oddArchInvolution3` (symmetric `3 × 3` matrices). -/
def oddArchMinusSubspace (K : Type*) [Field K] :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | Xᵀ = X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = X + Y
    rw [Matrix.transpose_add, hX, hY]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = c • X
    rw [Matrix.transpose_smul, hX]

/-- Membership criterion for `oddArchMinusSubspace`. -/
@[scoped simp] theorem mem_oddArchMinusSubspace_iff {K : Type*} [Field K]
    {X : Matrix (Fin 3) (Fin 3) K} : X ∈ oddArchMinusSubspace K ↔ Xᵀ = X := Iff.rfl

private theorem isCompl_oddArch_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCompl (oddArchFixedSubspace K) (oddArchMinusSubspace K) := by
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro X hfix hmin
    have heq : X = -X := hmin.symm.trans hfix
    ext i j
    exact eq_zero_of_eq_neg_self h2 (congrFun (congrFun heq i) j)
  · rw [codisjoint_iff_le_sup]
    intro X _
    let Xplus : Matrix (Fin 3) (Fin 3) K := (2 : K)⁻¹ • (X - Xᵀ)
    let Xminus : Matrix (Fin 3) (Fin 3) K := (2 : K)⁻¹ • (X + Xᵀ)
    have hp : Xplus ∈ oddArchFixedSubspace K := by
      change ((2 : K)⁻¹ • (X - Xᵀ))ᵀ = -((2 : K)⁻¹ • (X - Xᵀ))
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
        ← smul_neg, neg_sub]
    have hm : Xminus ∈ oddArchMinusSubspace K := by
      change ((2 : K)⁻¹ • (X + Xᵀ))ᵀ = (2 : K)⁻¹ • (X + Xᵀ)
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have hsum : Xplus + Xminus = X := by
      ext i j
      simp only [Xplus, Xminus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      calc
        (2 : K)⁻¹ * (X i j - X j i) + (2 : K)⁻¹ * (X i j + X j i)
          = ((2 : K)⁻¹ * (2 : K)) * X i j := by ring
        _ = X i j := by rw [inv_mul_cancel₀ h2, one_mul]
    rw [← hsum]
    exact Submodule.add_mem_sup hp hm

/-- Over a characteristic-zero field `K`, `oddArchFixedSubspace K` and `oddArchMinusSubspace K`
form a direct-sum decomposition of `Matrix (Fin 3) (Fin 3) K`. -/
theorem isCompl_oddArchSubspaces (K : Type*) [Field K] [CharZero K] :
    IsCompl (oddArchFixedSubspace K) (oddArchMinusSubspace K) :=
  isCompl_oddArch_of_two_ne_zero (two_ne_zero (α := K))

/-- Orthogonality of `oddArchFixedSubspace K` and `oddArchMinusSubspace K` under `tracePairing3`. -/
theorem tracePairing3_oddArch_orthog {K : Type*} [Field K] [CharZero K]
    {X Y : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ oddArchFixedSubspace K) (hY : Y ∈ oddArchMinusSubspace K) :
    tracePairing3 X Y = 0 := by
  apply eq_zero_of_eq_neg_self (two_ne_zero (α := K))
  unfold tracePairing3
  calc
    (X * Y).trace = (X * Y)ᵀ.trace := (Matrix.trace_transpose (X * Y)).symm
    _ = (Y * (-X)).trace := by rw [Matrix.transpose_mul, hY, hX]
    _ = - (X * Y).trace := by rw [mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm Y X]

/-- Explicit `K`-linear coordinate isomorphism `oddArchFixedSubspace K ≃ₗ[K] (Fin 3 → K)` in
characteristic zero, extracting the superdiagonal entries `(X 0 1, X 0 2, X 1 2)`. -/
def oddArchFixedEquiv (K : Type*) [Field K] [CharZero K] :
    oddArchFixedSubspace K ≃ₗ[K] (Fin 3 → K) where
  toFun X r := X.1 (![(0, 1), (0, 2), (1, 2)] r).1 (![(0, 1), (0, 2), (1, 2)] r).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]], by
      change (Matrix.of ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]])ᵀ = _
      exact matrix3_ext_of_entries (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  left_inv X := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero (α := K)
    exact Subtype.ext (matrix3_ext_of_entries
      (skew_diag_zero_of_two_ne_zero h2 X.2 0).symm rfl rfl
      (skew_swap_of_transpose_eq_neg X.2 0 1).symm
      (skew_diag_zero_of_two_ne_zero h2 X.2 1).symm rfl
      (skew_swap_of_transpose_eq_neg X.2 0 2).symm
      (skew_swap_of_transpose_eq_neg X.2 1 2).symm
      (skew_diag_zero_of_two_ne_zero h2 X.2 2).symm)
  right_inv v := by exact fun3_ext rfl rfl rfl

/-- Entry projections of `oddArchFixedEquiv` onto `(X 0 1, X 0 2, X 1 2)`. -/
theorem oddArchFixedEquiv_entries (K : Type*) [Field K] [CharZero K]
    (X : oddArchFixedSubspace K) :
    oddArchFixedEquiv K X 0 = X.1 0 1 ∧
      oddArchFixedEquiv K X 1 = X.1 0 2 ∧ oddArchFixedEquiv K X 2 = X.1 1 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Explicit coordinate isomorphism `oddArchMinusSubspace K ≃ₗ[K] (Fin 6 → K)` onto the six
upper-triangular entries `(X 0 0, X 0 1, X 0 2, X 1 1, X 1 2, X 2 2)` of a symmetric matrix. -/
def oddArchMinusEquiv (K : Type*) [Field K] :
    oddArchMinusSubspace K ≃ₗ[K] (Fin 6 → K) where
  toFun X r := X.1 (![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] r).1
    (![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] r).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of ![![v 0, v 1, v 2], ![v 1, v 3, v 4], ![v 2, v 4, v 5]], by
      change (Matrix.of ![![v 0, v 1, v 2], ![v 1, v 3, v 4], ![v 2, v 4, v 5]])ᵀ = _
      exact matrix3_ext_of_entries rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  left_inv X := by
    have hsym : ∀ a b : Fin 3, X.1 b a = X.1 a b := fun a b ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun X.2 a) b
    exact Subtype.ext (matrix3_ext_of_entries rfl rfl rfl (hsym 0 1).symm rfl rfl
      (hsym 0 2).symm (hsym 1 2).symm rfl)
  right_inv v := by exact fun6_ext rfl rfl rfl rfl rfl rfl

/-- Boundary diagonal projections of `oddArchMinusEquiv`. -/
theorem oddArchMinusEquiv_corners (K : Type*) [Field K] (X : oddArchMinusSubspace K) :
    oddArchMinusEquiv K X 0 = X.1 0 0 ∧ oddArchMinusEquiv K X 5 = X.1 2 2 := ⟨rfl, rfl⟩

/-- CHT Lemma 2.1.3 / Proposition 2.3.5 archimedean input (rank `3`): in characteristic zero,
`dim_K oddArchFixedSubspace K = 3` (`(3^2 - 3)/2 = 3`). -/
theorem finrank_oddArchFixedSubspace (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (oddArchFixedSubspace K) = 3 := by
  rw [(oddArchFixedEquiv K).finrank_eq, Module.finrank_fin_fun]

/-- The `-1`-eigenspace `oddArchMinusSubspace K` has `K`-dimension `6` (`(3^2 + 3)/2 = 6`). -/
theorem finrank_oddArchMinusSubspace (K : Type*) [Field K] :
    Module.finrank K (oddArchMinusSubspace K) = 6 := by
  rw [(oddArchMinusEquiv K).finrank_eq, Module.finrank_fin_fun]

/-- The canonical odd real conjugation matrix `diag(1, 1, -1)` in `Matrix (Fin 3) (Fin 3) K`. -/
def stdOddConjMatrix3 (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.diagonal ![1, 1, -1]

private theorem stdOddConjMatrix3_sq_one (K : Type*) [Field K] :
    stdOddConjMatrix3 K * stdOddConjMatrix3 K = 1 := by
  unfold stdOddConjMatrix3
  rw [Matrix.diagonal_mul_diagonal]
  exact matrix3_ext_of_entries (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `stdOddConjMatrix3 K` packaged as an involutive element of `GL (Fin 3) K`. -/
def stdOddConjGL3 (K : Type*) [Field K] : GL (Fin 3) K where
  val := stdOddConjMatrix3 K
  inv := stdOddConjMatrix3 K
  val_inv := by exact stdOddConjMatrix3_sq_one K
  inv_val := by exact stdOddConjMatrix3_sq_one K

/-- Symmetry and involutivity of `stdOddConjMatrix3 K` and `stdOddConjGL3 K`. -/
theorem stdOddConjGL3_properties (K : Type*) [Field K] :
    (stdOddConjMatrix3 K)ᵀ = stdOddConjMatrix3 K ∧
      stdOddConjMatrix3 K * stdOddConjMatrix3 K = 1 ∧
      stdOddConjGL3 K * stdOddConjGL3 K = 1 ∧
      (stdOddConjGL3 K).valᵀ = (stdOddConjGL3 K).val :=
  ⟨by simp [stdOddConjMatrix3], stdOddConjMatrix3_sq_one K,
    Units.ext (stdOddConjMatrix3_sq_one K), by simp [stdOddConjGL3, stdOddConjMatrix3]⟩

/-- General polarized `G_3`-adjoint involution `X ↦ - J Xᵀ J⁻¹` associated to `J ∈ GL_3(K)`. -/
def polarizedInvolution3 {K : Type*} [Field K] (J : GL (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun X := - (J.val * Xᵀ * J.inv)
  map_add' X Y := by rw [Matrix.transpose_add, mul_add, add_mul, neg_add]
  map_smul' c X := by simp [Matrix.transpose_smul]

/-- Whenever `J ∈ GL_3(K)` is symmetric (`Jᵀ = J`), `polarizedInvolution3 J` is an involution
preserving the matrix Lie commutator. -/
theorem polarizedInvolution3_involutive {K : Type*} [Field K] (J : GL (Fin 3) K)
    (hJ : J.valᵀ = J.val) (X Y : Matrix (Fin 3) (Fin 3) K) :
    polarizedInvolution3 J (polarizedInvolution3 J X) = X ∧
      polarizedInvolution3 J (X * Y - Y * X) =
        polarizedInvolution3 J X * polarizedInvolution3 J Y -
          polarizedInvolution3 J Y * polarizedInvolution3 J X := by
  have hinvT : J.invᵀ = J.inv := inv_transpose_eq_of_symm hJ
  constructor
  · simp only [polarizedInvolution3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_neg,
      Matrix.transpose_mul, hJ, hinvT, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc
      J.val * (J.inv * (X * J.val)) * J.inv
        = (J.val * J.inv) * X * (J.val * J.inv) := by simp [Matrix.mul_assoc]
      _ = X := by rw [J.val_inv, one_mul, mul_one]
  · simp only [polarizedInvolution3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, neg_sub]
    have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) K,
        J.val * A * J.inv * (J.val * B * J.inv) = J.val * (A * B) * J.inv := fun A B ↦ by
      simp [Matrix.mul_assoc]
    rw [hmul, hmul]

/-- The `+1`-fixed subspace `{X | polarizedInvolution3 J X = X}` of `polarizedInvolution3 J`. -/
def polarizedFixedSubspace (K : Type*) [Field K] (J : GL (Fin 3) K) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | polarizedInvolution3 J X = X}
  add_mem' {X Y} hX hY := by
    change polarizedInvolution3 J (X + Y) = X + Y
    rw [map_add, hX, hY]
  zero_mem' := map_zero _
  smul_mem' c {X} hX := by
    change polarizedInvolution3 J (c • X) = c • X
    rw [map_smul, hX]

/-- `polarizedFixedSubspace K J` is closed under the matrix Lie commutator for symmetric `J`. -/
theorem lie_mem_polarizedFixedSubspace {K : Type*} [Field K] (J : GL (Fin 3) K)
    (hJ : J.valᵀ = J.val) {X Y : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ polarizedFixedSubspace K J) (hY : Y ∈ polarizedFixedSubspace K J) :
    X * Y - Y * X ∈ polarizedFixedSubspace K J := by
  change polarizedInvolution3 J (X * Y - Y * X) = X * Y - Y * X
  rw [(polarizedInvolution3_involutive J hJ X Y).2]
  have hX' : polarizedInvolution3 J X = X := hX
  have hY' : polarizedInvolution3 J Y = Y := hY
  rw [hX', hY']

/-- For ANY symmetric `J ∈ GL_3(K)` over a characteristic-zero field `K`,
`dim_K polarizedFixedSubspace K J = 3`. -/
theorem finrank_polarizedFixedSubspace (K : Type*) [Field K] [CharZero K]
    (J : GL (Fin 3) K) (hJ : J.valᵀ = J.val) :
    Module.finrank K (polarizedFixedSubspace K J) = 3 := by
  let toF : oddArchFixedSubspace K →ₗ[K] polarizedFixedSubspace K J :=
    { toFun := fun X ↦
        ⟨J.val * X.1, by
          change - (J.val * (J.val * X.1)ᵀ * J.inv) = J.val * X.1
          have hX : X.1ᵀ = -X.1 := X.2
          rw [Matrix.transpose_mul, hJ, hX]
          calc
            - (J.val * (-X.1 * J.val) * J.inv)
              = J.val * X.1 * (J.val * J.inv) := by simp [Matrix.mul_assoc]
            _ = J.val * X.1 := by rw [J.val_inv, mul_one]⟩
      map_add' := fun X Y ↦ Subtype.ext (mul_add J.val X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (Matrix.mul_smul J.val c X.1) }
  let invF : polarizedFixedSubspace K J → oddArchFixedSubspace K := fun Y ↦
    ⟨J.inv * Y.1, by
      change (J.inv * Y.1)ᵀ = - (J.inv * Y.1)
      have hY : - (J.val * Y.1ᵀ * J.inv) = Y.1 := Y.2
      have hYT : Y.1ᵀ = - (J.inv * Y.1 * J.val) := by
        calc
          Y.1ᵀ = (J.inv * J.val) * Y.1ᵀ * (J.inv * J.val) := by rw [J.inv_val, one_mul, mul_one]
          _ = - (J.inv * (- (J.val * Y.1ᵀ * J.inv)) * J.val) := by simp [Matrix.mul_assoc]
          _ = - (J.inv * Y.1 * J.val) := by rw [hY]
      rw [Matrix.transpose_mul, inv_transpose_eq_of_symm hJ, hYT]
      calc
        - (J.inv * Y.1 * J.val) * J.inv
          = - (J.inv * Y.1 * (J.val * J.inv)) := by simp [Matrix.mul_assoc]
        _ = - (J.inv * Y.1) := by rw [J.val_inv, mul_one]⟩
  have hL : Function.LeftInverse invF toF := fun X ↦ Subtype.ext <| by
    change J.inv * (J.val * X.1) = X.1
    rw [← Matrix.mul_assoc, J.inv_val, one_mul]
  have hR : Function.RightInverse invF toF := fun Y ↦ Subtype.ext <| by
    change J.val * (J.inv * Y.1) = Y.1
    rw [← Matrix.mul_assoc, J.val_inv, one_mul]
  rw [← (LinearEquiv.ofBijective toF ⟨hL.injective, hR.surjective⟩).finrank_eq,
    finrank_oddArchFixedSubspace]

/-- Specialization of `finrank_polarizedFixedSubspace` to `J = diag(1, 1, -1)`. -/
theorem finrank_polarizedFixed_stdOdd (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (polarizedFixedSubspace K (stdOddConjGL3 K)) = 3 :=
  finrank_polarizedFixedSubspace K (stdOddConjGL3 K) (stdOddConjGL3_properties K).2.2.2

/-- Rank-`1` Taylor–Wiles spectral projector `E_0 = diag(1, 0, 0)` (CHT Cor. 2.2.12). -/
def twProjector0 (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 0 1

/-- Complementary rank-`2` Taylor–Wiles spectral projector `1 - E_0 = diag(0, 1, 1)`. -/
def twProjectorComp (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K := 1 - twProjector0 K

/-- Idempotence of the rank-`1` Taylor–Wiles projector `twProjector0`. -/
@[scoped simp] theorem twProjector0_mul_self (K : Type*) [Field K] :
    twProjector0 K * twProjector0 K = twProjector0 K := by simp [twProjector0]

/-- Mutual orthogonality and idempotence of `twProjector0` and `twProjectorComp`. -/
theorem twProjectors_orthog_idempotent (K : Type*) [Field K] :
    twProjector0 K * twProjectorComp K = 0 ∧
      twProjectorComp K * twProjector0 K = 0 ∧
      twProjectorComp K * twProjectorComp K = twProjectorComp K := by
  refine ⟨by simp [twProjectorComp, mul_sub], by simp [twProjectorComp, sub_mul], ?_⟩
  calc
    twProjectorComp K * twProjectorComp K
      = 1 - twProjector0 K - twProjector0 K + twProjector0 K * twProjector0 K := by
        simp [twProjectorComp, mul_sub, sub_mul]
    _ = twProjectorComp K := by simp [twProjectorComp]

/-- Partition of unity and traces `(1, 2)` of the split `(1 + 2)` Taylor–Wiles projectors. -/
theorem trace_twProjectors (K : Type*) [Field K] :
    twProjector0 K + twProjectorComp K = 1 ∧
      (twProjector0 K).trace = 1 ∧ (twProjectorComp K).trace = 2 := by
  refine ⟨by simp [twProjectorComp], by simp [twProjector0, Matrix.trace], ?_⟩
  simp [twProjectorComp, twProjector0, Matrix.trace, Fin.sum_univ_three]
  ring

/-- The `1`-dimensional Taylor–Wiles `Δ_v`-torus tangent line `m_{00} = E_0 M_3(K) E_0`. -/
def twTorusLine (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | ∀ i j : Fin 3, (i ≠ 0 ∨ j ≠ 0) → X i j = 0}
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX i j hij := by simp [hX i j hij]

/-- The `4`-dimensional complementary `(2 × 2)` diagonal Taylor–Wiles block `m_{tw}`. -/
def twCompBlock (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | (∀ j : Fin 3, X 0 j = 0) ∧ (∀ i : Fin 3, X i 0 = 0)}
  add_mem' {X Y} hX hY := ⟨fun j ↦ by simp [hX.1 j, hY.1 j], fun i ↦ by simp [hX.2 i, hY.2 i]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' c {X} hX := ⟨fun j ↦ by simp [hX.1 j], fun i ↦ by simp [hX.2 i]⟩

/-- The `4`-dimensional off-diagonal `(1, 2) + (2, 1)` Peirce block `m_{off}`. -/
def twOffDiagBlock (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | X 0 0 = 0 ∧ ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → X i j = 0}
  add_mem' {X Y} hX hY :=
    ⟨by simp [hX.1, hY.1], fun i j hi hj ↦ by simp [hX.2 i j hi hj, hY.2 i j hi hj]⟩
  zero_mem' := ⟨rfl, fun _ _ _ _ ↦ rfl⟩
  smul_mem' c {X} hX := ⟨by simp [hX.1], fun i j hi hj ↦ by simp [hX.2 i j hi hj]⟩

/-- `twTorusLine K` equals the `1`-dimensional `K`-span of `twProjector0 K`. -/
theorem twTorusLine_eq_span (K : Type*) [Field K] :
    twTorusLine K = Submodule.span K {twProjector0 K} := by
  apply le_antisymm
  · intro X hX
    have heq : X = X 0 0 • twProjector0 K :=
      matrix3_ext_of_entries (by simp [twProjector0])
        (by simp [twProjector0, hX 0 1 (Or.inr (by decide))])
        (by simp [twProjector0, hX 0 2 (Or.inr (by decide))])
        (by simp [twProjector0, hX 1 0 (Or.inl (by decide))])
        (by simp [twProjector0, hX 1 1 (Or.inl (by decide))])
        (by simp [twProjector0, hX 1 2 (Or.inl (by decide))])
        (by simp [twProjector0, hX 2 0 (Or.inl (by decide))])
        (by simp [twProjector0, hX 2 1 (Or.inl (by decide))])
        (by simp [twProjector0, hX 2 2 (Or.inl (by decide))])
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    intro i j hij
    rcases hij with hi | hj
    · simp [twProjector0, Ne.symm hi]
    · simp [twProjector0, Ne.symm hj]

/-- Direct-sum Peirce `(1 + 2)`-block decomposition `M_3(K) = (m_{00} ⊕ m_{tw}) ⊕ m_{off}`. -/
theorem isCompl_twPeirceDecomp (K : Type*) [Field K] :
    Disjoint (twTorusLine K) (twCompBlock K) ∧
      IsCompl (twTorusLine K ⊔ twCompBlock K) (twOffDiagBlock K) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X h0 hcomp
    ext i j
    by_cases hi : i = 0
    · subst hi
      exact hcomp.1 j
    · exact h0 i j (Or.inl hi)
  · rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro X hdiag hoff
      rcases Submodule.mem_sup.mp hdiag with ⟨A, hA, B, hB, rfl⟩
      ext i j
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi
          subst hj
          exact hoff.1
        · subst hi
          simp [hA 0 j (Or.inr hj), hB.1 j]
      · by_cases hj : j = 0
        · subst hj
          simp [hA i 0 (Or.inl hi), hB.2 i]
        · exact hoff.2 i j hi hj
    · rw [codisjoint_iff_le_sup]
      intro X _
      let X0 : Matrix (Fin 3) (Fin 3) K := X 0 0 • twProjector0 K
      let Xtw : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j ↦ if i ≠ 0 ∧ j ≠ 0 then X i j else 0
      let Xoff : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then X i j else 0
      have hX0 : X0 ∈ twTorusLine K := by
        rw [twTorusLine_eq_span]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hXtw : Xtw ∈ twCompBlock K := ⟨fun j ↦ by simp [Xtw], fun i ↦ by simp [Xtw]⟩
      have hXoff : Xoff ∈ twOffDiagBlock K :=
        ⟨by simp [Xoff], fun i j hi hj ↦ by simp [Xoff, hi, hj]⟩
      have hsum : (X0 + Xtw) + Xoff = X :=
        matrix3_ext_of_entries
          (by simp [X0, Xtw, Xoff, twProjector0]) (by simp [X0, Xtw, Xoff, twProjector0])
          (by simp [X0, Xtw, Xoff, twProjector0]) (by simp [X0, Xtw, Xoff, twProjector0])
          (by simp [X0, Xtw, Xoff, twProjector0]) (by simp [X0, Xtw, Xoff, twProjector0])
          (by simp [X0, Xtw, Xoff, twProjector0]) (by simp [X0, Xtw, Xoff, twProjector0])
          (by simp [X0, Xtw, Xoff, twProjector0])
      rw [← hsum]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hX0 hXtw) hXoff

/-- Dimensions `(1, 4, 4)` of the three `(1 + 2)`-block Taylor–Wiles Peirce summands, proving in
particular `dim_K twTorusLine K = 1` for the `Δ_v`-torus tangent line (CHT Prop. 2.3.4). -/
theorem finrank_twPeirceBlocks (K : Type*) [Field K] :
    Module.finrank K (twTorusLine K) = 1 ∧
      Module.finrank K (twCompBlock K) = 4 ∧
      Module.finrank K (twOffDiagBlock K) = 4 := by
  have h1 : Module.finrank K (twTorusLine K) = 1 := by
    have hne : twProjector0 K ≠ 0 := fun h ↦
      (one_ne_zero : (1 : K) ≠ 0) (by simpa [twProjector0] using congrFun (congrFun h 0) 0)
    rw [twTorusLine_eq_span, finrank_span_singleton (K := K) hne]
  let compTo : twCompBlock K →ₗ[K] (Fin 4 → K) :=
    { toFun := fun X r ↦ X.1 (![(1, 1), (1, 2), (2, 1), (2, 2)] r).1
        (![(1, 1), (1, 2), (2, 1), (2, 2)] r).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let compInv : (Fin 4 → K) → twCompBlock K := fun v ↦
    ⟨Matrix.of ![![0, 0, 0], ![0, v 0, v 1], ![0, v 2, v 3]],
      ⟨fun | 0 => rfl | 1 => rfl | 2 => rfl, fun | 0 => rfl | 1 => rfl | 2 => rfl⟩⟩
  have hcompL : Function.LeftInverse compInv compTo := fun X ↦ Subtype.ext <|
    matrix3_ext_of_entries (X.2.1 0).symm (X.2.1 1).symm (X.2.1 2).symm
      (X.2.2 1).symm rfl rfl (X.2.2 2).symm rfl rfl
  have hcompR : Function.RightInverse compInv compTo := fun _ ↦ fun4_ext rfl rfl rfl rfl
  have h4 : Module.finrank K (twCompBlock K) = 4 := by
    rw [(LinearEquiv.ofBijective compTo ⟨hcompL.injective, hcompR.surjective⟩).finrank_eq,
      Module.finrank_fin_fun]
  rcases isCompl_twPeirceDecomp K with ⟨hd1, hc2⟩
  have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq (twTorusLine K) (twCompBlock K)
  rw [hd1.eq_bot, finrank_bot, add_zero, h1, h4] at hsup1
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq
    (twTorusLine K ⊔ twCompBlock K) (twOffDiagBlock K)
  rw [hc2.sup_eq_top, hc2.inf_eq_bot, finrank_top, fin3_finrank_matrix, finrank_bot,
    add_zero, hsup1] at hsup2
  exact ⟨h1, h4, by omega⟩

/-- Mutual `tracePairing3`-orthogonality among all three `(1 + 2)`-block Peirce summands. -/
theorem tracePairing3_twPeirce_orthog {K : Type*} [Field K]
    {X Y Z : Matrix (Fin 3) (Fin 3) K}
    (hX : X ∈ twTorusLine K) (hY : Y ∈ twCompBlock K) (hZ : Z ∈ twOffDiagBlock K) :
    tracePairing3 X Y = 0 ∧ tracePairing3 X Z = 0 ∧ tracePairing3 Y Z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold tracePairing3
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = 0
    · subst hk
      rw [hY.1 i, mul_zero]
    · rw [hX i k (Or.inr hk), zero_mul]
  · unfold tracePairing3
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      by_cases hk : k = 0
      · subst hk
        rw [hZ.1, mul_zero]
      · rw [hX 0 k (Or.inr hk), zero_mul]
    · rw [hX i k (Or.inl hi), zero_mul]
  · unfold tracePairing3
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      rw [hY.1 k, zero_mul]
    · by_cases hk : k = 0
      · subst hk
        rw [hY.2 i, zero_mul]
      · rw [hZ.2 k i hk hi, mul_zero]

/-- Local Taylor–Wiles relaxation jump: adjoining `twTorusLine K` to disjoint `L` adds `+1`. -/
theorem finrank_twRelaxedSubspace {K : Type*} [Field K]
    (L : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hdisj : Disjoint L (twTorusLine K)) :
    Module.finrank K ↥(L ⊔ twTorusLine K) = Module.finrank K L + 1 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L (twTorusLine K)
  rw [hdisj.eq_bot, finrank_bot, add_zero, (finrank_twPeirceBlocks K).1] at hsup
  exact hsup

/-! ### Part III: CHT Proposition 2.3.5 Global Polarized G_3 Euler–Poincaré Balance -/

/-- Total field degree `[F^+ : ℚ] = ∑_{v ∈ S_ℓ} [F_v^+ : ℚ_ℓ]` of the totally real base field. -/
def totalRealDegree {ι : Type*} (S_l : Finset ι) (locDeg : ι → ℕ) : ℕ :=
  ∑ v ∈ S_l, locDeg v

/-- Evaluation of `totalRealDegree` on a single unsplit `ℓ`-adic place `{v₀}`. -/
@[scoped simp] theorem totalRealDegree_singleton {ι : Type*} (v₀ : ι) (locDeg : ι → ℕ) :
    totalRealDegree {v₀} locDeg = locDeg v₀ := Finset.sum_singleton locDeg v₀

/-- Greenberg–Wiles global Euler–Poincaré excess functional computing
`dim_K H^1_L - dim_K H^1_{L^⊥}` from global `H^0` terms, finite excesses, and archimedean `H^0`. -/
def greenbergWilesExcess {ι : Type*} (S : Finset ι) (locExcess : ι → ℤ)
    {d : ℕ} (archH0 : Fin d → ℕ) (h0Glob h0DualGlob : ℕ) : ℤ :=
  (h0Glob : ℤ) - (h0DualGlob : ℤ) + (∑ v ∈ S, locExcess v) - ∑ i : Fin d, (archH0 i : ℤ)

/-- Concrete local Selmer excess `dim_K L_v - dim_K H^0_v` for the polarized `G_3` deformation
problem across `S = S_l ∪ S_min ∪ Q`. -/
noncomputable def chtPlaceExcess {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    (S_l Q : Finset ι) (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ)
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K)) (v : ι) : ℤ :=
  if v ∈ S_l then flLocalExcess3 (δ v)
  else if v ∈ Q then (Module.finrank K (twTorusLine K) : ℤ) else 0

/-- Place-by-place evaluation of `chtPlaceExcess` across `S_l`, `Q`, and minimal primes. -/
theorem chtPlaceExcess_cases {ι : Type*} [DecidableEq ι] (K : Type*) [Field K] {l : ℕ}
    (S_l Q : Finset ι) (hd_lq : Disjoint S_l Q) (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ)
    (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K)) (v : ι) :
    (v ∈ S_l → chtPlaceExcess K S_l Q locDeg w δ v = 3 * (locDeg v : ℤ)) ∧
      (v ∈ Q → chtPlaceExcess K S_l Q locDeg w δ v = 1) ∧
      (v ∉ S_l → v ∉ Q → chtPlaceExcess K S_l Q locDeg w δ v = 0) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_, fun hnl hnq ↦ by simp [chtPlaceExcess, hnl, hnq]⟩
  · simp only [chtPlaceExcess, hv, ↓reduceIte]
    exact (cht_lemma_2_4_1_local_excess (locDeg v) (hfl v hv) (δ v)).2.2
  · simp [chtPlaceExcess, Finset.disjoint_right.mp hd_lq hv, hv, (finrank_twPeirceBlocks K).1]

/-- Concrete archimedean invariant dimension `h^0(F_v^+, ad r̄)` at the `i`-th real place. -/
noncomputable def chtArchH0 (K : Type*) [Field K] {d : ℕ}
    (J : Fin d → GL (Fin 3) K) (i : Fin d) : ℕ :=
  Module.finrank K (polarizedFixedSubspace K (J i))

/-- Sum of `chtArchH0` over `d` odd symmetric real conjugations equals `3 * d`. -/
theorem sum_chtArchH0_eq_three_mul (K : Type*) [Field K] [CharZero K] {d : ℕ}
    (J : Fin d → GL (Fin 3) K) (hJ : ∀ i : Fin d, (J i).valᵀ = (J i).val) :
    (∑ i : Fin d, (chtArchH0 K J i : ℤ)) = 3 * (d : ℤ) := by
  have hpt : ∀ i : Fin d, (chtArchH0 K J i : ℤ) = 3 := fun i ↦ by
    unfold chtArchH0
    rw [finrank_polarizedFixedSubspace K (J i) (hJ i)]
    rfl
  simp [hpt, mul_comm]

/-- Poitou–Tate Fredholm index `dim_K (ker resL) - dim_K (W ⧸ range resL)`. -/
noncomputable def poitouTateIndex (K : Type*) [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (resL : V →ₗ[K] W) : ℤ :=
  (Module.finrank K (LinearMap.ker resL) : ℤ) - (Module.finrank K (W ⧸ LinearMap.range resL) : ℤ)

/-- Rank-nullity identity `poitouTateIndex K resL = dim_K V - dim_K W`. -/
theorem poitouTateIndex_eq_finrank_sub (K : Type*) [Field K]
    {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (resL : V →ₗ[K] W) :
    poitouTateIndex K resL = (Module.finrank K V : ℤ) - (Module.finrank K W : ℤ) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker resL
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range resL)
  unfold poitouTateIndex
  omega

/-- CHT Proposition 2.3.5 (auxiliary Taylor–Wiles excess `|Q|`): adjoining disjoint split
Taylor–Wiles primes `Q` yields global Greenberg–Wiles Euler–Poincaré excess `(Q.card : ℤ)`. -/
theorem cht_prop_2_3_5_tw_excess {ι : Type*} [DecidableEq ι] (K : Type*) [Field K] [CharZero K]
    {l : ℕ} (S_l S_min Q : Finset ι)
    (hd_lm : Disjoint S_l S_min) (hd_lq : Disjoint S_l Q) (hd_mq : Disjoint S_min Q)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val) :
    greenbergWilesExcess (S_l ∪ S_min ∪ Q) (chtPlaceExcess K S_l Q locDeg w δ)
      (chtArchH0 K J) 0 0 = (Q.card : ℤ) := by
  have hd_union : Disjoint (S_l ∪ S_min) Q := Finset.disjoint_union_left.mpr ⟨hd_lq, hd_mq⟩
  unfold greenbergWilesExcess
  rw [Finset.sum_union hd_union, Finset.sum_union hd_lm, sum_chtArchH0_eq_three_mul K J hJ]
  have hsum_ell :
      (∑ v ∈ S_l, chtPlaceExcess K S_l Q locDeg w δ v) = 3 * (totalRealDegree S_l locDeg : ℤ) := by
    have hcongr :
        (∑ v ∈ S_l, chtPlaceExcess K S_l Q locDeg w δ v) = ∑ v ∈ S_l, (3 * (locDeg v : ℤ)) :=
      Finset.sum_congr rfl fun v hv ↦
        (chtPlaceExcess_cases K S_l Q hd_lq locDeg w hfl δ v).1 hv
    rw [hcongr, ← Finset.mul_sum]
    simp [totalRealDegree]
  have hsum_min : (∑ v ∈ S_min, chtPlaceExcess K S_l Q locDeg w δ v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      (chtPlaceExcess_cases K S_l Q hd_lq locDeg w hfl δ v).2.2
        (Finset.disjoint_right.mp hd_lm hv) (Finset.disjoint_left.mp hd_mq hv)
  have hsum_tw : (∑ v ∈ Q, chtPlaceExcess K S_l Q locDeg w δ v) = (Q.card : ℤ) := by
    have hcongr : (∑ v ∈ Q, chtPlaceExcess K S_l Q locDeg w δ v) = ∑ _v ∈ Q, (1 : ℤ) :=
      Finset.sum_congr rfl fun v hv ↦
        (chtPlaceExcess_cases K S_l Q hd_lq locDeg w hfl δ v).2.1 hv
    rw [hcongr]
    simp
  rw [hsum_ell, hsum_min, hsum_tw]
  ring

/-- CHT Proposition 2.3.5 (minimal Euler–Poincaré vanishing `Q = ∅`): `∑ 3 d_v - 3 d = 0`. -/
theorem cht_prop_2_3_5_minimal_excess {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    [CharZero K] {l : ℕ} (S_l S_min : Finset ι) (hdisj : Disjoint S_l S_min)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val) :
    greenbergWilesExcess (S_l ∪ S_min) (chtPlaceExcess K S_l ∅ locDeg w δ)
      (chtArchH0 K J) 0 0 = 0 := by
  simpa using cht_prop_2_3_5_tw_excess K S_l S_min ∅ hdisj
    (Finset.disjoint_empty_right S_l) (Finset.disjoint_empty_right S_min) locDeg w hfl δ J hJ

/-- CHT Proposition 2.3.5 (minimal balance `Q = ∅`): `dim_K H^1_L = dim_K H^1_{L^⊥}`. -/
theorem cht_prop_2_3_5_minimal_balance {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    [CharZero K] {l : ℕ} (S_l S_min : Finset ι) (hdisj : Disjoint S_l S_min)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val)
    {dimSel dimDualSel : ℕ}
    (hgw : (dimSel : ℤ) - (dimDualSel : ℤ) =
      greenbergWilesExcess (S_l ∪ S_min) (chtPlaceExcess K S_l ∅ locDeg w δ)
        (chtArchH0 K J) 0 0) :
    dimSel = dimDualSel ∧ (dimDualSel = 0 → dimSel = 0) := by
  rw [cht_prop_2_3_5_minimal_excess K S_l S_min hdisj locDeg w hfl δ J hJ] at hgw
  exact ⟨by omega, fun _ ↦ by omega⟩

/-- CHT Proposition 2.3.5 (Taylor–Wiles Selmer dimension `|Q|`): killing dual Selmer forces
`dim_K H^1_{L_Q} = |Q|`, matching `ℤ_ℓ[[X_1, ..., X_{|Q|}]]`. -/
theorem cht_prop_2_3_5_tw_selmer_dim {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    [CharZero K] {l : ℕ} (S_l S_min Q : Finset ι)
    (hd_lm : Disjoint S_l S_min) (hd_lq : Disjoint S_l Q) (hd_mq : Disjoint S_min Q)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val)
    {dimSelQ dimDualSelQ : ℕ}
    (hgw : (dimSelQ : ℤ) - (dimDualSelQ : ℤ) =
      greenbergWilesExcess (S_l ∪ S_min ∪ Q) (chtPlaceExcess K S_l Q locDeg w δ)
        (chtArchH0 K J) 0 0) :
    dimSelQ = dimDualSelQ + Q.card ∧ (dimDualSelQ = 0 → dimSelQ = Q.card) := by
  rw [cht_prop_2_3_5_tw_excess K S_l S_min Q hd_lm hd_lq hd_mq locDeg w hfl δ J hJ] at hgw
  exact ⟨by omega, fun _ ↦ by omega⟩

/-- Concrete Poitou–Tate realization of CHT Proposition 2.3.5 for `resLQ : V →ₗ[K] W`. -/
theorem cht_prop_2_3_5_poitou_tate_tw {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    [CharZero K] {l : ℕ} (S_l S_min Q : Finset ι)
    (hd_lm : Disjoint S_l S_min) (hd_lq : Disjoint S_l Q) (hd_mq : Disjoint S_min Q)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val)
    {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (resLQ : V →ₗ[K] W)
    (hind : poitouTateIndex K resLQ =
      greenbergWilesExcess (S_l ∪ S_min ∪ Q) (chtPlaceExcess K S_l Q locDeg w δ)
        (chtArchH0 K J) 0 0) :
    (Module.finrank K V : ℤ) - (Module.finrank K W : ℤ) = (Q.card : ℤ) ∧
      Module.finrank K (LinearMap.ker resLQ) =
        Module.finrank K (W ⧸ LinearMap.range resLQ) + Q.card ∧
      (Module.finrank K (W ⧸ LinearMap.range resLQ) = 0 →
        Module.finrank K (LinearMap.ker resLQ) = Q.card) := by
  rw [cht_prop_2_3_5_tw_excess K S_l S_min Q hd_lm hd_lq hd_mq locDeg w hfl δ J hJ] at hind
  have hsub := (poitouTateIndex_eq_finrank_sub K resLQ).symm.trans hind
  unfold poitouTateIndex at hind
  exact ⟨hsub, by omega, fun _ ↦ by omega⟩

/-! ### Part IV: Closed Ground Realizations and Sharpness Counterexamples -/

/-- Closed ground Hodge–Tate triple `(0, 1, 2)` of parallel weight `0` in dimension `3`. -/
def stdHodgeTriple3 : Fin 3 → ℤ := ![0, 1, 2]

/-- Closed ground contragredient-self-dual Hodge–Tate triple `(-2, 0, 2)` of outer span `4`. -/
def shiftedHodgeTriple3 : Fin 3 → ℤ := ![-2, 0, 2]

/-- Closed ground irregular weight triple `(0, 0, 1)` with colliding weights `w 0 = w 1 = 0`. -/
def collapsedHodgeTriple3 : Fin 3 → ℤ := ![0, 0, 1]

/-- Closed ground regular weight triple `(0, 2, 4)` of span `4`, exceeding `l - 2` at `l = 5`. -/
def wideHodgeTriple3 : Fin 3 → ℤ := ![0, 2, 4]

/-- Closed ground rational skew-symmetric generator `E_{0,1} - E_{1,0} ∈ oddArchFixedSubspace ℚ`. -/
def ratSkewGenerator3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]

/-- Closed ground `ℓ`-adic local degree profile `(1, 2)` over a totally real cubic field. -/
def quadraticSplitDegrees : Fin 2 → ℕ := ![1, 2]

/-- `stdHodgeTriple3 = (0, 1, 2)` is regular, has span `2`, and is FL for all `l ≥ 5`. -/
theorem isFontaineLaffaille_stdTriple3 {l : ℕ} (hl : 5 ≤ l) :
    IsRegularHodgeTriple3 stdHodgeTriple3 ∧
      hodgeSpan3 stdHodgeTriple3 = 2 ∧ IsFontaineLaffailleRange3 l stdHodgeTriple3 := by
  have hreg : IsRegularHodgeTriple3 stdHodgeTriple3 :=
    (isRegularHodgeTriple3_iff stdHodgeTriple3).mpr (by decide)
  have hcast : (5 : ℤ) ≤ (l : ℤ) := Nat.cast_le.mpr hl
  refine ⟨hreg, rfl, hl, hreg, ?_⟩
  change (2 : ℤ) - 0 ≤ (l : ℤ) - 2
  linarith

/-- `shiftedHodgeTriple3 = (-2, 0, 2)` is self-dual, has span `4`, and is FL at `l = 7`. -/
theorem isFontaineLaffaille_shiftedSeven :
    dualHodgeTriple3 shiftedHodgeTriple3 = shiftedHodgeTriple3 ∧
      hodgeSpan3 shiftedHodgeTriple3 = 4 ∧ IsFontaineLaffailleRange3 7 shiftedHodgeTriple3 := by
  have hreg : IsRegularHodgeTriple3 shiftedHodgeTriple3 :=
    (isRegularHodgeTriple3_iff shiftedHodgeTriple3).mpr (by decide)
  exact ⟨fun3_ext rfl rfl rfl, rfl, ⟨by decide, hreg, by decide⟩⟩

/-- Positive span and `l = 7` FL evaluation of `collapsedHodgeTriple3` and `wideHodgeTriple3`. -/
theorem hodgeSpan3_collapsed_and_wide :
    hodgeSpan3 collapsedHodgeTriple3 = 1 ∧
      hodgeSpan3 wideHodgeTriple3 = 4 ∧ IsFontaineLaffailleRange3 7 wideHodgeTriple3 := by
  have hreg : IsRegularHodgeTriple3 wideHodgeTriple3 :=
    (isRegularHodgeTriple3_iff wideHodgeTriple3).mpr (by decide)
  exact ⟨rfl, rfl, ⟨by decide, hreg, by decide⟩⟩

/-- Evaluation of `ratSkewGenerator3` in `oddArchFixedSubspace ℚ` and cubic split sum `3`. -/
theorem ratSkewGenerator3_and_cubicSplit :
    ratSkewGenerator3 ∈ oddArchFixedSubspace ℚ ∧
      tracePairing3 ratSkewGenerator3 ratSkewGenerator3 = -2 ∧
      totalRealDegree Finset.univ quadraticSplitDegrees = 3 := by
  refine ⟨?_, by norm_num [tracePairing3, ratSkewGenerator3, Matrix.trace, Fin.sum_univ_three],
    by simp [totalRealDegree, quadraticSplitDegrees]⟩
  rw [mem_oddArchFixedSubspace_iff]
  exact matrix3_ext_of_entries
    (by norm_num [ratSkewGenerator3]) (by norm_num [ratSkewGenerator3])
    (by norm_num [ratSkewGenerator3]) (by norm_num [ratSkewGenerator3])
    (by norm_num [ratSkewGenerator3]) (by norm_num [ratSkewGenerator3])
    (by norm_num [ratSkewGenerator3]) (by norm_num [ratSkewGenerator3])
    (by norm_num [ratSkewGenerator3])

/-- Mod-`ℓ` realization over `ZMod p` for prime `p ≥ 5`: exact tangent dimensions `(3, 3, 1)`. -/
theorem zmod_prime_tangent_dimensions (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    Module.finrank (ZMod p) (Matrix (Fin 3) (Fin 3) (ZMod p) ⧸ filZeroEnd3 (ZMod p)) = 3 ∧
      Module.finrank (ZMod p) (oddArchFixedSubspace (ZMod p)) = 3 ∧
      Module.finrank (ZMod p) (twTorusLine (ZMod p)) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hc := isCompl_oddArch_of_two_ne_zero h2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (oddArchFixedSubspace (ZMod p)) (oddArchMinusSubspace (ZMod p))
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, fin3_finrank_matrix, finrank_bot, add_zero,
    finrank_oddArchMinusSubspace] at hsup
  exact ⟨finrank_quotient_filZeroEnd3 (ZMod p), by omega, (finrank_twPeirceBlocks (ZMod p)).1⟩

/-- Unpolarized `GL_3(K)` centralizer `{X | diag(1, 1, -1) X = X diag(1, 1, -1)}`. -/
def diagSignCentralizer3 (K : Type*) [Field K] :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | stdOddConjMatrix3 K * X = X * stdOddConjMatrix3 K}
  add_mem' {X Y} hX hY := by
    change stdOddConjMatrix3 K * (X + Y) = (X + Y) * stdOddConjMatrix3 K
    rw [mul_add, add_mul, hX, hY]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change stdOddConjMatrix3 K * (c • X) = (c • X) * stdOddConjMatrix3 K
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- Sharpness (i-a): Trivial/even archimedean conjugation `X ↦ X` fixes all `9` dimensions of
`M_3(K)`, producing a strictly negative global Euler–Poincaré defect `-6 d < 0` for `d ≥ 1`. -/
theorem sharpness_even_arch_conjugation {ι : Type*} (K : Type*) [Field K]
    (S_l : Finset ι) (locDeg : ι → ℕ) (hd : 1 ≤ totalRealDegree S_l locDeg) :
    Module.finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 9 ∧
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K))) 0 0 =
          - 6 * (totalRealDegree S_l locDeg : ℤ) ∧
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K))) 0 0 < 0 := by
  have htop : Module.finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 9 := by
    rw [finrank_top, fin3_finrank_matrix]
  have hexcess :
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K))) 0 0 =
        - 6 * (totalRealDegree S_l locDeg : ℤ) := by
    unfold greenbergWilesExcess
    rw [htop, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, totalRealDegree, Nat.cast_sum]
    ring
  have hdZ : (1 : ℤ) ≤ (totalRealDegree S_l locDeg : ℤ) := Nat.cast_le.mpr hd
  exact ⟨htop, hexcess, by linarith⟩

/-- Sharpness (i-b): Unpolarized `GL_3`-conjugation `X ↦ J X J⁻¹` by `J = diag(1, 1, -1)` has
`5`-dimensional centralizer `diagSignCentralizer3 K`, giving defect `-2 d < 0` for `d ≥ 1`. -/
theorem sharpness_unpolarized_centralizer {ι : Type*} (K : Type*) [Field K] [CharZero K]
    (S_l : Finset ι) (locDeg : ι → ℕ) (hd : 1 ≤ totalRealDegree S_l locDeg) :
    Module.finrank K (diagSignCentralizer3 K) = 5 ∧
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (diagSignCentralizer3 K)) 0 0 =
          - 2 * (totalRealDegree S_l locDeg : ℤ) ∧
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (diagSignCentralizer3 K)) 0 0 < 0 := by
  let toF : diagSignCentralizer3 K →ₗ[K] (Fin 5 → K) :=
    { toFun := fun X r ↦ X.1 (![(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)] r).1
        (![(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)] r).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invF : (Fin 5 → K) → diagSignCentralizer3 K := fun v ↦
    ⟨Matrix.of ![![v 0, v 1, 0], ![v 2, v 3, 0], ![0, 0, v 4]], by
      change stdOddConjMatrix3 K * _ = _ * stdOddConjMatrix3 K
      exact matrix3_ext_of_entries (by simp [stdOddConjMatrix3]) (by simp [stdOddConjMatrix3])
        (by simp [stdOddConjMatrix3]) (by simp [stdOddConjMatrix3])
        (by simp [stdOddConjMatrix3]) (by simp [stdOddConjMatrix3])
        (by simp [stdOddConjMatrix3]) (by simp [stdOddConjMatrix3])
        (by simp [stdOddConjMatrix3])⟩
  have hL : Function.LeftInverse invF toF := fun X ↦ Subtype.ext <| by
    have h2 : (2 : K) ≠ 0 := two_ne_zero (α := K)
    have hentry : ∀ i j : Fin 3,
        (![(1 : K), 1, -1] i) * X.1 i j = X.1 i j * (![(1 : K), 1, -1] j) := fun i j ↦ by
      simpa [stdOddConjMatrix3, Matrix.diagonal_mul, Matrix.mul_diagonal] using
        congrFun (congrFun X.2 i) j
    exact matrix3_ext_of_entries rfl rfl
      (eq_zero_of_eq_neg_self h2 (by simpa using hentry 0 2)).symm rfl rfl
      (eq_zero_of_eq_neg_self h2 (by simpa using hentry 1 2)).symm
      (eq_zero_of_eq_neg_self h2 (by simpa using (hentry 2 0).symm)).symm
      (eq_zero_of_eq_neg_self h2 (by simpa using (hentry 2 1).symm)).symm rfl
  have hR : Function.RightInverse invF toF := fun _ ↦ fun5_ext rfl rfl rfl rfl rfl
  have h5 : Module.finrank K (diagSignCentralizer3 K) = 5 := by
    rw [(LinearEquiv.ofBijective toF ⟨hL.injective, hR.surjective⟩).finrank_eq,
      Module.finrank_fin_fun]
  have hexcess :
      greenbergWilesExcess S_l (fun v ↦ 3 * (locDeg v : ℤ))
        (fun _ : Fin (totalRealDegree S_l locDeg) ↦
          Module.finrank K (diagSignCentralizer3 K)) 0 0 =
        - 2 * (totalRealDegree S_l locDeg : ℤ) := by
    unfold greenbergWilesExcess
    rw [h5, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, totalRealDegree, Nat.cast_sum]
    ring
  have hdZ : (1 : ℤ) ≤ (totalRealDegree S_l locDeg : ℤ) := Nat.cast_le.mpr hd
  exact ⟨h5, hexcess, by linarith⟩

/-- Sharpness (ii): Collapsing Hodge weights `collapsedHodgeTriple3 = (0, 0, 1)` enlarges `Fil^0`
from dimension `6` to `7` (`(2 + 1)` parabolic) and drops the quotient dimension from `3` to `2`. -/
theorem sharpness_collapsed_hodge_weights (K : Type*) [Field K] :
    ¬ IsRegularHodgeTriple3 collapsedHodgeTriple3 ∧
      Module.finrank K (hodgeFilZeroEnd3 K collapsedHodgeTriple3) = 7 ∧
      Module.finrank K
        (Matrix (Fin 3) (Fin 3) K ⧸ hodgeFilZeroEnd3 K collapsedHodgeTriple3) = 2 := by
  have hnotreg : ¬ IsRegularHodgeTriple3 collapsedHodgeTriple3 := by
    rw [isRegularHodgeTriple3_iff]
    decide
  let Q2 : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    { carrier := {M | ∀ i j : Fin 3, ¬ (i = 2 ∧ (j = 0 ∨ j = 1)) → M i j = 0}
      add_mem' := fun {M N} hM hN i j h ↦ by simp [hM i j h, hN i j h]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c {M} hM i j h ↦ by simp [hM i j h] }
  let toF : Q2 →ₗ[K] (Fin 2 → K) :=
    { toFun := fun M r ↦ M.1 (![(2, 0), (2, 1)] r).1 (![(2, 0), (2, 1)] r).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invF : (Fin 2 → K) → Q2 := fun v ↦
    ⟨Matrix.of ![![0, 0, 0], ![0, 0, 0], ![v 0, v 1, 0]],
      forall_fin3_pair (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ False.elim (h ⟨rfl, Or.inl rfl⟩))
        (fun h ↦ False.elim (h ⟨rfl, Or.inr rfl⟩)) (fun _ ↦ rfl)⟩
  have hL : Function.LeftInverse invF toF := fun M ↦ Subtype.ext <|
    matrix3_ext_of_entries (M.2 0 0 (by decide)).symm (M.2 0 1 (by decide)).symm
      (M.2 0 2 (by decide)).symm (M.2 1 0 (by decide)).symm (M.2 1 1 (by decide)).symm
      (M.2 1 2 (by decide)).symm rfl rfl (M.2 2 2 (by decide)).symm
  have hR : Function.RightInverse invF toF := fun _ ↦ fun2_ext rfl rfl
  have hdimQ2 : Module.finrank K Q2 = 2 := by
    rw [(LinearEquiv.ofBijective toF ⟨hL.injective, hR.surjective⟩).finrank_eq,
      Module.finrank_fin_fun]
  have hc : IsCompl (hodgeFilZeroEnd3 K collapsedHodgeTriple3) Q2 := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro M hF hQ
      exact matrix3_ext_of_entries (hQ 0 0 (by decide)) (hQ 0 1 (by decide)) (hQ 0 2 (by decide))
        (hQ 1 0 (by decide)) (hQ 1 1 (by decide)) (hQ 1 2 (by decide))
        (hF 2 0 (by decide)) (hF 2 1 (by decide)) (hQ 2 2 (by decide))
    · rw [codisjoint_iff_le_sup]
      intro M _
      let A : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of ![![M 0 0, M 0 1, M 0 2], ![M 1 0, M 1 1, M 1 2], ![0, 0, M 2 2]]
      let B : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 0, 0], ![0, 0, 0], ![M 2 0, M 2 1, 0]]
      have h00 : ¬ ((0 : ℤ) < 0) := by decide
      have h10 : ¬ ((1 : ℤ) < 0) := by decide
      have h11 : ¬ ((1 : ℤ) < 1) := by decide
      have hA : A ∈ hodgeFilZeroEnd3 K collapsedHodgeTriple3 :=
        forall_fin3_pair (False.elim ∘ h00) (False.elim ∘ h00) (False.elim ∘ h10)
          (False.elim ∘ h00) (False.elim ∘ h00) (False.elim ∘ h10)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (False.elim ∘ h11)
      have hB : B ∈ Q2 :=
        forall_fin3_pair (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun h ↦ False.elim (h ⟨rfl, Or.inl rfl⟩))
          (fun h ↦ False.elim (h ⟨rfl, Or.inr rfl⟩)) (fun _ ↦ rfl)
      have hsum : A + B = M := matrix3_ext_of_entries (add_zero _) (add_zero _) (add_zero _)
        (add_zero _) (add_zero _) (add_zero _) (zero_add _) (zero_add _) (add_zero _)
      exact hsum ▸ Submodule.add_mem_sup hA hB
  have h2 : Module.finrank K
      (Matrix (Fin 3) (Fin 3) K ⧸ hodgeFilZeroEnd3 K collapsedHodgeTriple3) = 2 := by
    rw [(Submodule.quotientEquivOfIsCompl _ Q2 hc).finrank_eq, hdimQ2]
  have hq := Submodule.finrank_quotient_add_finrank (hodgeFilZeroEnd3 K collapsedHodgeTriple3)
  have hm := fin3_finrank_matrix K
  exact ⟨hnotreg, by omega, h2⟩

/-- Sharpness (iii): `wideHodgeTriple3 = (0, 2, 4)` is regular and FL at `l = 7`, yet fails
`IsFontaineLaffailleRange3 5 wideHodgeTriple3` (`4 > 3`), and at `l = 3` no triple is FL. -/
theorem sharpness_fl_width_bound :
    IsRegularHodgeTriple3 wideHodgeTriple3 ∧ IsFontaineLaffailleRange3 7 wideHodgeTriple3 ∧
      ¬ IsFontaineLaffailleRange3 5 wideHodgeTriple3 ∧
      ∀ w : Fin 3 → ℤ, ¬ IsFontaineLaffailleRange3 3 w := by
  have h7 := hodgeSpan3_collapsed_and_wide.2.2
  exact ⟨(isRegular_of_flRange3 h7).1, h7, fun h5 ↦ absurd h5.2.2 (by decide),
    fun _ hw ↦ Nat.not_le.mpr (by decide) hw.1⟩

/-- Sharpness (iv): Non-vanishing dual Selmer obstruction (`0 < dimDualSelQ`) strictly inflates
`Q.card < dimSelQ` (`dimSelQ ≠ Q.card`). -/
theorem sharpness_nonvanishing_dual_selmer {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]
    [CharZero K] {l : ℕ} (S_l S_min Q : Finset ι)
    (hd_lm : Disjoint S_l S_min) (hd_lq : Disjoint S_l Q) (hd_mq : Disjoint S_min Q)
    (locDeg : ι → ℕ) (w : ∀ _ : ι, Fin 3 → ℤ) (hfl : ∀ v ∈ S_l, IsFontaineLaffailleRange3 l (w v))
    (δ : ∀ v : ι, (Fin (locDeg v) → hodgeFilZeroEnd3 K (w v)) →ₗ[K]
      (Fin (locDeg v) → Matrix (Fin 3) (Fin 3) K))
    (J : Fin (totalRealDegree S_l locDeg) → GL (Fin 3) K) (hJ : ∀ i, (J i).valᵀ = (J i).val)
    {dimSelQ dimDualSelQ : ℕ}
    (hgw : (dimSelQ : ℤ) - (dimDualSelQ : ℤ) =
      greenbergWilesExcess (S_l ∪ S_min ∪ Q) (chtPlaceExcess K S_l Q locDeg w δ)
        (chtArchH0 K J) 0 0)
    (hobst : 0 < dimDualSelQ) :
    Q.card < dimSelQ ∧ dimSelQ ≠ Q.card := by
  have hbal := (cht_prop_2_3_5_tw_selmer_dim K S_l S_min Q hd_lm hd_lq hd_mq
    locDeg w hfl δ J hJ hgw).1
  exact ⟨by omega, by omega⟩

end NumberTheory.GaloisDeformation.FontaineLiftDim3

end
