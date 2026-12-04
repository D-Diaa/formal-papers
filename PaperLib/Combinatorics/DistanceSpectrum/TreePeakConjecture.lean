module

public import PaperLib.Combinatorics.DistanceSpectrum.BlockDeterminant
public import PaperLib.Combinatorics.MatroidHodge.LogConcave

import PaperLib.Combinatorics.DistanceSpectrum.RealRooted
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Normalized Tree Distance Coefficients and Peak Location Conjectures

This module develops, under standard Lean axioms, normalized distance characteristic coefficients
`SimpleGraph.normDistCoeff` and `SimpleGraph.normDistCoeffSeq` of finite simple graphs, proves
Graham and Lovász's tree determinant specialization (`T.normDistCoeff 0 = |V| - 1` for `2 ≤ |V|`),
formulates the open Graham–Lovász–Collins tree distance peak conjecture
(`SimpleGraph.HasGrahamLovaszPeak`, `SimpleGraph.GrahamLovaszTreePeakConjectureAt`,
`SimpleGraph.GrahamLovaszTreePeakConjecture`) and the block-graph distance peak conjecture of
Abiad, Brimkov, Hayat, Khramova, and Koolen (`SimpleGraph.HasBlockGraphPeak`,
`SimpleGraph.BlockGraphPeakConjectureAt`, `SimpleGraph.BlockGraphPeakConjecture`) as canonical
`Prop` predicates, proves geometric-rescaling invariance and unconditional real-rooted
log-concavity for all finite simple graphs, and establishes order-threshold sharpness at `n = 1`
and `n = 2`.

## Main declarations

- **Normalized distance characteristic coefficients & tree determinant (`SimpleGraph`)**:
  `normDistCoeff`, `normDistCoeff_def`, `normDistCoeff_eq_neg_coeff_div`, `Iso.normDistCoeff_eq`,
  `normDistCoeffSeq`, `normDistCoeffSeq_def`, `normDistCoeffSeq_apply`, `Iso.normDistCoeffSeq_eq`,
  `IsTree.card_blockFinset_eq`, `IsTree.distDet_eq`, `IsTree.signedDistCoeff_zero_eq`,
  `IsTree.normDistCoeff_zero_eq`.
- **Graham–Lovász–Collins tree peak conjecture (`SimpleGraph`)**:
  `HasGrahamLovaszPeak`, `hasGrahamLovaszPeak_def`, `hasGrahamLovaszPeak_iff`,
  `HasGrahamLovaszPeak.isUnimodalFin`, `Iso.hasGrahamLovaszPeak_iff`,
  `GrahamLovaszTreePeakConjectureAt`, `grahamLovaszTreePeakConjectureAt_def`,
  `grahamLovaszTreePeakConjectureAt_iff`, `grahamLovaszTreePeakConjectureAt_iff_forall_fintype`,
  `GrahamLovaszTreePeakConjectureAt.hasGrahamLovaszPeak`,
  `GrahamLovaszTreePeakConjecture`, `grahamLovaszTreePeakConjecture_def`,
  `grahamLovaszTreePeakConjecture_iff`, `GrahamLovaszTreePeakConjecture.hasGrahamLovaszPeak`.
- **Block-graph peak interval conjecture (`SimpleGraph`)**:
  `HasBlockGraphPeak`, `hasBlockGraphPeak_def`, `hasBlockGraphPeak_iff`,
  `Iso.hasBlockGraphPeak_iff`, `BlockGraphPeakConjectureAt`, `BlockGraphPeakConjecture`.
- **Geometric rescaling, unconditional log-concavity & sharpness (`SimpleGraph`)**:
  `isLogConcaveFin_normDistCoeffSeq_iff`, `isLogConcaveFin_signedDistCoeffSeq`,
  `isLogConcaveFin_normDistCoeffSeq`, `normDistCoeffSeq_top_fin_two`,
  `not_hasGrahamLovaszPeak_top_fin_two`, `not_grahamLovaszTreePeakConjectureAt_two`,
  `not_hasGrahamLovaszPeak_top_fin_one`, `not_grahamLovaszTreePeakConjectureAt_one`,
  `blockGraphPeakConjectureAt_two`, `not_blockGraphPeakConjectureAt_one`.
-/

public section

open scoped Matrix Polynomial

universe u

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 2. Normalized Distance Characteristic Coefficients and Tree Determinant Formula -/

section NormalizedCoefficients

variable {V W : Type*}

/-- The `k`-th *normalized distance characteristic coefficient*
`d_k(G) = (-1)^{|V| - 1} c_k(G) / 2^{|V| - k - 2}` of a finite simple graph `G` over `ℝ`. -/
noncomputable def normDistCoeff [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  G.signedDistCoeff k / (2 : ℝ) ^ (Fintype.card V - k - 2)

theorem normDistCoeff_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.normDistCoeff k = G.signedDistCoeff k / (2 : ℝ) ^ (Fintype.card V - k - 2) := by rfl

/-- When `1 ≤ Fintype.card V`, `G.normDistCoeff k` equals
`-(G.distCharpoly ℝ).coeff k / 2 ^ (Fintype.card V - k - 2)`. -/
theorem normDistCoeff_eq_neg_coeff_div [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hV : 1 ≤ Fintype.card V) :
    G.normDistCoeff k = -(G.distCharpoly ℝ).coeff k / (2 : ℝ) ^ (Fintype.card V - k - 2) := by
  rw [normDistCoeff_def, G.signedDistCoeff_eq_neg_coeff k hV]

/-- Isomorphic finite simple graphs have equal normalized distance characteristic coefficients. -/
theorem Iso.normDistCoeff_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.normDistCoeff k = H.normDistCoeff k := by
  rw [normDistCoeff_def, normDistCoeff_def, e.signedDistCoeff_eq k, Fintype.card_congr e.toEquiv]

/-- The sequence `(d_0(G), ..., d_{|V| - 2}(G))` of the lower `Fintype.card V - 1` normalized
distance characteristic coefficients of a finite simple graph `G`, indexed by
`Fin (Fintype.card V - 1)`. -/
noncomputable def normDistCoeffSeq [Fintype V] (G : SimpleGraph V) :
    Fin (Fintype.card V - 1) → ℝ :=
  fun k ↦ G.normDistCoeff k.1

theorem normDistCoeffSeq_def [Fintype V] (G : SimpleGraph V) :
    G.normDistCoeffSeq = fun k : Fin (Fintype.card V - 1) ↦ G.normDistCoeff k.1 := by rfl

@[simp, grind =] theorem normDistCoeffSeq_apply [Fintype V] (G : SimpleGraph V)
    (k : Fin (Fintype.card V - 1)) : G.normDistCoeffSeq k = G.normDistCoeff k.1 := by rfl

/-- Graph isomorphisms preserve `normDistCoeffSeq` up to the canonical index cast induced by
`Fintype.card_congr`. -/
theorem Iso.normDistCoeffSeq_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : Fin (Fintype.card V - 1)) :
    G.normDistCoeffSeq k =
      H.normDistCoeffSeq (k.cast (congrArg (· - 1) (Fintype.card_congr e.toEquiv))) := by
  simpa only [normDistCoeffSeq_apply, Fin.val_cast] using e.normDistCoeff_eq k.1

end NormalizedCoefficients

section TreeDeterminant

variable {V : Type u} [Fintype V] {T : SimpleGraph V}

/-- Every finite tree `T` on at least `2` vertices has exactly `Fintype.card V - 1` blocks. -/
theorem IsTree.card_blockFinset_eq (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.blockFinset.card = Fintype.card V - 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hUnif := hT.isUniformBlockGraph_two
  have hSum :=
    IsBlockGraph.sum_card_sub_one_blockFinset (PaperLib.SimpleGraph.IsTree.isBlockGraph hT)
  have hEach : ∀ B ∈ T.blockFinset, B.card - 1 = 1 := fun B hB ↦ by
    have hcard : B.card = 2 := by
      simpa [Set.ncard_coe_finset] using hUnif.ncard_eq (mem_blockFinset_iff.mp hB)
    omega
  rwa [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one] at hSum

/-- **Graham–Lovász Tree Distance Determinant Formula (1978).** For any tree `T` on a finite vertex
type `V` with `2 ≤ Fintype.card V` and any commutative ring `R`,
`det D(T) = (-1) ^ (|V| - 1) * (|V| - 1) * 2 ^ (|V| - 2)`. -/
theorem IsTree.distDet_eq (hT : T.IsTree) (R : Type*) [CommRing R] (hn : 2 ≤ Fintype.card V) :
    T.distDet R =
      (-1 : R) ^ (Fintype.card V - 1) * ((Fintype.card V - 1 : ℕ) : R) *
        (2 : R) ^ (Fintype.card V - 2) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hUnif := hT.isUniformBlockGraph_two
  have hCardBlk := hT.card_blockFinset_eq hn
  have hSigned :=
    IsBlockGraph.signed_distDet_eq (PaperLib.SimpleGraph.IsTree.isBlockGraph hT) R
  have hCardTwo : ∀ B ∈ T.blockFinset, B.card = 2 := fun B hB ↦ by
    simpa [Set.ncard_coe_finset] using hUnif.ncard_eq (mem_blockFinset_iff.mp hB)
  have hTerm : ∀ B ∈ T.blockFinset,
      ((B.card : R) - 1) *
        (∏ C ∈ (by classical exact T.blockFinset.erase B : Finset (Finset V)), (C.card : R)) =
      (2 : R) ^ (Fintype.card V - 2) := fun B hB ↦ by
    have hEr : (by classical exact T.blockFinset.erase B : Finset (Finset V)) =
        T.blockFinset.erase B := by congr
    rw [hEr, hCardTwo B hB]
    have hProd : ∀ C ∈ T.blockFinset.erase B, (C.card : R) = 2 := fun C hC ↦ by
      rw [hCardTwo C (Finset.mem_of_mem_erase hC)]; norm_num
    rw [Finset.prod_congr rfl hProd, Finset.prod_const, Finset.card_erase_of_mem hB, hCardBlk,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]
    norm_num
  rw [Finset.sum_congr rfl hTerm, Finset.sum_const, hCardBlk, nsmul_eq_mul] at hSigned
  have hInv : (-1 : R) ^ (Fintype.card V - 1) * (-1 : R) ^ (Fintype.card V - 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc T.distDet R
      = ((-1 : R) ^ (Fintype.card V - 1) * (-1 : R) ^ (Fintype.card V - 1)) * T.distDet R := by
          rw [hInv, one_mul]
    _ = (-1 : R) ^ (Fintype.card V - 1) * ((-1 : R) ^ (Fintype.card V - 1) * T.distDet R) := by
          ring
    _ = (-1 : R) ^ (Fintype.card V - 1) * ((Fintype.card V - 1 : ℕ) : R) *
          (2 : R) ^ (Fintype.card V - 2) := by rw [hSigned, mul_assoc]

/-- For any finite tree `T` on at least `2` vertices,
`T.signedDistCoeff 0 = (|V| - 1) * 2 ^ (|V| - 2)`. -/
theorem IsTree.signedDistCoeff_zero_eq (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.signedDistCoeff 0 =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Fintype.card V - 2) := by
  rw [T.signedDistCoeff_zero_eq, hT.distDet_eq ℝ hn]
  have hsq : (-1 : ℝ) ^ (Fintype.card V - 1) * (-1 : ℝ) ^ (Fintype.card V - 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (((Fintype.card V - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Fintype.card V - 2)) * hsq

/-- For any finite tree `T` on at least `2` vertices, `T.normDistCoeff 0 = |V| - 1`. -/
theorem IsTree.normDistCoeff_zero_eq (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    T.normDistCoeff 0 = (Fintype.card V - 1 : ℕ) := by
  rw [normDistCoeff_def, Nat.sub_zero, hT.signedDistCoeff_zero_eq hn]
  exact mul_div_cancel_right₀ _ (by positivity)

end TreeDeterminant

/-! ### 3. The Graham–Lovász–Collins Tree Distance Peak Conjecture -/

section GrahamLovaszConjecture

/-- A finite simple graph `G` on `n = Fintype.card V` vertices *satisfies the
Graham–Lovász–Collins peak condition* if `G.normDistCoeffSeq` admits a mode
`k : Fin (n - 1)` satisfying `⌊n / 2⌋ ≤ k ≤ ⌈(1 - 1 / √5) * n⌉`. -/
def HasGrahamLovaszPeak {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ k : Fin (Fintype.card V - 1),
    IsModeOfFin G.normDistCoeffSeq k ∧
      Fintype.card V / 2 ≤ k.1 ∧
      (k.1 : ℤ) ≤ ⌈(1 - 1 / Real.sqrt 5) * (Fintype.card V : ℝ)⌉

theorem hasGrahamLovaszPeak_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.HasGrahamLovaszPeak =
      (∃ k : Fin (Fintype.card V - 1),
        IsModeOfFin G.normDistCoeffSeq k ∧
          Fintype.card V / 2 ≤ k.1 ∧
          (k.1 : ℤ) ≤ ⌈(1 - 1 / Real.sqrt 5) * (Fintype.card V : ℝ)⌉) := by rfl

@[simp, grind =] theorem hasGrahamLovaszPeak_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    G.HasGrahamLovaszPeak ↔
      ∃ k : Fin (Fintype.card V - 1),
        IsModeOfFin G.normDistCoeffSeq k ∧
          Fintype.card V / 2 ≤ k.1 ∧
          (k.1 : ℤ) ≤ ⌈(1 - 1 / Real.sqrt 5) * (Fintype.card V : ℝ)⌉ := by rfl

/-- Every finite simple graph satisfying `HasGrahamLovaszPeak` has a unimodal normalized
distance characteristic coefficient sequence. -/
theorem HasGrahamLovaszPeak.isUnimodalFin {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.HasGrahamLovaszPeak) : IsUnimodalFin G.normDistCoeffSeq := by
  obtain ⟨k, hk, _, _⟩ := hG; exact ⟨k, hk⟩

private lemma hasGrahamLovaszPeak_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.HasGrahamLovaszPeak) : H.HasGrahamLovaszPeak := by
  obtain ⟨k, hk, hlo, hhi⟩ := hG
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hsub : Fintype.card V - 1 = Fintype.card W - 1 := congrArg (· - 1) hcard
  refine ⟨k.cast hsub, ?_, by simpa only [Fin.val_cast, ← hcard] using hlo,
    by simpa only [Fin.val_cast, ← hcard] using hhi⟩
  rw [isModeOfFin_iff] at hk ⊢
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · rw [e.symm.normDistCoeffSeq_eq i, e.symm.normDistCoeffSeq_eq j]
    exact hk.1 (i.cast hsub.symm) (j.cast hsub.symm) hij hjk
  · rw [e.symm.normDistCoeffSeq_eq i, e.symm.normDistCoeffSeq_eq j]
    exact hk.2 (i.cast hsub.symm) (j.cast hsub.symm) hki hij

/-- The Graham–Lovász–Collins peak condition is invariant under graph isomorphism. -/
theorem Iso.hasGrahamLovaszPeak_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasGrahamLovaszPeak ↔ H.HasGrahamLovaszPeak :=
  ⟨hasGrahamLovaszPeak_of_iso e, hasGrahamLovaszPeak_of_iso e.symm⟩

/-- Fixed-order **Graham–Lovász–Collins Tree Distance Peak Conjecture** at vertex count `n`:
every tree on `Fin n` satisfies the Graham–Lovász–Collins peak condition. -/
def GrahamLovaszTreePeakConjectureAt (n : ℕ) : Prop :=
  ∀ (T : SimpleGraph (Fin n)), T.IsTree → T.HasGrahamLovaszPeak

theorem grahamLovaszTreePeakConjectureAt_def (n : ℕ) :
    GrahamLovaszTreePeakConjectureAt n =
      (∀ (T : SimpleGraph (Fin n)), T.IsTree → T.HasGrahamLovaszPeak) := by rfl

@[simp, grind =] theorem grahamLovaszTreePeakConjectureAt_iff {n : ℕ} :
    GrahamLovaszTreePeakConjectureAt n ↔
      ∀ (T : SimpleGraph (Fin n)), T.IsTree → T.HasGrahamLovaszPeak := by rfl

/-- Universe-polymorphic `Fintype` transfer for `GrahamLovaszTreePeakConjectureAt n`: the fixed
order-`n` conjecture on `Fin n` is equivalent to holding on every `n`-element finite vertex type
`V : Type u`. -/
theorem grahamLovaszTreePeakConjectureAt_iff_forall_fintype {n : ℕ} :
    GrahamLovaszTreePeakConjectureAt n ↔
      ∀ {V : Type u} [Fintype V], Fintype.card V = n →
        ∀ (T : SimpleGraph V), T.IsTree → T.HasGrahamLovaszPeak := by
  refine ⟨fun h V _ hcard T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · let e₀ : Fin n ≃ V := (finCongr hcard.symm).trans (Fintype.equivFin V).symm
    let eIso : T.comap e₀ ≃g T := Iso.comap e₀ T
    exact eIso.hasGrahamLovaszPeak_iff.mp (h (T.comap e₀) (eIso.isTree_iff.mpr hT))
  · let eIso : T.comap (Equiv.ulift.{u} (α := Fin n)) ≃g T :=
      Iso.comap (Equiv.ulift.{u} (α := Fin n)) T
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    exact eIso.hasGrahamLovaszPeak_iff.mp (h hcard _ (eIso.isTree_iff.mpr hT))

/-- Conditional elimination under standard Lean axioms of `GrahamLovaszTreePeakConjectureAt n` for
any tree `T` on
an `n`-vertex finite type `V`. -/
theorem GrahamLovaszTreePeakConjectureAt.hasGrahamLovaszPeak {V : Type*} [Fintype V]
    {n : ℕ} (hconj : GrahamLovaszTreePeakConjectureAt n) {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = n) : T.HasGrahamLovaszPeak :=
  grahamLovaszTreePeakConjectureAt_iff_forall_fintype.mp hconj hcard T hT

/-- **Graham–Lovász–Collins Tree Distance Peak Conjecture** (`n ≥ 3`): for every integer `n ≥ 3`
and every tree `T` on `n` vertices, the normalized distance characteristic coefficient sequence of
`T` is unimodal with a mode in `[⌊n / 2⌋, ⌈(1 - 1 / √5) * n⌉]`. -/
def GrahamLovaszTreePeakConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → GrahamLovaszTreePeakConjectureAt n

theorem grahamLovaszTreePeakConjecture_def :
    GrahamLovaszTreePeakConjecture = (∀ n : ℕ, 3 ≤ n → GrahamLovaszTreePeakConjectureAt n) := by rfl

@[simp, grind =] theorem grahamLovaszTreePeakConjecture_iff :
    GrahamLovaszTreePeakConjecture ↔ ∀ n : ℕ, 3 ≤ n → GrahamLovaszTreePeakConjectureAt n := by rfl

/-- Conditional elimination under standard Lean axioms of `GrahamLovaszTreePeakConjecture` for any
finite tree `T`
on `3 ≤ Fintype.card V` vertices. -/
theorem GrahamLovaszTreePeakConjecture.hasGrahamLovaszPeak {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hconj : GrahamLovaszTreePeakConjecture) (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) : T.HasGrahamLovaszPeak :=
  (hconj (Fintype.card V) hn).hasGrahamLovaszPeak hT rfl

end GrahamLovaszConjecture

/-! ### 4. Geometric Rescaling and Unconditional Log-Concavity -/

section GeometricRescalingLogConcave

variable {V : Type*} [Fintype V]

/-- Geometric rescaling by powers of `2` preserves log-concavity: `G.normDistCoeffSeq` is
log-concave if and only if the unnormalized signed sequence `G.signedDistCoeffSeq` is
log-concave. -/
theorem isLogConcaveFin_normDistCoeffSeq_iff (G : SimpleGraph V) :
    IsLogConcaveFin G.normDistCoeffSeq ↔ IsLogConcaveFin G.signedDistCoeffSeq := by
  rw [isLogConcaveFin_iff, isLogConcaveFin_iff]
  refine forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  simp only [normDistCoeffSeq_apply, signedDistCoeffSeq_apply, normDistCoeff_def]
  set e₀ := Fintype.card V - k - 2
  set e₁ := Fintype.card V - (k + 1) - 2
  set e₂ := Fintype.card V - (k + 2) - 2
  have hexp : e₀ + e₂ = 2 * e₁ := by omega
  have hden : (2 : ℝ) ^ e₀ * (2 : ℝ) ^ e₂ = ((2 : ℝ) ^ e₁) ^ 2 := by
    rw [← pow_add, hexp, pow_mul']
  rw [div_mul_div_comm, hden, div_pow]
  exact div_le_div_iff_of_pos_right (by positivity)

/-- For every finite simple graph `G`, the signed distance characteristic coefficient sequence
`G.signedDistCoeffSeq` is unconditionally log-concave. -/
theorem isLogConcaveFin_signedDistCoeffSeq (G : SimpleGraph V) :
    IsLogConcaveFin G.signedDistCoeffSeq := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · exact isLogConcaveFin_of_le_two (by omega) _
  · have hEq : G.signedDistCoeffSeq =
        fun i : Fin (Fintype.card V - 1) ↦ -(G.distCharpoly ℝ).coeff i.1 :=
      funext fun i ↦ (G.signedDistCoeffSeq_apply i).trans (G.signedDistCoeff_eq_neg_coeff i.1 hpos)
    rw [hEq]
    exact G.splits_distCharpoly_real.isLogConcaveFin_neg_coeff (Fintype.card V - 1)

/-- For every finite simple graph `G`, the normalized distance characteristic coefficient sequence
`G.normDistCoeffSeq` is unconditionally log-concave. -/
theorem isLogConcaveFin_normDistCoeffSeq (G : SimpleGraph V) :
    IsLogConcaveFin G.normDistCoeffSeq :=
  (G.isLogConcaveFin_normDistCoeffSeq_iff).mpr G.isLogConcaveFin_signedDistCoeffSeq

end GeometricRescalingLogConcave

section BlockGraphPeakConjecture

/-- A finite simple graph `G` on `n = Fintype.card V` vertices *has a block-graph peak in
`[⌊n / 3⌋, ⌊n / 2⌋]`* if its unnormalized signed distance characteristic coefficient sequence
`G.signedDistCoeffSeq` admits a mode `k : Fin (n - 1)` with `n / 3 ≤ k ≤ n / 2` (Abiad, Brimkov,
Hayat, Khramova, and Koolen, *Linear Algebra Appl.* 693 (2024), Question 5.1). -/
def HasBlockGraphPeak {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ k : Fin (Fintype.card V - 1),
    IsModeOfFin G.signedDistCoeffSeq k ∧
      Fintype.card V / 3 ≤ k.1 ∧ k.1 ≤ Fintype.card V / 2

theorem hasBlockGraphPeak_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.HasBlockGraphPeak =
      (∃ k : Fin (Fintype.card V - 1),
        IsModeOfFin G.signedDistCoeffSeq k ∧
          Fintype.card V / 3 ≤ k.1 ∧ k.1 ≤ Fintype.card V / 2) := by rfl

@[simp, grind =] theorem hasBlockGraphPeak_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.HasBlockGraphPeak ↔
      ∃ k : Fin (Fintype.card V - 1),
        IsModeOfFin G.signedDistCoeffSeq k ∧
          Fintype.card V / 3 ≤ k.1 ∧ k.1 ≤ Fintype.card V / 2 := by rfl

/-- Every finite simple graph satisfying `HasBlockGraphPeak` has a unimodal signed distance
characteristic coefficient sequence. -/
theorem HasBlockGraphPeak.isUnimodalFin {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.HasBlockGraphPeak) : IsUnimodalFin G.signedDistCoeffSeq := by
  obtain ⟨k, hk, _, _⟩ := hG; exact ⟨k, hk⟩

private lemma hasBlockGraphPeak_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.HasBlockGraphPeak) : H.HasBlockGraphPeak := by
  obtain ⟨k, hk, hlo, hhi⟩ := hG
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hsub : Fintype.card V - 1 = Fintype.card W - 1 := congrArg (· - 1) hcard
  refine ⟨k.cast hsub, ?_, by simpa only [Fin.val_cast, ← hcard] using hlo,
    by simpa only [Fin.val_cast, ← hcard] using hhi⟩
  rw [isModeOfFin_iff] at hk ⊢
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · rw [e.symm.signedDistCoeffSeq_eq i, e.symm.signedDistCoeffSeq_eq j]
    exact hk.1 (i.cast hsub.symm) (j.cast hsub.symm) hij hjk
  · rw [e.symm.signedDistCoeffSeq_eq i, e.symm.signedDistCoeffSeq_eq j]
    exact hk.2 (i.cast hsub.symm) (j.cast hsub.symm) hki hij

/-- Graph isomorphisms preserve `HasBlockGraphPeak`. -/
theorem Iso.hasBlockGraphPeak_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasBlockGraphPeak ↔ H.HasBlockGraphPeak :=
  ⟨hasBlockGraphPeak_of_iso e, hasBlockGraphPeak_of_iso e.symm⟩

/-- Fixed-order **Block-Graph Distance Peak Conjecture** at vertex count `n` (Abiad, Brimkov,
Hayat, Khramova, and Koolen, *Linear Algebra Appl.* 693 (2024), Question 5.1): every block graph
on `Fin n` has a signed distance characteristic coefficient mode in `[⌊n / 3⌋, ⌊n / 2⌋]`. -/
def BlockGraphPeakConjectureAt (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)), IsBlockGraph G → G.HasBlockGraphPeak

theorem blockGraphPeakConjectureAt_def (n : ℕ) :
    BlockGraphPeakConjectureAt n =
      (∀ (G : SimpleGraph (Fin n)), IsBlockGraph G → G.HasBlockGraphPeak) := by rfl

@[simp, grind =] theorem blockGraphPeakConjectureAt_iff {n : ℕ} :
    BlockGraphPeakConjectureAt n ↔
      ∀ (G : SimpleGraph (Fin n)), IsBlockGraph G → G.HasBlockGraphPeak := by rfl

/-- Universe-polymorphic `Fintype` transfer for `BlockGraphPeakConjectureAt n`. -/
theorem blockGraphPeakConjectureAt_iff_forall_fintype {n : ℕ} :
    BlockGraphPeakConjectureAt n ↔
      ∀ {V : Type u} [Fintype V], Fintype.card V = n →
        ∀ (G : SimpleGraph V), IsBlockGraph G → G.HasBlockGraphPeak := by
  refine ⟨fun h V _ hcard G hG ↦ ?_, fun h G hG ↦ ?_⟩
  · let e₀ : Fin n ≃ V := (finCongr hcard.symm).trans (Fintype.equivFin V).symm
    let eIso : G.comap e₀ ≃g G := Iso.comap e₀ G
    exact eIso.hasBlockGraphPeak_iff.mp
      (h (G.comap e₀) ((PaperLib.SimpleGraph.Iso.isBlockGraph_iff eIso).mp hG))
  · let eIso : G.comap (Equiv.ulift.{u} (α := Fin n)) ≃g G :=
      Iso.comap (Equiv.ulift.{u} (α := Fin n)) G
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    exact eIso.hasBlockGraphPeak_iff.mp
      (h hcard _ ((PaperLib.SimpleGraph.Iso.isBlockGraph_iff eIso).mp hG))

/-- Conditional elimination of `BlockGraphPeakConjectureAt n` under standard Lean axioms. -/
theorem BlockGraphPeakConjectureAt.hasBlockGraphPeak {V : Type*} [Fintype V] {n : ℕ}
    (hconj : BlockGraphPeakConjectureAt n) {G : SimpleGraph V} (hG : IsBlockGraph G)
    (hcard : Fintype.card V = n) : G.HasBlockGraphPeak :=
  blockGraphPeakConjectureAt_iff_forall_fintype.mp hconj hcard G hG

/-- **Block-Graph Distance Peak Conjecture** (`n ≥ 2`, Abiad, Brimkov, Hayat, Khramova, and Koolen,
*Linear Algebra Appl.* 693 (2024), Question 5.1): for every `n ≥ 2` and every block graph `G` on
`n` vertices, `G.signedDistCoeffSeq` is unimodal with a mode in `[⌊n / 3⌋, ⌊n / 2⌋]`. -/
def BlockGraphPeakConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → BlockGraphPeakConjectureAt n

theorem blockGraphPeakConjecture_def :
    BlockGraphPeakConjecture = (∀ n : ℕ, 2 ≤ n → BlockGraphPeakConjectureAt n) := by rfl

@[simp, grind =] theorem blockGraphPeakConjecture_iff :
    BlockGraphPeakConjecture ↔ ∀ n : ℕ, 2 ≤ n → BlockGraphPeakConjectureAt n := by rfl

/-- Conditional elimination of `BlockGraphPeakConjecture` under standard Lean axioms. -/
theorem BlockGraphPeakConjecture.hasBlockGraphPeak {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconj : BlockGraphPeakConjecture) (hG : IsBlockGraph G) (hn : 2 ≤ Fintype.card V) :
    G.HasBlockGraphPeak :=
  (hconj (Fintype.card V) hn).hasBlockGraphPeak hG rfl

end BlockGraphPeakConjecture


section OrderThresholdSharpness

/-- On `Fin 2`, the complete graph `⊤` (`K_2`) has normalized distance characteristic coefficient
sequence `![1]`. -/
theorem normDistCoeffSeq_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normDistCoeffSeq = ![1] := by
  have hEq : (⊤ : SimpleGraph (Fin 2)) = starGraph (0 : Fin 2) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  ext k; fin_cases k
  rw [normDistCoeffSeq_apply, hEq, (isTree_starGraph (0 : Fin 2)).normDistCoeff_zero_eq (by simp)]
  norm_num; rfl

/-- Sharpness of `3 ≤ n` at `n = 2`: the `2`-vertex tree `⊤ : SimpleGraph (Fin 2)` (`K_2`) fails
`HasGrahamLovaszPeak` because its unique index `0 : Fin 1` satisfies `0 < ⌊2 / 2⌋ = 1`. -/
theorem not_hasGrahamLovaszPeak_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasGrahamLovaszPeak := by
  rw [hasGrahamLovaszPeak_iff]; rintro ⟨k, -, hlo, -⟩
  have hk0 : k.1 = 0 := by have := k.2; simp at this; omega
  simp [hk0] at hlo

/-- `GrahamLovaszTreePeakConjectureAt 2` is false, witnessing sharpness of `3 ≤ n` in
`GrahamLovaszTreePeakConjecture`. -/
theorem not_grahamLovaszTreePeakConjectureAt_two :
    ¬ GrahamLovaszTreePeakConjectureAt 2 := by
  intro h2
  have hEq : (⊤ : SimpleGraph (Fin 2)) = starGraph (0 : Fin 2) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  exact not_hasGrahamLovaszPeak_top_fin_two (h2 _ (hEq ▸ isTree_starGraph (0 : Fin 2)))

/-- Sharpness of `3 ≤ n` at `n = 1`: `⊤ : SimpleGraph (Fin 1)` (`K_1`) fails
`HasGrahamLovaszPeak` because `Fin (1 - 1) = Fin 0` is empty. -/
theorem not_hasGrahamLovaszPeak_top_fin_one :
    ¬ (⊤ : SimpleGraph (Fin 1)).HasGrahamLovaszPeak := by
  rw [hasGrahamLovaszPeak_iff]; rintro ⟨k, -⟩; exact Fin.elim0 k

/-- `GrahamLovaszTreePeakConjectureAt 1` is false, since `(⊤ : SimpleGraph (Fin 1)).IsTree` holds
while `Fin (1 - 1)` has no mode. -/
theorem not_grahamLovaszTreePeakConjectureAt_one :
    ¬ GrahamLovaszTreePeakConjectureAt 1 := by
  intro h1
  have hEq : (⊤ : SimpleGraph (Fin 1)) = starGraph (0 : Fin 1) := by
    ext u v; fin_cases u; fin_cases v; decide
  exact not_hasGrahamLovaszPeak_top_fin_one (h1 _ (hEq ▸ isTree_starGraph (0 : Fin 1)))


/-- Unconditional verification of `BlockGraphPeakConjectureAt 2`: every block graph on `Fin 2` has
unique index `0 : Fin 1`, which satisfies `⌊2 / 3⌋ = 0 ≤ 0 ≤ 1 = ⌊2 / 2⌋`. -/
theorem blockGraphPeakConjectureAt_two : BlockGraphPeakConjectureAt 2 := by
  intro G _
  refine hasBlockGraphPeak_iff.mpr ⟨⟨0, by simp⟩, ?_, by simp, by simp⟩
  rw [isModeOfFin_iff]
  exact ⟨fun i j _ _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    fun i j _ _ ↦ by fin_cases i; fin_cases j; exact le_rfl⟩

/-- Sharpness of `2 ≤ n` in `BlockGraphPeakConjecture`: `BlockGraphPeakConjectureAt 1` is false
because `IsBlockGraph (⊤ : SimpleGraph (Fin 1))` holds while `Fin (1 - 1) = Fin 0` is empty. -/
theorem not_blockGraphPeakConjectureAt_one : ¬ BlockGraphPeakConjectureAt 1 := by
  intro h1
  obtain ⟨k, -⟩ := hasBlockGraphPeak_iff.mp
    (h1 (completeGraph (Fin 1)) isBlockGraph_completeGraph)
  exact Fin.elim0 k

end OrderThresholdSharpness

end SimpleGraph
