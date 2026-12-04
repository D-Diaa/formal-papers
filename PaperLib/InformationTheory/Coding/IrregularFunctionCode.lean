module

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.FunctionCorrecting
public import PaperLib.InformationTheory.Coding.IrregularCode
public import Mathlib.Combinatorics.SimpleGraph.Clique

import TauCeti.InformationTheory.Hamming

/-!
# Irregular-Distance Equivalence, Conflict Graphs, and Function-Correcting Symbol-Pair Codes

This module bridges `TauCeti.IsFunctionCorrectingCode` and `TauCeti.optimalFCCRedundancy` to
irregular-distance codes, conflict-graph independent sets, and $2$-symbol (symbol-pair) channels
built on `TauCeti.bSymbolDist 2` and `TauCeti.bSymbolWeight 2`:

1. **Irregular-distance reduction**:
   `Coding.distReqMatrix` ($D_f(t, u_0, \dots, u_{M-1})$), systematic-append characterizations,
   `Coding.optimalFCCRedundancy_zero_right`, exact equivalence
   `Coding.optimalFCCRedundancy_eq_minIrregularCodeLen` over `ZMod 2`, and the subset lower bound
   `Coding.minIrregularCodeLen_distReqMatrix_le_optimalFCCRedundancy`.
2. **Conflict graph characterization**:
   `Coding.fccConflictGraph` ($G_f(k, t, r)$), `Coding.graphOptimalRedundancy`
   ($\gamma_f(k, t)$), the independent-set characterization
   `Coding.exists_isNIndepSet_fccConflictGraph_iff`, and exact equivalence
   `Coding.graphOptimalRedundancy_eq_optimalFCCRedundancy` over arbitrary finite fields.
3. **Symbol-pair (`bSymbolDist 2`) Hamming strict gap, FCSPCs, and quaternary Plotkin cap**:
   `Coding.hammingDist_le_bSymbolDist`,
   `Coding.hammingDist_add_one_le_bSymbolDist_of_exists_eq`, `Coding.IsFunctionCorrectingPairCode`,
   `Coding.optimalPairRedundancy` ($r_{\mathrm{p}}^f(k, t)$), `Coding.card_mul_sum_ne_le`, and
   the $4$-ary cyclic symbol-pair Plotkin cap (`Coding.four_mul_sum_symbolPairBoundary_le`,
   `Coding.sum_symbolPairBoundary_le_div_four`).
4. **Witnesses**:
   constant-function witnesses, exact projection FCC redundancy `2 * t` on `Fin 2 → ZMod 2`, strict
   FCSPC redundancy separation `optimalPairRedundancy (fun u ↦ u 0) 1 = 1 < 2`, a `Fin 3`
   symbol-pair strict gap witness, and negative witnesses below `2 * t`.

## Main declarations

* `Coding.isFunctionCorrectingCode_mkSystematicEncoder_iff`,
  `Coding.isFunctionCorrectingCode_mkSystematicEncoder_iff_sub_le`,
  `Coding.optimalFCCRedundancy_le_of_mkSystematicEncoder`,
  `Coding.mkSystematicEncoder_redundancyPart`,
  `Coding.exists_redundancy_optimalFCCRedundancy`, `Coding.optimalFCCRedundancy_zero_right`,
  `Coding.distReqMatrix`, `Coding.distReqMatrix_def`, `Coding.distReqMatrix_apply`,
  `Coding.distReqMatrix_apply_of_ne`, `Coding.distReqMatrix_apply_of_eq`,
  `Coding.isDistReqMatrix_distReqMatrix`, `Coding.optimalFCCRedundancy_eq_minIrregularCodeLen`,
  `Coding.minIrregularCodeLen_distReqMatrix_le_optimalFCCRedundancy`.
* `Coding.fccConflictGraph`, `Coding.fccConflictGraph_adj`, `Coding.graphOptimalRedundancy`,
  `Coding.graphOptimalRedundancy_def`, `Coding.exists_isNIndepSet_fccConflictGraph_iff`,
  `Coding.graphOptimalRedundancy_eq_optimalFCCRedundancy`.
* `Coding.hammingDist_le_bSymbolDist`, `Coding.hammingDist_add_one_le_bSymbolDist_of_exists_eq`,
  `Coding.IsFunctionCorrectingPairCode`, `Coding.isFunctionCorrectingPairCode_def`,
  `Coding.isFunctionCorrectingPairCode_iff`,
  `Coding.IsFunctionCorrectingPairCode.isSystematicEncoder`,
  `Coding.IsFunctionCorrectingPairCode.dist_ge`,
  `Coding.IsFunctionCorrectingPairCode.eq_of_bSymbolDist_le`,
  `Coding.isFunctionCorrectingPairCode_of_fcc`, `Coding.exists_isFunctionCorrectingPairCode`,
  `Coding.optimalPairRedundancy`, `Coding.optimalPairRedundancy_def`,
  `Coding.exists_isFunctionCorrectingPairCode_optimalPairRedundancy`,
  `Coding.optimalPairRedundancy_le`, `Coding.optimalPairRedundancy_le_of_mkSystematicEncoder`,
  `Coding.le_optimalPairRedundancy_iff`, `Coding.optimalPairRedundancy_le_optimalFCCRedundancy`,
  `Coding.optimalPairRedundancy_zero_right`, `Coding.card_mul_sum_ne_le`,
  `Coding.four_mul_sum_symbolPairBoundary_le`, `Coding.sum_symbolPairBoundary_le_div_four`.
* `Coding.optimalFCCRedundancy_const`, `Coding.optimalPairRedundancy_const`,
  `Coding.optimalFCCRedundancy_proj_fin_two`,
  `Coding.not_isFunctionCorrectingCode_proj_fin_two_of_lt`,
  `Coding.bSymbolDist_two_witness_fin_three`, `Coding.optimalPairRedundancy_proj_fin_two_one`.
-/

public section

namespace Coding

open TauCeti

/-! ### Systematic FCC bridges and irregular-distance reduction -/

section IrregularReduction

/-- An encoder built via `TauCeti.mkSystematicEncoder p` is an `(f, t)`-FCC if and only if
`2 * t + 1 ≤ hammingDist u₁ u₂ + hammingDist (p u₁) (p u₂)` whenever `f u₁ ≠ f u₂`. -/
theorem isFunctionCorrectingCode_mkSystematicEncoder_iff {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {p : (Fin k → F) → (Fin r → F)} :
    IsFunctionCorrectingCode f t (mkSystematicEncoder p) ↔
      ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ →
        2 * t + 1 ≤ hammingDist u₁ u₂ + hammingDist (p u₁) (p u₂) := by
  have hsys : IsSystematicEncoder (mkSystematicEncoder p) :=
    isSystematicEncoder_mkSystematicEncoder p
  simp only [isFunctionCorrectingCode_iff, hsys, true_and]
  refine ⟨fun h u₁ u₂ hne ↦ ?_, fun h u₁ u₂ hne ↦ ?_⟩
  · simpa [hsys.hammingDist_eq u₁ u₂, redundancyPart_mkSystematicEncoder] using h u₁ u₂ hne
  · simpa [hsys.hammingDist_eq u₁ u₂, redundancyPart_mkSystematicEncoder] using h u₁ u₂ hne

/-- Gap characterization of `TauCeti.IsFunctionCorrectingCode f t (TauCeti.mkSystematicEncoder p)`:
`2 * t + 1 - hammingDist u₁ u₂ ≤ hammingDist (p u₁) (p u₂)` whenever `f u₁ ≠ f u₂`. -/
theorem isFunctionCorrectingCode_mkSystematicEncoder_iff_sub_le {F Y : Type*} [DecidableEq F]
    {k r : ℕ} {f : (Fin k → F) → Y} {t : ℕ} {p : (Fin k → F) → (Fin r → F)} :
    IsFunctionCorrectingCode f t (mkSystematicEncoder p) ↔
      ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ →
        2 * t + 1 - hammingDist u₁ u₂ ≤ hammingDist (p u₁) (p u₂) := by
  rw [isFunctionCorrectingCode_mkSystematicEncoder_iff]
  refine ⟨fun h u₁ u₂ hne ↦ ?_, fun h u₁ u₂ hne ↦ ?_⟩ <;>
    have hstep := h u₁ u₂ hne <;> omega

/-- Every `(f, t)`-FCC `c` satisfies the redundancy-gap bound
`2 * t + 1 - hammingDist u₁ u₂ ≤ hammingDist (redundancyPart c u₁) (redundancyPart c u₂)` whenever
`f u₁ ≠ f u₂`. -/
theorem sub_le_hammingDist_redundancyPart_of_fcc {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) {u₁ u₂ : Fin k → F} (hne : f u₁ ≠ f u₂) :
    2 * t + 1 - hammingDist u₁ u₂ ≤
      hammingDist (redundancyPart c u₁) (redundancyPart c u₂) := by
  have hdist := hc.dist_ge hne
  rw [hc.isSystematicEncoder.hammingDist_eq u₁ u₂] at hdist
  omega

/-- Any systematic encoder equals `TauCeti.mkSystematicEncoder (TauCeti.redundancyPart c)`. -/
theorem mkSystematicEncoder_redundancyPart {F : Type*} {k r : ℕ}
    {c : (Fin k → F) → (Fin (k + r) → F)} (hc : IsSystematicEncoder c) :
    mkSystematicEncoder (redundancyPart c) = c := by
  funext u
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · simp [hc.apply_castAdd u i]
  · simp [redundancyPart_apply]

/-- A redundancy map `p : (Fin k → F) → (Fin r → F)` satisfying
`2 * t + 1 ≤ hammingDist u₁ u₂ + hammingDist (p u₁) (p u₂)` whenever `f u₁ ≠ f u₂` bounds
`TauCeti.optimalFCCRedundancy f t ≤ r`. -/
theorem optimalFCCRedundancy_le_of_mkSystematicEncoder {F Y : Type*} [Field F] [DecidableEq F]
    {k r : ℕ} {f : (Fin k → F) → Y} {t : ℕ} {p : (Fin k → F) → (Fin r → F)}
    (hp : ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ →
      2 * t + 1 ≤ hammingDist u₁ u₂ + hammingDist (p u₁) (p u₂)) :
    optimalFCCRedundancy f t ≤ r :=
  optimalFCCRedundancy_le (isFunctionCorrectingCode_mkSystematicEncoder_iff.mpr hp)

/-- There exists a redundancy map `p : (Fin k → F) → (Fin (optimalFCCRedundancy f t) → F)`
such that `TauCeti.mkSystematicEncoder p` attains `optimalFCCRedundancy f t`. -/
theorem exists_redundancy_optimalFCCRedundancy {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    ∃ p : (Fin k → F) → (Fin (optimalFCCRedundancy f t) → F),
      IsFunctionCorrectingCode f t (mkSystematicEncoder p) := by
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  refine ⟨redundancyPart c, ?_⟩
  rwa [mkSystematicEncoder_redundancyPart hc.isSystematicEncoder]

/-- At error-correction radius `t = 0`, `TauCeti.optimalFCCRedundancy f 0 = 0` for every function
`f : (Fin k → F) → Y`. -/
theorem optimalFCCRedundancy_zero_right {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) :
    optimalFCCRedundancy f 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (optimalFCCRedundancy_le_of_mkSystematicEncoder
    (p := fun (_ : Fin k → F) ↦ (Fin.elim0 : Fin 0 → F)) ?_)
  intro u₁ u₂ hne
  have hpos : 0 < hammingDist u₁ u₂ := hammingDist_pos.mpr fun h ↦ hne (congrArg f h)
  omega

/-- The distance requirement matrix `D_f(t, u)` associated with a message family
`u : Fin M → (Fin k → F)`. -/
noncomputable def distReqMatrix {F Y : Type*} {k M : ℕ} [DecidableEq F]
    (f : (Fin k → F) → Y) (t : ℕ) (u : Fin M → (Fin k → F)) : Matrix (Fin M) (Fin M) ℕ := by
  classical
  exact Matrix.of fun i j ↦ if f (u i) ≠ f (u j) then 2 * t + 1 - hammingDist (u i) (u j) else 0

/-- Definitional expansion of `Coding.distReqMatrix`. -/
theorem distReqMatrix_def {F Y : Type*} {k M : ℕ} [DecidableEq F] [DecidableEq Y]
    (f : (Fin k → F) → Y) (t : ℕ) (u : Fin M → (Fin k → F)) :
    distReqMatrix f t u =
      Matrix.of fun i j ↦ if f (u i) ≠ f (u j) then 2 * t + 1 - hammingDist (u i) (u j) else 0 := by
  unfold distReqMatrix
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- Entrywise evaluation of `Coding.distReqMatrix`. -/
@[simp, grind =]
theorem distReqMatrix_apply {F Y : Type*} {k M : ℕ} [DecidableEq F] [DecidableEq Y]
    (f : (Fin k → F) → Y) (t : ℕ) (u : Fin M → (Fin k → F)) (i j : Fin M) :
    distReqMatrix f t u i j =
      if f (u i) ≠ f (u j) then 2 * t + 1 - hammingDist (u i) (u j) else 0 := by
  rw [distReqMatrix_def]
  rfl

/-- Entrywise evaluation of `Coding.distReqMatrix` when `f (u i) ≠ f (u j)`. -/
theorem distReqMatrix_apply_of_ne {F Y : Type*} {k M : ℕ} [DecidableEq F]
    {f : (Fin k → F) → Y} {t : ℕ} {u : Fin M → (Fin k → F)} {i j : Fin M}
    (h : f (u i) ≠ f (u j)) :
    distReqMatrix f t u i j = 2 * t + 1 - hammingDist (u i) (u j) := by
  classical
  simp [distReqMatrix_apply, h]

/-- Entrywise evaluation of `Coding.distReqMatrix` when `f (u i) = f (u j)`. -/
theorem distReqMatrix_apply_of_eq {F Y : Type*} {k M : ℕ} [DecidableEq F]
    {f : (Fin k → F) → Y} {t : ℕ} {u : Fin M → (Fin k → F)} {i j : Fin M}
    (h : f (u i) = f (u j)) :
    distReqMatrix f t u i j = 0 := by
  classical
  simp [distReqMatrix_apply, h]

/-- Every `Coding.distReqMatrix f t u` is a distance requirement matrix (zero diagonal and
symmetric). -/
theorem isDistReqMatrix_distReqMatrix {F Y : Type*} {k M : ℕ} [DecidableEq F]
    (f : (Fin k → F) → Y) (t : ℕ) (u : Fin M → (Fin k → F)) :
    IsDistReqMatrix (distReqMatrix f t u) := by
  classical
  rw [isDistReqMatrix_iff]
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_⟩
  by_cases hne : f (u i) = f (u j) <;> simp [hne, ne_comm, hammingDist_comm]

section BinaryIrregularEquiv

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma isFunctionCorrectingCode_iff_isIrregularDistCode_equiv {k M r : ℕ} {Y : Type*}
    {f : (Fin k → ZMod 2) → Y} {t : ℕ} (u : Fin M ≃ (Fin k → ZMod 2))
    {p : (Fin k → ZMod 2) → (Fin r → ZMod 2)} :
    IsFunctionCorrectingCode f t (mkSystematicEncoder p) ↔
      IsIrregularDistCode (distReqMatrix f t u) (fun i ↦ p (u i)) := by
  classical
  rw [isFunctionCorrectingCode_mkSystematicEncoder_iff_sub_le, isIrregularDistCode_iff]
  refine ⟨fun hp i j ↦ ?_, fun hq v₁ v₂ hne ↦ ?_⟩
  · by_cases hne : f (u i) ≠ f (u j)
    · simpa [hne] using hp (u i) (u j) hne
    · simp [hne]
  · simpa [hne] using hq (u.symm v₁) (u.symm v₂)

private lemma isIrregularDistCode_distReqMatrix_iff_isFunctionCorrectingCode {k M r : ℕ}
    {Y : Type*} {f : (Fin k → ZMod 2) → Y} {t : ℕ} (u : Fin M ≃ (Fin k → ZMod 2))
    {q : Fin M → (Fin r → ZMod 2)} :
    IsIrregularDistCode (distReqMatrix f t u) q ↔
      IsFunctionCorrectingCode f t (mkSystematicEncoder fun v ↦ q (u.symm v)) := by
  have heq : (fun i ↦ q (u.symm (u i))) = q := funext fun i ↦ by simp
  rw [isFunctionCorrectingCode_iff_isIrregularDistCode_equiv u, heq]

/-- For any enumeration `u : Fin (2 ^ k) ≃ (Fin k → ZMod 2)`, `TauCeti.optimalFCCRedundancy f t`
equals `Coding.minIrregularCodeLen (Coding.distReqMatrix f t u)`. -/
theorem optimalFCCRedundancy_eq_minIrregularCodeLen {k : ℕ} {Y : Type*}
    (f : (Fin k → ZMod 2) → Y) (t : ℕ) (u : Fin (2 ^ k) ≃ (Fin k → ZMod 2)) :
    optimalFCCRedundancy f t = minIrregularCodeLen (distReqMatrix f t u) := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := exists_isIrregularDistCode_minIrregularCodeLen
      (isDistReqMatrix_distReqMatrix f t u).diag
    exact optimalFCCRedundancy_le
      ((isIrregularDistCode_distReqMatrix_iff_isFunctionCorrectingCode u).mp hq)
  · obtain ⟨p, hp⟩ := exists_redundancy_optimalFCCRedundancy f t
    exact minIrregularCodeLen_le ((isFunctionCorrectingCode_iff_isIrregularDistCode_equiv u).mp hp)

/-- For any message family `u : Fin M → (Fin k → ZMod 2)`,
`Coding.minIrregularCodeLen (Coding.distReqMatrix f t u) ≤ TauCeti.optimalFCCRedundancy f t`. -/
theorem minIrregularCodeLen_distReqMatrix_le_optimalFCCRedundancy {k M : ℕ} {Y : Type*}
    (f : (Fin k → ZMod 2) → Y) (t : ℕ) (u : Fin M → (Fin k → ZMod 2)) :
    minIrregularCodeLen (distReqMatrix f t u) ≤ optimalFCCRedundancy f t := by
  classical
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  refine minIrregularCodeLen_le (p := fun i ↦ redundancyPart c (u i))
    (isIrregularDistCode_iff.mpr fun i j ↦ ?_)
  by_cases hne : f (u i) ≠ f (u j)
  · simpa [hne] using sub_le_hammingDist_redundancyPart_of_fcc hc hne
  · simp [hne]

end BinaryIrregularEquiv

end IrregularReduction

/-! ### Conflict graph formulation -/

section ConflictGraph

/-- The conflict graph `G_f(k, t, r)` on `(Fin k → F) × (Fin r → F)`: distinct vertices
`(u₁, p₁)` and `(u₂, p₂)` are adjacent iff `u₁ = u₂`, or `f u₁ ≠ f u₂` and
`hammingDist (Fin.append u₁ p₁) (Fin.append u₂ p₂) ≤ 2 * t`. -/
def fccConflictGraph {F Y : Type*} [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y)
    (t r : ℕ) : SimpleGraph ((Fin k → F) × (Fin r → F)) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨
    (f x.1 ≠ f y.1 ∧ hammingDist (Fin.append x.1 x.2) (Fin.append y.1 y.2) ≤ 2 * t))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun ⟨hne, hd⟩ ↦
    ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `Coding.fccConflictGraph`. -/
@[simp, grind =]
theorem fccConflictGraph_adj {F Y : Type*} [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y)
    (t r : ℕ) (x y : (Fin k → F) × (Fin r → F)) :
    (fccConflictGraph f t r).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨
        (f x.1 ≠ f y.1 ∧ hammingDist (Fin.append x.1 x.2) (Fin.append y.1 y.2) ≤ 2 * t)) :=
  Iff.rfl

/-- The graph-theoretic optimal redundancy `γ_f(k, t)` is the least `r` for which
`Coding.fccConflictGraph f t r` contains an independent set of size `Fintype.card F ^ k`. -/
noncomputable def graphOptimalRedundancy {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ S : Finset ((Fin k → F) × (Fin r → F)),
    (fccConflictGraph f t r).IsNIndepSet (Fintype.card F ^ k) S}

/-- Definitional expansion of `Coding.graphOptimalRedundancy`. -/
theorem graphOptimalRedundancy_def {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    graphOptimalRedundancy f t =
      sInf {r : ℕ | ∃ S : Finset ((Fin k → F) × (Fin r → F)),
        (fccConflictGraph f t r).IsNIndepSet (Fintype.card F ^ k) S} := by rfl

/-- `Coding.fccConflictGraph f t r` contains an independent set of size `Fintype.card F ^ k` if
and only if there exists an `(f, t)`-function-correcting code of redundancy `r`. -/
theorem exists_isNIndepSet_fccConflictGraph_iff {F Y : Type*} [Fintype F] [DecidableEq F]
    {k r : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    (∃ S : Finset ((Fin k → F) × (Fin r → F)),
        (fccConflictGraph f t r).IsNIndepSet (Fintype.card F ^ k) S) ↔
      ∃ c : (Fin k → F) → (Fin (k + r) → F), IsFunctionCorrectingCode f t c := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    have hind : (fccConflictGraph f t r).IsIndepSet (S : Set _) := hS.isIndepSet
    have hinj : Set.InjOn Prod.fst (S : Set ((Fin k → F) × (Fin r → F))) := by
      intro x hx y hy hfst
      by_contra hne
      exact hind hx hy hne ((fccConflictGraph_adj f t r x y).mpr ⟨hne, Or.inl hfst⟩)
    have himg_univ : S.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hS.card_eq]
      simp [Fintype.card_fin]
    have hex : ∀ u : Fin k → F, ∃ v : Fin r → F, (u, v) ∈ S := fun u ↦ by
      obtain ⟨x, hxS, hxu⟩ := Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ u)
      exact ⟨x.2, by simpa [← hxu] using hxS⟩
    let p : (Fin k → F) → (Fin r → F) := fun u ↦ Classical.choose (hex u)
    refine ⟨mkSystematicEncoder p, (isFunctionCorrectingCode_iff f t (mkSystematicEncoder p)).mpr
      ⟨isSystematicEncoder_mkSystematicEncoder p, fun u₁ u₂ hfu ↦ ?_⟩⟩
    have hne_pair : (u₁, p u₁) ≠ (u₂, p u₂) := fun h ↦ hfu (congrArg f (congrArg Prod.fst h))
    have hnadj := hind (Classical.choose_spec (hex u₁)) (Classical.choose_spec (hex u₂)) hne_pair
    change ¬ (fccConflictGraph f t r).Adj (u₁, p u₁) (u₂, p u₂) at hnadj
    rw [fccConflictGraph_adj] at hnadj
    push Not at hnadj
    have hnot_le := (hnadj hne_pair).2 hfu
    change 2 * t < hammingDist (Fin.append u₁ (p u₁)) (Fin.append u₂ (p u₂)) at hnot_le
    rw [← mkSystematicEncoder_def p u₁, ← mkSystematicEncoder_def p u₂] at hnot_le
    omega
  · rintro ⟨c, hc⟩
    let S : Finset ((Fin k → F) × (Fin r → F)) :=
      Finset.univ.image fun u : Fin k → F ↦ (u, redundancyPart c u)
    refine ⟨S, ⟨fun x hx y hy hne hadj ↦ ?_, ?_⟩⟩
    · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hy
      have hne_u : u₁ ≠ u₂ := fun h ↦ hne (by subst h; rfl)
      rw [fccConflictGraph_adj] at hadj
      rcases hadj.2 with heq | ⟨hfu, hle⟩
      · exact hne_u heq
      · change f u₁ ≠ f u₂ at hfu
        have hdist := hc.dist_ge hfu
        have hcomp₁ : mkSystematicEncoder (redundancyPart c) u₁ = c u₁ :=
          congrFun (mkSystematicEncoder_redundancyPart hc.isSystematicEncoder) u₁
        have hcomp₂ : mkSystematicEncoder (redundancyPart c) u₂ = c u₂ :=
          congrFun (mkSystematicEncoder_redundancyPart hc.isSystematicEncoder) u₂
        change hammingDist (Fin.append u₁ (redundancyPart c u₁))
            (Fin.append u₂ (redundancyPart c u₂)) ≤ 2 * t at hle
        rw [← mkSystematicEncoder_def (redundancyPart c) u₁,
          ← mkSystematicEncoder_def (redundancyPart c) u₂, hcomp₁, hcomp₂] at hle
        omega
    · have hinj : Function.Injective (fun u : Fin k → F ↦ (u, redundancyPart c u)) :=
        fun _ _ h ↦ congrArg Prod.fst h
      simp [S, Finset.card_image_of_injective _ hinj, Fintype.card_fin]

/-- Equivalence between graph-theoretic optimal redundancy and FCC optimal redundancy over any
finite field `F`: `Coding.graphOptimalRedundancy f t = TauCeti.optimalFCCRedundancy f t`. -/
theorem graphOptimalRedundancy_eq_optimalFCCRedundancy {F Y : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    graphOptimalRedundancy f t = optimalFCCRedundancy f t := by
  have hmem :
      optimalFCCRedundancy f t ∈
        {r : ℕ | ∃ S : Finset ((Fin k → F) × (Fin r → F)),
          (fccConflictGraph f t r).IsNIndepSet (Fintype.card F ^ k) S} := by
    obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
    exact (exists_isNIndepSet_fccConflictGraph_iff f t).mpr ⟨c, hc⟩
  apply le_antisymm
  · rw [graphOptimalRedundancy_def]
    exact Nat.sInf_le hmem
  · obtain ⟨S, hS⟩ := Nat.sInf_mem ⟨optimalFCCRedundancy f t, hmem⟩
    obtain ⟨c, hc⟩ := (exists_isNIndepSet_fccConflictGraph_iff f t).mp ⟨S, hS⟩
    exact (optimalFCCRedundancy_le hc).trans_eq (graphOptimalRedundancy_def f t).symm

end ConflictGraph

/-! ### Symbol-pair (`bSymbolDist 2`) bounds, FCSPCs, and quaternary pair Plotkin cap -/

section SymbolPair

/-- For `1 ≤ b`, Hamming distance is bounded above by $b$-symbol distance. -/
theorem hammingDist_le_bSymbolDist {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    hammingDist x y ≤ bSymbolDist b x y := by
  rw [bSymbolDist_def]
  have hcomp : ∀ u : Fin n → α, (fun i : Fin n ↦ bSymbolRead b n u i ⟨0, hb⟩) = u := by
    intro u
    ext i
    simp [bSymbolRead_apply]
  have hle := hammingDist_comp_le_hammingDist (fun (_ : Fin n) (v : Fin b → α) ↦ v ⟨0, hb⟩)
    (x := bSymbolRead b n x) (y := bSymbolRead b n y)
  change hammingDist (fun i ↦ bSymbolRead b n x i ⟨0, hb⟩)
      (fun i ↦ bSymbolRead b n y i ⟨0, hb⟩) ≤ _ at hle
  rwa [hcomp x, hcomp y] at hle

/-- If `x ≠ y` over an additive group and `x` agrees with `y` at some coordinate `i`, then
`hammingDist x y + 1 ≤ TauCeti.bSymbolDist 2 x y`. -/
theorem hammingDist_add_one_le_bSymbolDist_of_exists_eq {n : ℕ} {α : Type*} [AddGroup α]
    [DecidableEq α] {x y : Fin n → α} (hne : x ≠ y) (heq : ∃ i : Fin n, x i = y i) :
    hammingDist x y + 1 ≤ bSymbolDist 2 x y := by
  obtain ⟨i₀, hi₀⟩ := heq
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < hammingNorm (x - y) := hammingNorm_pos_iff.mpr hsub_ne
  have h0 : (x - y) i₀ = 0 := sub_eq_zero.mpr hi₀
  have hsub_lt : hammingNorm (x - y) < n := by
    have hss : (Finset.univ.filter fun i : Fin n ↦ (x - y) i ≠ 0) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hmem := Finset.mem_univ i₀
        rw [← heq, Finset.mem_filter] at hmem
        exact hmem.2 h0⟩
    simpa [hammingNorm, Fintype.card_fin] using Finset.card_lt_card hss
  have hn2 : 2 ≤ n := by omega
  have hle :=
    hammingNorm_add_sub_one_le_bSymbolWeight (by decide : 1 ≤ 2) hn2 hnorm_pos (by omega)
  rw [← TauCeti.hammingDist_eq_hammingNorm_sub, ← bSymbolDist_eq_bSymbolWeight_sub] at hle
  omega

/-- A `t`-function-correcting symbol-pair code (FCSPC) for `f : (Fin k → F) → Y` is a systematic
encoder `c : (Fin k → F) → (Fin (k + r) → F)` such that distinct `f`-values have `2`-symbol
distance at least `2 * t + 1`. -/
def IsFunctionCorrectingPairCode {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoder c ∧
    ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ bSymbolDist 2 (c u₁) (c u₂)

/-- Definitional expansion of `Coding.IsFunctionCorrectingPairCode`. -/
theorem isFunctionCorrectingPairCode_def {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) :
    IsFunctionCorrectingPairCode f t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ bSymbolDist 2 (c u₁) (c u₂) :=
  Iff.rfl

/-- Equivalence characterization of `Coding.IsFunctionCorrectingPairCode`. -/
@[simp, grind =]
theorem isFunctionCorrectingPairCode_iff {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) :
    IsFunctionCorrectingPairCode f t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ bSymbolDist 2 (c u₁) (c u₂) :=
  Iff.rfl

/-- Underlying systematic-encoder property of an `(f, t)`-FCSPC. -/
theorem IsFunctionCorrectingPairCode.isSystematicEncoder {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingPairCode f t c) : IsSystematicEncoder c :=
  hc.1

/-- Minimum symbol-pair codeword separation for messages with distinct function values. -/
theorem IsFunctionCorrectingPairCode.dist_ge {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingPairCode f t c) {u₁ u₂ : Fin k → F} (hfu : f u₁ ≠ f u₂) :
    2 * t + 1 ≤ bSymbolDist 2 (c u₁) (c u₂) :=
  hc.2 u₁ u₂ hfu

/-- Unambiguous function recovery in the symbol-pair channel within `bSymbolDist 2` radius `t`. -/
theorem IsFunctionCorrectingPairCode.eq_of_bSymbolDist_le {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingPairCode f t c) {y : Fin (k + r) → F} {u₁ u₂ : Fin k → F}
    (h₁ : bSymbolDist 2 y (c u₁) ≤ t) (h₂ : bSymbolDist 2 y (c u₂) ≤ t) :
    f u₁ = f u₂ := by
  by_contra hne
  have hdist := hc.dist_ge hne
  have htri : bSymbolDist 2 (c u₁) (c u₂) ≤ bSymbolDist 2 (c u₁) y + bSymbolDist 2 y (c u₂) :=
    bSymbolDist_triangle 2 (c u₁) y (c u₂)
  rw [bSymbolDist_comm 2 (c u₁) y] at htri
  omega

/-- Every `(f, t)`-function-correcting code is also a `(f, t)`-function-correcting symbol-pair code.
-/
theorem isFunctionCorrectingPairCode_of_fcc {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) : IsFunctionCorrectingPairCode f t c :=
  ⟨hc.isSystematicEncoder, fun u₁ u₂ hne ↦
    (hc.dist_ge hne).trans (hammingDist_le_bSymbolDist (by decide : 1 ≤ 2) (c u₁) (c u₂))⟩

/-- Every function `f : (Fin k → F) → Y` admits an `(f, t)`-FCSPC of finite redundancy. -/
theorem exists_isFunctionCorrectingPairCode {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    ∃ r : ℕ, ∃ c : (Fin k → F) → (Fin (k + r) → F), IsFunctionCorrectingPairCode f t c := by
  obtain ⟨r, c, hc⟩ := exists_isFunctionCorrectingCode f t
  exact ⟨r, c, isFunctionCorrectingPairCode_of_fcc hc⟩

/-- The optimal symbol-pair redundancy `r_p^f(k, t)` is the least redundancy length `r` admitting
a `t`-function-correcting symbol-pair code for `f`. -/
noncomputable def optimalPairRedundancy {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isFunctionCorrectingPairCode f t)

/-- Definitional expansion of `Coding.optimalPairRedundancy`. -/
theorem optimalPairRedundancy_def {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ)
    [DecidablePred fun r : ℕ ↦ ∃ c : (Fin k → F) → (Fin (k + r) → F),
      IsFunctionCorrectingPairCode f t c] :
    optimalPairRedundancy f t = Nat.find (exists_isFunctionCorrectingPairCode f t) := by
  dsimp only [optimalPairRedundancy]
  congr 1

/-- The optimal symbol-pair redundancy `Coding.optimalPairRedundancy f t` is attained by an
`(f, t)`-FCSPC. -/
theorem exists_isFunctionCorrectingPairCode_optimalPairRedundancy {F Y : Type*} [Field F]
    [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    ∃ c : (Fin k → F) → (Fin (k + optimalPairRedundancy f t) → F),
      IsFunctionCorrectingPairCode f t c := by
  classical
  exact Nat.find_spec (exists_isFunctionCorrectingPairCode f t)

/-- Any `(f, t)`-FCSPC of redundancy `r` gives `Coding.optimalPairRedundancy f t ≤ r`. -/
theorem optimalPairRedundancy_le {F Y : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingPairCode f t c) :
    optimalPairRedundancy f t ≤ r := by
  classical
  exact Nat.find_le ⟨c, hc⟩

/-- Any redundancy map `p : (Fin k → F) → (Fin r → F)` whose systematic encoder satisfies the
symbol-pair separation condition bounds `Coding.optimalPairRedundancy f t ≤ r`. -/
theorem optimalPairRedundancy_le_of_mkSystematicEncoder {F Y : Type*} [Field F] [DecidableEq F]
    {k r : ℕ} {f : (Fin k → F) → Y} {t : ℕ} {p : (Fin k → F) → (Fin r → F)}
    (hp : ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ →
      2 * t + 1 ≤ bSymbolDist 2 (mkSystematicEncoder p u₁) (mkSystematicEncoder p u₂)) :
    optimalPairRedundancy f t ≤ r :=
  optimalPairRedundancy_le ⟨isSystematicEncoder_mkSystematicEncoder p, hp⟩

/-- Lower-bound characterization for `Coding.optimalPairRedundancy f t`. -/
theorem le_optimalPairRedundancy_iff {F Y : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    r ≤ optimalPairRedundancy f t ↔
      ∀ (r' : ℕ) (c : (Fin k → F) → (Fin (k + r') → F)),
        IsFunctionCorrectingPairCode f t c → r ≤ r' := by
  refine ⟨fun hle _ _ hc ↦ hle.trans (optimalPairRedundancy_le hc), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingPairCode_optimalPairRedundancy f t
  exact h _ c hc

/-- Symbol-pair optimal redundancy never exceeds Hamming FCC optimal redundancy:
`Coding.optimalPairRedundancy f t ≤ TauCeti.optimalFCCRedundancy f t`. -/
theorem optimalPairRedundancy_le_optimalFCCRedundancy {F Y : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    optimalPairRedundancy f t ≤ optimalFCCRedundancy f t := by
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  exact optimalPairRedundancy_le (isFunctionCorrectingPairCode_of_fcc hc)

/-- At error-correction radius `t = 0`, `Coding.optimalPairRedundancy f 0 = 0`. -/
@[simp]
theorem optimalPairRedundancy_zero_right {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) :
    optimalPairRedundancy f 0 = 0 :=
  Nat.eq_zero_of_le_zero ((optimalPairRedundancy_le_optimalFCCRedundancy f 0).trans_eq
    (optimalFCCRedundancy_zero_right f))

/-- General `q`-ary Cauchy–Schwarz discrepancy bound for any finite-alphabet map `g : Fin m → β`:
`Fintype.card β * (∑ i, ∑ j, if g i ≠ g j then 1 else 0) ≤ (Fintype.card β - 1) * m ^ 2`. -/
theorem card_mul_sum_ne_le {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (g : Fin m → β) :
    Fintype.card β * (∑ i : Fin m, ∑ j : Fin m, if g i ≠ g j then 1 else 0) ≤
      (Fintype.card β - 1) * m ^ 2 := by
  let c : β → ℕ := fun a ↦ (Finset.univ.filter fun i : Fin m ↦ g i = a).card
  have hsum_c : ∑ a : β, c a = m := by
    simp_rw [c, Finset.card_filter]; rw [Finset.sum_comm]; simp
  have heq_sum : (∑ i : Fin m, ∑ j : Fin m, if g i = g j then (1 : ℕ) else 0) =
      ∑ a : β, c a ^ 2 := by
    have hterm (i j : Fin m) : (if g i = g j then (1 : ℕ) else 0) =
        ∑ a : β, (if g i = a then (1 : ℕ) else 0) * (if g j = a then 1 else 0) := by
      by_cases hij : g i = g j
      · simp [hij]
      · simp only [hij, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases hia : g i = a
        · subst hia; simp [Ne.symm hij]
        · simp [hia]
    simp_rw [hterm, c, Finset.card_filter, sq, Finset.sum_mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have htot : (∑ i : Fin m, ∑ j : Fin m, if g i ≠ g j then (1 : ℕ) else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if g i = g j then (1 : ℕ) else 0) = m ^ 2 := by
    simp_rw [← Finset.sum_add_distrib, show ∀ i j : Fin m,
      (if g i ≠ g j then 1 else 0) + (if g i = g j then 1 else 0) = 1 from fun i j ↦ by
        by_cases h : g i = g j <;> simp [h]]
    simp [sq]
  have hne_eq : (∑ i : Fin m, ∑ j : Fin m, if g i ≠ g j then (1 : ℕ) else 0) =
      m ^ 2 - ∑ a : β, c a ^ 2 := by rw [heq_sum] at htot; omega
  have hcs : m ^ 2 ≤ Fintype.card β * ∑ a : β, c a ^ 2 := by
    let fZ : β → ℤ := fun a ↦ (c a : ℤ)
    have hsumZ : ∑ a : β, fZ a = (m : ℤ) := by simp only [fZ, ← Nat.cast_sum, hsum_c]
    have hnonneg : (0 : ℤ) ≤ ∑ a : β, ∑ b : β, (fZ a - fZ b) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ a : β, ∑ b : β, (fZ a - fZ b) ^ 2 =
        2 * ((Fintype.card β : ℤ) * ∑ a : β, fZ a ^ 2 - (m : ℤ) ^ 2) := by
      have hsub : ∑ a : β, ∑ b : β, (fZ a - fZ b) ^ 2 =
          (∑ a : β, ∑ _b : β, fZ a ^ 2) + (∑ _a : β, ∑ b : β, fZ b ^ 2) -
            ∑ a : β, ∑ b : β, 2 * (fZ a * fZ b) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hmul : ∑ a : β, ∑ b : β, 2 * (fZ a * fZ b) = 2 * (m : ℤ) ^ 2 := by
        have h2 : ∑ a : β, ∑ b : β, 2 * (fZ a * fZ b) =
            2 * ∑ a : β, ∑ b : β, fZ a * fZ b := by simp_rw [← Finset.mul_sum]
        rw [h2, ← Finset.sum_mul_sum, hsumZ, sq]
      rw [hsub, hmul]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      ring
    exact Int.ofNat_le.mp (by
      push_cast; change (m : ℤ) ^ 2 ≤ (Fintype.card β : ℤ) * ∑ a : β, fZ a ^ 2; linarith)
  rw [hne_eq, Nat.mul_sub, Nat.sub_one_mul]; exact Nat.sub_le_sub_left hcs _

/-- **Quaternary cyclic symbol-pair Plotkin cap (division-free)**: for `1 ≤ r` and any family
`p : Fin m → (Fin r → ZMod 2)`, `4` times the ordered pairwise discrepancy sum over the two
boundary coordinates and `r - 1` interior pairs is at most `(3 * r + 1) * m ^ 2`. -/
theorem four_mul_sum_symbolPairBoundary_le {m r : ℕ} (hr : 1 ≤ r)
    (p : Fin m → (Fin r → ZMod 2)) :
    4 * ∑ i : Fin m, ∑ j : Fin m,
      ((if p i ⟨0, hr⟩ ≠ p j ⟨0, hr⟩ then 1 else 0) +
        (∑ h : Fin (r - 1),
          if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
              (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0) +
        (if p i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ p j ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
          then 1 else 0)) ≤ (3 * r + 1) * m ^ 2 := by
  have hfirst :
      2 * (∑ i : Fin m, ∑ j : Fin m, if p i ⟨0, hr⟩ ≠ p j ⟨0, hr⟩ then 1 else 0) ≤ m ^ 2 := by
    simpa [ZMod.card] using card_mul_sum_ne_le fun i ↦ p i ⟨0, hr⟩
  have hlast : 2 * (∑ i : Fin m, ∑ j : Fin m,
      if p i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ p j ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      then 1 else 0) ≤ m ^ 2 := by
    simpa [ZMod.card] using card_mul_sum_ne_le fun i ↦ p i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hmid : ∀ h : Fin (r - 1), 4 * (∑ i : Fin m, ∑ j : Fin m,
      if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
          (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0) ≤ 3 * m ^ 2 := fun h ↦ by
    simpa [Fintype.card_prod, ZMod.card] using
      card_mul_sum_ne_le fun i ↦ (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩)
  have hswap : (∑ i : Fin m, ∑ j : Fin m, ∑ h : Fin (r - 1),
      if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
          (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0) =
      ∑ h : Fin (r - 1), ∑ i : Fin m, ∑ j : Fin m,
        if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
            (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0 :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hmid_sum : 4 * (∑ h : Fin (r - 1), ∑ i : Fin m, ∑ j : Fin m,
      if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
          (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0) ≤
      (r - 1) * (3 * m ^ 2) := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun h _ ↦ hmid h).trans_eq (by simp)
  simp only [Finset.sum_add_distrib, Nat.mul_add, hswap]
  have hcomb : 4 * (∑ i : Fin m, ∑ j : Fin m, if p i ⟨0, hr⟩ ≠ p j ⟨0, hr⟩ then 1 else 0) +
      4 * (∑ h : Fin (r - 1), ∑ i : Fin m, ∑ j : Fin m,
        if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
            (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then 1 else 0) +
      4 * (∑ i : Fin m, ∑ j : Fin m,
        if p i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ p j ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
        then 1 else 0) ≤ 2 * m ^ 2 + (r - 1) * (3 * m ^ 2) + 2 * m ^ 2 :=
    Nat.add_le_add (Nat.add_le_add (by omega) hmid_sum) (by omega)
  exact hcomb.trans_eq (by zify [hr]; ring)

/-- **Quaternary cyclic symbol-pair Plotkin cap (real form)**: for `1 ≤ r`, any boundary bits
`b₀ b₁ : ZMod 2`, and `p : Fin m → (Fin r → ZMod 2)`, the ordered pairwise discrepancy sum
across `(b₀, p_i 0)`, `(p_i h, p_i (h + 1))`, and `(p_i (r - 1), b₁)` is at most
`((3 * r + 1) / 4) * m ^ 2`. -/
theorem sum_symbolPairBoundary_le_div_four {m r : ℕ} (hr : 1 ≤ r) (b₀ b₁ : ZMod 2)
    (p : Fin m → (Fin r → ZMod 2)) :
    (∑ i : Fin m, ∑ j : Fin m,
      ((if (b₀, p i ⟨0, hr⟩) ≠ (b₀, p j ⟨0, hr⟩) then (1 : ℝ) else 0) +
        (∑ h : Fin (r - 1),
          if (p i ⟨h.1, by omega⟩, p i ⟨h.1 + 1, by omega⟩) ≠
              (p j ⟨h.1, by omega⟩, p j ⟨h.1 + 1, by omega⟩) then (1 : ℝ) else 0) +
        (if (p i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, b₁) ≠
            (p j ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, b₁) then (1 : ℝ) else 0))) ≤
      ((3 * (r : ℝ) + 1) / 4) * (m : ℝ) ^ 2 := by
  have hnat := four_mul_sum_symbolPairBoundary_le hr p
  rw [mul_comm] at hnat
  simp only [ne_eq, Prod.mk.injEq, true_and, and_true] at hnat ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  exact_mod_cast hnat

end SymbolPair

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

private local instance instFactPrimeTwoW : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Positive constant-function witness**: every constant binary function has
`TauCeti.optimalFCCRedundancy = 0`. -/
theorem optimalFCCRedundancy_const {k : ℕ} {Y : Type*} (c : Y) (t : ℕ) :
    optimalFCCRedundancy (fun _ : Fin k → ZMod 2 ↦ c) t = 0 :=
  optimalFCCRedundancy_eq_zero_of_subsingleton_range
    (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl) t

/-- **Positive constant-function symbol-pair witness**: every constant binary function has
`Coding.optimalPairRedundancy = 0`. -/
theorem optimalPairRedundancy_const {k : ℕ} {Y : Type*} (c : Y) (t : ℕ) :
    optimalPairRedundancy (fun _ : Fin k → ZMod 2 ↦ c) t = 0 :=
  Nat.eq_zero_of_le_zero ((optimalPairRedundancy_le_optimalFCCRedundancy _ t).trans_eq
    (optimalFCCRedundancy_const c t))

/-- **Positive coordinate-projection witness (general `t`)**: on `Fin 2 → ZMod 2`, the coordinate
projection `u ↦ u 0` has exact `TauCeti.optimalFCCRedundancy` equal to `2 * t`. -/
theorem optimalFCCRedundancy_proj_fin_two (t : ℕ) :
    optimalFCCRedundancy (fun u : Fin 2 → ZMod 2 ↦ u 0) t = 2 * t := by
  apply le_antisymm
  · refine optimalFCCRedundancy_le_of_mkSystematicEncoder (p := fun u (_ : Fin (2 * t)) ↦ u 0) ?_
    intro u₁ u₂ hne
    have hu_pos : 1 ≤ hammingDist u₁ u₂ := hammingDist_pos.mpr fun h ↦ hne (congrFun h 0)
    have hp_eq : hammingDist (fun _ : Fin (2 * t) ↦ u₁ 0) (fun _ : Fin (2 * t) ↦ u₂ 0) = 2 * t := by
      rw [hammingDist, show (Finset.univ.filter fun _ : Fin (2 * t) ↦ u₁ 0 ≠ u₂ 0) = Finset.univ
        from Finset.filter_true_of_mem fun _ _ ↦ hne, Finset.card_univ, Fintype.card_fin]
    omega
  · have hrange : Set.range (fun u : Fin 2 → ZMod 2 ↦ u 0) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun a ↦ ⟨fun _ ↦ a, rfl⟩
    have hf : 2 ≤ (Set.range (fun u : Fin 2 → ZMod 2 ↦ u 0)).ncard := by
      rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    exact two_mul_le_optimalFCCRedundancy _ t hf

/-- **Negative witness**: no systematic encoder `c : (Fin 2 → ZMod 2) → (Fin (2 + r) → ZMod 2)` with
`r < 2 * t` can be a `t`-FCC for `u ↦ u 0`. -/
theorem not_isFunctionCorrectingCode_proj_fin_two_of_lt {r t : ℕ} (hr : r < 2 * t)
    (c : (Fin 2 → ZMod 2) → (Fin (2 + r) → ZMod 2)) :
    ¬ IsFunctionCorrectingCode (fun u : Fin 2 → ZMod 2 ↦ u 0) t c := by
  intro hc
  have hle := optimalFCCRedundancy_le hc
  rw [optimalFCCRedundancy_proj_fin_two t] at hle
  omega

/-- **Positive symbol-pair witness on `Fin 3`**: `x = ![1, 0, 0]` and `y = 0` agree at coordinate
`1` and satisfy `hammingDist x y = 1`, `bSymbolDist 2 x y = 2`, and
`hammingDist x y + 1 ≤ bSymbolDist 2 x y`. -/
theorem bSymbolDist_two_witness_fin_three :
    let x : Fin 3 → ZMod 2 := ![1, 0, 0]
    let y : Fin 3 → ZMod 2 := 0
    hammingDist x y = 1 ∧ bSymbolDist 2 x y = 2 ∧ hammingDist x y + 1 ≤ bSymbolDist 2 x y := by
  intro x y
  refine ⟨by decide, by decide,
    hammingDist_add_one_le_bSymbolDist_of_exists_eq (by decide) ⟨1, by decide⟩⟩

/-- **Positive FCSPC separation witness**: on `Fin 2 → ZMod 2` with `t = 1`, the coordinate
projection `u ↦ u 0` has `Coding.optimalPairRedundancy = 1` (strictly smaller than
`TauCeti.optimalFCCRedundancy = 2`). -/
theorem optimalPairRedundancy_proj_fin_two_one :
    optimalPairRedundancy (fun u : Fin 2 → ZMod 2 ↦ u 0) 1 = 1 := by
  apply le_antisymm
  · let p : (Fin 2 → ZMod 2) → (Fin 1 → ZMod 2) := fun u _ ↦ u 0
    refine optimalPairRedundancy_le_of_mkSystematicEncoder (p := p) ?_
    intro u₁ u₂ hne
    have h0 (u : Fin 2 → ZMod 2) : mkSystematicEncoder p u 0 = u 0 :=
      mkSystematicEncoder_castAdd p u 0
    have h2 (u : Fin 2 → ZMod 2) : mkSystematicEncoder p u 2 = u 0 := by
      simpa [p] using mkSystematicEncoder_natAdd p u 0
    have hread : ∀ i : Fin 3,
        bSymbolRead 2 3 (mkSystematicEncoder p u₁) i ≠
          bSymbolRead 2 3 (mkSystematicEncoder p u₂) i := by
      intro i
      fin_cases i
      · intro h
        have hc := congrFun h 0
        rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hc
        exact hne (by simpa [h0] using hc)
      · intro h
        have hc := congrFun h 1
        rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hc
        exact hne (by simpa [h2] using hc)
      · intro h
        have hc := congrFun h 0
        rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hc
        exact hne (by simpa [h2] using hc)
    rw [bSymbolDist_def, hammingDist,
      Finset.filter_true_of_mem fun i _ ↦ hread i, Finset.card_univ, Fintype.card_fin]
  · rw [le_optimalPairRedundancy_iff]
    intro r' c hc
    by_contra hr'
    have hr0 : r' = 0 := by omega
    subst hr0
    have hdist := hc.dist_ge (u₁ := ![0, 0]) (u₂ := ![1, 0]) (by decide)
    have hle : bSymbolDist 2 (c ![0, 0]) (c ![1, 0]) ≤ 2 + 0 :=
      bSymbolDist_le 2 (c ![0, 0]) (c ![1, 0])
    omega

end Witnesses

end Coding
