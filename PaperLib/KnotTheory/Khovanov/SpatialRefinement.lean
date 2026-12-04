module

public import PaperLib.KnotTheory.Khovanov.BoxRealization
public import PaperLib.KnotTheory.Khovanov.BurnsideSpanPentagon

import PaperLib.KnotTheory.Khovanov.BoxMap
import Mathlib.Data.Fintype.Order

/-!
# Existence of Homotopy-Coherent Spatial Refinements and General Non-Degeneracy

This module proves the Lawson–Lipshitz–Sarkar spatial refinement existence theorem
(Lawson–Lipshitz–Sarkar 2020, Prop. 5.22) unconditionally under standard Lean axioms: every
`3`-cube coherent Burnside cube functor `F : BurnsideCubeFunctor n` admits a `k`-dimensional
homotopy-coherent spatial refinement `SpatialRefinement F k` for every `k ≥ max 1 n`.

As immediate consequences, `boxRealizationSpectrum F shift` is realized by a genuine Vogt homotopy
colimit spectrum `hocolimSpectrum R shift` for every `3`-cube coherent `F` of arbitrary cube
dimension `n`, and every top-vertex cell at `Finset.univ` maps to a distinct non-basepoint point in
every level `m ≥ shift + (n + 2)`.

## Main results

- `PaperLib.KhovanovHomotopy.nonempty_spatialRefinement`: existence of `SpatialRefinement F k` for
  every `3`-cube coherent `F : BurnsideCubeFunctor n` and every `k ≥ max 1 n`.
- `PaperLib.KhovanovHomotopy.boxRealizationSpectrum_eq_hocolimSpectrum`: for every `3`-cube
  coherent `F`, `boxRealizationSpectrum F shift` equals `hocolimSpectrum R shift` for an
  `(n + 2)`-dimensional spatial refinement `R`.
- `PaperLib.KhovanovHomotopy.hocolimSpace_topCell_ne_basepoint`,
  `PaperLib.KhovanovHomotopy.hocolimSpace_topCell_ne_of_ne`: universal non-collapse and separation
  of top-vertex cells in `hocolimSpace R` for arbitrary cube dimension `n`.
- `PaperLib.KhovanovHomotopy.boxRealizationSpectrum_topCell_nondegenerate`,
  `PaperLib.KhovanovHomotopy.boxRealizationSpectrum_topCell_nontrivial_of_two`: unconditional
  non-degeneracy of `boxRealizationSpectrum F shift` for every `3`-cube coherent `F` of arbitrary
  dimension `n`.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset
open scoped NNReal Topology unitInterval

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Coercion `LittleBox k → SubBox k` and Real Cube Coordinate Maps -/

private def subBoxOfLittleBox {k : ℕ} (B : LittleBox k) : SubBox k where
  lo := B.lo
  hi := B.hi
  lo_nonneg r := (B.lo_pos r).le
  lo_lt_hi := B.lo_lt_hi
  hi_le_one r := (B.hi_lt_one r).le

private lemma subBoxOfLittleBox_compose {k : ℕ} (B₁ B₂ : LittleBox k) :
    subBoxOfLittleBox (B₁.compose B₂) = (subBoxOfLittleBox B₁).comp (subBoxOfLittleBox B₂) := by
  ext r <;> simp [subBoxOfLittleBox]

private lemma subBoxOfLittleBox_disjoint {k : ℕ} {B₁ B₂ : LittleBox k} (h : B₁.Disjoint B₂) :
    (subBoxOfLittleBox B₁).Disjoint (subBoxOfLittleBox B₂) := by
  obtain ⟨r, hlt | hlt⟩ := (LittleBox.disjoint_iff B₁ B₂).mp h
  · exact (SubBox.disjoint_iff _ _).mpr ⟨r, Or.inl hlt.le⟩
  · exact (SubBox.disjoint_iff _ _).mpr ⟨r, Or.inr hlt.le⟩

private def cubeVal {m : ℕ} (t : Fin m → unitInterval) : Fin m → ℝ := fun j ↦ (t j : ℝ)

private lemma cubeVal_mem {m : ℕ} (t : Fin m → unitInterval) : cubeVal t ∈ unitCubeSet m :=
  mem_unitCubeSet_iff.mpr fun j ↦ ⟨(t j).2.1, (t j).2.2⟩

private lemma continuous_cubeVal (m : ℕ) : Continuous (cubeVal (m := m)) :=
  continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)

private def omitCoordReal {m : ℕ} (i : Fin m) (t : Fin m → ℝ) : Fin (m - 1) → ℝ :=
  fun j ↦ if j.1 < i.1 then t ⟨j.1, by have := j.2; have := i.2; omega⟩
    else t ⟨j.1 + 1, by have := j.2; have := i.2; omega⟩

private def prefixCoordReal {m : ℕ} (i : Fin m) (t : Fin m → ℝ) : Fin i.1 → ℝ :=
  fun j ↦ t ⟨j.1, lt_trans j.2 i.2⟩

private def suffixCoordReal {m : ℕ} (i : Fin m) (t : Fin m → ℝ) : Fin (m - 1 - i.1) → ℝ :=
  fun j ↦ t ⟨i.1 + 1 + j.1, by have := j.2; have := i.2; omega⟩

private lemma omitCoordReal_mem {m : ℕ} (i : Fin m) {t : Fin m → ℝ} (ht : t ∈ unitCubeSet m) :
    omitCoordReal i t ∈ unitCubeSet (m - 1) :=
  mem_unitCubeSet_iff.mpr fun j ↦ by
    dsimp [omitCoordReal]; split_ifs <;> exact mem_unitCubeSet_iff.mp ht _

private lemma prefixCoordReal_mem {m : ℕ} (i : Fin m) {t : Fin m → ℝ} (ht : t ∈ unitCubeSet m) :
    prefixCoordReal i t ∈ unitCubeSet i.1 :=
  mem_unitCubeSet_iff.mpr fun _ ↦ mem_unitCubeSet_iff.mp ht _

private lemma suffixCoordReal_mem {m : ℕ} (i : Fin m) {t : Fin m → ℝ} (ht : t ∈ unitCubeSet m) :
    suffixCoordReal i t ∈ unitCubeSet (m - 1 - i.1) :=
  mem_unitCubeSet_iff.mpr fun _ ↦ mem_unitCubeSet_iff.mp ht _

private lemma lipschitzWith_omitCoordReal {m : ℕ} (i : Fin m) :
    LipschitzWith 1 (omitCoordReal i) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ by
      dsimp [omitCoordReal]; split_ifs <;> exact dist_le_pi_dist t s _

private lemma lipschitzWith_prefixCoordReal {m : ℕ} (i : Fin m) :
    LipschitzWith 1 (prefixCoordReal i) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ dist_le_pi_dist t s _

private lemma lipschitzWith_suffixCoordReal {m : ℕ} (i : Fin m) :
    LipschitzWith 1 (suffixCoordReal i) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ dist_le_pi_dist t s _

private lemma lipschitzWith_finCast {a b : ℕ} (h : a = b) :
    LipschitzWith 1 (fun t : Fin a → ℝ ↦ fun j : Fin b ↦ t (Fin.cast h.symm j)) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦ dist_le_pi_dist t s _

private lemma cubeVal_omitCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) :
    cubeVal (omitCoord i t) = omitCoordReal i (cubeVal t) := by
  ext j
  change Subtype.val (if j.1 < i.1 then t ⟨j.1, by have := j.2; have := i.2; omega⟩
    else t ⟨j.1 + 1, by have := j.2; have := i.2; omega⟩) = _
  dsimp only [omitCoordReal, cubeVal]
  split_ifs <;> rfl

private lemma cubeVal_prefixCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) :
    cubeVal (prefixCoord i t) = prefixCoordReal i (cubeVal t) := by
  ext j; rfl

private lemma cubeVal_suffixCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) :
    cubeVal (suffixCoord i t) = suffixCoordReal i (cubeVal t) := by
  ext j; rfl

private lemma sc_omit_len {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.omit i).len = c.len - 1 := rfl

private lemma sc_omit_vert {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1))
    (k : ℕ) (hk : k < (c.omit i).len + 1) :
    (c.omit i).vert ⟨k, hk⟩ = c.vert
      (if k ≤ i.1 then ⟨k, by have := i.2; rw [sc_omit_len] at hk; omega⟩
       else ⟨k + 1, by have := i.2; rw [sc_omit_len] at hk; omega⟩) := rfl

private lemma sc_pre_len {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.splitPrefix i).len = i.1 + 1 := rfl

private lemma sc_pre_vert {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1))
    (k : ℕ) (hk : k < (c.splitPrefix i).len + 1) :
    (c.splitPrefix i).vert ⟨k, hk⟩ =
      c.vert ⟨k, by have := i.2; rw [sc_pre_len] at hk; omega⟩ := rfl

private lemma sc_suf_len {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.splitSuffix i).len = c.len - (i.1 + 1) := rfl

private lemma sc_suf_vert {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1))
    (k : ℕ) (hk : k < (c.splitSuffix i).len + 1) :
    (c.splitSuffix i).vert ⟨k, hk⟩ =
      c.vert ⟨i.1 + 1 + k, by have := i.2; rw [sc_suf_len] at hk; omega⟩ := rfl

private lemma cc_vertex_head {n : ℕ} (S : Finset (Fin n)) :
    (ConeChain.vertex S).head = S := rfl

private lemma cc_vertex_arrowLen {n : ℕ} (S : Finset (Fin n)) :
    (ConeChain.vertex S).arrowLen = 0 := rfl

/-! ### 2. `StrictChain` Face-Intersection Identities and Span Pentagon Unpacking -/

private lemma strictChain_len_le {n : ℕ} (c : StrictChain n) : c.len ≤ n := by
  have hcard : ∀ j : Fin (c.len + 1), j.1 + #(c.vert j) ≤ #(c.vert 0) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have hj0 : j < c.len + 1 := Nat.lt_of_succ_lt hj
      have hlt : #(c.vert ⟨j + 1, hj⟩) < #(c.vert ⟨j, hj0⟩) :=
        Finset.card_lt_card (c.strictAnti (show (⟨j, hj0⟩ : Fin (c.len + 1)) < ⟨j + 1, hj⟩ from
          Nat.lt_succ_self j))
      have hih := ih hj0
      dsimp only at hih ⊢
      omega
  have hlast := hcard (Fin.last c.len)
  have hle0 : #(c.vert 0) ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (c.vert 0)
  dsimp [Fin.last] at hlast
  omega

private def castApex {n : ℕ} {F : BurnsideCubeFunctor n} {S₁ S₂ T₁ T₂ : Finset (Fin n)}
    (hS : S₁ = S₂) (hT : T₁ = T₂) {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂}
    (a : (F.spanOfStrict h₁).apex) : (F.spanOfStrict h₂).apex := by
  subst hS; subst hT; exact a

private lemma castApex_rfl {n : ℕ} {F : BurnsideCubeFunctor n} {S T : Finset (Fin n)}
    {h : S ⊂ T} (a : (F.spanOfStrict h).apex) : castApex rfl rfl a = a := rfl

private lemma castApex_trans {n : ℕ} {F : BurnsideCubeFunctor n}
    {S₁ S₂ S₃ T₁ T₂ T₃ : Finset (Fin n)} (hS₁ : S₁ = S₂) (hS₂ : S₂ = S₃)
    (hT₁ : T₁ = T₂) (hT₂ : T₂ = T₃) {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} {h₃ : S₃ ⊂ T₃}
    (a : (F.spanOfStrict h₁).apex) :
    castApex hS₂ hT₂ (h₁ := h₂) (h₂ := h₃) (castApex hS₁ hT₁ (h₁ := h₁) (h₂ := h₂) a) =
      castApex (hS₁.trans hS₂) (hT₁.trans hT₂) a := by
  subst hS₁ hS₂ hT₁ hT₂; rfl

private lemma castApex_injective {n : ℕ} {F : BurnsideCubeFunctor n}
    {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} :
    Function.Injective (castApex (F := F) hS hT (h₁ := h₁) (h₂ := h₂)) := by
  subst hS hT; exact Function.injective_id

private lemma castApex_src_eq_iff {n : ℕ} {F : BurnsideCubeFunctor n}
    {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} (a₁ a₂ : (F.spanOfStrict h₁).apex) :
    (F.spanOfStrict h₂).src (castApex hS hT a₁) = (F.spanOfStrict h₂).src (castApex hS hT a₂) ↔
      (F.spanOfStrict h₁).src a₁ = (F.spanOfStrict h₁).src a₂ := by
  subst hS hT; rfl

private lemma strictChain_ext {n : ℕ} {c₁ c₂ : StrictChain n} (hlen : c₁.len = c₂.len)
    (hvert : ∀ (j : ℕ) (h1 : j < c₁.len + 1) (h2 : j < c₂.len + 1),
      c₁.vert ⟨j, h1⟩ = c₂.vert ⟨j, h2⟩) : c₁ = c₂ := by
  cases c₁ with | mk l₁ hp₁ v₁ sa₁ =>
  cases c₂ with | mk l₂ hp₂ v₂ sa₂ =>
  dsimp only at hlen hvert
  subst hlen
  congr 1
  funext j
  exact hvert j.1 j.2 j.2

private lemma strictChain_omit_omit {n : ℕ} (c : StrictChain n) {i j : Fin (c.len - 1)}
    (hij : i.1 < j.1) :
    (c.omit i).omit ⟨j.1 - 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
      (c.omit j).omit ⟨i.1, by rw [sc_omit_len]; have := j.2; omega⟩ := by
  refine strictChain_ext (by change (c.len - 1) - 1 = (c.len - 1) - 1; rfl) fun k hk₁ hk₂ ↦ ?_
  rw [sc_omit_vert, sc_omit_vert]; dsimp only
  split_ifs <;> rw [sc_omit_vert, sc_omit_vert] <;>
    (congr 1; apply Fin.ext; simp only [apply_ite Fin.val]; split_ifs <;> simp only at * <;> omega)

private lemma omitCoordReal_omitCoordReal {m : ℕ} {i j : Fin m} (hij : i.1 < j.1)
    (t : Fin m → ℝ) :
    omitCoordReal ⟨j.1 - 1, by have := j.2; omega⟩ (omitCoordReal i t) =
      omitCoordReal ⟨i.1, by have := j.2; omega⟩ (omitCoordReal j t) := by
  ext k
  dsimp [omitCoordReal]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega

private lemma strictChain_omit_splitPrefix_of_lt {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.omit j).splitPrefix ⟨i.1, by rw [sc_omit_len]; have := j.2; omega⟩ =
      c.splitPrefix i := by
  refine strictChain_ext rfl fun k hk₁ hk₂ ↦ ?_
  rw [sc_pre_vert, sc_omit_vert, sc_pre_vert]
  have hle : k ≤ j.1 := by change k < i.1 + 1 + 1 at hk₁; omega
  simp only [hle, ↓reduceIte]

private lemma prefixCoordReal_omitCoordReal_of_lt {m : ℕ} {i j : Fin m} (hij : i.1 < j.1)
    (t : Fin m → ℝ) :
    prefixCoordReal ⟨i.1, by have := j.2; omega⟩ (omitCoordReal j t) = prefixCoordReal i t := by
  ext k
  dsimp [prefixCoordReal, omitCoordReal]
  have hlt : k.1 < j.1 := lt_trans k.2 hij
  simp only [hlt, ↓reduceIte]

private lemma strictChain_omit_splitSuffix_of_lt {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.omit j).splitSuffix ⟨i.1, by rw [sc_omit_len]; have := j.2; omega⟩ =
      (c.splitSuffix i).omit
        ⟨j.1 - 1 - i.1, by rw [sc_suf_len]; have := j.2; omega⟩ := by
  refine strictChain_ext (by
    change (c.len - 1) - (i.1 + 1) = (c.len - (i.1 + 1)) - 1; have := j.2; omega)
    fun k hk₁ hk₂ ↦ ?_
  rw [sc_suf_vert, sc_omit_vert, sc_omit_vert]; dsimp only
  split_ifs <;> rw [sc_suf_vert] <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega

private lemma strictChain_omit_splitPrefix_of_gt {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.omit i).splitPrefix ⟨j.1 - 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
      (c.splitPrefix j).omit ⟨i.1, by rw [sc_pre_len]; omega⟩ := by
  refine strictChain_ext (by change j.1 - 1 + 1 = (j.1 + 1) - 1; omega)
    fun k hk₁ hk₂ ↦ ?_
  rw [sc_pre_vert, sc_omit_vert, sc_omit_vert]; dsimp only
  split_ifs <;> rw [sc_pre_vert]

private lemma strictChain_omit_splitSuffix_of_gt {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.omit i).splitSuffix ⟨j.1 - 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
      c.splitSuffix j := by
  refine strictChain_ext (by
    change (c.len - 1) - (j.1 - 1 + 1) = c.len - (j.1 + 1); have := j.2; omega)
    fun k hk₁ hk₂ ↦ ?_
  rw [sc_suf_vert, sc_omit_vert, sc_suf_vert]; dsimp only
  have hnot : ¬ (j.1 - 1 + 1 + k ≤ i.1) := by omega
  simp only [hnot, ↓reduceIte]
  congr 1; apply Fin.ext; dsimp; omega

private lemma strictChain_splitSuffix_splitPrefix {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.splitSuffix i).splitPrefix
        ⟨j.1 - 1 - i.1, by rw [sc_suf_len]; have := j.2; omega⟩ =
      (c.splitPrefix j).splitSuffix ⟨i.1, by rw [sc_pre_len]; omega⟩ := by
  refine strictChain_ext (by change (j.1 - 1 - i.1) + 1 = (j.1 + 1) - (i.1 + 1); omega)
    fun k hk₁ hk₂ ↦ ?_
  rw [sc_pre_vert, sc_suf_vert, sc_suf_vert, sc_pre_vert]

private lemma strictChain_splitSuffix_splitSuffix {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.splitSuffix i).splitSuffix
        ⟨j.1 - 1 - i.1, by rw [sc_suf_len]; have := j.2; omega⟩ =
      c.splitSuffix j := by
  refine strictChain_ext (by
    change (c.len - (i.1 + 1)) - (j.1 - 1 - i.1 + 1) = c.len - (j.1 + 1); have := j.2; omega)
    fun k hk₁ hk₂ ↦ ?_
  rw [sc_suf_vert, sc_suf_vert, sc_suf_vert]
  congr 1; apply Fin.ext; dsimp; omega

private lemma strictChain_splitPrefix_splitPrefix {n : ℕ} (c : StrictChain n)
    {i j : Fin (c.len - 1)} (hij : i.1 < j.1) :
    (c.splitPrefix j).splitPrefix ⟨i.1, by rw [sc_pre_len]; omega⟩ =
      c.splitPrefix i := by
  refine strictChain_ext rfl fun k hk₁ hk₂ ↦ ?_
  rw [sc_pre_vert, sc_pre_vert, sc_pre_vert]

/-- Unpacking a span apex element across a `3`-step strict chain `S ⊂ L ⊂ M ⊂ T` via
`F.compSpanIso.inv` is associative under `F.IsThreeCubeCoherent`. -/
private lemma compSpanIso_inv_assoc_apex {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent) {S L M T : Finset (Fin n)}
    (hSL : S ⊂ L) (hLM : L ⊂ M) (hMT : M ⊂ T)
    (a : (F.spanOfStrict (hSL.trans (hLM.trans hMT))).apex) :
    let p₁_₂₃ := ((F.compSpanIso (hSL.trans hLM) hMT).inv.map a).1
    let p₂_₃ := ((F.compSpanIso hSL hLM).inv.map p₁_₂₃.2).1
    let q₁₂_₃ := ((F.compSpanIso hSL (hLM.trans hMT)).inv.map a).1
    let q₁_₂ := ((F.compSpanIso hLM hMT).inv.map q₁₂_₃.1).1
    p₁_₂₃.1 = q₁_₂.1 ∧ p₂_₃.1 = q₁_₂.2 ∧ p₂_₃.2 = q₁₂_₃.2 := by
  have hassoc := F.compSpanIso_assoc hF hSL hLM hMT
  let I₁ : (F.spanOfStrict hMT ≫ F.spanOfStrict hLM) ≫ F.spanOfStrict hSL ≅
      F.spanOfStrict (hSL.trans (hLM.trans hMT)) :=
    α_ (F.spanOfStrict hMT) (F.spanOfStrict hLM) (F.spanOfStrict hSL) ≪≫
      whiskerLeftIso (F.spanOfStrict hMT) (F.compSpanIso hSL hLM) ≪≫
      F.compSpanIso (hSL.trans hLM) hMT
  let I₂ : (F.spanOfStrict hMT ≫ F.spanOfStrict hLM) ≫ F.spanOfStrict hSL ≅
      F.spanOfStrict (hSL.trans (hLM.trans hMT)) :=
    whiskerRightIso (F.compSpanIso hLM hMT) (F.spanOfStrict hSL) ≪≫
      F.compSpanIso hSL (hLM.trans hMT)
  have hI : I₁ = I₂ := Iso.ext hassoc
  have hinv : I₁.inv.map a = I₂.inv.map a := congrFun (congrArg (fun J ↦ J.inv.map) hI) a
  have h1 : (I₁.inv.map a).1.1.1.1 = (I₂.inv.map a).1.1.1.1 := congrArg (fun x ↦ x.1.1.1.1) hinv
  have h2 : (I₁.inv.map a).1.1.1.2 = (I₂.inv.map a).1.1.1.2 := congrArg (fun x ↦ x.1.1.1.2) hinv
  have h3 : (I₁.inv.map a).1.2 = (I₂.inv.map a).1.2 := congrArg (fun x ↦ x.1.2) hinv
  exact ⟨h1, h2, h3⟩

/-! ### 3. Inductive Construction of Lipschitz `LittleBox`-Valued Spatial Refinements -/

/-- Convenience abbreviation for the strict inclusion `c.vert (i + 1) ⊂ c.head`. -/
private lemma strictChain_prefix_ssubset {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    c.vert ⟨i.1 + 1, by have := i.2; omega⟩ ⊂ c.head :=
  c.strictAnti (show (0 : Fin (c.len + 1)) < ⟨i.1 + 1, by have := i.2; omega⟩ from Nat.succ_pos i.1)

/-- Convenience abbreviation for the strict inclusion `c.last ⊂ c.vert (i + 1)`. -/
private lemma strictChain_suffix_ssubset {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    c.last ⊂ c.vert ⟨i.1 + 1, by have := i.2; omega⟩ :=
  c.strictAnti (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (c.len + 1)) < Fin.last c.len from by
    simp [Fin.lt_def, Fin.last]; have := i.2; omega)

private lemma strictChain_splitSuffix_last {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.splitSuffix i).last = c.last := by
  change (c.splitSuffix i).vert ⟨(c.splitSuffix i).len, Nat.lt_succ_self _⟩ = _
  rw [sc_suf_vert]; simp only [sc_suf_len]
  congr 1; apply Fin.ext; dsimp [Fin.last]; have := i.2; omega

private lemma strictChain_splitSuffix_len_sub {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.splitSuffix i).len - 1 = c.len - 1 - 1 - i.1 := by
  rw [sc_suf_len]; have := i.2; omega

/-- Lipschitz `LittleBox k`-valued partial spatial refinement defined on all strict chains of
length `≤ L`. -/
private structure PartialLipRefinement {n : ℕ} (F : BurnsideCubeFunctor n) (k L : ℕ) : Type where
  fam (c : StrictChain n) (_ : c.len ≤ L) :
    (Fin (c.len - 1) → ℝ) → (F.spanOfStrict c.last_ssubset_head).apex → LittleBox k
  disj (c : StrictChain n) (hc : c.len ≤ L) (t : Fin (c.len - 1) → ℝ)
      (ht : t ∈ unitCubeSet (c.len - 1)) (a₁ a₂ : (F.spanOfStrict c.last_ssubset_head).apex) :
      a₁ ≠ a₂ → (F.spanOfStrict c.last_ssubset_head).src a₁ =
        (F.spanOfStrict c.last_ssubset_head).src a₂ →
        (fam c hc t a₁).Disjoint (fam c hc t a₂)
  lip (c : StrictChain n) (hc : c.len ≤ L) :
      ∃ M : ℝ≥0, ∀ a,
        LipschitzOnWith M (fun t ↦ (fam c hc t a).lo) (unitCubeSet (c.len - 1)) ∧
        LipschitzOnWith M (fun t ↦ (fam c hc t a).hi) (unitCubeSet (c.len - 1))
  eq_one (c : StrictChain n) (hc : c.len ≤ L) (i : Fin (c.len - 1))
      (t : Fin (c.len - 1) → ℝ) (ht : t ∈ unitCubeSet (c.len - 1)) (hti : t i = 1)
      (a : (F.spanOfStrict c.last_ssubset_head).apex) :
      fam c hc t a = fam (c.omit i) (by rw [sc_omit_len]; omega)
        (omitCoordReal i t) (castApex (c.omit_last i).symm (c.omit_head i).symm a)
  eq_zero (c : StrictChain n) (hc : c.len ≤ L) (i : Fin (c.len - 1))
      (t : Fin (c.len - 1) → ℝ) (ht : t ∈ unitCubeSet (c.len - 1)) (hti : t i = 0)
      (a : (F.spanOfStrict c.last_ssubset_head).apex) :
      let pq := ((F.compSpanIso (strictChain_suffix_ssubset c i)
        (strictChain_prefix_ssubset c i)).inv.map a).1
      fam c hc t a =
        (fam (c.splitPrefix i) (by rw [sc_pre_len]; have := i.2; omega)
          (prefixCoordReal i t) pq.1).compose
        (fam (c.splitSuffix i) (by rw [sc_suf_len]; have := i.2; omega)
          (fun j ↦ suffixCoordReal i t (Fin.cast (strictChain_splitSuffix_len_sub c i) j))
          (castApex (strictChain_splitSuffix_last c i).symm rfl pq.2))

private lemma partialLipRefinement_fam_congr {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (P : PartialLipRefinement F k L) {c₁ c₂ : StrictChain n} (hc : c₁ = c₂)
    (h1 : c₁.len ≤ L) (h2 : c₂.len ≤ L)
    (t₁ : Fin (c₁.len - 1) → ℝ) (t₂ : Fin (c₂.len - 1) → ℝ)
    (ht : ∀ (j : ℕ) (hj1 : j < c₁.len - 1) (hj2 : j < c₂.len - 1),
      t₁ ⟨j, hj1⟩ = t₂ ⟨j, hj2⟩)
    (a₁ : (F.spanOfStrict c₁.last_ssubset_head).apex) :
    P.fam c₁ h1 t₁ a₁ = P.fam c₂ h2 t₂
      (castApex (congrArg StrictChain.last hc) (congrArg StrictChain.head hc) a₁) := by
  subst hc
  have ht_eq : t₁ = t₂ := funext fun j ↦ ht j.1 j.2 j.2
  subst ht_eq
  rfl

private def partialLipRefinement_base {n k : ℕ} (hk : 1 ≤ k) (F : BurnsideCubeFunctor n) :
    PartialLipRefinement F k 1 where
  fam _ _ _ := baseBoxFamily hk
  disj _ _ _ _ _ _ hne _ := baseBoxFamily_disjoint hk hne
  lip _ _ := ⟨0, fun a ↦ ⟨(LipschitzWith.const _).lipschitzOnWith,
    (LipschitzWith.const _).lipschitzOnWith⟩⟩
  eq_one c hc i := by have := i.2; omega
  eq_zero c hc i := by have := i.2; omega

/-- Boundary face value at face `(i, b)` (`b = true` for `t i = 1`, `b = false` for `t i = 0`)
on a strict chain `c` of length `L + 1` given a `PartialLipRefinement F k L`. -/
private def faceBoxVal {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (P : PartialLipRefinement F k L) (c : StrictChain n) (hclen : c.len = L + 1)
    (i : Fin (c.len - 1)) (b : Bool) (t : Fin (c.len - 1) → ℝ)
    (a : (F.spanOfStrict c.last_ssubset_head).apex) : LittleBox k :=
  if b then
    P.fam (c.omit i) (by rw [sc_omit_len]; omega)
      (omitCoordReal i t) (castApex (c.omit_last i).symm (c.omit_head i).symm a)
  else
    let pq := ((F.compSpanIso (strictChain_suffix_ssubset c i)
      (strictChain_prefix_ssubset c i)).inv.map a).1
    (P.fam (c.splitPrefix i) (by rw [sc_pre_len]; have := i.2; omega)
      (prefixCoordReal i t) pq.1).compose
    (P.fam (c.splitSuffix i) (by rw [sc_suf_len]; have := i.2; omega)
      (fun j ↦ suffixCoordReal i t (Fin.cast (strictChain_splitSuffix_len_sub c i) j))
      (castApex (strictChain_splitSuffix_last c i).symm rfl pq.2))

private lemma faceBoxVal_agree_lt {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (hF : F.IsThreeCubeCoherent) (P : PartialLipRefinement F k L) (c : StrictChain n)
    (hclen : c.len = L + 1) {i j : Fin (c.len - 1)} (hij : i.1 < j.1)
    {b₁ b₂ : Bool} {t : Fin (c.len - 1) → ℝ} (ht : t ∈ unitCubeSet (c.len - 1))
    (hb₁ : t i = if b₁ then 1 else 0) (hb₂ : t j = if b₂ then 1 else 0)
    (a : (F.spanOfStrict c.last_ssubset_head).apex) :
    faceBoxVal P c hclen i b₁ t a = faceBoxVal P c hclen j b₂ t a := by
  cases b₁ <;> cases b₂
  · -- Case (0, 0): t i = 0 and t j = 0 (uses BurnsideCubeFunctor.compSpanIso_assoc + compose_assoc)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
    dsimp only [faceBoxVal]; simp only [Bool.false_eq_true, ↓reduceIte]
    let iSuf : Fin ((c.splitSuffix i).len - 1) :=
      ⟨j.1 - 1 - i.1, by rw [sc_suf_len]; have := j.2; omega⟩
    let jPre : Fin ((c.splitPrefix j).len - 1) :=
      ⟨i.1, by rw [sc_pre_len]; omega⟩
    have hts_mem : (fun r ↦ suffixCoordReal i t
        (Fin.cast (strictChain_splitSuffix_len_sub c i) r)) ∈
        unitCubeSet ((c.splitSuffix i).len - 1) :=
      mem_unitCubeSet_iff.mpr fun r ↦ mem_unitCubeSet_iff.mp (suffixCoordReal_mem i ht) _
    have hts_zero : (fun r ↦ suffixCoordReal i t
        (Fin.cast (strictChain_splitSuffix_len_sub c i) r)) iSuf = 0 := by
      dsimp [suffixCoordReal, iSuf]
      convert hb₂ using 2; apply Fin.ext; dsimp; omega
    have htp_zero : prefixCoordReal j t jPre = 0 := by
      dsimp [prefixCoordReal, jPre]; exact hb₁
    have hL := P.eq_zero (c.splitSuffix i) (by rw [sc_suf_len]; have := i.2; omega)
      iSuf _ hts_mem hts_zero (castApex (strictChain_splitSuffix_last c i).symm rfl
        (((F.compSpanIso (strictChain_suffix_ssubset c i)
          (strictChain_prefix_ssubset c i)).inv.map a).1.2))
    have hR := P.eq_zero (c.splitPrefix j) (by rw [sc_pre_len]; have := j.2; omega)
      jPre _ (prefixCoordReal_mem j ht) htp_zero
      (((F.compSpanIso (strictChain_suffix_ssubset c j)
        (strictChain_prefix_ssubset c j)).inv.map a).1.1)
    refine (congrArg (LittleBox.compose _) hL).trans ((LittleBox.compose_assoc _ _ _).symm.trans
      (Eq.trans ?_ (congrArg (LittleBox.compose · _) hR).symm))
    have hSL := strictChain_suffix_ssubset c j
    have hLM : c.vert ⟨j.1 + 1, by have := j.2; omega⟩ ⊂ c.vert ⟨i.1 + 1, by have := i.2; omega⟩ :=
      c.strictAnti (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (c.len + 1)) <
        ⟨j.1 + 1, by have := j.2; omega⟩ from Nat.add_lt_add_right hij 1)
    have hMT := strictChain_prefix_ssubset c i
    obtain ⟨hp1, hp2, hp3⟩ := compSpanIso_inv_assoc_apex F hF hSL hLM hMT a
    have h1eq : P.fam (c.splitPrefix i) (by rw [sc_pre_len]; have := i.2; omega)
          (prefixCoordReal i t)
          (((F.compSpanIso (strictChain_suffix_ssubset c i)
            (strictChain_prefix_ssubset c i)).inv.map a).1.1) =
        P.fam ((c.splitPrefix j).splitPrefix jPre)
          (by rw [sc_pre_len]; dsimp [jPre]; have := i.2; omega)
          (prefixCoordReal jPre (prefixCoordReal j t))
          (((F.compSpanIso (strictChain_suffix_ssubset (c.splitPrefix j) jPre)
            (strictChain_prefix_ssubset (c.splitPrefix j) jPre)).inv.map
            (((F.compSpanIso (strictChain_suffix_ssubset c j)
              (strictChain_prefix_ssubset c j)).inv.map a).1.1)).1.1) := by
      refine (partialLipRefinement_fam_congr P (strictChain_splitPrefix_splitPrefix c hij).symm
        _ (by change i.1 + 1 ≤ L; have := i.2; omega) _ _
        (fun _ _ _ ↦ rfl) _).trans ?_
      exact congrArg (P.fam _ _ _) hp1
    have hle_sp : ((c.splitSuffix i).splitPrefix iSuf).len ≤ L := by
      rw [sc_pre_len]; dsimp [iSuf]; have := j.2; omega
    have hle_ps : ((c.splitPrefix j).splitSuffix jPre).len ≤ L := by
      change (j.1 + 1) - (i.1 + 1) ≤ L; have := j.2; omega
    have h2eq : P.fam ((c.splitSuffix i).splitPrefix iSuf) hle_sp
          (prefixCoordReal iSuf fun r ↦ suffixCoordReal i t
            (Fin.cast (strictChain_splitSuffix_len_sub c i) r))
          (((F.compSpanIso (strictChain_suffix_ssubset (c.splitSuffix i) iSuf)
            (strictChain_prefix_ssubset (c.splitSuffix i) iSuf)).inv.map
            (castApex (strictChain_splitSuffix_last c i).symm rfl
              (((F.compSpanIso (strictChain_suffix_ssubset c i)
                (strictChain_prefix_ssubset c i)).inv.map a).1.2))).1.1) =
        P.fam ((c.splitPrefix j).splitSuffix jPre) hle_ps
          (fun r ↦ suffixCoordReal jPre (prefixCoordReal j t)
            (Fin.cast (strictChain_splitSuffix_len_sub (c.splitPrefix j) jPre) r))
          (castApex (strictChain_splitSuffix_last (c.splitPrefix j) jPre).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset (c.splitPrefix j) jPre)
              (strictChain_prefix_ssubset (c.splitPrefix j) jPre)).inv.map
              (((F.compSpanIso (strictChain_suffix_ssubset c j)
                (strictChain_prefix_ssubset c j)).inv.map a).1.1)).1.2)) := by
      refine (partialLipRefinement_fam_congr P (strictChain_splitSuffix_splitPrefix c hij)
        hle_sp hle_ps _ (fun r ↦ suffixCoordReal jPre (prefixCoordReal j t)
          (Fin.cast (strictChain_splitSuffix_len_sub (c.splitPrefix j) jPre) r))
        (fun _ _ _ ↦ by dsimp [prefixCoordReal, suffixCoordReal]) _).trans ?_
      congr 1
      have hmid_vert : (c.splitSuffix i).vert
          ⟨iSuf.1 + 1, by have := iSuf.2; omega⟩ =
          c.vert ⟨j.1 + 1, by have := j.2; omega⟩ := by
        exact (sc_suf_vert c i (iSuf.1 + 1) _).trans
          (by congr 1; apply Fin.ext; dsimp [iSuf]; omega)
      have hcomm : ∀ {S₁ S₂ L₁ L₂ M₁ M₂ : Finset (Fin n)} (hS : S₁ = S₂) (hL : L₁ = L₂)
          (hM : M₁ = M₂) (hSL₁ : S₁ ⊂ L₁) (hLM₁ : L₁ ⊂ M₁) (hSL₂ : S₂ ⊂ L₂) (hLM₂ : L₂ ⊂ M₂)
          (x : (F.spanOfStrict (hSL₂.trans hLM₂)).apex),
          castApex hL hM ((F.compSpanIso hSL₁ hLM₁).inv.map (castApex hS.symm hM.symm x)).1.1 =
            ((F.compSpanIso hSL₂ hLM₂).inv.map x).1.1 := by
        intro _ _ _ _ _ _ hS hL hM _ _ _ _ _; subst hS hL hM; rfl
      have hLHS := hcomm (strictChain_splitSuffix_last c i) hmid_vert rfl
        (strictChain_suffix_ssubset (c.splitSuffix i) iSuf)
        (strictChain_prefix_ssubset (c.splitSuffix i) iSuf) hSL hLM
        (((F.compSpanIso (hSL.trans hLM) hMT).inv.map a).1.2)
      have hLHS' : castApex (h₂ := ((c.splitPrefix j).splitSuffix jPre).last_ssubset_head)
            (congrArg StrictChain.last (strictChain_splitSuffix_splitPrefix c hij))
            (congrArg StrictChain.head (strictChain_splitSuffix_splitPrefix c hij))
            (((F.compSpanIso (strictChain_suffix_ssubset (c.splitSuffix i) iSuf)
              (strictChain_prefix_ssubset (c.splitSuffix i) iSuf)).inv.map
              (castApex (strictChain_splitSuffix_last c i).symm rfl
                (((F.compSpanIso (strictChain_suffix_ssubset c i)
                  (strictChain_prefix_ssubset c i)).inv.map a).1.2))).1.1) =
          castApex (h₂ := ((c.splitPrefix j).splitSuffix jPre).last_ssubset_head)
            (strictChain_splitSuffix_last (c.splitPrefix j) jPre).symm rfl
            (((F.compSpanIso hSL hLM).inv.map
              (((F.compSpanIso (hSL.trans hLM) hMT).inv.map a).1.2)).1.1) := by
        refine Eq.trans ?_ (congrArg
          (castApex (h₂ := ((c.splitPrefix j).splitSuffix jPre).last_ssubset_head)
            (strictChain_splitSuffix_last (c.splitPrefix j) jPre).symm rfl) hLHS)
        exact (castApex_trans hmid_vert
          (strictChain_splitSuffix_last (c.splitPrefix j) jPre).symm rfl rfl _).symm
      exact hLHS'.trans (congrArg
        (castApex (h₂ := ((c.splitPrefix j).splitSuffix jPre).last_ssubset_head)
          (strictChain_splitSuffix_last (c.splitPrefix j) jPre).symm rfl) hp2)
    have hle_ss : ((c.splitSuffix i).splitSuffix iSuf).len ≤ L := by
      change (c.len - (i.1 + 1)) - (j.1 - 1 - i.1 + 1) ≤ L; have := j.2; omega
    have hle_sj : (c.splitSuffix j).len ≤ L := by
      rw [sc_suf_len]; have := j.2; omega
    have h3eq : P.fam ((c.splitSuffix i).splitSuffix iSuf) hle_ss
          (fun r ↦ suffixCoordReal iSuf (fun s ↦ suffixCoordReal i t
              (Fin.cast (strictChain_splitSuffix_len_sub c i) s))
            (Fin.cast (strictChain_splitSuffix_len_sub (c.splitSuffix i) iSuf) r))
          (castApex (strictChain_splitSuffix_last (c.splitSuffix i) iSuf).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset (c.splitSuffix i) iSuf)
              (strictChain_prefix_ssubset (c.splitSuffix i) iSuf)).inv.map
              (castApex (strictChain_splitSuffix_last c i).symm rfl
                (((F.compSpanIso (strictChain_suffix_ssubset c i)
                  (strictChain_prefix_ssubset c i)).inv.map a).1.2))).1.2)) =
        P.fam (c.splitSuffix j) hle_sj
          (fun r ↦ suffixCoordReal j t (Fin.cast (strictChain_splitSuffix_len_sub c j) r))
          (castApex (strictChain_splitSuffix_last c j).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset c j)
              (strictChain_prefix_ssubset c j)).inv.map a).1.2)) := by
      refine (partialLipRefinement_fam_congr P (strictChain_splitSuffix_splitSuffix c hij)
        hle_ss hle_sj _
        (fun r ↦ suffixCoordReal j t (Fin.cast (strictChain_splitSuffix_len_sub c j) r))
        (fun k hk1 hk2 ↦ by
          dsimp [suffixCoordReal, iSuf]; congr 1; apply Fin.ext; dsimp; omega) _).trans ?_
      congr 1
      have hmid_vert : (c.splitSuffix i).vert
          ⟨iSuf.1 + 1, by have := iSuf.2; omega⟩ =
          c.vert ⟨j.1 + 1, by have := j.2; omega⟩ := by
        exact (sc_suf_vert c i (iSuf.1 + 1) _).trans
          (by congr 1; apply Fin.ext; dsimp [iSuf]; omega)
      have hcast_snd : ∀ {S₁ S₂ L₁ L₂ : Finset (Fin n)} (hS : S₁ = S₂) (hL : L₁ = L₂)
          (h₁ : S₁ ⊂ L₁) (hM₁ : L₁ ⊂ c.vert ⟨i.1 + 1, by have := i.2; omega⟩)
          (h₂ : S₂ ⊂ L₂) (hM₂ : L₂ ⊂ c.vert ⟨i.1 + 1, by have := i.2; omega⟩)
          (x : (F.spanOfStrict (h₂.trans hM₂)).apex),
          castApex hS hL ((F.compSpanIso h₁ hM₁).inv.map (castApex hS.symm rfl x)).1.2 =
            ((F.compSpanIso h₂ hM₂).inv.map x).1.2 := by
        intro _ _ _ _ hS hL _ _ _ _ _; subst hS hL; rfl
      have hStep1 : castApex (strictChain_splitSuffix_last c i) hmid_vert
            (((F.compSpanIso (strictChain_suffix_ssubset (c.splitSuffix i) iSuf)
              (strictChain_prefix_ssubset (c.splitSuffix i) iSuf)).inv.map
              (castApex (strictChain_splitSuffix_last c i).symm rfl
                (((F.compSpanIso (hSL.trans hLM) hMT).inv.map a).1.2))).1.2) =
          (((F.compSpanIso hSL hLM).inv.map
            (((F.compSpanIso (hSL.trans hLM) hMT).inv.map a).1.2)).1.2) :=
        hcast_snd (strictChain_splitSuffix_last c i) hmid_vert _ _ hSL hLM _
      refine ((castApex_trans _ _ _ _ _).trans
        (castApex_trans (h₂ := hSL) (strictChain_splitSuffix_last c i)
          (strictChain_splitSuffix_last c j).symm hmid_vert rfl _).symm).trans ?_
      exact congrArg (castApex (strictChain_splitSuffix_last c j).symm rfl) (hStep1.trans hp3)
    exact congrArg₂ LittleBox.compose (congrArg₂ LittleBox.compose h1eq h2eq) h3eq
  · -- Case (0, 1): t i = 0 and t j = 1
    simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
    dsimp only [faceBoxVal]; simp only [Bool.false_eq_true, ↓reduceIte]
    let jSuf : Fin ((c.splitSuffix i).len - 1) :=
      ⟨j.1 - 1 - i.1, by rw [sc_suf_len]; have := j.2; omega⟩
    let iOmit : Fin ((c.omit j).len - 1) :=
      ⟨i.1, by rw [sc_omit_len]; have := j.2; omega⟩
    have hts_mem : (fun r ↦ suffixCoordReal i t
        (Fin.cast (strictChain_splitSuffix_len_sub c i) r)) ∈
        unitCubeSet ((c.splitSuffix i).len - 1) :=
      mem_unitCubeSet_iff.mpr fun r ↦ mem_unitCubeSet_iff.mp (suffixCoordReal_mem i ht) _
    have hts_one : (fun r ↦ suffixCoordReal i t
        (Fin.cast (strictChain_splitSuffix_len_sub c i) r)) jSuf = 1 := by
      dsimp [suffixCoordReal, jSuf]; convert hb₂ using 2; apply Fin.ext; dsimp; omega
    have hto_zero : omitCoordReal j t iOmit = 0 := by
      dsimp [omitCoordReal, iOmit]; simp only [hij, ↓reduceIte]; exact hb₁
    have hL := P.eq_one (c.splitSuffix i) (by rw [sc_suf_len]; have := i.2; omega)
      jSuf _ hts_mem hts_one (castApex (strictChain_splitSuffix_last c i).symm rfl
        (((F.compSpanIso (strictChain_suffix_ssubset c i)
          (strictChain_prefix_ssubset c i)).inv.map a).1.2))
    have hR := P.eq_zero (c.omit j) (by rw [sc_omit_len]; omega) iOmit _
      (omitCoordReal_mem j ht) hto_zero (castApex (c.omit_last j).symm (c.omit_head j).symm a)
    refine (congrArg (LittleBox.compose _) hL).trans (Eq.trans ?_ hR.symm)
    have hle_pi : (c.splitPrefix i).len ≤ L := by
      rw [sc_pre_len]; have := i.2; omega
    have hle_op : ((c.omit j).splitPrefix iOmit).len ≤ L := by
      rw [sc_pre_len]; dsimp [iOmit]; have := i.2; omega
    have hpre_eq : P.fam (c.splitPrefix i) hle_pi (prefixCoordReal i t)
          (((F.compSpanIso (strictChain_suffix_ssubset c i)
            (strictChain_prefix_ssubset c i)).inv.map a).1.1) =
        P.fam ((c.omit j).splitPrefix iOmit) hle_op (prefixCoordReal iOmit (omitCoordReal j t))
          (((F.compSpanIso (strictChain_suffix_ssubset (c.omit j) iOmit)
            (strictChain_prefix_ssubset (c.omit j) iOmit)).inv.map
            (castApex (c.omit_last j).symm (c.omit_head j).symm a)).1.1) := by
      refine (partialLipRefinement_fam_congr P (strictChain_omit_splitPrefix_of_lt c hij).symm
        hle_pi hle_op _ (prefixCoordReal iOmit (omitCoordReal j t)) (fun k hk1 hk2 ↦ by
          dsimp [prefixCoordReal, omitCoordReal, iOmit]
          have hkj : k < j.1 := lt_trans hk1 hij
          exact (ite_eq_left hkj).symm) _).trans ?_
      congr 1
      have hvert_i : (c.omit j).vert ⟨i.1 + 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
          c.vert ⟨i.1 + 1, by have := i.2; omega⟩ := by
        rw [sc_omit_vert]; have : i.1 + 1 ≤ j.1 := hij; simp only [this, ↓reduceIte]
      have hcomm : ∀ {S₁ S₂ M₁ M₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hM : M₁ = M₂)
          (hT : T₁ = T₂) (hSM₁ : S₁ ⊂ M₁) (hMT₁ : M₁ ⊂ T₁) (hSM₂ : S₂ ⊂ M₂) (hMT₂ : M₂ ⊂ T₂)
          (x : (F.spanOfStrict (hSM₁.trans hMT₁)).apex),
          castApex hM hT ((F.compSpanIso hSM₁ hMT₁).inv.map x).1.1 =
            ((F.compSpanIso hSM₂ hMT₂).inv.map (castApex hS hT x)).1.1 := by
        intro _ _ _ _ _ _ hS hM hT _ _ _ _ _; subst hS hM hT; rfl
      exact hcomm (c.omit_last j).symm hvert_i.symm (c.omit_head j).symm _ _ _ _ a
    have hle_so : ((c.splitSuffix i).omit jSuf).len ≤ L := by
      rw [sc_omit_len, sc_suf_len]; have := i.2; omega
    have hle_os : ((c.omit j).splitSuffix iOmit).len ≤ L := by
      change (c.len - 1) - (i.1 + 1) ≤ L; have := j.2; omega
    have hsuf_eq : P.fam ((c.splitSuffix i).omit jSuf) hle_so
          (omitCoordReal jSuf fun r ↦ suffixCoordReal i t
            (Fin.cast (strictChain_splitSuffix_len_sub c i) r))
          (castApex (h₁ := (c.splitSuffix i).last_ssubset_head)
            ((c.splitSuffix i).omit_last jSuf).symm ((c.splitSuffix i).omit_head jSuf).symm
            (castApex (h₂ := (c.splitSuffix i).last_ssubset_head)
              (strictChain_splitSuffix_last c i).symm rfl
              (((F.compSpanIso (strictChain_suffix_ssubset c i)
                (strictChain_prefix_ssubset c i)).inv.map a).1.2))) =
        P.fam ((c.omit j).splitSuffix iOmit) hle_os
          (fun r ↦ suffixCoordReal iOmit (omitCoordReal j t)
            (Fin.cast (strictChain_splitSuffix_len_sub (c.omit j) iOmit) r))
          (castApex (strictChain_splitSuffix_last (c.omit j) iOmit).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset (c.omit j) iOmit)
              (strictChain_prefix_ssubset (c.omit j) iOmit)).inv.map
              (castApex (c.omit_last j).symm (c.omit_head j).symm a)).1.2)) := by
      refine (partialLipRefinement_fam_congr P (strictChain_omit_splitSuffix_of_lt c hij).symm
        hle_so hle_os _
        (fun r ↦ suffixCoordReal iOmit (omitCoordReal j t)
          (Fin.cast (strictChain_splitSuffix_len_sub (c.omit j) iOmit) r))
        (fun k hk1 hk2 ↦ by
          dsimp [omitCoordReal, suffixCoordReal, jSuf, iOmit]
          split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega) _).trans ?_
      congr 1
      have hvert_i : (c.omit j).vert ⟨i.1 + 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
          c.vert ⟨i.1 + 1, by have := i.2; omega⟩ := by
        rw [sc_omit_vert]; have : i.1 + 1 ≤ j.1 := hij; simp only [this, ↓reduceIte]
      have hcomm : ∀ {S₁ S₂ M₁ M₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hM : M₁ = M₂)
          (hT : T₁ = T₂) (hSM₁ : S₁ ⊂ M₁) (hMT₁ : M₁ ⊂ T₁) (hSM₂ : S₂ ⊂ M₂) (hMT₂ : M₂ ⊂ T₂)
          (x : (F.spanOfStrict (hSM₁.trans hMT₁)).apex),
          castApex hS hM ((F.compSpanIso hSM₁ hMT₁).inv.map x).1.2 =
            ((F.compSpanIso hSM₂ hMT₂).inv.map (castApex hS hT x)).1.2 := by
        intro _ _ _ _ _ _ hS hM hT _ _ _ _ _; subst hS hM hT; rfl
      refine ((castApex_trans _ _ _ _ _).trans ((castApex_trans _ _ _ _ _).trans
        (castApex_trans (h₂ := strictChain_suffix_ssubset (c.omit j) iOmit)
          (c.omit_last j).symm (strictChain_splitSuffix_last (c.omit j) iOmit).symm
          hvert_i.symm rfl _).symm)).trans ?_
      exact congrArg (castApex (strictChain_splitSuffix_last (c.omit j) iOmit).symm rfl)
        (hcomm (c.omit_last j).symm hvert_i.symm (c.omit_head j).symm _ _ _ _ a)
    exact congrArg₂ LittleBox.compose hpre_eq hsuf_eq
  · -- Case (1, 0): t i = 1 and t j = 0
    simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
    dsimp only [faceBoxVal]; simp only [Bool.false_eq_true, ↓reduceIte]
    let jOmit : Fin ((c.omit i).len - 1) :=
      ⟨j.1 - 1, by rw [sc_omit_len]; have := j.2; omega⟩
    let iPre : Fin ((c.splitPrefix j).len - 1) :=
      ⟨i.1, by rw [sc_pre_len]; omega⟩
    have hto_zero : omitCoordReal i t jOmit = 0 := by
      dsimp [omitCoordReal, jOmit]
      have hnot : ¬ (j.1 - 1 < i.1) := by omega
      simp only [hnot, ↓reduceIte]; convert hb₂ using 2; apply Fin.ext; dsimp; omega
    have htp_one : prefixCoordReal j t iPre = 1 := by
      dsimp [prefixCoordReal, iPre]; exact hb₁
    have hL := P.eq_zero (c.omit i) (by rw [sc_omit_len]; omega) jOmit _
      (omitCoordReal_mem i ht) hto_zero (castApex (c.omit_last i).symm (c.omit_head i).symm a)
    have hR := P.eq_one (c.splitPrefix j) (by rw [sc_pre_len]; have := j.2; omega)
      iPre _ (prefixCoordReal_mem j ht) htp_one
      (((F.compSpanIso (strictChain_suffix_ssubset c j)
        (strictChain_prefix_ssubset c j)).inv.map a).1.1)
    refine hL.trans (Eq.trans ?_ (congrArg (LittleBox.compose · _) hR).symm)
    have hvert_j : (c.omit i).vert ⟨j.1 - 1 + 1, by rw [sc_omit_len]; have := j.2; omega⟩ =
        c.vert ⟨j.1 + 1, by have := j.2; omega⟩ := by
      rw [sc_omit_vert]
      have hnot : ¬ (j.1 - 1 + 1 ≤ i.1) := by omega
      simp only [hnot, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
    have hle_op : ((c.omit i).splitPrefix jOmit).len ≤ L := by
      rw [sc_pre_len]; dsimp [jOmit]; have := j.2; omega
    have hle_po : ((c.splitPrefix j).omit iPre).len ≤ L := by
      rw [sc_omit_len, sc_pre_len]; have := j.2; omega
    have hpre_eq : P.fam ((c.omit i).splitPrefix jOmit) hle_op
          (prefixCoordReal jOmit (omitCoordReal i t))
          (((F.compSpanIso (strictChain_suffix_ssubset (c.omit i) jOmit)
            (strictChain_prefix_ssubset (c.omit i) jOmit)).inv.map
            (castApex (c.omit_last i).symm (c.omit_head i).symm a)).1.1) =
        P.fam ((c.splitPrefix j).omit iPre) hle_po (omitCoordReal iPre (prefixCoordReal j t))
          (castApex ((c.splitPrefix j).omit_last iPre).symm ((c.splitPrefix j).omit_head iPre).symm
            (((F.compSpanIso (strictChain_suffix_ssubset c j)
              (strictChain_prefix_ssubset c j)).inv.map a).1.1)) := by
      refine (partialLipRefinement_fam_congr P (strictChain_omit_splitPrefix_of_gt c hij)
        hle_op hle_po _ (omitCoordReal iPre (prefixCoordReal j t)) (fun k hk1 hk2 ↦ by
          dsimp [prefixCoordReal, omitCoordReal, jOmit, iPre]
          split_ifs <;> congr 1) _).trans ?_
      congr 1
      have hcomm : ∀ {S₁ S₂ M₁ M₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hM : M₁ = M₂)
          (hT : T₁ = T₂) (hSM₁ : S₁ ⊂ M₁) (hMT₁ : M₁ ⊂ T₁) (hSM₂ : S₂ ⊂ M₂) (hMT₂ : M₂ ⊂ T₂)
          (x : (F.spanOfStrict (hSM₁.trans hMT₁)).apex),
          castApex hM hT ((F.compSpanIso hSM₁ hMT₁).inv.map x).1.1 =
            ((F.compSpanIso hSM₂ hMT₂).inv.map (castApex hS hT x)).1.1 := by
        intro _ _ _ _ _ _ hS hM hT _ _ _ _ _; subst hS hM hT; rfl
      have h1 := hcomm (c.omit_last i) hvert_j (c.omit_head i)
        (strictChain_suffix_ssubset (c.omit i) jOmit)
        (strictChain_prefix_ssubset (c.omit i) jOmit)
        (strictChain_suffix_ssubset c j) (strictChain_prefix_ssubset c j)
        (castApex (c.omit_last i).symm (c.omit_head i).symm a)
      have hcancel : castApex (h₂ := c.last_ssubset_head) (c.omit_last i) (c.omit_head i)
          (castApex (h₂ := (c.omit i).last_ssubset_head)
            (c.omit_last i).symm (c.omit_head i).symm a) = a :=
        (castApex_trans _ _ _ _ _).trans (castApex_rfl a)
      have h1' : castApex (h₂ := strictChain_prefix_ssubset c j) hvert_j (c.omit_head i)
            (((F.compSpanIso (strictChain_suffix_ssubset (c.omit i) jOmit)
              (strictChain_prefix_ssubset (c.omit i) jOmit)).inv.map
              (castApex (c.omit_last i).symm (c.omit_head i).symm a)).1.1) =
          (((F.compSpanIso (strictChain_suffix_ssubset c j)
            (strictChain_prefix_ssubset c j)).inv.map a).1.1) :=
        h1.trans (congrArg (fun x ↦ ((F.compSpanIso (strictChain_suffix_ssubset c j)
          (strictChain_prefix_ssubset c j)).inv.map x).1.1) hcancel)
      refine (castApex_trans (h₂ := strictChain_prefix_ssubset c j) hvert_j
        ((c.splitPrefix j).omit_last iPre).symm (c.omit_head i)
        ((c.splitPrefix j).omit_head iPre).symm _).symm.trans ?_
      exact congrArg (castApex ((c.splitPrefix j).omit_last iPre).symm
        ((c.splitPrefix j).omit_head iPre).symm) h1'
    have hle_os : ((c.omit i).splitSuffix jOmit).len ≤ L := by
      change (c.len - 1) - (j.1 - 1 + 1) ≤ L; have := j.2; omega
    have hle_sj : (c.splitSuffix j).len ≤ L := by
      rw [sc_suf_len]; have := j.2; omega
    have hsuf_eq : P.fam ((c.omit i).splitSuffix jOmit) hle_os
          (fun r ↦ suffixCoordReal jOmit (omitCoordReal i t)
            (Fin.cast (strictChain_splitSuffix_len_sub (c.omit i) jOmit) r))
          (castApex (strictChain_splitSuffix_last (c.omit i) jOmit).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset (c.omit i) jOmit)
              (strictChain_prefix_ssubset (c.omit i) jOmit)).inv.map
              (castApex (c.omit_last i).symm (c.omit_head i).symm a)).1.2)) =
        P.fam (c.splitSuffix j) hle_sj
          (fun r ↦ suffixCoordReal j t (Fin.cast (strictChain_splitSuffix_len_sub c j) r))
          (castApex (strictChain_splitSuffix_last c j).symm rfl
            (((F.compSpanIso (strictChain_suffix_ssubset c j)
              (strictChain_prefix_ssubset c j)).inv.map a).1.2)) := by
      refine (partialLipRefinement_fam_congr P (strictChain_omit_splitSuffix_of_gt c hij)
        hle_os hle_sj _
        (fun r ↦ suffixCoordReal j t (Fin.cast (strictChain_splitSuffix_len_sub c j) r))
        (fun k hk1 hk2 ↦ by
          dsimp [suffixCoordReal, omitCoordReal, jOmit]
          have hnot : ¬ (j.1 - 1 + 1 + k < i.1) := by omega
          simp only [hnot, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega) _).trans ?_
      congr 1
      have hcomm : ∀ {S₁ S₂ M₁ M₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hM : M₁ = M₂)
          (hT : T₁ = T₂) (hSM₁ : S₁ ⊂ M₁) (hMT₁ : M₁ ⊂ T₁) (hSM₂ : S₂ ⊂ M₂) (hMT₂ : M₂ ⊂ T₂)
          (x : (F.spanOfStrict (hSM₁.trans hMT₁)).apex),
          castApex hS hM ((F.compSpanIso hSM₁ hMT₁).inv.map x).1.2 =
            ((F.compSpanIso hSM₂ hMT₂).inv.map (castApex hS hT x)).1.2 := by
        intro _ _ _ _ _ _ hS hM hT _ _ _ _ _; subst hS hM hT; rfl
      have h1 := hcomm (c.omit_last i) hvert_j (c.omit_head i)
        (strictChain_suffix_ssubset (c.omit i) jOmit)
        (strictChain_prefix_ssubset (c.omit i) jOmit)
        (strictChain_suffix_ssubset c j) (strictChain_prefix_ssubset c j)
        (castApex (c.omit_last i).symm (c.omit_head i).symm a)
      have hcancel : castApex (h₂ := c.last_ssubset_head) (c.omit_last i) (c.omit_head i)
          (castApex (h₂ := (c.omit i).last_ssubset_head)
            (c.omit_last i).symm (c.omit_head i).symm a) = a :=
        (castApex_trans _ _ _ _ _).trans (castApex_rfl a)
      have h1' : castApex (h₂ := strictChain_suffix_ssubset c j) (c.omit_last i) hvert_j
            (((F.compSpanIso (strictChain_suffix_ssubset (c.omit i) jOmit)
              (strictChain_prefix_ssubset (c.omit i) jOmit)).inv.map
              (castApex (c.omit_last i).symm (c.omit_head i).symm a)).1.2) =
          (((F.compSpanIso (strictChain_suffix_ssubset c j)
            (strictChain_prefix_ssubset c j)).inv.map a).1.2) :=
        h1.trans (congrArg (fun x ↦ ((F.compSpanIso (strictChain_suffix_ssubset c j)
          (strictChain_prefix_ssubset c j)).inv.map x).1.2) hcancel)
      refine ((castApex_trans _ _ _ _ _).trans
        (castApex_trans (h₂ := strictChain_suffix_ssubset c j) (c.omit_last i)
          (strictChain_splitSuffix_last c j).symm hvert_j rfl _).symm).trans ?_
      exact congrArg (castApex (strictChain_splitSuffix_last c j).symm rfl) h1'
    exact congrArg₂ LittleBox.compose hpre_eq hsuf_eq
  · -- Case (1, 1): t i = 1 and t j = 1
    simp only [↓reduceIte] at hb₁ hb₂
    dsimp only [faceBoxVal]; simp only [↓reduceIte]
    let jOmit : Fin ((c.omit i).len - 1) :=
      ⟨j.1 - 1, by rw [sc_omit_len]; have := j.2; omega⟩
    let iOmit : Fin ((c.omit j).len - 1) :=
      ⟨i.1, by rw [sc_omit_len]; have := j.2; omega⟩
    have h1 : omitCoordReal i t jOmit = 1 := by
      dsimp [omitCoordReal, jOmit]
      have hnot : ¬ (j.1 - 1 < i.1) := by omega
      simp only [hnot, ↓reduceIte]; convert hb₂ using 2; apply Fin.ext; dsimp; omega
    have h2 : omitCoordReal j t iOmit = 1 := by
      dsimp [omitCoordReal, iOmit]; simp only [hij, ↓reduceIte]; exact hb₁
    have hL := P.eq_one (c.omit i) (by rw [sc_omit_len]; omega) jOmit _
      (omitCoordReal_mem i ht) h1 (castApex (c.omit_last i).symm (c.omit_head i).symm a)
    have hR := P.eq_one (c.omit j) (by rw [sc_omit_len]; omega) iOmit _
      (omitCoordReal_mem j ht) h2 (castApex (c.omit_last j).symm (c.omit_head j).symm a)
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine (partialLipRefinement_fam_congr P (strictChain_omit_omit c hij)
      (by change (c.len - 1) - 1 ≤ L; omega) (by change (c.len - 1) - 1 ≤ L; omega)
      _ (omitCoordReal iOmit (omitCoordReal j t))
      (fun k hk1 _ ↦ by
        have := congrFun (omitCoordReal_omitCoordReal hij t) ⟨k, hk1⟩
        exact this) _).trans ?_
    congr 1
    exact (castApex_trans _ _ _ _ _).trans ((castApex_trans _ _ _ _ _).trans
      (castApex_trans _ _ _ _ _).symm)

private lemma faceBoxVal_agree {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (hF : F.IsThreeCubeCoherent) (P : PartialLipRefinement F k L) (c : StrictChain n)
    (hclen : c.len = L + 1) {i j : Fin (c.len - 1)} {b₁ b₂ : Bool}
    {t : Fin (c.len - 1) → ℝ} (ht : t ∈ unitCubeSet (c.len - 1))
    (hb₁ : t i = if b₁ then 1 else 0) (hb₂ : t j = if b₂ then 1 else 0)
    (a : (F.spanOfStrict c.last_ssubset_head).apex) :
    faceBoxVal P c hclen i b₁ t a = faceBoxVal P c hclen j b₂ t a := by
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · exact faceBoxVal_agree_lt hF P c hclen hij ht hb₁ hb₂ a
  · have hij' : i = j := Fin.ext heq; subst hij'
    have hbeq : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp_all
    subst hbeq; rfl
  · exact (faceBoxVal_agree_lt hF P c hclen hji ht hb₂ hb₁ a).symm

private lemma faceBoxVal_disjoint {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (P : PartialLipRefinement F k L) (c : StrictChain n) (hclen : c.len = L + 1)
    (i : Fin (c.len - 1)) (b : Bool) {t : Fin (c.len - 1) → ℝ} (ht : t ∈ unitCubeSet (c.len - 1))
    {a₁ a₂ : (F.spanOfStrict c.last_ssubset_head).apex} (hne : a₁ ≠ a₂)
    (hsrc : (F.spanOfStrict c.last_ssubset_head).src a₁ =
      (F.spanOfStrict c.last_ssubset_head).src a₂) :
    (faceBoxVal P c hclen i b t a₁).Disjoint (faceBoxVal P c hclen i b t a₂) := by
  cases b
  · dsimp only [faceBoxVal]; simp only [Bool.false_eq_true, ↓reduceIte]
    let α := F.compSpanIso (strictChain_suffix_ssubset c i) (strictChain_prefix_ssubset c i)
    let pq₁ := (α.inv.map a₁).1
    let pq₂ := (α.inv.map a₂).1
    have hpq_ne : pq₁ ≠ pq₂ := by
      intro heq
      have hinv : α.inv.map a₁ = α.inv.map a₂ := Subtype.ext heq
      have h1 : α.hom.map (α.inv.map a₁) = a₁ :=
        congrFun (congrArg BurnsideSpanHom.map α.inv_hom_id) a₁
      have h2 : α.hom.map (α.inv.map a₂) = a₂ :=
        congrFun (congrArg BurnsideSpanHom.map α.inv_hom_id) a₂
      exact hne (h1.symm.trans ((congrArg α.hom.map hinv).trans h2))
    have hsrc_p : (F.spanOfStrict (strictChain_prefix_ssubset c i)).src pq₁.1 =
        (F.spanOfStrict (strictChain_prefix_ssubset c i)).src pq₂.1 :=
      (α.inv.comm_src a₁).trans (hsrc.trans (α.inv.comm_src a₂).symm)
    by_cases hp : pq₁.1 = pq₂.1
    · have hq_ne : pq₁.2 ≠ pq₂.2 := fun hq ↦ hpq_ne (Prod.ext hp hq)
      have hq_src : (F.spanOfStrict (strictChain_suffix_ssubset c i)).src pq₁.2 =
          (F.spanOfStrict (strictChain_suffix_ssubset c i)).src pq₂.2 := by
        rw [← (α.inv.map a₁).2, ← (α.inv.map a₂).2, hp]
      have hts_mem : (fun r ↦ suffixCoordReal i t
          (Fin.cast (strictChain_splitSuffix_len_sub c i) r)) ∈
          unitCubeSet ((c.splitSuffix i).len - 1) :=
        mem_unitCubeSet_iff.mpr fun r ↦ mem_unitCubeSet_iff.mp (suffixCoordReal_mem i ht) _
      have hdisj_q := P.disj (c.splitSuffix i)
        (by rw [sc_suf_len]; have := i.2; omega) _ hts_mem
        (castApex (strictChain_splitSuffix_last c i).symm rfl pq₁.2)
        (castApex (strictChain_splitSuffix_last c i).symm rfl pq₂.2)
        (fun h ↦ hq_ne (castApex_injective _ _ h))
        ((castApex_src_eq_iff _ _ _ _).mpr hq_src)
      rw [hp]
      exact LittleBox.compose_disjoint_right _ hdisj_q
    · have hdisj_p := P.disj (c.splitPrefix i)
        (by rw [sc_pre_len]; have := i.2; omega) _
        (prefixCoordReal_mem i ht) pq₁.1 pq₂.1 hp hsrc_p
      exact LittleBox.compose_disjoint_left hdisj_p
  · dsimp only [faceBoxVal]; simp only [↓reduceIte]
    exact P.disj (c.omit i) (by rw [sc_omit_len]; omega) _ (omitCoordReal_mem i ht) _ _
      (fun h ↦ hne (castApex_injective _ _ h))
      ((castApex_src_eq_iff _ _ _ _).mpr hsrc)

private lemma faceBoxVal_lip {n k L : ℕ} {F : BurnsideCubeFunctor n}
    (P : PartialLipRefinement F k L) (c : StrictChain n) (hclen : c.len = L + 1)
    (i : Fin (c.len - 1)) (b : Bool) :
    ∃ M : ℝ≥0, ∀ a : (F.spanOfStrict c.last_ssubset_head).apex,
      LipschitzOnWith M (fun t ↦ (faceBoxVal P c hclen i b t a).lo) (unitCubeSet (c.len - 1)) ∧
      LipschitzOnWith M (fun t ↦ (faceBoxVal P c hclen i b t a).hi) (unitCubeSet (c.len - 1)) := by
  cases b
  · have hpre_le : (c.splitPrefix i).len ≤ L := by
      rw [sc_pre_len]; have := i.2; omega
    have hsuf_le : (c.splitSuffix i).len ≤ L := by
      rw [sc_suf_len]; have := i.2; omega
    obtain ⟨M₁, hM₁⟩ := P.lip (c.splitPrefix i) hpre_le
    obtain ⟨M₂, hM₂⟩ := P.lip (c.splitSuffix i) hsuf_le
    refine ⟨3 * M₁ + M₂, fun a ↦ ?_⟩
    dsimp only [faceBoxVal]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1_lo : LipschitzOnWith M₁ (fun t ↦ (P.fam (c.splitPrefix i) hpre_le (prefixCoordReal i t)
        (((F.compSpanIso (strictChain_suffix_ssubset c i)
          (strictChain_prefix_ssubset c i)).inv.map a).1.1)).lo) (unitCubeSet (c.len - 1)) := by
      have h := (hM₁ (((F.compSpanIso (strictChain_suffix_ssubset c i)
        (strictChain_prefix_ssubset c i)).inv.map a).1.1)).1.comp
        (lipschitzWith_prefixCoordReal i).lipschitzOnWith (fun t ht ↦ prefixCoordReal_mem i ht)
      rw [mul_one] at h; exact h
    have h1_hi : LipschitzOnWith M₁ (fun t ↦ (P.fam (c.splitPrefix i) hpre_le (prefixCoordReal i t)
        (((F.compSpanIso (strictChain_suffix_ssubset c i)
          (strictChain_prefix_ssubset c i)).inv.map a).1.1)).hi) (unitCubeSet (c.len - 1)) := by
      have h := (hM₁ (((F.compSpanIso (strictChain_suffix_ssubset c i)
        (strictChain_prefix_ssubset c i)).inv.map a).1.1)).2.comp
        (lipschitzWith_prefixCoordReal i).lipschitzOnWith (fun t ht ↦ prefixCoordReal_mem i ht)
      rw [mul_one] at h; exact h
    let sufMap : (Fin (c.len - 1) → ℝ) → Fin ((c.splitSuffix i).len - 1) → ℝ :=
      fun t r ↦ suffixCoordReal i t (Fin.cast (strictChain_splitSuffix_len_sub c i) r)
    have hsuf_lip : LipschitzWith 1 sufMap := by
      simpa [sufMap, Function.comp_def, one_mul] using
        (lipschitzWith_finCast (strictChain_splitSuffix_len_sub c i).symm).comp
          (lipschitzWith_suffixCoordReal i)
    have hsuf_maps : Set.MapsTo sufMap (unitCubeSet (c.len - 1))
        (unitCubeSet ((c.splitSuffix i).len - 1)) :=
      fun t ht ↦ mem_unitCubeSet_iff.mpr fun r ↦ mem_unitCubeSet_iff.mp (suffixCoordReal_mem i ht) _
    have h2_lo : LipschitzOnWith M₂ (fun t ↦ (P.fam (c.splitSuffix i) hsuf_le (sufMap t)
        (castApex (strictChain_splitSuffix_last c i).symm rfl
          (((F.compSpanIso (strictChain_suffix_ssubset c i)
            (strictChain_prefix_ssubset c i)).inv.map a).1.2))).lo) (unitCubeSet (c.len - 1)) := by
      simpa [Function.comp_def, mul_one] using (hM₂ _).1.comp hsuf_lip.lipschitzOnWith hsuf_maps
    have h2_hi : LipschitzOnWith M₂ (fun t ↦ (P.fam (c.splitSuffix i) hsuf_le (sufMap t)
        (castApex (strictChain_splitSuffix_last c i).symm rfl
          (((F.compSpanIso (strictChain_suffix_ssubset c i)
            (strictChain_prefix_ssubset c i)).inv.map a).1.2))).hi) (unitCubeSet (c.len - 1)) := by
      simpa [Function.comp_def, mul_one] using (hM₂ _).2.comp hsuf_lip.lipschitzOnWith hsuf_maps
    exact lipschitzOnWith_littleBox_compose h1_lo h1_hi h2_lo h2_hi
  · obtain ⟨M, hM⟩ := P.lip (c.omit i) (by rw [sc_omit_len]; omega)
    refine ⟨M, fun a ↦ ?_⟩
    dsimp only [faceBoxVal]; simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · have h := (hM (castApex (c.omit_last i).symm (c.omit_head i).symm a)).1.comp
        (lipschitzWith_omitCoordReal i).lipschitzOnWith (fun t ht ↦ omitCoordReal_mem i ht)
      rw [mul_one] at h; exact h
    · have h := (hM (castApex (c.omit_last i).symm (c.omit_head i).symm a)).2.comp
        (lipschitzWith_omitCoordReal i).lipschitzOnWith (fun t ht ↦ omitCoordReal_mem i ht)
      rw [mul_one] at h; exact h

private lemma extend_chain_step {n k L : ℕ} (hL1 : 1 ≤ L) (hLk : L < k)
    {F : BurnsideCubeFunctor n} (hF : F.IsThreeCubeCoherent)
    (P : PartialLipRefinement F k L) (c : StrictChain n) (hclen : c.len = L + 1) :
    ∃ (ext : (Fin (c.len - 1) → ℝ) → (F.spanOfStrict c.last_ssubset_head).apex → LittleBox k)
      (M : ℝ≥0),
      (∀ (i : Fin (c.len - 1)) (t : Fin (c.len - 1) → ℝ),
        t ∈ unitCubeSet (c.len - 1) → t i = 1 → ∀ a, ext t a = faceBoxVal P c hclen i true t a) ∧
      (∀ (i : Fin (c.len - 1)) (t : Fin (c.len - 1) → ℝ),
        t ∈ unitCubeSet (c.len - 1) → t i = 0 → ∀ a, ext t a = faceBoxVal P c hclen i false t a) ∧
      (∀ t ∈ unitCubeSet (c.len - 1), ∀ a₁ a₂, a₁ ≠ a₂ →
        (F.spanOfStrict c.last_ssubset_head).src a₁ =
          (F.spanOfStrict c.last_ssubset_head).src a₂ →
        (ext t a₁).Disjoint (ext t a₂)) ∧
      (∀ a, LipschitzOnWith M (fun t ↦ (ext t a).lo) (unitCubeSet (c.len - 1)) ∧
        LipschitzOnWith M (fun t ↦ (ext t a).hi) (unitCubeSet (c.len - 1))) := by
  classical
  have hr : 1 ≤ c.len - 1 := by omega
  have hrK : c.len - 1 < k := by omega
  have hk1 : 1 ≤ k := by omega
  let bdry : (Fin (c.len - 1) → ℝ) → (F.spanOfStrict c.last_ssubset_head).apex → LittleBox k :=
    fun t a ↦
      if h : ∃ i : Fin (c.len - 1), t i = 0 ∨ t i = 1 then
        faceBoxVal P c hclen h.choose (decide (t h.choose = 1)) t a
      else baseBoxFamily hk1 a
  have hbdry_face : ∀ (i : Fin (c.len - 1)) (b : Bool) {t : Fin (c.len - 1) → ℝ},
      t ∈ unitCubeSet (c.len - 1) → t i = (if b then 1 else 0) → ∀ a,
        bdry t a = faceBoxVal P c hclen i b t a := by
    intro i b t ht hti a
    have hex : ∃ j : Fin (c.len - 1), t j = 0 ∨ t j = 1 :=
      ⟨i, by cases b <;> simp [hti]⟩
    dsimp only [bdry]
    simp only [hex, ↓reduceDIte]
    have hch : t hex.choose = if decide (t hex.choose = 1) then 1 else 0 := by
      rcases hex.choose_spec with h0 | h1
      · simp [h0]
      · simp [h1]
    exact faceBoxVal_agree hF P c hclen ht hch hti a
  have hbdry_disj : ∀ t ∈ cubeBoundarySet (c.len - 1), ∀ a₁ a₂, a₁ ≠ a₂ →
      (F.spanOfStrict c.last_ssubset_head).src a₁ =
        (F.spanOfStrict c.last_ssubset_head).src a₂ →
      (bdry t a₁).Disjoint (bdry t a₂) := by
    intro t htB a₁ a₂ hne hsrc
    obtain ⟨ht, i, hi0 | hi1⟩ := mem_cubeBoundarySet_iff.mp htB
    · rw [hbdry_face i false ht (by simpa using hi0) a₁,
        hbdry_face i false ht (by simpa using hi0) a₂]
      exact faceBoxVal_disjoint P c hclen i false ht hne hsrc
    · rw [hbdry_face i true ht (by simpa using hi1) a₁,
        hbdry_face i true ht (by simpa using hi1) a₂]
      exact faceBoxVal_disjoint P c hclen i true ht hne hsrc
  choose Mf hMf using fun (p : Fin (c.len - 1) × Bool) ↦ faceBoxVal_lip P c hclen p.1 p.2
  let M_face : ℝ≥0 := Finset.univ.sup Mf
  have hbdry_lip : ∃ L₀ : ℝ≥0, ∀ a,
      LipschitzOnWith L₀ (fun t ↦ (bdry t a).lo) (cubeBoundarySet (c.len - 1)) ∧
      LipschitzOnWith L₀ (fun t ↦ (bdry t a).hi) (cubeBoundarySet (c.len - 1)) := by
    have hbound : ∀ (f : LittleBox k → Fin k → ℝ),
        (∀ B r, 0 ≤ f B r ∧ f B r ≤ 1) →
        ∀ a (x : Fin (c.len - 1) → ℝ), x ∈ cubeBoundarySet (c.len - 1) →
        ∀ y ∈ cubeBoundarySet (c.len - 1), ‖f (bdry x a) - f (bdry y a)‖ ≤ 2 := by
      intro f hf a x _ y _
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro r
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hf (bdry x a) r).1, (hf (bdry y a) r).2],
        by linarith [(hf (bdry x a) r).2, (hf (bdry y a) r).1]⟩
    refine ⟨max (2 * M_face) (Real.toNNReal 2), fun a ↦ ⟨?_, ?_⟩⟩
    · refine lipschitzOnWith_cubeBoundary_of_faces (M := 2) (L_face := M_face)
        (hbound LittleBox.lo
          (fun B r ↦ ⟨(B.lo_pos r).le, ((B.lo_lt_hi r).trans (B.hi_lt_one r)).le⟩) a)
        fun j b hb x hx y hy ↦ ?_
      have hle : Mf (j, decide (b = 1)) ≤ M_face := Finset.le_sup (Finset.mem_univ _)
      have hxf := mem_cubeFace_iff.mp hx
      have hyf := mem_cubeFace_iff.mp hy
      have hxb : x j = if decide (b = 1) then 1 else 0 := by
        rcases hb with rfl | rfl <;> simp [hxf.2]
      have hyb : y j = if decide (b = 1) then 1 else 0 := by
        rcases hb with rfl | rfl <;> simp [hyf.2]
      rw [hbdry_face j (decide (b = 1)) hxf.1 hxb a, hbdry_face j (decide (b = 1)) hyf.1 hyb a]
      exact ((hMf (j, decide (b = 1)) a).1.weaken hle) hxf.1 hyf.1
    · refine lipschitzOnWith_cubeBoundary_of_faces (M := 2) (L_face := M_face)
        (hbound LittleBox.hi
          (fun B r ↦ ⟨((B.lo_pos r).trans (B.lo_lt_hi r)).le, (B.hi_lt_one r).le⟩) a)
        fun j b hb x hx y hy ↦ ?_
      have hle : Mf (j, decide (b = 1)) ≤ M_face := Finset.le_sup (Finset.mem_univ _)
      have hxf := mem_cubeFace_iff.mp hx
      have hyf := mem_cubeFace_iff.mp hy
      have hxb : x j = if decide (b = 1) then 1 else 0 := by
        rcases hb with rfl | rfl <;> simp [hxf.2]
      have hyb : y j = if decide (b = 1) then 1 else 0 := by
        rcases hb with rfl | rfl <;> simp [hyf.2]
      rw [hbdry_face j (decide (b = 1)) hxf.1 hxb a, hbdry_face j (decide (b = 1)) hyf.1 hyb a]
      exact ((hMf (j, decide (b = 1)) a).2.weaken hle) hxf.1 hyf.1
  obtain ⟨ext, L', hext_bd, hext_disj, hext_lip⟩ :=
    exists_lipschitz_boxFamily_extension hrK hr (F.spanOfStrict c.last_ssubset_head).src
      bdry hbdry_disj hbdry_lip
  refine ⟨ext, L', ?_, ?_, hext_disj, hext_lip⟩
  · intro i t ht hti a
    have hbd : t ∈ cubeBoundarySet (c.len - 1) := mem_cubeBoundarySet_iff.mpr ⟨ht, i, Or.inr hti⟩
    rw [hext_bd t hbd a, hbdry_face i true ht (by simpa using hti) a]
  · intro i t ht hti a
    have hbd : t ∈ cubeBoundarySet (c.len - 1) := mem_cubeBoundarySet_iff.mpr ⟨ht, i, Or.inl hti⟩
    rw [hext_bd t hbd a, hbdry_face i false ht (by simpa using hti) a]

private def partialLipRefinement_step {n k L : ℕ} (hL1 : 1 ≤ L) (hLk : L < k)
    {F : BurnsideCubeFunctor n} (hF : F.IsThreeCubeCoherent)
    (P : PartialLipRefinement F k L) : PartialLipRefinement F k (L + 1) := by
  classical
  let extOf (c : StrictChain n) (hclen : c.len = L + 1) :=
    Classical.choose (extend_chain_step hL1 hLk hF P c hclen)
  have hext_spec (c : StrictChain n) (hclen : c.len = L + 1) :=
    Classical.choose_spec (extend_chain_step hL1 hLk hF P c hclen)
  refine
    { fam := fun c hc ↦
        if h : c.len ≤ L then P.fam c h else extOf c (by omega)
      disj := fun c hc t ht a₁ a₂ hne hsrc ↦ by
        split_ifs with h
        · exact P.disj c h t ht a₁ a₂ hne hsrc
        · exact (Classical.choose_spec (hext_spec c (by omega))).2.2.1 t ht a₁ a₂ hne hsrc
      lip := fun c hc ↦ by
        split_ifs with h
        · exact P.lip c h
        · exact ⟨_, (Classical.choose_spec (hext_spec c (by omega))).2.2.2⟩
      eq_one := fun c hc i t ht hti a ↦ by
        have homit_le : (c.omit i).len ≤ L := by rw [sc_omit_len]; omega
        simp only [homit_le, ↓reduceDIte]
        split_ifs with h
        · exact P.eq_one c h i t ht hti a
        · exact (Classical.choose_spec (hext_spec c (by omega))).1 i t ht hti a
      eq_zero := fun c hc i t ht hti a ↦ by
        have hpre_le : (c.splitPrefix i).len ≤ L := by
          rw [sc_pre_len]; have := i.2; omega
        have hsuf_le : (c.splitSuffix i).len ≤ L := by
          rw [sc_suf_len]; have := i.2; omega
        simp only [hpre_le, hsuf_le, ↓reduceDIte]
        split_ifs with h
        · exact P.eq_zero c h i t ht hti a
        · exact (Classical.choose_spec (hext_spec c (by omega))).2.1 i t ht hti a }

private lemma nonempty_partialLipRefinement {n k : ℕ} (hk : 1 ≤ k)
    {F : BurnsideCubeFunctor n} (hF : F.IsThreeCubeCoherent) :
    ∀ L : ℕ, 1 ≤ L → L ≤ k → Nonempty (PartialLipRefinement F k L)
  | 0, hL, _ => absurd hL (by decide)
  | 1, _, _ => ⟨partialLipRefinement_base hk F⟩
  | L + 2, _, hLk =>
    let ⟨P⟩ := nonempty_partialLipRefinement hk hF (L + 1) (by omega) (by omega)
    ⟨partialLipRefinement_step (by omega) (by omega) hF P⟩

/-- **Lawson–Lipshitz–Sarkar Spatial Refinement Existence Theorem** (Lawson–Lipshitz–Sarkar 2020,
Prop. 5.22): every `3`-cube coherent Burnside cube functor `F : BurnsideCubeFunctor n` admits a
`k`-dimensional homotopy-coherent spatial refinement `SpatialRefinement F k` for every
`k ≥ max 1 n`. -/
theorem nonempty_spatialRefinement {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent) {k : ℕ} (hk : max 1 n ≤ k) :
    Nonempty (SpatialRefinement F k) := by
  have hk1 : 1 ≤ k := (le_max_left 1 n).trans hk
  obtain ⟨P⟩ := nonempty_partialLipRefinement hk1 hF (max 1 n) (le_max_left 1 n) hk
  have hc_le (c : StrictChain n) : c.len ≤ max 1 n :=
    (strictChain_len_le c).trans (le_max_right 1 n)
  refine ⟨{
    boxes := fun c ↦
      { toFun := fun t ↦
          { box := fun a ↦ subBoxOfLittleBox (P.fam c (hc_le c) (cubeVal t) a)
            disjoint := fun a₁ a₂ hne hsrc ↦
              subBoxOfLittleBox_disjoint (P.disj c (hc_le c) (cubeVal t) (cubeVal_mem t)
                a₁ a₂ hne hsrc) }
        continuous_toFun := by
          obtain ⟨M, hM⟩ := P.lip c (hc_le c)
          rw [BoxMap.continuous_iff]
          intro a
          rw [SubBox.continuous_iff]
          exact ⟨(hM a).1.continuousOn.comp_continuous (continuous_cubeVal _) cubeVal_mem,
            (hM a).2.continuousOn.comp_continuous (continuous_cubeVal _) cubeVal_mem⟩ }
    boxes_eq_one := fun c i t ht ↦ by
      apply BoxMap.ext; funext a
      have hval : cubeVal t i = 1 := by simp [cubeVal, ht]
      have heq := P.eq_one c (hc_le c) i (cubeVal t) (cubeVal_mem t) hval a
      have hcast : ∀ {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
          {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} (Φ : BoxMap k (F.spanOfStrict h₁))
          (x : (F.spanOfStrict h₂).apex),
          (Φ.castEndpoints hS hT).box x = Φ.box (castApex hS.symm hT.symm x) := by
        intro _ _ _ _ hS hT _ _ _ _; subst hS hT; rfl
      refine (congrArg subBoxOfLittleBox heq).trans ?_
      symm
      refine (hcast _ _ _ _).trans ?_
      change subBoxOfLittleBox (P.fam (c.omit i) _ (cubeVal (omitCoord i t)) _) =
        subBoxOfLittleBox (P.fam (c.omit i) _ (omitCoordReal i (cubeVal t)) _)
      exact congrArg subBoxOfLittleBox (congrFun (congrArg (P.fam (c.omit i) _)
        (cubeVal_omitCoord i t)) _)
    boxes_eq_zero := fun c i t ht ↦ by
      apply BoxMap.ext; funext a
      have hval : cubeVal t i = 0 := by simp [cubeVal, ht]
      have heq := P.eq_zero c (hc_le c) i (cubeVal t) (cubeVal_mem t) hval a
      have hcast : ∀ {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
          {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} (Φ : BoxMap k (F.spanOfStrict h₁))
          (x : (F.spanOfStrict h₂).apex),
          (Φ.castEndpoints hS hT).box x = Φ.box (castApex hS.symm hT.symm x) := by
        intro _ _ _ _ hS hT _ _ _ _; subst hS hT; rfl
      refine (congrArg subBoxOfLittleBox heq).trans ((subBoxOfLittleBox_compose _ _).trans ?_)
      symm
      refine (BoxMap.transport_box _ _ _).trans ((BoxMap.comp_box _ _ _).trans ?_)
      refine congrArg₂ SubBox.comp ?_ ?_
      · refine (hcast _ _ _ _).trans ?_
        change subBoxOfLittleBox (P.fam (c.splitPrefix i) _ (cubeVal (prefixCoord i t)) _) =
          subBoxOfLittleBox (P.fam (c.splitPrefix i) _ (prefixCoordReal i (cubeVal t)) _)
        exact congrArg subBoxOfLittleBox (congrArg₂ (P.fam (c.splitPrefix i) _)
          (cubeVal_prefixCoord i t) (castApex_rfl _))
      · refine (hcast _ _ _ _).trans ?_
        change subBoxOfLittleBox (P.fam (c.splitSuffix i) _
            (cubeVal fun j ↦ suffixCoord i t (Fin.cast _ j)) _) =
          subBoxOfLittleBox (P.fam (c.splitSuffix i) _
            (fun j ↦ suffixCoordReal i (cubeVal t) (Fin.cast _ j)) _)
        exact congrArg subBoxOfLittleBox (congrFun (congrArg (P.fam (c.splitSuffix i) _)
          (funext fun _ ↦ rfl)) _) }⟩

/-- For every `3`-cube coherent Burnside cube functor `F : BurnsideCubeFunctor n` and shift `shift`,
`boxRealizationSpectrum F shift` is realized by an `(n + 2)`-dimensional Vogt homotopy colimit
spectrum `hocolimSpectrum R shift` (never the trivial fallback). -/
theorem boxRealizationSpectrum_eq_hocolimSpectrum {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent) (shift : ℕ) :
    ∃ R : SpatialRefinement F (n + 2),
      boxRealizationSpectrum F shift = hocolimSpectrum R shift := by
  have hRef : Nonempty (SpatialRefinement F (n + 2)) :=
    nonempty_spatialRefinement F hF (by omega)
  exact ⟨Classical.choice hRef, boxRealizationSpectrum_eq_hocolimSpectrum_of_nonempty F shift hRef⟩

/-! ### 4. Universal Top-Vertex Cell Separation and General `n`-Cube Non-Degeneracy -/

private def topCellBumpRaw {n k : ℕ} {F : BurnsideCubeFunctor n}
    (x₀ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier) :
    HocolimRaw F k → ℝ
  | .inl () => 0
  | .inr ⟨c, x, s, v⟩ => by
    classical
    exact if h : c.head = Finset.univ then
      if (h ▸ x.val) = x₀ then (∏ j : Fin c.arrowLen, (s j : ℝ)) * cubeBump v else 0
    else 0

private lemma prod_fin_eq_zero_of_zero {m : ℕ} (s : Fin m → unitInterval) (i : Fin m)
    (hi : s i = 0) : (∏ j : Fin m, (s j : ℝ)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma prod_fin_dropLast_of_one {m : ℕ} (hpos : 0 < m) (s : Fin m → unitInterval)
    (hs : s ⟨m - 1, by omega⟩ = 1) :
    (∏ j : Fin m, (s j : ℝ)) =
      ∏ j : Fin (m - 1), (s ⟨j.1, by have := j.2; omega⟩ : ℝ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.prod_univ_castSucc]
  have hlast : (s (Fin.last m') : ℝ) = 1 := congrArg Subtype.val hs
  rw [hlast, mul_one]
  rfl

private lemma prod_fin_omitCoord_of_one {m : ℕ} (i : Fin m) (s : Fin m → unitInterval)
    (hs : s i = 1) :
    (∏ j : Fin m, (s j : ℝ)) = ∏ j : Fin (m - 1), (omitCoord i s j : ℝ) := by
  obtain ⟨m', hm⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.2; omega⟩
  subst hm
  have hsucc : (Finset.univ.erase i).prod (fun j : Fin (m' + 1) ↦ (s j : ℝ)) =
      ∏ j : Fin (m' + 1), (s j : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (s j : ℝ)) (Finset.mem_univ i), hs]
    simp
  rw [← hsucc]
  symm
  refine Finset.prod_nbij (fun j : Fin m' ↦ i.succAbove j) (fun j _ ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ i.succAbove_right_injective h) (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · exact Finset.mem_erase.mpr ⟨i.succAbove_ne j, Finset.mem_univ _⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_univ k, rfl⟩
  · dsimp [omitCoord]
    by_cases hlt : j.1 < i.1
    · simp only [hlt, ↓reduceIte]
      have hcast : i.succAbove j = ⟨j.1, by have := j.2; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hlt)]; rfl
      rw [hcast]
    · simp only [hlt, ↓reduceIte]
      have hle : i.succAbove j = ⟨j.1 + 1, by have := j.2; omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using Nat.le_of_not_lt hlt)]
        rfl
      rw [hle]

private def topCellBump {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k)
    (x₀ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier) :
    (hocolimSpace R).carrier → ℝ :=
  Quot.lift (topCellBumpRaw x₀) (by
    intro a b hab
    cases hab with
    | boxBoundary c x s v j hj =>
      dsimp [topCellBumpRaw]
      simp [cubeBump_eq_zero_of_boundary v hj]
    | coneApex c hC x s v hs =>
      dsimp [topCellBumpRaw]
      split_ifs with h1 h2
      · rw [prod_fin_eq_zero_of_zero s _ hs, zero_mul]
      · rfl
      · rfl
    | omitLast c hpos x s v hs =>
      have hh : (c.dropLast hpos).head = c.head := c.dropLast_head hpos
      have hlen : (c.dropLast hpos).arrowLen = c.arrowLen - 1 := c.dropLast_arrowLen hpos
      dsimp [topCellBumpRaw]
      by_cases h1 : c.head = Finset.univ
      · have h1' : (c.dropLast hpos).head = Finset.univ := hh.trans h1
        have htr : (h1' ▸ (hh.symm ▸ x.val)) = (h1 ▸ x.val) := by
          have hcast : ∀ {A B C : Finset (Fin n)} (p : A = B) (q : B = C)
              (v : (F.obj (OrderDual.toDual A)).carrier), q ▸ (p ▸ v) = (p.trans q) ▸ v := by
            intro _ _ _ p q _; subst p; subst q; rfl
          exact hcast hh.symm h1' x.val
        simp only [h1, h1', ↓reduceDIte]
        by_cases hx : (h1 ▸ x.val) = x₀
        · have hx' : (h1' ▸ (hh.symm ▸ x.val)) = x₀ := htr.trans hx
          simp only [hx, hx', ↓reduceIte]
          congr 1
          rw [prod_fin_dropLast_of_one hpos s hs]
          refine Finset.prod_nbij (fun j : Fin (c.arrowLen - 1) ↦ Fin.cast hlen.symm j)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ (Fin.cast_inj _).mp h)
            (fun j _ ↦ ⟨Fin.cast hlen j, Finset.mem_univ _, by simp⟩) (fun j _ ↦ rfl)
        · have hx' : (h1' ▸ (hh.symm ▸ x.val)) ≠ x₀ := fun h ↦ hx (htr.symm.trans h)
          simp only [hx, hx', ↓reduceIte]
      · have h1' : (c.dropLast hpos).head ≠ Finset.univ := by rw [hh]; exact h1
        simp only [h1, h1', ↓reduceDIte]
    | omitMid c i hi x s v hs =>
      have hh : (c.omitMid i hi).head = c.head := c.omitMid_head i hi
      have hlen : (c.omitMid i hi).arrowLen = c.arrowLen - 1 := c.omitMid_arrowLen i hi
      dsimp [topCellBumpRaw]
      by_cases h1 : c.head = Finset.univ
      · have h1' : (c.omitMid i hi).head = Finset.univ := hh.trans h1
        have htr : (h1' ▸ (hh.symm ▸ x.val)) = (h1 ▸ x.val) := by
          have hcast : ∀ {A B C : Finset (Fin n)} (p : A = B) (q : B = C)
              (v : (F.obj (OrderDual.toDual A)).carrier), q ▸ (p ▸ v) = (p.trans q) ▸ v := by
            intro _ _ _ p q _; subst p; subst q; rfl
          exact hcast hh.symm h1' x.val
        simp only [h1, h1', ↓reduceDIte]
        by_cases hx : (h1 ▸ x.val) = x₀
        · have hx' : (h1' ▸ (hh.symm ▸ x.val)) = x₀ := htr.trans hx
          simp only [hx, hx', ↓reduceIte]
          congr 1
          rw [prod_fin_omitCoord_of_one i s hs]
          refine Finset.prod_nbij (fun j : Fin (c.arrowLen - 1) ↦ Fin.cast hlen.symm j)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ (Fin.cast_inj _).mp h)
            (fun j _ ↦ ⟨Fin.cast hlen j, Finset.mem_univ _, by simp⟩) (fun j _ ↦ by simp)
        · have hx' : (h1' ▸ (hh.symm ▸ x.val)) ≠ x₀ := fun h ↦ hx (htr.symm.trans h)
          simp only [hx, hx', ↓reduceIte]
      · have h1' : (c.omitMid i hi).head ≠ Finset.univ := by rw [hh]; exact h1
        simp only [h1, h1', ↓reduceDIte]
    | evalAtZero_mem c i hi x s v hs a hsrc hmem =>
      have hne : (c.splitSuffix i hi).head ≠ Finset.univ := by
        intro heq
        have hlt : (c.splitSuffix i hi).head ⊂ c.head := by
          change c.vert ⟨i.1 + 1 + 0, _⟩ ⊂ c.vert 0
          exact c.strictAnti (show (0 : Fin (c.vlen + 1)) < ⟨i.1 + 1 + 0, by omega⟩ from by
            simp [Fin.lt_def])
        rw [heq] at hlt
        exact (Finset.subset_univ c.head).not_ssubset hlt
      dsimp [topCellBumpRaw]
      simp only [hne, ↓reduceDIte]
      split_ifs with h1 h2
      · rw [prod_fin_eq_zero_of_zero s i hs, zero_mul]
      · rfl
      · rfl
    | evalAtZero_notMem c i hi x s v hs hnot =>
      dsimp [topCellBumpRaw]
      split_ifs with h1 h2
      · rw [prod_fin_eq_zero_of_zero s i hs, zero_mul]
      · rfl
      · rfl)

/-- For **every** cube dimension `n`, Burnside cube functor `F : BurnsideCubeFunctor n`, box
dimension `k`, spatial refinement `R : SpatialRefinement F k`, and top-vertex state `x₀`, the
center of the `Finset.univ`-cell `x₀` is distinct from the basepoint in `hocolimSpace R`. -/
theorem hocolimSpace_topCell_ne_basepoint {n k : ℕ} {F : BurnsideCubeFunctor n}
    (R : SpatialRefinement F k)
    (x₀ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₀⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠ (hocolimSpace R).basepoint := by
  intro heq
  have hval := congrArg (topCellBump R x₀) heq
  change topCellBumpRaw x₀ (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₀⟩, Fin.elim0, cubeCenter k⟩) = 0
    at hval
  dsimp only [topCellBumpRaw] at hval; simp only [cc_vertex_head, cc_vertex_arrowLen] at hval
  simp only [↓reduceDIte, ↓reduceIte] at hval
  have hval' : (∏ j : Fin 0, ((Fin.elim0 j : unitInterval) : ℝ)) * cubeBump (cubeCenter k) = 0 :=
    hval
  rw [Fin.prod_univ_zero, one_mul] at hval'
  exact (cubeBump_center_pos k).ne' hval'

/-- Distinct top-vertex states `x₁ ≠ x₂` at `Finset.univ` map to distinct points in
`hocolimSpace R` for every cube dimension `n`. -/
theorem hocolimSpace_topCell_ne_of_ne {n k : ℕ} {F : BurnsideCubeFunctor n}
    (R : SpatialRefinement F k)
    {x₁ x₂ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier} (hne : x₁ ≠ x₂) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₁⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠
    Quot.mk (HocolimRel R)
      (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₂⟩, Fin.elim0, cubeCenter k⟩) := by
  intro heq
  have hval := congrArg (topCellBump R x₁) heq
  change topCellBumpRaw x₁
      (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₁⟩, Fin.elim0, cubeCenter k⟩) =
    topCellBumpRaw x₁
      (.inr ⟨ConeChain.vertex Finset.univ, ⟨x₂⟩, Fin.elim0, cubeCenter k⟩) at hval
  dsimp only [topCellBumpRaw] at hval; simp only [cc_vertex_head, cc_vertex_arrowLen] at hval
  simp only [↓reduceDIte, ↓reduceIte, hne.symm] at hval
  have hval' : (∏ j : Fin 0, ((Fin.elim0 j : unitInterval) : ℝ)) * cubeBump (cubeCenter k) = 0 :=
    hval
  rw [Fin.prod_univ_zero, one_mul] at hval'
  exact (cubeBump_center_pos k).ne' hval'

/-- **General `n`-Cube Box Realization Non-Degeneracy**: for **every** cube dimension `n`,
`3`-cube coherent Burnside cube functor `F : BurnsideCubeFunctor n`, top-vertex state `x₀`,
shift `shift`, and spectrum level `m ≥ shift + (n + 2)`, `(boxRealizationSpectrum F shift).level m`
is nontrivial. -/
theorem boxRealizationSpectrum_topCell_nondegenerate {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent)
    (x₀ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier)
    (shift m : ℕ) (hm : shift + (n + 2) ≤ m) :
    let X := (boxRealizationSpectrum F shift).level m
    ∃ p : X.carrier, p ≠ X.basepoint := by
  obtain ⟨R, hR⟩ := boxRealizationSpectrum_eq_hocolimSpectrum F hF shift
  have hEq : (boxRealizationSpectrum F shift).level m =
      hocolimSpace (R.iterSuspend (m - (shift + (n + 2)))) := by
    rw [hR, hocolimSpectrum_level_of_ge R shift m hm]
  rw [hEq]
  exact ⟨_, hocolimSpace_topCell_ne_basepoint _ x₀⟩

/-- **General `n`-Cube Box Realization Pair-Separation**: if `F : BurnsideCubeFunctor n` is
`3`-cube coherent and has two distinct top-vertex states `x₁ ≠ x₂`, then
`(boxRealizationSpectrum F shift).level m` contains two distinct non-basepoint points for every
`m ≥ shift + (n + 2)`. -/
theorem boxRealizationSpectrum_topCell_nontrivial_of_two {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent)
    {x₁ x₂ : (F.obj (OrderDual.toDual (Finset.univ : Finset (Fin n)))).carrier} (hne : x₁ ≠ x₂)
    (shift m : ℕ) (hm : shift + (n + 2) ≤ m) :
    let X := (boxRealizationSpectrum F shift).level m
    ∃ p₁ p₂ : X.carrier, p₁ ≠ X.basepoint ∧ p₂ ≠ X.basepoint ∧ p₁ ≠ p₂ := by
  obtain ⟨R, hR⟩ := boxRealizationSpectrum_eq_hocolimSpectrum F hF shift
  have hEq : (boxRealizationSpectrum F shift).level m =
      hocolimSpace (R.iterSuspend (m - (shift + (n + 2)))) := by
    rw [hR, hocolimSpectrum_level_of_ge R shift m hm]
  rw [hEq]
  exact ⟨_, _, hocolimSpace_topCell_ne_basepoint _ x₁, hocolimSpace_topCell_ne_basepoint _ x₂,
    hocolimSpace_topCell_ne_of_ne _ hne⟩

/-! ### 5. Non-Vacuity Witnesses (`n = 1, 2, 3`) -/

example (m : ℕ) (hm : 5 ≤ m) :
    let X := (boxRealizationSpectrum (constBoolCubeFunctor 3) 0).level m
    ∃ p₁ p₂ : X.carrier, p₁ ≠ X.basepoint ∧ p₂ ≠ X.basepoint ∧ p₁ ≠ p₂ :=
  boxRealizationSpectrum_topCell_nontrivial_of_two (constBoolCubeFunctor 3)
    (constBoolCubeFunctor_isThreeCubeCoherent 3) (by decide : (false : Bool) ≠ true) 0 m (by omega)

example (m : ℕ) (hm : 4 ≤ m) :
    let X := (boxRealizationSpectrum (constBoolCubeFunctor 2) 0).level m
    ∃ p₁ p₂ : X.carrier, p₁ ≠ X.basepoint ∧ p₂ ≠ X.basepoint ∧ p₁ ≠ p₂ :=
  boxRealizationSpectrum_topCell_nontrivial_of_two (constBoolCubeFunctor 2)
    (constBoolCubeFunctor_isThreeCubeCoherent 2) (by decide : (false : Bool) ≠ true) 0 m (by omega)

end PaperLib.KhovanovHomotopy

end
