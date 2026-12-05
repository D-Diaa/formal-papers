/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.SmoothAdmissible.OrbitFiltration
public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.NumberTheory.LocalField.Topology

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Instances.Matrix

/-!
# Parabolic Bruhat Stratification, Modular Characters, and Geometric Orbit Filtrations on `GL_n(F)`

Develops the geometric foundations of the Bernstein–Zelevinsky geometric lemma for standard
parabolic subgroups `P_I, P_J ≤ GL_n(F)` over a non-archimedean local field `F`: standard
parabolics, Levis, unipotent exhaustions, and modular characters; parabolic Bruhat stratification
and Baire-category locally closed orbit homeomorphism; unimodularity of unipotent radicals
and the parabolic modular character identity; Jacquet exactness and the Bruhat–Mackey geometric
orbit filtration; plus `GL_2`/`GL_3` ground evaluations and drop-one sharpness counterexamples.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*,
  Ann. Sci. École Norm. Sup. (4) **10** (1977), 441–472 (Section 5.2). MR0579172, Zbl 0412.22015.
* J. N. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-archimedean case)*, Springer LNM **1041** (1984), 50–102.
  MR0748505, Zbl 0547.22007.
-/

public section

open Matrix Matrix.GeneralLinearGroup ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise Topology MonoidAlgebra

namespace PaperLib.RepresentationTheory.Reductive.Jacquet

/-! ### Section 1: Standard Parabolics, Levis, Exhaustions, and Modular Characters -/
section StandardParabolics

/-- Monotone block index `blockOf S i` counting cuts `k ∉ S` strictly below `i`. -/
@[expose] def blockOf {n : ℕ} (S : Finset (Fin (n - 1))) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin (n - 1) ↦ k.1 < i.1 ∧ k ∉ S).card

private lemma blockOf_lt {n : ℕ} (S : Finset (Fin (n - 1))) (i : Fin n) : blockOf S i < n :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt <| by
    rw [Finset.card_fin]
    exact Nat.sub_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0) one_pos

private lemma blockOf_mono {n : ℕ} (S : Finset (Fin (n - 1))) : Monotone (blockOf S) :=
  fun _ _ hij ↦ Finset.card_le_card fun _ hk ↦ by
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans_le hij, h2⟩

variable (F : Type*) [Field F]


private def blockDiagMat {n : ℕ} (S : Finset (Fin (n - 1))) (M : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ if blockOf S i = blockOf S j then M i j else 0

private lemma blockDiagMat_mul {n : ℕ} (S : Finset (Fin (n - 1))) {A B : Matrix (Fin n) (Fin n) F}
    (hA : A.BlockTriangular (blockOf S)) (hB : B.BlockTriangular (blockOf S)) :
    blockDiagMat F S (A * B) = blockDiagMat F S A * blockDiagMat F S B := by
  ext i j; simp only [blockDiagMat, Matrix.of_apply, Matrix.mul_apply]; split_ifs with hij
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rcases lt_trichotomy (blockOf S i) (blockOf S k) with h | h | h
      · simp [h.ne, hB (hij ▸ h)]
      · simp [h, h.symm.trans hij]
      · simp [h.ne', hA h]
  · exact (Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> grind).symm

private lemma blockDiagMat_one {n : ℕ} (S : Finset (Fin (n - 1))) :
    blockDiagMat F S (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j; simp only [blockDiagMat, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> grind


section LocalFieldData
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma isClosed_entryPred {n : ℕ} (P : Fin n → Fin n → Prop)
    (c : Fin n → Fin n → F) :
    IsClosed {g : GL (Fin n) F | ∀ i j, P i j → g.val i j = c i j} :=
  (show {g : GL (Fin n) F | ∀ i j, P i j → g.val i j = c i j} =
      ⋂ (i : Fin n) (j : Fin n) (_ : P i j), {g | g.val i j = c i j} by ext; simp) ▸
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

private noncomputable def unif : Fˣ := (TauCeti.exists_isUniformizer (K := F)).choose

private lemma unif_mem_integer : (unif F : F) ∈ 𝒪[F] :=
  let ⟨ϖ, _, hϖ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F (unif F)).mp
    (TauCeti.exists_isUniformizer (K := F)).choose_spec; hϖ ▸ ϖ.2

private noncomputable def blockShiftDiag (n : ℕ) (S : Finset (Fin (n - 1))) (m : ℕ) :
    GL (Fin n) F := TauCeti.diagGL fun i : Fin n ↦ (unif F) ^ ((blockOf S i * m : ℕ) : ℤ)

private lemma blockShiftDiag_conj_apply {n : ℕ} (S : Finset (Fin (n - 1))) (m : ℕ)
    (g : GL (Fin n) F) (i j : Fin n) :
    ((blockShiftDiag F n S m)⁻¹ * g * blockShiftDiag F n S m).val i j =
      ((unif F : F) ^ ((blockOf S j : ℤ) * m - (blockOf S i : ℤ) * m)) * g.val i j := by
  have hinv : (blockShiftDiag F n S m)⁻¹ =
      TauCeti.diagGL fun k : Fin n ↦ ((unif F) ^ ((blockOf S k * m : ℕ) : ℤ))⁻¹ :=
    (map_inv (TauCeti.diagGL (k := F) (ι := Fin n)) _).symm
  rw [Units.val_mul, Units.val_mul, hinv, blockShiftDiag, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Nat.cast_mul]
  rw [zpow_sub₀ (unif F).ne_zero, div_eq_inv_mul]; ring

private lemma locallyCompactSpace_gl (n : ℕ) : LocallyCompactSpace (GL (Fin n) F) :=
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace

private lemma secondCountable_gl (n : ℕ) : SecondCountableTopology (GL (Fin n) F) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.secondCountableTopology

/-- Canonical compact open subgroup `H ∩ GL_n(𝒪_F)` of a subgroup `H ≤ GL_n(F)`. -/
@[expose] noncomputable def stdCompactOpen {n : ℕ} (H : Subgroup (GL (Fin n) F)) :
    OpenSubgroup H := (integralOpenSubgroup F n).comap H.subtype continuous_subtype_val

private lemma mem_stdCompactOpen_iff {n : ℕ} {H : Subgroup (GL (Fin n) F)} {x : H} :
    x ∈ stdCompactOpen F H ↔ x.1 ∈ integralSubgroup (Fin n) 𝒪[F] :=
  mem_integralOpenSubgroup_iff n x.1

private lemma algModularChar_pos {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (K : OpenSubgroup H) (hK : K.IsProOrderInvertible ℚ) (g : H) :
    (0 : ℚ) < (OpenSubgroup.algModularChar K hK g : ℚ) := by
  let U := K.comap (MulAut.conj g⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj g⁻¹)
  rw [OpenSubgroup.algModularChar_apply, OpenSubgroup.algHaarVol_def]
  have hp (A B : OpenSubgroup H) (hA : A.IsProOrderInvertible ℚ) (hAB : B ≤ A) :
      (0 : ℚ) < ((B.toSubgroup.subgroupOf A.toSubgroup).index : ℚ) :=
    Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦ by
      have hu := hA.isUnit_index B hAB; rw [h0, Nat.cast_zero] at hu; exact not_isUnit_zero hu
  have hmul : (((hK.isUnit_index (K ⊓ U) inf_le_left).unit : ℚˣ) : ℚ) *
      (((hK.isUnit_index (K ⊓ U) inf_le_left).unit⁻¹ : ℚˣ) : ℚ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [(hK.isUnit_index (K ⊓ U) inf_le_left).unit_spec] at hmul
  rw [(inv_eq_of_mul_eq_one_right hmul).symm]
  exact mul_pos (hp U (K ⊓ U) (hK.conj g⁻¹) inf_le_right)
    (inv_pos.mpr (hp K (K ⊓ U) hK inf_le_left))
end LocalFieldData
end StandardParabolics

/-! ### Section 2: Weyl Double Cosets, Bruhat Stratification, and Orbit Topology -/
section BruhatStratification
/-- Minimal `(I, J)`-double-coset representative: `w` increases on `J`-blocks and `w⁻¹` on
`I`-blocks. -/
@[expose] def IsMinimalDoubleCosetRep {n : ℕ} (I J : Finset (Fin (n - 1)))
    (w : Equiv.Perm (Fin n)) : Prop :=
  (∀ a b : Fin n, blockOf J a = blockOf J b → a < b → w a < w b) ∧
    (∀ a b : Fin n, blockOf I a = blockOf I b → a < b → w.symm a < w.symm b)

/-- Finite set `W^{I, J}` of minimal `(I, J)`-double-coset representatives in `S_n`. -/
@[expose] def stdDoubleCosetReps (n : ℕ) (I J : Finset (Fin (n - 1))) :
    Finset (Equiv.Perm (Fin n)) :=
  let _ : DecidablePred (IsMinimalDoubleCosetRep I J) :=
    fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  Finset.univ.filter (IsMinimalDoubleCosetRep I J)

/-- Membership in `stdDoubleCosetReps n I J` is equivalent to `IsMinimalDoubleCosetRep I J`. -/
@[simp] theorem mem_stdDoubleCosetReps {n : ℕ} {I J : Finset (Fin (n - 1))}
    {w : Equiv.Perm (Fin n)} :
    w ∈ stdDoubleCosetReps n I J ↔ IsMinimalDoubleCosetRep I J w := by
  simp [stdDoubleCosetReps]

private def weylSub {n : ℕ} (S : Finset (Fin (n - 1))) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {u | ∀ i, blockOf S (u i) = blockOf S i}
  one_mem' _ := rfl; mul_mem' {a b} ha hb i := (ha (b i)).trans (hb i)
  inv_mem' {a} ha i := by simpa using (ha (a.symm i)).symm

private lemma eq_of_mono_card_le {α β : Type*} [LinearOrder α] [LinearOrder β] (A : Finset α)
    {f g : α → β} (hf : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → f x ≤ f y)
    (hg : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → g x ≤ g y)
    (hc : ∀ y : β, (A.filter (f · ≤ y)).card = (A.filter (g · ≤ y)).card) :
    ∀ x ∈ A, f x = g x := fun a ha ↦ by_contra fun hne ↦ by
  wlog hlt : f a < g a generalizing f g
  · exact this hg hf (fun y ↦ (hc y).symm) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact ne_of_lt (Finset.card_lt_card <| Finset.ssubset_iff_of_subset (fun x hx ↦
    let ⟨hxA, hgx⟩ := Finset.mem_filter.mp hx
    Finset.mem_filter.mpr ⟨hxA, hf x hxA a ha (le_of_lt <| by_contra fun h ↦
      not_le.mpr (LE.le.trans_lt hgx hlt) (hg a ha x hxA (not_lt.mp h)))⟩) |>.mpr
    ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩,
      fun h ↦ not_le.mpr hlt (Finset.mem_filter.mp h).2⟩) (hc (f a)).symm

private lemma exists_weylSub_strictMono {n : ℕ} (S : Finset (Fin (n - 1)))
    (f : Equiv.Perm (Fin n)) :
    ∃ u ∈ weylSub S, ∀ a b : Fin n, blockOf S a = blockOf S b → a < b →
      f (u a) < f (u b) := by
  let key : Fin n → ℕ := fun i ↦ n * blockOf S i + (f i).1; let u := Tuple.sort key
  have hmono : Monotone (key ∘ u) := Tuple.monotone_sort key
  have hinj : Function.Injective key := fun i j hij ↦ f.injective (Fin.ext <| by
    have h1 := congrArg (· % n) hij
    simp only [key, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (f _).2] at h1; exact h1)
  have huW : u ∈ weylSub S := fun i ↦ eq_of_mono_card_le Finset.univ
    (f := fun x ↦ blockOf S (u x)) (g := blockOf S)
    (fun a _ b _ hab ↦ by
      have h := hmono hab; simp only [Function.comp_apply, key] at h
      have := (f (u a)).2; have := (f (u b)).2; nlinarith)
    (fun _ _ _ _ h ↦ blockOf_mono S h)
    (fun c ↦ Finset.card_bij (fun x _ ↦ u x) (fun _ hx ↦ by simpa using hx)
      (fun _ _ _ _ h ↦ u.injective h) (fun y hy ↦ ⟨u.symm y, by simpa using hy, by simp⟩))
    i (Finset.mem_univ i)
  refine ⟨u, huW, fun a b hab hlt ↦ ?_⟩
  have hst : key (u a) < key (u b) :=
    lt_of_le_of_ne (hmono hlt.le) fun h ↦ hlt.ne (u.injective (hinj h))
  simp only [key, (huW a).trans (hab.trans (huW b).symm), Nat.add_lt_add_iff_left] at hst; exact hst

private lemma exists_minimalDoubleCosetRep {n : ℕ} (I J : Finset (Fin (n - 1)))
    (v : Equiv.Perm (Fin n)) :
    ∃ w ∈ stdDoubleCosetReps n I J, ∃ u₁ ∈ weylSub I, ∃ u₂ ∈ weylSub J,
      v = u₁ * w * u₂ := by
  obtain ⟨u₂, hu₂, hJ⟩ := exists_weylSub_strictMono J v
  obtain ⟨u₁, hu₁, hI⟩ := exists_weylSub_strictMono I (v * u₂)⁻¹
  let w : Equiv.Perm (Fin n) := u₁⁻¹ * (v * u₂)
  have hws (x) : w.symm x = (v * u₂)⁻¹ (u₁ x) := by
    change w⁻¹ x = _; simp [w, _root_.mul_inv_rev]
  refine ⟨w, mem_stdDoubleCosetReps.mpr ⟨fun a b hab hlt ↦ ?_,
    fun a b hab hlt ↦ by rw [hws, hws]; exact hI a b hab hlt⟩,
    u₁, hu₁, u₂⁻¹, inv_mem hu₂, by simp [w, mul_assoc]⟩
  have hle : blockOf I (w a) ≤ blockOf I (w b) := by
    change blockOf I (u₁⁻¹ ((v * u₂) a)) ≤ blockOf I (u₁⁻¹ ((v * u₂) b))
    rw [inv_mem hu₁ _, inv_mem hu₁ _]; exact blockOf_mono I (hJ a b hab hlt).le
  rcases eq_or_lt_of_le hle with heq | hltI
  · exact by_contra fun hge ↦ not_lt.mpr hlt.le <| by
      have := hI (w b) (w a) heq.symm
        (lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hlt.ne (w.injective h.symm))
      rwa [← hws, ← hws, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · exact by_contra fun hge ↦ not_lt.mpr (blockOf_mono I (not_lt.mp hge)) hltI

private noncomputable def lowerLeftRank {F : Type*} [Field F] {n : ℕ}
    (I J : Finset (Fin (n - 1))) (a b : ℕ) (g : GL (Fin n) F) : ℕ :=
  (g.val.submatrix (Subtype.val : {i : Fin n // a ≤ blockOf I i} → Fin n)
    (Subtype.val : {j : Fin n // blockOf J j ≤ b} → Fin n)).rank

private lemma eq_of_lowerLeftRank_eq {n : ℕ} {I J : Finset (Fin (n - 1))}
    {w₁ w₂ : Equiv.Perm (Fin n)} (h1 : IsMinimalDoubleCosetRep I J w₁)
    (h2 : IsMinimalDoubleCosetRep I J w₂)
    (hge : ∀ a b : Fin n,
      (Finset.univ.filter fun j ↦ blockOf J j ≤ b.1 ∧ a.1 ≤ blockOf I (w₁ j)).card =
      (Finset.univ.filter fun j ↦ blockOf J j ≤ b.1 ∧ a.1 ≤ blockOf I (w₂ j)).card) :
    w₁ = w₂ := by
  let L (w : Equiv.Perm (Fin n)) (a b : ℕ) :=
    (Finset.univ.filter fun j : Fin n ↦ blockOf J j ≤ b ∧ a ≤ blockOf I (w j)).card
  let L' (w : Equiv.Perm (Fin n)) (a b : ℕ) :=
    (Finset.univ.filter fun j : Fin n ↦ blockOf J j < b ∧ a ≤ blockOf I (w j)).card
  let N (w : Equiv.Perm (Fin n)) (a b : ℕ) :=
    (Finset.univ.filter fun j : Fin n ↦ blockOf J j = b ∧ blockOf I (w j) = a).card
  have hL (a b : ℕ) (hb : b < n) : L w₁ a b = L w₂ a b := by
    by_cases ha : a < n; · exact hge ⟨a, ha⟩ ⟨b, hb⟩
    have h0 (w) : L w a b = 0 := Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ by have := blockOf_lt I (w j); omega)
    rw [h0 w₁, h0 w₂]
  have hN (a b : ℕ) (hb : b < n) : N w₁ a b = N w₂ a b := by
    have hs (w) : N w a b + L w (a + 1) b + L' w a b = L w a b + L' w (a + 1) b := by
      simp only [N, L, L', Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
    have hL' (c : ℕ) : L' w₁ c b = L' w₂ c b := by
      cases b with
      | zero => simp [L']
      | succ b' => simpa [L', L, Nat.lt_succ_iff] using hL c b' (by omega)
    have := hs w₁; have := hs w₂; have := hL a b hb; have := hL (a + 1) b hb
    have := hL' a; have := hL' (a + 1); omega
  suffices ∀ k : ℕ, ∀ j : Fin n, j.1 < k → w₁ j = w₂ j by
    ext j; exact congrArg Fin.val (this n j j.2)
  intro k; induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have hblk : blockOf I (w₁ j) = blockOf I (w₂ j) := by
      have step (u v : Equiv.Perm (Fin n)) (hv : IsMinimalDoubleCosetRep I J v)
          (heqN : N u (blockOf I (u j)) (blockOf J j) = N v (blockOf I (u j)) (blockOf J j))
          (hih : ∀ x : Fin n, x.1 < k → u x = v x) (hlt : blockOf I (u j) < blockOf I (v j)) :
          False := ne_of_lt (Finset.card_lt_card <| Finset.ssubset_iff_of_subset (fun x hx ↦ by
        obtain ⟨hJx, hIx⟩ := (Finset.mem_filter.mp hx).2
        have hxj : x < j := by_contra fun hge ↦ not_lt.mpr (blockOf_mono I
          ((eq_or_lt_of_le (not_lt.mp hge)).elim (· ▸ le_rfl)
            fun lt ↦ (hv.1 j x hJx.symm lt).le)) (hIx.symm ▸ hlt)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJx,
          (hih x (by have : x.1 < j.1 := hxj; omega)).symm ▸ hIx⟩) |>.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩,
          fun h ↦ hlt.ne' (Finset.mem_filter.mp h).2.2⟩) heqN.symm
      exact le_antisymm (not_lt.mp fun h ↦ step w₂ w₁ h1 (hN _ _ (blockOf_lt J j)).symm
          (fun x hx ↦ (ih x hx).symm) h)
        (not_lt.mp fun h ↦ step w₁ w₂ h2 (hN _ _ (blockOf_lt J j)) ih h)
    have hlt_abs (u v : Equiv.Perm (Fin n)) (hv : IsMinimalDoubleCosetRep I J v)
        (hih : ∀ x : Fin n, x.1 < k → u x = v x) (hb : blockOf I (u j) = blockOf I (v j))
        (hlt : u j < v j) : False := by
      have hxj : v.symm (u j) < j := by simpa using hv.2 (u j) (v j) hb hlt
      exact hxj.ne (u.injective ((hih (v.symm (u j))
        (by have : (v.symm (u j)).1 < j.1 := hxj; omega)).trans (by simp)))
    exact le_antisymm
      (not_lt.mp fun h ↦ hlt_abs w₂ w₁ h1 (fun x hx ↦ (ih x hx).symm) hblk.symm h)
      (not_lt.mp fun h ↦ hlt_abs w₁ w₂ h2 ih hblk h)


end BruhatStratification

section BruhatOrbitTopology

private lemma isClosed_lowerLeftRank_le {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T1Space F] {n : ℕ} (I J : Finset (Fin (n - 1))) (a b r : ℕ) :
    IsClosed {g : GL (Fin n) F | lowerLeftRank I J a b g ≤ r} := by
  let R := {i : Fin n // a ≤ blockOf I i}; let C := {j : Fin n // blockOf J j ≤ b}
  let φ : GL (Fin n) F → Matrix R C F :=
    fun g ↦ g.val.submatrix (Subtype.val : R → Fin n) (Subtype.val : C → Fin n)
  have hφ : Continuous φ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ Units.continuous_val.matrix_elem i.1 j.1
  exact (Matrix.isClosed_setOfPred_rank_le (m := R) (n := C) (K := F) r).preimage hφ

section LocalFieldOrbitTopology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma t2Space_rightQuot_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Subgroup G) (hP : IsClosed (P : Set G)) :
    T2Space (Quotient (QuotientGroup.rightRel P)) := by
  let qP := Quotient.mk (QuotientGroup.rightRel P)
  have hopen : IsOpenMap qP := fun U hU ↦ isOpen_coinduced.mpr <|
    (show qP ⁻¹' (qP '' U) = ⋃ p : P, (fun g ↦ (p : G) * g) '' U by
      ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, qP]
      exact ⟨fun ⟨x, hx, he⟩ ↦
          ⟨⟨g * x⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact he)⟩,
            x, hx, inv_mul_cancel_right g x⟩,
        fun ⟨p, x, hx, he⟩ ↦ ⟨x, hx, Quotient.sound
          (QuotientGroup.rightRel_apply.mpr (by simp [← he, mul_inv_cancel_right]))⟩⟩) ▸
      isOpen_iUnion fun p ↦ (Homeomorph.mulLeft (p : G)).isOpenMap U hU
  refine ⟨fun q₁ q₂ hne ↦
    Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hne ↦ ?_) hne⟩
  have hprod : (fun x : G × G ↦ x.1 * x.2⁻¹) ⁻¹' (P : Set G)ᶜ ∈ 𝓝 (g₁, g₂) :=
    (hP.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds
      fun hp ↦ hne (Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using inv_mem hp)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hprod
  obtain ⟨V₁, hV₁U, hV₁o, hg₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂U, hV₂o, hg₂⟩ := mem_nhds_iff.mp hU₂
  exact ⟨qP '' V₁, qP '' V₂, hopen _ hV₁o, hopen _ hV₂o,
    ⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩,
    Set.disjoint_left.mpr fun _ ⟨x, hx, hxEq⟩ ⟨y, hy, hxy⟩ ↦ hU₁₂
      (Set.mk_mem_prod (hV₁U hx) (hV₂U hy))
      (QuotientGroup.rightRel_apply.mp (Quotient.exact (hxy.trans hxEq.symm)))⟩

private lemma isInducing_orbitQuotientMap_of_locallyClosed {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (P H : Subgroup G) (u : G) (hP : IsClosed (P : Set G)) (hH : IsClosed (H : Set G))
    [CompactSpace (Quotient (QuotientGroup.rightRel P))]
    (hloc : ∃ C U : Set G, IsClosed C ∧ IsOpen U ∧
      (∀ p ∈ P, ∀ g, p * g ∈ C ↔ g ∈ C) ∧
      (∀ p ∈ P, ∀ g, p * g ∈ U ↔ g ∈ U) ∧ DoubleCoset.doubleCoset u P H = C ∩ U) :
    Topology.IsInducing (Representation.orbitQuotientMap H P u) := by
  let K := Representation.orbitStabSubgroup H P u; let ι := Representation.orbitQuotientMap H P u
  let qP := Quotient.mk (QuotientGroup.rightRel P); let qK := Quotient.mk (QuotientGroup.rightRel K)
  have hqK : Continuous qK := continuous_quot_mk
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ := t2Space_rightQuot_of_isClosed P hP
  have hO_loc : IsLocallyClosed (Set.range ι) := by
    obtain ⟨C, U, hC, hU, hCi, hUi, hCU⟩ := hloc
    have hsat (S : Set G) (hS : ∀ p ∈ P, ∀ g, p * g ∈ S ↔ g ∈ S) :
        qP ⁻¹' (qP '' S) = S := Set.ext fun g ↦ ⟨fun ⟨x, hx, he⟩ ↦ by
      simpa [inv_mul_cancel_right] using
        (hS _ (QuotientGroup.rightRel_apply.mp (Quotient.exact he)) x).mpr hx,
      fun hg ↦ ⟨g, hg, rfl⟩⟩
    have hC' := hsat C hCi; have hU' := hsat U hUi
    have hCU' := hsat (C ∩ U) fun p hp g ↦ and_congr (hCi p hp g) (hUi p hp g)
    rw [Representation.range_orbitQuotientMap, show (P : Set G) * {u} * (H : Set G) = C ∩ U from
      hCU, show qP '' (C ∩ U) = (qP '' C) ∩ (qP '' U) by
        ext q; refine Quotient.inductionOn q fun g ↦ ?_
        change g ∈ qP ⁻¹' (qP '' (C ∩ U)) ↔
          g ∈ qP ⁻¹' (qP '' C) ∧ g ∈ qP ⁻¹' (qP '' U)
        rw [hC', hU', hCU']; rfl]
    exact (isClosed_coinduced.mpr (hC'.symm ▸ hC)).isLocallyClosed.inter
      (isOpen_coinduced.mpr (hU'.symm ▸ hU)).isLocallyClosed
  have _ : LocallyCompactSpace (Set.range ι) := hO_loc.locallyCompactSpace
  have _ : BaireSpace (Set.range ι) := BaireSpace.of_t2Space_locallyCompactSpace
  let f : Quotient (QuotientGroup.rightRel K) → Set.range ι := Set.rangeFactorization ι
  have hf_cont : Continuous f := (Representation.orbitQuotientMap_continuous H P u).subtype_mk _
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Representation.orbitQuotientMap_injective H P u (congrArg Subtype.val h),
      Set.rangeFactorization_surjective⟩
  let rMap (h : H) (y : Set.range ι) : Set.range ι :=
    ⟨Quotient.map' (· * h.1) (fun _ _ hab ↦ QuotientGroup.rightRel_apply.mpr <| by
        simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hab) y.1,
      let ⟨q, hq⟩ := y.2; Quotient.inductionOn q (fun x hq ↦ ⟨qK (x * h), by
        rw [← hq]; change qP (u * (x.1 * h.1)) = qP (u * x.1 * h.1); rw [mul_assoc]⟩) hq⟩
  let rHomeo (h : H) : Set.range ι ≃ₜ Set.range ι :=
    have hr (k : H) : Continuous (rMap k) :=
      ((continuous_quot_lift _ (continuous_quot_mk.comp (continuous_mul_const k.1))).comp
        continuous_subtype_val).subtype_mk _
    ⟨⟨rMap h, rMap h⁻¹,
      fun ⟨q, hq⟩ ↦ Subtype.ext <| Quotient.inductionOn q (fun g _ ↦ by
        change qP (g * h.1 * h⁻¹.1) = qP g; simp [mul_assoc]) hq,
      fun ⟨q, hq⟩ ↦ Subtype.ext <| Quotient.inductionOn q (fun g _ ↦ by
        change qP (g * h⁻¹.1 * h.1) = qP g; simp [mul_assoc]) hq⟩, hr h, hr h⁻¹⟩
  have hf_open : IsOpenMap f := fun W hW ↦ isOpen_iff_forall_mem_open.mpr <| by
    rintro _ ⟨q₀, hq₀W, rfl⟩
    refine Quotient.inductionOn q₀ (fun h₀ hq₀W ↦ ?_) hq₀W
    let U : Set H := (fun x : H ↦ x * h₀) ⁻¹' (qK ⁻¹' W)
    have hdiv : (fun p : H × H ↦ p.1 * p.2⁻¹) ⁻¹' U ∈ 𝓝 ((1 : H), (1 : H)) :=
      (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds <| by
        simpa [U] using ((hW.preimage hqK).preimage (continuous_mul_const h₀)).mem_nhds
          (show qK (1 * h₀) ∈ W by simpa using hq₀W)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hdiv
    obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := hdiv
    obtain ⟨V, hVcomp, hVnhds, hVsub⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hA₁ hA₂))
    obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense H
    let piece (d : D) : Set (Set.range ι) := f '' (qK '' ((fun x : H ↦ x * d.1) '' V))
    have hcov : (⋃ d : D, piece d) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨q, rfl⟩ := hf_bij.2 y; refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨d, ⟨v, hv, hvx⟩, hdD⟩ := hDdense.inter_open_nonempty _
        (((Homeomorph.inv H).trans (Homeomorph.mulRight x)).isOpenMap _ isOpen_interior)
        ⟨x, 1, hVnhds, by simp⟩
      exact Set.mem_iUnion.mpr ⟨⟨d, hdD⟩, qK x, ⟨x, ⟨v, interior_subset hv, by
        change v * d = x; rw [← hvx]; change v * (v⁻¹ * x) = x; group⟩, rfl⟩, rfl⟩
    have _ : Countable D := hDcnt.to_subtype; have _ : Nonempty (Set.range ι) := ⟨f (qK 1)⟩
    obtain ⟨d₀, _, hy⟩ := nonempty_interior_of_iUnion_of_closed
      (fun d : D ↦ (((hVcomp.image (continuous_mul_const d.1)).image hqK).image hf_cont).isClosed)
      hcov
    obtain ⟨_, ⟨_, ⟨v₀, hv₀V, rfl⟩, rfl⟩, rfl⟩ := interior_subset hy
    let φ := rHomeo ((v₀ * d₀.1)⁻¹ * h₀)
    have hφ (x : H) : φ (f (qK x)) = f (qK (x * ((v₀ * d₀.1)⁻¹ * h₀))) :=
      Subtype.ext (by change qP (u * x.1 * _) = qP (u * (x.1 * _)); rw [mul_assoc])
    refine ⟨φ '' interior (piece d₀), ?_, φ.isOpenMap _ isOpen_interior,
      ⟨f (qK (v₀ * d₀.1)), hy, by
        rw [hφ, show v₀ * d₀.1 * ((v₀ * d₀.1)⁻¹ * h₀) = h₀ by group]⟩⟩
    rintro _ ⟨_, hz, rfl⟩
    obtain ⟨_, ⟨_, ⟨v, hvV, rfl⟩, rfl⟩, rfl⟩ := interior_subset hz
    rw [hφ]; refine ⟨qK ((v * d₀.1) * ((v₀ * d₀.1)⁻¹ * h₀)), ?_, rfl⟩
    have hmem : (v, v₀) ∈ (fun p : H × H ↦ p.1 * p.2⁻¹) ⁻¹' U :=
      hA₁₂ (Set.mk_mem_prod (interior_subset (hVsub hvV)).1 (interior_subset (hVsub hv₀V)).2)
    simp only [Set.mem_preimage, U] at hmem
    rwa [show (v * d₀.1) * ((v₀ * d₀.1)⁻¹ * h₀) = (v * v₀⁻¹) * h₀ by group]
  rw [Topology.isInducing_iff]; ext s
  refine ⟨fun hs ↦ ?_, fun ⟨t, ht, hst⟩ ↦
    hst ▸ ht.preimage (Representation.orbitQuotientMap_continuous H P u)⟩
  obtain ⟨t, ht, htf⟩ := isOpen_induced_iff.mp (hf_open s hs)
  refine ⟨t, ht, Set.ext fun q ↦ ?_⟩; change f q ∈ Subtype.val ⁻¹' t ↔ q ∈ s
  rw [htf]; exact ⟨fun ⟨_, hq', he⟩ ↦ (hf_bij.1 he) ▸ hq', fun hq ↦ ⟨q, hq, rfl⟩⟩

end LocalFieldOrbitTopology
end BruhatOrbitTopology

/-! ### Section 3: Unimodularity and Parabolic Modular Characters -/
section ModularCharacter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]


end ModularCharacter

/-! ### Section 4: Jacquet Exactness and the Geometric Orbit Filtration -/
section GeometricOrbitFiltration


section LocalFieldFiltration
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma jacquet_step_surj_ker {M A B C T : Type*} [Group M]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup T] [Module ℂ T]
    {ρA : Representation ℂ M A} {ρB : Representation ℂ M B}
    {ρC : Representation ℂ M C} {ρT : Representation ℂ M T}
    {jA : Representation.IntertwiningMap ρA ρT} {jB : Representation.IntertwiningMap ρB ρT}
    {iAB : Representation.IntertwiningMap ρA ρB} {rBC : Representation.IntertwiningMap ρB ρC}
    (hjB : Function.Injective jB) (hcomm : ∀ q, jB (iAB q) = jA q)
    (hr : Function.Surjective rBC) (hex : Function.Exact iAB rBC) :
    ∃ ψ : Representation.IntertwiningMap jB.range.toRepresentation ρC,
      Function.Surjective ψ ∧
      ∀ x : jB.range.toSubmodule, x ∈ ψ.ker ↔ x.1 ∈ jA.range := by
  let eB : Representation.Equiv ρB jB.range.toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofBijective
        (jB.toLinearMap.codRestrict jB.range.toSubmodule fun q ↦ ⟨q, rfl⟩)
        ⟨fun _ _ h ↦ hjB (congrArg Subtype.val h),
          fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩⟩
      isIntertwining' m := LinearMap.ext fun q ↦ Subtype.ext <|
        Representation.IntertwiningMap.isIntertwining _ _ jB m q }
  refine ⟨rBC.comp eB.symm.toIntertwiningMap, hr.comp eB.symm.surjective, fun x ↦ ?_⟩
  have hx : jB (eB.symm x) = x.1 := congrArg Subtype.val (eB.apply_symm_apply x)
  change rBC (eB.symm x) = 0 ↔ x.1 ∈ jA.range; rw [hex]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, (hcomm q).symm.trans ((congrArg jB hq).trans hx)⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, hjB ((hcomm q).trans (hq.trans hx.symm))⟩⟩

private lemma jacquet_openPrefix_filtration {G M W T : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [Group M]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T] (P H : Subgroup G)
    [LocallyCompactSpace H] [CompactSpace (Quotient (QuotientGroup.rightRel P))]
    (π : (⊤ : Subgroup H) →* M) (hπ : Function.Surjective π) (δ : M →* ℂˣ)
    (N : ℕ → OpenSubgroup (Representation.unipotentRad (⊤ : Subgroup H) π))
    (hN_dir : ∀ i j, ∃ r, N i ≤ N r ∧ N j ≤ N r)
    (hN_comp : ∀ i, IsCompact (N i : Set (Representation.unipotentRad (⊤ : Subgroup H) π)))
    (hN_cov : (⋃ i, (N i : Set (Representation.unipotentRad (⊤ : Subgroup H) π))) = Set.univ)
    {τ : Representation ℂ P W} (hτ : τ.IsSmooth) {ρT : Representation ℂ M T}
    (eJac : Representation.Equiv (Representation.jacquet (⊤ : Subgroup H) π hπ δ
      ((Representation.smoothInd P τ).comp H.subtype)) ρT)
    {m : ℕ} (u : Fin m → G)
    (hopen : ∀ k : Fin (m + 1), IsOpen (⋃ (j : Fin m) (_ : j.1 < k.1),
      DoubleCoset.doubleCoset (u j) P H))
    (hcov : (⋃ j : Fin m, DoubleCoset.doubleCoset (u j) P H) = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (DoubleCoset.doubleCoset (u i) P H)
      (DoubleCoset.doubleCoset (u j) P H))
    (hind : ∀ k : Fin m, Topology.IsInducing (Representation.orbitQuotientMap H P (u k))) :
    ∃ filt : Fin (m + 1) → Subrepresentation ρT,
      (∀ k : Fin (m + 1), IsOpen (⋃ (j : Fin m) (_ : j.1 < k.1),
        DoubleCoset.doubleCoset (u j) P H)) ∧
      filt 0 = ⊥ ∧ filt (Fin.last m) = ⊤ ∧ Monotone filt ∧
      ∀ k : Fin m, ∃ ψ : Representation.IntertwiningMap (filt k.succ).toRepresentation
          (Representation.jacquet (⊤ : Subgroup H) π hπ δ
            (Representation.compactSmoothInd (Representation.orbitStabSubgroup H P (u k))
              (Representation.orbitConjRep H P (u k) τ))),
        Function.Surjective ψ ∧
        ∀ x : (filt k.succ).toSubmodule, x ∈ ψ.ker ↔ x.1 ∈ filt k.castSucc := by
  let Y (k : Fin (m + 1)) : Set G :=
    ⋃ (j : Fin m) (_ : j.1 < k.1), DoubleCoset.doubleCoset (u j) P H
  have hY_R (k) : ∀ y ∈ Y k, ∀ h ∈ H, y * h ∈ Y k := fun y hy h hh ↦
    let ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
    let ⟨p, hp, q, hq, heq⟩ := DoubleCoset.mem_doubleCoset.mp hyj
    Set.mem_iUnion₂.mpr ⟨j, hj, DoubleCoset.mem_doubleCoset.mpr
      ⟨p, hp, q * h, mul_mem hq hh, by rw [heq]; group⟩⟩
  have hY_L (k) : ∀ y ∈ Y k, ∀ p ∈ P, p * y ∈ Y k := fun y hy p hp ↦
    let ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
    let ⟨p', hp', q, hq, heq⟩ := DoubleCoset.mem_doubleCoset.mp hyj
    Set.mem_iUnion₂.mpr ⟨j, hj, DoubleCoset.mem_doubleCoset.mpr
      ⟨p * p', mul_mem hp hp', q, hq, by rw [heq]; group⟩⟩
  let S (k) := Representation.supportSubrep H P τ (Y k) (hY_R k)
  let inc {a b} (hab : a ≤ b) :
      Representation.IntertwiningMap (S a).toRepresentation (S b).toRepresentation :=
    ⟨⟨⟨fun f ↦ ⟨f.1, Representation.supportSubrep_mono H P τ (hY_R a) (hY_R b)
      (fun _ hx ↦ let ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hx
        Set.mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le hj hab, h⟩) f.2⟩,
      fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let _ : AddCommGroup (Representation.smoothIndSubmodule P τ) := inferInstance
  let _ : Module ℂ (Representation.smoothIndSubmodule P τ) := inferInstance
  let jMap (k) :=
    eJac.toIntertwiningMap.comp ((S k).subtype.jacquetMap (⊤ : Subgroup H) π hπ δ)
  have hS_sm (k) : (S k).toRepresentation.IsSmooth := Representation.isSmooth_iff.mpr fun v ↦
    let ⟨U, hU⟩ := Representation.isSmooth_iff.mp
      ((Representation.isSmooth_smoothInd P τ).comp_subtype H) v.1
    ⟨U, fun g hg ↦ Subtype.ext (hU g hg)⟩
  have hjMap_inj (k) : Function.Injective (jMap k) := eJac.injective.comp <|
    (S k).subtype.jacquetMap_injective hπ δ N hN_dir hN_comp hN_cov (hS_sm k)
      ((Representation.isSmooth_smoothInd P τ).comp_subtype H) (S k).subtype_injective
  have hjMap_inc {a b} (hab : a ≤ b) (q) :
      jMap b ((inc hab).jacquetMap (⊤ : Subgroup H) π hπ δ q) = jMap a q :=
    q.induction_on fun v ↦ congrArg eJac <| by
      simp only [Representation.IntertwiningMap.jacquetMap_mk]
      exact congrArg (Representation.Coinvariants.mk _) (by simp [inc])
  refine ⟨fun k ↦ (jMap k).range, hopen, ?_, ?_, fun a b hab _ ⟨q, hq⟩ ↦
      ⟨(inc hab).jacquetMap _ _ _ _ q, (hjMap_inc hab q).trans hq⟩, fun k ↦ ?_⟩
  · rw [← Representation.IntertwiningMap.eq_zero_iff_range_eq_bot]
    apply Representation.IntertwiningMap.ext; apply Representation.Coinvariants.hom_ext; ext f
    have h0 : f = 0 := Subtype.ext <| Subtype.ext <| funext fun g ↦ by_contra fun hg ↦ by
      obtain ⟨j, hj, _⟩ := Set.mem_iUnion₂.mp (f.2 hg); simp only [Fin.val_zero] at hj; omega
    simp [h0]
  · rw [← Representation.IntertwiningMap.surjective_iff_range_eq_top]
    have htop : Y (Fin.last m) = Set.univ := Set.eq_univ_of_forall fun g ↦
      let ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ g)
      Set.mem_iUnion₂.mpr ⟨j, j.2, hj⟩
    exact eJac.surjective.comp ((S (Fin.last m)).subtype.jacquetMap_surjective (⊤ : Subgroup H)
      π hπ δ fun f ↦ ⟨⟨f, fun _ _ ↦ htop.symm ▸ Set.mem_univ _⟩, by simp⟩)
  · have hYopen (k : Fin (m + 1)) : IsOpen (Y k) := hopen k
    have hdiff : Y k.succ \ Y k.castSucc = (P : Set G) * {u k} * (H : Set G) := by
      change Y k.succ \ Y k.castSucc = DoubleCoset.doubleCoset (u k) P H; ext g
      simp only [Set.mem_sdiff, Y, Set.mem_iUnion, Fin.val_succ, Fin.val_castSucc, not_exists]
      exact ⟨fun ⟨⟨j, hj, hgj⟩, hnot⟩ ↦
          (Fin.ext (by by_contra hne; exact hnot j (by omega) hgj) : j = k) ▸ hgj,
        fun hg ↦ ⟨⟨k, Nat.lt_succ_self _, hg⟩,
          fun j hj hgj ↦ Set.disjoint_left.mp (hdisj (Fin.ne_of_lt hj)) hgj hg⟩⟩
    let res := Representation.orbitRestriction H P τ (u k) (hY_R k.succ) (hYopen k.castSucc)
      hdiff (hind k)
    have hle : k.castSucc ≤ k.succ := Fin.le_def.mpr (Nat.le_succ k.1)
    exact jacquet_step_surj_ker (hjMap_inj k.succ) (hjMap_inc hle)
      (res.jacquetMap_surjective (⊤ : Subgroup H) π hπ δ <|
        Representation.orbitRestriction_surjective H P hτ (u k) (hYopen k.succ) (hY_L k.succ)
          (hY_R k.succ) (hYopen k.castSucc) hdiff (hind k))
      ((inc hle).jacquetMap_exact hπ δ N hN_dir hN_comp hN_cov (hS_sm k.succ)
        (Representation.isSmooth_compactSmoothInd _ _) res fun f ↦
          (Representation.mem_ker_orbitRestriction_iff H P τ (u k) (hY_R k.succ)
            (hYopen k.castSucc) hdiff (hind k) (hY_R k.castSucc) f).trans
            ⟨fun h ↦ ⟨⟨f.1, h⟩, rfl⟩, fun ⟨g, hg⟩ ↦ hg ▸ g.2⟩)
end LocalFieldFiltration
end GeometricOrbitFiltration

/-! ### Section 5: Ground Evaluations and Drop-One Sharpness Counterexamples -/
section GroundAndSharpness
/-- For `GL_2`, the Borel–Borel Bruhat decomposition has exactly `2` double cosets. -/
theorem stdDoubleCosetReps_card_gl2_borel : (stdDoubleCosetReps 2 ∅ ∅).card = 2 := by decide

/-- Explicit Bruhat double-coset counts for `GL_3`: `2`, `3`, and `6`. -/
theorem stdDoubleCosetReps_card_gl3 :
    (stdDoubleCosetReps 3 {0} {0}).card = 2 ∧ (stdDoubleCosetReps 3 {0} ∅).card = 3 ∧
    (stdDoubleCosetReps 3 ∅ ∅).card = 6 := by decide

section LocalFieldSharpness
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma valuation_unif_lt_one : valuation F (unif F : F) < 1 := by
  obtain ⟨ϖ, hϖ, hEq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F (unif F)).mp
    (TauCeti.exists_isUniformizer (K := F)).choose_spec
  refine lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).mp (unif_mem_integer F)) fun h1 ↦
    hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨(↑(unif F)⁻¹ : F),
      (Valuation.mem_integer_iff _ _).mpr
        (by rw [Units.val_inv_eq_inv_val, map_inv₀, h1, inv_one])⟩,
      Subtype.ext (by simp [hEq])⟩)
end LocalFieldSharpness
end GroundAndSharpness
end PaperLib.RepresentationTheory.Reductive.Jacquet
