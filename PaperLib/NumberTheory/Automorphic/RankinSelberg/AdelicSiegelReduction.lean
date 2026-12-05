/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicBlichfeldt

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicNilpotentSlice
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Inductive Blichfeldt–Siegel Reduction on Adelic General Linear Groups

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicBlichfeldt`,
this module establishes inductive Blichfeldt–Siegel reduction on $\mathrm{GL}_n(\mathbb{A}_F)$ with
balanced real archimedean torus representatives and unit-norm-determinant compact right factors:

1. **Inductive Blichfeldt–Siegel reduction**: `AutomorphicForm.exists_siegel_representative`.

## Main declarations

- `AutomorphicForm.exists_siegel_representative`.

## Source clarifications

None.
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix NumberField Set Topology ValuativeRel
open NumberField.AdelicTheta.Global NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section SiegelReduction

/-- Continuity of multiplication on `GL (Fin n) R` for a topological commutative ring `R`. -/
theorem continuous_mul_gl {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : ℕ} :
    Continuous (fun p : GL (Fin n) R × GL (Fin n) R ↦ p.1 * p.2) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  change Continuous fun p : GL (Fin n) R × GL (Fin n) R ↦
    ((p.1 * p.2).val, MulOpposite.op ((p.1 * p.2)⁻¹).val)
  have hv1 : Continuous (fun p : GL (Fin n) R × GL (Fin n) R ↦
      (p.1.val : Matrix (Fin n) (Fin n) R)) := Units.continuous_val.comp continuous_fst
  have hv2 : Continuous (fun p : GL (Fin n) R × GL (Fin n) R ↦
      (p.2.val : Matrix (Fin n) (Fin n) R)) := Units.continuous_val.comp continuous_snd
  have hi1 : Continuous (fun p : GL (Fin n) R × GL (Fin n) R ↦
      ((p.1⁻¹).val : Matrix (Fin n) (Fin n) R)) := Units.continuous_coe_inv.comp continuous_fst
  have hi2 : Continuous (fun p : GL (Fin n) R × GL (Fin n) R ↦
      ((p.2⁻¹).val : Matrix (Fin n) (Fin n) R)) := Units.continuous_coe_inv.comp continuous_snd
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · exact hv1.mul hv2
  · have hinv_mul : ∀ p : GL (Fin n) R × GL (Fin n) R,
        ((p.1 * p.2)⁻¹).val = (p.2⁻¹).val * (p.1⁻¹).val := fun p ↦ by
      rw [_root_.mul_inv_rev, Units.val_mul]
    simp_rw [hinv_mul]
    exact hi2.mul hi1

private def blockDiagOneMat {m : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j : Fin (m + 1) ↦
    if hi : i.1 < m then
      if hj : j.1 < m then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockDiagOneMat_one {m : ℕ} {R : Type*} [CommRing R] :
    blockDiagOneMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [blockDiagOneMat]
  simp only [Matrix.of_apply]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := m)) h))
        simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, Matrix.one_apply_ne hij]
  · simp [hi, Matrix.one_apply]

private lemma blockDiagOneMat_mul {m : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix (Fin m) (Fin m) R) :
    blockDiagOneMat (M * N) = blockDiagOneMat M * blockDiagOneMat N := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · have hsum0 : (∑ x : Fin m,
        blockDiagOneMat M (Fin.last m) x.castSucc * blockDiagOneMat N x.castSucc j) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have h0 : blockDiagOneMat M (Fin.last m) x.castSucc = 0 := by
        simp [blockDiagOneMat, (Fin.castSucc_lt_last x).ne']
      rw [h0, zero_mul]
    rw [hsum0, zero_add]
    have h1 : blockDiagOneMat M (Fin.last m) (Fin.last m) = 1 := by
      simp [blockDiagOneMat]
    rw [h1, one_mul]
    simp [blockDiagOneMat]
  · have hsum_eq : (∑ x : Fin m,
        blockDiagOneMat M i₀.castSucc x.castSucc * blockDiagOneMat N x.castSucc j) =
        ∑ x : Fin m, M i₀ x * blockDiagOneMat N x.castSucc j := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hM : blockDiagOneMat M i₀.castSucc x.castSucc = M i₀ x := by
        simp [blockDiagOneMat, i₀.isLt, x.isLt]
      rw [hM]
    have hlast0 : blockDiagOneMat M i₀.castSucc (Fin.last m) *
        blockDiagOneMat N (Fin.last m) j = 0 := by
      have h0 : blockDiagOneMat M i₀.castSucc (Fin.last m) = 0 := by
        simp [blockDiagOneMat, i₀.isLt]
      rw [h0, zero_mul]
    rw [hsum_eq, hlast0, add_zero]
    by_cases hj : j.1 < m
    · have hlhs : blockDiagOneMat (M * N) i₀.castSucc j =
          ∑ x : Fin m, M i₀ x * N x ⟨j.1, hj⟩ := by
        simp [blockDiagOneMat, i₀.isLt, hj, Matrix.mul_apply]
      rw [hlhs]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hN : blockDiagOneMat N x.castSucc j = N x ⟨j.1, hj⟩ := by
        simp [blockDiagOneMat, x.isLt, hj]
      rw [hN]
    · have hlhs : blockDiagOneMat (M * N) i₀.castSucc j = 0 := by
        simp [blockDiagOneMat, i₀.isLt, hj]
      rw [hlhs]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      have hN0 : blockDiagOneMat N x.castSucc j = 0 := by
        simp [blockDiagOneMat, x.isLt, hj]
      rw [hN0, mul_zero]

private lemma det_blockDiagOneMat {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) :
    (blockDiagOneMat M).det = M.det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (blockDiagOneMat M)]
  have hsub : (blockDiagOneMat M).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) R) := by
    refine Matrix.ext fun r s ↦ ?_
    rcases r with a | a
    · rcases s with b | b
      · simp [blockDiagOneMat, finSumFinEquiv, a.isLt, b.isLt]
      · fin_cases b
        simp [blockDiagOneMat, finSumFinEquiv, a.isLt]
    · fin_cases a
      rcases s with b | b
      · have hne : Fin.natAdd m 0 ≠ Fin.castAdd 1 b := fun h ↦ by
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [blockDiagOneMat, finSumFinEquiv, hne]
      · fin_cases b
        simp [blockDiagOneMat, finSumFinEquiv]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def blockDiagOne {m : ℕ} {R : Type*} [CommRing R] :
    GL (Fin m) R →* GL (Fin (m + 1)) R where
  toFun g :=
    { val := blockDiagOneMat g.val
      inv := blockDiagOneMat (g⁻¹).val
      val_inv := by rw [← blockDiagOneMat_mul, Units.mul_inv, blockDiagOneMat_one]
      inv_val := by rw [← blockDiagOneMat_mul, Units.inv_mul, blockDiagOneMat_one] }
  map_one' := Units.ext blockDiagOneMat_one
  map_mul' x y := Units.ext (blockDiagOneMat_mul x.val y.val)

private lemma continuous_blockDiagOne {m : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (blockDiagOne : GL (Fin m) R → GL (Fin (m + 1)) R) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  change Continuous fun g : GL (Fin m) R ↦
    (blockDiagOneMat g.val, MulOpposite.op (blockDiagOneMat (g⁻¹).val))
  have hmat_cont : Continuous (blockDiagOneMat :
      Matrix (Fin m) (Fin m) R → Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    dsimp only [blockDiagOneMat]
    simp only [Matrix.of_apply]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte]
        exact (continuous_apply (⟨j.1, hj⟩ : Fin m)).comp (continuous_apply (⟨i.1, hi⟩ : Fin m))
      · simp only [hi, hj, ↓reduceDIte]
        exact continuous_const
    · simp only [hi, ↓reduceDIte]
      exact continuous_const
  exact (hmat_cont.comp Units.continuous_val).prodMk
    (MulOpposite.continuous_op.comp (hmat_cont.comp Units.continuous_coe_inv))

private lemma unip_diag {n : ℕ} {R : Type*} [CommRing R] {u : GL (Fin n) R}
    (hu : IsUpperUnipotent u) (i : Fin n) : u.val i i = 1 :=
  ((isUpperUnipotent_iff _).mp hu).1 i

private lemma unip_low {n : ℕ} {R : Type*} [CommRing R] {u : GL (Fin n) R}
    (hu : IsUpperUnipotent u) (i j : Fin n) (hji : j < i) : u.val i j = 0 :=
  ((isUpperUnipotent_iff _).mp hu).2 i j hji

private lemma isUpperUnipotent_blockDiagOne {m : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin m) R} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent (blockDiagOne u) := by
  refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · change blockDiagOneMat u.val i i = 1
    dsimp only [blockDiagOneMat]
    by_cases hi : i.1 < m
    · simp [hi, unip_diag hu ⟨i.1, hi⟩]
    · simp [hi]
  · change blockDiagOneMat u.val i j = 0
    dsimp only [blockDiagOneMat]
    by_cases hi : i.1 < m
    · have hj : j.1 < m := lt_trans hji hi
      simp [hi, hj, unip_low hu ⟨i.1, hi⟩ ⟨j.1, hj⟩ hji]
    · simp [hi, hji.ne']

private lemma isMaxCompactAdelicGL_blockDiagOne {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {k : GL (Fin m) (AdeleRing (𝓞 F) F)} (hk : IsMaxCompactAdelicGL k) :
    IsMaxCompactAdelicGL (blockDiagOne k) := by
  have h0_inf : ∀ w : InfinitePlace F, ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := fun _ ↦ rfl
  have h1_inf : ∀ w : InfinitePlace F, ((1 : AdeleRing (𝓞 F) F).1 w) = 1 := fun _ ↦ rfl
  refine ⟨fun w ↦ ⟨fun y ↦ ?_, fun i j ↦ ?_, ?_⟩, fun v ↦ ?_⟩
  · conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hfirst : ∀ l : Fin m,
        (∑ i : Fin (m + 1), y i * ((blockDiagOne k).val i l.castSucc).1 w) =
          ∑ i : Fin m, y i.castSucc * (k.val i l).1 w := by
      intro l
      rw [Fin.sum_univ_castSucc]
      have hlast0 : y (Fin.last m) * ((blockDiagOne k).val (Fin.last m) l.castSucc).1 w = 0 := by
        have hne : Fin.last m ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
        have hb0 : (blockDiagOne k).val (Fin.last m) l.castSucc = 0 := by
          change blockDiagOneMat k.val (Fin.last m) l.castSucc = 0
          simp [blockDiagOneMat, hne]
        rw [hb0, h0_inf w, mul_zero]
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_eq : (blockDiagOne k).val i.castSucc l.castSucc = k.val i l := by
        change blockDiagOneMat k.val i.castSucc l.castSucc = k.val i l
        simp [blockDiagOneMat, i.isLt, l.isLt]
      rw [hb_eq]
    have hlast_eq : (∑ i : Fin (m + 1), y i * ((blockDiagOne k).val i (Fin.last m)).1 w) =
        y (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
      have hsum0 : (∑ i : Fin m, y i.castSucc *
          ((blockDiagOne k).val i.castSucc (Fin.last m)).1 w) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hb0 : (blockDiagOne k).val i.castSucc (Fin.last m) = 0 := by
          change blockDiagOneMat k.val i.castSucc (Fin.last m) = 0
          simp [blockDiagOneMat, i.isLt]
        rw [hb0, h0_inf w, mul_zero]
      rw [hsum0, zero_add]
      have hb1 : (blockDiagOne k).val (Fin.last m) (Fin.last m) = 1 := by
        change blockDiagOneMat k.val (Fin.last m) (Fin.last m) = 1
        simp [blockDiagOneMat]
      rw [hb1, h1_inf w, mul_one]
    have hsum_first :
        (∑ x : Fin m, ‖∑ i : Fin (m + 1), y i * ((blockDiagOne k).val i x.castSucc).1 w‖ ^ 2) =
        ∑ x : Fin m, ‖∑ i : Fin m, y i.castSucc * (k.val i x).1 w‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hfirst l]
    rw [hsum_first, hlast_eq, (hk.1 w).1 (fun i ↦ y i.castSucc)]
  · have hent : ∀ (g₀ : GL (Fin m) (AdeleRing (𝓞 F) F)),
        (∀ a b : Fin m, ‖(g₀.val a b).1 w‖ ≤ 1) →
        ‖(blockDiagOneMat g₀.val i j).1 w‖ ≤ 1 := by
      intro g₀ hg₀
      dsimp only [blockDiagOneMat]
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte]
          exact hg₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp only [hi, hj, ↓reduceDIte, h0_inf w, norm_zero, zero_le_one]
      · by_cases hij : i = j
        · subst hij
          simp only [hi, ↓reduceDIte, ↓reduceIte, h1_inf w, norm_one, le_rfl]
        · simp only [hi, hij, ↓reduceDIte, ↓reduceIte, h0_inf w, norm_zero, zero_le_one]
    exact ⟨hent k fun a b ↦ ((hk.1 w).2.1 a b).1,
      hent k⁻¹ fun a b ↦ ((hk.1 w).2.1 a b).2⟩
  · have hmat_eq : (Matrix.of fun i j : Fin (m + 1) ↦ ((blockDiagOne k).val i j).1 w) =
        blockDiagOneMat (Matrix.of fun a b : Fin m ↦ (k.val a b).1 w) := by
      refine Matrix.ext fun i j ↦ ?_
      change (blockDiagOneMat k.val i j).1 w = _
      dsimp only [blockDiagOneMat]
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · simp [hi, hj]
        · simp [hi, hj, h0_inf w]
      · by_cases hij : i = j
        · subst hij
          simp [hi, h1_inf w]
        · simp [hi, hij, h0_inf w]
    rw [hmat_eq, det_blockDiagOneMat, (hk.1 w).2.2]
  · rw [mem_localHyperspecialSubgroup_iff]
    have hkv := (mem_localHyperspecialSubgroup_iff _).mp (hk.2 v)
    have hmat_v : (adicComponentGL (m + 1) v (blockDiagOne k)).val =
        blockDiagOneMat (adicComponentGL m v k).val := by
      refine Matrix.ext fun i j ↦ ?_
      change (blockDiagOneMat k.val i j).2 v = _
      dsimp only [blockDiagOneMat]
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte]
          rfl
        · simp [hi, hj]
      · by_cases hij : i = j
        · subst hij
          simp [hi]
        · simp [hi, hij]
    rw [hmat_v]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · dsimp only [blockDiagOneMat]
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte]
          exact hkv.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp [hi, hj]
      · by_cases hij : i = j
        · subst hij
          simp [hi]
        · simp [hi, hij]
    · rw [det_blockDiagOneMat, hkv.2]

private def upperLeftUnipotent {m : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin (m + 1)) R} (hu : IsUpperUnipotent u) : GL (Fin m) R :=
  ((Matrix.isUnit_iff_isUnit_det (Matrix.of fun i j : Fin m ↦ u.val i.castSucc j.castSucc)).mpr
    (by
      have hbt : (Matrix.of fun i j : Fin m ↦ u.val i.castSucc j.castSucc).BlockTriangular id :=
        fun i j hji ↦ unip_low hu i.castSucc j.castSucc hji
      rw [Matrix.det_of_isUpperTriangular hbt]
      have h1 : (∏ i : Fin m, u.val i.castSucc i.castSucc) = 1 :=
        Finset.prod_eq_one fun i _ ↦ unip_diag hu i.castSucc
      simpa only [Matrix.of_apply, h1] using isUnit_one)).unit

private lemma upperLeftUnipotent_val_apply {m : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin (m + 1)) R} (hu : IsUpperUnipotent u) (i j : Fin m) :
    (upperLeftUnipotent hu).val i j = u.val i.castSucc j.castSucc :=
  rfl

private lemma isUpperUnipotent_upperLeft {m : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin (m + 1)) R} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent (upperLeftUnipotent hu) :=
  (isUpperUnipotent_iff _).mpr
    ⟨fun i ↦ unip_diag hu i.castSucc, fun i j hji ↦ unip_low hu i.castSucc j.castSucc hji⟩

private lemma isUpperUnipotent_twoBlock {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X : Fin r × Fin (n - r) → A) :
    IsUpperUnipotent (twoBlockUnipotentGL hr X) := by
  refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · by_cases hi : i.1 < r
    · have hnot : ¬ r ≤ i.1 := by omega
      simp [hi, hnot]
    · simp [hi]
  · by_cases hi : i.1 < r
    · have hnot : ¬ r ≤ j.1 := by omega
      simp [hji.ne', hi, hnot]
    · simp [hji.ne', hi]

private lemma exists_iwasawa_siegel (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
        ∃ (γ : GL (Fin n) F) (u : GL (Fin n) (AdeleRing (𝓞 F) F))
          (a : Fin n → IdeleGroup (𝓞 F) F) (k : GL (Fin n) (AdeleRing (𝓞 F) F)),
          IsUpperUnipotent u ∧
          IsMaxCompactAdelicGL k ∧
          g = rationalGLHom (𝓞 F) F n γ * u * diagonalGL a * k ∧
          (∀ (r : ℕ) (hr : r + 1 < n),
            c_n ≤ ((ideleNorm (a ⟨r, Nat.lt_of_succ_lt hr⟩) : ℝ≥0) : ℝ) /
              ((ideleNorm (a ⟨r + 1, hr⟩) : ℝ≥0) : ℝ)) ∧
          ∀ (hn : 1 ≤ n) (ξ : Fin n → F), ξ ≠ 0 →
            ((ideleNorm (a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) : ℝ≥0) : ℝ) ≤
              adelicRowHeight g ξ := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun g ↦ ?_⟩
    obtain ⟨u, a, k, hu, hk, hg⟩ := exists_global_iwasawa g
    refine ⟨1, u, a, k, hu, hk, ?_, fun _ hr ↦ by omega, fun hn ↦ by omega⟩
    rwa [map_one, one_mul]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, zero_lt_one, fun g ↦ ?_⟩
      obtain ⟨u, a, k, hu, hk, hg⟩ := exists_global_iwasawa g
      refine ⟨1, u, a, k, hu, hk, by rwa [map_one, one_mul], fun _ hr ↦ by omega,
        fun _ ξ hξ ↦ ?_⟩
      have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ hξ <| funext fun i ↦ by
        fin_cases i
        exact h0
      have hξ_eq : ξ = (Units.mk0 (ξ 0) hξ0 : F) • Pi.single (M := fun _ ↦ F) (Fin.last 0) 1 := by
        funext i
        fin_cases i
        simp
      rw [hξ_eq, adelicRowHeight_smul_unit, hg, adelicRowHeight_bottom_iwasawa hu hk]
      exact le_rfl
    · obtain ⟨c_m, hc_m_pos, ih_m⟩ := ih
      obtain ⟨c₂, hc₂_pos, h2x2⟩ := two_by_two_ratio_ge F
      refine ⟨min c_m c₂, lt_min hc_m_pos hc₂_pos, fun g ↦ ?_⟩
      obtain ⟨ξ_min, hξ_min_ne, _, hξ_min_le⟩ :=
        exists_min_adelicRowHeight (Nat.le_add_left 1 m) g
      obtain ⟨γ₁, hγ₁_row⟩ := exists_rationalGL_bottom_row hξ_min_ne
      let g₁ : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F (m + 1) γ₁ * g
      obtain ⟨u₁, a₁, k₁, hu₁, hk₁, hg₁⟩ := exists_global_iwasawa g₁
      let d_bot : IdeleGroup (𝓞 F) F := a₁ (Fin.last m)
      have hd_bot_eq : ((ideleNorm d_bot : ℝ≥0) : ℝ) = adelicRowHeight g ξ_min := by
        calc ((ideleNorm d_bot : ℝ≥0) : ℝ)
            = adelicRowHeight (u₁ * diagonalGL a₁ * k₁)
                (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) :=
              (adelicRowHeight_bottom_iwasawa hu₁ hk₁).symm
          _ = adelicRowHeight g₁ (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) := by rw [← hg₁]
          _ = adelicRowHeight g ξ_min := by
              rw [adelicRowHeight_rationalGL_mul, hγ₁_row]
      let u_top : GL (Fin m) (AdeleRing (𝓞 F) F) := upperLeftUnipotent hu₁
      let a_top : Fin m → IdeleGroup (𝓞 F) F := fun i ↦ a₁ i.castSucc
      obtain ⟨γ_top, u'_top, a'_top, k'_top, hu'_top, hk'_top, hg_top, hrat_top, _⟩ :=
        ih_m (u_top * diagonalGL a_top)
      let v_col : Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F :=
        fun p ↦ u₁.val p.1.castSucc (Fin.last m)
      let γ_top_ad : GL (Fin m) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F m γ_top
      let v'_col : Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F :=
        fun p ↦ ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u₁.val l.castSucc (Fin.last m)) p.1
      let γ_tot : GL (Fin (m + 1)) F := γ₁⁻¹ * blockDiagOne γ_top
      let u_tot : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) :=
        twoBlockUnipotentGL (Nat.le_succ m) v'_col * blockDiagOne u'_top
      let a_tot : Fin (m + 1) → IdeleGroup (𝓞 F) F :=
        Fin.lastCases d_bot a'_top
      let k_tot : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) :=
        blockDiagOne k'_top * k₁
      have hu_tot : IsUpperUnipotent u_tot :=
        isUpperUnipotent_mul (isUpperUnipotent_twoBlock _ _)
          (isUpperUnipotent_blockDiagOne hu'_top)
      have hk_tot : IsMaxCompactAdelicGL k_tot :=
        isMaxCompactAdelicGL_mul (isMaxCompactAdelicGL_blockDiagOne hk'_top) hk₁
      have hfac_u₁a₁ : u₁ * diagonalGL a₁ =
          rationalGLHom (𝓞 F) F (m + 1) (blockDiagOne γ_top) * u_tot * diagonalGL a_tot *
            blockDiagOne k'_top := by
        have hstep1 : u₁ * diagonalGL a₁ =
            twoBlockUnipotentGL (Nat.le_succ m) v_col *
              blockDiagOne (u_top * diagonalGL a_top) *
              diagonalGL (Fin.lastCases d_bot (1 : Fin m → IdeleGroup (𝓞 F) F)) := by
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_diagonalGL, coe_diagonalGL,
            Matrix.mul_diagonal, Matrix.mul_diagonal]
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · have hsum0 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val (Fin.last m) x.castSucc *
                    (blockDiagOne (u_top * diagonalGL a_top)).val x.castSucc (Fin.last m)) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x),
                    zero_mul]
              rw [hsum0, zero_add, unip_diag hu₁ (Fin.last m),
                unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m), Fin.lastCases_last]
              change 1 * (d_bot : AdeleRing (𝓞 F) F) =
                (1 * blockDiagOneMat _ (Fin.last m) (Fin.last m)) * (d_bot : AdeleRing (𝓞 F) F)
              simp [blockDiagOneMat]
            · rw [unip_low hu₁ (Fin.last m) j₀.castSucc (Fin.castSucc_lt_last j₀), zero_mul]
              symm
              rw [Fin.lastCases_castSucc]
              simp only [Pi.one_apply, Units.val_one, mul_one]
              have hsum0 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val (Fin.last m) x.castSucc *
                    (blockDiagOne (u_top * diagonalGL a_top)).val x.castSucc j₀.castSucc) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x),
                    zero_mul]
              rw [hsum0, zero_add]
              change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
              simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · have hsum0 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val i₀.castSucc x.castSucc *
                    (blockDiagOne (u_top * diagonalGL a_top)).val x.castSucc (Fin.last m)) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  change _ * blockDiagOneMat _ x.castSucc (Fin.last m) = 0
                  simp [blockDiagOneMat, x.isLt]
              rw [hsum0, zero_add, Fin.lastCases_last]
              have hb1 : (blockDiagOne (u_top * diagonalGL a_top)).val
                  (Fin.last m) (Fin.last m) = 1 := by
                change blockDiagOneMat _ (Fin.last m) (Fin.last m) = 1
                simp [blockDiagOneMat]
              rw [hb1]
              simp [i₀.isLt, (Fin.castSucc_lt_last i₀).ne, v_col, d_bot]
            · rw [Fin.lastCases_castSucc]
              simp only [Pi.one_apply, Units.val_one, mul_one]
              have hlast0 : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                  i₀.castSucc (Fin.last m) *
                  (blockDiagOne (u_top * diagonalGL a_top)).val (Fin.last m) j₀.castSucc = 0 := by
                change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
                simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
              rw [hlast0, add_zero, Finset.sum_eq_single i₀
                (fun x _ hx ↦ by
                  have h0 : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                      i₀.castSucc x.castSucc = 0 := by
                    have hne : i₀.castSucc ≠ x.castSucc := Fin.castSucc_inj.not.mpr hx.symm
                    simp [i₀.isLt, hne]
                  rw [h0, zero_mul])
                (fun h ↦ absurd (Finset.mem_univ i₀) h)]
              have h1 : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                  i₀.castSucc i₀.castSucc = 1 :=
                unip_diag (isUpperUnipotent_twoBlock _ _) i₀.castSucc
              rw [h1, one_mul]
              change _ = blockDiagOneMat (u_top * diagonalGL a_top).val i₀.castSucc j₀.castSucc
              simp [blockDiagOneMat, i₀.isLt, j₀.isLt, u_top, upperLeftUnipotent_val_apply,
                coe_diagonalGL, Matrix.mul_diagonal, a_top]
        have hcomm_γ : twoBlockUnipotentGL (Nat.le_succ m) v_col * blockDiagOne γ_top_ad =
            blockDiagOne γ_top_ad * twoBlockUnipotentGL (Nat.le_succ m) v'_col := by
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
            Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · have hs1 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val (Fin.last m) x.castSucc *
                    (blockDiagOne γ_top_ad).val x.castSucc (Fin.last m)) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x),
                    zero_mul]
              have hs2 : (∑ x : Fin m,
                  (blockDiagOne γ_top_ad).val (Fin.last m) x.castSucc *
                    (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val x.castSucc (Fin.last m)) =
                  0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  change blockDiagOneMat _ (Fin.last m) x.castSucc * _ = 0
                  simp [blockDiagOneMat, (Fin.castSucc_lt_last x).ne']
              rw [hs1, hs2, zero_add, zero_add,
                unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m),
                unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m)]
              simp [mul_one, one_mul]
            · have hs1 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val (Fin.last m) x.castSucc *
                    (blockDiagOne γ_top_ad).val x.castSucc j₀.castSucc) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x),
                    zero_mul]
              have hs2 : (∑ x : Fin m,
                  (blockDiagOne γ_top_ad).val (Fin.last m) x.castSucc *
                    (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val x.castSucc j₀.castSucc) =
                  0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  change blockDiagOneMat _ (Fin.last m) x.castSucc * _ = 0
                  simp [blockDiagOneMat, (Fin.castSucc_lt_last x).ne']
              rw [hs1, hs2, zero_add, zero_add,
                unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last j₀), mul_zero]
              change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
              simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · have hs1 : (∑ x : Fin m,
                  (twoBlockUnipotentGL (Nat.le_succ m) v_col).val i₀.castSucc x.castSucc *
                    (blockDiagOne γ_top_ad).val x.castSucc (Fin.last m)) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by
                  change _ * blockDiagOneMat _ x.castSucc (Fin.last m) = 0
                  simp [blockDiagOneMat, x.isLt]
              have hl2 : (blockDiagOne γ_top_ad).val i₀.castSucc (Fin.last m) *
                  (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val (Fin.last m) (Fin.last m) =
                  0 := by
                change blockDiagOneMat _ i₀.castSucc (Fin.last m) * _ = 0
                simp [blockDiagOneMat, i₀.isLt]
              rw [hs1, zero_add, hl2, add_zero]
              have hr_entry : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                  i₀.castSucc (Fin.last m) = u₁.val i₀.castSucc (Fin.last m) := by
                simp [i₀.isLt, (Fin.castSucc_lt_last i₀).ne, v_col]
              have hl_entry : (blockDiagOne γ_top_ad).val (Fin.last m) (Fin.last m) = 1 := by
                change blockDiagOneMat _ (Fin.last m) (Fin.last m) = 1
                simp [blockDiagOneMat]
              rw [hr_entry, hl_entry, mul_one]
              have hmul_inv_v : (γ_top_ad.val *ᵥ
                  ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u₁.val l.castSucc (Fin.last m))) i₀ =
                  u₁.val i₀.castSucc (Fin.last m) := by
                rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
              rw [← hmul_inv_v, Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hb : (blockDiagOne γ_top_ad).val i₀.castSucc x.castSucc = γ_top_ad.val i₀ x := by
                change blockDiagOneMat _ i₀.castSucc x.castSucc = _
                simp [blockDiagOneMat, i₀.isLt, x.isLt]
              have hv' : (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val
                  x.castSucc (Fin.last m) = v'_col (x, ⟨0, by omega⟩) := by
                simp [x.isLt, (Fin.castSucc_lt_last x).ne]
              rw [hb, hv']
            · have hl1 : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                  i₀.castSucc (Fin.last m) *
                  (blockDiagOne γ_top_ad).val (Fin.last m) j₀.castSucc = 0 := by
                change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
                simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
              have hl2 : (blockDiagOne γ_top_ad).val i₀.castSucc (Fin.last m) *
                  (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val (Fin.last m) j₀.castSucc =
                  0 := by
                change blockDiagOneMat _ i₀.castSucc (Fin.last m) * _ = 0
                simp [blockDiagOneMat, i₀.isLt]
              rw [hl1, hl2, add_zero, add_zero,
                Finset.sum_eq_single i₀ (fun x _ hx ↦ by
                  have h0 : (twoBlockUnipotentGL (Nat.le_succ m) v_col).val
                      i₀.castSucc x.castSucc = 0 := by
                    have hne : i₀.castSucc ≠ x.castSucc := Fin.castSucc_inj.not.mpr hx.symm
                    simp [i₀.isLt, hne]
                  rw [h0, zero_mul]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
                Finset.sum_eq_single j₀ (fun x _ hx ↦ by
                  have h0 : (twoBlockUnipotentGL (Nat.le_succ m) v'_col).val
                      x.castSucc j₀.castSucc = 0 := by
                    have hne : x.castSucc ≠ j₀.castSucc := Fin.castSucc_inj.not.mpr hx
                    simp [x.isLt, hne]
                  rw [h0, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j₀) h),
                unip_diag (isUpperUnipotent_twoBlock _ _) i₀.castSucc,
                unip_diag (isUpperUnipotent_twoBlock _ _) j₀.castSucc, one_mul, mul_one]
        have hrat_blk : blockDiagOne γ_top_ad =
            rationalGLHom (𝓞 F) F (m + 1) (blockDiagOne γ_top) := by
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          change blockDiagOneMat (rationalGLHom (𝓞 F) F m γ_top).val i j =
            algebraMap F (AdeleRing (𝓞 F) F) (blockDiagOneMat γ_top.val i j)
          dsimp only [blockDiagOneMat]
          simp only [Matrix.of_apply]
          by_cases hi : i.1 < m
          · by_cases hj : j.1 < m
            · simp [hi, hj, rationalGLHom_val_apply]
            · simp [hi, hj]
          · by_cases hij : i = j
            · subst hij
              simp [hi]
            · simp [hi, hij]
        have hdiag_comm : blockDiagOne (diagonalGL a'_top) *
            blockDiagOne k'_top *
            diagonalGL (Fin.lastCases d_bot (1 : Fin m → IdeleGroup (𝓞 F) F)) =
            diagonalGL a_tot * blockDiagOne k'_top := by
          rw [← map_mul blockDiagOne]
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          dsimp only [a_tot]
          rw [Units.val_mul, Units.val_mul, coe_diagonalGL, coe_diagonalGL,
            Matrix.mul_diagonal, Matrix.diagonal_mul]
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Fin.lastCases_last, Fin.lastCases_last]
              change blockDiagOneMat _ (Fin.last m) (Fin.last m) * _ =
                _ * blockDiagOneMat _ (Fin.last m) (Fin.last m)
              simp [blockDiagOneMat]
            · rw [Fin.lastCases_last, Fin.lastCases_castSucc]
              change blockDiagOneMat _ (Fin.last m) j₀.castSucc * _ =
                _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc
              simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Fin.lastCases_last, Fin.lastCases_castSucc]
              change blockDiagOneMat _ i₀.castSucc (Fin.last m) * _ =
                _ * blockDiagOneMat _ i₀.castSucc (Fin.last m)
              simp [blockDiagOneMat, i₀.isLt]
            · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
              simp only [Pi.one_apply, Units.val_one, mul_one]
              change blockDiagOneMat (diagonalGL a'_top * k'_top).val i₀.castSucc j₀.castSucc =
                (a'_top i₀ : AdeleRing (𝓞 F) F) *
                  blockDiagOneMat (k'_top).val i₀.castSucc j₀.castSucc
              simp [blockDiagOneMat, i₀.isLt, j₀.isLt, coe_diagonalGL, Matrix.diagonal_mul]
        rw [hstep1, hg_top, map_mul, map_mul, map_mul]
        calc twoBlockUnipotentGL (Nat.le_succ m) v_col *
              (blockDiagOne γ_top_ad * blockDiagOne u'_top *
                blockDiagOne (diagonalGL a'_top) * blockDiagOne k'_top) *
              diagonalGL (Fin.lastCases d_bot 1)
            = (twoBlockUnipotentGL (Nat.le_succ m) v_col * blockDiagOne γ_top_ad) *
                blockDiagOne u'_top *
                (blockDiagOne (diagonalGL a'_top) * blockDiagOne k'_top *
                  diagonalGL (Fin.lastCases d_bot 1)) := by simp only [mul_assoc]
          _ = blockDiagOne γ_top_ad * u_tot * diagonalGL a_tot * blockDiagOne k'_top := by
                rw [hcomm_γ, hdiag_comm]
                dsimp only [u_tot]
                simp only [mul_assoc]
          _ = rationalGLHom (𝓞 F) F (m + 1) (blockDiagOne γ_top) * u_tot *
                diagonalGL a_tot * blockDiagOne k'_top := by rw [hrat_blk]
      have hg_tot : g = rationalGLHom (𝓞 F) F (m + 1) γ_tot * u_tot * diagonalGL a_tot * k_tot := by
        have hg_from_g₁ : g = (rationalGLHom (𝓞 F) F (m + 1) γ₁)⁻¹ * g₁ := by
          dsimp only [g₁]
          rw [inv_mul_cancel_left]
        rw [hg_from_g₁, hg₁, hfac_u₁a₁]
        dsimp only [γ_tot, k_tot]
        rw [map_mul, map_inv]
        simp only [mul_assoc]
      have hmin_bot : ∀ (ξ : Fin (m + 1) → F), ξ ≠ 0 →
          ((ideleNorm (a_tot (Fin.last m)) : ℝ≥0) : ℝ) ≤ adelicRowHeight g ξ := by
        intro ξ hξ
        have halast : a_tot (Fin.last m) = d_bot := Fin.lastCases_last
        rw [halast, hd_bot_eq]
        exact hξ_min_le ξ hξ
      refine ⟨γ_tot, u_tot, a_tot, k_tot, hu_tot, hk_tot, hg_tot, fun r hr ↦ ?_,
        fun _ ξ hξ ↦ hmin_bot ξ hξ⟩
      by_cases hrm : r + 1 < m
      · have ha_r : a_tot ⟨r, Nat.lt_of_succ_lt hr⟩ = a'_top ⟨r, Nat.lt_of_succ_lt hrm⟩ :=
          Fin.lastCases_castSucc ⟨r, Nat.lt_of_succ_lt hrm⟩
        have ha_r1 : a_tot ⟨r + 1, hr⟩ = a'_top ⟨r + 1, hrm⟩ :=
          Fin.lastCases_castSucc ⟨r + 1, hrm⟩
        rw [ha_r, ha_r1]
        exact (min_le_left c_m c₂).trans (hrat_top r hrm)
      · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hr_eq : r = m₀ := by omega
        have h0_eq : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (m₀ + 2)) = (Fin.last m₀).castSucc :=
          Fin.ext hr_eq
        have h1_eq : (⟨r + 1, hr⟩ : Fin (m₀ + 2)) = Fin.last (m₀ + 1) :=
          Fin.ext (congrArg (· + 1) hr_eq)
        rw [h0_eq, h1_eq]
        refine (min_le_right c_m c₂).trans ?_
        refine h2x2 (u_tot.val (Fin.last m₀).castSucc (Fin.last (m₀ + 1)))
          (a_tot (Fin.last m₀).castSucc) (a_tot (Fin.last (m₀ + 1))) fun η hη ↦ ?_
        rw [← adelicRowHeight_lastTwo_upperUnipotent hu_tot a_tot η]
        let ι₂ : Fin (m₀ + 2) → F := fun i ↦
          if i = (Fin.last m₀).castSucc then η 0
          else if i = Fin.last (m₀ + 1) then η 1
          else 0
        have hι₂_ne : ι₂ ≠ 0 := by
          intro h0
          apply hη
          funext l
          fin_cases l
          · simpa [ι₂] using congrFun h0 (Fin.last m₀).castSucc
          · have hne_l : (Fin.last (m₀ + 1) : Fin (m₀ + 2)) ≠ (Fin.last m₀).castSucc :=
              (Fin.castSucc_lt_last (Fin.last m₀)).ne'
            simpa [ι₂, hne_l] using congrFun h0 (Fin.last (m₀ + 1))
        have hι₂_γ : ι₂ ᵥ* (γ_tot⁻¹).val ≠ 0 := by
          intro h0
          apply hι₂_ne
          calc ι₂ = (ι₂ ᵥ* (γ_tot⁻¹).val) ᵥ* γ_tot.val := by
                rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
            _ = 0 := by rw [h0, Matrix.zero_vecMul]
        calc ((ideleNorm (a_tot (Fin.last (m₀ + 1))) : ℝ≥0) : ℝ)
            ≤ adelicRowHeight g (ι₂ ᵥ* (γ_tot⁻¹).val) := hmin_bot _ hι₂_γ
          _ = adelicRowHeight (rationalGLHom (𝓞 F) F (m₀ + 2) γ_tot⁻¹ * g) ι₂ :=
              (adelicRowHeight_rationalGL_mul _ _ _).symm
          _ = adelicRowHeight (u_tot * diagonalGL a_tot * k_tot) ι₂ := by
              congr 1
              rw [hg_tot, map_inv]
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = adelicRowHeight (u_tot * diagonalGL a_tot) ι₂ :=
              adelicRowHeight_mul_maxCompact _ hk_tot ι₂

private lemma exists_compact_adelic_add_fundDom (F : Type*) [Field F] [NumberField F] :
    ∃ K_add : Set (AdeleRing (𝓞 F) F),
      IsCompact K_add ∧
      ∀ z : AdeleRing (𝓞 F) F, ∃ q : F, z - algebraMap F (AdeleRing (𝓞 F) F) q ∈ K_add := by
  let q_mk : AdeleRing (𝓞 F) F → AdelicAddQuotient F := QuotientAddGroup.mk
  have hq_open : IsOpenMap q_mk := QuotientAddGroup.isOpenMap_coe
  have hloc : ∀ y : AdelicAddQuotient F,
      ∃ V : Set (AdeleRing (𝓞 F) F), IsCompact V ∧ y ∈ q_mk '' interior V := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds x
    exact ⟨V, hV_comp, x, mem_interior_iff_mem_nhds.mpr hV_nhds, rfl⟩
  choose V_y hV_comp hy_mem using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ q_mk '' interior (V_y y))
    (fun _ ↦ hq_open _ isOpen_interior)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hy_mem y⟩)
  let K_add : Set (AdeleRing (𝓞 F) F) := ⋃ y ∈ t, V_y y
  refine ⟨K_add, t.finite_toSet.isCompact_biUnion fun y _ ↦ hV_comp y, fun z ↦ ?_⟩
  obtain ⟨y, hyt, w, hw_int, hqw⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (q_mk z)))
  have hw_K : w ∈ K_add := Set.mem_biUnion hyt (interior_subset hw_int)
  have hrel : -w + z ∈ AdeleRing.principalSubgroup (𝓞 F) F := QuotientAddGroup.eq.mp hqw
  obtain ⟨q, hq_eq⟩ := hrel
  refine ⟨q, ?_⟩
  have heq : z - algebraMap F (AdeleRing (𝓞 F) F) q = w := by
    have hq' : algebraMap F (AdeleRing (𝓞 F) F) q = -w + z := hq_eq
    rw [hq']
    abel
  rwa [heq]

private lemma continuous_build_unipotent (m : ℕ) {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous (fun p : (Fin m × Fin (m + 1 - m) → R) × GL (Fin m) R ↦
      twoBlockUnipotentGL (Nat.le_succ m) p.1 * blockDiagOne p.2) :=
  (continuous_mul_gl (R := R) (n := m + 1)).comp
    (((continuous_twoBlockUnipotentGL (Nat.le_succ m)
      (A := R)).comp continuous_fst).prodMk
      ((continuous_blockDiagOne (m := m) (R := R)).comp continuous_snd))

private lemma unipotent_split_lastCol {m : ℕ} {A : Type*} [CommRing A]
    {u : GL (Fin (m + 1)) A} (hu : IsUpperUnipotent u) :
    u = twoBlockUnipotentGL (Nat.le_succ m) (fun p ↦ u.val p.1.castSucc (Fin.last m)) *
      blockDiagOne (upperLeftUnipotent hu) := by
  let u_top : GL (Fin m) A := upperLeftUnipotent hu
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hs0 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val (Fin.last m) x.castSucc *
          (blockDiagOne u_top).val x.castSucc (Fin.last m)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x), zero_mul]
      rw [hs0, zero_add, unip_diag hu (Fin.last m),
        unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m), one_mul]
      change 1 = blockDiagOneMat u_top.val (Fin.last m) (Fin.last m)
      simp [blockDiagOneMat]
    · rw [unip_low hu (Fin.last m) j₀.castSucc (Fin.castSucc_lt_last j₀)]
      symm
      have hs0 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val (Fin.last m) x.castSucc *
          (blockDiagOne u_top).val x.castSucc j₀.castSucc) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x), zero_mul]
      rw [hs0, zero_add]
      change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
      simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hs0 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc x.castSucc *
          (blockDiagOne u_top).val x.castSucc (Fin.last m)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change _ * blockDiagOneMat _ x.castSucc (Fin.last m) = 0
          simp [blockDiagOneMat, x.isLt]
      rw [hs0, zero_add]
      have hb1 : (blockDiagOne u_top).val (Fin.last m) (Fin.last m) = 1 := by
        change blockDiagOneMat _ (Fin.last m) (Fin.last m) = 1
        simp [blockDiagOneMat]
      rw [hb1, mul_one]
      simp [i₀.isLt, (Fin.castSucc_lt_last i₀).ne]
    · have hl0 : (twoBlockUnipotentGL (Nat.le_succ m)
          (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc (Fin.last m) *
          (blockDiagOne u_top).val (Fin.last m) j₀.castSucc = 0 := by
        change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
        simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
      rw [hl0, add_zero, Finset.sum_eq_single i₀ (fun x _ hx ↦ by
          have h0 : (twoBlockUnipotentGL (Nat.le_succ m)
              (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc x.castSucc = 0 := by
            have hne : i₀.castSucc ≠ x.castSucc := Fin.castSucc_inj.not.mpr hx.symm
            simp [i₀.isLt, hne]
          rw [h0, zero_mul]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
        unip_diag (isUpperUnipotent_twoBlock _ _) i₀.castSucc, one_mul]
      change _ = blockDiagOneMat u_top.val i₀.castSucc j₀.castSucc
      simp [blockDiagOneMat, i₀.isLt, j₀.isLt, u_top, upperLeftUnipotent_val_apply]

private lemma twoBlockUnipotent_mul_blockDiagOne (m : ℕ) {A : Type*} [CommRing A]
    (u : GL (Fin (m + 1)) A) (γ_top_ad : GL (Fin m) A) :
    twoBlockUnipotentGL (Nat.le_succ m) (fun p ↦ u.val p.1.castSucc (Fin.last m)) *
        blockDiagOne γ_top_ad =
      blockDiagOne γ_top_ad * twoBlockUnipotentGL (Nat.le_succ m)
        (fun p ↦ ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u.val l.castSucc (Fin.last m)) p.1) := by
  let y_ad : Fin m × Fin (m + 1 - m) → A :=
    fun p ↦ ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u.val l.castSucc (Fin.last m)) p.1
  change twoBlockUnipotentGL (Nat.le_succ m) (fun p ↦ u.val p.1.castSucc (Fin.last m)) *
      blockDiagOne γ_top_ad =
    blockDiagOne γ_top_ad * twoBlockUnipotentGL (Nat.le_succ m) y_ad
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hs1 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val (Fin.last m) x.castSucc *
            (blockDiagOne γ_top_ad).val x.castSucc (Fin.last m)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x), zero_mul]
      have hs2 : (∑ x : Fin m,
          (blockDiagOne γ_top_ad).val (Fin.last m) x.castSucc *
            (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val x.castSucc (Fin.last m)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change blockDiagOneMat _ (Fin.last m) x.castSucc * _ = 0
          simp [blockDiagOneMat, (Fin.castSucc_lt_last x).ne']
      rw [hs1, hs2, zero_add, zero_add,
        unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m),
        unip_diag (isUpperUnipotent_twoBlock _ _) (Fin.last m)]
      simp [mul_one, one_mul]
    · have hs1 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val (Fin.last m) x.castSucc *
            (blockDiagOne γ_top_ad).val x.castSucc j₀.castSucc) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last x), zero_mul]
      have hs2 : (∑ x : Fin m,
          (blockDiagOne γ_top_ad).val (Fin.last m) x.castSucc *
            (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val x.castSucc j₀.castSucc) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change blockDiagOneMat _ (Fin.last m) x.castSucc * _ = 0
          simp [blockDiagOneMat, (Fin.castSucc_lt_last x).ne']
      rw [hs1, hs2, zero_add, zero_add,
        unip_low (isUpperUnipotent_twoBlock _ _) _ _ (Fin.castSucc_lt_last j₀), mul_zero]
      change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
      simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hs1 : (∑ x : Fin m,
          (twoBlockUnipotentGL (Nat.le_succ m)
            (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc x.castSucc *
            (blockDiagOne γ_top_ad).val x.castSucc (Fin.last m)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change _ * blockDiagOneMat _ x.castSucc (Fin.last m) = 0
          simp [blockDiagOneMat, x.isLt]
      have hl2 : (blockDiagOne γ_top_ad).val i₀.castSucc (Fin.last m) *
          (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val (Fin.last m) (Fin.last m) = 0 := by
        change blockDiagOneMat _ i₀.castSucc (Fin.last m) * _ = 0
        simp [blockDiagOneMat, i₀.isLt]
      rw [hs1, zero_add, hl2, add_zero]
      have hr_entry : (twoBlockUnipotentGL (Nat.le_succ m)
          (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc (Fin.last m) =
          u.val i₀.castSucc (Fin.last m) := by
        simp [i₀.isLt, (Fin.castSucc_lt_last i₀).ne]
      have hl_entry : (blockDiagOne γ_top_ad).val (Fin.last m) (Fin.last m) = 1 := by
        change blockDiagOneMat _ (Fin.last m) (Fin.last m) = 1
        simp [blockDiagOneMat]
      rw [hr_entry, hl_entry, mul_one]
      have hmul_inv_v : (γ_top_ad.val *ᵥ
          ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u.val l.castSucc (Fin.last m))) i₀ =
          u.val i₀.castSucc (Fin.last m) := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← hmul_inv_v, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hb : (blockDiagOne γ_top_ad).val i₀.castSucc x.castSucc = γ_top_ad.val i₀ x := by
        change blockDiagOneMat _ i₀.castSucc x.castSucc = _
        simp [blockDiagOneMat, i₀.isLt, x.isLt]
      have hv' : (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val
          x.castSucc (Fin.last m) = y_ad (x, ⟨0, by omega⟩) := by
        simp [x.isLt, (Fin.castSucc_lt_last x).ne]
      rw [hb, hv']
    · have hl1 : (twoBlockUnipotentGL (Nat.le_succ m)
          (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc (Fin.last m) *
          (blockDiagOne γ_top_ad).val (Fin.last m) j₀.castSucc = 0 := by
        change _ * blockDiagOneMat _ (Fin.last m) j₀.castSucc = 0
        simp [blockDiagOneMat, (Fin.castSucc_lt_last j₀).ne']
      have hl2 : (blockDiagOne γ_top_ad).val i₀.castSucc (Fin.last m) *
          (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val (Fin.last m) j₀.castSucc = 0 := by
        change blockDiagOneMat _ i₀.castSucc (Fin.last m) * _ = 0
        simp [blockDiagOneMat, i₀.isLt]
      rw [hl1, hl2, add_zero, add_zero,
        Finset.sum_eq_single i₀ (fun x _ hx ↦ by
          have h0 : (twoBlockUnipotentGL (Nat.le_succ m)
              (fun p ↦ u.val p.1.castSucc (Fin.last m))).val i₀.castSucc x.castSucc = 0 := by
            have hne : i₀.castSucc ≠ x.castSucc := Fin.castSucc_inj.not.mpr hx.symm
            simp [i₀.isLt, hne]
          rw [h0, zero_mul]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
        Finset.sum_eq_single j₀ (fun x _ hx ↦ by
          have h0 : (twoBlockUnipotentGL (Nat.le_succ m) y_ad).val
              x.castSucc j₀.castSucc = 0 := by
            have hne : x.castSucc ≠ j₀.castSucc := Fin.castSucc_inj.not.mpr hx
            simp [x.isLt, hne]
          rw [h0, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j₀) h),
        unip_diag (isUpperUnipotent_twoBlock _ _) i₀.castSucc,
        unip_diag (isUpperUnipotent_twoBlock _ _) j₀.castSucc, one_mul, mul_one]

private lemma exists_compact_unipotent_fundDom (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ Ω_U : Set (GL (Fin n) (AdeleRing (𝓞 F) F)),
      IsCompact Ω_U ∧
      (∀ u ∈ Ω_U, IsUpperUnipotent u) ∧
      ∀ u : GL (Fin n) (AdeleRing (𝓞 F) F), IsUpperUnipotent u →
        ∃ (γ_u : GL (Fin n) F) (u_red : GL (Fin n) (AdeleRing (𝓞 F) F)),
          IsUpperUnipotent γ_u ∧ u_red ∈ Ω_U ∧
          u = rationalGLHom (𝓞 F) F n γ_u * u_red := by
  obtain ⟨K_add, hK_comp, hK_cov⟩ := exists_compact_adelic_add_fundDom F
  induction n with
  | zero =>
    refine ⟨{1}, isCompact_singleton,
      fun u hu ↦ Set.mem_singleton_iff.mp hu ▸ isUpperUnipotent_one,
      fun u _ ↦ ⟨1, 1, isUpperUnipotent_one, Set.mem_singleton 1, ?_⟩⟩
    apply Units.ext
    refine Matrix.ext fun i ↦ Fin.elim0 i
  | succ m ih =>
    obtain ⟨Ω_m, hΩ_m_comp, hΩ_m_unip, ih_m⟩ := ih
    let W_col : Set (Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F) :=
      Set.univ.pi fun _ ↦ K_add
    have hW_col_comp : IsCompact W_col := isCompact_univ_pi fun _ ↦ hK_comp
    let build_u : (Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F) ×
        GL (Fin m) (AdeleRing (𝓞 F) F) → GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) :=
      fun p ↦ twoBlockUnipotentGL (Nat.le_succ m) p.1 * blockDiagOne p.2
    have hbuild_cont : Continuous build_u := continuous_build_unipotent m
    let Ω_next : Set (GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)) :=
      build_u '' (W_col ×ˢ Ω_m)
    refine ⟨Ω_next, (hW_col_comp.prod hΩ_m_comp).image hbuild_cont, ?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨⟨w, u₀⟩, ⟨_, hu₀⟩, rfl⟩
      exact isUpperUnipotent_mul (isUpperUnipotent_twoBlock _ _)
        (isUpperUnipotent_blockDiagOne (hΩ_m_unip u₀ hu₀))
    · let u_top : GL (Fin m) (AdeleRing (𝓞 F) F) := upperLeftUnipotent hu
      obtain ⟨γ_top, u₀_red, hγ_top_unip, hu₀_mem, hu_top_eq⟩ :=
        ih_m u_top (isUpperUnipotent_upperLeft hu)
      let γ_top_ad : GL (Fin m) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F m γ_top
      let y_ad : Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F :=
        fun p ↦ ((γ_top_ad⁻¹).val *ᵥ fun l : Fin m ↦ u.val l.castSucc (Fin.last m)) p.1
      choose q_col hq_col using fun p ↦ hK_cov (y_ad p)
      let w_col : Fin m × Fin (m + 1 - m) → AdeleRing (𝓞 F) F :=
        fun p ↦ y_ad p - algebraMap F (AdeleRing (𝓞 F) F) (q_col p)
      have hw_mem : w_col ∈ W_col := fun p _ ↦ hq_col p
      let γ_u : GL (Fin (m + 1)) F :=
        blockDiagOne γ_top * twoBlockUnipotentGL (Nat.le_succ m) q_col
      let u_red : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) :=
        build_u (w_col, u₀_red)
      have hγ_u_unip : IsUpperUnipotent γ_u :=
        isUpperUnipotent_mul (isUpperUnipotent_blockDiagOne hγ_top_unip)
          (isUpperUnipotent_twoBlock _ _)
      refine ⟨γ_u, u_red, hγ_u_unip, ⟨(w_col, u₀_red), ⟨hw_mem, hu₀_mem⟩, rfl⟩, ?_⟩
      have hsplit_u : u =
          twoBlockUnipotentGL (Nat.le_succ m) (fun p ↦ u.val p.1.castSucc (Fin.last m)) *
            blockDiagOne u_top := unipotent_split_lastCol hu
      have hcomm_γ : twoBlockUnipotentGL (Nat.le_succ m)
          (fun p ↦ u.val p.1.castSucc (Fin.last m)) * blockDiagOne γ_top_ad =
          blockDiagOne γ_top_ad * twoBlockUnipotentGL (Nat.le_succ m) y_ad :=
        twoBlockUnipotent_mul_blockDiagOne m u γ_top_ad
      have hy_split : twoBlockUnipotentGL (Nat.le_succ m) y_ad =
          rationalGLHom (𝓞 F) F (m + 1) (twoBlockUnipotentGL (Nat.le_succ m) q_col) *
            twoBlockUnipotentGL (Nat.le_succ m) w_col := by
        have hsum_y : y_ad = (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_col p)) + w_col := by
          funext p
          dsimp only [w_col]
          simp
        rw [hsum_y, twoBlockUnipotentGL_add]
        congr 1
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [rationalGLHom_val_apply, twoBlockUnipotentGL_val_apply, twoBlockUnipotentGL_val_apply,
          map_add]
        congr 1
        · by_cases hij : i = j
          · subst hij
            simp
          · simp [hij]
        · by_cases hi : i.1 < m
          · by_cases hj : m ≤ j.1
            · simp [hi, hj]
            · simp [hi, hj]
          · simp [hi]
      have hrat_blk : blockDiagOne γ_top_ad =
          rationalGLHom (𝓞 F) F (m + 1) (blockDiagOne γ_top) := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        change blockDiagOneMat (rationalGLHom (𝓞 F) F m γ_top).val i j =
          algebraMap F (AdeleRing (𝓞 F) F) (blockDiagOneMat γ_top.val i j)
        dsimp only [blockDiagOneMat]
        simp only [Matrix.of_apply]
        by_cases hi : i.1 < m
        · by_cases hj : j.1 < m
          · simp [hi, hj, rationalGLHom_val_apply]
          · simp [hi, hj]
        · by_cases hij : i = j
          · subst hij
            simp [hi]
          · simp [hi, hij]
      rw [hsplit_u, hu_top_eq, map_mul, ← mul_assoc, hcomm_γ, hy_split, hrat_blk]
      dsimp only [γ_u, u_red, build_u]
      rw [map_mul]
      simp only [mul_assoc]

/-- **Inductive Blichfeldt–Siegel Reduction**: there exist $c_{F, n} > 0$ and compact subsets
$\Omega_U, \Omega_K \subseteq \mathrm{GL}_n(\mathbb{A}_F)$ (with $\Omega_U \subseteq
U_n(\mathbb{A}_F)$ and $\|\det k\|_{\mathbb{A}_F} = 1$ on $\Omega_K$) such that every
$g \in \mathrm{GL}_n(\mathbb{A}_F)$ factors as $g = \gamma\,u\,a_F(t)\,k$ with $t_r / t_{r + 1} \ge
c_{F, n}$, $\inf_{\xi \ne 0} H_g(\xi) = t_n$, and $\mathcal{M}_n(g) = (t_1 \cdots t_n)^{1 / n} /
t_n$. -/
theorem exists_siegel_representative (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ (c_n : ℝ) (Ω_U Ω_K : Set (GL (Fin n) (AdeleRing (𝓞 F) F))),
      0 < c_n ∧
      IsCompact Ω_U ∧
      IsCompact Ω_K ∧
      (∀ u ∈ Ω_U, IsUpperUnipotent u) ∧
      (∀ k ∈ Ω_K, ideleNorm (Matrix.GeneralLinearGroup.det k) = 1) ∧
      ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
        ∃ (γ : GL (Fin n) F) (u : GL (Fin n) (AdeleRing (𝓞 F) F))
          (t : Fin n → ℝ≥0ˣ) (k : GL (Fin n) (AdeleRing (𝓞 F) F)),
          u ∈ Ω_U ∧
          k ∈ Ω_K ∧
          g = rationalGLHom (𝓞 F) F n γ * u * realArchDiagGL t * k ∧
          (∀ (r : ℕ) (hr : r + 1 < n),
            c_n ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ)) ∧
          (∀ hn : 1 ≤ n,
            sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} =
              ((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ) ∧
            mahlerHeight g =
              (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹) /
                ((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ)) := by
  obtain ⟨c_n, hc_pos, h_iw⟩ := exists_iwasawa_siegel F n
  obtain ⟨W₁, hW₁_comp, hW₁_norm, hW₁_fac⟩ := exists_compact_normOne_idele F
  obtain ⟨Ω_U, hΩ_U_comp, hΩ_U_unip, hΩ_U_red⟩ := exists_compact_unipotent_fundDom F n
  let W_vec : Set (Fin n → IdeleGroup (𝓞 F) F) := Set.univ.pi fun _ ↦ W₁
  have hW_vec_comp : IsCompact W_vec := isCompact_univ_pi fun _ ↦ hW₁_comp
  let K_set : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := {k | IsMaxCompactAdelicGL k}
  have hK_comp : IsCompact K_set := isCompact_maxCompactAdelicGL F n
  let build_k : (Fin n → IdeleGroup (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F) →
      GL (Fin n) (AdeleRing (𝓞 F) F) :=
    fun p ↦ diagonalGL p.1 * p.2
  have hbuild_k_cont : Continuous build_k :=
    (continuous_diagonalGL.comp continuous_fst).mul continuous_snd
  let Ω_K : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := build_k '' (W_vec ×ˢ K_set)
  have hΩ_K_det : ∀ k ∈ Ω_K, ideleNorm (Matrix.GeneralLinearGroup.det k) = 1 := by
    rintro _ ⟨⟨ε, k₀⟩, ⟨hε, hk₀⟩, rfl⟩
    dsimp only [build_k]
    have hdet_ε : Matrix.GeneralLinearGroup.det (diagonalGL ε) = ∏ i : Fin n, ε i := by
      apply Units.ext
      change (diagonalGL ε).val.det =
        (Units.coeHom (AdeleRing (𝓞 F) F)) (∏ i : Fin n, ε i)
      rw [coe_diagonalGL, Matrix.det_diagonal, map_prod]
      rfl
    rw [map_mul, map_mul, hdet_ε, map_prod, ideleNorm_det_of_isMaxCompact hk₀, mul_one]
    exact Finset.prod_eq_one fun i _ ↦ hW₁_norm (ε i) (hε i (Set.mem_univ i))
  refine ⟨c_n, Ω_U, Ω_K, hc_pos, hΩ_U_comp, (hW_vec_comp.prod hK_comp).image hbuild_k_cont,
    hΩ_U_unip, hΩ_K_det, fun g ↦ ?_⟩
  obtain ⟨γ₀, u₀, a, k₀, hu₀, hk₀, hg₀, hrat_a, hmin_a⟩ := h_iw g
  let t : Fin n → ℝ≥0ˣ := fun i ↦ ideleNorm (a i)
  choose q_vec ε_vec hε_mem ha_fac using fun i : Fin n ↦ hW₁_fac (a i)
  let D_q : GL (Fin n) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F n (diagonalGL q_vec)
  let u₁ : GL (Fin n) (AdeleRing (𝓞 F) F) := D_q⁻¹ * u₀ * D_q
  have hu₁ : IsUpperUnipotent u₁ := by
    have hDq_val : D_q.val =
        Matrix.diagonal fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_vec i : F) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [D_q, coe_diagonalGL, rationalGLHom_val_apply]
      · simp [D_q, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij, rationalGLHom_val_apply]
    have hDqi_val : (D_q⁻¹).val =
        Matrix.diagonal fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) ((q_vec i)⁻¹ : Fˣ) := by
      have hinv : D_q⁻¹ = rationalGLHom (𝓞 F) F n (diagonalGL fun i ↦ (q_vec i)⁻¹) := by
        rw [← map_inv]
        congr 1
        have hm : diagonalGL q_vec * diagonalGL (fun i ↦ (q_vec i)⁻¹) = 1 := by
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        exact inv_eq_of_mul_eq_one_right hm
      rw [hinv]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [coe_diagonalGL, rationalGLHom_val_apply]
      · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij, rationalGLHom_val_apply]
    refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
    · dsimp only [u₁]
      rw [Units.val_mul, Units.val_mul, hDqi_val, hDq_val, Matrix.mul_diagonal,
        Matrix.diagonal_mul, unip_diag hu₀ i, mul_one, ← map_mul, Units.inv_mul, map_one]
    · dsimp only [u₁]
      rw [Units.val_mul, Units.val_mul, hDqi_val, hDq_val, Matrix.mul_diagonal,
        Matrix.diagonal_mul, unip_low hu₀ i j hji, mul_zero, zero_mul]
  obtain ⟨γ_u, u_red, _, hu_red_mem, hu₁_eq⟩ := hΩ_U_red u₁ hu₁
  let γ_final : GL (Fin n) F := γ₀ * diagonalGL q_vec * γ_u
  let k_final : GL (Fin n) (AdeleRing (𝓞 F) F) := build_k (ε_vec, k₀)
  have hk_final_mem : k_final ∈ Ω_K := ⟨(ε_vec, k₀), ⟨fun i _ ↦ hε_mem i, hk₀⟩, rfl⟩
  have hdiag_a : diagonalGL a = D_q * realArchDiagGL t * diagonalGL ε_vec := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul, Units.val_mul]
    by_cases hij : i = j
    · subst hij
      have hDq_ii : D_q.val i i = (IdeleGroup.unitEmbedding (𝓞 F) F (q_vec i) :
          AdeleRing (𝓞 F) F) := by
        simp [D_q, coe_diagonalGL, rationalGLHom_val_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single i
        (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl])
        (fun h ↦ absurd (Finset.mem_univ i) h),
        Matrix.mul_apply, Finset.sum_eq_single i
        (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [coe_realArchDiagGL, coe_diagonalGL, Matrix.diagonal_apply_eq, hDq_ii]
      exact congrArg Units.val (ha_fac i)
    · rw [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_apply]
        have hs0 : (∑ x : Fin n, D_q.val i x * (realArchDiagGL t).val x l) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hxl : x = l
          · subst hxl
            simp [D_q, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij, rationalGLHom_val_apply]
          · simp [Matrix.diagonal_apply_ne _ hxl]
        rw [hs0, zero_mul]
      · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hlj]
  have hg_final : g = rationalGLHom (𝓞 F) F n γ_final * u_red * realArchDiagGL t * k_final := by
    have hu₀_Dq : u₀ * D_q = D_q * u₁ := by
      dsimp only [u₁]
      group
    rw [hg₀, hdiag_a]
    calc rationalGLHom (𝓞 F) F n γ₀ * u₀ * (D_q * realArchDiagGL t * diagonalGL ε_vec) * k₀
        = rationalGLHom (𝓞 F) F n γ₀ * (u₀ * D_q) * realArchDiagGL t *
            (diagonalGL ε_vec * k₀) := by
            group
      _ = rationalGLHom (𝓞 F) F n γ₀ * (D_q * u₁) * realArchDiagGL t * k_final := by
            rw [hu₀_Dq]
      _ = rationalGLHom (𝓞 F) F n γ_final * u_red * realArchDiagGL t * k_final := by
            rw [hu₁_eq]
            dsimp only [γ_final, D_q]
            rw [map_mul, map_mul]
            group
  refine ⟨γ_final, u_red, t, k_final, hu_red_mem, hk_final_mem, hg_final, hrat_a, fun hn ↦ ?_⟩
  have hsInf_eq : sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} =
      ((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ) := by
    rcases n with _ | m
    · omega
    · let ξ_att : Fin (m + 1) → F :=
        Pi.single (M := fun _ ↦ F) (Fin.last m) (1 : F) ᵥ* (γ₀⁻¹).val
      have hξ_att_ne : ξ_att ≠ 0 := by
        intro h0
        have he1 : Pi.single (M := fun _ ↦ F) (Fin.last m) (1 : F) = 0 := by
          calc Pi.single (M := fun _ ↦ F) (Fin.last m) (1 : F)
              = (Pi.single (M := fun _ ↦ F) (Fin.last m) (1 : F) ᵥ* (γ₀⁻¹).val) ᵥ* γ₀.val := by
                  rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
            _ = 0 := by
                  change ξ_att ᵥ* γ₀.val = 0
                  rw [h0, Matrix.zero_vecMul]
        have h10 : (1 : F) = 0 := by
          simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun he1 (Fin.last m)
        exact one_ne_zero h10
      have hatt_val : adelicRowHeight g ξ_att = ((t (Fin.last m) : ℝ≥0) : ℝ) := by
        have hg_shift : rationalGLHom (𝓞 F) F (m + 1) γ₀⁻¹ * g = u₀ * diagonalGL a * k₀ := by
          rw [hg₀, map_inv]
          group
        calc adelicRowHeight g ξ_att
            = adelicRowHeight (rationalGLHom (𝓞 F) F (m + 1) γ₀⁻¹ * g)
                (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) :=
              (adelicRowHeight_rationalGL_mul _ _ _).symm
          _ = adelicRowHeight (u₀ * diagonalGL a * k₀)
                (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) := by
                rw [hg_shift]
          _ = ((t (Fin.last m) : ℝ≥0) : ℝ) := adelicRowHeight_bottom_iwasawa hu₀ hk₀
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨0, ?_⟩ ⟨ξ_att, hξ_att_ne, hatt_val.symm⟩
        rintro _ ⟨ξ, hξ, rfl⟩
        exact (adelicRowHeight_pos g hξ).le
      · refine le_csInf ⟨_, ξ_att, hξ_att_ne, hatt_val.symm⟩ ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        exact hmin_a hn ξ hξ
  refine ⟨hsInf_eq, ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [mahlerHeight_of_ne_zero hn0, hsInf_eq]
  have hdet_γ : ideleNorm (Matrix.GeneralLinearGroup.det
      (rationalGLHom (𝓞 F) F n γ_final)) = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F n γ_final) =
        IdeleGroup.unitEmbedding (𝓞 F) F (Matrix.GeneralLinearGroup.det γ_final) := by
      apply Units.ext
      change (rationalGLHom (𝓞 F) F n γ_final).val.det = algebraMap F _ γ_final.val.det
      exact (RingHom.map_det (algebraMap F (AdeleRing (𝓞 F) F)) γ_final.val).symm
    rw [h1, ideleNorm_unitEmbedding]
  have hdet_u : Matrix.GeneralLinearGroup.det u_red = 1 := by
    apply Units.ext
    change u_red.val.det = 1
    have hbt : u_red.val.BlockTriangular id :=
      fun i j hji ↦ unip_low (hΩ_U_unip u_red hu_red_mem) i j hji
    rw [Matrix.det_of_isUpperTriangular hbt]
    exact Finset.prod_eq_one fun i _ ↦ unip_diag (hΩ_U_unip u_red hu_red_mem) i
  have hdet_t : ideleNorm (Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t)) =
      ∏ i : Fin n, t i := by
    have h1 : Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t) =
        ∏ i : Fin n, radialIdele F (t i) := by
      apply Units.ext
      change (realArchDiagGL (F := F) t).val.det =
        (Units.coeHom (AdeleRing (𝓞 F) F)) (∏ i : Fin n, radialIdele F (t i))
      rw [coe_realArchDiagGL, Matrix.det_diagonal, map_prod]
      rfl
    rw [h1, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ideleNorm_radialIdele F (t i)
  have hdet_g : ideleNorm (Matrix.GeneralLinearGroup.det g) = ∏ i : Fin n, t i := by
    rw [hg_final, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hdet_γ, hdet_u, map_one,
      hdet_t, hΩ_K_det k_final hk_final_mem, one_mul, one_mul, mul_one]
  rw [hdet_g]

end SiegelReduction

end AutomorphicForm.RankinSelberg
end PaperLib
