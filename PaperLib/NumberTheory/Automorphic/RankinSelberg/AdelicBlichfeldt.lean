/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicIwasawa
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Rank-Two Adelic Blichfeldt Ratio Bounds

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicIwasawa` and
compactness of the norm-one idele class group, this module establishes the restriction of
upper-triangular adelic row heights to the last two coordinates and proves the uniform rank-two
Blichfeldt lower bound on consecutive diagonal idele norm ratios:

1. **Last-two row restriction and rank-two Blichfeldt ratio bound**:
   `AutomorphicForm.continuous_diagonalGL`, `AutomorphicForm.exists_compact_normOne_idele`,
   `AutomorphicForm.adelicRowHeight_lastTwo_upperUnipotent`,
   `AutomorphicForm.adelicRowHeight_rad_two_by_two_le`, and
   `AutomorphicForm.two_by_two_ratio_ge`.

## Main declarations

- `AutomorphicForm.continuous_diagonalGL`, `AutomorphicForm.exists_compact_normOne_idele`,
  `AutomorphicForm.adelicRowHeight_lastTwo_upperUnipotent`,
  `AutomorphicForm.adelicRowHeight_rad_two_by_two_le`, `AutomorphicForm.two_by_two_ratio_ge`.

## Source clarifications

None.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology ValuativeRel
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing Pointwise WithZero nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section Blichfeldt

theorem continuous_diagonalGL {R : Type*} [CommRing R] [TopologicalSpace R] {n : ℕ} :
    Continuous (diagonalGL : (Fin n → Rˣ) → GL (Fin n) R) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  change Continuous fun d : Fin n → Rˣ ↦
    ((diagonalGL d).val, MulOpposite.op ((diagonalGL d)⁻¹).val)
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa only [coe_diagonalGL, Matrix.diagonal_apply_eq, Function.comp_def] using
        (Units.continuous_val (M := R)).comp (continuous_apply i)
    · simp only [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  · have hinv : ∀ d : Fin n → Rˣ,
        ((diagonalGL d)⁻¹).val = Matrix.diagonal (fun i ↦ (((d i)⁻¹ : Rˣ) : R)) := by
      intro d
      have hm : diagonalGL d * diagonalGL (fun i ↦ (d i)⁻¹) = 1 := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [inv_eq_of_mul_eq_one_right hm, coe_diagonalGL]
    simp_rw [hinv]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq, Function.comp_def] using
        (Units.continuous_coe_inv (M := R)).comp (continuous_apply i)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const

/-- Compact norm-one idele fundamental set $W_1 \subseteq \mathbb{A}_F^\times$ modulo $F^\times$
and the balanced archimedean radial section. -/
theorem exists_compact_normOne_idele (F : Type*) [Field F] [NumberField F] :
    ∃ W₁ : Set (IdeleGroup (𝓞 F) F),
      IsCompact W₁ ∧
      (∀ w ∈ W₁, ideleNorm w = 1) ∧
      ∀ a : IdeleGroup (𝓞 F) F,
        ∃ (q : Fˣ) (ε : IdeleGroup (𝓞 F) F),
          ε ∈ W₁ ∧
          a = IdeleGroup.unitEmbedding (𝓞 F) F q * radialIdele F (ideleNorm a) * ε := by
  let q_mk : IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F := QuotientGroup.mk
  have hq_open : ∀ U : Set (IdeleGroup (𝓞 F) F), IsOpen U → IsOpen (q_mk '' U) :=
    fun _ hU ↦ QuotientGroup.isOpenMap_coe _ hU
  have hK : IsCompact (IdeleClassGroup.normOne F : Set (IdeleClassGroup (𝓞 F) F)) :=
    IdeleClassGroup.isCompact_normOne F
  have hloc : ∀ z : IdeleClassGroup.normOne F,
      ∃ V : Set (IdeleGroup (𝓞 F) F), IsCompact V ∧ z.1 ∈ q_mk '' interior V := by
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.1
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds x
    exact ⟨V, hV_comp, x, mem_interior_iff_mem_nhds.mpr hV_nhds, hx⟩
  choose V_z hV_comp hz_mem using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z ↦ q_mk '' interior (V_z z))
    (fun _ ↦ hq_open _ isOpen_interior)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hz_mem ⟨y, hy⟩⟩)
  let W₀ : Set (IdeleGroup (𝓞 F) F) := ⋃ z ∈ t, V_z z
  have hW₀_comp : IsCompact W₀ := t.finite_toSet.isCompact_biUnion fun z _ ↦ hV_comp z
  let W₁ : Set (IdeleGroup (𝓞 F) F) := W₀ ∩ {w | ideleNorm w = 1}
  have hW₁_comp : IsCompact W₁ :=
    hW₀_comp.inter_right (isClosed_singleton.preimage continuous_ideleNorm)
  refine ⟨W₁, hW₁_comp, fun _ hw ↦ hw.2, fun a ↦ ?_⟩
  let a₁ : IdeleGroup (𝓞 F) F := a * (radialIdele F (ideleNorm a))⁻¹
  have ha₁_norm : ideleNorm a₁ = 1 := by
    dsimp only [a₁]
    rw [map_mul, map_inv, ideleNorm_radialIdele, mul_inv_cancel]
  have ha₁_cls : (a₁ : IdeleClassGroup (𝓞 F) F) ∈ IdeleClassGroup.normOne F :=
    IdeleClassGroup.mk_mem_normOne_iff.mpr ha₁_norm
  obtain ⟨z, hzt, ε, hε_int, hqε⟩ := Set.mem_iUnion₂.mp (ht ha₁_cls)
  have hε_W₀ : ε ∈ W₀ := Set.mem_biUnion hzt (interior_subset hε_int)
  have hrel : ε⁻¹ * a₁ ∈ IdeleGroup.principalSubgroup (𝓞 F) F := QuotientGroup.eq.mp hqε
  obtain ⟨q, hq_eq⟩ := hrel
  have hmul : ε * IdeleGroup.unitEmbedding (𝓞 F) F q = a₁ := by
    rw [hq_eq, mul_inv_cancel_left]
  have hε_norm : ideleNorm ε = 1 := by
    have hn := congrArg (ideleNorm (K := F)) hmul
    rwa [map_mul, ideleNorm_unitEmbedding, mul_one, ha₁_norm] at hn
  refine ⟨q, ε, ⟨hε_W₀, hε_norm⟩, ?_⟩
  have ha₁_eq : a₁ = IdeleGroup.unitEmbedding (𝓞 F) F q * ε := by
    rw [mul_comm, hmul]
  calc a = a₁ * radialIdele F (ideleNorm a) := by
        dsimp only [a₁]
        rw [inv_mul_cancel_right]
    _ = IdeleGroup.unitEmbedding (𝓞 F) F q * radialIdele F (ideleNorm a) * ε := by
        rw [ha₁_eq, mul_assoc, mul_comm ε, ← mul_assoc]

private lemma row_lastTwo_ringHom {F : Type*} [Field F] [NumberField F] {m₀ : ℕ}
    {u : GL (Fin (m₀ + 2)) (AdeleRing (𝓞 F) F)} (hu : IsUpperUnipotent u)
    (a : Fin (m₀ + 2) → IdeleGroup (𝓞 F) F) (η : Fin 2 → F)
    {R : Type*} [CommRing R] (φ : AdeleRing (𝓞 F) F →+* R) :
    let ι₂ : Fin (m₀ + 2) → F := fun i ↦
      if i = (Fin.last m₀).castSucc then η 0
      else if i = Fin.last (m₀ + 1) then η 1
      else 0
    let g₂ : GL (Fin 2) (AdeleRing (𝓞 F) F) :=
      twoBlockUnipotentGL (by omega : 1 ≤ 2)
        (fun _ ↦ u.val (Fin.last m₀).castSucc (Fin.last (m₀ + 1))) *
        diagonalGL ![a (Fin.last m₀).castSucc, a (Fin.last (m₀ + 1))]
    let y_big : Fin (m₀ + 2) → R := fun j ↦
      ∑ i : Fin (m₀ + 2),
        φ (algebraMap F (AdeleRing (𝓞 F) F) (ι₂ i)) * φ ((u * diagonalGL a).val i j)
    let y_sm : Fin 2 → R := fun j ↦
      ∑ i : Fin 2,
        φ (algebraMap F (AdeleRing (𝓞 F) F) (η i)) * φ (g₂.val i j)
    (∀ j : Fin m₀, y_big j.castSucc.castSucc = 0) ∧
    y_big (Fin.last m₀).castSucc = y_sm 0 ∧
    y_big (Fin.last (m₀ + 1)) = y_sm 1 := by
  obtain ⟨hu_diag, hu_low⟩ := (isUpperUnipotent_iff _).mp hu
  have hne_ne : (Fin.last m₀).castSucc ≠ Fin.last (m₀ + 1) :=
    (Fin.castSucc_lt_last (Fin.last m₀)).ne
  intro ι₂ g₂ y_big y_sm
  have hsum_two : ∀ j : Fin (m₀ + 2),
      y_big j =
        φ (algebraMap F _ (η 0)) * φ ((u * diagonalGL a).val (Fin.last m₀).castSucc j) +
        φ (algebraMap F _ (η 1)) * φ ((u * diagonalGL a).val (Fin.last (m₀ + 1)) j) := by
    intro j
    dsimp only [y_big]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hzero_m₀ : ∑ k : Fin m₀,
        φ (algebraMap F _ (ι₂ k.castSucc.castSucc)) *
          φ ((u * diagonalGL a).val k.castSucc.castSucc j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk1 : k.castSucc.castSucc ≠ (Fin.last m₀).castSucc :=
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last k)).ne
      have hk2 : k.castSucc.castSucc ≠ Fin.last (m₀ + 1) :=
        (Fin.castSucc_lt_last k.castSucc).ne
      simp [ι₂, hk1, hk2]
    rw [hzero_m₀, zero_add]
    simp [ι₂, hne_ne.symm]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [hsum_two]
    have hj1 : j.castSucc.castSucc < (Fin.last m₀).castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j)
    have hj2 : j.castSucc.castSucc < Fin.last (m₀ + 1) :=
      Fin.castSucc_lt_last j.castSucc
    rw [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.mul_diagonal,
      hu_low _ _ hj1, hu_low _ _ hj2]
    simp only [zero_mul, map_zero, mul_zero, add_zero]
  · rw [hsum_two]
    have hj2 : (Fin.last m₀).castSucc < Fin.last (m₀ + 1) :=
      Fin.castSucc_lt_last (Fin.last m₀)
    rw [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.mul_diagonal,
      hu_diag _, hu_low _ _ hj2, one_mul, zero_mul]
    dsimp only [y_sm, g₂]
    simp [coe_diagonalGL, Matrix.mul_diagonal, Fin.sum_univ_two]
  · rw [hsum_two]
    rw [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.mul_diagonal, hu_diag _,
      one_mul]
    dsimp only [y_sm, g₂]
    simp [coe_diagonalGL, Matrix.mul_diagonal, Fin.sum_univ_two]

/-- Restriction of $H_{u\,\mathrm{diag}(a)}$ to row vectors supported on the last two coordinates
reduces to the bottom-right $2 \times 2$ upper-triangular block. -/
theorem adelicRowHeight_lastTwo_upperUnipotent {F : Type*} [Field F] [NumberField F] {m₀ : ℕ}
    {u : GL (Fin (m₀ + 2)) (AdeleRing (𝓞 F) F)} (hu : IsUpperUnipotent u)
    (a : Fin (m₀ + 2) → IdeleGroup (𝓞 F) F) (η : Fin 2 → F) :
    adelicRowHeight (u * diagonalGL a)
      (fun i : Fin (m₀ + 2) ↦
        if i = (Fin.last m₀).castSucc then η 0
        else if i = Fin.last (m₀ + 1) then η 1
        else 0) =
      adelicRowHeight
        (twoBlockUnipotentGL (by omega : 1 ≤ 2)
          (fun _ ↦ u.val (Fin.last m₀).castSucc (Fin.last (m₀ + 1))) *
          diagonalGL ![a (Fin.last m₀).castSucc, a (Fin.last (m₀ + 1))]) η := by
  let ι₂ : Fin (m₀ + 2) → F := fun i ↦
    if i = (Fin.last m₀).castSucc then η 0
    else if i = Fin.last (m₀ + 1) then η 1
    else 0
  have hne_ne : (Fin.last m₀).castSucc ≠ Fin.last (m₀ + 1) :=
    (Fin.castSucc_lt_last (Fin.last m₀)).ne
  have hzero_iff : ι₂ = 0 ↔ η = 0 := by
    constructor
    · intro h0
      funext l
      fin_cases l
      · simpa [ι₂] using congrFun h0 (Fin.last m₀).castSucc
      · simpa [ι₂, hne_ne.symm] using congrFun h0 (Fin.last (m₀ + 1))
    · intro h0
      funext i
      simp [ι₂, h0]
  change adelicRowHeight (u * diagonalGL a) ι₂ = _
  by_cases hη : η = 0
  · rw [hzero_iff.mpr hη, hη, adelicRowHeight_zero, adelicRowHeight_zero]
  · have hι : ι₂ ≠ 0 := mt hzero_iff.mp hη
    let g₂ : GL (Fin 2) (AdeleRing (𝓞 F) F) :=
      twoBlockUnipotentGL (by omega : 1 ≤ 2)
        (fun _ ↦ u.val (Fin.last m₀).castSucc (Fin.last (m₀ + 1))) *
        diagonalGL ![a (Fin.last m₀).castSucc, a (Fin.last (m₀ + 1))]
    rw [adelicRowHeight_eq_of_ne_zero _ hι, adelicRowHeight_eq_of_ne_zero _ hη]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      let φ_w : AdeleRing (𝓞 F) F →+* w.Completion :=
        (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
      obtain ⟨hz_m₀, he0, he1⟩ := row_lastTwo_ringHom hu a η φ_w
      congr 2
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_two]
      have h0_sum : (∑ k : Fin m₀,
          ‖∑ i : Fin (m₀ + 2),
            algebraMap F w.Completion (ι₂ i) *
              ((u * diagonalGL a).val i k.castSucc.castSucc).1 w‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : (∑ i : Fin (m₀ + 2),
            algebraMap F w.Completion (ι₂ i) *
              ((u * diagonalGL a).val i k.castSucc.castSucc).1 w) = 0 := hz_m₀ k
        rw [hk, norm_zero, zero_pow two_ne_zero]
      rw [h0_sum, zero_add]
      exact congrArg₂ (· + ·)
        (congrArg (fun x ↦ ‖x‖ ^ 2) he0) (congrArg (fun x ↦ ‖x‖ ^ 2) he1)
    · refine finprod_congr fun v ↦ ?_
      let φ_v : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
        (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
      obtain ⟨hz_m₀, he0, he1⟩ := row_lastTwo_ringHom hu a η φ_v
      congr 1
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.sup_le fun l _ ↦ ?_)
      · refine Fin.lastCases ?_ (fun j₁ ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j₁) j
        · have h1 : (‖∑ i : Fin (m₀ + 2),
              algebraMap F (v.adicCompletion F) (ι₂ i) *
                ((u * diagonalGL a).val i (Fin.last (m₀ + 1))).2 v‖₊ : ℝ≥0) =
              ‖∑ i : Fin 2,
                algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 1).2 v‖₊ :=
            congrArg nnNorm he1
          rw [h1]
          exact Finset.le_sup
            (f := fun r : Fin 2 ↦
              (‖∑ i : Fin 2,
                algebraMap F (v.adicCompletion F) (η i) * (g₂.val i r).2 v‖₊ : ℝ≥0))
            (Finset.mem_univ 1)
        · have h0 : (‖∑ i : Fin (m₀ + 2),
              algebraMap F (v.adicCompletion F) (ι₂ i) *
                ((u * diagonalGL a).val i (Fin.last m₀).castSucc).2 v‖₊ : ℝ≥0) =
              ‖∑ i : Fin 2,
                algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 0).2 v‖₊ :=
            congrArg nnNorm he0
          rw [h0]
          exact Finset.le_sup
            (f := fun r : Fin 2 ↦
              (‖∑ i : Fin 2,
                algebraMap F (v.adicCompletion F) (η i) * (g₂.val i r).2 v‖₊ : ℝ≥0))
            (Finset.mem_univ 0)
        · have hk : (∑ i : Fin (m₀ + 2),
              algebraMap F (v.adicCompletion F) (ι₂ i) *
                ((u * diagonalGL a).val i j₀.castSucc.castSucc).2 v) = 0 := hz_m₀ j₀
          rw [hk, nnNorm_zero]
          exact zero_le
      · fin_cases l
        · have h0 : (‖∑ i : Fin 2,
              algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 0).2 v‖₊ : ℝ≥0) =
              ‖∑ i : Fin (m₀ + 2),
                algebraMap F (v.adicCompletion F) (ι₂ i) *
                  ((u * diagonalGL a).val i (Fin.last m₀).castSucc).2 v‖₊ :=
            (congrArg nnNorm he0).symm
          change (‖∑ i : Fin 2,
              algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 0).2 v‖₊ : ℝ≥0) ≤ _
          rw [h0]
          exact Finset.le_sup
            (f := fun r : Fin (m₀ + 2) ↦
              (‖∑ i : Fin (m₀ + 2),
                algebraMap F (v.adicCompletion F) (ι₂ i) *
                  ((u * diagonalGL a).val i r).2 v‖₊ : ℝ≥0))
            (Finset.mem_univ _)
        · have h1 : (‖∑ i : Fin 2,
              algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 1).2 v‖₊ : ℝ≥0) =
              ‖∑ i : Fin (m₀ + 2),
                algebraMap F (v.adicCompletion F) (ι₂ i) *
                  ((u * diagonalGL a).val i (Fin.last (m₀ + 1))).2 v‖₊ :=
            (congrArg nnNorm he1).symm
          change (‖∑ i : Fin 2,
              algebraMap F (v.adicCompletion F) (η i) * (g₂.val i 1).2 v‖₊ : ℝ≥0) ≤ _
          rw [h1]
          exact Finset.le_sup
            (f := fun r : Fin (m₀ + 2) ↦
              (‖∑ i : Fin (m₀ + 2),
                algebraMap F (v.adicCompletion F) (ι₂ i) *
                  ((u * diagonalGL a).val i r).2 v‖₊ : ℝ≥0))
            (Finset.mem_univ _)

private theorem _v436_ab_alg_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (k : K) : algebraMap K v.Completion k = ((WithAbs.toAbs v.1 k : WithAbs v.1) : v.Completion) :=
  AbsoluteValue.Completion.algebraMap_def v.1 k

/-- Upper bound $(\sqrt{2}\,B)^{[F : \mathbb{Q}]}$ on the adelic row height of an integral pair
$(r_1, r_2) \in \mathcal{O}_F^2 \setminus \{0\}$ under a $2 \times 2$ balanced upper-triangular
matrix with integral finite unipotent coordinate and archimedean coordinates bounded by $B$. -/
theorem adelicRowHeight_rad_two_by_two_le {F : Type*} [Field F] [NumberField F]
    (t₁ t₂ : ℝ≥0ˣ) (z : AdeleRing (𝓞 F) F)
    (hz_fin : z.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F)
    {r₁ r₂ : 𝓞 F} (hr_nz : r₁ ≠ 0 ∨ r₂ ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (harch₁ : ‖InfiniteAdeleRing.ringEquiv_mixedSpace F
        (radialIdele F t₁ : AdeleRing (𝓞 F) F).1 *
        mixedEmbedding F (algebraMap (𝓞 F) F r₁)‖ ≤ B)
    (harch₂ : ‖InfiniteAdeleRing.ringEquiv_mixedSpace F
        (radialIdele F t₂ : AdeleRing (𝓞 F) F).1 *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F z.1 *
          mixedEmbedding F (algebraMap (𝓞 F) F r₁) +
          mixedEmbedding F (algebraMap (𝓞 F) F r₂))‖ ≤ B) :
    adelicRowHeight
      (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z) * realArchDiagGL ![t₁, t₂])
      ![algebraMap (𝓞 F) F r₁, algebraMap (𝓞 F) F r₂] ≤
      (Real.sqrt 2 * B) ^ Module.finrank ℚ F := by
  let r₁_F : F := algebraMap (𝓞 F) F r₁
  let r₂_F : F := algebraMap (𝓞 F) F r₂
  let g_rad := twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z) * realArchDiagGL ![t₁, t₂]
  have hr_F_ne : (![r₁_F, r₂_F] : Fin 2 → F) ≠ 0 := by
    intro h0
    rcases hr_nz with h1 | h2
    · exact h1 ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).mp (congrFun h0 0))
    · exact h2 ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).mp (congrFun h0 1))
  rw [adelicRowHeight_eq_of_ne_zero g_rad hr_F_ne]
  have hfin_le_one : (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ((((Finset.univ : Finset (Fin 2)).sup fun j ↦
          (‖∑ i : Fin 2,
            algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
              (g_rad.val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)) ≤ 1 := by
    rw [finprod_eq_prod _ (hasFiniteMulSupport_adelicRowHeight_fin g_rad hr_F_ne)]
    refine Finset.prod_le_one₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun v _ ↦ ?_
    have hz_v : ‖z.2 v‖ ≤ 1 := by
      have hv_val : Valued.v (z.2 v) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
          ((FiniteAdeleRing.mem_integralAdeles.mp hz_fin) v)
      by_cases hzv0 : z.2 v = 0
      · simp [hzv0]
      · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hzv0]
        have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
        rw [zpow_le_one_iff_right₀ hgt, ← WithZero.exp_le_exp,
          WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hzv0), WithZero.exp_zero]
        exact hv_val
    have hfv_rad : ∀ i j : Fin 2,
        (g_rad.val i j).2 v =
          ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i j).2 v := by
      intro i j
      have hrad_fin : ((radialIdele F (![t₁, t₂] j) : AdeleRing (𝓞 F) F)).2 = 1 := by
        have hfin := congrArg Units.val (toFiniteIdele_radialIdele F (![t₁, t₂] j))
        rwa [IdeleGroup.coe_toFiniteIdele, Units.val_one] at hfin
      have hmul_ij : g_rad.val i j =
          (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i j *
            (radialIdele F (![t₁, t₂] j) : AdeleRing (𝓞 F) F) := by
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal]
      let ev_v : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
        (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
      change ev_v (g_rad.val i j) = _
      rw [hmul_ij, map_mul]
      have h1v : ev_v (radialIdele F (![t₁, t₂] j) : AdeleRing (𝓞 F) F) = 1 := by
        change ((radialIdele F (![t₁, t₂] j) : AdeleRing (𝓞 F) F)).2 v = 1
        rw [hrad_fin]
        rfl
      rw [h1v, mul_one]
      rfl
    have hsup_le : ((Finset.univ : Finset (Fin 2)).sup fun j ↦
        (‖∑ i : Fin 2,
          algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
            (g_rad.val i j).2 v‖₊ : ℝ≥0)) ≤ 1 := by
      refine Finset.sup_le fun j _ ↦ ?_
      simp_rw [hfv_rad _ j]
      have hr1_le : ‖algebraMap F (v.adicCompletion F) r₁_F‖ ≤ 1 := by
        have hv1 : Valued.v (algebraMap F (v.adicCompletion F) r₁_F) ≤ 1 :=
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v r₁_F).trans_le
            (v.valuation_le_one r₁)
        by_cases h0 : algebraMap F (v.adicCompletion F) r₁_F = 0
        · simp [h0]
        · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v h0]
          have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
          rwa [zpow_le_one_iff_right₀ hgt, ← WithZero.exp_le_exp,
            WithZero.exp_log ((Valuation.ne_zero_iff _).mpr h0), WithZero.exp_zero]
      have hr2_le : ‖algebraMap F (v.adicCompletion F) r₂_F‖ ≤ 1 := by
        have hv2 : Valued.v (algebraMap F (v.adicCompletion F) r₂_F) ≤ 1 :=
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v r₂_F).trans_le
            (v.valuation_le_one r₂)
        by_cases h0 : algebraMap F (v.adicCompletion F) r₂_F = 0
        · simp [h0]
        · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v h0]
          have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
          rwa [zpow_le_one_iff_right₀ hgt, ← WithZero.exp_le_exp,
            WithZero.exp_log ((Valuation.ne_zero_iff _).mpr h0), WithZero.exp_zero]
      fin_cases j
      · have he0 : (∑ i : Fin 2,
            algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
              ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i 0).2 v) =
            algebraMap F (v.adicCompletion F) r₁_F := by
          simp [Fin.sum_univ_two]
        change (‖∑ i : Fin 2,
            algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
              ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i 0).2 v‖₊ : ℝ≥0) ≤ 1
        rw [he0]
        exact_mod_cast hr1_le
      · have he1 : (∑ i : Fin 2,
            algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
              ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i 1).2 v) =
            algebraMap F (v.adicCompletion F) r₁_F * z.2 v +
              algebraMap F (v.adicCompletion F) r₂_F := by
          simp [Fin.sum_univ_two]
        change (‖∑ i : Fin 2,
            algebraMap F (v.adicCompletion F) (![r₁_F, r₂_F] i) *
              ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i 1).2 v‖₊ : ℝ≥0) ≤ 1
        rw [he1]
        have _ : IsUltrametricDist (v.adicCompletion F) := inferInstance
        have htri : ‖algebraMap F (v.adicCompletion F) r₁_F * z.2 v +
            algebraMap F (v.adicCompletion F) r₂_F‖ ≤
            max ‖algebraMap F (v.adicCompletion F) r₁_F * z.2 v‖
              ‖algebraMap F (v.adicCompletion F) r₂_F‖ := by
          simpa only [dist_eq_norm, sub_neg_eq_add, sub_zero, zero_add, zero_sub, norm_neg] using
            dist_triangle_max (algebraMap F (v.adicCompletion F) r₁_F * z.2 v) 0
              (-algebraMap F (v.adicCompletion F) r₂_F)
        have hmul_le : ‖algebraMap F (v.adicCompletion F) r₁_F * z.2 v‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul hr1_le hz_v (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact_mod_cast htri.trans (max_le hmul_le hr2_le)
    exact_mod_cast hsup_le
  have harch_prod_le : (∏ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin 2,
          ‖∑ i : Fin 2,
            algebraMap F w.Completion (![r₁_F, r₂_F] i) * (g_rad.val i j).1 w‖ ^ 2)) ^ w.mult) ≤
      (Real.sqrt 2 * B) ^ Module.finrank ℚ F := by
    have hw_le : ∀ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin 2,
          ‖∑ i : Fin 2,
            algebraMap F w.Completion (![r₁_F, r₂_F] i) * (g_rad.val i j).1 w‖ ^ 2)) ^ w.mult ≤
        (Real.sqrt 2 * B) ^ w.mult := by
      intro w
      have hcoord_le : ∀ x : InfiniteAdeleRing F,
          ‖x w‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ := by
        intro x
        by_cases hw_r : w.IsReal
        · have h1 : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 ⟨w, hw_r⟩‖ ≤
              ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).1‖ :=
            norm_le_pi_norm _ (⟨w, hw_r⟩ : {u : InfinitePlace F // u.IsReal})
          have hiso : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 ⟨w, hw_r⟩‖ = ‖x w‖ := by
            simpa only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, dist_zero_right, map_zero]
              using (Completion.isometry_extensionEmbeddingOfIsReal hw_r).dist_eq (x w) 0
          exact hiso ▸ h1.trans (le_max_left _ _)
        · have hw_c : w.IsComplex := not_isReal_iff_isComplex.mp hw_r
          have h1 : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 ⟨w, hw_c⟩‖ ≤
              ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).2‖ :=
            norm_le_pi_norm _ (⟨w, hw_c⟩ : {u : InfinitePlace F // u.IsComplex})
          have hiso : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 ⟨w, hw_c⟩‖ = ‖x w‖ := by
            simpa only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, dist_zero_right, map_zero]
              using (Completion.isometry_extensionEmbedding w).dist_eq (x w) 0
          exact hiso ▸ h1.trans (le_max_right _ _)
      let x₀ : InfiniteAdeleRing F :=
        (radialIdele F t₁ : AdeleRing (𝓞 F) F).1 * algebraMap F (InfiniteAdeleRing F) r₁_F
      let x₁ : InfiniteAdeleRing F :=
        (radialIdele F t₂ : AdeleRing (𝓞 F) F).1 *
          (z.1 * algebraMap F (InfiniteAdeleRing F) r₁_F +
            algebraMap F (InfiniteAdeleRing F) r₂_F)
      let ev_w : AdeleRing (𝓞 F) F →+* w.Completion :=
        (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
      have hg00 : (g_rad.val 0 0).1 w = ((radialIdele F t₁ : AdeleRing (𝓞 F) F).1 w) := by
        change ev_w (g_rad.val 0 0) = _
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal, twoBlockUnipotentGL_val_apply]
        simp
        rfl
      have hg10 : (g_rad.val 1 0).1 w = 0 := by
        change ev_w (g_rad.val 1 0) = 0
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal, twoBlockUnipotentGL_val_apply]
        simp [map_zero]
      have hg01 : (g_rad.val 0 1).1 w =
          z.1 w * ((radialIdele F t₂ : AdeleRing (𝓞 F) F).1 w) := by
        change ev_w (g_rad.val 0 1) = _
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal, twoBlockUnipotentGL_val_apply,
          map_mul]
        simp
        rfl
      have hg11 : (g_rad.val 1 1).1 w = ((radialIdele F t₂ : AdeleRing (𝓞 F) F).1 w) := by
        change ev_w (g_rad.val 1 1) = _
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal, twoBlockUnipotentGL_val_apply]
        simp
        rfl
      have hy0 : (∑ i : Fin 2,
          algebraMap F w.Completion (![r₁_F, r₂_F] i) * (g_rad.val i 0).1 w) = x₀ w := by
        rw [Fin.sum_univ_two, hg00, hg10]
        change algebraMap F w.Completion r₁_F * _ + _ * 0 =
          ((radialIdele F t₁ : AdeleRing (𝓞 F) F).1 w) * (algebraMap F (InfiniteAdeleRing F) r₁_F w)
        rw [InfiniteAdeleRing.algebraMap_apply, _v436_ab_alg_apply, mul_zero, add_zero,
          mul_comm]
      have hy1 : (∑ i : Fin 2,
          algebraMap F w.Completion (![r₁_F, r₂_F] i) * (g_rad.val i 1).1 w) = x₁ w := by
        rw [Fin.sum_univ_two, hg01, hg11]
        change algebraMap F w.Completion r₁_F * _ + algebraMap F w.Completion r₂_F * _ =
          ((radialIdele F t₂ : AdeleRing (𝓞 F) F).1 w) *
            (z.1 w * (algebraMap F (InfiniteAdeleRing F) r₁_F w) +
              algebraMap F (InfiniteAdeleRing F) r₂_F w)
        rw [InfiniteAdeleRing.algebraMap_apply, InfiniteAdeleRing.algebraMap_apply,
          _v436_ab_alg_apply, _v436_ab_alg_apply]
        ring
      have hx₀_le : ‖x₀ w‖ ≤ B := by
        refine (hcoord_le x₀).trans ?_
        dsimp only [x₀]
        rw [map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        exact harch₁
      have hx₁_le : ‖x₁ w‖ ≤ B := by
        refine (hcoord_le x₁).trans ?_
        dsimp only [x₁]
        rw [map_mul, map_add, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        exact harch₂
      have hsq_le : (∑ j : Fin 2,
          ‖∑ i : Fin 2,
            algebraMap F w.Completion (![r₁_F, r₂_F] i) * (g_rad.val i j).1 w‖ ^ 2) ≤
          2 * B ^ 2 := by
        rw [Fin.sum_univ_two, hy0, hy1]
        have h0_sq : ‖x₀ w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₀_le 2
        have h1_sq : ‖x₁ w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₁_le 2
        linarith
      calc (Real.sqrt _) ^ w.mult
          ≤ (Real.sqrt (2 * B ^ 2)) ^ w.mult :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsq_le) _
        _ = (Real.sqrt 2 * B) ^ w.mult := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hB]
    calc (∏ w : InfinitePlace F, (Real.sqrt _) ^ w.mult)
        ≤ ∏ w : InfinitePlace F, (Real.sqrt 2 * B) ^ w.mult :=
          Finset.prod_le_prod₀ (s := Finset.univ)
            (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) fun w _ ↦ hw_le w
      _ = (Real.sqrt 2 * B) ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc (∏ w : InfinitePlace F, (Real.sqrt _) ^ w.mult) *
        (∏ᶠ v, ((((Finset.univ : Finset (Fin 2)).sup _) : ℝ≥0) : ℝ))
      ≤ (Real.sqrt 2 * B) ^ Module.finrank ℚ F * 1 :=
        mul_le_mul harch_prod_le hfin_le_one (finprod_nonneg fun _ ↦ NNReal.coe_nonneg _)
          (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB) _)
    _ = (Real.sqrt 2 * B) ^ Module.finrank ℚ F := mul_one _

private lemma blichfeldt_mixedSpace_pair (F : Type*) [Field F] [NumberField F] :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (t₁ t₂ : ℝ≥0ˣ) (z_inf : mixedSpace F),
        ∃ r₁ r₂ : 𝓞 F, (r₁ ≠ 0 ∨ r₂ ≠ 0) ∧
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F t₁ : AdeleRing (𝓞 F) F).1 *
              mixedEmbedding F (algebraMap (𝓞 F) F r₁)‖ ≤
            R₀ * (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((2 * (Module.finrank ℚ F : ℝ))⁻¹) ∧
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F t₂ : AdeleRing (𝓞 F) F).1 *
              (z_inf * mixedEmbedding F (algebraMap (𝓞 F) F r₁) +
                mixedEmbedding F (algebraMap (𝓞 F) F r₂))‖ ≤
            R₀ * (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((2 * (Module.finrank ℚ F : ℝ))⁻¹) := by
  let V := mixedSpace F
  let P₀ : Set (V × V) := parallelepiped (latticeBasis F) ×ˢ parallelepiped (latticeBasis F)
  have hP₀_comp : IsCompact P₀ :=
    (latticeBasis F).parallelepiped.isCompact.prod (latticeBasis F).parallelepiped.isCompact
  have hP₀_lt_top : volume P₀ < ⊤ := hP₀_comp.measure_lt_top
  let B₁ : Set V := Metric.ball (0 : V) 1
  have hB₁_pos : 0 < volume B₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hB₁_ne_zero : (volume B₁).toReal ≠ 0 :=
    (ENNReal.toReal_pos hB₁_pos.ne' (Metric.isBounded_ball.measure_lt_top).ne).ne'
  have hB₁_pos_r : 0 < (volume B₁).toReal :=
    ENNReal.toReal_pos hB₁_pos.ne' (Metric.isBounded_ball.measure_lt_top).ne
  let C_vol : ℝ := ((volume P₀).toReal + 1) / ((volume B₁).toReal ^ 2)
  have hC_vol_pos : 0 < C_vol :=
    div_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one) (sq_pos_of_pos hB₁_pos_r)
  let d_F : ℝ := Module.finrank ℚ F
  let R₀ : ℝ := 2 * C_vol ^ ((2 * d_F)⁻¹)
  have hR₀_pos : 0 < R₀ := mul_pos zero_lt_two (Real.rpow_pos_of_pos hC_vol_pos _)
  refine ⟨R₀, hR₀_pos, fun t₁ t₂ z_inf ↦ ?_⟩
  let τ_val : ℝ := C_vol * (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hτ_pos : 0 < τ_val :=
    mul_pos hC_vol_pos (NNReal.coe_pos.mpr (t₁ * t₂).ne_zero.bot_lt)
  let ρ_idele : ℝ≥0ˣ := Units.mk0 ⟨Real.sqrt τ_val, Real.sqrt_nonneg _⟩
    (NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr hτ_pos).ne')
  let s₁ : V := InfiniteAdeleRing.ringEquiv_mixedSpace F
    (radialIdele F (ρ_idele * t₁⁻¹) : AdeleRing (𝓞 F) F).1
  let s₂ : V := InfiniteAdeleRing.ringEquiv_mixedSpace F
    (radialIdele F (ρ_idele * t₂⁻¹) : AdeleRing (𝓞 F) F).1
  let c₁ : V := InfiniteAdeleRing.ringEquiv_mixedSpace F
    (radialIdele F t₁ : AdeleRing (𝓞 F) F).1
  let c₂ : V := InfiniteAdeleRing.ringEquiv_mixedSpace F
    (radialIdele F t₂ : AdeleRing (𝓞 F) F).1
  let r_rad : V := InfiniteAdeleRing.ringEquiv_mixedSpace F
    (radialIdele F ρ_idele : AdeleRing (𝓞 F) F).1
  have hc₁_s₁ : c₁ * s₁ = r_rad := by
    dsimp only [c₁, s₁, r_rad]
    rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, ← map_mul, mul_comm t₁,
      inv_mul_cancel_right]
  have hc₂_s₂ : c₂ * s₂ = r_rad := by
    dsimp only [c₂, s₂, r_rad]
    rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, ← map_mul, mul_comm t₂,
      inv_mul_cancel_right]
  have hr_rad_smul : ∀ g₀ : ℝ≥0ˣ,
      InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F g₀ : AdeleRing (𝓞 F) F).1 =
        (((g₀ : ℝ≥0) : ℝ) ^ (d_F⁻¹)) • (1 : V) := by
    intro g₀
    rw [ringEquiv_mixedSpace_radialIdele]
    dsimp only [V, d_F]
    refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · simp [mixedSpaceOfRealSpace_apply]
    · simp [mixedSpaceOfRealSpace_apply, Algebra.smul_def]
  have hr_rad_eq : r_rad = (Real.sqrt τ_val) ^ (d_F⁻¹) • (1 : V) := hr_rad_smul ρ_idele
  have hnorm_r_mul : ∀ u : V, ‖r_rad * u‖ = (Real.sqrt τ_val) ^ (d_F⁻¹) * ‖u‖ := by
    intro u
    rw [hr_rad_eq]
    have hsm : ((Real.sqrt τ_val) ^ (d_F⁻¹) • (1 : V)) * u =
        (Real.sqrt τ_val) ^ (d_F⁻¹) • u :=
      Prod.ext
        (funext fun w ↦ by
          simp [Algebra.smul_def])
        (funext fun w ↦ by
          simp)
    rw [hsm, _root_.norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  let shear_inv : V × V → V × V := fun p ↦ (p.1, p.2 - z_inf * p.1)
  let box : Set (V × V) := ((s₁ * ·) '' B₁) ×ˢ ((s₂ * ·) '' B₁)
  let E : Set (V × V) := shear_inv '' box
  have hopen_s : ∀ g₀ : ℝ≥0ˣ,
      IsOpen ((InfiniteAdeleRing.ringEquiv_mixedSpace F
        (radialIdele F g₀ : AdeleRing (𝓞 F) F).1 * ·) '' B₁) := by
    intro g₀
    let u_inv := InfiniteAdeleRing.ringEquiv_mixedSpace F
      (radialIdele F g₀⁻¹ : AdeleRing (𝓞 F) F).1
    have him_pre : (InfiniteAdeleRing.ringEquiv_mixedSpace F
        (radialIdele F g₀ : AdeleRing (𝓞 F) F).1 * ·) '' B₁ = (u_inv * ·) ⁻¹' B₁ := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      have hmul_one : u_inv * InfiniteAdeleRing.ringEquiv_mixedSpace F
          (radialIdele F g₀ : AdeleRing (𝓞 F) F).1 = 1 := by
        rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one]
        exact map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)
      have hmul_one' : InfiniteAdeleRing.ringEquiv_mixedSpace F
          (radialIdele F g₀ : AdeleRing (𝓞 F) F).1 * u_inv = 1 := by
        rw [mul_comm, hmul_one]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [← mul_assoc, hmul_one, one_mul]
      · intro hx
        exact ⟨u_inv * x, hx, by rw [← mul_assoc, hmul_one', one_mul]⟩
    rw [him_pre]
    exact Metric.isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hE_open : IsOpen E := by
    have heq_pre : E = (fun q : V × V ↦ (q.1, q.2 + z_inf * q.1)) ⁻¹' box := by
      ext q
      simp only [E, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨p, hp, hpq⟩ ↦ by
          rw [← hpq]
          simpa [shear_inv] using hp,
        fun hq ↦ ⟨(q.1, q.2 + z_inf * q.1), hq, Prod.ext rfl (add_sub_cancel_right _ _)⟩⟩
    rw [heq_pre]
    exact ((hopen_s _).prod (hopen_s _)).preimage
      (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
  have hnorm_rad : ∀ g₀ : ℝ≥0ˣ,
      mixedEmbedding.norm
        (InfiniteAdeleRing.ringEquiv_mixedSpace F (radialIdele F g₀ : AdeleRing (𝓞 F) F).1) =
        ((g₀ : ℝ≥0) : ℝ) := by
    intro g₀
    have hd_ne : d_F ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hg_nn : (0 : ℝ) ≤ ((g₀ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [hr_rad_smul g₀, mixedEmbedding.norm_smul, map_one, mul_one,
      abs_of_nonneg (Real.rpow_nonneg hg_nn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hg_nn, inv_mul_cancel₀ hd_ne, Real.rpow_one]
  have hvol_E : (volume.prod volume) P₀ < (volume.prod volume) E := by
    let A₁ : Set V := (s₁ * ·) '' B₁
    let A₂ : Set V := (s₂ * ·) '' B₁
    have hA₁_open : IsOpen A₁ := hopen_s (ρ_idele * t₁⁻¹)
    have hA₂_open : IsOpen A₂ := hopen_s (ρ_idele * t₂⁻¹)
    have hvol_box : (volume.prod volume) E = (volume.prod volume) box := by
      rw [Measure.prod_apply hE_open.measurableSet]
      have hslice : ∀ u₁ : V,
          volume (Prod.mk u₁ ⁻¹' E) = A₁.indicator (fun _ ↦ volume A₂) u₁ := by
        intro u₁
        by_cases hu₁ : u₁ ∈ A₁
        · rw [Set.indicator_of_mem hu₁]
          have hpre_u₁ : Prod.mk u₁ ⁻¹' E = (fun u₂ : V ↦ u₂ + z_inf * u₁) ⁻¹' A₂ := by
            ext u₂
            simp only [E, box, Set.mem_preimage, Set.mem_image, Set.mem_prod]
            constructor
            · rintro ⟨⟨v₁, v₂⟩, ⟨_, hv₂⟩, hpq⟩
              have hv₁_eq : v₁ = u₁ := congrArg Prod.fst hpq
              have hv₂_eq : v₂ - z_inf * v₁ = u₂ := congrArg Prod.snd hpq
              rw [← hv₂_eq, hv₁_eq, sub_add_cancel]
              exact hv₂
            · intro hmem
              exact ⟨(u₁, u₂ + z_inf * u₁), ⟨hu₁, hmem⟩, Prod.ext rfl (add_sub_cancel_right _ _)⟩
          rw [hpre_u₁]
          exact (measurePreserving_add_right volume (z_inf * u₁)).measure_preimage
            hA₂_open.measurableSet.nullMeasurableSet
        · rw [Set.indicator_of_notMem hu₁]
          have hemp : Prod.mk u₁ ⁻¹' E = ∅ := by
            ext u₂
            simp only [E, box, Set.mem_preimage, Set.mem_image, Set.mem_prod,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨v₁, _⟩, ⟨hv₁, _⟩, hpq⟩
            have hv₁_eq : v₁ = u₁ := congrArg Prod.fst hpq
            exact hu₁ (hv₁_eq ▸ hv₁)
          rw [hemp, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator_const hA₁_open.measurableSet, mul_comm, ← Measure.prod_prod]
    rw [hvol_box]
    dsimp only [P₀, box]
    rw [Measure.prod_prod, Measure.prod_prod, volume_image_mul_left, volume_image_mul_left,
      hnorm_rad (ρ_idele * t₁⁻¹), hnorm_rad (ρ_idele * t₂⁻¹)]
    have hprod_s : (((ρ_idele * t₁⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
        (((ρ_idele * t₂⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) = C_vol := by
      have hρ_coe : ((ρ_idele : ℝ≥0) : ℝ) = Real.sqrt τ_val := rfl
      rw [Units.val_mul, Units.val_mul, NNReal.coe_mul, NNReal.coe_mul,
        Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, NNReal.coe_inv, NNReal.coe_inv,
        hρ_coe]
      have ht₁_ne : ((t₁ : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t₁.ne_zero
      have ht₂_ne : ((t₂ : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t₂.ne_zero
      calc (Real.sqrt τ_val * ((t₁ : ℝ≥0) : ℝ)⁻¹) * (Real.sqrt τ_val * ((t₂ : ℝ≥0) : ℝ)⁻¹)
          = (Real.sqrt τ_val) ^ 2 * (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ))⁻¹ := by ring
        _ = (C_vol * (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ))) *
              (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ))⁻¹ := by
            rw [Real.sq_sqrt hτ_pos.le]
            rfl
        _ = C_vol := mul_inv_cancel_right₀ (mul_ne_zero ht₁_ne ht₂_ne) C_vol
    have hrhs_real : ENNReal.ofReal (((ρ_idele * t₁⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * volume B₁ *
        (ENNReal.ofReal (((ρ_idele * t₂⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * volume B₁) =
        ENNReal.ofReal ((volume P₀).toReal + 1) := by
      have hb1 : volume B₁ = ENNReal.ofReal (volume B₁).toReal :=
        (ENNReal.ofReal_toReal (Metric.isBounded_ball.measure_lt_top).ne).symm
      rw [hb1, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg)]
      congr 1
      calc (((ρ_idele * t₁⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * (volume B₁).toReal *
            ((((ρ_idele * t₂⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * (volume B₁).toReal)
          = ((((ρ_idele * t₁⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
              (((ρ_idele * t₂⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)) * ((volume B₁).toReal ^ 2) := by ring
        _ = C_vol * (volume B₁).toReal ^ 2 := by rw [hprod_s]
        _ = (volume P₀).toReal + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hB₁_ne_zero)
    have hP₀_prod : volume (parallelepiped (latticeBasis F)) *
        volume (parallelepiped (latticeBasis F)) = ENNReal.ofReal (volume P₀).toReal := by
      have hvp : (volume.prod volume : Measure (V × V)) = volume := rfl
      rw [← Measure.prod_prod, hvp, ENNReal.ofReal_toReal hP₀_lt_top.ne]
    rw [hrhs_real, hP₀_prod]
    exact ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
      |>.mpr (lt_add_one _)
  let ι_Z : 𝓞 F × 𝓞 F → V × V := fun r ↦
    (mixedEmbedding F (algebraMap (𝓞 F) F r.1), mixedEmbedding F (algebraMap (𝓞 F) F r.2))
  have hcov_P₀ : ∀ p : V × V, ∃ r : 𝓞 F × 𝓞 F, p - ι_Z r ∈ P₀ := by
    intro p
    obtain ⟨r₁, hr₁⟩ := InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm p.1)
    obtain ⟨r₂, hr₂⟩ := InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm p.2)
    refine ⟨(r₁, r₂), ?_, ?_⟩
    · rw [map_sub, RingEquiv.apply_symm_apply,
        ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at hr₁
      exact hr₁
    · rw [map_sub, RingEquiv.apply_symm_apply,
        ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at hr₂
      exact hr₂
  have hball_le_one : ∀ u : V, u ∈ B₁ → ‖u‖ ≤ 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact hu.le
  have hE_bdd : Bornology.IsBounded E := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖s₁‖ (‖s₂‖ + ‖z_inf‖ * ‖s₁‖), ?_⟩
    rintro _ ⟨⟨_, _⟩, ⟨⟨u₁, hu₁, hu₁_eq⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩, rfl⟩
    dsimp only at hu₁_eq hu₂_eq
    rw [← hu₁_eq, ← hu₂_eq]
    have hu₁_le : ‖u₁‖ ≤ 1 := hball_le_one u₁ hu₁
    have hu₂_le : ‖u₂‖ ≤ 1 := hball_le_one u₂ hu₂
    have h1 : ‖s₁ * u₁‖ ≤ ‖s₁‖ :=
      (norm_mul_le s₁ u₁).trans ((mul_le_mul_of_nonneg_left hu₁_le (norm_nonneg s₁)).trans_eq
        (mul_one _))
    have h2 : ‖s₂ * u₂ - z_inf * (s₁ * u₁)‖ ≤ ‖s₂‖ + ‖z_inf‖ * ‖s₁‖ := by
      have hs₂ : ‖s₂ * u₂‖ ≤ ‖s₂‖ :=
        (norm_mul_le s₂ u₂).trans ((mul_le_mul_of_nonneg_left hu₂_le (norm_nonneg s₂)).trans_eq
          (mul_one _))
      have hz₁ : ‖z_inf * (s₁ * u₁)‖ ≤ ‖z_inf‖ * ‖s₁‖ :=
        (norm_mul_le z_inf (s₁ * u₁)).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg z_inf))
      exact (norm_sub_le _ _).trans (add_le_add hs₂ hz₁)
    change max ‖s₁ * u₁‖ ‖s₂ * u₂ - z_inf * (s₁ * u₁)‖ ≤ _
    exact max_le_max h1 h2
  have hZ_fin : {r : 𝓞 F × 𝓞 F | ((E - {ι_Z r}) ∩ P₀).Nonempty}.Finite := by
    let L₁ := idealLattice F 1
    have _ : DiscreteTopology L₁ := inferInstance
    have _ : DiscreteTopology L₁.toAddSubgroup := inferInstanceAs (DiscreteTopology L₁)
    have hL₁_disc : IsDiscrete (L₁ : Set V) := DiscreteTopology.isDiscrete
    have hL₁_cl : IsClosed (L₁ : Set V) := L₁.toAddSubgroup.isClosed_of_discreteTopology
    have hdiff_bdd : Bornology.IsBounded (E - P₀) := hE_bdd.sub hP₀_comp.isBounded
    obtain ⟨R_d, hRd_sub⟩ := hdiff_bdd.subset_closedBall (0 : V × V)
    have hlat_fin : (Metric.closedBall (0 : V) R_d ∩ (L₁ : Set V)).Finite :=
      Metric.finite_isBounded_inter_isClosed hL₁_disc Metric.isBounded_closedBall hL₁_cl
    have h1_fin : {r : 𝓞 F | mixedEmbedding F (algebraMap (𝓞 F) F r) ∈
        Metric.closedBall (0 : V) R_d}.Finite := by
      refine (hlat_fin.preimage
        ((mixedEmbedding_injective F).comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)).injOn
          ).subset fun r hr ↦ ⟨hr, (mem_idealLattice F 1).mpr
            ⟨algebraMap (𝓞 F) F r, FractionalIdeal.coe_mem_one (𝓞 F)⁰ r, rfl⟩⟩
    refine (h1_fin.prod h1_fin).subset fun r ⟨q, ⟨p, hpE, _, rfl, hpq⟩, hqP⟩ ↦ ?_
    have hmem_ball : ι_Z r ∈ Metric.closedBall (0 : V × V) R_d := by
      refine hRd_sub ⟨p, hpE, q, hqP, ?_⟩
      have hpq' : p - ι_Z r = q := hpq
      rw [← hpq']
      exact sub_sub_cancel p (ι_Z r)
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hmem_ball
    exact ⟨Metric.mem_closedBall.mpr hmem_ball.1, Metric.mem_closedBall.mpr hmem_ball.2⟩
  have hex_pair : ∃ p₁ ∈ E, ∃ p₂ ∈ E, p₁ ≠ p₂ ∧ ∃ r : 𝓞 F × 𝓞 F, p₁ - p₂ = ι_Z r := by
    by_contra hno
    push Not at hno
    let S_r : Finset (𝓞 F × 𝓞 F) := hZ_fin.toFinset
    let A_r : (𝓞 F × 𝓞 F) → Set (V × V) := fun r ↦ (fun p ↦ p - ι_Z r) '' E ∩ P₀
    have hdisj : Set.PairwiseDisjoint (S_r : Set (𝓞 F × 𝓞 F)) A_r := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro q ⟨⟨p₁, hp₁, rfl⟩, _⟩ ⟨⟨p₂, hp₂, h2⟩, _⟩
      by_cases hp_eq : p₁ = p₂
      · subst hp_eq
        have hι_eq : ι_Z r₁ = ι_Z r₂ := by
          have hsub : p₁ - ι_Z r₁ = p₁ - ι_Z r₂ := h2.symm
          calc ι_Z r₁ = p₁ - (p₁ - ι_Z r₁) := (sub_sub_cancel p₁ (ι_Z r₁)).symm
            _ = p₁ - (p₁ - ι_Z r₂) := by rw [hsub]
            _ = ι_Z r₂ := sub_sub_cancel p₁ (ι_Z r₂)
        have hinj : Function.Injective (fun x : 𝓞 F ↦ mixedEmbedding F (algebraMap (𝓞 F) F x)) :=
          (mixedEmbedding_injective F).comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)
        exact hne (Prod.ext (hinj (congrArg Prod.fst hι_eq)) (hinj (congrArg Prod.snd hι_eq)))
      · have hdiff_eq : p₁ - p₂ = ι_Z (r₁ - r₂) := by
          have hsub : p₁ - ι_Z r₁ = p₂ - ι_Z r₂ := h2.symm
          have hι_sub : ι_Z (r₁ - r₂) = ι_Z r₁ - ι_Z r₂ :=
            Prod.ext (by simp [ι_Z, map_sub]) (by simp [ι_Z, map_sub])
          rw [hι_sub]
          exact sub_eq_sub_iff_sub_eq_sub.mp hsub
        exact hno p₁ hp₁ p₂ hp₂ hp_eq (r₁ - r₂) hdiff_eq
    have hE_cov : E ⊆ ⋃ r ∈ S_r, (fun p ↦ p + ι_Z r) '' A_r r := by
      intro p hpE
      obtain ⟨r, hrP⟩ := hcov_P₀ p
      have hr_mem : r ∈ S_r := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨p - ι_Z r, ⟨p, hpE, ι_Z r, rfl, rfl⟩, hrP⟩
      refine Set.mem_biUnion hr_mem ⟨p - ι_Z r, ⟨⟨p, hpE, rfl⟩, hrP⟩, sub_add_cancel p _⟩
    have _ : SecondCountableTopology V :=
      (InfiniteAdeleRing.homeomorphMixedSpace F).symm.secondCountableTopology
    have _ : BorelSpace V := inferInstance
    have _ : BorelSpace (V × V) := Prod.borelSpace
    have hA_meas : ∀ r, MeasurableSet (A_r r) := by
      intro r
      have him_eq : (fun p ↦ p - ι_Z r) '' E = (fun q ↦ q + ι_Z r) ⁻¹' E := by
        ext q
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ (sub_add_cancel p _).symm ▸ hp,
          fun hq ↦ ⟨q + ι_Z r, hq, add_sub_cancel_right q _⟩⟩
      dsimp only [A_r]
      rw [him_eq]
      exact (hE_open.preimage (continuous_add_const _)).measurableSet.inter
        hP₀_comp.isClosed.measurableSet
    have hvol_le : (volume.prod volume) E ≤ (volume.prod volume) P₀ := by
      calc (volume.prod volume) E
          ≤ (volume.prod volume) (⋃ r ∈ S_r, (fun p ↦ p + ι_Z r) '' A_r r) := measure_mono hE_cov
        _ ≤ ∑ r ∈ S_r, (volume.prod volume) ((fun p ↦ p + ι_Z r) '' A_r r) :=
            measure_biUnion_finset_le _ _
        _ = ∑ r ∈ S_r, (volume.prod volume) (A_r r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have him : (fun p ↦ p + ι_Z r) '' A_r r =
                Prod.map (fun x ↦ x - (ι_Z r).1) (fun y ↦ y - (ι_Z r).2) ⁻¹' A_r r := by
              ext p
              simp only [Set.mem_image, Set.mem_preimage]
              exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
                  rw [← hqp]
                  have hmap : Prod.map (fun x ↦ x - (ι_Z r).1) (fun y ↦ y - (ι_Z r).2)
                      (q + ι_Z r) = q :=
                    Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
                  rw [hmap]
                  exact hq,
                fun hp ↦ ⟨Prod.map (fun x ↦ x - (ι_Z r).1) (fun y ↦ y - (ι_Z r).2) p, hp,
                  Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩⟩
            rw [him]
            exact ((measurePreserving_sub_right volume (ι_Z r).1).prod
              (measurePreserving_sub_right volume (ι_Z r).2)).measure_preimage
              (hA_meas r).nullMeasurableSet
        _ = (volume.prod volume) (⋃ r ∈ S_r, A_r r) :=
            (measure_biUnion_finset hdisj fun r _ ↦ hA_meas r).symm
        _ ≤ (volume.prod volume) P₀ :=
            measure_mono (Set.iUnion₂_subset fun r _ ↦ Set.inter_subset_right)
    exact not_lt_of_ge hvol_le hvol_E
  obtain ⟨p₁, ⟨b₁, ⟨⟨u₁, hu₁, hu₁_eq⟩, ⟨v₁, hv₁, hv₁_eq⟩⟩, hb₁_eq⟩,
    p₂, ⟨b₂, ⟨⟨u₂, hu₂, hu₂_eq⟩, ⟨v₂, hv₂, hv₂_eq⟩⟩, hb₂_eq⟩, hp_ne, ⟨r₁, r₂⟩, hr_eq⟩ := hex_pair
  dsimp only at hu₁_eq hv₁_eq hu₂_eq hv₂_eq
  have hr_nz : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
    by_contra h0
    obtain ⟨hr₁0, hr₂0⟩ := not_or.mp h0
    have hr₁_eq : r₁ = 0 := not_ne_iff.mp hr₁0
    have hr₂_eq : r₂ = 0 := not_ne_iff.mp hr₂0
    apply hp_ne
    have hι0 : ι_Z (r₁, r₂) = 0 :=
      Prod.ext (by simp [ι_Z, hr₁_eq]) (by simp [ι_Z, hr₂_eq])
    exact sub_eq_zero.mp (hr_eq.trans hι0)
  have h1_eq : mixedEmbedding F (algebraMap (𝓞 F) F r₁) = s₁ * (u₁ - u₂) := by
    have hf := congrArg Prod.fst hr_eq
    rw [Prod.fst_sub, ← hb₁_eq, ← hb₂_eq] at hf
    dsimp only [shear_inv, ι_Z] at hf
    rw [← hu₁_eq, ← hu₂_eq] at hf
    rw [← hf, mul_sub]
  have h2_eq : z_inf * mixedEmbedding F (algebraMap (𝓞 F) F r₁) +
      mixedEmbedding F (algebraMap (𝓞 F) F r₂) = s₂ * (v₁ - v₂) := by
    have hs := congrArg Prod.snd hr_eq
    rw [Prod.snd_sub, ← hb₁_eq, ← hb₂_eq] at hs
    dsimp only [shear_inv, ι_Z] at hs
    rw [← hu₁_eq, ← hu₂_eq, ← hv₁_eq, ← hv₂_eq] at hs
    rw [h1_eq, ← hs]
    ring
  have hrad_exp : (Real.sqrt τ_val) ^ (d_F⁻¹) * 2 =
      R₀ * (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((2 * d_F)⁻¹) := by
    dsimp only [τ_val, R₀]
    have hprod_nn : (0 : ℝ) ≤ (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ_pos.le,
      show (1 / 2 : ℝ) * d_F⁻¹ = (2 * d_F)⁻¹ by ring,
      Real.mul_rpow hC_vol_pos.le hprod_nn]
    ring
  refine ⟨r₁, r₂, hr_nz, ?_, ?_⟩
  · change ‖c₁ * mixedEmbedding F (algebraMap (𝓞 F) F r₁)‖ ≤ _
    rw [h1_eq, ← mul_assoc, hc₁_s₁, hnorm_r_mul, ← hrad_exp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    calc ‖u₁ - u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_sub_le u₁ u₂
      _ ≤ 1 + 1 := add_le_add (hball_le_one u₁ hu₁) (hball_le_one u₂ hu₂)
      _ = 2 := by ring
  · change ‖c₂ * (z_inf * mixedEmbedding F (algebraMap (𝓞 F) F r₁) +
      mixedEmbedding F (algebraMap (𝓞 F) F r₂))‖ ≤ _
    rw [h2_eq, ← mul_assoc, hc₂_s₂, hnorm_r_mul, ← hrad_exp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    calc ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le v₁ v₂
      _ ≤ 1 + 1 := add_le_add (hball_le_one v₁ hv₁) (hball_le_one v₂ hv₂)
      _ = 2 := by ring

private lemma twoBlockUnipotentGL_two_entries {R : Type*} [CommRing R] (c : R) :
    (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ c)).val 0 0 = 1 ∧
    (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ c)).val 0 1 = c ∧
    (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ c)).val 1 0 = 0 ∧
    (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ c)).val 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twoBlockUnipotentGL_val_apply]
  · simp [twoBlockUnipotentGL_val_apply]
  · simp [twoBlockUnipotentGL_val_apply]
  · simp [twoBlockUnipotentGL_val_apply]

/-- **Rank-Two Adelic Blichfeldt Ratio Bound**: there exists $c_{F, 2} > 0$ depending only on $F$
such that whenever $\|a_2\|_{\mathbb{A}_F} \le H_{\left(\begin{smallmatrix} 1 & z \\ 0 & 1
\end{smallmatrix}\right)\mathrm{diag}(a_1, a_2)}(\eta)$ for all $\eta \in F^2 \setminus \{0\}$, we
have $\|a_1\|_{\mathbb{A}_F} / \|a_2\|_{\mathbb{A}_F} \ge c_{F, 2}$. -/
theorem two_by_two_ratio_ge (F : Type*) [Field F] [NumberField F] :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (z : AdeleRing (𝓞 F) F) (a₁ a₂ : IdeleGroup (𝓞 F) F),
        (∀ η : Fin 2 → F, η ≠ 0 →
          ((ideleNorm a₂ : ℝ≥0) : ℝ) ≤
            adelicRowHeight
              (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z) * diagonalGL ![a₁, a₂]) η) →
        c₂ ≤ ((ideleNorm a₁ : ℝ≥0) : ℝ) / ((ideleNorm a₂ : ℝ≥0) : ℝ) := by
  obtain ⟨W₁, hW₁_comp, _, hW₁_fac⟩ := exists_compact_normOne_idele F
  let Ω_W : Set (GL (Fin 2) (AdeleRing (𝓞 F) F)) :=
    diagonalGL '' (Set.univ.pi fun _ : Fin 2 ↦ W₁)
  have hΩ_W_comp : IsCompact Ω_W :=
    (isCompact_univ_pi fun _ ↦ hW₁_comp).image continuous_diagonalGL
  obtain ⟨C_W, hCW_pos, hCW_bnd⟩ := exists_compact_rightMul_height_bound hΩ_W_comp
  obtain ⟨R₀, hR₀_pos, hblich⟩ := blichfeldt_mixedSpace_pair F
  let d_F : ℕ := Module.finrank ℚ F
  let K_const : ℝ := C_W * (Real.sqrt 2 * R₀) ^ d_F
  have hK_pos : 0 < K_const :=
    mul_pos hCW_pos (pow_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hR₀_pos) d_F)
  let c₂ : ℝ := (K_const ^ 2)⁻¹
  refine ⟨c₂, inv_pos.mpr (sq_pos_of_pos hK_pos), fun z a₁ a₂ hmin ↦ ?_⟩
  let t₁ : ℝ≥0ˣ := ideleNorm a₁
  let t₂ : ℝ≥0ˣ := ideleNorm a₂
  obtain ⟨q₁, ε₁, hε₁, ha₁⟩ := hW₁_fac a₁
  obtain ⟨q₂, ε₂, hε₂, ha₂⟩ := hW₁_fac a₂
  let z' : AdeleRing (𝓞 F) F :=
    algebraMap F (AdeleRing (𝓞 F) F) (q₁⁻¹ : Fˣ) * z *
      algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F)
  obtain ⟨q₀, z_f, hz_f, hza⟩ :=
    (FiniteAdeleRing.denseRange_algebraMap (𝓞 F) F).exists_mem_open
      ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).vadd (-z'.2))
      ⟨-z'.2, 0, (FiniteAdeleRing.integralAdeles (𝓞 F) F).zero_mem, by simp⟩
  let z'' : AdeleRing (𝓞 F) F := z' + algebraMap F (AdeleRing (𝓞 F) F) q₀
  have hz''_int : z''.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    have heq_f : z''.2 = z_f := by
      have hza' : -z'.2 + z_f = algebraMap F (FiniteAdeleRing (𝓞 F) F) q₀ := hza
      change z'.2 + algebraMap F (FiniteAdeleRing (𝓞 F) F) q₀ = z_f
      rw [← hza']
      abel
    rw [heq_f]
    exact SetLike.mem_coe.mp hz_f
  obtain ⟨r₁, r₂, hr_nz, harch₁, harch₂⟩ :=
    hblich t₁ t₂ (InfiniteAdeleRing.ringEquiv_mixedSpace F z''.1)
  let r₁_F : F := algebraMap (𝓞 F) F r₁
  let r₂_F : F := algebraMap (𝓞 F) F r₂
  let η_test : Fin 2 → F := ![r₁_F * (q₁⁻¹ : Fˣ), (r₂_F + r₁_F * q₀) * (q₂⁻¹ : Fˣ)]
  have hη_ne : η_test ≠ 0 := by
    intro h0
    have h00 : r₁_F * (q₁⁻¹ : Fˣ) = 0 := congrFun h0 0
    have h01 : (r₂_F + r₁_F * q₀) * (q₂⁻¹ : Fˣ) = 0 := congrFun h0 1
    have hr₁0 : r₁_F = 0 := (mul_eq_zero.mp h00).resolve_right (Units.ne_zero _)
    have hr₂0 : r₂_F = 0 := by
      have hadd0 := (mul_eq_zero.mp h01).resolve_right (Units.ne_zero _)
      rw [hr₁0, zero_mul, add_zero] at hadd0
      exact hadd0
    rcases hr_nz with h1 | h2
    · exact h1 ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).mp hr₁0)
    · exact h2 ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).mp hr₂0)
  let g_orig := twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z) * diagonalGL ![a₁, a₂]
  let g_rad := twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z'') * realArchDiagGL ![t₁, t₂]
  have hrow_eq : adelicRowHeight (g_orig * diagonalGL ![ε₁⁻¹, ε₂⁻¹]) η_test =
      adelicRowHeight g_rad ![r₁_F, r₂_F] := by
    let γ_tr : GL (Fin 2) F :=
      twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ q₀) * diagonalGL ![q₁⁻¹, q₂⁻¹]
    have hη_γ : ![r₁_F, r₂_F] ᵥ* γ_tr.val = η_test := by
      funext j
      fin_cases j
      · dsimp only [γ_tr, η_test]
        simp [coe_diagonalGL, Matrix.vecMul, dotProduct]
      · dsimp only [γ_tr, η_test]
        simp [coe_diagonalGL, Matrix.vecMul, dotProduct]
        ring
    have hmat_id : rationalGLHom (𝓞 F) F 2 γ_tr * (g_orig * diagonalGL ![ε₁⁻¹, ε₂⁻¹]) = g_rad := by
      have ha₁_val : (a₁ : AdeleRing (𝓞 F) F) *
            ((ε₁⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) =
          algebraMap F (AdeleRing (𝓞 F) F) (q₁ : F) *
            (radialIdele F t₁ : AdeleRing (𝓞 F) F) := by
        have h1 : a₁ * ε₁⁻¹ = IdeleGroup.unitEmbedding (𝓞 F) F q₁ * radialIdele F t₁ := by
          rw [ha₁, mul_inv_cancel_right]
        exact congrArg Units.val h1
      have ha₂_val : (a₂ : AdeleRing (𝓞 F) F) *
            ((ε₂⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) =
          algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) *
            (radialIdele F t₂ : AdeleRing (𝓞 F) F) := by
        have h2 : a₂ * ε₂⁻¹ = IdeleGroup.unitEmbedding (𝓞 F) F q₂ * radialIdele F t₂ := by
          rw [ha₂, mul_inv_cancel_right]
        exact congrArg Units.val h2
      have hq₁_inv : algebraMap F (AdeleRing (𝓞 F) F) ((q₁⁻¹ : Fˣ) : F) *
          algebraMap F (AdeleRing (𝓞 F) F) (q₁ : F) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hq₂_inv : algebraMap F (AdeleRing (𝓞 F) F) ((q₂⁻¹ : Fˣ) : F) *
          algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hγ_val : ∀ i j : Fin 2, (rationalGLHom (𝓞 F) F 2 γ_tr).val i j =
          algebraMap F (AdeleRing (𝓞 F) F)
            ((twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ q₀)).val i j *
              ((![q₁⁻¹, q₂⁻¹] j : Fˣ) : F)) := fun i j ↦ by
        rw [rationalGLHom_val_apply]
        dsimp only [γ_tr]
        rw [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal]
      have hrh_val : ∀ i j : Fin 2, (g_orig * diagonalGL ![ε₁⁻¹, ε₂⁻¹]).val i j =
          (twoBlockUnipotentGL (by omega : 1 ≤ 2) (fun _ ↦ z)).val i j *
            (((![a₁, a₂] j : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
              ((![ε₁⁻¹, ε₂⁻¹] j : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) := fun i j ↦ by
        dsimp only [g_orig]
        rw [Units.val_mul, Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.mul_diagonal,
          Matrix.mul_diagonal, mul_assoc]
      obtain ⟨hU_q00, hU_q01, hU_q10, hU_q11⟩ := twoBlockUnipotentGL_two_entries q₀
      obtain ⟨hU_z00, hU_z01, hU_z10, hU_z11⟩ := twoBlockUnipotentGL_two_entries z
      obtain ⟨hU_w00, hU_w01, hU_w10, hU_w11⟩ := twoBlockUnipotentGL_two_entries z''
      apply Units.ext
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
      · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ_val, hγ_val, hrh_val, hrh_val]
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal,
          hU_q00, hU_z00, hU_q01, hU_z10, hU_w00]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, mul_zero,
          add_zero]
        rw [ha₁_val, ← mul_assoc, hq₁_inv, one_mul]
      · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ_val, hγ_val, hrh_val, hrh_val]
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal,
          hU_q00, hU_z01, hU_q01, hU_z11, hU_w01]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
          map_mul]
        rw [ha₂_val]
        dsimp only [z'', z']
        calc algebraMap F (AdeleRing (𝓞 F) F) ((q₁⁻¹ : Fˣ) : F) *
                (z * (algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) *
                  (radialIdele F t₂ : AdeleRing (𝓞 F) F))) +
              algebraMap F (AdeleRing (𝓞 F) F) q₀ *
                algebraMap F (AdeleRing (𝓞 F) F) ((q₂⁻¹ : Fˣ) : F) *
                (algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) *
                  (radialIdele F t₂ : AdeleRing (𝓞 F) F))
            = (algebraMap F (AdeleRing (𝓞 F) F) ((q₁⁻¹ : Fˣ) : F) * z *
                algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) +
                algebraMap F (AdeleRing (𝓞 F) F) q₀ *
                  (algebraMap F (AdeleRing (𝓞 F) F) ((q₂⁻¹ : Fˣ) : F) *
                    algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F))) *
                (radialIdele F t₂ : AdeleRing (𝓞 F) F) := by ring
          _ = (algebraMap F (AdeleRing (𝓞 F) F) ((q₁⁻¹ : Fˣ) : F) * z *
                algebraMap F (AdeleRing (𝓞 F) F) (q₂ : F) +
                algebraMap F (AdeleRing (𝓞 F) F) q₀) *
                (radialIdele F t₂ : AdeleRing (𝓞 F) F) := by
              rw [hq₂_inv, mul_one]
      · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ_val, hγ_val, hrh_val, hrh_val]
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal,
          hU_q10, hU_z00, hU_q11, hU_z10, hU_w10]
        simp only [zero_mul, map_zero, mul_zero, add_zero]
      · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ_val, hγ_val, hrh_val, hrh_val]
        dsimp only [g_rad]
        rw [Units.val_mul, coe_realArchDiagGL, Matrix.mul_diagonal,
          hU_q10, hU_z01, hU_q11, hU_z11, hU_w11]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
          one_mul, map_zero, zero_add]
        rw [ha₂_val, ← mul_assoc, hq₂_inv, one_mul]
    rw [← hη_γ, ← adelicRowHeight_rationalGL_mul, hmat_id]
  let B_step : ℝ := R₀ * (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((2 * (d_F : ℝ))⁻¹)
  have hB_nn : 0 ≤ B_step :=
    mul_nonneg hR₀_pos.le (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hrad_le : adelicRowHeight g_rad ![r₁_F, r₂_F] ≤
      (Real.sqrt 2 * R₀) ^ d_F * Real.sqrt (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ)) := by
    have hpow_B : (Real.sqrt 2 * B_step) ^ d_F =
        (Real.sqrt 2 * R₀) ^ d_F * Real.sqrt (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ)) := by
      dsimp only [B_step]
      have hprod_nn : (0 : ℝ) ≤ (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hd_ne : (d_F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      rw [← mul_assoc, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hprod_nn,
        show (2 * (d_F : ℝ))⁻¹ * (d_F : ℝ) = 1 / 2 by field_simp [hd_ne],
        ← Real.sqrt_eq_rpow]
      rfl
    rw [← hpow_B]
    exact adelicRowHeight_rad_two_by_two_le t₁ t₂ z'' hz''_int hr_nz hB_nn harch₁ harch₂
  have hmem_Ω : diagonalGL (![ε₁, ε₂] : Fin 2 → IdeleGroup (𝓞 F) F) ∈ Ω_W := by
    refine ⟨![ε₁, ε₂], ?_, rfl⟩
    intro i _
    fin_cases i
    · exact hε₁
    · exact hε₂
  have hd_inv : diagonalGL (![ε₁⁻¹, ε₂⁻¹] : Fin 2 → IdeleGroup (𝓞 F) F) *
      diagonalGL ![ε₁, ε₂] = 1 := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp
      · simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have ht₂_le : ((t₂ : ℝ≥0) : ℝ) ≤
      K_const * Real.sqrt (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ)) := by
    calc ((t₂ : ℝ≥0) : ℝ)
        ≤ adelicRowHeight g_orig η_test := hmin η_test hη_ne
      _ = adelicRowHeight ((g_orig * diagonalGL ![ε₁⁻¹, ε₂⁻¹]) * diagonalGL ![ε₁, ε₂]) η_test := by
          rw [mul_assoc, hd_inv, mul_one]
      _ ≤ C_W * adelicRowHeight (g_orig * diagonalGL ![ε₁⁻¹, ε₂⁻¹]) η_test :=
          hCW_bnd _ hmem_Ω _ _
      _ = C_W * adelicRowHeight g_rad ![r₁_F, r₂_F] := by rw [hrow_eq]
      _ ≤ C_W * ((Real.sqrt 2 * R₀) ^ d_F * Real.sqrt (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ))) :=
          mul_le_mul_of_nonneg_left hrad_le hCW_pos.le
      _ = K_const * Real.sqrt (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ)) := by
          dsimp only [K_const]
          ring
  have ht₁_pos : (0 : ℝ) < ((t₁ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t₁.ne_zero.bot_lt
  have ht₂_pos : (0 : ℝ) < ((t₂ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t₂.ne_zero.bot_lt
  have hsq_le : ((t₂ : ℝ≥0) : ℝ) ^ 2 ≤
      K_const ^ 2 * (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ)) := by
    have hpow := pow_le_pow_left₀ ht₂_pos.le ht₂_le 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg ht₁_pos.le ht₂_pos.le)] at hpow
  have hlin_t : ((t₂ : ℝ≥0) : ℝ) ≤ K_const ^ 2 * ((t₁ : ℝ≥0) : ℝ) := by
    nlinarith [ht₂_pos, hsq_le]
  rw [le_div_iff₀ ht₂_pos]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)).mpr hlin_t

end Blichfeldt

end AutomorphicForm.RankinSelberg
end PaperLib
