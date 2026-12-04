/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicPeriodicFourier

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Maximal Two-Block Parabolic Constant-Term Telescoping

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicPeriodicFourier`, this module
identifies maximal
two-block proper parabolic unipotent quotients with finite products of $F \backslash \mathbb{A}_F$,
proves vanishing of the product integral of smoothed cusp forms, and establishes the general
finite-product probability telescoping identity:

1. **Maximal two-block parabolic constant-term telescoping**:
   `AutomorphicForm.twoBlockUnipotentGL`, `AutomorphicForm.twoBlockUnipotentGL_val_apply`,
   `AutomorphicForm.twoBlockUnipotentGL_inv_apply`, `AutomorphicForm.twoBlockUnipotentGL_zero`,
   `AutomorphicForm.twoBlockUnipotentGL_add`, `AutomorphicForm.integral_twoBlockUnipotent_eq_zero`,
   and `AutomorphicForm.pi_prob_telescope_sum`.

## Main declarations

- `AutomorphicForm.twoBlockUnipotentGL`, `AutomorphicForm.twoBlockUnipotentGL_val_apply`,
  `AutomorphicForm.twoBlockUnipotentGL_inv_apply`, `AutomorphicForm.twoBlockUnipotentGL_zero`,
  `AutomorphicForm.twoBlockUnipotentGL_add`,
  `AutomorphicForm.integral_twoBlockUnipotent_eq_zero`,
  `AutomorphicForm.pi_prob_telescope_sum`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section ParabolicTelescoping

private lemma secondCountableTopology_adelicAddQuotient_pt (F : Type*) [Field F] [NumberField F] :
    SecondCountableTopology (AdelicAddQuotient F) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
  exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology

private lemma continuous_integral_slice_prob {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {F : X × Y → ℂ} (hF : Continuous F) :
    Continuous (fun x : X ↦ ∫ y : Y, F (x, y) ∂μ) := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hF).continuousOn
  refine continuous_iff_continuousAt.mpr fun _ ↦ ?_
  exact MeasureTheory.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ⟨B, Filter.Eventually.of_forall fun x ↦
      Filter.Eventually.of_forall fun y ↦ hB ⟨(x, y), Set.mem_univ _, rfl⟩⟩
    (Filter.Eventually.of_forall fun _ ↦
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Upper-right $r \times (n - r)$ unipotent radical embedding
$u_{r, n - r}(X) = I_n + \bigl(\begin{smallmatrix} 0 & X \\ 0 & 0 \end{smallmatrix}\bigr) \in
\mathrm{GL}_n(A)$. -/
def twoBlockUnipotentGL {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X : Fin r × Fin (n - r) → A) : GL (Fin n) A where
  val := 1 + Matrix.of fun i j : Fin n ↦
    if hi : i.1 < r then
      if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
    else 0
  inv := 1 - Matrix.of fun i j : Fin n ↦
    if hi : i.1 < r then
      if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
    else 0
  val_inv := by
    let N : Matrix (Fin n) (Fin n) A := Matrix.of fun i j : Fin n ↦
      if hi : i.1 < r then
        if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
      else 0
    have hsq : N * N = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < r
      · have hnot : ¬ r ≤ k.1 := by omega
        simp [N, hk, hnot]
      · simp [N, hk]
    change (1 + N) * (1 - N) = 1
    calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  inv_val := by
    let N : Matrix (Fin n) (Fin n) A := Matrix.of fun i j : Fin n ↦
      if hi : i.1 < r then
        if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
      else 0
    have hsq : N * N = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < r
      · have hnot : ¬ r ≤ k.1 := by omega
        simp [N, hk, hnot]
      · simp [N, hk]
    change (1 - N) * (1 + N) = 1
    calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]

@[simp, grind =]
theorem twoBlockUnipotentGL_val_apply {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X : Fin r × Fin (n - r) → A) (i j : Fin n) :
    (twoBlockUnipotentGL hr X).val i j =
      (if i = j then 1 else 0) +
        if hi : i.1 < r then
          if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
        else 0 := by
  change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) A) i j = _
  simp [Matrix.one_apply]

@[simp, grind =]
theorem twoBlockUnipotentGL_inv_apply {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X : Fin r × Fin (n - r) → A) (i j : Fin n) :
    ((twoBlockUnipotentGL hr X)⁻¹).val i j =
      (if i = j then 1 else 0) -
        if hi : i.1 < r then
          if hj : r ≤ j.1 then X (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
        else 0 := by
  change (1 - Matrix.of _ : Matrix (Fin n) (Fin n) A) i j = _
  simp [Matrix.one_apply]

@[simp, grind =]
theorem twoBlockUnipotentGL_zero {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A] :
    twoBlockUnipotentGL hr (0 : Fin r × Fin (n - r) → A) = 1 := by
  apply Units.ext
  ext i j
  simp [Matrix.one_apply]

theorem twoBlockUnipotentGL_add {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X Y : Fin r × Fin (n - r) → A) :
    twoBlockUnipotentGL hr (X + Y) = twoBlockUnipotentGL hr X * twoBlockUnipotentGL hr Y := by
  apply Units.ext
  let M : (Fin r × Fin (n - r) → A) → Matrix (Fin n) (Fin n) A := fun Z ↦
    Matrix.of fun i j : Fin n ↦
      if hi : i.1 < r then
        if hj : r ≤ j.1 then Z (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) else 0
      else 0
  have hM_mul : M X * M Y = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < r
    · have hnot : ¬ r ≤ k.1 := by omega
      simp [M, hk, hnot]
    · simp [M, hk]
  have hM_add : M (X + Y) = M X + M Y := by
    ext i j
    by_cases hi : i.1 < r
    · by_cases hj : r ≤ j.1
      · simp [M, hi, hj]
      · simp [M, hi, hj]
    · simp [M, hi]
  change 1 + M (X + Y) = (1 + M X) * (1 + M Y)
  rw [hM_add]
  calc 1 + (M X + M Y) = 1 + M X + M Y + M X * M Y := by rw [hM_mul, add_zero, add_assoc]
    _ = (1 + M X) * (1 + M Y) := by noncomm_ring

private def twoBlockPartition (n r : ℕ) : ParabolicBlockPartition n where
  numBlocks := 2
  blockOf i := if i.1 < r then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma isProperBlockPartition_twoBlock {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    IsProperBlockPartition (twoBlockPartition n r) := by
  refine ⟨le_rfl, fun i j hij ↦ ?_, fun b ↦ ?_⟩
  · dsimp only [twoBlockPartition]
    by_cases hi : i.1 < r
    · by_cases hj : j.1 < r
      · simp [hi, hj]
      · simp [hi, hj]
    · have hj : ¬ j.1 < r := by
        have : i.1 ≤ j.1 := hij
        omega
      simp [hi, hj]
  · fin_cases b
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [twoBlockPartition]
      have h0 : 0 < r := hr1
      simp [h0]
    · refine ⟨⟨r, hrn⟩, ?_⟩
      dsimp only [twoBlockPartition]
      simp

private lemma twoBlockUnipotentGL_inv {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (X : Fin r × Fin (n - r) → A) :
    (twoBlockUnipotentGL hr X)⁻¹ = twoBlockUnipotentGL hr (-X) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← twoBlockUnipotentGL_add, add_neg_cancel, twoBlockUnipotentGL_zero]

private lemma twoBlockUnipotentGL_mem_blockUnipotentSubgroup {n r : ℕ} (hr : r ≤ n)
    {A : Type*} [CommRing A] (X : Fin r × Fin (n - r) → A) :
    twoBlockUnipotentGL hr X ∈ blockUnipotentSubgroup (twoBlockPartition n r) A := by
  have hval : ∀ Y : Fin r × Fin (n - r) → A,
      (∀ i j : Fin n, (twoBlockPartition n r).blockOf i = (twoBlockPartition n r).blockOf j →
        (twoBlockUnipotentGL hr Y).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      (∀ i j : Fin n, (twoBlockPartition n r).blockOf j < (twoBlockPartition n r).blockOf i →
        (twoBlockUnipotentGL hr Y).val i j = 0) := by
    intro Y
    refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
    · dsimp only [twoBlockPartition] at hij
      by_cases hi : i.1 < r
      · have hj : j.1 < r := by
          by_contra hnj
          simp [hi, hnj] at hij
        have hnot : ¬ r ≤ j.1 := by omega
        change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) A) i j = _
        simp [hi, hnot]
      · change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) A) i j = _
        simp [hi]
    · dsimp only [twoBlockPartition] at hji
      have hi_not : ¬ i.1 < r := by
        intro hi
        by_cases hj : j.1 < r
        · simp [hi, hj] at hji
        · simp [hi, hj] at hji
      change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) A) i j = 0
      rw [Matrix.add_apply, Matrix.one_apply_ne (fun heq ↦ lt_irrefl _ (heq ▸ hji))]
      simp [hi_not]
  rw [mem_blockUnipotentSubgroup_iff, twoBlockUnipotentGL_inv]
  exact ⟨(hval X).1, (hval X).2, (hval (-X)).1, (hval (-X)).2⟩

/-- Vanishing of the product probability integral of a smoothed cusp form over the maximal
two-block unipotent quotient $(F \backslash \mathbb{A}_F)^{r \times (n - r)}$ ($1 \le r < n$). -/
theorem integral_twoBlockUnipotent_eq_zero {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    (∫ q : Fin r × Fin (n - r) → AdelicAddQuotient F,
      smoothCuspForm ω π ψ Kf x
        (twoBlockUnipotentGL hrn.le (fun p ↦ Quotient.out (q p)) * g)
      ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F)) = 0 := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : SecondCountableTopology (AdelicAddQuotient F) :=
    secondCountableTopology_adelicAddQuotient_pt F
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  have _ : Measure.IsAddHaarMeasure (adelicAddQuotientProbMeasure F) :=
    isAddHaarMeasure_adelicAddQuotientProbMeasure F
  let P := twoBlockPartition n r
  let U_ad := blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)
  let Γ_U := rationalUnipotentSubgroup (𝓞 F) F P
  let Q_U := RightCosetQuotient Γ_U
  let _ : MeasurableSpace Q_U := borel Q_U
  have _ : BorelSpace Q_U := ⟨rfl⟩
  let Idx := Fin r × Fin (n - r)
  let μ_pi : Measure (Idx → AdelicAddQuotient F) :=
    Measure.pi fun _ ↦ adelicAddQuotientProbMeasure F
  let toU : (Idx → AdeleRing (𝓞 F) F) → U_ad :=
    fun X ↦ ⟨twoBlockUnipotentGL hrn.le X, twoBlockUnipotentGL_mem_blockUnipotentSubgroup hrn.le X⟩
  let fromU : U_ad → (Idx → AdeleRing (𝓞 F) F) :=
    fun u p ↦ u.1.val ⟨p.1.1, p.1.2.trans hrn⟩ ⟨p.2.1 + r, by omega⟩
  have hleft_inv : Function.LeftInverse fromU toU := by
    intro X
    funext ⟨i, j⟩
    dsimp only [fromU, toU]
    change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) ⟨i.1, _⟩ ⟨j.1 + r, _⟩ = X (i, j)
    have hne : (⟨i.1, i.2.trans hrn⟩ : Fin n) ≠ ⟨j.1 + r, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    have hi : i.1 < r := i.2
    have hj : r ≤ j.1 + r := Nat.le_add_left r j.1
    simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
    congr 1
    exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_right j.1 r))
  have hright_inv : Function.RightInverse fromU toU := by
    intro u
    apply Subtype.ext
    apply Units.ext
    ext a b
    obtain ⟨hdiag, hlow, _, _⟩ := (mem_blockUnipotentSubgroup_iff P).mp u.2
    by_cases ha : a.1 < r
    · by_cases hb : r ≤ b.1
      · have hne : a ≠ b := fun h ↦ by
          subst h
          omega
        change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) a b = u.1.val a b
        rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
        simp only [Matrix.of_apply, ha, hb, ↓reduceDIte, fromU]
        exact congrArg₂ (fun i' j' ↦ u.1.val i' j') (Fin.ext rfl)
          (Fin.ext (Nat.sub_add_cancel hb))
      · have hab_eq : P.blockOf a = P.blockOf b := by
          have hb_lt : b.1 < r := not_le.mp hb
          dsimp only [P, twoBlockPartition]
          simp [ha, hb_lt]
        rw [hdiag a b hab_eq]
        change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) a b = _
        simp [ha, hb]
    · by_cases hb : b.1 < r
      · have hlt_b : P.blockOf b < P.blockOf a := by
          dsimp only [P, twoBlockPartition]
          simp [ha, hb]
        rw [hlow a b hlt_b]
        change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) a b = 0
        have hne : a ≠ b := fun h ↦ by
          subst h
          exact ha hb
        simp [ha, Matrix.one_apply_ne hne]
      · have hab_eq : P.blockOf a = P.blockOf b := by
          dsimp only [P, twoBlockPartition]
          simp [ha, hb]
        rw [hdiag a b hab_eq]
        change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) a b = _
        simp [ha]
  have hfromU_cont : Continuous fromU := by
    have hval_cont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        (g.val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))) := Units.continuous_val
    exact continuous_pi fun p ↦ (continuous_apply _).comp ((continuous_apply _).comp
      (hval_cont.comp continuous_subtype_val))
  have htoU_add : ∀ X Y : Idx → AdeleRing (𝓞 F) F, toU (X + Y) = toU X * toU Y :=
    fun X Y ↦ Subtype.ext (twoBlockUnipotentGL_add hrn.le X Y)
  have hmem_rat_iff : ∀ X : Idx → AdeleRing (𝓞 F) F,
      toU X ∈ Γ_U ↔ ∀ p : Idx, X p ∈ AdeleRing.principalSubgroup (𝓞 F) F := by
    intro X
    rw [mem_rationalUnipotentSubgroup_iff]
    constructor
    · rintro ⟨u₀, _, hu₀_eq⟩ p
      have hval := congrArg (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        g.val ⟨p.1.1, p.1.2.trans hrn⟩ ⟨p.2.1 + r, by omega⟩) hu₀_eq
      have hrhs : (toU X).1.val ⟨p.1.1, p.1.2.trans hrn⟩ ⟨p.2.1 + r, by omega⟩ = X p :=
        congrFun (hleft_inv X) p
      rw [hrhs] at hval
      exact ⟨u₀.val ⟨p.1.1, p.1.2.trans hrn⟩ ⟨p.2.1 + r, by omega⟩, hval⟩
    · intro hall
      choose X₀ hX₀ using hall
      refine ⟨twoBlockUnipotentGL hrn.le X₀,
        twoBlockUnipotentGL_mem_blockUnipotentSubgroup hrn.le X₀, ?_⟩
      apply Units.ext
      ext i j
      change (1 + Matrix.of _ : Matrix (Fin n) (Fin n) F).map (algebraMap F _) i j =
        (1 + Matrix.of _ : Matrix (Fin n) (Fin n) _) i j
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add]
      congr 1
      · by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      · by_cases hi : i.1 < r
        · by_cases hj : r ≤ j.1
          · simp [hi, hj, hX₀]
          · simp [hi, hj]
        · simp [hi]
  let bwd : Q_U → (Idx → AdelicAddQuotient F) :=
    Quotient.lift (fun u p ↦ QuotientAddGroup.mk (fromU u p)) fun u₁ u₂ hrel ↦ by
      have hmem : u₂ * u₁⁻¹ ∈ Γ_U := QuotientGroup.rightRel_apply.mp hrel
      have hdiff : toU (fromU u₂ - fromU u₁) = u₂ * u₁⁻¹ := by
        have hmul : toU (fromU u₂ - fromU u₁) * u₁ = u₂ := by
          calc toU (fromU u₂ - fromU u₁) * u₁
              = toU (fromU u₂ - fromU u₁) * toU (fromU u₁) := by rw [hright_inv u₁]
            _ = toU ((fromU u₂ - fromU u₁) + fromU u₁) := (htoU_add _ _).symm
            _ = toU (fromU u₂) := by rw [sub_add_cancel]
            _ = u₂ := hright_inv u₂
        exact eq_mul_inv_of_mul_eq hmul
      rw [← hdiff, hmem_rat_iff] at hmem
      funext p
      rw [QuotientAddGroup.eq]
      have hp := hmem p
      simpa only [Pi.sub_apply, sub_eq_add_neg, add_comm] using hp
  have hbwd_cont : Continuous bwd := by
    refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
    have hcomp : bwd ∘ Quotient.mk (QuotientGroup.rightRel Γ_U) =
        fun u p ↦ QuotientAddGroup.mk (fromU u p) := rfl
    have hpre_eq : (bwd ∘ Quotient.mk (QuotientGroup.rightRel Γ_U)) ⁻¹' W =
        (fun u p ↦ QuotientAddGroup.mk (fromU u p)) ⁻¹' W := by rw [hcomp]
    change IsOpen ((bwd ∘ Quotient.mk (QuotientGroup.rightRel Γ_U)) ⁻¹' W)
    rw [hpre_eq]
    exact hW.preimage (continuous_pi fun p ↦
      continuous_quot_mk.comp ((continuous_apply p).comp hfromU_cont))
  let fwd : (Idx → AdelicAddQuotient F) → Q_U :=
    fun q ↦ Quotient.mk (QuotientGroup.rightRel Γ_U) (toU (fun p ↦ Quotient.out (q p)))
  have hleft_bwd : Function.LeftInverse fwd bwd := by
    intro z
    obtain ⟨u, rfl⟩ := Quotient.exists_rep z
    change Quotient.mk (QuotientGroup.rightRel Γ_U)
      (toU (fun p ↦ Quotient.out (QuotientAddGroup.mk (fromU u p) : AdelicAddQuotient F))) =
      Quotient.mk (QuotientGroup.rightRel Γ_U) u
    refine Quotient.sound ?_
    change QuotientGroup.rightRel Γ_U _ u
    rw [QuotientGroup.rightRel_apply]
    let X_out : Idx → AdeleRing (𝓞 F) F :=
      fun p ↦ Quotient.out (QuotientAddGroup.mk (fromU u p) : AdelicAddQuotient F)
    have hdiff : u * (toU X_out)⁻¹ = toU (fromU u - X_out) := by
      have hmul : toU (fromU u - X_out) * toU X_out = u := by
        rw [← htoU_add, sub_add_cancel, hright_inv u]
      exact (eq_mul_inv_of_mul_eq hmul).symm
    rw [hdiff, hmem_rat_iff]
    intro p
    have hout : (QuotientAddGroup.mk (X_out p) : AdelicAddQuotient F) =
        QuotientAddGroup.mk (fromU u p) := QuotientAddGroup.out_eq' _
    simpa only [Pi.sub_apply, sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hout
  have hright_bwd : Function.RightInverse fwd bwd := by
    intro q
    funext p
    change QuotientAddGroup.mk (fromU (toU (fun p' ↦ Quotient.out (q p'))) p) = q p
    rw [hleft_inv]
    exact QuotientAddGroup.out_eq' (q p)
  have _ : CompactSpace Q_U := compactSpace_quotient_rationalUnipotent F P
  have _ : IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set (AdeleRing (𝓞 F) F)) :=
    (AdeleRing.principalSubgroup (𝓞 F) F).isClosed_of_discreteTopology
  have _ : T3Space (AdelicAddQuotient F) :=
    QuotientAddGroup.instT3Space (AdeleRing.principalSubgroup (𝓞 F) F)
  have hfwd_cont : Continuous fwd := by
    refine continuous_def.mpr fun W hW ↦ ?_
    have hpre_eq : fwd ⁻¹' W = (bwd '' Wᶜ)ᶜ := by
      ext q
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      constructor
      · rintro hq ⟨z, hzW, rfl⟩
        rw [hleft_bwd z] at hq
        exact hzW hq
      · intro hnot
        by_contra hq
        exact hnot ⟨fwd q, hq, hright_bwd q⟩
    rw [hpre_eq, isOpen_compl_iff]
    exact (hW.isClosed_compl.isCompact.image hbwd_cont).isClosed
  let μU : Measure Q_U := Measure.map fwd μ_pi
  have hpos_pi : Measure.IsOpenPosMeasure μ_pi := by
    refine ⟨fun V hV ⟨q₀, hq₀⟩ ↦ ?_⟩
    obtain ⟨I, U, hU_op, hIU_sub⟩ := isOpen_pi_iff.mp hV q₀ hq₀
    let U' : Idx → Set (AdelicAddQuotient F) :=
      fun p ↦ if p ∈ I then U p else Set.univ
    have hbox_sub : Set.univ.pi U' ⊆ V := fun q hq ↦
      hIU_sub fun p hp ↦ by
        have hp' : p ∈ I := Finset.mem_coe.mp hp
        have hqp : q p ∈ U' p := hq p (Set.mem_univ p)
        simpa only [U', hp', ↓reduceIte] using hqp
    refine fun hzero ↦ ?_
    have hbox_zero : μ_pi (Set.univ.pi U') = 0 := measure_mono_null hbox_sub hzero
    rw [Measure.pi_pi] at hbox_zero
    obtain ⟨p, _, hp0⟩ := Finset.prod_eq_zero_iff.mp hbox_zero
    by_cases hp : p ∈ I
    · simp only [U', hp, ↓reduceIte] at hp0
      exact Measure.IsOpenPosMeasure.open_pos (U p) (hU_op p hp).1 ⟨q₀ p, (hU_op p hp).2⟩ hp0
    · simp [U', hp] at hp0
  have hposU : Measure.IsOpenPosMeasure μU := by
    refine ⟨fun W hW ⟨z, hz⟩ ↦ ?_⟩
    rw [Measure.map_apply hfwd_cont.measurable hW.measurableSet]
    exact @Measure.IsOpenPosMeasure.open_pos _ _ _ _ hpos_pi (fwd ⁻¹' W) (hW.preimage hfwd_cont)
      ⟨bwd z, by
        rw [Set.mem_preimage, hleft_bwd z]
        exact hz⟩
  have _ : IsProbabilityMeasure μ_pi := inferInstance
  have _ : IsProbabilityMeasure μU :=
    ⟨by rw [Measure.map_apply hfwd_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfinU : IsFiniteMeasure μU := inferInstance
  have hinvU : IsRightInvariantCosetMeasure Γ_U μU := by
    intro u₀
    have hrm_eq : rightMulCoset Γ_U u₀ ∘ fwd =
        fwd ∘ (fun q : Idx → AdelicAddQuotient F ↦
          q + fun p ↦ QuotientAddGroup.mk (fromU u₀ p)) := by
      funext q
      rw [Function.comp_apply, Function.comp_apply, rightMulCoset_mk]
      refine hleft_bwd.injective ?_
      change bwd (Quotient.mk _ (toU (fun p ↦ Quotient.out (q p)) * u₀)) =
        bwd (fwd (q + fun p ↦ QuotientAddGroup.mk (fromU u₀ p)))
      rw [hright_bwd]
      have hu₀ : u₀ = toU (fromU u₀) := (hright_inv u₀).symm
      conv_lhs => rw [hu₀, ← htoU_add]
      funext p
      change QuotientAddGroup.mk (fromU (toU _) p) = _
      rw [hleft_inv]
      change QuotientAddGroup.mk (Quotient.out (q p) + fromU u₀ p) =
        q p + QuotientAddGroup.mk (fromU u₀ p)
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
    have hrm_cont : Continuous (rightMulCoset Γ_U u₀) := by
      have hc := hfwd_cont.comp (continuous_add_const
        (fun p ↦ (QuotientAddGroup.mk (fromU u₀ p) : AdelicAddQuotient F)))
      have heq_r : rightMulCoset Γ_U u₀ = (rightMulCoset Γ_U u₀ ∘ fwd) ∘ bwd := by
        funext z
        simp [Function.comp_apply, hleft_bwd z]
      rw [heq_r, hrm_eq]
      exact hc.comp hbwd_cont
    rw [Measure.map_map hrm_cont.measurable hfwd_cont.measurable, hrm_eq,
      ← Measure.map_map hfwd_cont.measurable (continuous_add_const _).measurable]
    congr 1
    have hpi_add : (fun q : Idx → AdelicAddQuotient F ↦
        q + fun p ↦ QuotientAddGroup.mk (fromU u₀ p)) =
        fun q p ↦ q p + QuotientAddGroup.mk (fromU u₀ p) := rfl
    rw [hpi_add]
    exact (MeasureTheory.measurePreserving_pi
      (fun _ : Idx ↦ adelicAddQuotientProbMeasure F)
      (fun _ : Idx ↦ adelicAddQuotientProbMeasure F)
      (f := fun (p : Idx) (x : AdelicAddQuotient F) ↦
        x + QuotientAddGroup.mk (fromU u₀ p))
      fun p ↦ MeasureTheory.measurePreserving_add_right
        (adelicAddQuotientProbMeasure F)
        (QuotientAddGroup.mk (fromU u₀ p))).map_eq
  have hzero := parabolicConstantTerm_smoothCuspForm_eq_zero hπ hψ hKf
    (isProperBlockPartition_twoBlock hr1 hrn) μU hposU hfinU hinvU x g
  rw [parabolicConstantTerm_def] at hzero
  have hmeas_pct : Continuous (parabolicConstantTermIntegrand (𝓞 F) F P
      (smoothCuspForm ω π ψ Kf x) g) := by
    refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
    have hpre_f : (parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf x) g ∘
        Quotient.mk (QuotientGroup.rightRel Γ_U)) ⁻¹' W =
        (fun u : U_ad ↦ smoothCuspForm ω π ψ Kf x (u.1 * g)) ⁻¹' W := by
      ext u
      simp only [Set.mem_preimage, Function.comp_apply]
      rw [parabolicConstantTermIntegrand_mk P (smoothCuspForm_rationalGL_mul hπ hψ hKf x) g u]
    change IsOpen ((parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf x) g ∘
      Quotient.mk (QuotientGroup.rightRel Γ_U)) ⁻¹' W)
    rw [hpre_f]
    exact hW.preimage ((continuous_smoothCuspForm hπ hψ hKf x).comp
      (continuous_subtype_val.mul continuous_const))
  rw [integral_map hfwd_cont.aemeasurable hmeas_pct.aestronglyMeasurable] at hzero
  rw [← hzero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  exact (parabolicConstantTermIntegrand_mk P
    (smoothCuspForm_rationalGL_mul hπ hψ hKf x) g
    (toU (fun p ↦ Quotient.out (q p)))).symm

/-- **Finite Product Probability Telescoping Identity**: for any continuous complex-valued function
$\Phi : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{C}$ on a compact second-countable probability space
$(\alpha, \mu)$ and basepoint $a_0 \in \alpha$,
$\Phi(a_0, \dots, a_0) - \int \Phi\,d\mu^{\otimes m}$ equals the finite sum over
$l : \mathrm{Fin}\,m$ of integrated one-variable slice differences. -/
theorem pi_prob_telescope_sum {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a₀ : α) :
    ∀ (m : ℕ) {Φ : (Fin m → α) → ℂ}, Continuous Φ →
      Φ (fun _ ↦ a₀) - (∫ q : Fin m → α, Φ q ∂Measure.pi (fun _ ↦ μ)) =
        ∑ l : Fin m,
          ∫ p : Fin l.1 → α,
            (Φ (fun i : Fin m ↦ if h : i.1 < l.1 then p ⟨i.1, h⟩ else a₀) -
              ∫ z : α,
                Φ (fun i : Fin m ↦
                  if h : i.1 < l.1 then p ⟨i.1, h⟩
                  else if i.1 = l.1 then z else a₀) ∂μ)
            ∂Measure.pi (fun _ ↦ μ)
  | 0, Φ, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : ∀ q : Fin 0 → α, Φ q = Φ (fun _ ↦ a₀) :=
      fun q ↦ congrArg Φ (Subsingleton.elim q _)
    simp_rw [hconst]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  | m + 1, Φ, hΦ => by
    rw [Fin.sum_univ_succ]
    have h0_const : ∀ p : Fin (0 : Fin (m + 1)).1 → α,
        (Φ (fun i : Fin (m + 1) ↦ if h : i.1 < (0 : Fin (m + 1)).1 then p ⟨i.1, h⟩ else a₀) -
          ∫ z : α,
            Φ (fun i : Fin (m + 1) ↦
              if h : i.1 < (0 : Fin (m + 1)).1 then p ⟨i.1, h⟩
              else if i.1 = (0 : Fin (m + 1)).1 then z else a₀) ∂μ) =
        Φ (fun _ ↦ a₀) - ∫ z : α, Φ (Fin.cons z (fun _ ↦ a₀)) ∂μ := by
      intro p
      refine congrArg₂ HSub.hSub (congrArg Φ (funext fun i ↦ ?_)) ?_
      · simp
      · refine integral_congr_ae
          (Filter.Eventually.of_forall fun z ↦ congrArg Φ (funext fun i ↦ ?_))
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp
        · simp
    simp_rw [h0_const]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hih : ∀ z : α,
        Φ (Fin.cons z (fun _ ↦ a₀)) -
          (∫ q' : Fin m → α, Φ (Fin.cons z q') ∂Measure.pi (fun _ ↦ μ)) =
          ∑ l : Fin m,
            ∫ p' : Fin l.1 → α,
              (Φ (Fin.cons z (fun j : Fin m ↦ if h : j.1 < l.1 then p' ⟨j.1, h⟩ else a₀)) -
                ∫ w : α,
                  Φ (Fin.cons z (fun j : Fin m ↦
                    if h : j.1 < l.1 then p' ⟨j.1, h⟩
                    else if j.1 = l.1 then w else a₀)) ∂μ)
              ∂Measure.pi (fun _ ↦ μ) :=
      fun z ↦ pi_prob_telescope_sum μ a₀ m
        (hΦ.comp (continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i))
    have hsymm_cons : ∀ {k : ℕ} (r : α × (Fin k → α)),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0).symm r =
          Fin.cons (α := fun _ : Fin (k + 1) ↦ α) r.1 r.2 :=
      fun r ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hcons_cont : ∀ {k : ℕ},
        Continuous (fun r : α × (Fin k → α) ↦
          Fin.cons (α := fun _ : Fin (k + 1) ↦ α) r.1 r.2) := by
      intro k
      refine continuous_pi fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hfub_full : (∫ q : Fin (m + 1) → α, Φ q ∂Measure.pi (fun _ ↦ μ)) =
        ∫ z : α, (∫ q' : Fin m → α, Φ (Fin.cons z q') ∂Measure.pi (fun _ ↦ μ)) ∂μ := by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (α := fun _ : Fin (m + 1) ↦ α) (fun _ ↦ μ) 0
      rw [← hmp.symm.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ α) 0).symm)]
      simp_rw [hsymm_cons]
      have hint_prod : Integrable (fun r : α × (Fin m → α) ↦ Φ (Fin.cons r.1 r.2))
          (μ.prod (Measure.pi fun _ ↦ μ)) :=
        (hΦ.comp hcons_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact MeasureTheory.integral_prod _ hint_prod
    have hstep_l : ∀ l : Fin m,
        (∫ p : Fin (l.1 + 1) → α,
          (Φ (fun i : Fin (m + 1) ↦ if h : i.1 < l.1 + 1 then p ⟨i.1, h⟩ else a₀) -
            ∫ w : α,
              Φ (fun i : Fin (m + 1) ↦
                if h : i.1 < l.1 + 1 then p ⟨i.1, h⟩
                else if i.1 = l.1 + 1 then w else a₀) ∂μ)
          ∂Measure.pi (fun _ ↦ μ)) =
        ∫ z : α,
          (∫ p' : Fin l.1 → α,
            (Φ (Fin.cons z (fun j : Fin m ↦ if h : j.1 < l.1 then p' ⟨j.1, h⟩ else a₀)) -
              ∫ w : α,
                Φ (Fin.cons z (fun j : Fin m ↦
                  if h : j.1 < l.1 then p' ⟨j.1, h⟩
                  else if j.1 = l.1 then w else a₀)) ∂μ)
            ∂Measure.pi (fun _ ↦ μ)) ∂μ := by
      intro l
      let G : (Fin (l.1 + 1) → α) → ℂ := fun p ↦
        Φ (fun i : Fin (m + 1) ↦ if h : i.1 < l.1 + 1 then p ⟨i.1, h⟩ else a₀) -
          ∫ w : α,
            Φ (fun i : Fin (m + 1) ↦
              if h : i.1 < l.1 + 1 then p ⟨i.1, h⟩
              else if i.1 = l.1 + 1 then w else a₀) ∂μ
      have hG_cons : ∀ (z : α) (p' : Fin l.1 → α),
          G (Fin.cons z p') =
            Φ (Fin.cons z (fun j : Fin m ↦ if h : j.1 < l.1 then p' ⟨j.1, h⟩ else a₀)) -
              ∫ w : α,
                Φ (Fin.cons z (fun j : Fin m ↦
                  if h : j.1 < l.1 then p' ⟨j.1, h⟩
                  else if j.1 = l.1 then w else a₀)) ∂μ := by
        intro z p'
        dsimp only [G]
        refine congrArg₂ HSub.hSub (congrArg Φ (funext fun i ↦ ?_)) ?_
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp
          · simp only [Fin.val_succ, add_lt_add_iff_right, Fin.cons_succ]
            by_cases hj : j.1 < l.1
            · simp [hj]
              rfl
            · simp [hj]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦
            congrArg Φ (funext fun i ↦ ?_))
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp
          · simp only [Fin.val_succ, add_lt_add_iff_right, add_left_inj, Fin.cons_succ]
            by_cases hj : j.1 < l.1
            · simp [hj]
              rfl
            · simp [hj]
      have hG_cont : Continuous G := by
        refine (hΦ.comp (continuous_pi fun i ↦ ?_)).sub ?_
        · by_cases hi : i.1 < l.1 + 1
          · simpa [hi] using continuous_apply (⟨i.1, hi⟩ : Fin (l.1 + 1))
          · simpa [hi] using continuous_const
        · have hc_prod : Continuous (fun r : (Fin (l.1 + 1) → α) × α ↦
              Φ (fun i : Fin (m + 1) ↦
                if h : i.1 < l.1 + 1 then r.1 ⟨i.1, h⟩
                else if i.1 = l.1 + 1 then r.2 else a₀)) := by
            refine hΦ.comp (continuous_pi fun i ↦ ?_)
            by_cases hi : i.1 < l.1 + 1
            · simp only [hi, ↓reduceDIte]
              exact (continuous_apply (⟨i.1, hi⟩ : Fin (l.1 + 1))).comp continuous_fst
            · by_cases heq : i.1 = l.1 + 1
              · simpa [hi, heq] using continuous_snd
              · simpa [hi, heq] using continuous_const
          exact continuous_integral_slice_prob (F := fun r : (Fin (l.1 + 1) → α) × α ↦
            Φ (fun i : Fin (m + 1) ↦
              if h : i.1 < l.1 + 1 then r.1 ⟨i.1, h⟩
              else if i.1 = l.1 + 1 then r.2 else a₀)) hc_prod
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (α := fun _ : Fin (l.1 + 1) ↦ α) (fun _ ↦ μ) 0
      change (∫ p, G p ∂Measure.pi (fun _ ↦ μ)) = _
      rw [← hmp.symm.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (l.1 + 1) ↦ α) 0).symm)]
      simp_rw [hsymm_cons]
      have hint_G : Integrable (fun r : α × (Fin l.1 → α) ↦ G (Fin.cons r.1 r.2))
          (μ.prod (Measure.pi fun _ ↦ μ)) :=
        (hG_cont.comp hcons_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod _ hint_G]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦
        integral_congr_ae (Filter.Eventually.of_forall fun p' ↦ hG_cons z p'))
    simp_rw [Fin.val_succ, hstep_l]
    have hcont_term : ∀ l : Fin m, Continuous (fun z : α ↦
        ∫ p' : Fin l.1 → α,
          (Φ (Fin.cons z (fun j : Fin m ↦ if h : j.1 < l.1 then p' ⟨j.1, h⟩ else a₀)) -
            ∫ w : α,
              Φ (Fin.cons z (fun j : Fin m ↦
                if h : j.1 < l.1 then p' ⟨j.1, h⟩
                else if j.1 = l.1 then w else a₀)) ∂μ)
          ∂Measure.pi (fun _ ↦ μ)) := by
      intro l
      let F_term : α × (Fin l.1 → α) → ℂ := fun r ↦
        Φ (Fin.cons r.1 (fun j : Fin m ↦ if h : j.1 < l.1 then r.2 ⟨j.1, h⟩ else a₀)) -
          ∫ w : α,
            Φ (Fin.cons r.1 (fun j : Fin m ↦
              if h : j.1 < l.1 then r.2 ⟨j.1, h⟩
              else if j.1 = l.1 then w else a₀)) ∂μ
      have hFt_cont : Continuous F_term := by
        refine (hΦ.comp ?_).sub (continuous_integral_slice_prob
          (F := fun s : (α × (Fin l.1 → α)) × α ↦
            Φ (Fin.cons s.1.1 (fun j : Fin m ↦
              if h : j.1 < l.1 then s.1.2 ⟨j.1, h⟩
              else if j.1 = l.1 then s.2 else a₀))) (hΦ.comp ?_))
        · refine continuous_pi fun i ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact continuous_fst
          · simp only [Fin.cons_succ]
            by_cases hj : j.1 < l.1
            · simp only [hj, ↓reduceDIte]
              exact (continuous_apply (⟨j.1, hj⟩ : Fin l.1)).comp continuous_snd
            · simpa [hj] using continuous_const
        · refine continuous_pi fun i ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact continuous_fst.comp continuous_fst
          · simp only [Fin.cons_succ]
            by_cases hj : j.1 < l.1
            · simp only [hj, ↓reduceDIte]
              exact (continuous_apply (⟨j.1, hj⟩ : Fin l.1)).comp
                (continuous_snd.comp continuous_fst)
            · by_cases heq : j.1 = l.1
              · simpa [hj, heq] using continuous_snd
              · simpa [hj, heq] using continuous_const
      exact continuous_integral_slice_prob (F := F_term) hFt_cont
    rw [← integral_finsetSum Finset.univ fun l _ ↦
      (hcont_term l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    simp_rw [← hih]
    have hc1_c : Continuous (fun z : α ↦ Φ (Fin.cons z (fun _ ↦ a₀))) :=
      hΦ.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
    have hc1 : Integrable (fun z : α ↦ Φ (Fin.cons z (fun _ ↦ a₀))) μ :=
      hc1_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc2_c : Continuous (fun z : α ↦
        ∫ q' : Fin m → α, Φ (Fin.cons z q') ∂Measure.pi (fun _ ↦ μ)) :=
      continuous_integral_slice_prob (F := fun r : α × (Fin m → α) ↦ Φ (Fin.cons r.1 r.2))
        (hΦ.comp hcons_cont)
    have hc2 : Integrable (fun z : α ↦
        ∫ q' : Fin m → α, Φ (Fin.cons z q') ∂Measure.pi (fun _ ↦ μ)) μ :=
      hc2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hc1 hc2, hfub_full]
    ring

end ParabolicTelescoping

end AutomorphicForm.RankinSelberg

end PaperLib
