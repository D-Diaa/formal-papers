/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantForm
public import
  PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.HighestWeightLattice
public import
  PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantTriangular.Nonvanishing
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Rank-One Degree Pieces of the Positive Kostant Subring

For an index set `B` and integer Cartan matrix `A : Matrix B B ℤ`, this module constructs the
divided-power elements `posKostantEPow A i m` in `posKostantDeg A (m • Finsupp.single i 1)` and
establishes the rank-one `ℤ`-module identifications:

* `posKostantDegZeroEquiv : posKostantDeg A 0 ≃ₗ[ℤ] ℤ` via `posKostantCounit`.
* `posKostantDegNsmulSingleEquiv : posKostantDeg A (m • Finsupp.single i 1) ≃ₗ[ℤ] ℤ` via
  `posKostantEPow A i m`.

It also exports the degree-support and subalgebra helpers (`serreUEAProj_mul_pow_ι_serreE`,
`serreUEADeg_support_of_mem_excl`, `envelopingSubalgebra_serreNPlus_eq_sum_excl_mul_pow`,
`apply_tmul_ne_zero`) needed by the integral PBW splitting in `PositiveKostantSplit`.

## Main declarations

* `AlgebraicGeometry.Parahoric.posKostantEPow`,
  `AlgebraicGeometry.Parahoric.comul_dividedPower_ι_serreE`.
* `AlgebraicGeometry.Parahoric.posKostantDegZeroEquiv`,
  `AlgebraicGeometry.Parahoric.posKostantDegNsmulSingleEquiv`,
  `AlgebraicGeometry.Parahoric.posKostantDeg_nsmul_single_mem_zspan`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra PaperLib.LieModule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

section DividedPowerElements

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- `ι (serreE ℚ A i) ^ m` has Lie multidegree `m • single i 1`. -/
theorem pow_ι_serreE_mem_serreUEADeg (i : B) (m : ℕ) :
    UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m ∈
      serreUEADeg A (natToIntRootDeg (m • Finsupp.single i 1)) := by
  induction m with
  | zero =>
    simpa [pow_zero, zero_smul, natToIntRootDeg_zero] using SetLike.one_mem_graded (serreUEADeg A)
  | succ m ih =>
    rw [pow_succ, succ_nsmul, natToIntRootDeg_add]
    exact SetLike.mul_mem_graded ih (by
      simpa using ι_mem_serreUEADeg A (serreE_mem_serreLieDeg A i))

/-- `Associative.dividedPower m (ι (serreE ℚ A i))` has Lie multidegree `m • single i 1`. -/
theorem dividedPower_ι_serreE_mem_serreUEADeg (i : B) (m : ℕ) :
    Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ∈
      serreUEADeg A (natToIntRootDeg (m • Finsupp.single i 1)) := by
  rw [Associative.dividedPower_def]
  exact (serreUEADeg A _).smul_mem _ (pow_ι_serreE_mem_serreUEADeg A i m)

/-- `Associative.dividedPower m (ι (serreE ℚ A i))` lies in `posKostantSubring A`. -/
theorem dividedPower_ι_serreE_mem_posKostant (i : B) (m : ℕ) :
    Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ∈
      posKostantSubring A := by
  rw [mem_posKostantSubring_iff]
  refine ⟨TauCeti.dividedPower_serreE_mem A i m, ?_⟩
  rw [Associative.dividedPower_def]
  refine Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ?_ m) _
  rw [envelopingSubalgebra_eq_adjoin]
  exact Algebra.subset_adjoin
    ⟨serreE ℚ A i, serreESub_le_serreNPlus A i (serreE_mem_serreESub A i), rfl⟩

/-- The `m`-th divided power `(ι (serreE ℚ A i))⁽ᵐ⁾` viewed as an element of
`posKostantDeg A (m • Finsupp.single i 1)`. -/
noncomputable def posKostantEPow (i : B) (m : ℕ) :
    posKostantDeg A (m • Finsupp.single i 1) :=
  ⟨⟨Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)),
      dividedPower_ι_serreE_mem_posKostant A i m⟩,
    (mem_posKostantDeg_iff A (m • Finsupp.single i 1) _).mpr
      (dividedPower_ι_serreE_mem_serreUEADeg A i m)⟩

/-- Coercion of `posKostantEPow A i m` to `SerreUEA A`. -/
@[simp]
theorem coe_posKostantEPow (i : B) (m : ℕ) :
    ((posKostantEPow A i m : posKostantSubring A) : SerreUEA A) =
      Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
  rw [posKostantEPow]

/-- `posKostantEPow A i 0` is the multiplicative identity `1`. -/
@[simp]
theorem posKostantEPow_zero (i : B) :
    posKostantEPow A i 0 =
      ⟨1, (mem_posKostantDeg_iff A (0 • Finsupp.single i 1) 1).mpr (by
        simpa [zero_smul, natToIntRootDeg_zero] using SetLike.one_mem_graded (serreUEADeg A))⟩ := by
  ext
  simp [coe_posKostantEPow, Associative.dividedPower_zero]

/-- Rational comultiplication of `Associative.dividedPower n (ι (serreE ℚ A i))`. -/
theorem comul_dividedPower_ι_serreE (i : B) (n : ℕ) :
    Coalgebra.comul (R := ℚ)
        (Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) =
      ∑ k ∈ Finset.antidiagonal n,
        Associative.dividedPower k.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ⊗ₜ[ℚ]
          Associative.dividedPower k.2 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) :=
  TauCeti.UniversalEnvelopingAlgebra.comul_ι_dividedPower (Matrix.ToLieAlgebra ℚ A)
    (serreE ℚ A i) n

end DividedPowerElements

section DegreeAndSubalgebraHelpers

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- `serreUEAProj A δ` preserves `envelopingSubalgebra ℚ (serreNPlus A)`. -/
theorem serreUEAProj_mem_envelopingSubalgebra_serreNPlus {u : SerreUEA A}
    (hu : u ∈ envelopingSubalgebra ℚ (serreNPlus A)) (δ : B →₀ ℤ) :
    serreUEAProj A δ u ∈ envelopingSubalgebra ℚ (serreNPlus A) :=
  isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlus A)
    (fun _ hx ↦ lie_decompose_mem_serreNPlus A hx) u hu δ

/-- `serreUEAProj A δ` preserves `envelopingSubalgebra ℚ (serreNPlusExcluding A i)`. -/
theorem serreUEAProj_mem_envelopingSubalgebra_serreNPlusExcluding (i : B) {u : SerreUEA A}
    (hu : u ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i)) (δ : B →₀ ℤ) :
    serreUEAProj A δ u ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) :=
  isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlusExcluding A i)
    (fun _ hx ↦ lie_decompose_mem_serreNPlusExcluding A i hx) u hu δ

private theorem mul_mem_span_one_sup_iSup {P : (B →₀ ℤ) → Prop}
    (hP_add : ∀ {γ₁ γ₂}, P γ₁ → P γ₂ → P (γ₁ + γ₂)) :
    ∀ {a b : SerreUEA A},
      a ∈ Submodule.span ℚ {(1 : SerreUEA A)} ⊔ ⨆ γ ∈ {γ : B →₀ ℤ | P γ}, serreUEADeg A γ →
      b ∈ Submodule.span ℚ {(1 : SerreUEA A)} ⊔ ⨆ γ ∈ {γ : B →₀ ℤ | P γ}, serreUEADeg A γ →
      a * b ∈ Submodule.span ℚ {(1 : SerreUEA A)} ⊔
        ⨆ γ ∈ {γ : B →₀ ℤ | P γ}, serreUEADeg A γ := by
  let Spos : Submodule ℚ (SerreUEA A) := ⨆ γ ∈ {γ : B →₀ ℤ | P γ}, serreUEADeg A γ
  let S : Submodule ℚ (SerreUEA A) := Submodule.span ℚ {(1 : SerreUEA A)} ⊔ Spos
  intro a b ha hb
  obtain ⟨a0, ha0, a1, ha1, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b0, hb0, b1, hb1, rfl⟩ := Submodule.mem_sup.mp hb
  rw [add_mul, mul_add, mul_add]
  refine S.add_mem (S.add_mem ?_ ?_) (S.add_mem ?_ ?_)
  · rw [Submodule.mem_span_singleton] at ha0 hb0
    obtain ⟨qa, rfl⟩ := ha0; obtain ⟨qb, rfl⟩ := hb0
    refine Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨qa * qb, ?_⟩)
    simp [smul_smul, mul_comm]
  · rw [Submodule.mem_span_singleton] at ha0; obtain ⟨qa, rfl⟩ := ha0
    exact Submodule.mem_sup_right (by simpa using Spos.smul_mem qa hb1)
  · rw [Submodule.mem_span_singleton] at hb0; obtain ⟨qb, rfl⟩ := hb0
    exact Submodule.mem_sup_right (by simpa using Spos.smul_mem qb ha1)
  · refine Submodule.mem_sup_right ?_
    clear ha hb ha0 hb0
    induction ha1 using Submodule.iSup_induction' with
    | mem γ₁ x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hγ₁ x hx =>
        induction hb1 using Submodule.iSup_induction' with
        | mem γ₂ y hy =>
          induction hy using Submodule.iSup_induction' with
          | mem hγ₂ y hy =>
            exact Submodule.mem_iSup_of_mem (γ₁ + γ₂) <|
              Submodule.mem_iSup_of_mem (hP_add hγ₁ hγ₂) (SetLike.mul_mem_graded hx hy)
          | zero => simp
          | add u v _ _ hu hv => rw [mul_add]; exact Spos.add_mem hu hv
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add]; exact Spos.add_mem hu hv
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul]; exact Spos.add_mem hu hv
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact Spos.add_mem hu hv

/-- Any degree-`0` element of `envelopingSubalgebra ℚ (serreNPlus A)` is a scalar multiple of
`1`. -/
theorem envelopingSubalgebra_serreNPlus_deg_zero_le_span {u : SerreUEA A}
    (hu : u ∈ envelopingSubalgebra ℚ (serreNPlus A)) (hdeg : u ∈ serreUEADeg A 0) :
    u ∈ Submodule.span ℚ {(1 : SerreUEA A)} := by
  let S : Submodule ℚ (SerreUEA A) :=
    Submodule.span ℚ {(1 : SerreUEA A)} ⊔
      ⨆ γ ∈ {γ : B →₀ ℤ | IsPositiveRootDeg γ}, serreUEADeg A γ
  have h1 : (1 : SerreUEA A) ∈ S := Submodule.mem_sup_left (Submodule.subset_span rfl)
  let H : Subalgebra ℚ (SerreUEA A) :=
    { carrier := S
      mul_mem' := mul_mem_span_one_sup_iSup A isPositiveRootDeg_add
      one_mem' := h1
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1 }
  have hle : envelopingSubalgebra ℚ (serreNPlus A) ≤ H := by
    rw [envelopingSubalgebra_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (serreNPlus A).toSubmodule at hx
    rw [serreNPlus_toSubmodule_eq_iSup] at hx
    induction hx using Submodule.iSup_induction' with
    | mem γ x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hγ x hx =>
        exact Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem γ <|
          Submodule.mem_iSup_of_mem hγ (ι_mem_serreUEADeg A hx)
      | zero => simp
      | add u v _ _ hu hv => rw [map_add]; exact H.add_mem hu hv
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact H.add_mem hu hv
  obtain ⟨u0, hu0, u1, hu1, hu_eq⟩ := Submodule.mem_sup.mp (hle hu)
  have hu0_deg : u0 ∈ serreUEADeg A 0 := by
    rw [Submodule.mem_span_singleton] at hu0; obtain ⟨q, rfl⟩ := hu0
    exact (serreUEADeg A 0).smul_mem q (SetLike.one_mem_graded (serreUEADeg A))
  have hu1_0 : u1 = 0 := by
    have hsub : u1 = u - u0 := by rw [← hu_eq, add_sub_cancel_left]
    have hdisj : Disjoint (serreUEADeg A 0)
        (⨆ γ ∈ {γ : B →₀ ℤ | IsPositiveRootDeg γ}, serreUEADeg A γ) :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
        (isInternal_serreUEADeg A)).1.disjoint_biSup fun h ↦ h.ne_zero rfl
    exact Submodule.disjoint_def.1 hdisj u1 (hsub ▸ (serreUEADeg A 0).sub_mem hdeg hu0_deg) hu1
  rwa [← hu_eq, hu1_0, add_zero]

/-- Elements of `envelopingSubalgebra ℚ (serreNPlusExcluding A i)` decompose into `ℚ ∙ 1` and
degrees with at least one positive coordinate outside `i`. -/
theorem envelopingSubalgebra_serreNPlusExcluding_le_iSup (i : B) :
    (envelopingSubalgebra ℚ (serreNPlusExcluding A i)).toSubmodule ≤
      Submodule.span ℚ {(1 : SerreUEA A)} ⊔
        ⨆ γ ∈ {γ : B →₀ ℤ | (∀ j, 0 ≤ γ j) ∧ ∃ j, j ≠ i ∧ 0 < γ j},
          serreUEADeg A γ := by
  let Spos : Submodule ℚ (SerreUEA A) :=
    ⨆ γ ∈ {γ : B →₀ ℤ | (∀ j, 0 ≤ γ j) ∧ ∃ j, j ≠ i ∧ 0 < γ j}, serreUEADeg A γ
  let S : Submodule ℚ (SerreUEA A) := Submodule.span ℚ {(1 : SerreUEA A)} ⊔ Spos
  have h1 : (1 : SerreUEA A) ∈ S := Submodule.mem_sup_left (Submodule.subset_span rfl)
  let H : Subalgebra ℚ (SerreUEA A) :=
    { carrier := S
      mul_mem' := mul_mem_span_one_sup_iSup A fun ⟨hnn₁, j₁, hj₁, hpos₁⟩ ⟨hnn₂, _⟩ ↦
        ⟨fun j ↦ add_nonneg (hnn₁ j) (hnn₂ j), j₁, hj₁,
          by simpa using add_pos_of_pos_of_nonneg hpos₁ (hnn₂ j₁)⟩
      one_mem' := h1
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1 }
  change envelopingSubalgebra ℚ (serreNPlusExcluding A i) ≤ H
  rw [envelopingSubalgebra_eq_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ (serreNPlusExcluding A i).toSubmodule at hx
  rw [serreNPlusExcluding_toSubmodule_eq_iSup] at hx
  induction hx using Submodule.iSup_induction' with
  | mem γ x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hγ x hx =>
      by_cases hne_bot : ∃ j, j ≠ i ∧ 0 < γ j
      · obtain ⟨j, hj, hpos⟩ := hne_bot
        exact Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem γ <|
          Submodule.mem_iSup_of_mem ⟨hγ.pos.nonneg, j, hj, hpos⟩ (ι_mem_serreUEADeg A hx)
      · push Not at hne_bot
        have hsupp : ∀ j, j ≠ i → γ j = 0 := fun j hj ↦ le_antisymm (hne_bot j hj) (hγ.pos.nonneg j)
        let m : ℕ := (γ i).natAbs
        have hm_eq : (m : ℤ) = γ i := Int.natAbs_of_nonneg (hγ.pos.nonneg i)
        have hγ_eq : γ = m • Finsupp.single i 1 := by
          ext j; by_cases hj : j = i
          · subst hj; simp [hm_eq]
          · simp [hsupp j hj, hj]
        have hm2 : 2 ≤ m := by
          by_contra hm_lt
          rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
          · rw [hm0, zero_smul] at hγ_eq; exact hγ.pos.ne_zero hγ_eq
          · rw [hm1, one_smul] at hγ_eq; exact hγ.ne_single hγ_eq
        have hbot := serreLieDeg_nsmul_single_eq_bot A i hm2
        rw [hγ_eq, hbot, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact H.zero_mem
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact H.add_mem hu hv
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact H.add_mem hu hv

/-- Every nonzero graded component of `b ∈ U(serreNPlusExcluding A i)` either has degree `0` or
has a strictly positive entry outside `i`. -/
theorem serreUEADeg_support_of_mem_excl (i : B) {b : SerreUEA A}
    (hb : b ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i)) (δ : B →₀ ℤ)
    (hδ : serreUEAProj A δ b ≠ 0) :
    δ = 0 ∨ ((∀ j, 0 ≤ δ j) ∧ ∃ j, j ≠ i ∧ 0 < δ j) := by
  classical
  have hbδ : serreUEAProj A δ b ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) :=
    serreUEAProj_mem_envelopingSubalgebra_serreNPlusExcluding A i hb δ
  have hne : serreUEAProj A δ b ≠ 0 := hδ
  obtain ⟨u0, hu0, u1, hu1, hu_eq⟩ :=
    Submodule.mem_sup.mp (envelopingSubalgebra_serreNPlusExcluding_le_iSup A i hbδ)
  by_cases hδ0 : δ = 0
  · exact Or.inl hδ0
  · refine Or.inr ?_
    have hu0_deg : serreUEAProj A δ u0 = 0 := by
      rw [Submodule.mem_span_singleton] at hu0; obtain ⟨q, rfl⟩ := hu0
      exact serreUEAProj_of_mem_ne A
        ((serreUEADeg A 0).smul_mem q (SetLike.one_mem_graded _)) (Ne.symm hδ0)
    have hu1_ne : serreUEAProj A δ u1 ≠ 0 := by
      intro h0; apply hne
      have := congrArg (serreUEAProj A δ) hu_eq
      rw [map_add, hu0_deg, h0, add_zero, serreUEAProj_of_mem A (serreUEAProj_mem A b)] at this
      exact this.symm
    let Spos := ⨆ γ ∈ {γ : B →₀ ℤ | (∀ j, 0 ≤ γ j) ∧ ∃ j, j ≠ i ∧ 0 < γ j}, serreUEADeg A γ
    have hP : ∀ v ∈ Spos, serreUEAProj A δ v ≠ 0 →
        (∀ j, 0 ≤ δ j) ∧ ∃ j, j ≠ i ∧ 0 < δ j := by
      intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem γ v hv =>
        induction hv using Submodule.iSup_induction' with
        | mem hγ v hv =>
          intro hne'
          have heq : γ = δ := by
            by_contra hne''; exact hne' (serreUEAProj_of_mem_ne A hv hne'')
          rwa [← heq]
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add]; intro hne'
          by_cases hx0 : serreUEAProj A δ x = 0
          · rw [hx0, zero_add] at hne'; exact hy hne'
          · exact hx hx0
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]; intro hne'
        by_cases hx0 : serreUEAProj A δ x = 0
        · rw [hx0, zero_add] at hne'; exact hy hne'
        · exact hx hx0
    exact hP u1 hu1 hu1_ne

/-- A homogeneous element of `U(serreNPlusExcluding A i)` of degree `m • single i 1` is `0`
whenever `0 < m`, and a scalar multiple of `1` when `m = 0`. -/
theorem mem_envelopingSubalgebra_serreNPlusExcluding_deg_nsmul_single
    (i : B) (m : ℕ) {u : SerreUEA A}
    (hu : u ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i))
    (hdeg : u ∈ serreUEADeg A (natToIntRootDeg (m • Finsupp.single i 1))) :
    (m = 0 ∧ u ∈ Submodule.span ℚ {(1 : SerreUEA A)}) ∨ (0 < m ∧ u = 0) := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [zero_smul, natToIntRootDeg_zero] at hdeg
    exact Or.inl ⟨rfl, envelopingSubalgebra_serreNPlus_deg_zero_le_span A
      (envelopingSubalgebra_mono ℚ (serreNPlusExcluding_le_serreNPlus A i) hu) hdeg⟩
  · refine Or.inr ⟨Nat.pos_of_ne_zero hm, ?_⟩
    by_contra hu0
    have hne : serreUEAProj A (natToIntRootDeg (m • Finsupp.single i 1)) u ≠ 0 := by
      rwa [serreUEAProj_of_mem A hdeg]
    rcases serreUEADeg_support_of_mem_excl A i hu _ hne with h0 | ⟨_, j, hj, hpos⟩
    · have hi := DFunLike.congr_fun h0 i
      simp [hm] at hi
    · have hj0 : (natToIntRootDeg (m • Finsupp.single i 1)) j = 0 := by
        simp [Finsupp.single_eq_of_ne hj]
      omega

/-- Degree-`β` projection of `y * (ι (serreE ℚ A i)) ^ k`. -/
theorem serreUEAProj_mul_pow_ι_serreE (i : B) (β : B →₀ ℕ) (k : ℕ) (hk : k ≤ β i)
    (y : SerreUEA A) :
    serreUEAProj A (natToIntRootDeg β) (y * UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ k) =
      serreUEAProj A (natToIntRootDeg (β - k • Finsupp.single i 1)) y *
        UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ k := by
  classical
  let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
  change serreUEAProj A (natToIntRootDeg β) (y * e ^ k) = _
  conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) y, Finset.sum_mul, map_sum]
  have hek : e ^ k ∈ serreUEADeg A (natToIntRootDeg (k • Finsupp.single i 1)) :=
    pow_ι_serreE_mem_serreUEADeg A i k
  have hβ_eq : natToIntRootDeg (β - k • Finsupp.single i 1) +
      natToIntRootDeg (k • Finsupp.single i 1) = natToIntRootDeg β := by
    rw [← natToIntRootDeg_add]; congr 1
    ext j; by_cases hj : j = i
    · subst hj; simp [Nat.sub_add_cancel hk]
    · simp [hj]
  by_cases hmem : natToIntRootDeg (β - k • Finsupp.single i 1) ∈
      (DirectSum.decompose (serreUEADeg A) y).support
  · rw [Finset.sum_eq_single (natToIntRootDeg (β - k • Finsupp.single i 1))]
    · rw [serreUEAProj_of_mem A (hβ_eq ▸ SetLike.mul_mem_graded
        (DirectSum.decompose (serreUEADeg A) y _).2 hek), serreUEAProj_apply]
    · intro δ _ hne
      refine serreUEAProj_of_mem_ne A (SetLike.mul_mem_graded
        (DirectSum.decompose (serreUEADeg A) y δ).2 hek) ?_
      intro hadd
      exact hne (add_right_cancel (hadd.trans hβ_eq.symm))
    · intro habs; exact absurd hmem habs
  · have h0 : serreUEAProj A (natToIntRootDeg (β - k • Finsupp.single i 1)) y = 0 := by
      rw [serreUEAProj_apply]; simp [DFinsupp.notMem_support_iff.mp hmem]
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun δ hδ ↦ serreUEAProj_of_mem_ne A
      (SetLike.mul_mem_graded (DirectSum.decompose (serreUEADeg A) y δ).2 hek) ?_
    intro hadd
    exact hmem ((add_right_cancel (hadd.trans hβ_eq.symm)) ▸ hδ)

end DegreeAndSubalgebraHelpers

section RankOneDegrees

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

private noncomputable def posKostantOneDegZero : posKostantDeg A 0 :=
  ⟨1, (mem_posKostantDeg_iff A 0 1).mpr
    (natToIntRootDeg_zero.symm ▸ SetLike.one_mem_graded (serreUEADeg A))⟩

private theorem posKostantCounit_one : posKostantCounit A (posKostantOneDegZero A) = 1 := by
  have hq : ((posKostantCounit A (posKostantOneDegZero A) : ℤ) : ℚ) = 1 := by
    rw [intCast_posKostantCounit]
    change Coalgebra.counit (R := ℚ) (1 : SerreUEA A) = 1
    simp
  exact_mod_cast hq

/-- Integer scalar multiplication on `posKostantSubring A` coerces to `ℚ`-scalar multiplication on
`SerreUEA A`. -/
theorem coe_zsmul_posKostantSubring (z : ℤ) (a : posKostantSubring A) :
    ((z • a : posKostantSubring A) : SerreUEA A) = (z : ℚ) • (a : SerreUEA A) := by
  rw [zsmul_eq_mul, Subring.coe_mul, Subring.coe_intCast, ← zsmul_eq_mul,
    Int.cast_smul_eq_zsmul ℚ]

/-- Integer scalar multiplication on `posKostantDeg A β` coerces to `ℚ`-scalar multiplication on
`SerreUEA A`. -/
theorem coe_zsmul_posKostantDeg {β : B →₀ ℕ} (z : ℤ) (a : posKostantDeg A β) :
    ((z • a : posKostantDeg A β) : SerreUEA A) = (z : ℚ) • (a : SerreUEA A) := by
  rw [SetLike.val_smul, coe_zsmul_posKostantSubring]

/-- `posKostantDeg A 0` is isomorphic to `ℤ` via `posKostantCounit A` and `z ↦ z • 1`. -/
noncomputable def posKostantDegZeroEquiv : posKostantDeg A 0 ≃ₗ[ℤ] ℤ where
  toFun := posKostantCounit A
  invFun z := z • posKostantOneDegZero A
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    apply posKostantDegVal_injective A 0
    have hdeg0 : (x : SerreUEA A) ∈ serreUEADeg A 0 := by
      simpa [natToIntRootDeg_zero] using (mem_posKostantDeg_iff A 0 _).mp x.2
    have hspan := envelopingSubalgebra_serreNPlus_deg_zero_le_span A
      ((mem_posKostantSubring_iff A).mp x.1.2).2 hdeg0
    rw [Submodule.mem_span_singleton] at hspan
    obtain ⟨q, hq⟩ := hspan
    have hc : ((posKostantCounit A x : ℤ) : ℚ) = q := by
      rw [intCast_posKostantCounit, ← hq, map_smul]
      change q • Coalgebra.counit (R := ℚ) (1 : SerreUEA A) = q
      rw [Bialgebra.counit_one, smul_eq_mul, mul_one]
    rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg, hc, ← hq]
    rfl
  right_inv z := by
    rw [map_zsmul, posKostantCounit_one, smul_eq_mul, mul_one]

@[simp]
theorem posKostantDegZeroEquiv_symm_coe (z : ℤ) :
    (((posKostantDegZeroEquiv A).symm z : posKostantDeg A 0) : SerreUEA A) =
      (z : ℚ) • (1 : SerreUEA A) := by
  change ((z • posKostantOneDegZero A : posKostantDeg A 0) : SerreUEA A) = _
  rw [coe_zsmul_posKostantDeg]
  rfl

/-- `U(serreNPlus A)` is spanned by `U(serreNPlusExcluding A i) * (ι (serreE ℚ A i)) ^ m`. -/
theorem envelopingSubalgebra_serreNPlus_eq_sum_excl_mul_pow (i : B) :
    (envelopingSubalgebra ℚ (serreNPlus A)).toSubmodule ≤
      ⨆ m : ℕ, (envelopingSubalgebra ℚ (serreNPlusExcluding A i)).toSubmodule.map
        (LinearMap.mulRight ℚ (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m)) := by
  let E_excl := envelopingSubalgebra ℚ (serreNPlusExcluding A i)
  let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
  let S : Submodule ℚ (SerreUEA A) :=
    ⨆ m : ℕ, E_excl.toSubmodule.map (LinearMap.mulRight ℚ (e ^ m))
  have had : ∀ y ∈ E_excl, e * y - y * e ∈ E_excl := by
    intro y hy
    change y ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) at hy
    rw [envelopingSubalgebra_eq_adjoin] at hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨z, hz, rfl⟩
      have hlie : e * UniversalEnvelopingAlgebra.ι ℚ z -
          UniversalEnvelopingAlgebra.ι ℚ z * e =
          UniversalEnvelopingAlgebra.ι ℚ ⁅serreE ℚ A i, z⁆ := by
        rw [← Ring.lie_def]
        exact ((UniversalEnvelopingAlgebra.ι ℚ :
          Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ SerreUEA A).map_lie (serreE ℚ A i) z).symm
      change _ ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i)
      rw [hlie, envelopingSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin ⟨_, lie_serreE_mem_serreNPlusExcluding A i hz, rfl⟩
    · intro r
      have hcomm : e * algebraMap ℚ (SerreUEA A) r - algebraMap ℚ (SerreUEA A) r * e = 0 := by
        rw [Algebra.commutes, sub_self]
      rw [hcomm]; exact E_excl.zero_mem
    · intro a b _ _ ha hb
      have hadd : e * (a + b) - (a + b) * e = (e * a - a * e) + (e * b - b * e) := by
        noncomm_ring
      rw [hadd]; exact E_excl.add_mem ha hb
    · intro a b ha_mem hb_mem ha hb
      rw [← envelopingSubalgebra_eq_adjoin] at ha_mem hb_mem
      have hprod : e * (a * b) - (a * b) * e =
          (e * a - a * e) * b + a * (e * b - b * e) := by noncomm_ring
      rw [hprod]
      exact E_excl.add_mem (E_excl.mul_mem ha hb_mem) (E_excl.mul_mem ha_mem hb)
  have hS_excl : ∀ z ∈ serreNPlusExcluding A i, ∀ s ∈ S,
      UniversalEnvelopingAlgebra.ι ℚ z * s ∈ S := by
    intro z hz s hs
    induction hs using Submodule.iSup_induction' with
    | mem m s hs =>
      obtain ⟨y, hy, rfl⟩ := hs
      refine Submodule.mem_iSup_of_mem m ⟨UniversalEnvelopingAlgebra.ι ℚ z * y, ?_, ?_⟩
      · refine E_excl.mul_mem ?_ hy
        change UniversalEnvelopingAlgebra.ι ℚ z ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i)
        rw [envelopingSubalgebra_eq_adjoin]
        exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
      · simp [mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
  have hS_e : ∀ s ∈ S, e * s ∈ S := by
    intro s hs
    induction hs using Submodule.iSup_induction' with
    | mem m s hs =>
      obtain ⟨y, hy, rfl⟩ := hs
      change e * (y * e ^ m) ∈ S
      have hid : e * (y * e ^ m) = y * e ^ (m + 1) + (e * y - y * e) * e ^ m := by
        rw [pow_succ']; noncomm_ring
      rw [hid]
      exact S.add_mem
        (Submodule.mem_iSup_of_mem (m + 1) ⟨y, hy, rfl⟩)
        (Submodule.mem_iSup_of_mem m ⟨e * y - y * e, had y hy, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
  let H : Subalgebra ℚ (SerreUEA A) :=
    { carrier := {u | ∀ s ∈ S, u * s ∈ S}
      mul_mem' := fun ha hb s hs ↦ by rw [mul_assoc]; exact ha _ (hb s hs)
      one_mem' := fun s hs ↦ by simpa using hs
      add_mem' := fun ha hb s hs ↦ by rw [add_mul]; exact S.add_mem (ha s hs) (hb s hs)
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun r s hs ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact S.smul_mem r hs }
  have hle : envelopingSubalgebra ℚ (serreNPlus A) ≤ H := by
    rw [envelopingSubalgebra_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hcomp := (isCompl_span_serreE_serreNPlusExcluding A i).codisjoint.eq_top
    have hx' : (⟨x, hx⟩ : serreNPlus A) ∈ (⊤ : Submodule ℚ (serreNPlus A)) := Submodule.mem_top
    rw [← hcomp, Submodule.mem_sup] at hx'
    obtain ⟨x1, hx1_mem, x2, hx2_mem, hsum⟩ := hx'
    have hx_eq : x = (x1 : Matrix.ToLieAlgebra ℚ A) + (x2 : Matrix.ToLieAlgebra ℚ A) :=
      congrArg Subtype.val hsum.symm
    have hx1' : (x1 : Matrix.ToLieAlgebra ℚ A) ∈ serreESub A i := by
      change x1 ∈ ((serreESub A i).ofLe (serreESub_le_serreNPlus A i) : Submodule ℚ (serreNPlus A))
        at hx1_mem
      exact (LieSubalgebra.mem_ofLe (h := serreESub_le_serreNPlus A i) x1).mp hx1_mem
    have hx2' : (x2 : Matrix.ToLieAlgebra ℚ A) ∈ serreNPlusExcluding A i := by
      change x2 ∈ ((serreNPlusExcluding A i).ofLe (serreNPlusExcluding_le_serreNPlus A i) :
        Submodule ℚ (serreNPlus A)) at hx2_mem
      exact (LieSubalgebra.mem_ofLe (h := serreNPlusExcluding_le_serreNPlus A i) x2).mp hx2_mem
    rw [← LieSubalgebra.mem_toSubmodule, serreESub_toSubmodule_eq,
      Submodule.mem_span_singleton] at hx1'
    obtain ⟨c, hc⟩ := hx1'
    intro s hs
    rw [hx_eq, ← hc, map_add, map_smul, add_mul, smul_mul_assoc]
    exact S.add_mem (S.smul_mem c (hS_e s hs)) (hS_excl _ hx2' s hs)
  intro u hu
  have h1 : (1 : SerreUEA A) ∈ S := Submodule.mem_iSup_of_mem 0 ⟨1, E_excl.one_mem, by simp⟩
  have hu1 := hle hu 1 h1
  rw [mul_one] at hu1
  exact hu1

private theorem serreNPlus_inter_deg_nsmul_single (i : B) (m : ℕ) {u : SerreUEA A}
    (hu : u ∈ envelopingSubalgebra ℚ (serreNPlus A))
    (hdeg : u ∈ serreUEADeg A (natToIntRootDeg (m • Finsupp.single i 1))) :
    u ∈ Submodule.span ℚ
      {Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))} := by
  have huS := envelopingSubalgebra_serreNPlus_eq_sum_excl_mul_pow A i hu
  let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
  have hspan_dp : ∀ k : ℕ, e ^ k ∈ Submodule.span ℚ {Associative.dividedPower k e} := fun k ↦
    Submodule.mem_span_singleton.mpr ⟨(k.factorial : ℚ), by
      rw [Associative.dividedPower_def, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]⟩
  have hproj_term : ∀ (k : ℕ) (y : SerreUEA A),
      y ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) →
      serreUEAProj A (natToIntRootDeg (m • Finsupp.single i 1)) (y * e ^ k) ∈
        Submodule.span ℚ {Associative.dividedPower m e} := by
    intro k y hy
    by_cases hk : k ≤ m
    · have hk' : k ≤ (m • Finsupp.single i 1) i := by simpa using hk
      have hy_proj : serreUEAProj A (natToIntRootDeg ((m - k) • Finsupp.single i 1)) y ∈
          envelopingSubalgebra ℚ (serreNPlusExcluding A i) :=
        serreUEAProj_mem_envelopingSubalgebra_serreNPlusExcluding A i hy _
      have hy_deg := mem_envelopingSubalgebra_serreNPlusExcluding_deg_nsmul_single A i (m - k)
        hy_proj (serreUEAProj_mem A y)
      have hsub_eq : m • Finsupp.single i 1 - k • Finsupp.single i 1 =
          (m - k) • Finsupp.single i 1 := by
        ext j; by_cases hj : j = i <;> simp [hj]
      have hterm := serreUEAProj_mul_pow_ι_serreE A i (m • Finsupp.single i 1) k hk' y
      rw [hsub_eq] at hterm
      rw [hterm]
      rcases hy_deg with ⟨hm0, hy1⟩ | ⟨_, hy0⟩
      · have hkm : k = m := by omega
        subst hkm
        rw [Submodule.mem_span_singleton] at hy1
        obtain ⟨q, hq⟩ := hy1
        have hq' : serreUEAProj A (natToIntRootDeg ((k - k) • Finsupp.single i 1)) y = q • 1 :=
          hq.symm
        rw [hq', smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ q (hspan_dp k)
      · rw [hy0, zero_mul]; exact Submodule.zero_mem _
    · have h0 : serreUEAProj A (natToIntRootDeg (m • Finsupp.single i 1)) (y * e ^ k) = 0 := by
        classical
        conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) y,
          Finset.sum_mul, map_sum]
        have hek : e ^ k ∈ serreUEADeg A (natToIntRootDeg (k • Finsupp.single i 1)) :=
          pow_ι_serreE_mem_serreUEADeg A i k
        refine Finset.sum_eq_zero fun δ hδ ↦ ?_
        have hδ_ne : serreUEAProj A δ y ≠ 0 := by
          rw [serreUEAProj_apply]
          intro h0
          exact (DFinsupp.mem_support_iff.mp hδ) (Subtype.ext h0)
        refine serreUEAProj_of_mem_ne A
          (SetLike.mul_mem_graded (DirectSum.decompose (serreUEADeg A) y δ).2 hek) ?_
        intro hadd
        have hi_eq := DFunLike.congr_fun hadd i
        simp only [Finsupp.add_apply, natToIntRootDeg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one] at hi_eq
        rcases serreUEADeg_support_of_mem_excl A i hy δ hδ_ne with rfl | ⟨hnn, _⟩
        · simp at hi_eq; omega
        · have := hnn i; omega
      rw [h0]; exact Submodule.zero_mem _
  have hproj : ∀ v ∈ ⨆ m : ℕ, (envelopingSubalgebra ℚ (serreNPlusExcluding A i)).toSubmodule.map
      (LinearMap.mulRight ℚ (e ^ m)),
      serreUEAProj A (natToIntRootDeg (m • Finsupp.single i 1)) v ∈
        Submodule.span ℚ {Associative.dividedPower m e} := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem k v hv =>
      obtain ⟨y, hy, rfl⟩ := hv
      exact hproj_term k y hy
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  have hmem := hproj u huS
  rwa [serreUEAProj_of_mem A hdeg] at hmem

/-- Every element of `posKostantDeg A (m • Finsupp.single i 1)` is an integer multiple of
`posKostantEPow A i m`. -/
theorem posKostantDeg_nsmul_single_mem_zspan
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0)
    (i : B) (m : ℕ) (x : posKostantDeg A (m • Finsupp.single i 1)) :
    ∃ z : ℤ, x = z • posKostantEPow A i m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · have h0 : 0 • Finsupp.single i 1 = (0 : B →₀ ℕ) := zero_smul ℕ _
      let x0 : posKostantDeg A 0 := ⟨x.1, h0 ▸ x.2⟩
      let z : ℤ := posKostantDegZeroEquiv A x0
      refine ⟨z, ?_⟩
      apply posKostantDegVal_injective A (0 • Finsupp.single i 1)
      have hz' := congrArg (fun u : posKostantDeg A 0 ↦ ((u : posKostantSubring A) : SerreUEA A))
        ((posKostantDegZeroEquiv A).symm_apply_apply x0)
      rw [posKostantDegZeroEquiv_symm_coe] at hz'
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg]
      change _ = (z : ℚ) • ((posKostantEPow A i 0 : posKostantSubring A) : SerreUEA A)
      rw [coe_posKostantEPow, Associative.dividedPower_zero, ← hz']
    · have hx_rat := serreNPlus_inter_deg_nsmul_single A i 1
        ((mem_posKostantSubring_iff A).mp x.1.2).2
        ((mem_posKostantDeg_iff A (1 • Finsupp.single i 1) _).mp x.2)
      rw [Submodule.mem_span_singleton] at hx_rat
      obtain ⟨q, hq⟩ := hx_rat
      rw [Associative.dividedPower_one] at hq
      have hxf : hwtRep A hdiag hoff hsymm (x : SerreUEA A)
          (hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (serreF ℚ A i))
            (hwtGen A (fun _ ↦ 1))) ∈ hwtLattice A hdiag hoff hsymm := by
        refine serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm
          ((mem_posKostantSubring_iff A).mp x.1.2).1 ?_
        refine serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm ?_
          (hwtGen_mem_hwtLattice A hdiag hoff hsymm)
        simpa using TauCeti.dividedPower_serreF_mem A i 1
      have hact : hwtRep A hdiag hoff hsymm (x : SerreUEA A)
          (hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (serreF ℚ A i))
            (hwtGen A (fun _ ↦ 1))) = q • hwtGen A (fun _ ↦ 1) := by
        rw [← hq, map_smul, LinearMap.smul_apply]
        congr 1
        have hsys := isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm
        have hlie := LinearMap.congr_fun (hsys.lie_E_F_self i) (hwtGen A (fun _ ↦ 1))
        rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          hwtE_hwtGen A (fun _ ↦ 1) hdiag hoff hsymm i, map_zero, sub_zero,
          hwtH_hwtGen A (fun _ ↦ 1) i, Nat.cast_one, one_smul] at hlie
        rw [hwtRep_ι_serreE, hwtRep_ι_serreF]
        exact hlie
      rw [hact] at hxf
      have hxf0 : (⟨q • hwtGen A (fun _ ↦ 1), hxf⟩ : hwtLattice A hdiag hoff hsymm) ∈
          hwtLatticeDeg A hdiag hoff hsymm 0 := by
        rw [mem_hwtLatticeDeg_iff]
        exact (hwtDeg A (fun _ ↦ 1) 0).smul_mem q (hwtGen_mem_hwtDeg_zero A (fun _ ↦ 1))
      let z : ℤ := hwtLatticeDegZeroEquiv A hdiag hoff hsymm ⟨⟨q • hwtGen A (fun _ ↦ 1), hxf⟩, hxf0⟩
      have hz_eq : ((z : ℚ) • hwtGen A (fun _ ↦ 1)) = q • hwtGen A (fun _ ↦ 1) := by
        have h1 := congrArg (fun v : hwtLatticeDeg A hdiag hoff hsymm 0 ↦
          ((v : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)))
          ((hwtLatticeDegZeroEquiv A hdiag hoff hsymm).symm_apply_apply
            ⟨⟨q • hwtGen A (fun _ ↦ 1), hxf⟩, hxf0⟩)
        rw [hwtLatticeDegZeroEquiv_symm_coe] at h1
        simpa [Int.cast_smul_eq_zsmul] using h1
      have hqz : q = (z : ℚ) :=
        (smul_left_injective ℚ (hwtGen_ne_zero A (fun _ ↦ 1)) hz_eq).symm
      refine ⟨z, ?_⟩
      apply posKostantDegVal_injective A (1 • Finsupp.single i 1)
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg,
        coe_posKostantEPow, Associative.dividedPower_one, ← hqz, hq]
    · let m := k + 2
      let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
      have hx_rat := serreNPlus_inter_deg_nsmul_single A i m
        ((mem_posKostantSubring_iff A).mp x.1.2).2
        ((mem_posKostantDeg_iff A (m • Finsupp.single i 1) _).mp x.2)
      rw [Submodule.mem_span_singleton] at hx_rat
      obtain ⟨q, hq⟩ := hx_rat
      have h1_mem := ih 1 (by omega)
      have hmk_mem := ih (k + 1) (by omega)
      have hm_add : 1 • Finsupp.single i 1 + (k + 1) • Finsupp.single i 1 =
          m • Finsupp.single i 1 := by
        rw [← add_smul]; congr 1; omega
      let c := posKostantComulComponent A (1 • Finsupp.single i 1)
        ((k + 1) • Finsupp.single i 1) ⟨x.1, hm_add.symm ▸ x.2⟩
      have hc_z : ∃ z : ℤ, c = z • (posKostantEPow A i 1 ⊗ₜ[ℤ] posKostantEPow A i (k + 1)) := by
        clear hq
        induction c using TensorProduct.inductionOn with
        | tmul a b =>
          obtain ⟨za, rfl⟩ := h1_mem a
          obtain ⟨zb, rfl⟩ := hmk_mem b
          exact ⟨za * zb, by rw [TensorProduct.smul_tmul_smul]⟩
        | add u v hu hv =>
          obtain ⟨zu, hu⟩ := hu
          obtain ⟨zv, hv⟩ := hv
          exact ⟨zu + zv, by rw [hu, hv, ← add_smul]⟩
      obtain ⟨z, hz⟩ := hc_z
      have hL : posKostantDegTensorMap A (1 • Finsupp.single i 1)
          ((k + 1) • Finsupp.single i 1) c =
          (z : ℚ) • (Associative.dividedPower 1 e ⊗ₜ[ℚ] Associative.dividedPower (k + 1) e) := by
        rw [hz, map_zsmul, posKostantDegTensorMap_tmul, coe_posKostantEPow, coe_posKostantEPow,
          Int.cast_smul_eq_zsmul]
      have hR : posKostantDegTensorMap A (1 • Finsupp.single i 1)
          ((k + 1) • Finsupp.single i 1) c =
          q • (Associative.dividedPower 1 e ⊗ₜ[ℚ] Associative.dividedPower (k + 1) e) := by
        rw [posKostantDegTensorMap_comulComponent]
        change (TensorProduct.map (serreUEAProj A (natToIntRootDeg (1 • Finsupp.single i 1)))
            (serreUEAProj A (natToIntRootDeg ((k + 1) • Finsupp.single i 1))))
            (Coalgebra.comul (R := ℚ) (x : SerreUEA A)) = _
        rw [← hq, map_smul, map_smul, comul_dividedPower_ι_serreE, map_sum, Finset.sum_eq_single
          (1, k + 1)]
        · rw [TensorProduct.map_tmul,
            serreUEAProj_of_mem A (dividedPower_ι_serreE_mem_serreUEADeg A i 1),
            serreUEAProj_of_mem A (dividedPower_ι_serreE_mem_serreUEADeg A i (k + 1))]
        · intro p hp_mem hne
          rw [TensorProduct.map_tmul]
          have hp1 : p.1 ≠ 1 := fun h1 ↦ hne (by
            have hsum := Finset.mem_antidiagonal.mp hp_mem
            rw [h1] at hsum; exact Prod.ext h1 (by omega))
          have hne_deg : natToIntRootDeg (p.1 • Finsupp.single i 1) ≠
              natToIntRootDeg (1 • Finsupp.single i 1) := by
            intro heq; apply hp1
            have := DFunLike.congr_fun (natToIntRootDeg_injective heq) i
            simpa using this
          rw [serreUEAProj_of_mem_ne A (dividedPower_ι_serreE_mem_serreUEADeg A i p.1) hne_deg,
            TensorProduct.zero_tmul]
        · intro habs
          exact absurd (Finset.mem_antidiagonal.mpr (by omega : 1 + (k + 1) = m)) habs
      have hEq : (q - (z : ℚ)) •
          (Associative.dividedPower 1 e ⊗ₜ[ℚ] Associative.dividedPower (k + 1) e) = 0 := by
        rw [sub_smul, ← hR, ← hL, sub_self]
      have htmul_ne0 : Associative.dividedPower 1 e ⊗ₜ[ℚ] Associative.dividedPower (k + 1) e ≠ 0 :=
        TauCeti.tmul_ne_zero (dividedPower_ι_serreE_ne_zero A hdiag hoff hsymm i 1)
          (dividedPower_ι_serreE_ne_zero A hdiag hoff hsymm i (k + 1))
      rcases smul_eq_zero.mp hEq with hqz0 | habs
      · have hqz : q = (z : ℚ) := sub_eq_zero.mp hqz0
        refine ⟨z, ?_⟩
        apply posKostantDegVal_injective A (m • Finsupp.single i 1)
        rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg,
          coe_posKostantEPow, ← hqz, hq]
      · exact absurd habs htmul_ne0

private theorem posKostantDegNsmulSingle_bijective
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (m : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ
      (posKostantDeg A (m • Finsupp.single i 1)) (posKostantEPow A i m)) :=
  ⟨fun z₁ z₂ hEq ↦ by
    have hval := congrArg (posKostantDegVal A (m • Finsupp.single i 1)) hEq
    simp only [LinearMap.toSpanSingleton_apply, posKostantDegVal_apply,
      coe_zsmul_posKostantDeg] at hval
    exact_mod_cast smul_left_injective ℚ
      (dividedPower_ι_serreE_ne_zero A hdiag hoff hsymm i m) hval,
  fun x ↦ by
    obtain ⟨z, rfl⟩ := posKostantDeg_nsmul_single_mem_zspan A hdiag hoff hsymm i m x
    exact ⟨z, by simp⟩⟩

/-- `posKostantDeg A (m • Finsupp.single i 1)` is isomorphic to `ℤ`, generated by
`posKostantEPow A i m`. -/
noncomputable def posKostantDegNsmulSingleEquiv
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (m : ℕ) :
    posKostantDeg A (m • Finsupp.single i 1) ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective _ (posKostantDegNsmulSingle_bijective A hdiag hoff hsymm i m)).symm

@[simp]
theorem posKostantDegNsmulSingleEquiv_symm_apply
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (m : ℕ) (z : ℤ) :
    (posKostantDegNsmulSingleEquiv A hdiag hoff hsymm i m).symm z =
      z • posKostantEPow A i m := by
  rw [posKostantDegNsmulSingleEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
  simp

end RankOneDegrees

end AlgebraicGeometry.Parahoric
