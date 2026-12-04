/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit

import PaperLib.Algebra.KTheory.DedekindSurjectiveStability

/-!
# Cusp-Conjugated Congruence Transvections and Divisible Central Root Lifts

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`UpperUnipotentSplit`, cusp-conjugated elementary congruence transvections and divisible
central-cover root lifts at rank `5 ≤ N`:

1. **Rational Cusp Matrix Conjugation and Elementary Cusp Transvections (`cuspStep`, `cuspMat`,
   `cuspTransvec`)**:
   given `δ : GL (Fin N) F₀` cleared together with `δ⁻¹` by a natural number `d`, constructs
   `cuspTransvec ... hij r ∈ congElem F₀ N` as a commutator in `SL_N(𝓞 F₀)` whose `δ`-conjugate is
   `Matrix.transvection i j ((9 * d ^ 4) * r)`, proving additivity, disjoint commutation, and
   Chevalley's commutator relation.
2. **Divisible Cusp Root Lifts (`cuspLift`, `5 ≤ N`)**:
   divides central discrepancies in `ℝ` by `(cuspStep d) ^ 2 > 0` to obtain exact Steinberg lifts
   `cuspLift` satisfying additivity, disjoint commutation, and Chevalley's commutator law with zero
   central error.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open scoped BigOperators commutatorElement Matrix MatrixGroups NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift

/-! ### 0. Dedekind Bass Stability and Whitehead Elementary Commutators (`4 ≤ N`) -/

private theorem hasStableRange_two_of_hasBassStab (R : Type*) [CommRing R]
    (hBass : HasBassStab R) : Ring.HasStableRange 2 R := by
  rw [Ring.hasStableRange_iff_forall_isStableUnimodularRow]
  intro r hr
  obtain ⟨u, hu⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hr
  have hspan : Ideal.span ({r 0, r 1, r 2} : Set R) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : r 0 * u 0 + r 1 * u 1 + r 2 * u 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hu
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  obtain ⟨s0, s1, hs⟩ := hBass (r 0) (r 1) (r 2) hspan
  have h1mem : (1 : R) ∈ Ideal.span ({r 0 + s0 * r 2, r 1 + s1 * r 2} : Set R) := by
    rw [hs]
    trivial
  rw [Ideal.mem_span_pair] at h1mem
  obtain ⟨w0, w1, hw⟩ := h1mem
  refine ⟨![s0, s1], Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![w0, w1], ?_⟩⟩
  rw [dotProduct, Fin.sum_univ_two]
  simpa [mul_comm] using hw

private theorem hasBassStab_of_hasStableRange_two (R : Type*) [CommRing R]
    [Ring.HasStableRange 2 R] : HasBassStab R := by
  intro a b c htop
  have h1 : (1 : R) ∈ Ideal.span ({a, b, c} : Set R) := by
    rw [htop]
    trivial
  rw [Ideal.mem_span_insert] at h1
  obtain ⟨u0, z, hz, h1eq⟩ := h1
  rw [Ideal.mem_span_pair] at hz
  obtain ⟨u1, u2, hzeq⟩ := hz
  have hr : Module.IsUnimodular R ![a, b, c] := by
    refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![u0, u1, u2], ?_⟩
    rw [dotProduct, Fin.sum_univ_three]
    calc a * u0 + b * u1 + c * u2
        = u0 * a + (u1 * b + u2 * c) := by ring
      _ = u0 * a + z := by rw [hzeq]
      _ = 1 := h1eq.symm
  obtain ⟨s, hs⟩ := Ring.hasStableRange_iff_forall_isStableUnimodularRow.mp inferInstance
    ![a, b, c] hr
  obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hs
  refine ⟨s 0, s 1, ?_⟩
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  refine ⟨w 0, w 1, ?_⟩
  rw [dotProduct, Fin.sum_univ_two] at hw
  simpa [mul_comm] using hw

/-- Every ring of integers `𝓞 F₀` of a number field `F₀` satisfies Bass's stable-range
predicate `HasBassStab (𝓞 F₀)` (`\label{thm:gs-crlf-whitehead}`). -/
theorem hasBassStab_ringOfIntegers (F₀ : Type*) [Field F₀] [NumberField F₀] :
    HasBassStab (𝓞 F₀) := by
  have _ : Ring.HasStableRange 2 (𝓞 F₀) := AlgebraicKTheory.hasStableRange_two_ringOfIntegers F₀
  exact hasBassStab_of_hasStableRange_two (𝓞 F₀)

private theorem det_eq_one_of_mem_tauElem {N : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin N) R} (hg : g ∈ TauCeti.elementarySubgroup (Fin N) R) :
    Matrix.GeneralLinearGroup.det g = 1 :=
  TauCeti.elementarySubgroup_le_iff
    (H := (Matrix.GeneralLinearGroup.det (n := Fin N) (R := R)).ker).mpr
    (fun _ _ hij c ↦ TauCeti.det_transvectionUnit hij c) hg

private theorem toGL_mem_tauElem_iff {N : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin N) R) :
    g.toGL ∈ TauCeti.elementarySubgroup (Fin N) R ↔ g ∈ elemSubgroup N R := by
  have hgen_eq : ∀ {i j : Fin N} (hij : i ≠ j) (r : R),
      (steinbergToSpecial N R (steinbergGenOf N R hij r)).toGL =
        TauCeti.transvectionUnit hij r := fun {i j} hij r ↦ Units.ext <| by
    change (steinbergToSpecial N R (steinbergGenOf N R hij r)).1 =
      (TauCeti.transvectionUnit hij r : Matrix (Fin N) (Fin N) R)
    rw [steinbergToSpecial_gen N R hij r, TauCeti.coe_transvectionUnit_eq_one_add_single]
    rfl
  constructor
  · intro hg
    have hle : TauCeti.elementarySubgroup (Fin N) R ≤
        (elemSubgroup N R).map Matrix.SpecialLinearGroup.toGL :=
      TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦
        ⟨steinbergToSpecial N R (steinbergGenOf N R hij r),
          mem_elemSubgroup.mpr ⟨steinbergGenOf N R hij r, rfl⟩, hgen_eq hij r⟩
    obtain ⟨g', hg', hEq⟩ := hle hg
    rwa [← Matrix.SpecialLinearGroup.toGL_injective hEq]
  · intro hg
    obtain ⟨w, rfl⟩ := mem_elemSubgroup.mp hg
    let mkSt : FreeGroup (SteinbergGen N R) →* PureSteinberg N R :=
      QuotientGroup.mk' (Subgroup.normalClosure (steinbergRels N R))
    let φ : FreeGroup (SteinbergGen N R) →* GL (Fin N) R :=
      Matrix.SpecialLinearGroup.toGL.comp ((steinbergToSpecial N R).comp mkSt)
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.normalClosure (steinbergRels N R)) w
    change φ f ∈ TauCeti.elementarySubgroup (Fin N) R
    refine FreeGroup.induction_on f ?_ ?_ ?_ ?_
    · rw [map_one]
      exact one_mem _
    · intro x
      change (steinbergToSpecial N R (steinbergGenOf N R x.neIdx x.val)).toGL ∈ _
      rw [hgen_eq x.neIdx x.val]
      exact TauCeti.transvectionUnit_mem_elementarySubgroup x.neIdx x.val
    · intro x hx
      rw [map_inv]
      exact inv_mem hx
    · intro x y hx hy
      rw [map_mul]
      exact mul_mem hx hy

/-- Suslin–Vaserstein normality of `elemSubgroup N R` in `SL_N(R)` for `3 ≤ N`
(`\label{thm:gs-crlf-whitehead}`). -/
theorem elemSubgroup_normal_of_three_le (R : Type*) [CommRing R] {N : ℕ} (hN : 3 ≤ N) :
    (elemSubgroup N R).Normal :=
  ⟨fun n hn g ↦ (toGL_mem_tauElem_iff _).mp (by
    rw [map_mul, map_mul, map_inv]
    exact (AlgebraicKTheory.elementarySubgroup_normal_of_three_le hN).conj_mem _
      ((toGL_mem_tauElem_iff n).mpr hn) g.toGL)⟩

private theorem slPairEmbed_eq_stabilizeSL {N : ℕ} (hN : 2 ≤ N) (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slPairEmbed hN R A = stabilizeSL hN A := by
  apply Subtype.ext
  ext i j
  rw [coe_stabilizeSL_apply]
  change (Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN)))
    (Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) R))) i j = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : ∀ k : Fin N,
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))).symm k =
        if hk : (k : ℕ) < 2 then Sum.inl ⟨k, hk⟩
        else Sum.inr ⟨k - 2, by omega⟩ := fun k ↦ by
    apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))).injective
    rw [Equiv.apply_symm_apply]
    by_cases hk : (k : ℕ) < 2
    · simp only [hk, ↓reduceDIte, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      ext
      simp
    · simp only [hk, ↓reduceDIte, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
  rw [hsymm i, hsymm j]
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, and_false, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Matrix.one_apply_ne hne]
  · by_cases hj : (j : ℕ) < 2
    · simp only [hi, hj, ↓reduceDIte, false_and, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [Matrix.one_apply_ne hne]
    · simp only [hi, hj, ↓reduceDIte, false_and, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hsub : (⟨(i : ℕ) - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨(j : ℕ) - 2, by omega⟩ := by
          intro h
          apply hij
          ext
          have hv : (i : ℕ) - 2 = (j : ℕ) - 2 := congrArg Fin.val h
          omega
        simp [hij, hsub]

/-- Stabilization `SL_m(R) → SL_N(R)` preserves `elemSubgroup` (`\label{thm:gs-crlf-whitehead}`). -/
theorem slPairEmbed_mem_elem {N : ℕ} (hN : 2 ≤ N) {R : Type*} [CommRing R]
    {A : Matrix.SpecialLinearGroup (Fin 2) R} (hA : A ∈ elemSubgroup 2 R) :
    slPairEmbed hN R A ∈ elemSubgroup N R := by
  rw [slPairEmbed_eq_stabilizeSL, ← toGL_mem_tauElem_iff, toGL_stabilizeSL]
  exact TauCeti.map_stabilizeGL_elementarySubgroup_le hN
    ⟨A.toGL, (toGL_mem_tauElem_iff A).mpr hA, rfl⟩

/-- Surjective `SL_2(R)` coset reduction modulo `elemSubgroup N R` under `HasBassStab R` and
`3 ≤ N` (`\label{thm:gs-crlf-whitehead}`). -/
theorem exists_slPairEmbed_coset (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 3 ≤ N) (g : Matrix.SpecialLinearGroup (Fin N) R) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) R,
      g * (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ ∈ elemSubgroup N R := by
  have _ : Ring.HasStableRange 2 R := hasStableRange_two_of_hasBassStab R hBass
  have h2 : 2 ≤ N := by omega
  obtain ⟨u, e, he, hge⟩ :=
    AlgebraicKTheory.exists_stabilizeGL_two_mul_elementary_of_hasStableRange_two h2 g.toGL
  have hu_det : Matrix.GeneralLinearGroup.det u = 1 := by
    have h1 : Matrix.GeneralLinearGroup.det g.toGL = 1 := Matrix.SpecialLinearGroup.coeToGL_det g
    rw [hge, map_mul, det_eq_one_of_mem_tauElem he, mul_one, TauCeti.det_stabilizeGL] at h1
    exact h1
  let A : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨(u : Matrix (Fin 2) (Fin 2) R), congrArg Units.val hu_det⟩
  have hA_gl : A.toGL = u := Units.ext rfl
  refine ⟨A, (toGL_mem_tauElem_iff _).mp ?_⟩
  rw [map_mul, map_inv, slPairEmbed_eq_stabilizeSL, toGL_stabilizeSL, hA_gl, hge]
  exact (AlgebraicKTheory.elementarySubgroup_normal_of_three_le hN).conj_mem e he
    (TauCeti.stabilizeGL R h2 u)

/-- **Whitehead Commutator Inclusion (`4 ≤ N`)**: under `HasBassStab R` and `4 ≤ N`, every
commutator `⁅x, y⁆` in `SL_N(R)` belongs to `elemSubgroup N R`
(`\label{thm:gs-crlf-whitehead}`). -/
theorem comm_mem_elem_of_hasBassStab (R : Type*) [CommRing R] (hBass : HasBassStab R)
    {N : ℕ} (hN : 4 ≤ N) (x y : Matrix.SpecialLinearGroup (Fin N) R) :
    ⁅x, y⁆ ∈ elemSubgroup N R := by
  let _ : (elemSubgroup N R).Normal := elemSubgroup_normal_of_three_le R (by omega : 3 ≤ N)
  obtain ⟨A, hAx⟩ := exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N) x
  obtain ⟨B, hBy⟩ := exists_slPairEmbed_coset R hBass (by omega : 3 ≤ N) y
  let eb := slPairEmbed (by omega : 2 ≤ N) R
  have hmk_x : QuotientGroup.mk' (elemSubgroup N R) x =
      QuotientGroup.mk' (elemSubgroup N R) (eb A) := by
    have h1 : QuotientGroup.mk' (elemSubgroup N R) (x * (eb A)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hAx
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  have hmk_y : QuotientGroup.mk' (elemSubgroup N R) y =
      QuotientGroup.mk' (elemSubgroup N R) (eb B) := by
    have h1 : QuotientGroup.mk' (elemSubgroup N R) (y * (eb B)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hBy
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  have hmk_comm : QuotientGroup.mk' (elemSubgroup N R) ⁅x, y⁆ =
      QuotientGroup.mk' (elemSubgroup N R) ⁅eb A, eb B⁆ := by
    rw [map_commutatorElement, hmk_x, hmk_y, ← map_commutatorElement]
  suffices hmem : ⁅eb A, eb B⁆ ∈ elemSubgroup N R by
    have h1 : QuotientGroup.mk' (elemSubgroup N R) ⁅x, y⁆ = 1 :=
      hmk_comm.trans ((QuotientGroup.eq_one_iff _).mpr hmem)
    exact (QuotientGroup.eq_one_iff _).mp h1
  rw [← map_commutatorElement, slPairEmbed_eq_stabilizeSL, ← toGL_mem_tauElem_iff,
    toGL_stabilizeSL]
  have h4 : TauCeti.stabilizeGL R (by norm_num : 2 ≤ 4) ⁅A, B⁆.toGL ∈
      TauCeti.elementarySubgroup (Fin 4) R := by
    let u := A.toGL
    let v := B.toGL
    change TauCeti.stabilizeGL R (Nat.le_add_right 2 2) ⁅A, B⁆.toGL ∈
      TauCeti.elementarySubgroup (Fin (2 + 2)) R
    rw [TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL,
      ← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
    refine ⟨TauCeti.fromBlocksGL (⁅u, v⁆, (1 : GL (Fin 2) R)), ?_, by simp [u, v]⟩
    have hfac : TauCeti.fromBlocksGL (⁅u, v⁆, (1 : GL (Fin 2) R)) =
        TauCeti.fromBlocksGL (u, u⁻¹) * TauCeti.fromBlocksGL (v, v⁻¹) *
          (TauCeti.fromBlocksGL (v * u, (v * u)⁻¹))⁻¹ := by
      rw [← map_inv (TauCeti.fromBlocksGL (A := R)),
        ← map_mul (TauCeti.fromBlocksGL (A := R)),
        ← map_mul (TauCeti.fromBlocksGL (A := R))]
      refine congrArg (TauCeti.fromBlocksGL (A := R)) (Prod.ext ?_ ?_)
      · change ⁅u, v⁆ = u * v * (v * u)⁻¹
        rw [commutatorElement_def, mul_inv_rev, mul_assoc]
      · change (1 : GL (Fin 2) R) = u⁻¹ * v⁻¹ * ((v * u)⁻¹)⁻¹
        simp [mul_assoc]
    rw [hfac]
    exact mul_mem (mul_mem (TauCeti.fromBlocksGL_inv_mem_elementarySubgroup u)
      (TauCeti.fromBlocksGL_inv_mem_elementarySubgroup v))
      (inv_mem (TauCeti.fromBlocksGL_inv_mem_elementarySubgroup (v * u)))
  have hcomp : TauCeti.stabilizeGL R (by omega : 2 ≤ N) ⁅A, B⁆.toGL =
      TauCeti.stabilizeGL R hN (TauCeti.stabilizeGL R (by norm_num : 2 ≤ 4) ⁅A, B⁆.toGL) :=
    (TauCeti.stabilizeGL_stabilizeGL (by norm_num : 2 ≤ 4) hN ⁅A, B⁆.toGL).symm
  rw [hcomp]
  exact TauCeti.map_stabilizeGL_elementarySubgroup_le hN ⟨_, h4, rfl⟩

/-! ### 1. Cusp Conjugation and Cusp-Conjugated Congruence Transvections (`5 ≤ N`) -/

/-- Natural-number cusp level factor `9 * d ^ 4` attached to a positive cusp denominator `d`
(`\label{def:gs-crlf-transvec}`). -/
@[expose]
def cuspStep (d : ℕ) : ℕ :=
  9 * d ^ 4

/-- Positivity `0 < cuspStep d` whenever `0 < d` (`\label{def:gs-crlf-transvec}`). -/
@[scoped simp]
theorem cuspStep_pos {d : ℕ} (hd : 0 < d) :
    0 < cuspStep d := by
  dsimp only [cuspStep]
  positivity

/-- Rational `δ`-conjugate matrix `(δ * γ * δ⁻¹ : Matrix (Fin N) (Fin N) F₀)` of `γ ∈ congElem F₀ N`
(`\label{def:gs-crlf-transvec}`). -/
@[expose]
def cuspMat {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) (γ : congElem F₀ N) :
    Matrix (Fin N) (Fin N) F₀ :=
  ((δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.1.1.toGL * δ⁻¹ :
    GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)

/-- Identity evaluation `cuspMat δ 1 = 1` (`\label{def:gs-crlf-transvec}`). -/
@[scoped simp]
theorem cuspMat_one {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) :
    cuspMat δ 1 = 1 := by
  dsimp only [cuspMat]
  have hone : (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
      (1 : congElem F₀ N).1.1.toGL * δ⁻¹ : GL (Fin N) F₀) = 1 := by
    change δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
      (1 : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)).toGL * δ⁻¹ = 1
    rw [map_one, map_one, mul_one, mul_inv_cancel]
  rw [hone, Units.val_one]

/-- Multiplicativity `cuspMat δ (x * y) = cuspMat δ x * cuspMat δ y`
(`\label{def:gs-crlf-transvec}`). -/
theorem cuspMat_mul {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀)
    (x y : congElem F₀ N) :
    cuspMat δ (x * y) = cuspMat δ x * cuspMat δ y := by
  dsimp only [cuspMat]
  have hgl : δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (x * y).1.1.toGL * δ⁻¹ =
      (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.1.toGL * δ⁻¹) *
        (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.1.toGL * δ⁻¹) := by
    have hxy : (x * y).1.1 = x.1.1 * y.1.1 := rfl
    rw [hxy, map_mul, map_mul]
    group
  exact congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hgl

/-- Injectivity of `cuspMat δ` (`\label{def:gs-crlf-transvec}`). -/
theorem cuspMat_inj {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) :
    Function.Injective (cuspMat δ) := by
  intro x y hxy
  have hgl_eq : δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.1.toGL * δ⁻¹ =
      δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.1.toGL * δ⁻¹ :=
    Units.ext hxy
  have hmap_eq : Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.1.toGL =
      Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.1.toGL := by
    calc Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.1.toGL
        = δ⁻¹ * (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.1.toGL * δ⁻¹) *
            δ := by group
      _ = δ⁻¹ * (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.1.toGL * δ⁻¹) *
            δ := by rw [hgl_eq]
      _ = Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.1.toGL := by group
  apply congElem_ext
  apply Matrix.ext
  intro i j
  have hij : algebraMap (𝓞 F₀) F₀ (x.1.1.1 i j) = algebraMap (𝓞 F₀) F₀ (y.1.1.1 i j) :=
    congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀) i j) hmap_eq
  exact Subtype.ext hij

/-- Existence of a level-`3` congruence factor in `SL_N(𝓞 F₀)` whose `δ`-conjugate is
`Matrix.transvection i j ((3 * d ^ 2) * s)` (`\label{def:gs-crlf-transvec}`). -/
theorem exists_conj_factor {F₀ : Type*} [Field F₀] {N : ℕ}
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (hij : i ≠ j) (s : 𝓞 F₀) :
    ∃ g : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
      g ∈ pureCongThree F₀ N ∧
      ((δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) g.toGL * δ⁻¹ :
        GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) =
        Matrix.transvection i j ((3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ s) := by
  choose P hP using fun a b : Fin N ↦ (hclear a b).1
  choose Q hQ using fun a b : Fin N ↦ (hclear a b).2
  let M : Matrix (Fin N) (Fin N) (𝓞 F₀) :=
    1 + Matrix.of fun a b ↦ 3 * (Q a i * s * P j b)
  let xF : F₀ := (3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ s
  let TF : GL (Fin N) F₀ :=
    ⟨Matrix.transvection i j xF, Matrix.transvection i j (-xF),
      by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
          Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
          Matrix.transvection_zero]⟩
  have hmap_M : M.map (algebraMap (𝓞 F₀) F₀) =
      ((δ⁻¹ * TF * δ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) := by
    ext a b
    have hid_ab : (((δ⁻¹ * δ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) a b =
        (1 : Matrix (Fin N) (Fin N) F₀) a b := by
      rw [inv_mul_cancel, Units.val_one]
    have hTF_val : (TF : Matrix (Fin N) (Fin N) F₀) = 1 + Matrix.single i j xF := rfl
    rw [Units.val_mul, Units.val_mul, hTF_val, mul_add, mul_one, add_mul,
      Matrix.add_apply, ← Units.val_mul, hid_ab, Matrix.map_apply]
    dsimp only [M]
    rw [Matrix.add_apply, map_add]
    have h1_ab : algebraMap (𝓞 F₀) F₀ ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) a b) =
        (1 : Matrix (Fin N) (Fin N) F₀) a b := by
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [h1_ab]
    congr 1
    rw [Matrix.of_apply, map_mul, map_ofNat, map_mul, map_mul, ← hQ a i, ← hP j b]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [Matrix.single_apply_same]
        dsimp only [xF]
        ring
      · intro k _ hki
        rw [Matrix.single_apply_of_row_ne hki.symm, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · intro k _ hkj
      have hz : ((((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) *
          Matrix.single i j xF) a k) = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hli : l = i
        · subst hli
          simp [hkj.symm]
        · simp [Ne.symm hli]
      rw [hz, zero_mul]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hdet_M : M.det = 1 := by
    apply Subtype.ext
    change algebraMap (𝓞 F₀) F₀ M.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap_M, Units.val_mul, Units.val_mul,
      Matrix.det_mul, Matrix.det_mul]
    have hTF_det : (TF : Matrix (Fin N) (Fin N) F₀).det = 1 :=
      Matrix.det_transvection_of_ne i j hij xF
    have hδ_det : (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)).det *
        (δ : Matrix (Fin N) (Fin N) F₀).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    rw [hTF_det, mul_one, hδ_det]
  let g : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := ⟨M, hdet_M⟩
  refine ⟨g, ?_, ?_⟩
  · rw [mem_pureCongThree]
    apply Subtype.ext
    ext a b
    change Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)}) (M a b) =
      (1 : Matrix (Fin N) (Fin N) _) a b
    dsimp only [M]
    rw [Matrix.add_apply, map_add, Matrix.of_apply]
    have hz : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F₀)}) (3 * (Q a i * s * P j b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    rw [hz, add_zero]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  · have hgl_g : Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) g.toGL = δ⁻¹ * TF * δ :=
      Units.ext hmap_M
    rw [hgl_g]
    have hcanc : δ * (δ⁻¹ * TF * δ) * δ⁻¹ = TF := by group
    rw [hcanc]

/-- Cusp-conjugated elementary transvection in `congElem F₀ N` whose `δ`-conjugate is
`Matrix.transvection i j ((cuspStep d) * r)` (`5 ≤ N`) (`\label{def:gs-crlf-transvec}`). -/
@[expose]
def cuspTransvec {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (_hij : i ≠ j) (r : 𝓞 F₀) :
    congElem F₀ N :=
  have hl := thirdIdx_ne (by omega : 3 ≤ N) i j
  let g₁ := (exists_conj_factor δ d hclear hl.1.symm 1).choose
  let hg₁ := (exists_conj_factor δ d hclear hl.1.symm 1).choose_spec
  let g₂ := (exists_conj_factor δ d hclear hl.2 r).choose
  let hg₂ := (exists_conj_factor δ d hclear hl.2 r).choose_spec
  ⟨⟨⁅g₁, g₂⁆, comm_mem_elem_of_hasBassStab (𝓞 F₀) hBass (by omega : 4 ≤ N) g₁ g₂⟩,
    mem_congElem.mpr (by
      change ⁅g₁, g₂⁆ ∈ pureCongThree F₀ N
      rw [commutatorElement_def]
      exact (pureCongThree F₀ N).mul_mem
        ((pureCongThree F₀ N).mul_mem
          ((pureCongThree F₀ N).mul_mem hg₁.1 hg₂.1)
          ((pureCongThree F₀ N).inv_mem hg₁.1))
        ((pureCongThree F₀ N).inv_mem hg₂.1))⟩

/-- Rational `δ`-conjugate evaluation `cuspMat δ (cuspTransvec ... hij r) =
Matrix.transvection i j ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r)`
(`\label{prop:gs-crlf-transvec-laws}`). -/
@[scoped simp]
theorem cuspTransvec_mat {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (hij : i ≠ j) (r : 𝓞 F₀) :
    cuspMat δ (cuspTransvec hBass hN δ d hclear hij r) =
      Matrix.transvection i j ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r) := by
  have hl := thirdIdx_ne (by omega : 3 ≤ N) i j
  let l := thirdIdx (by omega : 3 ≤ N) i j
  let g₁ := (exists_conj_factor δ d hclear hl.1.symm 1).choose
  let hg₁ := (exists_conj_factor δ d hclear hl.1.symm 1).choose_spec
  let g₂ := (exists_conj_factor δ d hclear hl.2 r).choose
  let hg₂ := (exists_conj_factor δ d hclear hl.2 r).choose_spec
  let u₁ : GL (Fin N) F₀ :=
    δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) g₁.toGL * δ⁻¹
  let u₂ : GL (Fin N) F₀ :=
    δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) g₂.toGL * δ⁻¹
  have hcomm_gl : δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ⁅g₁, g₂⁆.toGL * δ⁻¹ =
      ⁅u₁, u₂⁆ := by
    dsimp only [u₁, u₂]
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_def, commutatorElement_def]
    group
  have hval_eq : cuspMat δ (cuspTransvec hBass hN δ d hclear hij r) =
      ((⁅u₁, u₂⁆ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) :=
    congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hcomm_gl
  rw [hval_eq]
  have hu₁_val : (u₁ : Matrix (Fin N) (Fin N) F₀) =
      Matrix.transvection i l ((3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ 1) := hg₁.2
  have hu₂_val : (u₂ : Matrix (Fin N) (Fin N) F₀) =
      Matrix.transvection l j ((3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ r) := hg₂.2
  set a₁ : F₀ := (3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ 1
  set a₂ : F₀ := (3 * (d : F₀) ^ 2) * algebraMap (𝓞 F₀) F₀ r
  have hu₁_inv : (((u₁⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) =
      Matrix.transvection i l (-a₁) := by
    have hid : (((u₁⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
        (u₁ : Matrix (Fin N) (Fin N) F₀) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (((u₁⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀))
        = (((u₁⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
            ((u₁ : Matrix (Fin N) (Fin N) F₀) * Matrix.transvection i l (-a₁)) := by
            rw [hu₁_val, Matrix.transvection_mul_transvection_same i l hl.1.symm,
              add_neg_cancel, Matrix.transvection_zero, Matrix.mul_one]
      _ = Matrix.transvection i l (-a₁) := by
            rw [← Matrix.mul_assoc, hid, Matrix.one_mul]
  have hu₂_inv : (((u₂⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) =
      Matrix.transvection l j (-a₂) := by
    have hid : (((u₂⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
        (u₂ : Matrix (Fin N) (Fin N) F₀) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (((u₂⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀))
        = (((u₂⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
            ((u₂ : Matrix (Fin N) (Fin N) F₀) * Matrix.transvection l j (-a₂)) := by
            rw [hu₂_val, Matrix.transvection_mul_transvection_same l j hl.2,
              add_neg_cancel, Matrix.transvection_zero, Matrix.mul_one]
      _ = Matrix.transvection l j (-a₂) := by
            rw [← Matrix.mul_assoc, hid, Matrix.one_mul]
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul,
    hu₁_val, hu₂_val, hu₁_inv, hu₂_inv]
  have hsingle_eq : Matrix.single i l a₁ * Matrix.single l j a₂ =
      Matrix.single i j (a₁ * a₂) := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases hip : i = p
      · by_cases hjq : j = q
        · simp [hip, hjq]
        · simp [hip, hjq]
      · simp [hip]
    · intro m _ hml
      simp [hml.symm]
    · intro hlu
      exact False.elim (hlu (Finset.mem_univ l))
  have h12 : Matrix.transvection i l a₁ * Matrix.transvection l j a₂ =
      1 + Matrix.single i l a₁ + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂) := by
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_one, hsingle_eq]
    abel
  have h3 : (1 + Matrix.single i l a₁ + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂)) *
      Matrix.transvection i l (-a₁) =
      1 + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂) := by
    dsimp only [Matrix.transvection]
    rw [mul_add, mul_one, add_mul, add_mul, add_mul, one_mul,
      single_mul_ne hl.1, single_mul_ne hij.symm, single_mul_ne hij.symm,
      add_zero, add_zero, add_zero]
    have hcancel_il : Matrix.single i l a₁ + Matrix.single i l (-a₁) = 0 := by
      ext p q
      by_cases hip : i = p
      · by_cases hlq : l = q
        · simp [hip, hlq]
        · simp [hip, hlq]
      · simp [hip]
    calc 1 + Matrix.single i l a₁ + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂) +
          Matrix.single i l (-a₁)
        = 1 + (Matrix.single i l a₁ + Matrix.single i l (-a₁)) + Matrix.single l j a₂ +
            Matrix.single i j (a₁ * a₂) := by abel
      _ = 1 + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂) := by rw [hcancel_il, add_zero]
  rw [h12, h3]
  dsimp only [Matrix.transvection]
  rw [mul_add, mul_one, add_mul, add_mul, one_mul,
    single_mul_ne hl.2.symm, single_mul_ne hl.2.symm, add_zero, add_zero]
  have hcancel_lj : Matrix.single l j a₂ + Matrix.single l j (-a₂) = 0 := by
    ext p q
    by_cases hlp : l = p
    · by_cases hjq : j = q
      · simp [hlp, hjq]
      · simp [hlp, hjq]
    · simp [hlp]
  have ha_prod : a₁ * a₂ = (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r := by
    dsimp only [a₁, a₂, cuspStep]
    rw [map_one]
    push_cast
    ring
  calc 1 + Matrix.single l j a₂ + Matrix.single i j (a₁ * a₂) + Matrix.single l j (-a₂)
      = 1 + (Matrix.single l j a₂ + Matrix.single l j (-a₂)) +
          Matrix.single i j (a₁ * a₂) := by abel
    _ = 1 + Matrix.single i j ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r) := by
          rw [hcancel_lj, add_zero, ha_prod]

/-- Identity evaluation `cuspTransvec ... hij 0 = 1` (`\label{prop:gs-crlf-transvec-laws}`). -/
@[scoped simp]
theorem cuspTransvec_zero {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (hij : i ≠ j) :
    cuspTransvec hBass hN δ d hclear hij 0 = 1 := by
  apply cuspMat_inj δ
  rw [cuspTransvec_mat, map_zero, mul_zero, Matrix.transvection_zero, cuspMat_one]

/-- Additivity of `cuspTransvec` (`\label{prop:gs-crlf-transvec-laws}`). -/
theorem cuspTransvec_add {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (hij : i ≠ j) (r s : 𝓞 F₀) :
    cuspTransvec hBass hN δ d hclear hij r *
        cuspTransvec hBass hN δ d hclear hij s =
      cuspTransvec hBass hN δ d hclear hij (r + s) := by
  apply cuspMat_inj δ
  rw [cuspMat_mul, cuspTransvec_mat, cuspTransvec_mat, cuspTransvec_mat,
    Matrix.transvection_mul_transvection_same i j hij, map_add, mul_add]

/-- Non-chained commutation of `cuspTransvec` when `j ≠ k` and `i ≠ l`
(`\label{prop:gs-crlf-transvec-laws}`). -/
theorem cuspTransvec_comm {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : 𝓞 F₀) :
    Commute (cuspTransvec hBass hN δ d hclear hij r)
      (cuspTransvec hBass hN δ d hclear hkl s) := by
  rw [commute_iff_eq]
  apply cuspMat_inj δ
  rw [cuspMat_mul, cuspMat_mul, cuspTransvec_mat, cuspTransvec_mat]
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hjk, add_zero,
    add_mul, one_mul, mul_add, mul_one, single_mul_ne hil.symm, add_zero]
  abel

/-- Chained commutator identity `⁅cuspTransvec hij r, cuspTransvec hjk s⁆ =
cuspTransvec hik ((cuspStep d : 𝓞 F₀) * r * s)` (`\label{prop:gs-crlf-transvec-laws}`). -/
theorem cuspTransvec_chain {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : 𝓞 F₀) :
    ⁅cuspTransvec hBass hN δ d hclear hij r,
      cuspTransvec hBass hN δ d hclear hjk s⁆ =
      cuspTransvec hBass hN δ d hclear hik ((cuspStep d : 𝓞 F₀) * r * s) := by
  apply eq_of_mul_inv_eq_one
  have hab : cuspTransvec hBass hN δ d hclear hij r *
        cuspTransvec hBass hN δ d hclear hjk s =
      cuspTransvec hBass hN δ d hclear hik ((cuspStep d : 𝓞 F₀) * r * s) *
        (cuspTransvec hBass hN δ d hclear hjk s *
          cuspTransvec hBass hN δ d hclear hij r) := by
    apply cuspMat_inj δ
    rw [cuspMat_mul, cuspMat_mul, cuspMat_mul,
      cuspTransvec_mat, cuspTransvec_mat, cuspTransvec_mat]
    set a₁ : F₀ := (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r
    set a₂ : F₀ := (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ s
    have hsingle_eq : Matrix.single i j a₁ * Matrix.single j k a₂ =
        Matrix.single i k (a₁ * a₂) := by
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · by_cases hip : i = p
        · by_cases hkq : k = q
          · simp [hip, hkq]
          · simp [hip, hkq]
        · simp [hip]
      · intro m _ hmj
        simp [hmj.symm]
      · intro hju
        exact False.elim (hju (Finset.mem_univ j))
    have hba : Matrix.transvection j k a₂ * Matrix.transvection i j a₁ =
        1 + Matrix.single j k a₂ + Matrix.single i j a₁ := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hik.symm, add_zero]
      abel
    have hprod : Matrix.transvection i j a₁ * Matrix.transvection j k a₂ =
        1 + Matrix.single i j a₁ + Matrix.single j k a₂ + Matrix.single i k (a₁ * a₂) := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, hsingle_eq]
      abel
    rw [hba, hprod]
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_add, mul_one,
      single_mul_ne hjk.symm, single_mul_ne hik.symm, add_zero, add_zero]
    have hring : (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ ((cuspStep d : 𝓞 F₀) * r * s) =
        a₁ * a₂ := by
      dsimp only [a₁, a₂]
      rw [map_mul, map_mul, map_natCast]
      ring
    rw [hring]
    abel
  rw [commutatorElement_def, hab]
  group

/-- Natural-power law `(cuspTransvec ... hij r) ^ n = cuspTransvec ... hij ((n : 𝓞 F₀) * r)`
(`\label{prop:gs-crlf-transvec-laws}`). -/
theorem cuspTransvec_pow {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {i j : Fin N} (hij : i ≠ j) (r : 𝓞 F₀) :
    ∀ n : ℕ, (cuspTransvec hBass hN δ d hclear hij r) ^ n =
      cuspTransvec hBass hN δ d hclear hij ((n : 𝓞 F₀) * r)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, cuspTransvec_pow hBass hN δ d hclear hij r n, cuspTransvec_add]
      congr 1
      push_cast
      ring

/-! ### 2. Divisible Cusp Root Lifts (`cuspLift`, `5 ≤ N`) -/

private theorem exists_off_four {N : ℕ} (hN : 5 ≤ N) (a b c e : Fin N) :
    ∃ m : Fin N, m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ e := by
  classical
  let S : Finset (Fin N) := {a, b, c, e}
  have hcard : S.card ≤ 4 := by
    calc S.card ≤ ({b, c, e} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, e} : Finset (Fin N)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({e} : Finset (Fin N)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hpos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  have hnot : m ∉ S := (Finset.mem_sdiff.mp hm).2
  dsimp only [S] at hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨m, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩

/-- Auxiliary commutator lift of `cuspTransvec ... hik ((cuspStep d ^ 2) * r)` inside
`CentralCover (congElem F₀ N) α` (`5 ≤ N`) (`\label{def:gs-crlf-lifts}`). -/
@[expose]
def sqLift {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (_hik : i ≠ k) (r : 𝓞 F₀) :
    CentralCover (congElem F₀ N) α :=
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  liftComm (cuspTransvec hBass hN δ d hclear hj.1.symm (cuspStep d : 𝓞 F₀))
    (cuspTransvec hBass hN δ d hclear hj.2 r)

/-- Base projection `(sqLift ... hik r).base = cuspTransvec ... hik ((cuspStep d ^ 2) * r)`
(`\label{def:gs-crlf-lifts}`). -/
@[scoped simp]
theorem sqLift_base {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (sqLift hBass hN δ d hclear (α := α) hik r).base =
      cuspTransvec hBass hN δ d hclear hik (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * r) := by
  dsimp only [sqLift]
  rw [liftComm_base, cuspTransvec_chain hBass hN δ d hclear _ _ hik]
  congr 1
  push_cast
  ring

private theorem swap_cusp_aux {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i a b k : Fin N} (hia : i ≠ a) (hib : i ≠ b) (hik : i ≠ k)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (r s : 𝓞 F₀) :
    liftComm (α := α) (cuspTransvec hBass hN δ d hclear hia 1)
        (cuspTransvec hBass hN δ d hclear hak ((cuspStep d : 𝓞 F₀) * r * s)) =
      liftComm (α := α) (cuspTransvec hBass hN δ d hclear hib ((cuspStep d : 𝓞 F₀) * r))
        (cuspTransvec hBass hN δ d hclear hbk s) := by
  obtain ⟨m, hmi, hma, hmb, hmk⟩ := exists_off_four hN i a b k
  let T := @cuspTransvec F₀ _ hBass N hN δ d hclear
  let A : CentralCover _ α := ⟨T hia 1, 0⟩
  let B : CentralCover _ α := ⟨T hab r, 0⟩
  let C : CentralCover _ α := ⟨T hbk s, 0⟩
  let U : CentralCover _ α := ⟨T hib ((cuspStep d : 𝓞 F₀) * r), 0⟩
  let W : CentralCover _ α := liftComm (T hma.symm 1) (T hmk (r * s))
  have hBC_base : ⁅B, C⁆.base = T hak ((cuspStep d : 𝓞 F₀) * r * s) := by
    rw [comm_eq_lift, liftComm_base]
    exact cuspTransvec_chain hBass hN δ d hclear hab hbk hak r s
  have hW_base : W.base = T hak ((cuspStep d : 𝓞 F₀) * r * s) := by
    dsimp only [W, T]
    rw [liftComm_base, cuspTransvec_chain hBass hN δ d hclear hma.symm hmk hak]
    congr 1
    ring
  have hBC_diff : (⁅B, C⁆ * W⁻¹).base = 1 := by
    change coverBase (α := α) (⁅B, C⁆ * W⁻¹) = 1
    rw [map_mul, map_inv, coverBase_apply, coverBase_apply, hBC_base, hW_base, mul_inv_cancel]
  have hAC_comm : Commute A.base C.base :=
    cuspTransvec_comm hBass hN δ d hclear hia hbk hab hik 1 s
  have hACA_base : (A * C * A⁻¹).base = C.base := by
    change A.base * C.base * A.base⁻¹ = C.base
    rw [hAC_comm.eq]
    group
  have hABA_base : (A * B * A⁻¹).base = (U * B).base := by
    change T hia 1 * T hab r * (T hia 1)⁻¹ = T hib ((cuspStep d : 𝓞 F₀) * r) * T hab r
    have hch := cuspTransvec_chain hBass hN δ d hclear hia hab hib 1 r
    rw [commutatorElement_def] at hch
    have hmul : (cuspStep d : 𝓞 F₀) * 1 * r = (cuspStep d : 𝓞 F₀) * r := by ring
    rw [hmul] at hch
    dsimp only [T]
    rw [← hch]
    group
  have hLHS : A * ⁅B, C⁆ * A⁻¹ =
      liftComm (T hia 1) (T hak ((cuspStep d : 𝓞 F₀) * r * s)) * ⁅B, C⁆ := by
    have hcomm_eq : ⁅A, ⁅B, C⁆⁆ =
        liftComm (T hia 1) (T hak ((cuspStep d : 𝓞 F₀) * r * s)) := by
      rw [comm_eq_lift, hBC_base]
    calc A * ⁅B, C⁆ * A⁻¹
        = ⁅A, ⁅B, C⁆⁆ * ⁅B, C⁆ := by
            rw [commutatorElement_def]
            group
      _ = liftComm (T hia 1) (T hak ((cuspStep d : 𝓞 F₀) * r * s)) * ⁅B, C⁆ := by
            rw [hcomm_eq]
  have hRHS_conj : A * ⁅B, C⁆ * A⁻¹ = ⁅U * B, C⁆ := by
    have hconj : A * ⁅B, C⁆ * A⁻¹ = ⁅A * B * A⁻¹, A * C * A⁻¹⁆ := by
      rw [commutatorElement_def, commutatorElement_def]
      group
    rw [hconj, comm_eq_lift, hABA_base, hACA_base, ← comm_eq_lift]
  have hUW_comm : Commute U W := by
    refine (comm_of_base ?_ ?_).symm
    · exact cuspTransvec_comm hBass hN δ d hclear hma.symm hib hmi hab 1 _
    · exact cuspTransvec_comm hBass hN δ d hclear hmk hib hik.symm hmb (r * s) _
  have hUBC_comm : Commute U ⁅B, C⁆ := by
    have hcent : Commute U (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff U).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUW_comm
  have hUCW_comm : Commute ⁅U, C⁆ W := by
    have hUC_base : ⁅U, C⁆.base =
        T hik ((cuspStep d : 𝓞 F₀) * ((cuspStep d : 𝓞 F₀) * r) * s) := by
      rw [comm_eq_lift, liftComm_base]
      exact cuspTransvec_chain hBass hN δ d hclear hib hbk hik _ s
    refine (comm_of_base ?_ ?_).symm
    · rw [hUC_base]
      exact cuspTransvec_comm hBass hN δ d hclear hma.symm hik hmi hak 1 _
    · rw [hUC_base]
      exact cuspTransvec_comm hBass hN δ d hclear hmk hik hik.symm hmk (r * s) _
  have hUCBC : Commute ⁅U, C⁆ ⁅B, C⁆ := by
    have hcent : Commute ⁅U, C⁆ (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff ⁅U, C⁆).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUCW_comm
  have hUBC : ⁅U * B, C⁆ = ⁅U, C⁆ * ⁅B, C⁆ := by
    calc ⁅U * B, C⁆
        = (U * ⁅B, C⁆ * U⁻¹) * ⁅U, C⁆ := by
            rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
            group
      _ = ⁅B, C⁆ * ⁅U, C⁆ := by
            rw [hUBC_comm.eq]
            group
      _ = ⁅U, C⁆ * ⁅B, C⁆ := hUCBC.symm.eq
  have heq_all :
      liftComm (T hia 1) (T hak ((cuspStep d : 𝓞 F₀) * r * s)) * ⁅B, C⁆ =
        ⁅U, C⁆ * ⁅B, C⁆ :=
    hLHS.symm.trans (hRHS_conj.trans hUBC)
  have hcancel := mul_right_cancel heq_all
  rwa [comm_eq_lift] at hcancel

private theorem sqLift_eq {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r : 𝓞 F₀) :
    liftComm (α := α) (cuspTransvec hBass hN δ d hclear hij (cuspStep d : 𝓞 F₀))
        (cuspTransvec hBass hN δ d hclear hjk r) =
      sqLift hBass hN δ d hclear hik r ∧
    liftComm (α := α) (cuspTransvec hBass hN δ d hclear hij 1)
        (cuspTransvec hBass hN δ d hclear hjk ((cuspStep d : 𝓞 F₀) * r)) =
      sqLift hBass hN δ d hclear hik r := by
  let jz := thirdIdx (by omega : 3 ≤ N) i k
  have hjz := thirdIdx_ne (by omega : 3 ≤ N) i k
  obtain ⟨a, hai, haj, hak, hajz⟩ := exists_off_four hN i j k jz
  have haj_eq : liftComm (α := α) (cuspTransvec hBass hN δ d hclear hai.symm 1)
      (cuspTransvec hBass hN δ d hclear hak ((cuspStep d : 𝓞 F₀) * r)) =
      liftComm (cuspTransvec hBass hN δ d hclear hij (cuspStep d : 𝓞 F₀))
        (cuspTransvec hBass hN δ d hclear hjk r) := by
    have h := swap_cusp_aux (α := α) hBass hN δ d hclear hai.symm hij hik haj hak hjk 1 r
    simpa only [mul_one, one_mul] using h
  have hajz_eq : liftComm (α := α) (cuspTransvec hBass hN δ d hclear hai.symm 1)
      (cuspTransvec hBass hN δ d hclear hak ((cuspStep d : 𝓞 F₀) * r)) =
      sqLift hBass hN δ d hclear hik r := by
    have h := swap_cusp_aux (α := α) hBass hN δ d hclear hai.symm hjz.1.symm hik hajz hak
      hjz.2 1 r
    dsimp only [sqLift]
    simpa only [mul_one, one_mul] using h
  have hfirst := haj_eq.symm.trans hajz_eq
  refine ⟨hfirst, ?_⟩
  have hja_eq : liftComm (α := α) (cuspTransvec hBass hN δ d hclear hij 1)
      (cuspTransvec hBass hN δ d hclear hjk ((cuspStep d : 𝓞 F₀) * r)) =
      liftComm (cuspTransvec hBass hN δ d hclear hai.symm (cuspStep d : 𝓞 F₀))
        (cuspTransvec hBass hN δ d hclear hak r) := by
    have h := swap_cusp_aux (α := α) hBass hN δ d hclear hij hai.symm hik haj.symm hjk hak 1 r
    simpa only [mul_one, one_mul] using h
  have hasq : liftComm (α := α)
      (cuspTransvec hBass hN δ d hclear hai.symm (cuspStep d : 𝓞 F₀))
      (cuspTransvec hBass hN δ d hclear hak r) =
      liftComm (cuspTransvec hBass hN δ d hclear hij (cuspStep d : 𝓞 F₀))
        (cuspTransvec hBass hN δ d hclear hjk r) := by
    obtain ⟨b, hbi, hba, hbk, hbj⟩ := exists_off_four hN i a k j
    have ha := swap_cusp_aux (α := α) hBass hN δ d hclear hbi.symm hai.symm hik hba hbk hak 1 r
    have hb := swap_cusp_aux (α := α) hBass hN δ d hclear hbi.symm hij hik hbj hbk hjk 1 r
    simpa only [mul_one, one_mul] using ha.symm.trans hb
  exact hja_eq.trans (hasq.trans hfirst)

private theorem sqLift_add {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : 𝓞 F₀) :
    sqLift hBass hN δ d hclear (α := α) hik r *
        sqLift hBass hN δ d hclear hik s =
      sqLift hBass hN δ d hclear hik (r + s) := by
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  let j := thirdIdx (by omega : 3 ≤ N) i k
  let x : CentralCover _ α := ⟨cuspTransvec hBass hN δ d hclear hj.1.symm (cuspStep d : 𝓞 F₀), 0⟩
  let ya : CentralCover _ α := ⟨cuspTransvec hBass hN δ d hclear hj.2 r, 0⟩
  let yb : CentralCover _ α := ⟨cuspTransvec hBass hN δ d hclear hj.2 s, 0⟩
  have hy_prod : (ya * yb).base = cuspTransvec hBass hN δ d hclear hj.2 (r + s) := by
    change ya.base * yb.base = _
    rw [cuspTransvec_add]
  have hsum : sqLift hBass hN δ d hclear (α := α) hik (r + s) = ⁅x, ya * yb⁆ := by
    rw [comm_eq_lift, hy_prod]
    rfl
  have hr : sqLift hBass hN δ d hclear (α := α) hik r = ⁅x, ya⁆ := rfl
  have hs : sqLift hBass hN δ d hclear (α := α) hik s = ⁅x, yb⁆ := rfl
  obtain ⟨b, hbi, hbj, hbk, _⟩ := exists_off_four hN i j k i
  have hya_comm : Commute ya (sqLift hBass hN δ d hclear (α := α) hik s) := by
    rw [← (sqLift_eq hBass hN δ d hclear hbi.symm hbk hik s).1]
    refine (comm_of_base ?_ ?_).symm
    · exact cuspTransvec_comm hBass hN δ d hclear hbi.symm hj.2 hbj hik _ r
    · exact cuspTransvec_comm hBass hN δ d hclear hbk hj.2 hj.2.symm hbk s r
  rw [hs] at hya_comm
  rw [hsum, hr, hs]
  calc ⁅x, ya⁆ * ⁅x, yb⁆
      = ⁅x, ya⁆ * (ya * ⁅x, yb⁆ * ya⁻¹) := by
          rw [hya_comm.eq]
          group
    _ = ⁅x, ya * yb⁆ := by
          rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
          group

private theorem central_pow {G : Type*} [Group G] {α : G × G → ℝ}
    [hα : Fact (NormCocycle G α)] (c : ℝ) :
    ∀ n : ℕ, (⟨1, c⟩ : CentralCover G α) ^ n = ⟨1, (n : ℝ) * c⟩
  | 0 => by
      rw [pow_zero]
      refine CentralCover.ext rfl ?_
      change (0 : ℝ) = ((0 : ℕ) : ℝ) * c
      simp
  | n + 1 => by
      rw [pow_succ, central_pow c n]
      refine CentralCover.ext (mul_one 1) ?_
      change (n : ℝ) * c + c + α (1, 1) = ((n + 1 : ℕ) : ℝ) * c
      rw [hα.out.2, add_zero]
      push_cast
      ring

private theorem mul_central_pow {G : Type*} [Group G] {α : G × G → ℝ}
    [Fact (NormCocycle G α)] (x : CentralCover G α) (c : ℝ) (n : ℕ) :
    (x * ⟨1, c⟩) ^ n = x ^ n * ⟨1, (n : ℝ) * c⟩ := by
  have hcomm : Commute x (⟨1, c⟩ : CentralCover G α) := (comm_base_one rfl x).symm
  rw [hcomm.mul_pow, central_pow]

private theorem eq_base_pow {G : Type*} [Group G] {α : G × G → ℝ}
    [Fact (NormCocycle G α)] {n : ℕ} (hn : 0 < n) {x y : CentralCover G α}
    (hbase : x.base = y.base) (hpow : x ^ n = y ^ n) :
    x = y := by
  let diff := x * y⁻¹
  have hd_base : diff.base = 1 := by
    change x.base * (y.base)⁻¹ = 1
    rw [hbase, mul_inv_cancel]
  have hd_eq : diff = ⟨1, diff.fiber⟩ := CentralCover.ext hd_base rfl
  have hx_eq : x = y * ⟨1, diff.fiber⟩ := by
    rw [← hd_eq, (comm_base_one hd_base y).symm.eq]
    dsimp only [diff]
    group
  rw [hx_eq, mul_central_pow] at hpow
  have hone : (⟨1, (n : ℝ) * diff.fiber⟩ : CentralCover G α) = 1 :=
    mul_left_cancel (hpow.trans (mul_one (y ^ n)).symm)
  have hfib : (n : ℝ) * diff.fiber = 0 := congrArg CentralCover.fiber hone
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdf : diff.fiber = 0 := (mul_eq_zero.mp hfib).resolve_left hnR
  have hd_one : diff = 1 := by
    rw [hd_eq, hdf]
    rfl
  exact eq_of_mul_inv_eq_one hd_one

/-- Exact `(cuspStep d) ^ 2`-divisible central-cover root lift of `cuspTransvec` (`5 ≤ N`)
(`\label{def:gs-crlf-lifts}`). -/
@[expose]
def cuspLift {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    CentralCover (congElem F₀ N) α :=
  let z : CentralCover (congElem F₀ N) α := ⟨cuspTransvec hBass hN δ d hclear hik r, 0⟩
  z * ⟨1, (sqLift hBass hN δ d hclear (α := α) hik r *
    (z ^ (cuspStep d ^ 2))⁻¹).fiber / ((cuspStep d ^ 2 : ℕ) : ℝ)⟩

/-- Base projection `(cuspLift ... hik r).base = cuspTransvec ... hik r`
(`\label{def:gs-crlf-lifts}`). -/
@[scoped simp]
theorem cuspLift_base {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) (d : ℕ)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (cuspLift hBass hN δ d hclear (α := α) hik r).base =
      cuspTransvec hBass hN δ d hclear hik r := by
  dsimp only [cuspLift]
  change cuspTransvec hBass hN δ d hclear hik r * 1 = _
  exact mul_one _

/-- Exact `(cuspStep d) ^ 2`-power law `(cuspLift ... hik r) ^ (cuspStep d ^ 2) = sqLift ...`
(`\label{def:gs-crlf-lifts}`). -/
theorem cuspLift_pow {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r : 𝓞 F₀) :
    (cuspLift hBass hN δ d hclear (α := α) hik r) ^ (cuspStep d ^ 2) =
      sqLift hBass hN δ d hclear (α := α) hik r := by
  let mSq : ℕ := cuspStep d ^ 2
  have hm_pos : 0 < mSq := pow_pos (cuspStep_pos hd) 2
  let z : CentralCover (congElem F₀ N) α := ⟨cuspTransvec hBass hN δ d hclear hik r, 0⟩
  let diff : CentralCover (congElem F₀ N) α :=
    sqLift hBass hN δ d hclear (α := α) hik r * (z ^ mSq)⁻¹
  have hz_base : (z ^ mSq).base =
      cuspTransvec hBass hN δ d hclear hik ((mSq : 𝓞 F₀) * r) := by
    change coverBase (α := α) (z ^ mSq) = _
    rw [map_pow, coverBase_apply, cuspTransvec_pow]
  have hd_base : diff.base = 1 := by
    change (sqLift hBass hN δ d hclear (α := α) hik r).base * ((z ^ mSq)⁻¹).base = 1
    rw [sqLift_base, show ((z ^ mSq)⁻¹).base = ((z ^ mSq).base)⁻¹ from rfl, hz_base]
    dsimp only [mSq]
    rw [mul_inv_cancel]
  have hd_eq : diff = ⟨1, diff.fiber⟩ := CentralCover.ext hd_base rfl
  change (z * ⟨1, diff.fiber / (mSq : ℝ)⟩) ^ mSq = _
  rw [mul_central_pow]
  have hmR : (mSq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hring : (mSq : ℝ) * (diff.fiber / (mSq : ℝ)) = diff.fiber := mul_div_cancel₀ _ hmR
  rw [hring, ← hd_eq, (comm_base_one hd_base (z ^ mSq)).symm.eq]
  dsimp only [diff]
  group

/-- Non-chained commutation of `cuspLift` when `j ≠ k` and `i ≠ l` (`5 ≤ N`)
(`\label{thm:gs-crlf-rels}`). -/
theorem cuspLift_comm {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : 𝓞 F₀) :
    Commute (cuspLift hBass hN δ d hclear (α := α) hij r)
      (cuspLift hBass hN δ d hclear (α := α) hkl s) := by
  let u := cuspLift hBass hN δ d hclear (α := α) hij r
  let v := cuspLift hBass hN δ d hclear (α := α) hkl s
  obtain ⟨m, hmi, hmj, hmk, hml⟩ := exists_off_four hN i j k l
  have hsq_comm : Commute (sqLift hBass hN δ d hclear (α := α) hij r) v := by
    rw [← (sqLift_eq hBass hN δ d hclear hmi.symm hmj hij r).1]
    refine comm_of_base ?_ ?_
    · rw [cuspLift_base]
      exact cuspTransvec_comm hBass hN δ d hclear hmi.symm hkl hmk hil _ s
    · rw [cuspLift_base]
      exact cuspTransvec_comm hBass hN δ d hclear hmj hkl hjk hml r s
  have hconj_eq : v * u * v⁻¹ = u := by
    refine eq_base_pow (pow_pos (cuspStep_pos hd) 2) ?_ ?_
    · change v.base * u.base * v.base⁻¹ = u.base
      rw [cuspLift_base, cuspLift_base,
        (cuspTransvec_comm hBass hN δ d hclear hkl hij hil.symm hjk.symm s r).eq]
      group
    · rw [conj_pow, cuspLift_pow hBass hN δ hd hclear, hsq_comm.symm.eq]
      group
  rw [commute_iff_eq]
  calc u * v = (v * u * v⁻¹) * v := by rw [hconj_eq]
    _ = v * u := by group

/-- Exact additivity of `cuspLift` (`5 ≤ N`) (`\label{thm:gs-crlf-rels}`). -/
theorem cuspLift_add {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : 𝓞 F₀) :
    cuspLift hBass hN δ d hclear (α := α) hik r *
        cuspLift hBass hN δ d hclear hik s =
      cuspLift hBass hN δ d hclear hik (r + s) := by
  let u := cuspLift hBass hN δ d hclear (α := α) hik r
  let v := cuspLift hBass hN δ d hclear (α := α) hik s
  have huv_comm : Commute u v := by
    have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
    have hsq_v : Commute (sqLift hBass hN δ d hclear (α := α) hik r) v := by
      dsimp only [sqLift]
      refine comm_of_base ?_ ?_
      · rw [cuspLift_base]
        exact cuspTransvec_comm hBass hN δ d hclear hj.1.symm hik hj.1 hik _ s
      · rw [cuspLift_base]
        exact cuspTransvec_comm hBass hN δ d hclear hj.2 hik hik.symm hj.2 r s
    have hconj : v * u * v⁻¹ = u := by
      refine eq_base_pow (pow_pos (cuspStep_pos hd) 2) ?_ ?_
      · change v.base * u.base * v.base⁻¹ = u.base
        rw [cuspLift_base, cuspLift_base, cuspTransvec_add, add_comm, ← cuspTransvec_add]
        group
      · rw [conj_pow, cuspLift_pow hBass hN δ hd hclear, hsq_v.symm.eq]
        group
    rw [commute_iff_eq]
    calc u * v = (v * u * v⁻¹) * v := by rw [hconj]
      _ = v * u := by group
  refine eq_base_pow (pow_pos (cuspStep_pos hd) 2) ?_ ?_
  · change u.base * v.base = (cuspLift hBass hN δ d hclear hik (r + s)).base
    rw [cuspLift_base, cuspLift_base, cuspLift_base, cuspTransvec_add]
  · rw [huv_comm.mul_pow, cuspLift_pow hBass hN δ hd hclear,
      cuspLift_pow hBass hN δ hd hclear, cuspLift_pow hBass hN δ hd hclear, sqLift_add]

/-- Identity evaluation `cuspLift ... hik 0 = 1` (`\label{thm:gs-crlf-rels}`). -/
@[scoped simp]
theorem cuspLift_zero {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i k : Fin N} (hik : i ≠ k) :
    cuspLift hBass hN δ d hclear (α := α) hik 0 = 1 := by
  have h := cuspLift_add hBass hN δ hd hclear (α := α) hik 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private theorem comm_pow_left {G : Type*} [Group G] {u v : G} (hc : Commute u ⁅u, v⁆) :
    ∀ n : ℕ, ⁅u ^ n, v⁆ = ⁅u, v⁆ ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := comm_pow_left hc n
      calc ⁅u ^ (n + 1), v⁆
          = (u ^ n * ⁅u, v⁆ * (u ^ n)⁻¹) * ⁅u ^ n, v⁆ := by
              rw [pow_succ, commutatorElement_def, commutatorElement_def, commutatorElement_def]
              group
        _ = ⁅u, v⁆ * ⁅u, v⁆ ^ n := by
              rw [(hc.pow_left n).eq, ih]
              group
        _ = ⁅u, v⁆ ^ (n + 1) := by rw [← pow_succ']

/-- Exact Chevalley commutator relation `⁅cuspLift hij r, cuspLift hjk s⁆ =
cuspLift hik ((cuspStep d : 𝓞 F₀) * r * s)` (`5 ≤ N`) (`\label{thm:gs-crlf-rels}`). -/
theorem cuspLift_chain {F₀ : Type*} [Field F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : 𝓞 F₀) :
    ⁅cuspLift hBass hN δ d hclear (α := α) hij r,
      cuspLift hBass hN δ d hclear (α := α) hjk s⁆ =
      cuspLift hBass hN δ d hclear (α := α) hik ((cuspStep d : 𝓞 F₀) * r * s) := by
  let mSq : ℕ := cuspStep d ^ 2
  let u := cuspLift hBass hN δ d hclear (α := α) hij r
  let v := cuspLift hBass hN δ d hclear (α := α) hjk s
  let w := ⁅u, v⁆
  let t := cuspLift hBass hN δ d hclear (α := α) hik ((cuspStep d : 𝓞 F₀) * r * s)
  have hw_base : w.base =
      cuspTransvec hBass hN δ d hclear hik ((cuspStep d : 𝓞 F₀) * r * s) := by
    change coverBase (α := α) ⁅u, v⁆ = _
    rw [map_commutatorElement, coverBase_apply, coverBase_apply, cuspLift_base, cuspLift_base,
      cuspTransvec_chain hBass hN δ d hclear hij hjk hik]
  have hwt_one : (w * t⁻¹).base = 1 := by
    change w.base * t.base⁻¹ = 1
    rw [hw_base, cuspLift_base, mul_inv_cancel]
  have hu_w : Commute u w := by
    have heq : w = (w * t⁻¹) * t := by group
    rw [heq]
    exact (comm_base_one hwt_one u).symm.mul_right
      (cuspLift_comm hBass hN δ hd hclear hij hik hij.symm hik r _)
  have hv_usq : Commute v ⁅v, u ^ mSq⁆⁻¹ := by
    have hbase_sq : ⁅u ^ mSq, v⁆.base =
        cuspTransvec hBass hN δ d hclear hik
          ((cuspStep d : 𝓞 F₀) * (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * r) * s) := by
      change coverBase (α := α) ⁅u ^ mSq, v⁆ = _
      rw [map_commutatorElement, coverBase_apply, coverBase_apply,
        cuspLift_pow hBass hN δ hd hclear, sqLift_base, cuspLift_base,
        cuspTransvec_chain hBass hN δ d hclear hij hjk hik]
    let tsq := cuspLift hBass hN δ d hclear (α := α) hik
      ((cuspStep d : 𝓞 F₀) * (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * r) * s)
    have hdiff : (⁅u ^ mSq, v⁆ * tsq⁻¹).base = 1 := by
      change ⁅u ^ mSq, v⁆.base * tsq.base⁻¹ = 1
      rw [hbase_sq, cuspLift_base, mul_inv_cancel]
    have hv_comm : Commute v ⁅u ^ mSq, v⁆ := by
      have heq_sq : ⁅u ^ mSq, v⁆ = (⁅u ^ mSq, v⁆ * tsq⁻¹) * tsq := by group
      rw [heq_sq]
      exact (comm_base_one hdiff v).symm.mul_right
        (cuspLift_comm hBass hN δ hd hclear hjk hik hik.symm hjk s _)
    rwa [commutatorElement_inv]
  have hv_pow : ⁅u ^ mSq, v ^ mSq⁆ = ⁅u ^ mSq, v⁆ ^ mSq := by
    have ha : Commute v ⁅v, u ^ mSq⁆ := by
      have h := hv_usq.inv_right
      rwa [inv_inv] at h
    have hb := comm_pow_left ha mSq
    have hc : ⁅u ^ mSq, v ^ mSq⁆ = ⁅v ^ mSq, u ^ mSq⁆⁻¹ := (commutatorElement_inv _ _).symm
    have hd_inv : ⁅u ^ mSq, v⁆ = ⁅v, u ^ mSq⁆⁻¹ := (commutatorElement_inv _ _).symm
    rw [hc, hb, hd_inv, inv_pow]
  have hw_high : w ^ (mSq * mSq) =
      ⁅sqLift hBass hN δ d hclear (α := α) hij r,
        sqLift hBass hN δ d hclear (α := α) hjk s⁆ := by
    rw [pow_mul, ← comm_pow_left hu_w mSq, ← hv_pow,
      cuspLift_pow hBass hN δ hd hclear, cuspLift_pow hBass hN δ hd hclear]
  have ht_high : t ^ (mSq * mSq) =
      ⁅sqLift hBass hN δ d hclear (α := α) hij r,
        sqLift hBass hN δ d hclear (α := α) hjk s⁆ := by
    rw [pow_mul, cuspLift_pow hBass hN δ hd hclear]
    have hsq_pow : ∀ (m : ℕ) (x : 𝓞 F₀),
        (sqLift hBass hN δ d hclear (α := α) hik x) ^ m =
          sqLift hBass hN δ d hclear hik ((m : 𝓞 F₀) * x) := by
      intro m x
      induction m with
      | zero =>
          have hz : sqLift hBass hN δ d hclear (α := α) hik 0 = 1 := by
            have ha := sqLift_add hBass hN δ d hclear (α := α) hik 0 0
            rw [add_zero] at ha
            exact mul_left_cancel (ha.trans (mul_one _).symm)
          simp [hz]
      | succ m ihm =>
          rw [pow_succ, ihm, sqLift_add]
          congr 1
          push_cast
          ring
    rw [hsq_pow mSq ((cuspStep d : 𝓞 F₀) * r * s)]
    obtain ⟨a, hai, haj, hak, _⟩ := exists_off_four hN i j k i
    have hcomm_sq : ⁅sqLift hBass hN δ d hclear (α := α) hij r,
        sqLift hBass hN δ d hclear (α := α) hjk s⁆ =
        sqLift hBass hN δ d hclear hik ((mSq : 𝓞 F₀) * ((cuspStep d : 𝓞 F₀) * r * s)) := by
      rw [comm_eq_lift, sqLift_base, sqLift_base]
      have hsq_r : (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * r) =
          (cuspStep d : 𝓞 F₀) * ((cuspStep d : 𝓞 F₀) * r) := by
        push_cast
        ring
      rw [hsq_r, ← swap_cusp_aux hBass hN δ d hclear hai.symm hij hik haj hak hjk
        ((cuspStep d : 𝓞 F₀) * r) (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * s)]
      have harg : ((cuspStep d : 𝓞 F₀) * ((cuspStep d : 𝓞 F₀) * r) *
          (((cuspStep d ^ 2 : ℕ) : 𝓞 F₀) * s)) =
          (cuspStep d : 𝓞 F₀) * ((mSq : 𝓞 F₀) * ((cuspStep d : 𝓞 F₀) * r * s)) := by
        dsimp only [mSq]
        push_cast
        ring
      rw [harg]
      exact (sqLift_eq hBass hN δ d hclear hai.symm hak hik _).2
    exact hcomm_sq.symm
  have hm4_pos : 0 < mSq * mSq := Nat.mul_pos (pow_pos (cuspStep_pos hd) 2)
    (pow_pos (cuspStep_pos hd) 2)
  exact eq_base_pow hm4_pos (hw_base.trans (cuspLift_base hBass hN δ d hclear hik _).symm)
    (hw_high.trans ht_high.symm)

/-! ### 3. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `cuspStep` and `cuspMat` over `ℚ` at rank `5`
(`\label{prop:gs-crlf-ground}`). -/
theorem ground_cusp_lift :
    0 < cuspStep 1 ∧ cuspMat (1 : GL (Fin 5) ℚ) (1 : congElem ℚ 5) = 1 :=
  ⟨cuspStep_pos Nat.one_pos, cuspMat_one 1⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift

end
