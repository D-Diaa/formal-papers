/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.ModularSteinbergCup

/-!
# Upper-Triangular Congruence Subgroup `Γ⁰(M)` and Intermediate Pullbacks

This module defines `PaperLib.CongruenceSubgroup.GammaUpper0`, proves `-I` membership and
row-congruence criteria, constructs right-coset quotient bijections on
`H.withCenter ⧸ Δ.withCenter`, defines the intermediate pullbacks
`PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Comap` and
`PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0ScaleComap`, and establishes sign-invariance
of smoothed Siegel units and Kato cup elements.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CongruenceSubgroup.GammaUpper0`: upper-triangular congruence subgroup `Γ⁰(M)` of
  `SL(2, ℤ)` with `(0, 1)` entry divisible by `M`.
* `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Comap`,
  `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0ScaleComap`: inclusion and `diag(l, 1)⁻¹`
  conjugation pullbacks from `X(M, N)` to `X(Γ(M, N) ∩ Γ⁰(l))`.

## Main results

* `PaperLib.CongruenceSubgroup.neg_one_mem_GammaUpper0`,
  `PaperLib.CongruenceSubgroup.neg_one_mem_GammaUpper1_iff`,
  `PaperLib.CongruenceSubgroup.neg_one_mem_GammaMN_iff`: `-I` membership criteria.
* `PaperLib.CongruenceSubgroup.mul_inv_mem_GammaUpper1_iff_dvd_sub`,
  `PaperLib.CongruenceSubgroup.bijective_quotientWithCenter_of_rightCosets`: upper-row congruence
  and right-coset bijection onto `H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter`.
* `PaperLib.CongruenceSubgroup.GammaMN_inf_GammaUpper0_map_sl2zToPSL2R_le_conjAct_scaleGL`,
  `PaperLib.NumberTheory.ModularForms.gammaMNComap_infUpper0_comp_scale`: conjugation containment
  and intermediate degeneracy factorization.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_neg`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_neg_left`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_neg_right`: sign invariance of smoothed
  Siegel units and Kato cup elements.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1--2.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Princeton Univ. Press, Ch. 3.
-/

open Matrix Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.NumberTheory.ModularForms
open scoped MatrixGroups ModularForm Pointwise

namespace PaperLib.CongruenceSubgroup

public section

/-- The congruence subgroup `Γ⁰(M)` of `SL(2, ℤ)` consisting of matrices whose `(0, 1)` entry
is divisible by `M`. -/
def GammaUpper0 (M : ℕ) : Subgroup SL(2, ℤ) where
  carrier := { γ : SL(2, ℤ) | ((γ 0 1 : ℤ) : ZMod M) = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a 0 1 : ℤ) : ZMod M) = 0 at ha
    change ((b 0 1 : ℤ) : ZMod M) = 0 at hb
    change ((((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod M) = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    change ((a 0 0 : ℤ) : ZMod M) * ((b 0 1 : ℤ) : ZMod M) +
      ((a 0 1 : ℤ) : ZMod M) * ((b 1 1 : ℤ) : ZMod M) = 0
    rw [ha, hb]
    ring
  inv_mem' {a} ha := by
    change ((a 0 1 : ℤ) : ZMod M) = 0 at ha
    change (((a⁻¹ : SL(2, ℤ)) 0 1 : ℤ) : ZMod M) = 0
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_one, Int.cast_neg, neg_eq_zero]
    exact ha

@[simp]
theorem mem_GammaUpper0_iff {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ GammaUpper0 M ↔ ((γ 0 1 : ℤ) : ZMod M) = 0 :=
  Iff.rfl

theorem mem_GammaUpper0_iff_dvd {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ GammaUpper0 M ↔ (M : ℤ) ∣ γ 0 1 := by
  rw [mem_GammaUpper0_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

@[simp]
theorem GammaUpper0_one_top : GammaUpper0 1 = ⊤ := by
  ext γ
  simp only [mem_GammaUpper0_iff, Subgroup.mem_top, iff_true]
  exact Subsingleton.elim _ 0

theorem GammaUpper0_le_GammaUpper0_of_dvd {M₁ M₂ : ℕ} (h : M₁ ∣ M₂) :
    GammaUpper0 M₂ ≤ GammaUpper0 M₁ := by
  intro γ hγ
  rw [mem_GammaUpper0_iff_dvd] at hγ ⊢
  exact dvd_trans (Int.ofNat_dvd.mpr h) hγ

theorem GammaUpper1_le_GammaUpper0 (M : ℕ) : GammaUpper1 M ≤ GammaUpper0 M := by
  intro γ hγ
  rw [mem_GammaUpper1_iff_dvd_upperRow] at hγ
  rw [mem_GammaUpper0_iff_dvd]
  exact hγ.2

theorem Gamma_le_GammaUpper0 (M : ℕ) : _root_.CongruenceSubgroup.Gamma M ≤ GammaUpper0 M :=
  (Gamma_le_GammaUpper1 M).trans (GammaUpper1_le_GammaUpper0 M)

instance instFiniteIndexGammaUpper0 (M : ℕ) [NeZero M] : (GammaUpper0 M).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_GammaUpper0 M)

theorem GammaUpper0_lcm_eq_inf (a b : ℕ) :
    GammaUpper0 (Nat.lcm a b) = GammaUpper0 a ⊓ GammaUpper0 b := by
  ext γ
  simp only [Subgroup.mem_inf, mem_GammaUpper0_iff_dvd]
  constructor
  · intro h
    exact ⟨dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left a b)) h,
      dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right a b)) h⟩
  · rintro ⟨ha, hb⟩
    exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.ofNat_dvd_left.mp ha)
      (Int.ofNat_dvd_left.mp hb))

theorem neg_one_mem_GammaUpper0 (M : ℕ) : (-1 : SL(2, ℤ)) ∈ GammaUpper0 M := by
  rw [mem_GammaUpper0_iff_dvd]
  simp

theorem neg_one_mem_GammaUpper1_iff {M : ℕ} : (-1 : SL(2, ℤ)) ∈ GammaUpper1 M ↔ M ∣ 2 := by
  rw [mem_GammaUpper1_iff_dvd_upperRow]
  have h01 : ((-1 : SL(2, ℤ)) 0 1 : ℤ) = 0 := by simp
  have h00 : ((-1 : SL(2, ℤ)) 0 0 : ℤ) = -1 := by simp
  rw [h00, h01]
  constructor
  · rintro ⟨h, _⟩
    exact Int.natCast_dvd_natCast.mp (by simpa using h.neg_right)
  · intro h
    exact ⟨by simpa using (Int.natCast_dvd_natCast.mpr h).neg_right, dvd_zero _⟩

theorem neg_one_mem_GammaMN_iff {M N : ℕ} :
    (-1 : SL(2, ℤ)) ∈ GammaMN M N ↔ M ∣ 2 ∧ N ∣ 2 := by
  rw [mem_GammaMN_iff, neg_one_mem_GammaUpper1_iff, neg_one_mem_Gamma1_iff]

theorem mul_inv_mem_GammaUpper1_iff_dvd_sub {M : ℕ} {A B : SL(2, ℤ)} :
    A * B⁻¹ ∈ GammaUpper1 M ↔ (M : ℤ) ∣ A 0 0 - B 0 0 ∧ (M : ℤ) ∣ A 0 1 - B 0 1 := by
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using B.det_coe
  have h00 : (A * B⁻¹) 0 0 - 1 = (A 0 0 - B 0 0) * B 1 1 - (A 0 1 - B 0 1) * B 1 0 := by
    rw [show (A * B⁻¹) 0 0 = ((A * B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 from rfl]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change A 0 0 * (B⁻¹ 0 0) + A 0 1 * (B⁻¹ 1 0) - 1 = _
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_one_zero]
    linear_combination hdet
  have h01 : (A * B⁻¹) 0 1 = (A 0 1 - B 0 1) * B 0 0 - (A 0 0 - B 0 0) * B 0 1 := by
    rw [show (A * B⁻¹) 0 1 = ((A * B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 from rfl]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change A 0 0 * (B⁻¹ 0 1) + A 0 1 * (B⁻¹ 1 1) = _
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_one,
      Matrix.SpecialLinearGroup.inv_apply_one_one]
    ring
  rw [mem_GammaUpper1_iff_dvd_upperRow]
  constructor
  · rintro ⟨ha, hb⟩
    have hdiff00 : A 0 0 - B 0 0 = ((A * B⁻¹) 0 0 - 1) * B 0 0 + (A * B⁻¹) 0 1 * B 1 0 := by
      rw [h00, h01]
      linear_combination -(A 0 0 - B 0 0) * hdet
    have hdiff01 : A 0 1 - B 0 1 = ((A * B⁻¹) 0 0 - 1) * B 0 1 + (A * B⁻¹) 0 1 * B 1 1 := by
      rw [h00, h01]
      linear_combination -(A 0 1 - B 0 1) * hdet
    exact ⟨hdiff00 ▸ dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _),
      hdiff01 ▸ dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨h00 ▸ dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _),
      h01 ▸ dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)⟩

/-- If `-1 ∉ H` and `Δ ≤ H`, a right-coset transversal of `Δ` in `H` maps bijectively via
`i ↦ (γ i)⁻¹` onto `H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter`, matching the coset
convention of
`PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm_eq_of_forall_ofQuotient`. -/
theorem bijective_quotientWithCenter_of_rightCosets {Δ H : Subgroup SL(2, ℤ)}
    (hΔH : Δ ≤ H) (hneg : (-1 : SL(2, ℤ)) ∉ H) {ι : Type*} (γ : ι → SL(2, ℤ))
    (hγ : ∀ i, γ i ∈ H)
    (hinj : ∀ i j, γ i * (γ j)⁻¹ ∈ Δ → i = j)
    (hcov : ∀ g ∈ H, ∃ i, g * (γ i)⁻¹ ∈ Δ) :
    Function.Bijective fun i ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, (Subgroup.le_withCenter (Γ := H)) (H.inv_mem (hγ i))⟩ :
        H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter) := by
  let mkG (i : ι) : H.withCenter :=
    ⟨(γ i)⁻¹, (Subgroup.le_withCenter (Γ := H)) (H.inv_mem (hγ i))⟩
  constructor
  · intro i j hij
    change QuotientGroup.mk (mkG i) = QuotientGroup.mk (mkG j) at hij
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hij
    have hval : ((mkG i)⁻¹ * mkG j : H.withCenter).1 = γ i * (γ j)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      change ((γ i)⁻¹)⁻¹ * (γ j)⁻¹ = _
      rw [inv_inv]
    have hmem : γ i * (γ j)⁻¹ ∈ Δ.withCenter := hval ▸ hij
    rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hmem with ⟨δ, hδ, h | h⟩
    · exact hinj i j (h ▸ hδ)
    · exfalso
      have hH : γ i * (γ j)⁻¹ ∈ H := H.mul_mem (hγ i) (H.inv_mem (hγ j))
      have hprod : (γ i * (γ j)⁻¹)⁻¹ * δ ∈ H := H.mul_mem (H.inv_mem hH) (hΔH hδ)
      have hneg_eq : (γ i * (γ j)⁻¹)⁻¹ * δ = -1 := by
        have h' : -(γ i * (γ j)⁻¹) = δ := by rw [h, neg_neg]
        rw [← h', mul_neg, inv_mul_cancel]
      exact hneg (hneg_eq ▸ hprod)
  · intro q
    refine Quotient.inductionOn' q fun x ↦ ?_
    rcases Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp x.2 with ⟨h, hh, hx | hx⟩
    all_goals
      obtain ⟨i, hi⟩ := hcov h⁻¹ (H.inv_mem hh)
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      change ((mkG i)⁻¹ * x : H.withCenter).1 ∈ Δ.withCenter
      have hmul : γ i * h ∈ Δ := by simpa [_root_.mul_inv_rev] using Δ.inv_mem hi
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      change ((γ i)⁻¹)⁻¹ * x.1 ∈ Δ.withCenter
      rw [inv_inv, hx]
    · exact (Subgroup.le_withCenter (Γ := Δ)) hmul
    · rw [mul_neg]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨γ i * h, hmul, Or.inr rfl⟩

private lemma coe_mapGL_eq (g : SL(2, ℤ)) :
    ((mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(g 0 0 : ℝ), (g 0 1 : ℝ); (g 1 0 : ℝ), (g 1 1 : ℝ)] := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.map_apply]

theorem GammaMN_inf_GammaUpper0_map_le_conjAct_scaleGL (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M) :
    ((GammaMN M N ⊓ GammaUpper0 l).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL l) • ((GammaMN M N).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hγMN : γ ∈ GammaMN M N := hγ.1
  have hγU : γ ∈ GammaUpper0 l := hγ.2
  rw [mem_GammaUpper0_iff_dvd] at hγU
  obtain ⟨b, hb⟩ := hγU
  have hdet : γ 0 0 * γ 1 1 - b * ((l : ℤ) * γ 1 0) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    linear_combination hd + γ 1 0 * hb
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, b; (l : ℤ) * γ 1 0, γ 1 1], by
    simpa [Matrix.det_fin_two] using hdet⟩
  have hδMN : δ ∈ GammaMN M N := by
    rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow] at hγMN ⊢
    refine ⟨⟨hγMN.1.1, ?_⟩, dvd_mul_of_dvd_right hγMN.2.1 _, hγMN.2.2⟩
    have hMb : (M : ℤ) ∣ (l : ℤ) * b := hb ▸ hγMN.1.2
    have hcop : IsCoprime (M : ℤ) (l : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hlM.symm)
    exact hcop.dvd_of_dvd_mul_left hMb
  refine ⟨mapGL ℝ δ, Subgroup.mem_map_of_mem _ hδMN, ?_⟩
  change TauCeti.scaleGL l * mapGL ℝ δ * (TauCeti.scaleGL l)⁻¹ = mapGL ℝ γ
  rw [mul_inv_eq_iff_eq_mul]
  have hδM : ((mapGL ℝ δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(γ 0 0 : ℝ), (b : ℝ); (l : ℝ) * (γ 1 0 : ℝ), (γ 1 1 : ℝ)] := by
    rw [coe_mapGL_eq]
    simp [δ]
  ext i j
  rw [Units.val_mul, Units.val_mul, TauCeti.coe_scaleGL, hδM, coe_mapGL_eq]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb] <;> ring

theorem GammaMN_inf_GammaUpper0_map_sl2zToPSL2R_le_conjAct_scaleGL (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M) :
    (GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R ≤
      ConjAct.toConjAct (glPosToPSL2R ⟨TauCeti.scaleGL l, TauCeti.val_det_scaleGL_pos⟩) •
        ((GammaMN M N).map sl2zToPSL2R) := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hmem := GammaMN_inf_GammaUpper0_map_le_conjAct_scaleGL M N l hlM
    (Subgroup.mem_map_of_mem _ hγ)
  rcases hmem with ⟨_, ⟨δ, hδ, rfl⟩, hconj⟩
  refine ⟨sl2zToPSL2R δ, Subgroup.mem_map_of_mem _ hδ, ?_⟩
  let α : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL l, TauCeti.val_det_scaleGL_pos⟩
  change α * sl2zToPSL2R δ * α⁻¹ = sl2zToPSL2R γ
  apply MulAction.toPerm_injective (α := PSL(2, ℝ)) (β := ℍ)
  apply Equiv.ext
  intro τ
  have hconj' : (TauCeti.scaleGL l * mapGL ℝ δ * (TauCeti.scaleGL l)⁻¹ : GL (Fin 2) ℝ) =
      mapGL ℝ γ := hconj
  have hgl : (TauCeti.scaleGL l : GL (Fin 2) ℝ) • ((mapGL ℝ δ : GL (Fin 2) ℝ) •
      ((TauCeti.scaleGL l)⁻¹ • τ)) = (mapGL ℝ γ : GL (Fin 2) ℝ) • τ := by
    simpa [mul_smul] using congrArg (· • τ) hconj'
  simp only [MulAction.toPerm_apply, α, mul_smul, ← map_inv, UpperHalfPlane.glPosToPSL2R_smul,
    UpperHalfPlane.sl2zToPSL2R_smul]
  exact hgl

end

end PaperLib.CongruenceSubgroup

open PaperLib.CongruenceSubgroup

namespace PaperLib.NumberTheory.ModularForms

public noncomputable section

/-- Pullback of meromorphic functions from `X(M, N)` to the intermediate curve
`X(Γ(M, N) ∩ Γ⁰(l))`. -/
def gammaMNInfUpper0Comap (M N l : ℕ) :
    TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient :=
  Subgroup.compactifiedQuotientComap (Subgroup.map_mono inf_le_left)

theorem gammaMNInfUpper0Comap_apply_ofQuotient (M N l : ℕ)
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
    (τ : ℍ) :
    gammaMNInfUpper0Comap M N l F (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧) =
      F (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧) := by
  rw [gammaMNInfUpper0Comap, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient]
  rfl

/-- Pullback of meromorphic functions from `X(M, N)` to `X(Γ(M, N) ∩ Γ⁰(l))` along
conjugation by `diag(l, 1)⁻¹`, sending `F(τ)` to `F(τ / l)`. -/
def gammaMNInfUpper0ScaleComap (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M) :
    TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      TauCeti.RiemannSurface.MeromorphicFunction
        ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient :=
  let α : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL l, TauCeti.val_det_scaleGL_pos⟩
  have _inst : DiscreteTopology
      ↥(ConjAct.toConjAct α • ((GammaMN M N).map sl2zToPSL2R)) :=
    TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  (Subgroup.compactifiedQuotientComap
    (GammaMN_inf_GammaUpper0_map_sl2zToPSL2R_le_conjAct_scaleGL M N l hlM)).comp
    (Subgroup.compactifiedQuotientConjComap
      (g := α⁻¹)
      (Γ := ConjAct.toConjAct α • ((GammaMN M N).map sl2zToPSL2R))
      (Γ' := (GammaMN M N).map sl2zToPSL2R)
      (by rw [map_inv, inv_smul_smul]))

theorem gammaMNInfUpper0ScaleComap_apply_ofQuotient (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M)
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
    (τ : ℍ) :
    gammaMNInfUpper0ScaleComap M N l hlM F (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧) =
      F (Subgroup.CompactifiedQuotient.ofQuotient ⟦(TauCeti.scaleGL l)⁻¹ • τ⟧) := by
  let α : PSL(2, ℝ) := glPosToPSL2R ⟨TauCeti.scaleGL l, TauCeti.val_det_scaleGL_pos⟩
  have _inst : DiscreteTopology
      ↥(ConjAct.toConjAct α • ((GammaMN M N).map sl2zToPSL2R)) :=
    TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  rw [gammaMNInfUpper0ScaleComap, AlgHom.comp_apply, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient]
  change (Subgroup.compactifiedQuotientConjComap _ F)
      (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧) = _
  rw [Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk]
  have hsmul : α⁻¹ • τ = (TauCeti.scaleGL l)⁻¹ • τ := by
    rw [show α⁻¹ = glPosToPSL2R ⟨TauCeti.scaleGL l, TauCeti.val_det_scaleGL_pos⟩⁻¹ from
      (map_inv glPosToPSL2R _).symm, UpperHalfPlane.glPosToPSL2R_smul]
    rfl
  rw [hsmul]

theorem gammaMN_mul_le_inf_GammaUpper0 (M N l : ℕ) :
    (GammaMN (l * M) N).map sl2zToPSL2R ≤
      (GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R :=
  Subgroup.map_mono
    (le_inf (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N))
      ((GammaMN_le_GammaUpper1 (l * M) N).trans
        ((GammaUpper1_le_GammaUpper1_of_dvd (dvd_mul_right l M)).trans
          (GammaUpper1_le_GammaUpper0 l))))

theorem gammaMNComap_infUpper0_comp_scale (M N l : ℕ) [NeZero l]
    (hlM : Nat.Coprime l M) :
    (Subgroup.compactifiedQuotientComap
      (Δ := (GammaMN (l * M) N).map sl2zToPSL2R)
      (Γ := (GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R)
      (gammaMN_mul_le_inf_GammaUpper0 M N l)).comp
      (gammaMNInfUpper0ScaleComap M N l hlM) =
      gammaMNInvScaleComap (M := M) (N := N) (d := l) (M' := l * M) (dvd_refl _) := by
  apply AlgHom.ext
  intro F
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [AlgHom.comp_apply, Subgroup.compactifiedQuotientComap_apply,
    Subgroup.compactifiedQuotientMap_ofQuotient]
  change (gammaMNInfUpper0ScaleComap M N l hlM F)
      (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧) =
    (gammaMNInvScaleComap (M := M) (N := N) (d := l) (M' := l * M) (dvd_refl _) F)
      (Subgroup.CompactifiedQuotient.ofQuotient ⟦τ⟧)
  rw [gammaMNInfUpper0ScaleComap_apply_ofQuotient, gammaMNInvScaleComap_apply_ofQuotient]

theorem smoothedSiegelFunction_neg {c : ℤ} (hc6 : IsCoprime c 6) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    smoothedSiegelFunction c (-r) (τ : ℂ) = smoothedSiegelFunction c r (τ : ℂ) := by
  have h1 := smoothedSiegelFunction_smul hc6 r hcr (-1 : SL(2, ℤ)) τ
  have hneg : ((-1 : SL(2, ℤ)) • τ : ℍ) = τ := by
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, sl2zToPSL2R_neg, UpperHalfPlane.sl2zToPSL2R_smul,
      one_smul]
  rw [hneg] at h1
  have hr : r ᵥ* ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = -r := by
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hr] at h1
  exact h1.symm

theorem gammaMNUnitLeft_neg (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀) (hca : ¬ (M : ℤ) ∣ c * a₀) :
    gammaMNUnitLeft M N hc6 (-a₀) (by simpa using ha) (by simpa [mul_neg] using hca) =
      gammaMNUnitLeft M N hc6 a₀ ha hca := by
  ext1
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [coe_gammaMNUnitLeft, coe_gammaMNUnitLeft]
  have hr : ![((-a₀ : ℤ) : ℝ) / M, 0] = -![(a₀ : ℝ) / M, 0] := by
    ext i
    fin_cases i <;> simp [neg_div]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcr : ∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    have h0 := congrFun hs 0
    have h0' : ((c * a₀ : ℤ) : ℝ) / M = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h0
    exact hca ⟨s 0, by
      exact_mod_cast (by simpa [div_eq_iff hM] using h0' :
        ((c * a₀ : ℤ) : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)⟩
  rw [hr, smoothedSiegelFunction_neg hc6 _ hcr]

theorem gammaMNUnitRight_neg (M N : ℕ) [NeZero M] [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6)
    (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) :
    gammaMNUnitRight M N hc6 (-a₁) (by simpa using ha) (by simpa [mul_neg] using hca) =
      gammaMNUnitRight M N hc6 a₁ ha hca := by
  ext1
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  rw [coe_gammaMNUnitRight, coe_gammaMNUnitRight]
  have hr : ![0, ((-a₁ : ℤ) : ℝ) / N] = -![0, (a₁ : ℝ) / N] := by
    ext i
    fin_cases i <;> simp [neg_div]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcr : ∀ s : Fin 2 → ℤ, c • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦ by
    have h1 := congrFun hs 1
    have h1' : ((c * a₁ : ℤ) : ℝ) / N = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h1
    exact hca ⟨s 1, by
      exact_mod_cast (by simpa [div_eq_iff hN] using h1' :
        ((c * a₁ : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)⟩
  rw [hr, smoothedSiegelFunction_neg hc6 _ hcr]

theorem katoSiegelCup_neg_left (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    katoSiegelCup M N hc6 hd6 (-a₀) a₁ (by simpa using ha₀) (by simpa [mul_neg] using hca₀)
        ha₁ hca₁ =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁ := by
  rw [katoSiegelCup_def, katoSiegelCup_def, gammaMNUnitLeft_neg]

theorem katoSiegelCup_neg_right (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    katoSiegelCup M N hc6 hd6 a₀ (-a₁) ha₀ hca₀
        (by simpa using ha₁) (by simpa [mul_neg] using hca₁) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁ := by
  rw [katoSiegelCup_def, katoSiegelCup_def, gammaMNUnitRight_neg]

end

end PaperLib.NumberTheory.ModularForms
