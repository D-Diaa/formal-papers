/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.AblowitzLadik.TauExistence

import PaperLib.Dynamics.Hamiltonian.AblowitzLadik.MiwaSubst
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Multi-Variable Hirota Tau-Function Existence for the Ablowitz--Ladik Hierarchy

Global multi-variable Hirota tau-function existence (`AblowitzLadik.IsHirotaSolution`) over any
commutative difference `ℚ`-algebra `(R, Λ)` with additive antidifference `J : R →+ R`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Combining the iterated Miwa
Bäcklund lifts (`PaperLib.AblowitzLadik.iterTriple`) with bi-symmetric power-sum reconstruction
(`AblowitzLadik.liftBiSymmetricFamily`) yields global existence for unit parameter `c = 1`, general
`Λ`-invariant units `c`, and nonzero rationals `c = q`, together with concrete realizations on
integer lattices, torsion-free group translations, and complex translations.

## Main definitions

* `PaperLib.AblowitzLadik.iterTriple`: iterated Miwa Bäcklund tau-triple
  `(T_{m,n}, S_{m,n}, U_{m,n})` in `Fin m ⊕ Fin n` variables.

## Main results

* `PaperLib.AblowitzLadik.iterTriple_zero_zero`, `PaperLib.AblowitzLadik.isUnit_iterTriple_fst`,
  `PaperLib.AblowitzLadik.iterTriple_hirota_rel`, `PaperLib.AblowitzLadik.iterTriple_symmL`,
  `PaperLib.AblowitzLadik.iterTriple_symmR`: base value, unit and bilinear invariants, and separate
  `S_m × S_n` permutation invariance of `iterTriple`.
* `PaperLib.AblowitzLadik.exists_isHirotaSolution_one`,
  `PaperLib.AblowitzLadik.exists_isHirotaSolution`,
  `PaperLib.AblowitzLadik.exists_isHirotaSolution_rat`: global multi-variable Hirota tau-function
  existence for `c = 1`, general `Λ`-invariant unit `c`, and nonzero rational `c = q`.
* `PaperLib.AblowitzLadik.exists_isHirotaSolution_shiftInt`,
  `PaperLib.AblowitzLadik.exists_isHirotaSolution_addShift`,
  `PaperLib.AblowitzLadik.exists_isHirotaSolution_shiftComplex`: concrete Hirota existence on
  integer-lattice functions `ℤ → S`, torsion-free translation groups `G → S`, and complex
  translations `ℂ → ℂ`.

## References

* M. J. Ablowitz and J. F. Ladik, *Nonlinear differential–difference equations and Fourier
  analysis*, J. Math. Phys. **17** (1976), 1011–1018, `doi:10.1063/1.523009`.
* T. Miwa, *On Hirota's difference equations*, Proc. Japan Acad. Ser. A Math. Sci. **58** (1982),
  9–12, `doi:10.3792/pjaa.58.9`.
* V. E. Vekslerchik, *Functional representation of the Ablowitz-Ladik hierarchy*, J. Phys. A **31**
  (1998), 1087–1099, `doi:10.1088/0305-4470/31/3/018`.
* M. J. Ablowitz, B. Prinari, and A. D. Trubatch, *Discrete and Continuous Nonlinear Schrödinger
  Systems*, Cambridge University Press, 2003, `doi:10.1017/cbo9780511546709`.
* R. Hirota, *The Direct Method in Soliton Theory*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511543043`.

## Tags

Ablowitz--Ladik hierarchy, Hirota bilinear equations, tau-function, Miwa coordinates, Bäcklund
transformation
-/

public section

noncomputable section

open AblowitzLadik

namespace PaperLib.AblowitzLadik

/-! ### 1. Iterated Miwa Bäcklund Lifts and Global Hirota Existence -/

section GlobalExistence

private lemma coeff_rename_equiv_mvps {σ τ S : Type*} [CommSemiring S] (e : σ ≃ τ)
    (p : MvPowerSeries σ S) (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename e p) =
      MvPowerSeries.coeff (d.equivMapDomain e.symm) p := by
  have h := MvPowerSeries.coeff_equivMapDomain_rename e p (d.equivMapDomain e.symm)
  rwa [show (d.equivMapDomain e.symm).equivMapDomain e = d by ext x; simp] at h

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private def iterPos (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    (m : ℕ) → MvPowerSeries (Fin m ⊕ Fin 0) R × MvPowerSeries (Fin m ⊕ Fin 0) R ×
      MvPowerSeries (Fin m ⊕ Fin 0) R
  | 0 => (MvPowerSeries.C τ₀, MvPowerSeries.C σ₀, MvPowerSeries.C ρ₀)
  | m + 1 =>
    let p := iterPos Λ J τ₀ σ₀ ρ₀ m
    (liftPosEquiv R m 0 (miwaPosTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
     liftPosEquiv R m 0 (miwaPosSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
     liftPosEquiv R m 0 (miwaPosRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2))

/-- Iterated Miwa Bäcklund tau-triple `(T_{m,n}, S_{m,n}, U_{m,n})` in `Fin m ⊕ Fin n` variables. -/
def iterTriple (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) (m : ℕ) :
    (n : ℕ) → MvPowerSeries (Fin m ⊕ Fin n) R × MvPowerSeries (Fin m ⊕ Fin n) R ×
      MvPowerSeries (Fin m ⊕ Fin n) R
  | 0 => iterPos Λ J τ₀ σ₀ ρ₀ m
  | n + 1 =>
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    (liftNegEquiv R m n (miwaNegTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
     liftNegEquiv R m n (miwaNegSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
     liftNegEquiv R m n (miwaNegRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2))

/-- Base value of `PaperLib.AblowitzLadik.iterTriple` at `(m, n) = (0, 0)`. -/
@[simp] theorem iterTriple_zero_zero (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) :
    iterTriple Λ J τ₀ σ₀ ρ₀ 0 0 =
      (MvPowerSeries.C τ₀, MvPowerSeries.C σ₀, MvPowerSeries.C ρ₀) := by
  simp only [iterTriple, iterPos]

private def finPermExtend {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i ↦ (π.symm i).castSucc)
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

private def swapLast (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))

private lemma perm_fin_ind {k : ℕ} (H : Subgroup (Equiv.Perm (Fin (k + 2))))
    (hext : ∀ π : Equiv.Perm (Fin (k + 1)), finPermExtend π ∈ H)
    (hswap : swapLast k ∈ H) (σ : Equiv.Perm (Fin (k + 2))) : σ ∈ H := by
  have hfix : ∀ τ : Equiv.Perm (Fin (k + 2)), τ (Fin.last (k + 1)) = Fin.last (k + 1) → τ ∈ H := by
    intro τ hτ
    have hlt : ∀ (ρ : Equiv.Perm (Fin (k + 2))), ρ (Fin.last (k + 1)) = Fin.last (k + 1) →
        ∀ j : Fin (k + 1), (ρ j.castSucc).val < k + 1 := fun ρ hρ j ↦
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ρ j.castSucc).isLt) fun heq ↦
        Fin.castSucc_ne_last j (ρ.injective ((Fin.ext heq).trans hρ.symm))
    let π : Equiv.Perm (Fin (k + 1)) :=
      ⟨fun j ↦ ⟨(τ j.castSucc).val, hlt τ hτ j⟩,
       fun j ↦ ⟨(τ.symm j.castSucc).val, hlt τ.symm (τ.symm_apply_eq.mpr hτ.symm) j⟩,
       fun _ ↦ Fin.ext (by simp), fun _ ↦ Fin.ext (by simp)⟩
    rw [show τ = finPermExtend π by
      ext i
      refine Fin.lastCases (by simp [finPermExtend, hτ]) (fun _ ↦ by simp [finPermExtend, π]) i]
    exact hext π
  refine Fin.lastCases (motive := fun x ↦ σ (Fin.last (k + 1)) = x → σ ∈ H)
    (hfix σ) (fun j hj ↦ ?_) (σ (Fin.last (k + 1))) rfl
  let π₁ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j (Fin.last k)
  let τ : Equiv.Perm (Fin (k + 2)) := swapLast k * finPermExtend π₁ * σ
  have hmem : τ ∈ H := hfix τ (by simp [τ, Equiv.Perm.mul_apply, hj, finPermExtend, π₁, swapLast])
  rw [show σ = (finPermExtend π₁)⁻¹ * (swapLast k)⁻¹ * τ by simp [τ, mul_assoc]]
  exact H.mul_mem (H.mul_mem (H.inv_mem (hext π₁)) (H.inv_mem hswap)) hmem

private lemma coeff_coeff_of_psEquiv01_eq_psEquiv10 {S : Type*} [CommRing S]
    {F G : PowerSeries (PowerSeries S)} (h : psEquiv01 S F = psEquiv10 S G) (j k : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff k F) = PowerSeries.coeff k (PowerSeries.coeff j G) := by
  have h01 : ∀ (H : PowerSeries (PowerSeries S)) (d : Fin 2 →₀ ℕ),
      MvPowerSeries.coeff d (psEquiv01 S H) = PowerSeries.coeff (d 0) (PowerSeries.coeff (d 1) H) :=
    fun H d ↦ by
      change MvPowerSeries.coeff d (MvPowerSeries.rename finTwoEquivUnitSum.symm
        ((MvPowerSeries.sumAlgEquiv S Unit Unit).symm H)) = _
      rw [coeff_rename_equiv_mvps, Equiv.symm_symm,
        show d.equivMapDomain finTwoEquivUnitSum =
          (Finsupp.single () (d 1)).sumElim (Finsupp.single () (d 0)) by
          ext x; rcases x with ⟨⟩ | ⟨⟩ <;>
            simp only [Finsupp.equivMapDomain_apply, Finsupp.sumElim_apply, Sum.elim_inl,
              Sum.elim_inr, Finsupp.single_eq_same] <;> rfl,
        MvPowerSeries.coeff_sumAlgEquiv_symm]; rfl
  have hEq := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 k)) h
  rw [← rename_swap_psEquiv01, coeff_rename_equiv_mvps, h01, h01] at hEq; simpa using hEq

end GlobalExistence

section LiftHelpers

variable {R : Type*} [CommRing R]

private lemma liftPosEquiv_psShift (Λ : R ≃+* R) (m n : ℕ)
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftPosEquiv R m n (psShift (mvShift _ Λ) F) = mvShift _ Λ (liftPosEquiv R m n F) := by
  ext d; simp [coeff_liftPosEquiv, MvPowerSeries.coeff_map, PowerSeries.coeff_map]

private lemma liftNegEquiv_psShift (Λ : R ≃+* R) (m n : ℕ)
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftNegEquiv R m n (psShift (mvShift _ Λ) F) = mvShift _ Λ (liftNegEquiv R m n F) := by
  ext d; simp [coeff_liftNegEquiv, MvPowerSeries.coeff_map, PowerSeries.coeff_map]

private lemma liftPosEquiv_psAntidiff (J : R →+ R) (m n : ℕ)
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftPosEquiv R m n (psAntidiff (mvAntidiff J) F) = mvAntidiff J (liftPosEquiv R m n F) := by
  ext d; simp [coeff_liftPosEquiv, coeff_mvAntidiff, coeff_psAntidiff]

private lemma liftNegEquiv_psAntidiff (J : R →+ R) (m n : ℕ)
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftNegEquiv R m n (psAntidiff (mvAntidiff J) F) = mvAntidiff J (liftNegEquiv R m n F) := by
  ext d; simp [coeff_liftNegEquiv, coeff_mvAntidiff, coeff_psAntidiff]

private lemma rename_mvShift {α : Type*} (e : Equiv.Perm α) (Λ : R ≃+* R)
    (x : MvPowerSeries α R) :
    MvPowerSeries.rename e (mvShift _ Λ x) = mvShift _ Λ (MvPowerSeries.rename e x) := by
  ext d; simp [coeff_rename_equiv_mvps, MvPowerSeries.coeff_map]

private lemma rename_mvAntidiff {α : Type*} (e : Equiv.Perm α) (J : R →+ R)
    (x : MvPowerSeries α R) :
    MvPowerSeries.rename e (mvAntidiff J x) = mvAntidiff J (MvPowerSeries.rename e x) := by
  ext d; simp [coeff_rename_equiv_mvps, coeff_mvAntidiff]

private lemma liftPosEquiv_map_rename {m n : ℕ} (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftPosEquiv R m n (PowerSeries.map (MvPowerSeries.rename (Equiv.sumCongr π σ)).toRingHom F) =
      MvPowerSeries.rename (Equiv.sumCongr (finPermExtend π) σ) (liftPosEquiv R m n F) := by
  ext d; rw [coeff_liftPosEquiv, coeff_rename_equiv_mvps, coeff_liftPosEquiv, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_rename_equiv_mvps,
    show (d.equivMapDomain (Equiv.sumCongr (finPermExtend π) σ).symm) (Sum.inl (Fin.last m)) =
      d (Sum.inl (Fin.last m)) by simp [finPermExtend]]
  apply congrArg (MvPowerSeries.coeff · _); ext x; rcases x with i | j <;> simp [finPermExtend]

private lemma liftNegEquiv_map_rename {m n : ℕ} (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    liftNegEquiv R m n (PowerSeries.map (MvPowerSeries.rename (Equiv.sumCongr π σ)).toRingHom F) =
      MvPowerSeries.rename (Equiv.sumCongr π (finPermExtend σ)) (liftNegEquiv R m n F) := by
  ext d; rw [coeff_liftNegEquiv, coeff_rename_equiv_mvps, coeff_liftNegEquiv, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_rename_equiv_mvps,
    show (d.equivMapDomain (Equiv.sumCongr π (finPermExtend σ)).symm) (Sum.inr (Fin.last n)) =
      d (Sum.inr (Fin.last n)) by simp [finPermExtend]]
  apply congrArg (MvPowerSeries.coeff · _); ext x; rcases x with i | j <;> simp [finPermExtend]

private lemma liftPos_liftPos_swap {m n : ℕ}
    {F : PowerSeries (PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R))}
    (h : psEquiv01 _ F = psEquiv10 _ F) :
    MvPowerSeries.rename (Equiv.sumCongr (swapLast m) (Equiv.refl _))
        (liftPosEquiv R (m + 1) n (PowerSeries.map (liftPosEquiv R m n).toRingHom F)) =
      liftPosEquiv R (m + 1) n (PowerSeries.map (liftPosEquiv R m n).toRingHom F) := by
  ext d; simp only [coeff_rename_equiv_mvps, coeff_liftPosEquiv, PowerSeries.coeff_map]
  change MvPowerSeries.coeff _ (liftPosEquiv R m n _) = MvPowerSeries.coeff _ (liftPosEquiv R m n _)
  simp only [coeff_liftPosEquiv, Finsupp.comapDomain_apply, Finsupp.equivMapDomain_apply,
    Sum.map_inl, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, swapLast,
    Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rw [coeff_coeff_of_psEquiv01_eq_psEquiv10 h]
  apply congrArg (MvPowerSeries.coeff · _); ext x; rcases x with i | j
  · simp only [Finsupp.comapDomain_apply, Finsupp.equivMapDomain_apply, Sum.map_inl,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.castSucc_ne_last])
      (by simp [Fin.castSucc_ne_last])]
  · simp [Equiv.swap_apply_of_ne_of_ne]

private lemma liftNeg_liftNeg_swap {m n : ℕ}
    {F : PowerSeries (PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R))}
    (h : psEquiv01 _ F = psEquiv10 _ F) :
    MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) (swapLast n))
        (liftNegEquiv R m (n + 1) (PowerSeries.map (liftNegEquiv R m n).toRingHom F)) =
      liftNegEquiv R m (n + 1) (PowerSeries.map (liftNegEquiv R m n).toRingHom F) := by
  ext d; simp only [coeff_rename_equiv_mvps, coeff_liftNegEquiv, PowerSeries.coeff_map]
  change MvPowerSeries.coeff _ (liftNegEquiv R m n _) = MvPowerSeries.coeff _ (liftNegEquiv R m n _)
  simp only [coeff_liftNegEquiv, Finsupp.comapDomain_apply, Finsupp.equivMapDomain_apply,
    Sum.map_inr, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, swapLast,
    Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rw [coeff_coeff_of_psEquiv01_eq_psEquiv10 h]
  apply congrArg (MvPowerSeries.coeff · _); ext x; rcases x with i | j
  · simp [Equiv.swap_apply_of_ne_of_ne]
  · simp only [Finsupp.comapDomain_apply, Finsupp.equivMapDomain_apply, Sum.map_inr,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.castSucc_ne_last])
      (by simp [Fin.castSucc_ne_last])]

private lemma liftNeg_liftPos_comm {m n : ℕ}
    {F G : PowerSeries (PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R))}
    (h : psEquiv01 _ F = psEquiv10 _ G) :
    liftNegEquiv R (m + 1) n (PowerSeries.map (liftPosEquiv R m n).toRingHom F) =
      liftPosEquiv R m (n + 1) (PowerSeries.map (liftNegEquiv R m n).toRingHom G) := by
  ext d; simp only [coeff_liftNegEquiv, coeff_liftPosEquiv, PowerSeries.coeff_map]
  change MvPowerSeries.coeff _ (liftPosEquiv R m n _) = MvPowerSeries.coeff _ (liftNegEquiv R m n _)
  simp only [coeff_liftPosEquiv, coeff_liftNegEquiv, Finsupp.comapDomain_apply, Sum.map_inl,
    Sum.map_inr, id_eq, coeff_coeff_of_psEquiv01_eq_psEquiv10 h]
  apply congrArg (MvPowerSeries.coeff · _); ext x; cases x <;> simp

private lemma coeff_mapDomain_liftPosEquiv {m n : ℕ}
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    MvPowerSeries.coeff (d.mapDomain (Sum.map Fin.castSucc id)) (liftPosEquiv R m n F) =
      MvPowerSeries.coeff d (PowerSeries.constantCoeff F) := by
  rw [coeff_liftPosEquiv, Finsupp.mapDomain_of_notMem_range d _
    (by rintro ⟨a | b, ha⟩ <;> simp [Fin.castSucc_ne_last] at ha),
    PowerSeries.coeff_zero_eq_constantCoeff]
  apply congrArg (MvPowerSeries.coeff · _); ext x
  simp [Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.mpr ⟨Fin.castSucc_injective m, Function.injective_id⟩)]

private lemma coeff_mapDomain_liftNegEquiv {m n : ℕ}
    (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    MvPowerSeries.coeff (d.mapDomain (Sum.map id Fin.castSucc)) (liftNegEquiv R m n F) =
      MvPowerSeries.coeff d (PowerSeries.constantCoeff F) := by
  rw [coeff_liftNegEquiv, Finsupp.mapDomain_of_notMem_range d _
    (by rintro ⟨a | b, ha⟩ <;> simp [Fin.castSucc_ne_last] at ha),
    PowerSeries.coeff_zero_eq_constantCoeff]
  apply congrArg (MvPowerSeries.coeff · _); ext x
  simp [Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective n⟩)]

private def renameSubgroup {α β : Type*} (e : Equiv.Perm α →* Equiv.Perm β)
    (p : MvPowerSeries β R × MvPowerSeries β R × MvPowerSeries β R) : Subgroup (Equiv.Perm α) where
  carrier := {σ | MvPowerSeries.rename (e σ) p.1 = p.1 ∧ MvPowerSeries.rename (e σ) p.2.1 = p.2.1 ∧
    MvPowerSeries.rename (e σ) p.2.2 = p.2.2}
  one_mem' := by
    have h1 : ∀ f : MvPowerSeries β R, MvPowerSeries.rename (e 1) f = f := fun f ↦ by
      ext d; rw [map_one, coeff_rename_equiv_mvps]
      apply congrArg (MvPowerSeries.coeff · _); ext; simp
    exact ⟨h1 _, h1 _, h1 _⟩
  mul_mem' := fun {a b} ha hb ↦ by
    have hm : ∀ f : MvPowerSeries β R, MvPowerSeries.rename (e (a * b)) f =
        MvPowerSeries.rename (e a) (MvPowerSeries.rename (e b) f) := fun f ↦ by
      ext d; rw [map_mul, coeff_rename_equiv_mvps, coeff_rename_equiv_mvps, coeff_rename_equiv_mvps]
      apply congrArg (MvPowerSeries.coeff · _); ext; simp
    exact ⟨by rw [hm, hb.1, ha.1], by rw [hm, hb.2.1, ha.2.1], by rw [hm, hb.2.2, ha.2.2]⟩
  inv_mem' := fun {a} ha ↦ by
    have hi : ∀ f : MvPowerSeries β R, MvPowerSeries.rename (e a) f = f →
        MvPowerSeries.rename (e a⁻¹) f = f := fun f hf ↦ by
      conv_lhs => rw [← hf]
      ext d; rw [map_inv, coeff_rename_equiv_mvps, coeff_rename_equiv_mvps]
      apply congrArg (MvPowerSeries.coeff · _); ext; simp
    exact ⟨hi _ ha.1, hi _ ha.2.1, hi _ ha.2.2⟩

private lemma toRingHom_liftPos (m n : ℕ) (x : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    (liftPosEquiv R m n).toRingEquiv.toRingHom x = liftPosEquiv R m n x := rfl

private lemma toRingHom_liftNeg (m n : ℕ) (x : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R)) :
    (liftNegEquiv R m n).toRingEquiv.toRingHom x = liftNegEquiv R m n x := rfl

private lemma toRingHom_rename {α β : Type*} (e : α ≃ β) (x : MvPowerSeries α R) :
    (MvPowerSeries.rename (R := R) e).toRingHom x = MvPowerSeries.rename e x := rfl

end LiftHelpers

section GlobalExistenceMain

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma map_miwaPos {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    {Λ₁ : A ≃+* A} {Λ₂ : B ≃+* B} {J₁ : A →+ A} {J₂ : B →+ B} (φ : A →+* B)
    (hΛ : ∀ x, φ (Λ₁ x) = Λ₂ (φ x)) (hJ : ∀ x, φ (J₁ x) = J₂ (φ x))
    {τ₀ σ₀ ρ₀ : A} (hτ : IsUnit τ₀) (hrel : Λ₁ τ₀ * Λ₁.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    PowerSeries.map φ (miwaPosTau Λ₁ J₁ τ₀ σ₀ ρ₀) = miwaPosTau Λ₂ J₂ (φ τ₀) (φ σ₀) (φ ρ₀) ∧
    PowerSeries.map φ (miwaPosSigma Λ₁ J₁ τ₀ σ₀ ρ₀) = miwaPosSigma Λ₂ J₂ (φ τ₀) (φ σ₀) (φ ρ₀) ∧
    PowerSeries.map φ (miwaPosRho Λ₁ J₁ τ₀ σ₀ ρ₀) = miwaPosRho Λ₂ J₂ (φ τ₀) (φ σ₀) (φ ρ₀) :=
  ⟨map_miwaPosTau φ hΛ hJ hτ hrel, map_miwaPosSigma φ hΛ hJ hτ hrel,
    map_miwaPosRho φ hΛ hJ hτ hrel⟩

private lemma iterTriple_valid {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    IsUnit p.1 ∧ mvShift _ Λ p.1 * (mvShift _ Λ).symm p.1 = p.1 ^ 2 - p.2.1 * p.2.2 := by
  induction n with
  | zero =>
    induction m with
    | zero =>
      refine ⟨hτ.map MvPowerSeries.C, ?_⟩
      simp only [iterTriple, iterPos, mvShift_symm, mvShift_apply, MvPowerSeries.map_C,
        ← map_mul, ← map_pow, ← map_sub]
      exact congrArg MvPowerSeries.C hrel
    | succ m ih =>
      obtain ⟨hu, hr⟩ := ih
      exact ⟨(isUnit_miwaPosTau _ _ hu hr).map (liftPosEquiv R m 0), by
        simpa only [iterTriple, iterPos, map_mul, map_sub, map_pow, liftPosEquiv_psShift,
          mvShift_symm] using congrArg (liftPosEquiv R m 0)
            (miwaPosTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2⟩
  | succ n ih =>
    obtain ⟨hu, hr⟩ := ih
    exact ⟨(isUnit_miwaNegTau _ _ hu hr).map (liftNegEquiv R m n), by
      simpa only [iterTriple, map_mul, map_sub, map_pow, liftNegEquiv_psShift, mvShift_symm] using
        congrArg (liftNegEquiv R m n)
          (miwaNegTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2⟩

/-- The first component `T_{m,n}` of `PaperLib.AblowitzLadik.iterTriple` is a unit whenever
`τ₀` is a unit and satisfies `Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀`. -/
theorem isUnit_iterTriple_fst {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    IsUnit (iterTriple Λ J τ₀ σ₀ ρ₀ m n).1 :=
  (iterTriple_valid hJ hτ hrel m n).1

/-- The iterated Miwa Bäcklund triple `(T_{m,n}, S_{m,n}, U_{m,n})` satisfies the discrete
bilinear relation `Λ T_{m,n} * Λ⁻¹ T_{m,n} = T_{m,n} ^ 2 - S_{m,n} * U_{m,n}`. -/
theorem iterTriple_hirota_rel {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    mvShift _ Λ p.1 * (mvShift _ Λ).symm p.1 = p.1 ^ 2 - p.2.1 * p.2.2 :=
  (iterTriple_valid hJ hτ hrel m n).2

private lemma iterTriple_stepPos {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    iterTriple Λ J τ₀ σ₀ ρ₀ (m + 1) n =
      (liftPosEquiv R m n (miwaPosTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
       liftPosEquiv R m n (miwaPosSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
       liftPosEquiv R m n (miwaPosRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
    have hcoc := miwaPos_miwaNeg_tau_cocycle (isDifferenceAntidiff_mvAntidiff hJ) hu hr
    have hmapN := map_miwaNeg (liftPosEquiv R m n).toRingHom (liftPosEquiv_psShift Λ m n)
      (liftPosEquiv_psAntidiff J m n) (isUnit_miwaPosTau _ _ hu hr) (by simpa only [psShift_symm]
        using (miwaPosTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2)
    have hmapP := map_miwaPos (liftNegEquiv R m n).toRingHom (liftNegEquiv_psShift Λ m n)
      (liftNegEquiv_psAntidiff J m n) (isUnit_miwaNegTau _ _ hu hr) (by simpa only [psShift_symm]
        using (miwaNegTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2)
    simp only [toRingHom_liftPos, toRingHom_liftNeg] at hmapN hmapP
    dsimp only [iterTriple] at ih ⊢; rw [ih]; dsimp only
    exact Prod.ext (by rw [← hmapN.1, ← hmapP.1]; exact liftNeg_liftPos_comm hcoc.1)
      (Prod.ext (by rw [← hmapN.2.1, ← hmapP.2.1]; exact liftNeg_liftPos_comm hcoc.2.1)
        (by rw [← hmapN.2.2, ← hmapP.2.2]; exact liftNeg_liftPos_comm hcoc.2.2))

private lemma iterTriple_stepNeg (Λ : R ≃+* R) (J : R →+ R) (τ₀ σ₀ ρ₀ : R) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    iterTriple Λ J τ₀ σ₀ ρ₀ m (n + 1) =
      (liftNegEquiv R m n (miwaNegTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
       liftNegEquiv R m n (miwaNegSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2),
       liftNegEquiv R m n (miwaNegRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2)) := rfl

/-- Invariance of `PaperLib.AblowitzLadik.iterTriple` under permutations `π : Equiv.Perm (Fin m)`
of the positive Miwa variables. -/
theorem iterTriple_symmL {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀)
    (m n : ℕ) (π : Equiv.Perm (Fin m)) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    MvPowerSeries.rename (Equiv.sumCongr π (Equiv.refl _)) p.1 = p.1 ∧
    MvPowerSeries.rename (Equiv.sumCongr π (Equiv.refl _)) p.2.1 = p.2.1 ∧
    MvPowerSeries.rename (Equiv.sumCongr π (Equiv.refl _)) p.2.2 = p.2.2 := by
  let eL (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin k ⊕ Fin n) :=
    ⟨⟨fun σ ↦ Equiv.sumCongr σ (Equiv.refl _), by ext x; cases x <;> rfl⟩,
     fun _ _ ↦ by ext x; cases x <;> rfl⟩
  induction m with
  | zero => rw [Subsingleton.elim π 1]; exact (renameSubgroup (eL 0) _).one_mem
  | succ m ih =>
    cases m with
    | zero =>
      rw [show π = 1 from Equiv.ext fun i ↦ Subsingleton.elim (α := Fin 1) (π i) i]
      exact (renameSubgroup (eL 1) _).one_mem
    | succ m =>
      refine perm_fin_ind (renameSubgroup (eL (m + 2)) (iterTriple Λ J τ₀ σ₀ ρ₀ (m + 2) n))
        (fun σ ↦ ?_) ?_ π
      · obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel (m + 1) n
        have hstep := iterTriple_stepPos hJ hτ hrel (m + 1) n; have hσ := ih σ
        let e := Equiv.sumCongr σ (Equiv.refl (Fin n))
        have hm := map_miwaPos (MvPowerSeries.rename (R := R) e).toRingHom
          (rename_mvShift e Λ) (rename_mvAntidiff e J) hu hr
        simp only [toRingHom_rename] at hm
        refine ⟨?_, ?_, ?_⟩ <;>
          · change MvPowerSeries.rename (Equiv.sumCongr (finPermExtend σ) (Equiv.refl _)) _ = _
            rw [hstep]; dsimp only; rw [← liftPosEquiv_map_rename σ (Equiv.refl _)]
            first | rw [hm.1, hσ.1, hσ.2.1, hσ.2.2] | rw [hm.2.1, hσ.1, hσ.2.1, hσ.2.2]
                  | rw [hm.2.2, hσ.1, hσ.2.1, hσ.2.2]
      · obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
        have hcoc := miwaPos_tau_cocycle (isDifferenceAntidiff_mvAntidiff hJ) hu hr
        have h1 := iterTriple_stepPos hJ hτ hrel m n
        have h2 := iterTriple_stepPos hJ hτ hrel (m + 1) n
        have hm := map_miwaPos (liftPosEquiv R m n).toRingHom (liftPosEquiv_psShift Λ m n)
          (liftPosEquiv_psAntidiff J m n) (isUnit_miwaPosTau _ _ hu hr)
          (by simpa only [psShift_symm] using
            (miwaPosTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2)
        simp only [toRingHom_liftPos] at hm
        refine ⟨?_, ?_, ?_⟩ <;>
          · change MvPowerSeries.rename (Equiv.sumCongr (swapLast m) (Equiv.refl _)) _ = _
            rw [h2, h1]; dsimp only
            first | (rw [← hm.1]; exact liftPos_liftPos_swap hcoc.1)
                  | (rw [← hm.2.1]; exact liftPos_liftPos_swap hcoc.2.1)
                  | (rw [← hm.2.2]; exact liftPos_liftPos_swap hcoc.2.2)

/-- Invariance of `PaperLib.AblowitzLadik.iterTriple` under permutations `σ : Equiv.Perm (Fin n)`
of the negative Miwa variables. -/
theorem iterTriple_symmR {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀)
    (m n : ℕ) (σ : Equiv.Perm (Fin n)) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) σ) p.1 = p.1 ∧
    MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) σ) p.2.1 = p.2.1 ∧
    MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) σ) p.2.2 = p.2.2 := by
  let eR (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin m ⊕ Fin k) :=
    ⟨⟨fun τ ↦ Equiv.sumCongr (Equiv.refl _) τ, by ext x; cases x <;> rfl⟩,
     fun _ _ ↦ by ext x; cases x <;> rfl⟩
  induction n with
  | zero => rw [Subsingleton.elim σ 1]; exact (renameSubgroup (eR 0) _).one_mem
  | succ n ih =>
    cases n with
    | zero =>
      rw [show σ = 1 from Equiv.ext fun i ↦ Subsingleton.elim (α := Fin 1) (σ i) i]
      exact (renameSubgroup (eR 1) _).one_mem
    | succ n =>
      refine perm_fin_ind (renameSubgroup (eR (n + 2)) (iterTriple Λ J τ₀ σ₀ ρ₀ m (n + 2)))
        (fun τ ↦ ?_) ?_ σ
      · obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m (n + 1)
        let e := Equiv.sumCongr (Equiv.refl (Fin m)) τ
        have hmap := map_miwaNeg (MvPowerSeries.rename (R := R) e).toRingHom
          (rename_mvShift e Λ) (rename_mvAntidiff e J) hu hr
        simp only [toRingHom_rename] at hmap; have hτ' := ih τ
        refine ⟨?_, ?_, ?_⟩ <;>
          · change MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) (finPermExtend τ)) _ = _
            rw [iterTriple_stepNeg]; dsimp only; rw [← liftNegEquiv_map_rename (Equiv.refl _) τ]
            first | rw [hmap.1, hτ'.1, hτ'.2.1, hτ'.2.2] | rw [hmap.2.1, hτ'.1, hτ'.2.1, hτ'.2.2]
                  | rw [hmap.2.2, hτ'.1, hτ'.2.1, hτ'.2.2]
      · obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
        have hcoc := miwaNeg_tau_cocycle (isDifferenceAntidiff_mvAntidiff hJ) hu hr
        have hmap := map_miwaNeg (liftNegEquiv R m n).toRingHom (liftNegEquiv_psShift Λ m n)
          (liftNegEquiv_psAntidiff J m n) (isUnit_miwaNegTau _ _ hu hr)
          (by simpa only [psShift_symm] using
            (miwaNegTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr).2.2.2)
        simp only [toRingHom_liftNeg] at hmap
        refine ⟨?_, ?_, ?_⟩ <;>
          · change MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) (swapLast n)) _ = _
            dsimp only [iterTriple]
            first | (rw [← hmap.1]; exact liftNeg_liftNeg_swap hcoc.1)
                  | (rw [← hmap.2.1]; exact liftNeg_liftNeg_swap hcoc.2.1)
                  | (rw [← hmap.2.2]; exact liftNeg_liftNeg_swap hcoc.2.2)

private lemma iterTriple_compatPos {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀)
    (m n : ℕ) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    let p' := iterTriple Λ J τ₀ σ₀ ρ₀ (m + 1) n
    MvPowerSeries.coeff (d.mapDomain (Sum.map Fin.castSucc id)) p'.1 = MvPowerSeries.coeff d p.1 ∧
    MvPowerSeries.coeff (d.mapDomain (Sum.map Fin.castSucc id)) p'.2.1 =
      MvPowerSeries.coeff d p.2.1 ∧
    MvPowerSeries.coeff (d.mapDomain (Sum.map Fin.castSucc id)) p'.2.2 =
      MvPowerSeries.coeff d p.2.2 := by
  obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
  have hs := iterTriple_stepPos hJ hτ hrel m n
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs, coeff_mapDomain_liftPosEquiv] <;>
    first | rw [constantCoeff_miwaPosTau _ _ hu hr]
          | rw [constantCoeff_miwaPosSigma _ _ hu hr] | rw [constantCoeff_miwaPosRho _ _ hu hr]

private lemma iterTriple_compatNeg {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀)
    (m n : ℕ) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    let p' := iterTriple Λ J τ₀ σ₀ ρ₀ m (n + 1)
    MvPowerSeries.coeff (d.mapDomain (Sum.map id Fin.castSucc)) p'.1 = MvPowerSeries.coeff d p.1 ∧
    MvPowerSeries.coeff (d.mapDomain (Sum.map id Fin.castSucc)) p'.2.1 =
      MvPowerSeries.coeff d p.2.1 ∧
    MvPowerSeries.coeff (d.mapDomain (Sum.map id Fin.castSucc)) p'.2.2 =
      MvPowerSeries.coeff d p.2.2 := by
  obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [iterTriple] <;>
    rw [coeff_mapDomain_liftNegEquiv] <;>
    first | rw [constantCoeff_miwaNegTau _ _ hu hr]
          | rw [constantCoeff_miwaNegSigma _ _ hu hr] | rw [constantCoeff_miwaNegRho _ _ hu hr]

omit [Algebra ℚ R] in
private lemma mvShift_toRingHom (m n : ℕ) (φ : R ≃+* R) :
    (mvShift (Fin m ⊕ Fin n) φ : MvPowerSeries (Fin m ⊕ Fin n) R →+* _) =
      MvPowerSeries.map (φ : R →+* R) :=
  RingHom.ext fun _ ↦ mvShift_apply _ φ _

private lemma iterTriple_miwaPos_hirota {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    let τ₁ := miwaPosTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    let σ₁ := miwaPosSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    let ρ₁ := miwaPosRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    (PowerSeries.C p.1 * τ₁ - PowerSeries.C p.2.2 * σ₁ =
        PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) p.1) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) τ₁) ∧
    (PowerSeries.C p.1 * σ₁ - PowerSeries.C p.2.1 * τ₁ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) p.1) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) σ₁) ∧
    (PowerSeries.C p.2.2 * τ₁ - PowerSeries.C p.1 * ρ₁ =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ.symm : R →+* R) p.2.2) *
          PowerSeries.map (MvPowerSeries.map (Λ : R →+* R)) τ₁) := by
  obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
  have hP := miwaPosTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr
  simp only [psShift_apply, mvShift_symm, mvShift_apply, mvShift_toRingHom] at hP
  exact ⟨hP.1, hP.2.1, hP.2.2.1⟩

private lemma iterTriple_miwaNeg_hirota {Λ : R ≃+* R} {J : R →+ R} (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) (m n : ℕ) :
    let p := iterTriple Λ J τ₀ σ₀ ρ₀ m n
    let τ₁' := miwaNegTau (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    let σ₁' := miwaNegSigma (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    let ρ₁' := miwaNegRho (mvShift _ Λ) (mvAntidiff J) p.1 p.2.1 p.2.2
    (PowerSeries.C p.1 * τ₁' - PowerSeries.C p.2.2 * σ₁' =
        PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) p.1) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) τ₁') ∧
    (PowerSeries.C p.1 * σ₁' - PowerSeries.C p.2.1 * τ₁' =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) p.1) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) σ₁') ∧
    (PowerSeries.C p.2.2 * τ₁' - PowerSeries.C p.1 * ρ₁' =
        PowerSeries.X * PowerSeries.C (MvPowerSeries.map (Λ : R →+* R) p.2.2) *
          PowerSeries.map (MvPowerSeries.map (Λ.symm : R →+* R)) τ₁') := by
  obtain ⟨hu, hr⟩ := iterTriple_valid hJ hτ hrel m n
  have hN := miwaNegTau_hirota (isDifferenceAntidiff_mvAntidiff hJ) hu hr
  simp only [psShift_apply, mvShift_symm, mvShift_apply, mvShift_toRingHom] at hN
  exact ⟨hN.1, hN.2.1, hN.2.2.1⟩

/-- **Global multi-variable Hirota tau-function existence (unit shift `c = 1`)**: over any
commutative difference `ℚ`-algebra `(R, Λ)` with additive antidifference `J : R →+ R`, any
admissible initial triple `(τ₀, σ₀, ρ₀)` with `IsUnit τ₀` and `Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀`
extends to a global Hirota solution `(τ, σ, ρ)` in `MvPowerSeries (ℕ ⊕ ℕ) R` with `IsUnit τ`. -/
theorem exists_isHirotaSolution_one (Λ : R ≃+* R) (J : R →+ R) (hJ : IsDifferenceAntidiff Λ J)
    {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀) (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R,
      IsHirotaSolution Λ 1 τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ := by
  -- Step 1: Reconstruct global series (τ, σ, ρ) from the bi-symmetric family iterTriple.
  let T (m n : ℕ) := (iterTriple Λ J τ₀ σ₀ ρ₀ m n).1
  let S (m n : ℕ) := (iterTriple Λ J τ₀ σ₀ ρ₀ m n).2.1
  let U (m n : ℕ) := (iterTriple Λ J τ₀ σ₀ ρ₀ m n).2.2
  obtain ⟨τ, hτ_sub, -⟩ := liftBiSymmetricFamily T
    (fun _ _ π ↦ (iterTriple_symmL hJ hτ hrel _ _ π).1)
    (fun _ _ σ ↦ (iterTriple_symmR hJ hτ hrel _ _ σ).1)
    (fun _ _ d ↦ (iterTriple_compatPos hJ hτ hrel _ _ d).1)
    (fun _ _ d ↦ (iterTriple_compatNeg hJ hτ hrel _ _ d).1)
  obtain ⟨σ, hσ_sub, -⟩ := liftBiSymmetricFamily S
    (fun _ _ π ↦ (iterTriple_symmL hJ hτ hrel _ _ π).2.1)
    (fun _ _ σ ↦ (iterTriple_symmR hJ hτ hrel _ _ σ).2.1)
    (fun _ _ d ↦ (iterTriple_compatPos hJ hτ hrel _ _ d).2.1)
    (fun _ _ d ↦ (iterTriple_compatNeg hJ hτ hrel _ _ d).2.1)
  obtain ⟨ρ, hρ_sub, -⟩ := liftBiSymmetricFamily U
    (fun _ _ π ↦ (iterTriple_symmL hJ hτ hrel _ _ π).2.2)
    (fun _ _ σ ↦ (iterTriple_symmR hJ hτ hrel _ _ σ).2.2)
    (fun _ _ d ↦ (iterTriple_compatPos hJ hτ hrel _ _ d).2.2)
    (fun _ _ d ↦ (iterTriple_compatNeg hJ hτ hrel _ _ d).2.2)
  -- Step 2: Check constant terms and unit invertibility at (m, n) = (0, 0).
  have hcτ : MvPowerSeries.constantCoeff τ = τ₀ := by
    rw [← constantCoeff_miwaSubst 0 0 τ, hτ_sub 0 0]; exact MvPowerSeries.constantCoeff_C τ₀
  refine ⟨τ, σ, ρ, ?_, hcτ,
    by rw [← constantCoeff_miwaSubst 0 0 σ, hσ_sub 0 0]; exact MvPowerSeries.constantCoeff_C σ₀,
    by rw [← constantCoeff_miwaSubst 0 0 ρ, hρ_sub 0 0]; exact MvPowerSeries.constantCoeff_C ρ₀,
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rwa [hcτ])⟩
  -- Step 3: Intertwine positive and negative unit Miwa shifts under miwaSubst m n.
  have hshP : ∀ m n,
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftPos 1 τ) =
        miwaPosTau (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) ∧
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftPos 1 σ) =
        miwaPosSigma (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) ∧
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftPos 1 ρ) =
        miwaPosRho (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) := fun m n ↦
    let hs := iterTriple_stepPos hJ hτ hrel m n
    ⟨(liftPosEquiv R m n).injective (by
        rw [liftPosEquiv_map_miwaShiftPos_one, hτ_sub]; exact congrArg Prod.fst hs),
     (liftPosEquiv R m n).injective (by
        rw [liftPosEquiv_map_miwaShiftPos_one, hσ_sub]; exact congrArg (fun x ↦ x.2.1) hs),
     (liftPosEquiv R m n).injective (by
        rw [liftPosEquiv_map_miwaShiftPos_one, hρ_sub]; exact congrArg (fun x ↦ x.2.2) hs)⟩
  have hshN : ∀ m n,
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftNeg 1 τ) =
        miwaNegTau (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) ∧
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftNeg 1 σ) =
        miwaNegSigma (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) ∧
      PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftNeg 1 ρ) =
        miwaNegRho (mvShift _ Λ) (mvAntidiff J) (T m n) (S m n) (U m n) := fun m n ↦
    ⟨(liftNegEquiv R m n).injective (by rw [liftNegEquiv_map_miwaShiftNeg_one, hτ_sub]; rfl),
     (liftNegEquiv R m n).injective (by rw [liftNegEquiv_map_miwaShiftNeg_one, hσ_sub]; rfl),
     (liftNegEquiv R m n).injective (by rw [liftNegEquiv_map_miwaShiftNeg_one, hρ_sub]; rfl)⟩
  -- Step 4: Transfer the six single-step Hirota equations via joint injectivity of miwaSubst.
  have hps_inj : ∀ {P Q : PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) R)},
      (∀ m n, PowerSeries.map (miwaSubst m n).toRingHom P =
        PowerSeries.map (miwaSubst m n).toRingHom Q) → P = Q := fun hPQ ↦
    PowerSeries.ext fun k ↦ miwaSubst_injective fun m n ↦ by
      simpa only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        congrArg (PowerSeries.coeff k) (hPQ m n)
  have hmap_sh : ∀ (φ : R →+* R) (m n : ℕ) (P : PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) R)),
      PowerSeries.map (miwaSubst m n).toRingHom (PowerSeries.map (MvPowerSeries.map φ) P) =
        PowerSeries.map (MvPowerSeries.map φ) (PowerSeries.map (miwaSubst m n).toRingHom P) :=
    fun φ m n P ↦ PowerSeries.ext fun _ ↦ by
      simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (map_miwaSubst φ m n _).symm
  rw [isHirotaSolution_iff]
  refine ⟨hps_inj fun m n ↦ ?_, hps_inj fun m n ↦ ?_, hps_inj fun m n ↦ ?_,
    hps_inj fun m n ↦ ?_, hps_inj fun m n ↦ ?_, hps_inj fun m n ↦ ?_⟩
  · simp only [map_sub, map_mul, PowerSeries.map_C, hmap_sh, (hshP m n).1, (hshP m n).2.1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hρ_sub]
    exact (iterTriple_miwaPos_hirota hJ hτ hrel m n).1
  · simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmap_sh,
      (hshP m n).1, (hshP m n).2.1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hσ_sub]
    exact (iterTriple_miwaPos_hirota hJ hτ hrel m n).2.1
  · simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmap_sh,
      (hshP m n).1, (hshP m n).2.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hρ_sub]
    exact (iterTriple_miwaPos_hirota hJ hτ hrel m n).2.2
  · simp only [map_sub, map_mul, PowerSeries.map_C, hmap_sh, (hshN m n).1, (hshN m n).2.1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hρ_sub]
    exact (iterTriple_miwaNeg_hirota hJ hτ hrel m n).1
  · simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmap_sh,
      (hshN m n).1, (hshN m n).2.1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hσ_sub]
    exact (iterTriple_miwaNeg_hirota hJ hτ hrel m n).2.1
  · simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmap_sh,
      (hshN m n).1, (hshN m n).2.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_miwaSubst, hτ_sub, hρ_sub]
    exact (iterTriple_miwaNeg_hirota hJ hτ hrel m n).2.2

private lemma miwaShiftPos_rescale (r c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    miwaShiftPos c (MvPowerSeries.rescale (fun _ ↦ r) f) =
      PowerSeries.map (MvPowerSeries.rescale (fun _ ↦ r)) (miwaShiftPos (r * c) f) := by
  refine PowerSeries.ext fun n ↦ MvPowerSeries.ext fun a ↦ ?_
  rw [PowerSeries.coeff_map, MvPowerSeries.coeff_rescale, coeff_coeff_miwaShiftPos,
    coeff_coeff_miwaShiftPos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [MvPowerSeries.coeff_hasseDeriv, MvPowerSeries.coeff_hasseDeriv, MvPowerSeries.coeff_rescale,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    ← show v.prod (fun _ k ↦ r ^ k) *
      v.prod (fun j k ↦ (c * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) =
      v.prod (fun j k ↦ ((r * c) * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [← mul_pow, mul_assoc]]; ring

private lemma miwaShiftNeg_rescale (r c : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    miwaShiftNeg c (MvPowerSeries.rescale (fun _ ↦ r) f) =
      PowerSeries.map (MvPowerSeries.rescale (fun _ ↦ r)) (miwaShiftNeg (r * c) f) := by
  have hren : ∀ g : MvPowerSeries (ℕ ⊕ ℕ) R,
      MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) (MvPowerSeries.rescale (fun _ ↦ r) g) =
        MvPowerSeries.rescale (fun _ ↦ r) (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) g) := fun g ↦ by
    ext d; rw [coeff_rename_equiv_mvps, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
      coeff_rename_equiv_mvps]; congr 1; rw [Finsupp.prod_equivMapDomain]
  rw [miwaShiftNeg_def]; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hren, miwaShiftPos_rescale]
  exact PowerSeries.ext fun _ ↦ by simp only [PowerSeries.coeff_map]; exact hren _

omit [Algebra ℚ R] in
private lemma map_rescale_const (r : R) (φ : R →+* R) (hφr : φ r = r)
    (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    MvPowerSeries.map φ (MvPowerSeries.rescale (fun _ ↦ r) f) =
      MvPowerSeries.rescale (fun _ ↦ r) (MvPowerSeries.map φ f) := by
  ext d
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_map, map_mul, Finsupp.prod, map_prod]
  exact congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow, hφr])

omit [Algebra ℚ R] in
private lemma constantCoeff_rescale_const (r : R) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.rescale (fun _ ↦ r) f) =
      MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale,
    Finsupp.prod_zero_index, one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- **Global multi-variable Hirota tau-function existence (general `Λ`-invariant unit `c`)**:
rescaling the `c = 1` solution by `c⁻¹` transports
`PaperLib.AblowitzLadik.exists_isHirotaSolution_one` to any `Λ`-invariant unit shift parameter
`c : R`. -/
theorem exists_isHirotaSolution (Λ : R ≃+* R) (J : R →+ R) (hJ : IsDifferenceAntidiff Λ J)
    {c : R} (hc : IsUnit c) (hΛc : Λ c = c) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R,
      IsHirotaSolution Λ c τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ := by
  -- Step 1: Obtain a unit-parameter solution and define coordinate rescaling ψ by r = c⁻¹.
  obtain ⟨τ₁, σ₁, ρ₁, hsol, hcτ, hcσ, hcρ, hτ₁⟩ := exists_isHirotaSolution_one Λ J hJ hτ hrel
  let r : R := Ring.inverse c
  have hrc : r * c = 1 := Ring.inverse_mul_cancel c hc
  have hΛr : Λ r = r := hc.mul_right_cancel <| by rw [← hΛc, ← map_mul, hrc, map_one, ← hrc, hΛc]
  have hΛsr : Λ.symm r = r := Λ.injective (by rw [Λ.apply_symm_apply, hΛr])
  let ψ : MvPowerSeries (ℕ ⊕ ℕ) R →+* MvPowerSeries (ℕ ⊕ ℕ) R := MvPowerSeries.rescale (fun _ ↦ r)
  -- Step 2: Check constant terms and invertibility after rescaling.
  refine ⟨ψ τ₁, ψ σ₁, ψ ρ₁, ?_, (constantCoeff_rescale_const r τ₁).trans hcτ,
    (constantCoeff_rescale_const r σ₁).trans hcσ, (constantCoeff_rescale_const r ρ₁).trans hcρ,
    hτ₁.map ψ⟩
  -- Step 3: Intertwine Λ, Λ⁻¹, and Miwa shifts with ψ to transfer all six Hirota equations.
  have hmap_ψ : ∀ (φ : R →+* R), φ r = r → ∀ f : MvPowerSeries (ℕ ⊕ ℕ) R,
      MvPowerSeries.map φ (ψ f) = ψ (MvPowerSeries.map φ f) :=
    fun φ hφr f ↦ map_rescale_const r φ hφr f
  have hps_map_ψ : ∀ (φ : R →+* R) (_ : φ r = r) (P : PowerSeries (MvPowerSeries (ℕ ⊕ ℕ) R)),
      PowerSeries.map (MvPowerSeries.map φ) (PowerSeries.map ψ P) =
        PowerSeries.map ψ (PowerSeries.map (MvPowerSeries.map φ) P) := fun φ hφr P ↦
    PowerSeries.ext fun _ ↦ by simp only [PowerSeries.coeff_map]; exact hmap_ψ φ hφr _
  have hP : ∀ f, miwaShiftPos c (ψ f) = PowerSeries.map ψ (miwaShiftPos 1 f) := fun f ↦ by
    simpa only [hrc] using miwaShiftPos_rescale r c f
  have hN : ∀ f, miwaShiftNeg c (ψ f) = PowerSeries.map ψ (miwaShiftNeg 1 f) := fun f ↦ by
    simpa only [hrc] using miwaShiftNeg_rescale r c f
  rw [isHirotaSolution_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2, h3, h4, h5, h6⟩
  have hmap : ∀ {P Q}, P = Q → PowerSeries.map ψ P = PowerSeries.map ψ Q :=
    fun h ↦ congrArg (PowerSeries.map ψ) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hP, hmap_ψ (Λ.symm : R →+* R) hΛsr, hps_map_ψ (Λ : R →+* R) hΛr,
      map_sub, map_mul, PowerSeries.map_C] using hmap h1
  · simpa only [hP, hmap_ψ (Λ.symm : R →+* R) hΛsr, hps_map_ψ (Λ : R →+* R) hΛr,
      map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X] using hmap h2
  · simpa only [hP, hmap_ψ (Λ.symm : R →+* R) hΛsr, hps_map_ψ (Λ : R →+* R) hΛr,
      map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X] using hmap h3
  · simpa only [hN, hmap_ψ (Λ : R →+* R) hΛr, hps_map_ψ (Λ.symm : R →+* R) hΛsr,
      map_sub, map_mul, PowerSeries.map_C] using hmap h4
  · simpa only [hN, hmap_ψ (Λ : R →+* R) hΛr, hps_map_ψ (Λ.symm : R →+* R) hΛsr,
      map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X] using hmap h5
  · simpa only [hN, hmap_ψ (Λ : R →+* R) hΛr, hps_map_ψ (Λ.symm : R →+* R) hΛsr,
      map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X] using hmap h6

/-- **Global multi-variable Hirota tau-function existence for nonzero rational shift `c = q`**:
specializes `PaperLib.AblowitzLadik.exists_isHirotaSolution` to the image `algebraMap ℚ R q` of
any `q : ℚ` with `q ≠ 0`. -/
theorem exists_isHirotaSolution_rat (Λ : R ≃+* R) (J : R →+ R) (hJ : IsDifferenceAntidiff Λ J)
    {q : ℚ} (hq : q ≠ 0) {τ₀ σ₀ ρ₀ : R} (hτ : IsUnit τ₀)
    (hrel : Λ τ₀ * Λ.symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) R,
      IsHirotaSolution Λ (algebraMap ℚ R q) τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ :=
  exists_isHirotaSolution Λ J hJ ((IsUnit.mk0 q hq).map (algebraMap ℚ R))
    (RingHom.map_rat_algebraMap Λ.toRingHom q) hτ hrel

end GlobalExistenceMain

/-! ### 2. Concrete Hirota Tau-Function Existence Corollaries -/

section ConcreteCorollaries

/-- Global Hirota tau-function existence on integer-lattice functions `ℤ → S` under the unit shift
`AblowitzLadik.shiftInt S`. -/
theorem exists_isHirotaSolution_shiftInt {S : Type*} [CommRing S] [Algebra ℚ S]
    {c : ℤ → S} (hc : IsUnit c) (hΛc : shiftInt S c = c) {τ₀ σ₀ ρ₀ : ℤ → S}
    (hτ : IsUnit τ₀) (hrel : shiftInt S τ₀ * (shiftInt S).symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) (ℤ → S),
      IsHirotaSolution (shiftInt S) c τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ :=
  exists_isHirotaSolution (shiftInt S) (antidiffInt S) (isDifferenceAntidiff_antidiffInt S)
    hc hΛc hτ hrel

/-- Global Hirota tau-function existence for translation `AblowitzLadik.addShift h S` by a
torsion-free step `h` on `G → S`. -/
theorem exists_isHirotaSolution_addShift {G S : Type*} [AddCommGroup G] [CommRing S] [Algebra ℚ S]
    {h : G} (hh : ∀ k : ℤ, k • h = 0 → k = 0) {c : G → S} (hc : IsUnit c)
    (hΛc : addShift h S c = c) {τ₀ σ₀ ρ₀ : G → S} (hτ : IsUnit τ₀)
    (hrel : addShift h S τ₀ * (addShift h S).symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) (G → S),
      IsHirotaSolution (addShift h S) c τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ :=
  exists_isHirotaSolution (addShift h S) (addAntidiff hh S)
    (isDifferenceAntidiff_addAntidiff hh S) hc hΛc hτ hrel

/-- Global Hirota tau-function existence for complex translation `x ↦ x + h` (`h ≠ 0`) on
`ℂ → ℂ`. -/
theorem exists_isHirotaSolution_shiftComplex {h : ℂ} (hh : h ≠ 0) {c : ℂ → ℂ} (hc : IsUnit c)
    (hΛc : shiftComplex h c = c) {τ₀ σ₀ ρ₀ : ℂ → ℂ} (hτ : IsUnit τ₀)
    (hrel : shiftComplex h τ₀ * (shiftComplex h).symm τ₀ = τ₀ ^ 2 - σ₀ * ρ₀) :
    ∃ τ σ ρ : MvPowerSeries (ℕ ⊕ ℕ) (ℂ → ℂ),
      IsHirotaSolution (shiftComplex h) c τ σ ρ ∧ MvPowerSeries.constantCoeff τ = τ₀ ∧
      MvPowerSeries.constantCoeff σ = σ₀ ∧ MvPowerSeries.constantCoeff ρ = ρ₀ ∧ IsUnit τ :=
  exists_isHirotaSolution (shiftComplex h) (antidiffComplex hh)
    (isDifferenceAntidiff_antidiffComplex hh) hc hΛc hτ hrel

end ConcreteCorollaries

end PaperLib.AblowitzLadik
