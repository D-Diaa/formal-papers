module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularFunctionFieldDegree
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularPolynomial
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion

import Mathlib.Analysis.Complex.Liouville
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Complex Analytic Vélu Quotients and the Classical Modular Equation

This module connects the classical modular polynomial `modularPolynomial ℓ hℓ ∈ ℤ[X][Y]` to the
algebraic Vélu quotient `WeierstrassCurve.Affine.veluCurve`:

* `veluCurve_periodPair_eq`: over `ℂ`, `veluCurve E_z ⟨z / ℓ⟩ = E_{z / ℓ}` via Liouville's theorem
  on the analytic Vélu sum identities for `℘` and `℘' / 2`.
* `exists_sl2z_variableChange_heckeKernel`: every subgroup of prime order `ℓ` on `E_z(ℂ)` is
  carried to `⟨(γ z) / ℓ⟩` for some `γ ∈ SL₂(ℤ)` (using only `S` and `T ^ r`).
* `eval_modularPolynomial_velu_complex`: for every elliptic curve `W / ℂ` and subgroup `Φ` of
  prime order `ℓ`, `Φ_ℓ(j(W), j(W / Φ)) = 0`.
* `eval_modularPolynomial_velu_of_ringHom_complex` and
  `exists_ringHom_complex_of_isAlgebraic_y1FunctionField`: algebraic transport to any algebraic
  extension of `Y1FunctionField ℚ L`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MulAction PeriodPair Polynomial Subgroup TauCeti
  UpperHalfPlane WeierstrassCurve
open scoped MatrixGroups Topology WithZero

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 2: Complex Analytic Vélu Quotient and Modular Equation -/

section ComplexVelu

/-- The upper half-plane point `z / ℓ` for `ℓ ≥ 1`. -/
def heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / (ℓ : ℂ), by
    have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
    simpa [Complex.div_ofReal_im] using div_pos z.im_pos hℓ⟩

theorem coe_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    ((heckeDivEll ℓ z : ℍ) : ℂ) = (z : ℂ) / (ℓ : ℂ) := by rfl

private lemma mem_lattice_periodPair_iff (z : ℍ) (w : ℂ) :
    w ∈ z.periodPair.lattice ↔ ∃ m n : ℤ, w = m * (z : ℂ) + n := by
  rw [PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, eq_comm]

private lemma mem_lattice_heckeDivEll_iff (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (w : ℂ) :
    w ∈ (heckeDivEll ℓ z).periodPair.lattice ↔
      ∃ k : Fin ℓ, w - (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ z.periodPair.lattice := by
  have hℓpos : (0 : ℤ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [mem_lattice_periodPair_iff, coe_heckeDivEll]
  constructor
  · rintro ⟨m, n, rfl⟩
    have hrem_nn : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg m hℓpos.ne'
    have hrem_lt : m % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos m hℓpos
    let k : Fin ℓ := ⟨(m % (ℓ : ℤ)).toNat, by omega⟩
    refine ⟨k, (mem_lattice_periodPair_iff z _).mpr ⟨m / (ℓ : ℤ), n, ?_⟩⟩
    have hk : ((k : ℕ) : ℂ) = ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hrem_nn
    have hdiv : (m : ℂ) = ((m / (ℓ : ℤ) : ℤ) : ℂ) * (ℓ : ℂ) + ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
      have h' : (m : ℂ) = ((ℓ : ℤ) : ℂ) * ((m / (ℓ : ℤ) : ℤ) : ℂ) +
          ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (Int.mul_ediv_add_emod m (ℓ : ℤ)).symm
      linear_combination h'
    rw [hk, hdiv]; field_simp [hℓC]; ring
  · rintro ⟨k, hk⟩
    obtain ⟨q, n, hqn⟩ := (mem_lattice_periodPair_iff z _).mp hk
    refine ⟨q * (ℓ : ℤ) + (k : ℕ), n, ?_⟩
    push_cast
    have hw : w = (q : ℂ) * (z : ℂ) + (n : ℂ) + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) :=
      eq_add_of_sub_eq hqn
    rw [hw]; field_simp [hℓC]; ring

private lemma periodPair_lattice_le_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    z.periodPair.lattice ≤ (heckeDivEll ℓ z).periodPair.lattice := fun w hw ↦
  (mem_lattice_heckeDivEll_iff ℓ z w).mpr ⟨⟨0, NeZero.pos ℓ⟩, by simpa using hw⟩

private lemma mul_div_ell_sub_mem_lattice_iff (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (k₁ k₂ : Fin ℓ) :
    (k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) - (k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ z.periodPair.lattice ↔
      k₁ = k₂ := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff z _).mp h
    have hlin : (((k₁ : ℤ) - (k₂ : ℤ) - m * (ℓ : ℤ)) : ℤ) * (z : ℂ) +
        ((-n * (ℓ : ℤ)) : ℤ) = 0 := by
      push_cast
      have hmul := congrArg (· * (ℓ : ℂ)) hmn
      field_simp [hℓC] at hmul
      linear_combination hmul
    have hz1 : (k₁ : ℤ) - (k₂ : ℤ) - m * (ℓ : ℤ) = 0 :=
      (UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff.mp hlin).1
    have hk : (k₁ : ℤ) - (k₂ : ℤ) = m * (ℓ : ℤ) := by omega
    have hlt1 : (k₁ : ℤ) < ℓ := Int.ofNat_lt.mpr k₁.isLt
    have hlt2 : (k₂ : ℤ) < ℓ := Int.ofNat_lt.mpr k₂.isLt
    have h01 : (0 : ℤ) ≤ (k₁ : ℤ) := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ (k₂ : ℤ) := Int.natCast_nonneg _
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul, sub_eq_zero] at hk
    exact Fin.ext (Int.ofNat.inj hk)
  · rintro rfl; simp

private lemma add_mul_div_ell_notMem_lattice (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) (k : Fin ℓ) :
    w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ z.periodPair.lattice := by
  have hz_mem : (z : ℂ) ∈ z.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₁] using z.periodPair.ω₁_mem_lattice
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  intro hmem; apply hw
  refine (mem_lattice_heckeDivEll_iff ℓ z w).mpr ?_
  by_cases hk0 : k.1 = 0
  · exact ⟨⟨0, NeZero.pos ℓ⟩, by simpa [hk0] using hmem⟩
  · refine ⟨⟨ℓ - k.1, by omega⟩, ?_⟩
    have hk_le : (k : ℕ) ≤ ℓ := k.isLt.le
    have hsub : w - ((ℓ - k.1 : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) =
        (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) - (z : ℂ) := by
      rw [Nat.cast_sub hk_le]; field_simp [hℓC]; ring
    rw [hsub]; exact sub_mem hmem hz_mem

private theorem weierstrassP_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    ℘[(heckeDivEll ℓ z).periodPair] w =
      ∑ k : Fin ℓ, (℘[z.periodPair] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) -
        ℘[z.periodPair] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) := by
  classical
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set α : ℂ := (z : ℂ) / (ℓ : ℂ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hz_mem : (z : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₁] using Λ.ω₁_mem_lattice
  have h1_mem : (1 : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₂] using Λ.ω₂_mem_lattice
  have h1'_mem : (1 : ℂ) ∈ Λ'.lattice := by
    simpa [Λ', UpperHalfPlane.periodPair_ω₂] using Λ'.ω₂_mem_lattice
  have hα_mem : α ∈ Λ'.lattice :=
    (mem_lattice_periodPair_iff (heckeDivEll ℓ z) α).mpr ⟨1, 0, by simp [α, coe_heckeDivEll]⟩
  let g : ℂ → ℂ := fun u ↦
    if u ∈ Λ'.lattice then 0
    else (∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))) - ℘[Λ'] u
  have hshift : ∀ u : ℂ,
      (∑ k : Fin ℓ, ℘[Λ] (u + α + (k : ℕ) * α)) = ∑ k : Fin ℓ, ℘[Λ] (u + (k : ℕ) * α) := by
    intro u
    let e : Fin ℓ ≃ Fin ℓ :=
      { toFun := fun k ↦ ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩
        invFun := fun k ↦ ⟨(k.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩
        left_inv := fun k ↦ Fin.ext <| by
          change ((k.1 + 1) % ℓ + (ℓ - 1)) % ℓ = k.1
          have hk := k.2; have hℓ := NeZero.pos ℓ
          by_cases h1 : k.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt h1, show k.1 + 1 + (ℓ - 1) = k.1 + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hk]
          · rw [show k.1 = ℓ - 1 by omega, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega)]
        right_inv := fun k ↦ Fin.ext <| by
          change ((k.1 + (ℓ - 1)) % ℓ + 1) % ℓ = k.1
          have hk := k.2; have hℓ := NeZero.pos ℓ
          by_cases h0 : k.1 = 0
          · have hmod : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h0, zero_add, hmod, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
          · have hmod : (k.1 - 1) % ℓ = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
            rw [show k.1 + (ℓ - 1) = (k.1 - 1) + ℓ by omega, Nat.add_mod_right, hmod,
              show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk] }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    by_cases h1 : k.1 + 1 < ℓ
    · rw [show (e k : ℕ) = k.1 + 1 from Nat.mod_eq_of_lt h1]; congr 1; push_cast; ring
    · have hk : k.1 + 1 = ℓ := by omega
      rw [show (e k : ℕ) = 0 by simp [e, hk], Nat.cast_zero, zero_mul, add_zero]
      have harg : u + α + (k : ℕ) * α = u + (z : ℂ) := by
        have hkc : ((k : ℕ) : ℂ) + 1 = (ℓ : ℂ) := by exact_mod_cast hk
        calc u + α + (k : ℕ) * α = u + (((k : ℕ) : ℂ) + 1) * α := by ring
          _ = u + (ℓ : ℂ) * ((z : ℂ) / (ℓ : ℂ)) := by rw [hkc]
          _ = u + (z : ℂ) := by rw [mul_div_cancel₀ _ hℓC]
      rw [harg]; exact Λ.weierstrassP_add_coe u ⟨(z : ℂ), hz_mem⟩
  have hper_α : ∀ u : ℂ, g (u + α) = g u := fun u ↦ by
    simp only [g, Λ'.lattice.add_mem_iff_left hα_mem]
    split_ifs with hu
    · rfl
    · simp only [Finset.sum_sub_distrib]; rw [hshift u, Λ'.weierstrassP_add_coe u ⟨α, hα_mem⟩]
  have hper_one : ∀ u : ℂ, g (u + 1) = g u := fun u ↦ by
    simp only [g, Λ'.lattice.add_mem_iff_left h1'_mem]
    split_ifs with hu
    · rfl
    · rw [Λ'.weierstrassP_add_coe u ⟨1, h1'_mem⟩]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show u + 1 + (k : ℕ) * α = (u + (k : ℕ) * α) + 1 by ring,
        Λ.weierstrassP_add_coe _ ⟨1, h1_mem⟩]
  have hper : ∀ u v, v ∈ Λ'.lattice → g (u + v) = g u := by
    intro u v hv
    obtain ⟨m, n, rfl⟩ := (mem_lattice_periodPair_iff (heckeDivEll ℓ z) v).mp hv
    rw [coe_heckeDivEll]
    have hstep_α : ∀ (a : ℤ) (x : ℂ), g (x + (a : ℂ) * α) = g x := fun a ↦ by
      induction a using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) * α = (x + ((k : ℤ) : ℂ) * α) + α by push_cast; ring,
          hper_α, ih]
      | pred k ih =>
        intro x
        rw [← hper_α, show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * α + α = x + ((-(k : ℤ) : ℤ) : ℂ) * α by
          push_cast; ring, ih]
    have hstep_1 : ∀ (b : ℤ) (x : ℂ), g (x + (b : ℂ)) = g x := fun b ↦ by
      induction b using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) = (x + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
          hper_one, ih]
      | pred k ih =>
        intro x
        rw [← hper_one, show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = x + ((-(k : ℤ) : ℤ) : ℂ) by
          push_cast; ring, ih]
    rw [show u + ((m : ℂ) * α + (n : ℂ)) = (u + (m : ℂ) * α) + (n : ℂ) by ring, hstep_1, hstep_α]
  have hdiff0 : DifferentiableAt ℂ g 0 := by
    let s0 : Finset (Fin ℓ) := Finset.univ.erase ⟨0, NeZero.pos ℓ⟩
    let hloc : ℂ → ℂ := fun u ↦
      (Λ.weierstrassPExcept 0 u - Λ'.weierstrassPExcept 0 u) +
        ∑ k ∈ s0, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))
    have hloc_an : AnalyticAt ℂ hloc 0 := by
      refine AnalyticAt.add (AnalyticAt.sub (Λ.analyticAt_weierstrassPExcept 0)
        (Λ'.analyticAt_weierstrassPExcept 0)) ?_
      refine Finset.analyticAt_fun_sum s0 fun k hk ↦ ?_
      have hk0 : k ≠ ⟨0, NeZero.pos ℓ⟩ := (Finset.mem_erase.mp hk).1
      have hnot : (0 : ℂ) + (k : ℕ) * α ∉ Λ.lattice := by
        rw [zero_add]; intro hmem
        exact hk0 ((mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp
          (by simpa using hmem))
      exact ((Λ.analyticOnNhd_weierstrassP _ hnot).comp_of_eq
        (analyticAt_id.fun_add analyticAt_const) rfl).sub analyticAt_const
    refine hloc_an.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Λ'.compl_lattice_sdiff_singleton_mem_nhds 0] with u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [g, hloc, zero_mem]
    · have huL' : u ∉ Λ'.lattice := fun h ↦ hu ⟨h, hu0⟩
      simp only [g, huL', ↓reduceIte, hloc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, NeZero.pos ℓ⟩ : Fin ℓ))]
      have h0 : ℘[Λ] (u + ((⟨0, NeZero.pos ℓ⟩ : Fin ℓ) : ℕ) * α) -
          ℘[Λ] (((⟨0, NeZero.pos ℓ⟩ : Fin ℓ) : ℕ) * α) - ℘[Λ'] u =
          Λ.weierstrassPExcept 0 u - Λ'.weierstrassPExcept 0 u := by
        rw [Λ.weierstrassPExcept_def ⟨0, zero_mem _⟩, Λ'.weierstrassPExcept_def ⟨0, zero_mem _⟩]
        simp [Λ.weierstrassP_zero]
      linear_combination h0
  have hdiff : Differentiable ℂ g := fun u₀ ↦ by
    by_cases hu₀ : u₀ ∈ Λ'.lattice
    · have hcongr : g = fun u ↦ g (u - u₀) := funext fun u ↦ by
        simpa only [sub_add_cancel] using hper (u - u₀) u₀ hu₀
      rw [hcongr]
      exact DifferentiableAt.comp (g := g) (f := fun u : ℂ ↦ u - u₀) u₀
        (by simpa only [sub_self] using hdiff0)
        ((differentiableAt_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) u₀).sub_const u₀)
    · have hloc_an : AnalyticAt ℂ (fun u ↦
          (∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))) - ℘[Λ'] u) u₀ := by
        refine AnalyticAt.sub (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ?_)
          (Λ'.analyticOnNhd_weierstrassP u₀ hu₀)
        exact ((Λ.analyticOnNhd_weierstrassP _
          (add_mul_div_ell_notMem_lattice ℓ z hu₀ k)).comp_of_eq
          (analyticAt_id.fun_add analyticAt_const) rfl).sub analyticAt_const
      refine hloc_an.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [Λ'.isClosed_lattice.isOpen_compl.mem_nhds hu₀] with u hu
      simp [g, show u ∉ Λ'.lattice from hu]
  have hg0 := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic Λ'.lattice g hdiff.continuous hper).isBounded w 0
  simp only [g, hw, zero_mem, ↓reduceIte] at hg0
  exact (sub_eq_zero.mp hg0).symm

private theorem derivWeierstrassP_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    ℘'[(heckeDivEll ℓ z).periodPair] w / 2 =
      ∑ k : Fin ℓ, (℘'[z.periodPair] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2 -
        ℘'[z.periodPair] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2) := by
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set α : ℂ := (z : ℂ) / (ℓ : ℂ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hz_mem : (z : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₁] using Λ.ω₁_mem_lattice
  have hderiv : ℘'[Λ'] w = ∑ k : Fin ℓ, ℘'[Λ] (w + (k : ℕ) * α) := by
    have hd1 : HasDerivAt ℘[Λ'] (℘'[Λ'] w) w := Λ'.hasDerivAt_weierstrassP hw
    have hd2 : HasDerivAt
        (fun u ↦ ∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α)))
        (∑ k : Fin ℓ, ℘'[Λ] (w + (k : ℕ) * α)) w := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin ℓ)),
          HasDerivAt (fun u ↦ ℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))
            (℘'[Λ] (w + (k : ℕ) * α)) w := fun k _ ↦ by
        have hc := (Λ.hasDerivAt_weierstrassP (add_mul_div_ell_notMem_lattice ℓ z hw k)).comp w
          ((hasDerivAt_id w).add_const ((k : ℕ) * α))
        simpa using hc.sub_const (℘[Λ] ((k : ℕ) * α))
      simpa using HasDerivAt.fun_sum hterm
    have hev : ℘[Λ'] =ᶠ[𝓝 w]
        fun u ↦ ∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α)) := by
      filter_upwards [Λ'.isClosed_lattice.isOpen_compl.mem_nhds hw] with u hu
      exact weierstrassP_heckeDivEll ℓ z hu
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  have hconst : ∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) = 0 := by
    have hk0 : ∀ k : Fin ℓ, k ≠ 0 → k.1 ≠ 0 := fun k h0 ↦ by simpa using Fin.val_ne_of_ne h0
    let invFun : Fin ℓ → Fin ℓ := fun k ↦
      if h0 : k = 0 then 0 else ⟨ℓ - k.1, by have := k.2; have := hk0 k h0; omega⟩
    have hinv_invol : ∀ k : Fin ℓ, invFun (invFun k) = k := fun k ↦ by
      by_cases h0 : k = 0
      · subst h0; simp [invFun]
      · have hne : (⟨ℓ - k.1, by have := k.2; have := hk0 k h0; omega⟩ : Fin ℓ) ≠ 0 := by
          intro heq; have hv := congrArg Fin.val heq; have := k.2; simp at hv; omega
        simp only [invFun, h0, hne, ↓reduceDIte]
        ext; dsimp only; have := k.2; have := hk0 k h0; omega
    let inv : Fin ℓ ≃ Fin ℓ := ⟨invFun, invFun, hinv_invol, hinv_invol⟩
    have hneg : ∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) = -∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv inv _ _ fun k ↦ ?_
      by_cases h0 : k = 0
      · subst h0; simp [inv, invFun, Λ.derivWeierstrassP_zero]
      · have hinv : (inv k : ℕ) = ℓ - k.1 := by simp [inv, invFun, h0]
        rw [hinv]
        have harg : ((ℓ - k.1 : ℕ) : ℂ) * α = -((k : ℕ) * α) + (z : ℂ) := by
          rw [Nat.cast_sub k.isLt.le]; dsimp only [α]; field_simp [hℓC]; ring
        rw [harg, Λ.derivWeierstrassP_add_coe _ ⟨(z : ℂ), hz_mem⟩, Λ.derivWeierstrassP_neg, neg_neg]
    linear_combination hneg / 2
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hconst, zero_div, sub_zero, hderiv]

/-- The cyclic `ℓ`-torsion subgroup `⟨z / ℓ⟩ ≤ E_z(ℂ)`. -/
def heckeKernelSubgroup (ℓ : ℕ) (z : ℍ) :
    AddSubgroup (z.periodPair.weierstrassCurve.toAffine⁄ℂ).toAffine.Point :=
  AddSubgroup.zmultiples
    (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
      (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))))

theorem heckeKernelSubgroup_eq (ℓ : ℕ) (z : ℍ) :
    heckeKernelSubgroup ℓ z =
      AddSubgroup.zmultiples
        (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
          (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) := by
  rfl

/-- Explicit bijection between `Fin ℓ` and the `ℓ`-element subgroup `heckeKernelSubgroup ℓ z`. -/
def heckeKernelEquiv (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : Fin ℓ ≃ heckeKernelSubgroup ℓ z := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  set Λ := z.periodPair
  set P₀ := Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
    (Λ.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))
  have hmem (k : ℕ) : Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
      (Λ.weierstrassPoint (k * ((z : ℂ) / (ℓ : ℂ)))) ∈ heckeKernelSubgroup ℓ z := by
    have hns : Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) =
        k • Λ.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)) := by
      simpa [nsmul_eq_mul] using map_nsmul Λ.weierstrassPointHom k ((z : ℂ) / (ℓ : ℂ))
    rw [hns, map_nsmul, ← natCast_zsmul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), rfl⟩
  refine Equiv.ofBijective (fun k : Fin ℓ ↦ ⟨Affine.Point.equivBaseChangeSelf
      Λ.weierstrassCurve.toAffine (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))),
      hmem k.1⟩) ⟨?_, ?_⟩
  · intro k₁ k₂ h
    have hpt := (Affine.Point.equivBaseChangeSelf _).injective (congrArg Subtype.val h)
    have hlat : (k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) - (k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ Λ.lattice := by
      rw [← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom, AddMonoidHom.mem_ker,
        map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
      exact sub_eq_zero.mpr hpt
    exact (mul_div_ell_sub_mem_lattice_iff ℓ z k₁ k₂).mp hlat
  · rintro ⟨Q, hQ⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    have hℓpos : (0 : ℤ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
    have hrem_nn : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg m hℓpos.ne'
    have hrem_lt : m % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos m hℓpos
    let k : Fin ℓ := ⟨(m % (ℓ : ℤ)).toNat, by omega⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hm : m • P₀ = Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
        (Λ.weierstrassPoint (m * ((z : ℂ) / (ℓ : ℂ)))) := by
      rw [← map_zsmul]; congr 1
      simpa [zsmul_eq_mul] using (map_zsmul Λ.weierstrassPointHom m ((z : ℂ) / (ℓ : ℂ))).symm
    change Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
      (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) = m • P₀
    rw [hm]; congr 1
    have hdiv : ((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - (m : ℂ) * ((z : ℂ) / (ℓ : ℂ)) ∈
        Λ.lattice := by
      have hk : ((k : ℕ) : ℂ) = ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hrem_nn
      have hmod : (m : ℂ) = ((m / (ℓ : ℤ) : ℤ) : ℂ) * (ℓ : ℂ) + ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        have h' : (m : ℂ) = ((ℓ : ℤ) : ℂ) * ((m / (ℓ : ℤ) : ℤ) : ℂ) +
            ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
          exact_mod_cast (Int.mul_ediv_add_emod m (ℓ : ℤ)).symm
        linear_combination h'
      refine (mem_lattice_periodPair_iff z _).mpr ⟨-(m / (ℓ : ℤ)), 0, ?_⟩
      rw [hk, hmod]; push_cast; field_simp [hℓC]; ring
    have hsub0 : Λ.weierstrassPointHom
        (((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - (m : ℂ) * ((z : ℂ) / (ℓ : ℂ))) = 0 := by
      rw [← AddMonoidHom.mem_ker, Λ.ker_weierstrassPointHom, Submodule.mem_toAddSubgroup]
      exact hdiv
    rw [map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply] at hsub0
    exact sub_eq_zero.mp hsub0

instance instFintypeHeckeKernelSubgroup (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    Fintype (heckeKernelSubgroup ℓ z) :=
  Fintype.ofEquiv (Fin ℓ) (heckeKernelEquiv ℓ z)

private lemma real_notMem_lattice_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ∉ (heckeDivEll ℓ z).periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff (heckeDivEll ℓ z) (r : ℂ)).mp hmem
  have him := congrArg Complex.im hmn
  simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero] at him
  have hm0 : m = 0 := by
    rcases mul_eq_zero.mp him.symm with hm | hz
    · exact Int.cast_eq_zero.mp hm
    · exact absurd hz (heckeDivEll ℓ z).im_pos.ne'
  rw [hm0, Int.cast_zero, zero_mul, zero_add] at hmn
  have hrn : r = (n : ℝ) := by exact_mod_cast hmn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (hrn ▸ hr0)
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (hrn ▸ hr1)
  omega

/-- **The Vélu quotient of `E_z` by `⟨z / ℓ⟩` is `E_{z / ℓ}`.** -/
theorem veluCurve_periodPair_eq (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    Affine.veluCurve z.periodPair.weierstrassCurve.toAffine (heckeKernelSubgroup ℓ z) =
      (heckeDivEll ℓ z).periodPair.weierstrassCurve := by
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set W := Λ.weierstrassCurve.toAffine
  set W' := Λ'.weierstrassCurve
  set Φ := heckeKernelSubgroup ℓ z
  symm
  refine Affine.eq_veluCurve_of_equation W Φ ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  set X := Affine.veluX W Φ
  set Y := Affine.veluY W Φ
  set f : W.FunctionField :=
    Y ^ 2 + algebraMap ℂ _ W'.a₁ * X * Y + algebraMap ℂ _ W'.a₃ * Y -
      (X ^ 3 + algebraMap ℂ _ W'.a₂ * X ^ 2 + algebraMap ℂ _ W'.a₄ * X + algebraMap ℂ _ W'.a₆)
  suffices hf : f = 0 by
    simpa [f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using
      sub_eq_zero.mp hf
  by_contra hf0
  have hfin := Place.finite_setOf_ord_pos W.isFunctionField f
  let pts : ℕ → Place ℂ W.FunctionField := fun n ↦
    (Affine.pointEquivDegreeOnePlace W (Λ.weierstrassPoint (((1 / (n + 2 : ℝ) : ℝ) : ℂ)))).1
  have hinj : Function.Injective pts := fun n m hnm ↦ by
    have hpt := (Affine.pointEquivDegreeOnePlace W).injective (Subtype.ext hnm)
    have hmem : ((1 / (n + 2 : ℝ) - 1 / (m + 2 : ℝ) : ℝ) : ℂ) ∈ Λ.lattice := by
      rw [Complex.ofReal_sub, ← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom,
        AddMonoidHom.mem_ker, map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
      exact sub_eq_zero.mpr hpt
    obtain ⟨a, b, hab⟩ := (mem_lattice_periodPair_iff z _).mp hmem
    have him := congrArg Complex.im hab
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero] at him
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp him.symm with ha | hz
      · exact Int.cast_eq_zero.mp ha
      · exact absurd hz z.im_pos.ne'
    rw [ha0, Int.cast_zero, zero_mul, zero_add] at hab
    have hrb : 1 / (n + 2 : ℝ) - 1 / (m + 2 : ℝ) = (b : ℝ) := by exact_mod_cast hab
    have hn1 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hm1 : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    have hn2 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hm2 : 1 / (m + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hb0 : b = 0 := by
      have hgt' : (-1 : ℤ) < b := by exact_mod_cast (by linarith : (-1 : ℝ) < (b : ℝ))
      have hlt' : b < (1 : ℤ) := by exact_mod_cast (by linarith : (b : ℝ) < 1)
      omega
    rw [hb0, Int.cast_zero, sub_eq_zero, one_div, one_div, inv_inj] at hrb
    exact_mod_cast (by linarith : (n : ℝ) = (m : ℝ))
  have hmem : Set.range pts ⊆ {P : Place ℂ W.FunctionField | 0 < P.ord f} := by
    rintro _ ⟨n, rfl⟩
    have hr0 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hr1 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hnot' : ((1 / (n + 2 : ℝ) : ℝ) : ℂ) ∉ Λ'.lattice :=
      real_notMem_lattice_heckeDivEll ℓ z hr0 hr1
    have hnotL : ((1 / (n + 2 : ℝ) : ℝ) : ℂ) ∉ Λ.lattice :=
      fun h ↦ hnot' (periodPair_lattice_le_heckeDivEll ℓ z h)
    set w : ℂ := ((1 / (n + 2 : ℝ) : ℝ) : ℂ)
    have hnotΦ : Affine.Point.equivBaseChangeSelf W (Λ.weierstrassPoint w) ∉ Φ := by
      intro hmem
      obtain ⟨k, hk⟩ := (heckeKernelEquiv ℓ z).surjective ⟨_, hmem⟩
      have hpt := (Affine.Point.equivBaseChangeSelf W).injective (congrArg Subtype.val hk)
      have hsub : ((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - w ∈ Λ.lattice := by
        rw [← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom, AddMonoidHom.mem_ker,
          map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
        exact sub_eq_zero.mpr hpt
      exact hnot' ((mem_lattice_heckeDivEll_iff ℓ z _).mpr
        ⟨k, neg_mem_iff.mp (by simpa using hsub)⟩)
    have hPw := Λ.weierstrassPoint_of_notMem hnotL
    have hns : W.Nonsingular (℘[Λ] w) (℘'[Λ] w / 2) := Λ.nonsingular_weierstrassP hnotL
    have hnotΦ' : Affine.Point.equivBaseChangeSelf W (.some (℘[Λ] w) (℘'[Λ] w / 2) hns) ∉ Φ := by
      rwa [← hPw]
    have hXlt := veluX_sub_veluImageX_lt_one W Φ hns hnotΦ'
    have hYlt := veluY_sub_veluImageY_lt_one W Φ hns hnotΦ'
    rw [← hPw] at hXlt hYlt
    have hx : veluImageX W Φ (Λ.weierstrassPoint w) = ℘[Λ'] w := by
      rw [veluImageX_def, weierstrassP_heckeDivEll ℓ z hnot']
      refine (Fintype.sum_equiv (heckeKernelEquiv ℓ z) _ _ fun k ↦ ?_).symm
      change ℘[Λ] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) - ℘[Λ] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) = _
      have heq_k : (heckeKernelEquiv ℓ z k).1 =
          Affine.Point.equivBaseChangeSelf W (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) :=
        rfl
      rw [heq_k, AddEquiv.symm_apply_apply, ← Λ.weierstrassPoint_add,
        Λ.weierstrassPoint_of_notMem (add_mul_div_ell_notMem_lattice ℓ z hnot' k),
        Affine.Point.xCoord_some, Affine.Point.xCoord_equivBaseChangeSelf]
      congr 1
      by_cases hk0 : k.1 = 0
      · simp [hk0, Λ.weierstrassP_zero]
      · have h2 : (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ Λ.lattice := fun hm ↦
          hk0 (congrArg Fin.val
            ((mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp (by simpa using hm)))
        rw [Λ.weierstrassPoint_of_notMem h2, Affine.Point.xCoord_some]
    have hy : veluImageY W Φ (Λ.weierstrassPoint w) = ℘'[Λ'] w / 2 := by
      rw [veluImageY_def, derivWeierstrassP_heckeDivEll ℓ z hnot']
      refine (Fintype.sum_equiv (heckeKernelEquiv ℓ z) _ _ fun k ↦ ?_).symm
      change ℘'[Λ] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2 -
          ℘'[Λ] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2 = _
      have heq_k : (heckeKernelEquiv ℓ z k).1 =
          Affine.Point.equivBaseChangeSelf W (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) :=
        rfl
      rw [heq_k, AddEquiv.symm_apply_apply, ← Λ.weierstrassPoint_add,
        Λ.weierstrassPoint_of_notMem (add_mul_div_ell_notMem_lattice ℓ z hnot' k),
        Affine.Point.yCoord_some, Affine.Point.yCoord_equivBaseChangeSelf]
      congr 1
      by_cases hk0 : k.1 = 0
      · simp [hk0, Λ.derivWeierstrassP_zero]
      · have h2 : (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ Λ.lattice := fun hm ↦
          hk0 (congrArg Fin.val
            ((mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp (by simpa using hm)))
        rw [Λ.weierstrassPoint_of_notMem h2, Affine.Point.yCoord_some]
    rw [hx] at hXlt; rw [hy] at hYlt
    have hdiff := valuation_equation_diff_lt_one hns W' hXlt hYlt
    have hzero : (℘'[Λ'] w / 2) ^ 2 + W'.a₁ * ℘[Λ'] w * (℘'[Λ'] w / 2) +
        W'.a₃ * (℘'[Λ'] w / 2) -
        (℘[Λ'] w ^ 3 + W'.a₂ * ℘[Λ'] w ^ 2 + W'.a₄ * ℘[Λ'] w + W'.a₆) = 0 :=
      sub_eq_zero.mpr
        ((WeierstrassCurve.Affine.equation_iff ..).mp (Λ'.equation_weierstrassP hnot'))
    rw [hzero, map_zero, sub_zero] at hdiff
    refine (Place.valuation_lt_one_iff_ord_pos (pts n) hf0).mp ?_
    have hpts : (pts n).valuation =
        (Affine.CoordinateRing.pointPlace hns.1).valuation W.FunctionField := by
      dsimp only [pts]
      rw [hPw, Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    rw [hpts]; exact hdiff
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hmem)

private lemma coe_modular_T_zpow_smul (r : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ r • z : ℍ) : ℂ) = (z : ℂ) + r := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, mul_smul, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd, ih]
    push_cast; ring
  | pred k ih =>
    have h : ModularGroup.T ^ (-(k : ℤ) - 1) = ModularGroup.T⁻¹ * ModularGroup.T ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    rw [h, mul_smul]
    have hTinv (w : ℍ) : ((ModularGroup.T⁻¹ • w : ℍ) : ℂ) = (w : ℂ) - 1 := by
      have h1 : (((ModularGroup.T * ModularGroup.T⁻¹) • w : ℍ) : ℂ) = (w : ℂ) := by simp
      rw [mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at h1
      simp only [Complex.ofReal_one] at h1
      linear_combination h1
    rw [hTinv, ih]; push_cast; ring

private lemma cast_baseChange_zero {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h)
        (0 : (W₁⁄ℂ).toAffine.Point) = 0 := by
  subst h; rfl

private lemma cast_baseChange_some {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) {x y : ℂ}
    (hns : (W₁⁄ℂ).toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h)
        (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

private lemma cast_equivBaseChangeSelf {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂)
    (R : W₁.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) h
        (Affine.Point.equivBaseChangeSelf W₁.toAffine R) =
      Affine.Point.equivBaseChangeSelf W₂.toAffine
        (cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R) := by
  subst h; rfl

private lemma cast_point_zero_C {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) (0 : W₁.toAffine.Point) =
      0 := by
  subst h; rfl

private lemma cast_point_some_C {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) {x y : ℂ}
    (hns : W₁.toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        (Affine.Point.some x y hns) = Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

/-- Every subgroup `Φ ≤ E_z(ℂ)` of prime order `ℓ` is carried to `heckeKernelSubgroup ℓ (γ • z)`
by a variable change coming from `γ ∈ SL₂(ℤ)` (either `γ = S` or `γ = T ^ r`). -/
theorem exists_sl2z_variableChange_heckeKernel {ℓ : ℕ} (hℓ : ℓ.Prime) (z : ℍ)
    (Φ : AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point) [Finite Φ]
    (hcard : Nat.card Φ = ℓ) :
    ∃ (γ : SL(2, ℤ)) (V : VariableChange ℂ)
      (hV : V • (γ • z).periodPair.weierstrassCurve = z.periodPair.weierstrassCurve),
      ∀ P : ((γ • z).periodPair.weierstrassCurve⁄ℂ).toAffine.Point,
        cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
          (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V).symm P) ∈
            Φ ↔
          P ∈ heckeKernelSubgroup ℓ (γ • z) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  -- Any nonzero element of a prime-order subgroup generates it.
  have h1lt : 1 < Nat.card Φ := hcard ▸ hℓ.one_lt
  obtain ⟨⟨Q₀, hQ₀_mem⟩, hQ₀_ne⟩ : ∃ Q : Φ, Q ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Unique Φ := ⟨⟨0⟩, hall⟩
    rw [Nat.card_unique] at h1lt
    omega
  have hQ₀_ne' : Q₀ ≠ 0 := fun h0 ↦ hQ₀_ne (Subtype.ext h0)
  have hΦ_gen : Φ = AddSubgroup.zmultiples Q₀ := by
    have hle : AddSubgroup.zmultiples Q₀ ≤ Φ := AddSubgroup.zmultiples_le.mpr hQ₀_mem
    have hkill : ℓ • Q₀ = 0 := by
      have := card_nsmul_eq_zero' (G := Φ) (x := ⟨Q₀, hQ₀_mem⟩)
      rw [hcard] at this
      exact congrArg Subtype.val this
    have hord : addOrderOf Q₀ = ℓ := by
      have hdvd : addOrderOf Q₀ ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
      rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hEq
      · have h0 := addOrderOf_nsmul_eq_zero Q₀
        rw [h1, one_nsmul] at h0
        exact absurd h0 hQ₀_ne'
      · exact hEq
    have hcard_z : Nat.card (AddSubgroup.zmultiples Q₀) = ℓ := by
      rw [Nat.card_zmultiples, hord]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard, hcard_z])).symm
  -- Express `P₀ := equivBaseChangeSelf⁻¹ Q₀` as `weierstrassPoint ((a z + b) / ℓ)`.
  set P₀ := (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine).symm Q₀
  have hP₀_eq : Q₀ = Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine P₀ :=
    ((Affine.Point.equivBaseChangeSelf _).apply_symm_apply Q₀).symm
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hQ₀_ne' (by rw [hP₀_eq, h0, map_zero])
  have hP₀_kill : ℓ • P₀ = 0 := by
    apply (Affine.Point.equivBaseChangeSelf _).injective
    rw [map_nsmul, map_zero, ← hP₀_eq]
    have := card_nsmul_eq_zero' (G := Φ) (x := ⟨Q₀, hQ₀_mem⟩)
    rw [hcard] at this; exact congrArg Subtype.val this
  obtain ⟨l, hl⟩ := z.periodPair.exists_weierstrassPoint_div_eq_of_nsmul_eq_zero ℓ hP₀_kill
  obtain ⟨a, b, hab⟩ := (mem_lattice_periodPair_iff z l.1).mp l.2
  -- Helper: two `ℓ`-torsion points generating the same `zmultiples` via an invertible multiplier.
  have hgen_of_mul {G : Type} [AddCommGroup G] (x y : G) (hy : ℓ • y = 0)
      (m : ℤ) (hm : ¬ (ℓ : ℤ) ∣ m) (hxy : m • y = x) :
      AddSubgroup.zmultiples x = AddSubgroup.zmultiples y := by
    have hcop : IsCoprime m (ℓ : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)).coprime_iff_not_dvd.mpr hm |>.symm
    obtain ⟨u, v, huv⟩ := hcop
    refine le_antisymm (AddSubgroup.zmultiples_le.mpr (hxy ▸ AddSubgroup.zsmul_mem_zmultiples y m))
      (AddSubgroup.zmultiples_le.mpr ?_)
    have hy_eq : u • x = y := by
      rw [← hxy, ← mul_zsmul]
      have : (u * m) • y = (1 - v * (ℓ : ℤ)) • y := by congr 1; linarith
      rw [this, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hy, zsmul_zero, neg_zero, add_zero]
    exact hy_eq ▸ AddSubgroup.zsmul_mem_zmultiples x u
  by_cases ha : (ℓ : ℤ) ∣ a
  · -- Case 1: `ℓ ∣ a`, so `P₀ = weierstrassPoint (b / ℓ)` with `ℓ ∤ b`; take `γ = S`.
    obtain ⟨k, rfl⟩ := ha
    have hP₀_b : P₀ = z.periodPair.weierstrassPoint ((b : ℂ) / (ℓ : ℂ)) := by
      rw [← hl, hab]
      have hdiff : ((ℓ * k : ℤ) * (z : ℂ) + (b : ℂ)) / (ℓ : ℂ) - (b : ℂ) / (ℓ : ℂ) ∈
          z.periodPair.lattice := by
        refine (mem_lattice_periodPair_iff z _).mpr ⟨k, 0, ?_⟩
        push_cast; field_simp [hℓC]; ring
      have hsub := z.periodPair.weierstrassPoint_eq_zero_iff.mpr hdiff
      rw [← z.periodPair.weierstrassPointHom_apply, map_sub, z.periodPair.weierstrassPointHom_apply,
        z.periodPair.weierstrassPointHom_apply] at hsub
      exact sub_eq_zero.mp hsub
    have hb_ndvd : ¬ (ℓ : ℤ) ∣ b := by
      rintro ⟨m, rfl⟩
      apply hP₀_ne
      rw [hP₀_b, z.periodPair.weierstrassPoint_eq_zero_iff]
      refine (mem_lattice_periodPair_iff z _).mpr ⟨0, m, ?_⟩
      push_cast; field_simp [hℓC]; ring
    have hP₀_mul : b • z.periodPair.weierstrassPoint (1 / (ℓ : ℂ)) = P₀ := by
      rw [hP₀_b, ← z.periodPair.weierstrassPointHom_apply, ← map_zsmul,
        z.periodPair.weierstrassPointHom_apply]
      congr 1; rw [zsmul_eq_mul, mul_one_div]
    have h1_kill : ℓ • z.periodPair.weierstrassPoint (1 / (ℓ : ℂ)) = 0 := by
      rw [z.periodPair.nsmul_weierstrassPoint_eq_zero_iff]
      refine (mem_lattice_periodPair_iff z _).mpr ⟨0, 1, ?_⟩
      simp [nsmul_eq_mul]
    have hΦ_1 : Φ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
        z.periodPair.weierstrassCurve.toAffine (z.periodPair.weierstrassPoint (1 / (ℓ : ℂ)))) := by
      rw [hΦ_gen, hP₀_eq]
      exact hgen_of_mul _ _ (by rw [← map_nsmul, h1_kill, map_zero]) b hb_ndvd
        (by rw [← map_zsmul, hP₀_mul])
    -- Now apply `γ = ModularGroup.S`: `Λ_{S z} = z⁻¹ Λ_z`, so `Λ_z = z Λ_{S z}`.
    let γ : SL(2, ℤ) := ModularGroup.S
    let c : ℂˣ := Units.mk0 (z : ℂ) z.ne_zero
    have hlatS : z.periodPair.lattice = (c • (γ • z).periodPair).lattice := by
      have hS := UpperHalfPlane.lattice_periodPair_smul γ z
      have hden : UpperHalfPlane.denom γ z = (z : ℂ) := by
        simp [γ, UpperHalfPlane.denom, ModularGroup.S]
      have hunit : Units.mk0 (UpperHalfPlane.denom γ z) (UpperHalfPlane.denom_ne_zero γ z) = c :=
        Units.ext hden
      rw [hunit] at hS
      rw [PeriodPair.lattice_smul_eq_of_lattice_eq c hS, smul_inv_smul]
    let V : VariableChange ℂ := ⟨c, 0, 0, 0⟩
    have hV : V • (γ • z).periodPair.weierstrassCurve = z.periodPair.weierstrassCurve :=
      (PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hlatS).symm
    refine ⟨γ, V, hV, fun P ↦ ?_⟩
    set P' := (Affine.Point.equivBaseChangeSelf (γ • z).periodPair.weierstrassCurve.toAffine).symm P
    have hP : P = Affine.Point.equivBaseChangeSelf _ P' :=
      ((Affine.Point.equivBaseChangeSelf _).apply_symm_apply P).symm
    have hmap : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
          (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V).symm P) =
        Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
          ((PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P') := by
      rw [hP]
      cases P' with
      | zero =>
        rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero,
          cast_baseChange_zero hV]
      | some x y hxy =>
        rw [Affine.Point.equivBaseChangeSelf_some,
          WeierstrassCurve.pointEquivVariableChange_symm_some, cast_baseChange_some hV]
        have hVbc : V.baseChange ℂ = V := VariableChange.map_id V
        have hVinv_u : ((V.baseChange ℂ)⁻¹.u : ℂ) = (c : ℂ)⁻¹ := by
          rw [hVbc]; simp [V, VariableChange.inv_def]
        have hVinv_r : (V.baseChange ℂ)⁻¹.r = 0 := by
          rw [hVbc]; simp [V, VariableChange.inv_def]
        have hVinv_s : (V.baseChange ℂ)⁻¹.s = 0 := by
          rw [hVbc]; simp [V, VariableChange.inv_def]
        have hVinv_t : (V.baseChange ℂ)⁻¹.t = 0 := by
          rw [hVbc]; simp [V, VariableChange.inv_def]
        set x₁ := (c : ℂ)⁻¹ ^ 2 * x
        set y₁ := (c : ℂ)⁻¹ ^ 3 * y
        have hns1 : z.periodPair.weierstrassCurve.toAffine.Nonsingular x₁ y₁ := by
          have h1 : (V • (γ • z).periodPair.weierstrassCurve).toAffine.Nonsingular x₁ y₁ := by
            have := (Affine.variableChange_nonsingular (V • (γ • z).periodPair.weierstrassCurve)
              V⁻¹ x y).mpr (by simpa [inv_smul_smul] using hxy)
            simpa [V, VariableChange.inv_def, x₁, y₁] using this
          rwa [← hV]
        have hsymm : (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm (.some x y hxy) =
            .some x₁ y₁ hns1 := by
          rw [AddEquiv.symm_apply_eq]
          exact (PeriodPair.pointAddEquivOfLatticeEq_some hlatS hns1 hxy
            (by dsimp only [x₁]; field_simp [c.ne_zero])
            (by dsimp only [y₁]; field_simp [c.ne_zero])).symm
        rw [hsymm, Affine.Point.equivBaseChangeSelf_some, Affine.Point.some.injEq]
        simp [hVinv_u, hVinv_r, hVinv_s, hVinv_t, x₁, y₁]
    rw [hmap, hΦ_1, hP]
    have hgen_img : (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm
        ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))) =
        -(z.periodPair.weierstrassPoint (1 / (ℓ : ℂ))) := by
      rw [PeriodPair.pointAddEquivOfLatticeEq_symm_weierstrassPoint]
      have hSz : ((γ • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
        simpa [γ, neg_div, one_div] using
          congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)
      have harg : (c : ℂ) * (((γ • z : ℍ) : ℂ) / (ℓ : ℂ)) = -(1 / (ℓ : ℂ)) := by
        rw [hSz]; change (z : ℂ) * (-(z : ℂ)⁻¹ / (ℓ : ℂ)) = -(1 / (ℓ : ℂ))
        field_simp [z.ne_zero, hℓC]
      rw [harg, ← z.periodPair.weierstrassPointHom_apply, map_neg,
        z.periodPair.weierstrassPointHom_apply]
    constructor
    · intro hmem
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : n • z.periodPair.weierstrassPoint (1 / (ℓ : ℂ)) =
          (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P' := by
        apply (Affine.Point.equivBaseChangeSelf _).injective
        rw [map_zsmul]; exact hn
      have h2 : (-n) •
          ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))) = P' := by
        apply (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm.injective
        rw [map_zsmul, hgen_img, smul_neg, neg_zsmul, neg_neg, h1]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by rw [← map_zsmul, h2]⟩
    · intro hmem
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : n • ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))) = P' := by
        apply (Affine.Point.equivBaseChangeSelf _).injective
        rw [map_zsmul]; exact hn
      have h2 : (-n) • z.periodPair.weierstrassPoint (1 / (ℓ : ℂ)) =
          (PeriodPair.pointAddEquivOfLatticeEq hlatS).symm P' := by
        rw [← h1, map_zsmul, hgen_img, smul_neg, neg_zsmul]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by rw [← map_zsmul, h2]⟩
  · -- Case 2: `ℓ ∤ a`, pick `r : ℤ` with `a * r ≡ b (mod ℓ)` and take `γ = T ^ r`, `V = 1`.
    have haZ : (a : ZMod ℓ) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let rZ : ZMod ℓ := (a : ZMod ℓ)⁻¹ * (b : ZMod ℓ)
    let r : ℤ := (rZ.val : ℤ)
    have har : (ℓ : ℤ) ∣ a * r - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, r, Int.cast_natCast, ZMod.natCast_zmod_val, rZ]
      rw [← mul_assoc, mul_inv_cancel₀ haZ, one_mul, sub_self]
    let γ : SL(2, ℤ) := ModularGroup.T ^ r
    have hlatT : (γ • z).periodPair.lattice = z.periodPair.lattice := by
      ext w
      rw [mem_lattice_periodPair_iff, mem_lattice_periodPair_iff, coe_modular_T_zpow_smul]
      constructor
      · rintro ⟨m, n, rfl⟩; exact ⟨m, m * r + n, by push_cast; ring⟩
      · rintro ⟨m, n, rfl⟩; exact ⟨m, n - m * r, by push_cast; ring⟩
    have hV : (1 : VariableChange ℂ) • (γ • z).periodPair.weierstrassCurve =
        z.periodPair.weierstrassCurve := by
      rw [one_smul]; exact PeriodPair.weierstrassCurve_eq_of_lattice_eq hlatT
    refine ⟨γ, 1, hV, fun P ↦ ?_⟩
    have hV' : (γ • z).periodPair.weierstrassCurve = z.periodPair.weierstrassCurve :=
      PeriodPair.weierstrassCurve_eq_of_lattice_eq hlatT
    have hP_cast : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV)
        (((γ • z).periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ 1).symm P) =
        cast (congrArg (fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV') P := by
      cases P with
      | zero =>
        rw [← Affine.Point.zero_def, map_zero, cast_baseChange_zero hV, cast_baseChange_zero hV']
      | some x y hxy =>
        rw [WeierstrassCurve.pointEquivVariableChange_symm_some, cast_baseChange_some hV,
          cast_baseChange_some hV', Affine.Point.some.injEq]
        have h1bc : (1 : VariableChange ℂ).baseChange ℂ = 1 := VariableChange.map_id 1
        rw [h1bc, inv_one]
        simp [VariableChange.one_def]
    rw [hP_cast]
    -- Show `cast hV' (weierstrassPoint_{γ z} ((γ z)/ℓ)) = weierstrassPoint_z ((z + r)/ℓ)`.
    have hpt_eq : cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV')
        ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))) =
        z.periodPair.weierstrassPoint (((z : ℂ) + r) / (ℓ : ℂ)) := by
      have hlat1 : (γ • z).periodPair.lattice = ((1 : ℂˣ) • z.periodPair).lattice := by
        simpa using hlatT
      have h := PeriodPair.pointAddEquivOfLatticeEq_weierstrassPoint hlat1
        (((z : ℂ) + r) / (ℓ : ℂ))
      rw [Units.val_one, one_mul] at h
      conv_lhs at h => rw [← coe_modular_T_zpow_smul r z]
      rw [← h]
      generalize (γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ)) = R
      cases R with
      | zero => rw [← Affine.Point.zero_def, cast_point_zero_C hV', map_zero]
      | some rx ry hr =>
        rw [cast_point_some_C hV']
        exact (PeriodPair.pointAddEquivOfLatticeEq_some hlat1 hr (hV' ▸ hr)
          (by simp) (by simp)).symm
    have hmul_P₀ : a • z.periodPair.weierstrassPoint (((z : ℂ) + r) / (ℓ : ℂ)) = P₀ := by
      rw [← hl, hab, ← z.periodPair.weierstrassPointHom_apply, ← map_zsmul,
        z.periodPair.weierstrassPointHom_apply]
      obtain ⟨q, hq⟩ := har
      have hdiff : (a : ℤ) • (((z : ℂ) + r) / (ℓ : ℂ)) -
          ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (ℓ : ℂ) ∈ z.periodPair.lattice := by
        refine (mem_lattice_periodPair_iff z _).mpr ⟨0, q, ?_⟩
        have hqC : (a : ℂ) * (r : ℂ) - (b : ℂ) = (ℓ : ℂ) * (q : ℂ) := by exact_mod_cast hq
        simp only [zsmul_eq_mul, Int.cast_zero, zero_mul, zero_add]
        field_simp [hℓC]; linear_combination hqC
      have hsub := z.periodPair.weierstrassPoint_eq_zero_iff.mpr hdiff
      rw [← z.periodPair.weierstrassPointHom_apply, map_sub, z.periodPair.weierstrassPointHom_apply,
        z.periodPair.weierstrassPointHom_apply] at hsub
      exact sub_eq_zero.mp hsub
    have hkill_zr : ℓ • z.periodPair.weierstrassPoint (((z : ℂ) + r) / (ℓ : ℂ)) = 0 := by
      rw [z.periodPair.nsmul_weierstrassPoint_eq_zero_iff]
      refine (mem_lattice_periodPair_iff z _).mpr ⟨1, r, ?_⟩
      simp [nsmul_eq_mul, mul_div_cancel₀ _ hℓC]
    have hΦ_zr : Φ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
        z.periodPair.weierstrassCurve.toAffine
          (z.periodPair.weierstrassPoint (((z : ℂ) + r) / (ℓ : ℂ)))) := by
      rw [hΦ_gen, hP₀_eq]
      exact hgen_of_mul _ _ (by rw [← map_nsmul, hkill_zr, map_zero]) a ha
        (by rw [← map_zsmul, hmul_P₀])
    let eC : ((γ • z).periodPair.weierstrassCurve⁄ℂ).toAffine.Point ≃+
        (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point :=
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV'
    have hgen_eC : eC (Affine.Point.equivBaseChangeSelf _
          ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ)))) =
        Affine.Point.equivBaseChangeSelf _
          (z.periodPair.weierstrassPoint (((z : ℂ) + r) / (ℓ : ℂ))) := by
      rw [← hpt_eq]
      exact cast_equivBaseChangeSelf hV' _
    rw [hΦ_zr]
    change eC P ∈ AddSubgroup.zmultiples _ ↔ P ∈ AddSubgroup.zmultiples _
    rw [← hgen_eC]
    constructor
    · rintro ⟨n, hn⟩
      change n • eC _ = eC P at hn
      refine ⟨n, eC.injective ?_⟩
      rw [map_zsmul]; exact hn
    · rintro ⟨n, hn⟩
      change n • _ = P at hn
      refine ⟨n, ?_⟩
      change n • eC _ = eC P
      rw [← map_zsmul, hn]

/-- **The complex modular equation for Vélu quotients**: for any elliptic curve `W / ℂ`, prime `ℓ`,
and subgroup `Φ ≤ W(ℂ)` of order `ℓ`, `Φ_ℓ(j(W), j(W / Φ)) = 0`. -/
theorem eval_modularPolynomial_velu_complex {ℓ : ℕ} (hℓ : ℓ.Prime) (W : WeierstrassCurve ℂ)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄ℂ).toAffine.Point) [Finite Φ] (hcard : Nat.card Φ = ℓ) :
    Polynomial.eval₂ (Polynomial.aeval W.j).toRingHom (Affine.veluCurve W.toAffine Φ).j
      (modularPolynomial ℓ hℓ) = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨z, V₀, hV₀⟩ := W.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  let e₀ := z.periodPair.weierstrassCurve.toAffine.pointEquivVariableChange ℂ V₀
  let eC₀ : ((V₀ • z.periodPair.weierstrassCurve)⁄ℂ).toAffine.Point ≃+ (W⁄ℂ).toAffine.Point :=
    AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ (E⁄ℂ).toAffine.Point) hV₀
  let Φ₀ : AddSubgroup (z.periodPair.weierstrassCurve⁄ℂ).toAffine.Point :=
    Φ.comap (eC₀.toAddMonoidHom.comp e₀.symm.toAddMonoidHom)
  have hΦ₀_equiv : Φ₀ ≃+ Φ :=
    AddEquiv.ofBijective
      ({ toFun := fun P ↦ ⟨eC₀ (e₀.symm P.1), P.2⟩
         map_zero' := Subtype.ext (by simp)
         map_add' := fun P₁ P₂ ↦ Subtype.ext (by simp) } : Φ₀ →+ Φ)
      ⟨fun P₁ P₂ h ↦ Subtype.ext (e₀.symm.injective (eC₀.injective (congrArg Subtype.val h))),
        fun Q ↦ ⟨⟨e₀ (eC₀.symm Q.1), by simp [Φ₀]⟩, Subtype.ext (by simp)⟩⟩
  have : Finite Φ₀ := Finite.of_equiv Φ hΦ₀_equiv.symm.toEquiv
  have hcard₀ : Nat.card Φ₀ = ℓ := (Nat.card_congr hΦ₀_equiv.toEquiv).trans hcard
  have hj₁ : (Affine.veluCurve W.toAffine Φ).j =
      (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine Φ₀).j :=
    veluCurve_j_eq_of_variableChange V₀ hV₀ Φ₀ Φ (fun _ ↦ Iff.rfl)
  obtain ⟨γ, V₁, hV₁, hΦ₁⟩ := exists_sl2z_variableChange_heckeKernel hℓ z Φ₀ hcard₀
  have hj₂ : (Affine.veluCurve z.periodPair.weierstrassCurve.toAffine Φ₀).j =
      (Affine.veluCurve (γ • z).periodPair.weierstrassCurve.toAffine
        (heckeKernelSubgroup ℓ (γ • z))).j :=
    veluCurve_j_eq_of_variableChange V₁ hV₁ (heckeKernelSubgroup ℓ (γ • z)) Φ₀ hΦ₁
  have hW_j : W.j = ModularForm.j (γ • z) := by
    calc W.j = (V₀ • z.periodPair.weierstrassCurve).j := j_congr hV₀.symm
      _ = z.periodPair.weierstrassCurve.j := WeierstrassCurve.variableChange_j _ V₀
      _ = ModularForm.j z := UpperHalfPlane.weierstrassCurve_j_periodPair z
      _ = ModularForm.j (γ • z) := (ModularForm.j_smul_SL2Z γ z).symm
  have hV_j : (Affine.veluCurve W.toAffine Φ).j =
      ModularForm.j (FixedDetMatrices.toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero)
        (shiftRep ℓ ⟨0, hℓ.pos⟩) • (γ • z)) := by
    calc (Affine.veluCurve W.toAffine Φ).j
        = (Affine.veluCurve (γ • z).periodPair.weierstrassCurve.toAffine
            (heckeKernelSubgroup ℓ (γ • z))).j := hj₁.trans hj₂
      _ = (heckeDivEll ℓ (γ • z)).periodPair.weierstrassCurve.j :=
          j_congr (veluCurve_periodPair_eq ℓ (γ • z))
      _ = ModularForm.j (heckeDivEll ℓ (γ • z)) :=
          UpperHalfPlane.weierstrassCurve_j_periodPair _
      _ = ModularForm.j (FixedDetMatrices.toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero)
            (shiftRep ℓ ⟨0, hℓ.pos⟩) • (γ • z)) := by
          congr 1; apply UpperHalfPlane.ext
          rw [coe_heckeDivEll, coe_toGLReal_shiftRep_smul]; simp
  have hprim : TauCeti.IsPrimitive (shiftRep ℓ ⟨0, hℓ.pos⟩).1 := by
    classical
    have hmem : shiftRep ℓ ⟨0, hℓ.pos⟩ ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
      rw [primitiveReps_prime_eq hℓ]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact (FixedDetMatrices.mem_primitiveReps.mp hmem).2
  rw [hW_j, hV_j]
  exact eval_modularPolynomial_of_isPrimitive hℓ hprim (γ • z)

end ComplexVelu

/-! ### Section 3: Algebraic Transport and Complex Embeddings of `Y1FunctionField ℚ L` -/

section AlgebraicTransport

/-- **Algebraic modular equation for Vélu quotients**: over any field `K` admitting a complex
embedding `ι : K →+* ℂ`, any elliptic curve `W / K` and subgroup `Φ ≤ W(K)` of prime order `ℓ`
satisfy `Φ_ℓ(j(W), j(W / Φ)) = 0`. -/
theorem eval_modularPolynomial_velu_of_ringHom_complex {K : Type*} [Field K] [DecidableEq K]
    (ι : K →+* ℂ) {ℓ : ℕ} (hℓ : ℓ.Prime) (W : WeierstrassCurve K) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] (hcard : Nat.card Φ = ℓ) :
    Polynomial.eval₂ (Polynomial.aeval (R := ℤ) W.j).toRingHom (Affine.veluCurve W.toAffine Φ).j
      (modularPolynomial ℓ hℓ) = 0 := by
  apply ι.injective
  rw [map_zero, Polynomial.hom_eval₂]
  have hcomp : ι.comp (Polynomial.aeval (R := ℤ) W.j).toRingHom =
      (Polynomial.aeval (R := ℤ) (W.map ι).j).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n; simp
    · simp [WeierstrassCurve.map_j]
  rw [hcomp, veluCurve_j_map_of_ringHom W ι Φ]
  exact eval_modularPolynomial_velu_complex hℓ (W.map ι) (subgroupMapAlong W ι Φ)
    ((natCard_subgroupMapAlong W ι Φ).trans hcard)

/-- There exists a complex number transcendental over `ℚ`. -/
private theorem exists_transcendental_rat_complex : ∃ z : ℂ, Transcendental ℚ z := by
  by_contra hall
  push Not at hall
  have : Algebra.IsAlgebraic ℚ ℂ := ⟨fun z ↦ not_not.mp (hall z)⟩
  have hle : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
    calc Cardinal.mk ℂ ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
          Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
      _ ≤ Cardinal.aleph0 := max_le (Cardinal.mk_le_aleph0) le_rfl
  exact not_lt.mpr hle (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm)

/-- **Complex embedding of algebraic extensions of `Y1FunctionField ℚ L`**: for any `L ≥ 4` and any
algebraic field extension `K / Y1FunctionField ℚ L`, there exists a ring homomorphism `K →+* ℂ`. -/
theorem exists_ringHom_complex_of_isAlgebraic_y1FunctionField (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (K : Type*) [Field K] [Algebra (Y1FunctionField ℚ L) K]
    [Algebra.IsAlgebraic (Y1FunctionField ℚ L) K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨z, hz⟩ := exists_transcendental_rat_complex
  -- Embed `RatFunc ℚ →+* ℂ` sending `X ↦ z`.
  have hpoly_inj : Function.Injective (Polynomial.aeval z : ℚ[X] →ₐ[ℚ] ℂ) := by
    intro p q hpq
    by_contra hne
    have hsub : Polynomial.aeval z (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact hz ⟨p - q, sub_ne_zero.mpr hne, hsub⟩
  let ιRat : RatFunc ℚ →+* ℂ := IsFractionRing.lift hpoly_inj
  -- Install the `RatFunc ℚ`-algebra structure on `Y1FunctionField ℚ L` and `K`.
  let φQ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_of_ringHom_complex φQ L h4
  let jAlg := y1JRatFuncHom φQ L h4
  let jHom : RatFunc ℚ →+* Y1FunctionField ℚ L :=
    @AlgHom.toRingHom ℚ (RatFunc ℚ) (Y1FunctionField ℚ L) _ _ _
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ jAlg
  let _ : Algebra (RatFunc ℚ) (Y1FunctionField ℚ L) := jHom.toAlgebra
  have : FiniteDimensional (RatFunc ℚ) (Y1FunctionField ℚ L) :=
    finiteDimensional_y1FunctionField_ratFunc φQ L h4
  have : Algebra.IsAlgebraic (RatFunc ℚ) (Y1FunctionField ℚ L) := Algebra.IsAlgebraic.of_finite _ _
  let _ : Algebra (RatFunc ℚ) K := ((algebraMap (Y1FunctionField ℚ L) K).comp jHom).toAlgebra
  have : IsScalarTower (RatFunc ℚ) (Y1FunctionField ℚ L) K :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.IsAlgebraic (RatFunc ℚ) K :=
    Algebra.IsAlgebraic.trans (RatFunc ℚ) (Y1FunctionField ℚ L) K
  let _ : Algebra (RatFunc ℚ) ℂ := ιRat.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := RatFunc ℚ) (S := K) (M := ℂ)).toRingHom⟩

end AlgebraicTransport

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
