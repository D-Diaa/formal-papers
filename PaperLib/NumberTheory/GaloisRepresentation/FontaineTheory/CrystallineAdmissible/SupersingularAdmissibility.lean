/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.LowRankAdmissibility

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Rank-2 Irreducible Supersingular Admissibility over $\mathbb{Q}_p$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines the
canonical rank-2 irreducible supersingular filtered $\varphi$-module `supersingularModule p u r`
over $\mathbb{Q}_p$ (with $\varphi^2 = -u p^{2r+1}$ and Hodge–Tate weights $\{r, r + 1\}$) for
every prime $p$, every unit $u \in \mathbb{Z}_p^\times$, and every shift $r \in \mathbb{Z}$,
and proves:

1. `isWeaklyAdmissible_supersingularModule`: it is weakly admissible and has **no** 1-dimensional
   $\varphi$-stable subspace.
2. `isAdmissibleModule_supersingularModule_padic`: it is **unconditionally admissible** over both
   `PaperLib.Period.Bmax p` and `Iwasawa.Bcris p`, via an explicit Lubin–Tate period construction
   in $A_{\inf}$ and $A_{\max}$.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors
open PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
open PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor
open PaperLib.NumberTheory.FontaineTheory.LowRankAdmissibility

namespace PaperLib.NumberTheory.FontaineTheory.SupersingularAdmissibility

section PadicHelpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma padic_addValuation_isSigmaInvariant :
    (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
  fun _ ↦ rfl

private lemma intVal_padic_eq {x : ℚ_[p]} (hx : x ≠ 0) :
    (Padic.addValuation (p := p)).intVal x = x.valuation := by
  change (Padic.addValuation x).untopD 0 = x.valuation
  rw [Padic.addValuation.apply hx]; rfl

private lemma padic_valuation_neg {x : ℚ_[p]} (hx : x ≠ 0) : (-x).valuation = x.valuation := by
  have h1 := Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx)
  have h2 := Padic.norm_eq_zpow_neg_valuation hx
  rw [norm_neg, h2] at h1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have heq := zpow_right_injective₀ (by positivity) hp1.ne' h1
  omega

private lemma padic_unit_valuation (u : ℤ_[p]ˣ) :
    (algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])).valuation = 0 := by
  have hu_norm : ‖algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  have hu_ne : algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hn := Padic.norm_eq_zpow_neg_valuation hu_ne
  rw [hu_norm] at hn
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have heq := zpow_right_injective₀ (by positivity) hp1.ne'
    (by simpa [zpow_zero] using hn.symm :
      (p : ℝ) ^ (-(algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])).valuation) = (p : ℝ) ^ (0 : ℤ))
  omega

private lemma padic_p_zpow_valuation (n : ℤ) : ((p : ℚ_[p]) ^ n).valuation = n := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hn := Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero n hp_ne)
  rw [norm_zpow, Padic.norm_p, inv_zpow'] at hn
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have heq := zpow_right_injective₀ (by positivity) hp1.ne' hn
  omega

end PadicHelpers

/-- Canonical rank-2 supersingular filtered $\varphi$-module over $\mathbb{Q}_p$ with weights
$\{r, r + 1\}$ and Frobenius $\varphi(e_0) = p^r e_1$, $\varphi(e_1) = -u p^{r+1} e_0$ (so
$\varphi^2 = -u p^{2r+1} \mathrm{id}$ and $\det \varphi = u p^{2r+1}$). -/
@[expose] def supersingularModule (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (r : ℤ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    let uq : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])
    let hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let hu_ne : uq ≠ 0 := fun h0 ↦ u.ne_zero (Subtype.ext h0)
    { toFun := fun v ↦ ![-uq * (p : ℚ_[p]) ^ (r + 1) * v 1, (p : ℚ_[p]) ^ r * v 0]
      invFun := fun v ↦ ![(p : ℚ_[p]) ^ (-r) * v 1,
        -(uq⁻¹ * (p : ℚ_[p]) ^ (-(r + 1)) * v 0)]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one]
        · rw [← mul_assoc, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, one_mul]
        · calc -(uq⁻¹ * (p : ℚ_[p]) ^ (-(r + 1)) * (-uq * (p : ℚ_[p]) ^ (r + 1) * v 1))
              = (uq⁻¹ * uq) * ((p : ℚ_[p]) ^ (-(r + 1)) * (p : ℚ_[p]) ^ (r + 1)) * v 1 := by ring
            _ = v 1 := by
                rw [inv_mul_cancel₀ hu_ne, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, one_mul,
                  one_mul]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one]
        · calc -uq * (p : ℚ_[p]) ^ (r + 1) * -(uq⁻¹ * (p : ℚ_[p]) ^ (-(r + 1)) * v 0)
              = (uq * uq⁻¹) * ((p : ℚ_[p]) ^ (r + 1) * (p : ℚ_[p]) ^ (-(r + 1))) * v 0 := by ring
            _ = v 0 := by
                rw [mul_inv_cancel₀ hu_ne, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, one_mul,
                  one_mul]
        · rw [← mul_assoc, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, one_mul]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  monodromy := 0
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by simp only [LinearMap.zero_apply, map_zero, smul_zero]
  filtration i :=
    if i ≤ r then ⊤
    else if i = r + 1 then
      Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p])}
    else ⊥
  filtration_exhaustiveSeparatedDecreasing := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ r
      · simp only [hj, hij.trans hj, ↓reduceIte]; exact le_rfl
      · by_cases hi : i ≤ r
        · simp only [hi, ↓reduceIte]; exact le_top
        · simp only [hi, hj, ↓reduceIte]
          by_cases hj1 : j = r + 1
          · simp only [hj1, show i = r + 1 by omega, ↓reduceIte]; exact le_rfl
          · simp only [hj1, ↓reduceIte]; exact bot_le
    · exact eq_top_iff.mpr (le_iSup_of_le r (by simp))
    · exact eq_bot_iff.mpr (iInf_le_of_le (r + 2) (by
        simp [show ¬(r + 2 ≤ r) by omega, show ¬(r + 2 = r + 1) by omega]))

@[simp]
lemma supersingularModule_filtration (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (r i : ℤ) :
    (supersingularModule p u r).filtration i =
      if i ≤ r then ⊤
      else if i = r + 1 then
        Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p])}
      else ⊥ := rfl

section SupersingularProofs

variable {p : ℕ} [hp : Fact p.Prime]

private lemma supersingularModule_frobenius_apply (u : ℤ_[p]ˣ) (r : ℤ) (v : Fin 2 → ℚ_[p]) :
    (supersingularModule p u r).frobenius v =
      ![-(algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])) * (p : ℚ_[p]) ^ (r + 1) * v 1,
        (p : ℚ_[p]) ^ r * v 0] := rfl

/-- The supersingular module is weakly admissible and has **no** 1-dimensional $\varphi$-stable
subspace (hence no rank-1 weakly admissible subobject). -/
theorem isWeaklyAdmissible_supersingularModule (u : ℤ_[p]ˣ) (r : ℤ) :
    (supersingularModule p u r).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      ∀ L : Submodule ℚ_[p] (Fin 2 → ℚ_[p]),
        (supersingularModule p u r).IsPhiNStable L → Module.finrank ℚ_[p] L ≠ 1 := by
  let uq : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu_ne : uq ≠ 0 := fun h0 ↦ u.ne_zero (Subtype.ext h0)
  have hphi_smul : ∀ (a : ℚ_[p]) (x : Fin 2 → ℚ_[p]),
      (supersingularModule p u r).frobenius (a • x) =
        a • (supersingularModule p u r).frobenius x :=
    fun a x ↦ (supersingularModule p u r).frobenius.map_smulₛₗ a x
  have hno_eig : ∀ L : Submodule ℚ_[p] (Fin 2 → ℚ_[p]),
      (supersingularModule p u r).IsPhiNStable L → Module.finrank ℚ_[p] L ≠ 1 := by
    intro L hL hL1
    let bL := (Module.finBasis ℚ_[p] L).reindex (finCongr hL1)
    let v : Fin 2 → ℚ_[p] := (bL 0).1
    have hv_ne : v ≠ 0 := fun h0 ↦ bL.ne_zero 0 (Subtype.ext h0)
    have hfv_mem : (supersingularModule p u r).frobenius v ∈ L := hL.1 v (bL 0).2
    let lam : ℚ_[p] := bL.repr ⟨_, hfv_mem⟩ 0
    have hfv : (supersingularModule p u r).frobenius v = lam • v := by
      have h := bL.sum_repr ⟨(supersingularModule p u r).frobenius v, hfv_mem⟩
      simpa [lam, v] using congrArg Subtype.val h.symm
    have hfv2 : (supersingularModule p u r).frobenius ((supersingularModule p u r).frobenius v) =
        (lam ^ 2) • v := by
      rw [hfv, hphi_smul, hfv, smul_smul, sq]
    have hsq_eq : (supersingularModule p u r).frobenius ((supersingularModule p u r).frobenius v) =
        (-uq * (p : ℚ_[p]) ^ (2 * r + 1)) • v := by
      have hp_pow : (p : ℚ_[p]) ^ (2 * r + 1) = (p : ℚ_[p]) ^ (r + 1) * (p : ℚ_[p]) ^ r := by
        rw [← zpow_add₀ hp_ne]; congr 1; ring
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, supersingularModule_frobenius_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, uq, hp_pow] <;>
        ring
    have hlam2 : lam ^ 2 = -uq * (p : ℚ_[p]) ^ (2 * r + 1) := by
      have h0 : (lam ^ 2 - (-uq * (p : ℚ_[p]) ^ (2 * r + 1))) • v = 0 := by
        rw [sub_smul, ← hfv2, ← hsq_eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide)] at hlam2
      exact mul_ne_zero (neg_ne_zero.mpr hu_ne) (zpow_ne_zero _ hp_ne) hlam2.symm
    have hval := congrArg Padic.valuation hlam2
    rw [sq, Padic.valuation_mul hlam_ne hlam_ne,
      Padic.valuation_mul (neg_ne_zero.mpr hu_ne) (zpow_ne_zero _ hp_ne),
      padic_valuation_neg hu_ne, padic_unit_valuation u, padic_p_zpow_valuation (2 * r + 1),
      zero_add] at hval
    omega
  -- Compute `t_H = 2r + 1 = t_N` and check every stable subobject (`dim ∈ {0, 2}`).
  let e : Module.Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p]) := Pi.basisFun ℚ_[p] (Fin 2)
  have hH : (supersingularModule p u r).hodgeEndpoint = 2 * r + 1 := by
    let bK := e.baseChange ℚ_[p]
    let rwts : Fin 2 → ℤ := ![r, r + 1]
    have hbad : Submodule.IsAdaptedZBasis (supersingularModule p u r).filtration bK rwts :=
      fun i ↦ by
        change (if i ≤ r then ⊤ else if i = r + 1 then
            Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p])}
          else ⊥) = Submodule.span ℚ_[p] (bK '' { s | i ≤ rwts s })
        by_cases hi : i ≤ r
        · simp only [hi, ↓reduceIte]
          have : bK '' { s : Fin 2 | i ≤ rwts s } = Set.range bK := by
            ext x; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_range]
            constructor
            · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
            · rintro ⟨s, rfl⟩; refine ⟨s, ?_, rfl⟩
              fin_cases s <;> dsimp [rwts] <;> omega
          rw [this, bK.span_eq]
        · simp only [hi, ↓reduceIte]
          by_cases hi1 : i = r + 1
          · subst hi1; simp only [↓reduceIte]
            have : bK '' { s : Fin 2 | r + 1 ≤ rwts s } =
                {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p])} := by
              ext x; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_singleton_iff]
              constructor
              · rintro ⟨s, hs, rfl⟩
                fin_cases s
                · dsimp [rwts] at hs; omega
                · dsimp only [bK, e]; rw [Module.Basis.baseChange_apply]; congr 1
                  ext k; fin_cases k <;> simp
              · rintro rfl; refine ⟨1, by dsimp [rwts]; omega, ?_⟩
                dsimp only [bK, e]; rw [Module.Basis.baseChange_apply]; congr 1
                ext k; fin_cases k <;> simp
            rw [this]
          · simp only [hi1, ↓reduceIte]
            have : bK '' { s : Fin 2 | i ≤ rwts s } = ∅ := by
              ext x; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false,
                not_exists, not_and]
              intro s hs; fin_cases s <;> dsimp [rwts] at hs <;> omega
            rw [this, Submodule.span_empty]
    rw [FilteredPhiNModule.hodgeEndpoint_def, hbad.hodgeEndpoint_eq_sum]
    simp [rwts, Fin.sum_univ_two]; ring
  have hN : (supersingularModule p u r).newtonEndpoint (Padic.addValuation (p := p)) =
      2 * r + 1 := by
    rw [FilteredPhiNModule.newtonEndpoint_def,
      (supersingularModule p u r).frobenius.newtonEndpoint_eq_basis
        padic_addValuation_isSigmaInvariant e, Module.Basis.newtonEndpoint_def]
    have hmat : e.semilinearToMatrix (supersingularModule p u r).frobenius.toLinearMap =
        !![0, -uq * (p : ℚ_[p]) ^ (r + 1); (p : ℚ_[p]) ^ r, 0] := by
      apply Matrix.ext; intro i j; rw [Module.Basis.semilinearToMatrix_apply]
      change (supersingularModule p u r).frobenius (e j) i = _
      rw [supersingularModule_frobenius_apply]
      fin_cases j <;> fin_cases i <;> simp [e, uq]
    rw [hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_sub, neg_mul, neg_neg]
    have hdet : uq * (p : ℚ_[p]) ^ (r + 1) * (p : ℚ_[p]) ^ r =
        uq * (p : ℚ_[p]) ^ (2 * r + 1) := by
      rw [mul_assoc, ← zpow_add₀ hp_ne]; congr 2; ring
    rw [hdet, intVal_padic_eq (mul_ne_zero hu_ne (zpow_ne_zero _ hp_ne)),
      Padic.valuation_mul hu_ne (zpow_ne_zero _ hp_ne), padic_unit_valuation u,
      padic_p_zpow_valuation (2 * r + 1), zero_add]
  refine ⟨⟨by rw [hH, hN], fun L hL ↦ ?_⟩, hno_eig⟩
  have hle2 : Module.finrank ℚ_[p] L ≤ 2 := by
    have h := Submodule.finrank_le L; simpa using h
  have hne1 := hno_eig L hL
  have h02 : Module.finrank ℚ_[p] L = 0 ∨ Module.finrank ℚ_[p] L = 2 := by omega
  rcases h02 with h0 | h2
  · have hbot : L = ⊥ := Submodule.finrank_eq_zero.mp h0
    subst hbot
    have hH0 : ((supersingularModule p u r).subobject ⊥ hL).hodgeEndpoint = 0 := by
      let b0 : Module.Basis (Fin 0) ℚ_[p]
          (ℚ_[p] ⊗[ℚ_[p]] (⊥ : Submodule ℚ_[p] (Fin 2 → ℚ_[p]))) :=
        (Module.finBasis ℚ_[p] _).reindex (finCongr (by simp))
      have hbad0 : Submodule.IsAdaptedZBasis
          ((supersingularModule p u r).subobject ⊥ hL).filtration b0 Fin.elim0 := fun i ↦ by
        have h1 : ((supersingularModule p u r).subobject ⊥ hL).filtration i = ⊥ :=
          Submodule.finrank_eq_zero.mp (le_antisymm
            ((Submodule.finrank_le _).trans (by simp)) (Nat.zero_le _))
        have h2 : b0 '' { s : Fin 0 | i ≤ Fin.elim0 s } = ∅ := by ext x; simp
        rw [h1, h2, Submodule.span_empty]
      rw [FilteredPhiNModule.hodgeEndpoint_def, hbad0.hodgeEndpoint_eq_sum]; simp
    have hN0 : ((supersingularModule p u r).subobject ⊥ hL).newtonEndpoint
        (Padic.addValuation (p := p)) = 0 := by
      let b0 : Module.Basis (Fin 0) ℚ_[p] (⊥ : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) :=
        (Module.finBasis ℚ_[p] _).reindex (finCongr (by simp))
      rw [FilteredPhiNModule.newtonEndpoint_def,
        ((supersingularModule p u r).subobject ⊥ hL).frobenius.newtonEndpoint_eq_basis
          padic_addValuation_isSigmaInvariant b0, Module.Basis.newtonEndpoint_def,
        Matrix.det_isEmpty, AddValuation.intVal_one]
    rw [hH0, hN0]
  · have htop : L = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h2)
    have hiso : ((supersingularModule p u r).subobject L hL).IsIso (supersingularModule p u r)
        (LinearEquiv.ofTop L htop) := by
      refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
      rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply]
      have he : (LinearEquiv.ofTop L htop).toLinearMap.baseChange ℚ_[p] =
          L.subtype.baseChange ℚ_[p] := rfl
      have hsurj : Function.Surjective (L.subtype.baseChange ℚ_[p]) :=
        LinearMap.lTensor_surjective ℚ_[p] fun v ↦ ⟨⟨v, htop.symm ▸ trivial⟩, rfl⟩
      rw [he, Submodule.map_comap_eq, LinearMap.range_eq_top.mpr hsurj, top_inf_eq]
    rw [hiso.hodgeEndpoint_eq, hiso.newtonEndpoint_eq padic_addValuation_isSigmaInvariant, hH, hN]

/-- Contraction lemma for Lubin–Tate polynomials $f(T) = T^{p^2} - (c p) T$ in any commutative
ring: $p^k \mid x - y$ ($k \ge 1$) implies $p^{k+1} \mid f(x) - f(y)$. -/
private lemma lubinTate_contraction {R : Type*} [CommRing R] (c : R) (k : ℕ) (hk : 1 ≤ k)
    (x y : R) (h : (p : R) ^ k ∣ x - y) :
    (p : R) ^ (k + 1) ∣ (x ^ (p ^ 2) - c * (p : R) * x) - (y ^ (p ^ 2) - c * (p : R) * y) := by
  let q : ℕ := p ^ 2
  have hq_ge : 4 ≤ q := by have := hp.out.two_le; dsimp only [q]; nlinarith
  rcases h with ⟨z, hz⟩
  have hx : x = y + (p : R) ^ k * z := eq_add_of_sub_eq' hz
  have hpow : (p : R) ^ (k + 1) ∣ x ^ q - y ^ q := by
    rw [hx, add_pow]
    have hsplit : ∑ m ∈ Finset.range (q + 1), y ^ m * ((p : R) ^ k * z) ^ (q - m) *
          (q.choose m : R) - y ^ q =
        ∑ m ∈ Finset.range q, y ^ m * ((p : R) ^ k * z) ^ (q - m) * (q.choose m : R) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one, add_sub_cancel_right]
    rw [hsplit]
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm_lt : m < q := Finset.mem_range.mp hm
    by_cases hm1 : q - m = 1
    · have hm_eq : m = q - 1 := by omega
      rw [hm1, pow_one, hm_eq, Nat.choose_symm_of_eq_add (by omega : q = q - 1 + 1),
        Nat.choose_one_right]
      have hq_cast : (q : R) = (p : R) * (p : R) := by dsimp only [q]; push_cast; ring
      rw [hq_cast]
      exact ⟨y ^ (q - 1) * z * (p : R), by rw [pow_succ]; ring⟩
    · have hge2 : 2 ≤ q - m := by omega
      have hexp : k + 1 ≤ k * (q - m) := by nlinarith
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow (p : R) hexp) _) _) _
  have hlin : (p : R) ^ (k + 1) ∣ c * (p : R) * (x - y) := by
    rw [hz]; exact ⟨c * z, by rw [pow_succ]; ring⟩
  have heq : (x ^ q - c * (p : R) * x) - (y ^ q - c * (p : R) * y) =
      (x ^ q - y ^ q) - c * (p : R) * (x - y) := by ring
  rw [heq]; exact dvd_sub hpow hlin

private lemma norm_p_cp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap' ℂ_[p] (p : ℚ_[p]), Padic.norm_p]


end SupersingularProofs

end PaperLib.NumberTheory.FontaineTheory.SupersingularAdmissibility
