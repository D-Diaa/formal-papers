/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Algebra.Polynomial.CoeffNorm
public import PaperLib.GroupTheory.SemidirectProduct.AbelianTorusRank
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.KrylovCyclic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.LinearAlgebra.Matrix.CompanionAdjugate

/-!
# Orbit-Criterion Rank Bounds and Nilpotent Unit Reduction for Mapping Tori

This module (`namespace PaperLib.GroupTheory.SemidirectProduct`) connects the rank-`2`
criterion for free abelian mapping tori $\mathbb{Z}^n \rtimes_g \mathbb{Z}$ to Krylov determinants
and proves explicit polynomial coefficient bounds for nilpotent-ideal unit lifting in
$\mathbb{Z}[X]/(f)$ using companion matrices from `PaperLib.LinearAlgebra.Matrix.CompanionMatrix`
and polynomial coefficient norms from `PaperLib.Algebra.Polynomial.CoeffNorm`:

1. **Orbit generation via Krylov determinants**: for an arbitrary integer matrix
   $A \in \mathrm{Mat}_{n \times n}(\mathbb{Z})$, a singleton `{v}` is a generating orbit set if
   and only if $\det K(A, v) \in \{\pm 1\}$; consequently,
   $\mathrm{rank}(\mathbb{Z}^n \rtimes_g \mathbb{Z}) = 2$ if and only if $n > 0$ and $g$ admits an
   integral cyclic vector.
2. **Nilpotent unit lifting reduction**: given monic polynomials $f, f_{\mathrm{red}} \in
   \mathbb{Z}[X]$ with $f_{\mathrm{red}} \mid f$ and $f \mid f_{\mathrm{red}}^e$ ($e \ge 1$), any
   $\gamma \in \mathbb{Z}[X]$ invertible modulo $f_{\mathrm{red}}$ (witnessed by
   $1 \le |\det((\gamma \bmod f_{\mathrm{red}})(C(f_{\mathrm{red}})))| \le M$) can be lifted
   by a unit $w \in (\mathbb{Z}[X]/(f))^\times$ so that $\|(w \gamma) \bmod f\|_\infty$ is
   explicitly bounded by `nilpotentBound f f_red e M B₀`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GroupTheory.SemidirectProduct.nilpotentStepBound`: inductive step bound on
  $\|(w \gamma) \bmod f_{\mathrm{red}}^{k+1}\|_\infty$ during nilpotent unit lifting.
* `PaperLib.GroupTheory.SemidirectProduct.nilpotentBound`: explicit final $\ell^\infty$ coefficient
  bound on $(w \gamma) \bmod f$ after nilpotent unit reduction.

## Main results

* Krylov determinant and integral cyclic-vector characterizations:
`PaperLib.GroupTheory.SemidirectProduct.isGeneratingOrbitSet_singleton_iff_isUnit_det_krylovMatrix`
  and `PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff`.
* `PaperLib.GroupTheory.SemidirectProduct.nilpotentBound_def`: definitional expansion of
  `nilpotentBound`.
* `PaperLib.GroupTheory.SemidirectProduct.nilpotent_unit_reduction`: explicit nilpotent-ideal unit
  reduction bound in $\mathbb{Z}[X]/(f)$.

## References

* G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*, Enseign. Math. (2)
  **58** (2012), no. 1–2, 189–203, doi:10.4171/lem/58-1-9.
* S. Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics, Vol. 211, Springer, New
  York, 2002, doi:10.1007/978-1-4613-0041-0.

## Tags

mapping torus, krylov matrix, companion matrix, nilpotent unit, polynomial norm
-/

public section

open scoped _root_.Matrix Polynomial

namespace PaperLib.GroupTheory.SemidirectProduct

section OrbitKrylovBridge

/-- A singleton `{v}` is a generating orbit set for an arbitrary integer matrix
`A : Matrix (Fin n) (Fin n) ℤ` iff the Krylov matrix `krylovMatrix A v` is unimodular
(`IsUnit (krylovMatrix A v).det`). -/
theorem isGeneratingOrbitSet_singleton_iff_isUnit_det_krylovMatrix {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    PaperLib.Matrix.IsGeneratingOrbitSet A {v} ↔
      IsUnit (PaperLib.Matrix.krylovMatrix A v).det := by
  let K := PaperLib.Matrix.krylovMatrix A v
  have hrange : PaperLib.Matrix.orbitSubgroup A {v} =
      (_root_.Matrix.mulVecLin K).toAddMonoidHom.range := by
    apply le_antisymm
    · rw [PaperLib.Matrix.orbitSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨k, u, hu, rfl⟩
      rw [Set.mem_singleton_iff] at hu
      rw [hu]
      let r : Polynomial ℤ := (Polynomial.X ^ k) %ₘ A.charpoly
      have hrem : Polynomial.aeval A r = A ^ k := by
        have h := Polynomial.aeval_modByMonic_eq_self_of_root A.aeval_self_charpoly
          (p := Polynomial.X ^ k)
        simpa [r] using h
      have hdeg : ∀ m : ℕ, n ≤ m → r.coeff m = 0 := fun m hm ↦ by
        rcases eq_or_ne r 0 with hr0 | hr0
        · simp [hr0]
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp [r] at hr0
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hlt := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) A.charpoly_monic
              (by
                intro h1
                have hd := congrArg Polynomial.natDegree h1
                rw [_root_.Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
                  Polynomial.natDegree_one] at hd
                omega)
            rw [_root_.Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlt
            change r.natDegree < n at hlt
            omega
      have hr_eq : r = ∑ j : Fin n, Polynomial.C (r.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
        ext m
        rw [Polynomial.finsetSum_coeff]
        by_cases hm : m < n
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)]
          · simp
          · intro j _ hj
            have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
            simp [Polynomial.coeff_X_pow, hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [hdeg m (Nat.le_of_not_lt hm)]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : m ≠ (j : ℕ) := by omega
          simp [Polynomial.coeff_X_pow, hne]
      refine ⟨fun j : Fin n ↦ r.coeff (j : ℕ), ?_⟩
      change K *ᵥ (fun j : Fin n ↦ r.coeff (j : ℕ)) = (A ^ k) *ᵥ v
      rw [PaperLib.Matrix.krylovMatrix_mulVec_eq_aeval, ← hr_eq, hrem]
    · rintro _ ⟨w, rfl⟩
      change K *ᵥ w ∈ PaperLib.Matrix.orbitSubgroup A {v}
      have hvec : K *ᵥ w = ∑ j : Fin n, w j • ((A ^ (j : ℕ)) *ᵥ v) := by
        ext i
        simp [K, _root_.Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      exact AddSubgroup.zsmul_mem _
        (PaperLib.Matrix.pow_mulVec_mem_orbitSubgroup A {v} (j : ℕ) (Set.mem_singleton v)) (w j)
  rw [PaperLib.Matrix.isGeneratingOrbitSet_def, hrange]
  constructor
  · intro htop
    have hsurj : Function.Surjective (_root_.Matrix.mulVecLin K) := fun y ↦ by
      have hy : y ∈ (_root_.Matrix.mulVecLin K).toAddMonoidHom.range := by rw [htop]; trivial
      exact hy
    choose col hcol using fun j : Fin n ↦ hsurj (Pi.single j (1 : ℤ))
    let N : _root_.Matrix (Fin n) (Fin n) ℤ := fun i j ↦ col j i
    have hKN : K * N = 1 := by
      ext i j
      have hj : (K *ᵥ col j) i = (Pi.single j (1 : ℤ) : Fin n → ℤ) i := congrFun (hcol j) i
      rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply]
      simpa [_root_.Matrix.mulVec, dotProduct, N, Pi.single_apply, eq_comm] using hj
    exact isUnit_iff_exists_inv.mpr
      ⟨N.det, by rw [← _root_.Matrix.det_mul, hKN, _root_.Matrix.det_one]⟩
  · intro hunit
    obtain ⟨U, hU⟩ := (_root_.Matrix.isUnit_iff_isUnit_det K).mpr hunit
    rw [eq_top_iff]
    intro y _
    refine ⟨((U⁻¹ : GL (Fin n) ℤ) : _root_.Matrix (Fin n) (Fin n) ℤ) *ᵥ y, ?_⟩
    change K *ᵥ (((U⁻¹ : GL (Fin n) ℤ) : _root_.Matrix (Fin n) (Fin n) ℤ) *ᵥ y) = y
    rw [_root_.Matrix.mulVec_mulVec, ← hU, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      _root_.Matrix.one_mulVec]

/-- A unimodular matrix `g : GL (Fin n) ℤ` yields a rank-`2` free abelian mapping torus iff `n > 0`
and `g` admits an integral cyclic vector (Krylov determinant `±1`). -/
theorem rank_freeAbelianMappingTorus_eq_two_iff {n : ℕ} (g : GL (Fin n) ℤ) :
    Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 ↔
      0 < n ∧ ∃ v : Fin n → ℤ,
        IsUnit (PaperLib.Matrix.krylovMatrix (g : _root_.Matrix (Fin n) (Fin n) ℤ) v).det := by
  rw [PaperLib.FreeByCyclic.rank_freeAbelianMappingTorus]
  set A : _root_.Matrix (Fin n) (Fin n) ℤ := (g : _root_.Matrix (Fin n) (Fin n) ℤ)
  constructor
  · intro hr
    have hmin : PaperLib.Matrix.minOrbitGen A = 1 := by omega
    have hpos : 0 < n := by
      by_contra h0
      have hn : n = 0 := by omega
      subst hn
      simp [PaperLib.Matrix.minOrbitGen_finZero] at hmin
    refine ⟨hpos, ?_⟩
    obtain ⟨S, hScard, hSgen⟩ := PaperLib.Matrix.minOrbitGen_spec A
    rw [hmin] at hScard
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
    exact ⟨v, (isGeneratingOrbitSet_singleton_iff_isUnit_det_krylovMatrix A v).mp
      (by simpa using hSgen)⟩
  · rintro ⟨hn, v, hv⟩
    have hgen : PaperLib.Matrix.IsGeneratingOrbitSet A (({v} : Finset (Fin n → ℤ)) : Set _) := by
      simpa using (isGeneratingOrbitSet_singleton_iff_isUnit_det_krylovMatrix A v).mpr hv
    have hle : PaperLib.Matrix.minOrbitGen A ≤ 1 :=
      (PaperLib.Matrix.minOrbitGen_le_card hgen).trans (by simp)
    have hge : 1 ≤ PaperLib.Matrix.minOrbitGen A := PaperLib.Matrix.minOrbitGen_pos hn A
    omega

end OrbitKrylovBridge

section NilpotentUnitReduction

private lemma mul_modByMonic_self_eq_zero {f : Polynomial ℤ} (hf : f.Monic) (q : Polynomial ℤ) :
    (q * f) %ₘ f = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr ⟨q, mul_comm q f⟩

/-- Inductive coefficient bound sequence for nilpotent lifting modulo `f_red ^ k`. -/
@[expose] noncomputable def nilpotentStepBound (f_red : Polynomial ℤ) (M B₀ : ℕ) : ℕ → ℕ
  | 0 => B₀
  | k + 1 =>
    nilpotentStepBound f_red M B₀ k + PaperLib.Polynomial.polyNormOne (f_red ^ (k + 1)) * M

/-- Final coefficient bound after nilpotent lifting and reduction modulo `f`. -/
@[expose] noncomputable def nilpotentBound (f f_red : Polynomial ℤ) (e M B₀ : ℕ) : ℕ :=
  nilpotentStepBound f_red M B₀ (e - 1) *
    (1 + PaperLib.Polynomial.polyNormInf f) ^ (e * f_red.natDegree + 1)

/-- Definitional expansion of `nilpotentBound`. -/
theorem nilpotentBound_def (f f_red : Polynomial ℤ) (e M B₀ : ℕ) :
    nilpotentBound f f_red e M B₀ =
      nilpotentStepBound f_red M B₀ (e - 1) *
        (1 + PaperLib.Polynomial.polyNormInf f) ^ (e * f_red.natDegree + 1) := rfl

/-- **Nilpotent Unit Lifting Reduction**: if `f, f_red : ℤ[X]` are monic with `f_red ∣ f` and
`f ∣ f_red ^ e`, and `γ : ℤ[X]` has `polyNormInf (γ %ₘ f_red) ≤ B₀` and
`1 ≤ |det (γ %ₘ f_red)(companion f_red.natDegree f_red)| ≤ M`, then there exists a unit `w`
modulo `f` (with `w * w_inv = 1 + q * f`) such that
`polyNormInf ((w * γ) %ₘ f) ≤ nilpotentBound f f_red e M B₀`. -/
theorem nilpotent_unit_reduction {f f_red : Polynomial ℤ} (hf : f.Monic) (hfr : f_red.Monic)
    (hd : 1 ≤ f_red.natDegree) {e : ℕ} (he : 1 ≤ e) (hdvd1 : f_red ∣ f) (hdvd2 : f ∣ f_red ^ e)
    (γ : Polynomial ℤ) {M B₀ : ℕ}
    (hdet_pos : 1 ≤
      (Polynomial.aeval (PaperLib.Matrix.companion f_red.natDegree f_red)
        (γ %ₘ f_red)).det.natAbs)
    (hdet_le :
      (Polynomial.aeval (PaperLib.Matrix.companion f_red.natDegree f_red)
        (γ %ₘ f_red)).det.natAbs ≤ M)
    (hB₀ : PaperLib.Polynomial.polyNormInf (γ %ₘ f_red) ≤ B₀) :
    ∃ w w_inv q : Polynomial ℤ,
      w * w_inv = 1 + q * f ∧
      PaperLib.Polynomial.polyNormInf ((w * γ) %ₘ f) ≤ nilpotentBound f f_red e M B₀ := by
  have _ := hdvd1
  set β₀ := γ %ₘ f_red
  set Δ : ℤ :=
    (Polynomial.aeval (PaperLib.Matrix.companion f_red.natDegree f_red) β₀).det
  have hΔ_ne : Δ ≠ 0 := by
    intro h0; rw [h0] at hdet_pos; simp at hdet_pos
  obtain ⟨η, _, hη_dvd⟩ :=
    PaperLib.Matrix.exists_mul_sub_C_det_companion_natDegree hfr hd β₀
  have hunit_unip : ∀ (k : ℕ) (z : Polynomial ℤ), 1 ≤ k →
      ∃ u_inv q' : Polynomial ℤ, (1 + f_red ^ k * z) * u_inv = 1 + q' * f := fun k z hk ↦ by
    let a := f_red ^ k * z
    let u_inv := ∑ j ∈ Finset.range e, (-a) ^ j
    have hgeom : (1 + a) * u_inv = 1 - (-a) ^ e := by
      have h := mul_geom_sum (-a) e
      have h1 : (-a - 1) = -(1 + a) := by ring
      calc
        (1 + a) * u_inv = -((-a - 1) * ∑ j ∈ Finset.range e, (-a) ^ j) := by
          rw [h1]; ring
        _ = -((-a) ^ e - 1) := by rw [h]
        _ = 1 - (-a) ^ e := by ring
    have hdvd_ae : f ∣ -((-a) ^ e) := by
      refine dvd_neg.mpr (hdvd2.trans ?_)
      have hae : (-a) ^ e = f_red ^ e * ((-1) ^ e * f_red ^ (k * e - e) * z ^ e) := by
        have hpow : f_red ^ (k * e) = f_red ^ e * f_red ^ (k * e - e) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left e hk)]
        rw [show -a = (-1 : Polynomial ℤ) * (f_red ^ k * z) by simp [a], mul_pow, mul_pow,
          ← pow_mul, hpow]
        ring
      rw [hae]
      exact dvd_mul_right _ _
    rcases hdvd_ae with ⟨q', hq'⟩
    refine ⟨u_inv, q', ?_⟩
    rw [hgeom, sub_eq_add_neg, hq', mul_comm]
  have hind : ∀ t : ℕ, ∃ w w_inv q : Polynomial ℤ,
      w * w_inv = 1 + q * f ∧
      f_red ∣ w - 1 ∧
      PaperLib.Polynomial.polyNormInf ((w * γ) %ₘ (f_red ^ (t + 1))) ≤
        nilpotentStepBound f_red M B₀ t := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, 1, 0, by ring, by simp, ?_⟩
      simpa [nilpotentStepBound] using hB₀
    | succ t ih =>
      obtain ⟨w, w_inv, q_w, hw_unit, hw_congr, hw_norm⟩ := ih
      set γ' := w * γ
      have hγ'_mod : f_red ∣ γ' - β₀ := by
        have h1 : γ' - β₀ = (w - 1) * γ + (γ - β₀) := by ring
        rw [h1]
        refine dvd_add (dvd_mul_of_dvd_left hw_congr γ) ?_
        have hdiv := Polynomial.modByMonic_add_div γ f_red
        exact ⟨γ /ₘ f_red, by linear_combination -hdiv⟩
      set γ_k := γ' %ₘ (f_red ^ (t + 1))
      set γ_k1 := γ' %ₘ (f_red ^ (t + 2))
      have hfr_pow1 : (f_red ^ (t + 1)).Monic := hfr.pow (t + 1)
      have hfr_pow2 : (f_red ^ (t + 2)).Monic := hfr.pow (t + 2)
      have hdvd_diff : f_red ^ (t + 1) ∣ γ_k1 - γ_k := by
        have h1 := Polynomial.modByMonic_add_div γ' (f_red ^ (t + 1))
        have h2 := Polynomial.modByMonic_add_div γ' (f_red ^ (t + 2))
        have hpow_dvd : f_red ^ (t + 1) ∣ f_red ^ (t + 2) := ⟨f_red, by rw [pow_succ]⟩
        rcases hpow_dvd with ⟨c_p, hc_p⟩
        refine ⟨(γ' /ₘ (f_red ^ (t + 1))) - c_p * (γ' /ₘ (f_red ^ (t + 2))), ?_⟩
        change γ_k1 - γ_k = _
        have h3 : γ_k1 + f_red ^ (t + 1) * (c_p * (γ' /ₘ (f_red ^ (t + 2)))) =
            γ_k + f_red ^ (t + 1) * (γ' /ₘ (f_red ^ (t + 1))) := by
          rw [← mul_assoc, ← hc_p, h2, h1]
        linear_combination h3
      rcases hdvd_diff with ⟨q_rem, hq_rem⟩
      have hq_deg_lt : q_rem.natDegree < f_red.natDegree ∨ q_rem = 0 := by
        by_cases hq0 : q_rem = 0
        · exact Or.inr hq0
        · left
          have hne1 : f_red ^ (t + 2) ≠ 1 := fun h1 ↦ by
            have := congrArg Polynomial.natDegree h1
            rw [hfr.natDegree_pow] at this
            simp only [Polynomial.natDegree_one] at this
            have : 2 ≤ (t + 2) * f_red.natDegree := by nlinarith
            omega
          have hne1' : f_red ^ (t + 1) ≠ 1 := fun h1 ↦ by
            have := congrArg Polynomial.natDegree h1
            rw [hfr.natDegree_pow] at this
            simp only [Polynomial.natDegree_one] at this
            have : 1 ≤ (t + 1) * f_red.natDegree := by nlinarith
            omega
          have hlt1 : γ_k1.natDegree < (t + 2) * f_red.natDegree := by
            rcases eq_or_ne γ_k1 0 with h0 | h0
            · rw [h0, Polynomial.natDegree_zero]; positivity
            · simpa [hfr.natDegree_pow] using
                Polynomial.natDegree_modByMonic_lt γ' hfr_pow2 hne1
          have hlt0 : γ_k.natDegree < (t + 1) * f_red.natDegree := by
            rcases eq_or_ne γ_k 0 with h0 | h0
            · rw [h0, Polynomial.natDegree_zero]; positivity
            · simpa [hfr.natDegree_pow] using
                Polynomial.natDegree_modByMonic_lt γ' hfr_pow1 hne1'
          have hdiff_lt : (γ_k1 - γ_k).natDegree < (t + 2) * f_red.natDegree := by
            refine lt_of_le_of_lt (Polynomial.natDegree_sub_le γ_k1 γ_k) (max_lt hlt1 ?_)
            nlinarith
          rw [hq_rem, hfr_pow1.natDegree_mul' hq0, hfr.natDegree_pow] at hdiff_lt
          nlinarith
      let h_poly : Polynomial ℤ :=
        ∑ j ∈ Finset.range f_red.natDegree,
          Polynomial.C (-(q_rem.coeff j / Δ)) * Polynomial.X ^ j
      let r_poly : Polynomial ℤ := q_rem + Polynomial.C Δ * h_poly
      have hr_deg_lt : r_poly.degree < f_red.degree := by
        rw [Polynomial.degree_eq_natDegree hfr.ne_zero]
        refine lt_of_le_of_lt ((Polynomial.degree_le_iff_coeff_zero r_poly
          (f_red.natDegree - 1 : ℕ)).mpr ?_) ?_
        · intro j hj
          have hj_ge : f_red.natDegree ≤ j := by
            have : f_red.natDegree - 1 < j := WithBot.coe_lt_coe.mp hj; omega
          have hq0 : q_rem.coeff j = 0 := by
            rcases hq_deg_lt with hlt | rfl
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · simp
          have hh0 : h_poly.coeff j = 0 := by
            simp only [h_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm_lt : m < f_red.natDegree := Finset.mem_range.mp hm
            simp [show j ≠ m by omega]
          simp [r_poly, hq0, hh0]
        · exact WithBot.coe_lt_coe.mpr (show f_red.natDegree - 1 < f_red.natDegree by omega)
      have hr_norm : PaperLib.Polynomial.polyNormInf r_poly ≤ M := by
        refine PaperLib.Polynomial.polyNormInf_le_iff.mpr fun j ↦ ?_
        by_cases hj : j < f_red.natDegree
        · have hh_j : h_poly.coeff j = -(q_rem.coeff j / Δ) := by
            simp only [h_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            rw [Finset.sum_eq_single j]
            · simp
            · intro m _ hmj; simp [show j ≠ m by omega]
            · intro h; exact (h (Finset.mem_range.mpr hj)).elim
          have hrem_eq : r_poly.coeff j = q_rem.coeff j % Δ := by
            simp only [r_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, hh_j]
            have hdiv := Int.mul_ediv_add_emod (q_rem.coeff j) Δ; linarith
          rw [hrem_eq]
          have hmod_lt : (q_rem.coeff j % Δ).natAbs < Δ.natAbs := by
            have hnn : 0 ≤ q_rem.coeff j % Δ := Int.emod_nonneg _ hΔ_ne
            have hlt := Int.emod_lt (q_rem.coeff j) hΔ_ne
            omega
          exact (Nat.le_of_lt hmod_lt).trans hdet_le
        · have hq0 : q_rem.coeff j = 0 := by
            rcases hq_deg_lt with hlt | rfl
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · simp
          have hh0 : h_poly.coeff j = 0 := by
            simp only [h_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm_lt : m < f_red.natDegree := Finset.mem_range.mp hm
            simp [show j ≠ m by omega]
          simp [r_poly, hq0, hh0]
      let z := η * h_poly
      let u := 1 + f_red ^ (t + 1) * z
      obtain ⟨u_inv, q_u, hu_unit⟩ := hunit_unip (t + 1) z (Nat.succ_pos t)
      refine ⟨u * w, w_inv * u_inv, q_u + u * q_w * u_inv, ?_, ?_, ?_⟩
      · calc (u * w) * (w_inv * u_inv) = u * (w * w_inv) * u_inv := by ring
          _ = u * (1 + q_w * f) * u_inv := by rw [hw_unit]
          _ = u * u_inv + u * q_w * u_inv * f := by ring
          _ = 1 + (q_u + u * q_w * u_inv) * f := by rw [hu_unit]; ring
      · have hsub : u * w - 1 = f_red ^ (t + 1) * z * w + (w - 1) := by simp [u]; ring
        rw [hsub]
        have hd1 : f_red ∣ f_red ^ (t + 1) := dvd_pow_self f_red (by omega)
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) hw_congr
      · have hrem_new :
            ((u * w) * γ) %ₘ (f_red ^ (t + 2)) = γ_k + f_red ^ (t + 1) * r_poly := by
          have hdeg_rhs :
              (γ_k + f_red ^ (t + 1) * r_poly).degree < (f_red ^ (t + 2)).degree := by
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · have h1 : γ_k.degree < (f_red ^ (t + 1)).degree :=
                Polynomial.degree_modByMonic_lt γ' hfr_pow1
              rw [Polynomial.degree_eq_natDegree hfr_pow1.ne_zero, hfr.natDegree_pow] at h1
              rw [Polynomial.degree_eq_natDegree hfr_pow2.ne_zero, hfr.natDegree_pow]
              exact h1.trans (WithBot.coe_lt_coe.mpr (by nlinarith))
            · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hfr_pow1.ne_zero,
                Polynomial.degree_eq_natDegree hfr_pow2.ne_zero, hfr.natDegree_pow,
                hfr.natDegree_pow]
              have h1 : ((t + 1) * f_red.natDegree : WithBot ℕ) + r_poly.degree <
                  ((t + 1) * f_red.natDegree : WithBot ℕ) + f_red.degree :=
                WithBot.add_lt_add_left (WithBot.coe_ne_bot) hr_deg_lt
              rw [Polynomial.degree_eq_natDegree hfr.ne_zero] at h1
              refine h1.trans_eq ?_; norm_cast; ring
          have hdvd_new :
              f_red ^ (t + 2) ∣ (u * w) * γ - (γ_k + f_red ^ (t + 1) * r_poly) := by
            have h1 : (u * w) * γ - (γ_k + f_red ^ (t + 1) * r_poly) =
                (γ' - γ_k1) +
                  f_red ^ (t + 1) * ((γ' - β₀) * z) +
                  f_red ^ (t + 1) * ((β₀ * η - Polynomial.C Δ) * h_poly) := by
              have hqk : γ_k1 = γ_k + f_red ^ (t + 1) * q_rem := by linear_combination hq_rem
              simp only [u, z, r_poly, γ']; rw [hqk]; ring
            rw [h1]
            refine dvd_add (dvd_add ?_ ?_) ?_
            · have h2 := Polynomial.modByMonic_add_div γ' (f_red ^ (t + 2))
              exact ⟨γ' /ₘ (f_red ^ (t + 2)), by linear_combination -h2⟩
            · rw [pow_succ]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hγ'_mod z)
            · rw [pow_succ]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hη_dvd h_poly)
          rcases hdvd_new with ⟨q_new, hq_new⟩
          have hsum :
              (γ_k + f_red ^ (t + 1) * r_poly) + f_red ^ (t + 2) * q_new = (u * w) * γ := by
            rw [← hq_new]; ring
          exact (Polynomial.div_modByMonic_unique q_new (γ_k + f_red ^ (t + 1) * r_poly)
            hfr_pow2 ⟨hsum, hdeg_rhs⟩).2
        rw [hrem_new]
        calc PaperLib.Polynomial.polyNormInf (γ_k + f_red ^ (t + 1) * r_poly)
            ≤ PaperLib.Polynomial.polyNormInf γ_k +
                PaperLib.Polynomial.polyNormInf (f_red ^ (t + 1) * r_poly) :=
              PaperLib.Polynomial.polyNormInf_add_le _ _
          _ ≤ nilpotentStepBound f_red M B₀ t +
                PaperLib.Polynomial.polyNormOne (f_red ^ (t + 1)) *
                  PaperLib.Polynomial.polyNormInf r_poly :=
              Nat.add_le_add hw_norm (PaperLib.Polynomial.polyNormInf_mul_le _ _)
          _ ≤ nilpotentStepBound f_red M B₀ t +
                PaperLib.Polynomial.polyNormOne (f_red ^ (t + 1)) * M :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hr_norm) _
  obtain ⟨w, w_inv, q, hunit, _, hnorm_e⟩ := hind (e - 1)
  have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he
  rw [he1] at hnorm_e
  refine ⟨w, w_inv, q, hunit, ?_⟩
  set P := (w * γ) %ₘ (f_red ^ e)
  have hmod_f : (w * γ) %ₘ f = P %ₘ f := by
    rcases hdvd2 with ⟨c_f, hc_f⟩
    have hdiv := Polynomial.modByMonic_add_div (w * γ) (f_red ^ e)
    have hwg : w * γ = P + ((w * γ) /ₘ (f_red ^ e) * c_f) * f := by
      change w * γ = P + _
      calc w * γ = P + f_red ^ e * ((w * γ) /ₘ (f_red ^ e)) := hdiv.symm
        _ = P + (f * c_f) * ((w * γ) /ₘ (f_red ^ e)) := by rw [hc_f]
        _ = P + ((w * γ) /ₘ (f_red ^ e) * c_f) * f := by ring
    conv_lhs => rw [hwg]
    rw [Polynomial.add_modByMonic, mul_modByMonic_self_eq_zero hf, add_zero]
  rw [hmod_f]
  have hP_deg : P.natDegree ≤ e * f_red.natDegree := by
    have hne1 : f_red ^ e ≠ 1 := fun h1 ↦ by
      have := congrArg Polynomial.natDegree h1
      rw [hfr.natDegree_pow, Polynomial.natDegree_one] at this
      have : 1 ≤ e * f_red.natDegree := by nlinarith
      omega
    rcases eq_or_ne P 0 with h0 | h0
    · simp [h0]
    · have hlt := Polynomial.natDegree_modByMonic_lt (w * γ) (hfr.pow e) hne1
      rw [hfr.natDegree_pow] at hlt
      exact le_of_lt hlt
  calc
    PaperLib.Polynomial.polyNormInf (P %ₘ f)
      ≤ PaperLib.Polynomial.polyNormInf P *
          (1 + PaperLib.Polynomial.polyNormInf f) ^ (P.natDegree + 1) :=
        PaperLib.Polynomial.modByMonic_normInf_bound hf P
    _ ≤ nilpotentStepBound f_red M B₀ (e - 1) *
          (1 + PaperLib.Polynomial.polyNormInf f) ^ (e * f_red.natDegree + 1) :=
        Nat.mul_le_mul hnorm_e (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hP_deg 1))

end NilpotentUnitReduction

end PaperLib.GroupTheory.SemidirectProduct
