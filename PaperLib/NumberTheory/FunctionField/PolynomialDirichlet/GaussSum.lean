module

public import PaperLib.NumberTheory.MulChar.DavenportHasse
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Polynomial Gauss Sums and Functional Equation for Odd Primitive Characters

Over a finite field $F$ ($q = |F|$), this module defines the top-remainder additive character
$E_Q : F[X] \mathbin{/} (Q) \to \mathbb{C}^\times$ (`PaperLib.Polynomial.modTopAddChar`), the
polynomial Gauss sum $G(\chi, \psi)$ (`PaperLib.Polynomial.polyGaussSum`), and the constant-field
Gauss sum $g_\infty(\chi, \psi)$ (`PaperLib.Polynomial.constGaussSum`), establishing bilinear
orthogonality, the primitive Gauss-sum shift and Plancherel norm
$\|G(\chi, \psi)\| = (\sqrt{q})^{\deg Q}$, and the degree-slice functional equation for odd
primitive polynomial Dirichlet characters.

## Main declarations
- `PaperLib.Polynomial.modTopAddChar`, `PaperLib.Polynomial.isPrimitive_modTopAddChar`,
  `PaperLib.Polynomial.polyGaussSum`, `PaperLib.Polynomial.sum_modTopAddChar_mul`,
  `PaperLib.Polynomial.norm_polyGaussSum_inv`, `PaperLib.Polynomial.exists_addChar_complex_ne_one`.
- `PaperLib.Polynomial.sum_inv_mul_modTopAddChar_mul`, `PaperLib.Polynomial.norm_polyGaussSum_sq`,
  `PaperLib.Polynomial.norm_polyGaussSum`, `PaperLib.Polynomial.polyGaussSum_ne_zero`.
- `PaperLib.Polynomial.constGaussSum`, `PaperLib.Polynomial.norm_constGaussSum_inv`,
  `PaperLib.Polynomial.polyGaussSum_inv_mul_sum_monicOfDegreeFinset`,
  `PaperLib.Polynomial.norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_sub_one_ne_zero_of_odd_primitive`,
  `PaperLib.Polynomial.exists_unit_norm_functional_eq`,
  `PaperLib.Polynomial.polyGaussSum_one_right`,
  `PaperLib.Polynomial.exists_oddPrimitive_gaussSum_zmod_five`.
-/

public section
open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

section ModTopField
variable {F : Type*} [Field F]

private lemma quotient_mk_modByMonic (Q A : F[X]) :
    Ideal.Quotient.mk (Ideal.span {Q}) (A %ₘ Q) = Ideal.Quotient.mk (Ideal.span {Q}) A := by
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-(A /ₘ Q), ?_⟩)
  have hdiv := modByMonic_add_div A Q; linear_combination hdiv

private lemma eq_of_mk_eq_of_natDegree_lt {Q p q : F[X]}
    (h : Ideal.Quotient.mk (Ideal.span {Q}) p = Ideal.Quotient.mk (Ideal.span {Q}) q)
    (hp : p.natDegree < Q.natDegree) (hq : q.natDegree < Q.natDegree) : p = q := by
  by_contra hne
  exact not_lt_of_ge (natDegree_le_of_dvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
    (sub_ne_zero.mpr hne)) ((natDegree_sub_le p q).trans_lt (max_lt hp hq))

/-- Top-remainder additive character $E_Q : F[X] \mathbin{/} (Q) \to \mathbb{C}^\times$ sending
$A \bmod Q$ to $\psi(\mathrm{coeff}_{\deg Q - 1}(A \bmod Q))$ when $Q$ is monic ($1$ otherwise). -/
noncomputable def modTopAddChar (Q : F[X]) (ψ : AddChar F ℂ) :
    AddChar (F[X] ⧸ Ideal.span {Q}) ℂ := by
  classical
  exact if hQ : Q.Monic then
    ψ.compAddMonoidHom (QuotientAddGroup.lift (Ideal.span {Q}).toAddSubgroup
      ((lcoeff F (Q.natDegree - 1)).comp (modByMonicHom Q)).toAddMonoidHom fun _ hp ↦ by
        simp [(modByMonic_eq_zero_iff_dvd hQ).mpr (Ideal.mem_span_singleton.mp hp)])
  else 1

/-- Definitional unfolding of `PaperLib.Polynomial.modTopAddChar`. -/
theorem modTopAddChar_def (Q : F[X]) (ψ : AddChar F ℂ) [Decidable Q.Monic] :
    modTopAddChar Q ψ = if hQ : Q.Monic then
      ψ.compAddMonoidHom (QuotientAddGroup.lift (Ideal.span {Q}).toAddSubgroup
        ((lcoeff F (Q.natDegree - 1)).comp (modByMonicHom Q)).toAddMonoidHom fun _ hp ↦ by
          simp [(modByMonic_eq_zero_iff_dvd hQ).mpr (Ideal.mem_span_singleton.mp hp)])
    else 1 := by unfold modTopAddChar; split_ifs <;> rfl

@[simp, grind =] theorem modTopAddChar_mk {Q : F[X]} (hQ : Q.Monic) (ψ : AddChar F ℂ) (A : F[X]) :
    modTopAddChar Q ψ (Ideal.Quotient.mk (Ideal.span {Q}) A) =
      ψ ((A %ₘ Q).coeff (Q.natDegree - 1)) := by
  classical rw [modTopAddChar_def, dite_eq_left hQ]; rfl

/-- When $Q \in F[X]$ is not monic, `modTopAddChar Q ψ` defaults to $1$. -/
theorem modTopAddChar_of_not_monic {Q : F[X]} (hQ : ¬ Q.Monic) (ψ : AddChar F ℂ) :
    modTopAddChar Q ψ = 1 := by classical rw [modTopAddChar_def]; exact dite_eq_right hQ

@[simp, grind =] theorem modTopAddChar_one (Q : F[X]) : modTopAddChar Q (1 : AddChar F ℂ) = 1 := by
  by_cases hQ : Q.Monic
  · ext x; obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x; simp [modTopAddChar_mk hQ]
  · exact modTopAddChar_of_not_monic hQ 1

/-- **Bilinear primitivity**: `modTopAddChar Q ψ` is primitive for monic $Q$ ($\deg Q \ge 1$) and
$\psi \neq 1$. -/
theorem isPrimitive_modTopAddChar {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : (modTopAddChar Q ψ).IsPrimitive := by
  intro x hx hshift; obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
  set r : F[X] := A %ₘ Q
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {Q}) r = _ := quotient_mk_modByMonic Q A
  have hr0 : r ≠ 0 := fun h0 ↦ hx (by rw [← hmk_eq, h0, map_zero])
  have hr_deg : r.natDegree < Q.natDegree :=
    natDegree_modByMonic_lt A hQ fun h1 ↦ by subst h1; simp at hd
  obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp hψ
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
  have hc0 : b * r.leadingCoeff⁻¹ ≠ 0 :=
    mul_ne_zero (fun h0 ↦ hb (by rw [h0, AddChar.map_zero_eq_one])) (inv_ne_zero hlc)
  set s : F[X] := C (b * r.leadingCoeff⁻¹) * X ^ (Q.natDegree - 1 - r.natDegree)
  have hs0 : s ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero _ X_ne_zero)
  have hrs_deg : (r * s).natDegree = Q.natDegree - 1 := by
    rw [natDegree_mul hr0 hs0, natDegree_C_mul hc0, natDegree_X_pow]; omega
  have hrs_mod : (r * s) %ₘ Q = r * s := (modByMonic_eq_self_iff hQ).mpr <| by
    rw [degree_eq_natDegree (mul_ne_zero hr0 hs0), degree_eq_natDegree hQ.ne_zero, hrs_deg]
    exact Nat.cast_lt.mpr (by omega)
  have hrs_coeff : (r * s).coeff (Q.natDegree - 1) = b := by
    rw [← hrs_deg, ← leadingCoeff, leadingCoeff_mul, show s.leadingCoeff = b * r.leadingCoeff⁻¹ by
      dsimp only [s]; rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one],
      mul_comm, mul_assoc, inv_mul_cancel₀ hlc, mul_one]
  have heval := DFunLike.congr_fun hshift (Ideal.Quotient.mk (Ideal.span {Q}) s)
  rw [AddChar.mulShift_apply, ← hmk_eq, ← map_mul, modTopAddChar_mk hQ, hrs_mod, hrs_coeff,
    one_apply] at heval; exact hb heval

/-- Polynomial Gauss sum $G(\chi, \psi) := \sum_{x \in F[X] \mathbin{/} (Q)} \chi(x)\,E_Q(x)$
when $Q \neq 0$, and $0$ when $Q = 0$. -/
noncomputable def polyGaussSum {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ) : ℂ := by
  classical exact if Q ≠ 0 then ∑ᶠ x : F[X] ⧸ Ideal.span {Q}, χ x * modTopAddChar Q ψ x else 0

/-- Definitional unfolding of `PaperLib.Polynomial.polyGaussSum`. -/
theorem polyGaussSum_def {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ)
    [Decidable (Q ≠ 0)] : polyGaussSum χ ψ =
      if Q ≠ 0 then ∑ᶠ x : F[X] ⧸ Ideal.span {Q}, χ x * modTopAddChar Q ψ x else 0 := by
  unfold polyGaussSum; split_ifs <;> rfl

@[simp, grind =] theorem polyGaussSum_zero
    (χ : MulChar (F[X] ⧸ Ideal.span {(0 : F[X])}) ℂ) (ψ : AddChar F ℂ) :
    polyGaussSum χ ψ = 0 := by classical simp [polyGaussSum_def]

/-- `Finset.univ` presentation of `PaperLib.Polynomial.polyGaussSum` for $Q \neq 0$. -/
theorem polyGaussSum_eq_sum {Q : F[X]} [Fintype (F[X] ⧸ Ideal.span {Q})] (hQ : Q ≠ 0)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ) :
    polyGaussSum χ ψ = ∑ x : F[X] ⧸ Ideal.span {Q}, χ x * modTopAddChar Q ψ x := by
  classical rw [polyGaussSum_def, ite_eq_left hQ, finsum_eq_sum_of_fintype]
end ModTopField

section PolyGaussSumFinite
/-- Every finite field $F$ admits a nontrivial complex additive character $\psi \neq 1$. -/
theorem exists_addChar_complex_ne_one {F : Type*} [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  exact ⟨ψ, fun h1 ↦ hψ (by rw [h1, one_apply])⟩

/-- **Bilinear orthogonality**: $\sum_y E_Q(x y)$ equals $|F|^{\deg Q}$ if $x = 0$ and $0$
otherwise, for monic $Q \in F[X]$ ($\deg Q \ge 1$) and $\psi \neq 1$. -/
theorem sum_modTopAddChar_mul {F : Type*} [Field F] [Fintype F] {Q : F[X]}
    [Fintype (F[X] ⧸ Ideal.span {Q})] (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (x : F[X] ⧸ Ideal.span {Q}) [Decidable (x = 0)] :
    ∑ y : F[X] ⧸ Ideal.span {Q}, modTopAddChar Q ψ (x * y) =
      if x = 0 then (Fintype.card F ^ Q.natDegree : ℂ) else 0 := by
  classical
  have hsum := AddChar.sum_mulShift x (isPrimitive_modTopAddChar hQ hd hψ)
  simp_rw [mul_comm _ x] at hsum
  have hcard : Fintype.card (F[X] ⧸ Ideal.span {Q}) = Fintype.card F ^ Q.natDegree := by
    rw [← Nat.card_eq_fintype_card, natCard_quotient_span_eq_card_pow hQ.ne_zero]
  by_cases hx : x = 0
  · rw [ite_eq_left hx] at hsum ⊢; rw [hsum, hcard, Nat.cast_pow]
  · rw [ite_eq_right hx] at hsum ⊢; simpa using hsum

variable {F : Type*} [Field F] [Finite F]

@[simp, grind =] theorem norm_polyGaussSum_inv {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ) :
    ‖polyGaussSum χ⁻¹ ψ‖ = ‖polyGaussSum χ ψ‖ := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · let _ := finite_quotient_span hQ
    let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
    have hconj : polyGaussSum χ⁻¹ ψ = χ (-1) * starRingEnd ℂ (polyGaussSum χ ψ) := by
      rw [polyGaussSum_eq_sum hQ, polyGaussSum_eq_sum hQ]
      exact gaussSum_inv_eq_conj χ (modTopAddChar Q ψ)
    rw [hconj, norm_mul, RCLike.norm_conj,
      show (-1 : F[X] ⧸ Ideal.span {Q}) = (-1 : (F[X] ⧸ Ideal.span {Q})ˣ).1 by simp,
      MulChar.norm_apply_unit, one_mul]

/-- **Primitive Gauss-sum shift** (`\label{lem:pd-gauss-functional-eq}`(i)): for monic $Q \in F[X]$
and primitive $\chi$, $\sum_x \chi^{-1}(x)\,E_Q(a x) = \chi(a)\,G(\chi^{-1}, \psi)$. -/
theorem sum_inv_mul_modTopAddChar_mul {Q : F[X]} [Fintype (F[X] ⧸ Ideal.span {Q})]
    (hQ : Q.Monic) (ψ : AddChar F ℂ) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) (a : F[X] ⧸ Ideal.span {Q}) :
    ∑ x : F[X] ⧸ Ideal.span {Q}, χ⁻¹ x * modTopAddChar Q ψ (a * x) =
      χ a * polyGaussSum χ⁻¹ ψ := by
  classical
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha; rw [polyGaussSum_eq_sum hQ.ne_zero, Finset.mul_sum]
    refine (Fintype.sum_bijective _ (u⁻¹ : (F[X] ⧸ Ideal.span {Q})ˣ).mulLeft_bijective _ _
      fun x ↦ ?_).symm
    rw [map_mul χ⁻¹, MulChar.inv_apply_unit χ u⁻¹, inv_inv, ← mul_assoc u.1, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul, mul_assoc]
  · rw [χ.map_nonunit ha, zero_mul]
    let _ : Fintype (F[X] ⧸ Ideal.span {Q})ˣ := Fintype.ofFinite _
    rw [← Finset.sum_filter_of_ne (p := IsUnit) fun x _ hne ↦ by
          by_contra hnu; exact hne (by rw [χ⁻¹.map_nonunit hnu, zero_mul]),
      show ∑ x ∈ Finset.univ.filter IsUnit, χ⁻¹ x * modTopAddChar Q ψ (a * x) =
          ∑ v : (F[X] ⧸ Ideal.span {Q})ˣ, χ⁻¹ v.1 * modTopAddChar Q ψ (a * v.1) from
        Finset.sum_bij (fun _ hx ↦ (Finset.mem_filter.mp hx).2.unit) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by simpa only [IsUnit.unit_spec] using congrArg Units.val h)
          (fun v _ ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isUnit⟩, Units.ext rfl⟩)
          (fun _ _ ↦ by rw [IsUnit.unit_spec])]
    obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hncop : ¬ IsCoprime A Q := mt isUnit_quotient_span_mk_iff.mpr ha
    set D : F[X] := normalize (EuclideanDomain.gcd A Q)
    have hassoc : Associated (EuclideanDomain.gcd A Q) D := (normalize_associated _).symm
    have hDA : D ∣ A := hassoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left A Q)
    obtain ⟨M, hQM⟩ : D ∣ Q := hassoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right A Q)
    have hDm : D.Monic := monic_normalize fun h0 ↦
      hQ.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
    have hD_deg : 1 ≤ D.natDegree := by
      by_contra hlt; have hD0 : D.natDegree = 0 := by omega
      have hD1 : D = 1 := by
        rw [eq_C_of_natDegree_eq_zero hD0, ← hD0, ← leadingCoeff, hDm.leadingCoeff, map_one]
      obtain ⟨u, hu⟩ : IsUnit (EuclideanDomain.gcd A Q) :=
        associated_one_iff_isUnit.mp (hD1 ▸ hassoc)
      exact hncop ⟨EuclideanDomain.gcdA A Q * u⁻¹.1, EuclideanDomain.gcdB A Q * u⁻¹.1, by
        rw [show EuclideanDomain.gcdA A Q * u⁻¹.1 * A + EuclideanDomain.gcdB A Q * u⁻¹.1 * Q =
          (A * EuclideanDomain.gcdA A Q + Q * EuclideanDomain.gcdB A Q) * u⁻¹.1 by ring,
          ← EuclideanDomain.gcd_eq_gcd_ab A Q, ← hu, Units.mul_inv]⟩
    have hM_ne : M ≠ 0 := fun h0 ↦ hQ.ne_zero (by rw [hQM, h0, mul_zero])
    have hMm : M.Monic := by
      have hlc : Q.leadingCoeff = 1 := hQ
      rwa [hQM, leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
    have hMQ : M ∣ Q := ⟨D, by rw [hQM, mul_comm]⟩
    have hM_lt : M.natDegree < Q.natDegree := by rw [hQM, natDegree_mul hDm.ne_zero hM_ne]; omega
    let π : (F[X] ⧸ Ideal.span {Q})ˣ →* (F[X] ⧸ Ideal.span {M})ˣ :=
      Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hMQ)).toMonoidHom
    obtain ⟨k₀, hk₀_ker, hk₀_ne⟩ :
        ∃ k : (F[X] ⧸ Ideal.span {Q})ˣ, k ∈ π.ker ∧ χ⁻¹ k.1 ≠ 1 := by
      by_contra hall; push Not at hall
      have hker_le : π.ker ≤ χ.toUnitHom.ker := fun k hk ↦ MonoidHom.mem_ker.mpr <| Units.ext <| by
        have h1 : χ⁻¹ k.1 * χ k.1 = 1 := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
        rwa [hall k hk, one_mul] at h1
      let e := QuotientGroup.quotientKerEquivOfSurjective π
        (unitsMap_quotient_factor_surjective hQ.ne_zero hMQ)
      let φ : MulChar (F[X] ⧸ Ideal.span {M}) ℂ :=
        MulChar.ofUnitHom ((QuotientGroup.lift π.ker χ.toUnitHom hker_le).comp e.symm.toMonoidHom)
      refine PaperLib.MulChar.isPrimitivePolyChar_iff.mp hprim M hMQ hMm hM_lt φ ?_
      apply MulChar.equivToUnitHom.injective
      rw [← MulChar.toUnitHom_eq, ← MulChar.toUnitHom_eq,
        PaperLib.MulChar.toUnitHom_inducePolyChar]
      ext v
      have hsymm : e.symm (π v) = QuotientGroup.mk v :=
        e.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
      change φ (π v).1 = (χ.toUnitHom v : ℂ); dsimp only [φ]
      rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, hsymm, QuotientGroup.lift_mk]
    have ha_inv : Ideal.Quotient.mk (Ideal.span {Q}) A * k₀.1 =
        Ideal.Quotient.mk (Ideal.span {Q}) A := by
      obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective k₀.1
      have hv : Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hMQ) k₀.1 = 1 :=
        congrArg Units.val (MonoidHom.mem_ker.mp hk₀_ker)
      rw [← hU, Ideal.Quotient.factor_mk] at hv
      obtain ⟨C₀, hU1⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hv)
      obtain ⟨B, hAB⟩ := hDA; rw [← hU, ← map_mul]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        ⟨B * C₀, by rw [show A * U - A = A * (U - 1) by ring, hAB, hU1, hQM]; ring⟩)
    refine eq_zero_of_mul_eq_self_left hk₀_ne ?_
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun v ↦ ?_
    change _ = χ⁻¹ (k₀ * v).1 *
      modTopAddChar Q ψ (Ideal.Quotient.mk (Ideal.span {Q}) A * (k₀ * v).1)
    rw [Units.val_mul, map_mul χ⁻¹, ← mul_assoc (Ideal.Quotient.mk _ A), ha_inv, mul_assoc]
end PolyGaussSumFinite

section PrimitiveGaussSumNorm
/-- **Plancherel squared-norm identity** (`\label{lem:pd-gauss-functional-eq}`(i)):
$\|G(\chi, \psi)\|^2 = |F|^{\deg Q}$ for monic $Q$ ($\deg Q \ge 1$), $\psi \neq 1$, and
primitive $\chi$. -/
theorem norm_polyGaussSum_sq {F : Type*} [Field F] [Fintype F] {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ‖polyGaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) ^ Q.natDegree := by
  classical
  let _ := finite_quotient_span hQ.ne_zero
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
  set E := modTopAddChar Q ψ
  have hsum_unit : ∑ a, χ a * starRingEnd ℂ (χ a) = (polyTotient Q : ℂ) := by
    simp_rw [starRingEnd_apply, MulChar.star_apply_complex, ← MulChar.mul_apply, mul_inv_cancel]
    rw [PaperLib.MulChar.sum_quotient_span_apply hQ.ne_zero 1, ite_eq_left rfl]
  have hrhs : ∑ a, (χ a * polyGaussSum χ⁻¹ ψ) * starRingEnd ℂ (χ a * polyGaussSum χ⁻¹ ψ) =
      (polyTotient Q : ℂ) * ((‖polyGaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsum_unit, Complex.ofReal_pow, ← norm_polyGaussSum_inv χ ψ, ← Complex.mul_conj',
      Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul]; ring
  have hlhs : ∑ a, (∑ x, χ⁻¹ x * E (a * x)) * starRingEnd ℂ (∑ y, χ⁻¹ y * E (a * y)) =
      (polyTotient Q : ℂ) * ((Fintype.card F : ℝ) ^ Q.natDegree : ℂ) := by
    have hexp : ∀ a, (∑ x, χ⁻¹ x * E (a * x)) * starRingEnd ℂ (∑ y, χ⁻¹ y * E (a * y)) =
        ∑ x, ∑ y, (χ⁻¹ x * χ y) * E ((x - y) * a) := fun a ↦ by
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [RingHom.map_mul, ← Complex.inv_eq_conj (E.norm_apply (a * y)), ← AddChar.map_neg_eq_inv,
        starRingEnd_apply, MulChar.star_inv_apply_complex, show χ⁻¹ x * E (a * x) *
          (χ y * E (-(a * y))) = (χ⁻¹ x * χ y) * (E (a * x) * E (-(a * y))) by ring,
        ← AddChar.map_add_eq_mul, show a * x + -(a * y) = (x - y) * a by ring]
    simp_rw [hexp]; rw [Finset.sum_comm]
    trans ∑ x, (χ⁻¹ x * χ x) * (Fintype.card F ^ Q.natDegree : ℂ)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
      have hinner : ∀ y, (∑ a, (χ⁻¹ x * χ y) * E ((x - y) * a)) =
          if y = x then (χ⁻¹ x * χ x) * (Fintype.card F ^ Q.natDegree : ℂ) else 0 := fun y ↦ by
        rw [← Finset.mul_sum, sum_modTopAddChar_mul hQ hd hψ (x - y), sub_eq_zero]
        by_cases hyx : y = x
        · rw [ite_eq_left hyx.symm, ite_eq_left hyx, hyx]
        · rw [ite_eq_right (Ne.symm hyx), ite_eq_right hyx, mul_zero]
      simp_rw [hinner]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
    · rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ ↦ by
          rw [← MulChar.mul_apply, inv_mul_cancel],
        PaperLib.MulChar.sum_quotient_span_apply hQ.ne_zero 1, ite_eq_left rfl]; push_cast; rfl
  have heq : (polyTotient Q : ℂ) * ((‖polyGaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) =
      (polyTotient Q : ℂ) * ((Fintype.card F : ℝ) ^ Q.natDegree : ℂ) := by
    rw [← hrhs, ← hlhs]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [sum_inv_mul_modTopAddChar_mul hQ ψ hprim a]
  exact Complex.ofReal_injective (by
    simpa using mul_left_cancel₀ (Nat.cast_ne_zero.mpr (polyTotient_pos hQ.ne_zero).ne') heq)

/-- **Exact Gauss-sum norm** (`\label{lem:pd-gauss-functional-eq}`(i)):
$\|G(\chi, \psi)\| = (\sqrt{|F|})^{\deg Q}$ for monic $Q$ ($\deg Q \ge 1$), $\psi \neq 1$, and
primitive $\chi$. -/
theorem norm_polyGaussSum {F : Type*} [Field F] [Fintype F] {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ‖polyGaussSum χ ψ‖ = Real.sqrt (Fintype.card F) ^ Q.natDegree := by
  have hsq := norm_polyGaussSum_sq hQ hd hψ hprim
  rw [show (Fintype.card F : ℝ) ^ Q.natDegree = (Real.sqrt (Fintype.card F) ^ Q.natDegree) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]] at hsq
  simpa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)] using congrArg Real.sqrt hsq

/-- Nonvanishing of `polyGaussSum` for primitive $\chi$ modulo monic $Q$ ($\deg Q \ge 1$) and
$\psi \neq 1$. -/
theorem polyGaussSum_ne_zero {F : Type*} [Field F] [Finite F] {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    polyGaussSum χ ψ ≠ 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [← norm_ne_zero_iff, norm_polyGaussSum hQ hd hψ hprim]
  exact pow_ne_zero _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
end PrimitiveGaussSumNorm

section ConstGaussSumDef
variable {F : Type*} [Field F]

private lemma isOddAtInfty_inv {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ) : PaperLib.MulChar.IsOddAtInfty χ⁻¹ := by
  obtain ⟨c, hc⟩ := PaperLib.MulChar.isOddAtInfty_iff.mp hodd
  refine PaperLib.MulChar.isOddAtInfty_iff.mpr ⟨c, fun h1 ↦ hc ?_⟩
  have hcop : IsCoprime (C c.1) Q := ⟨C c⁻¹.1, 0, by simp [← map_mul]⟩
  have hmul : PaperLib.MulChar.polyEval χ⁻¹ (C c.1) * PaperLib.MulChar.polyEval χ (C c.1) = 1 := by
    classical
    rw [← PaperLib.MulChar.mul_polyEval, inv_mul_cancel, PaperLib.MulChar.one_polyEval,
      ite_eq_left hcop]
  rwa [h1, one_mul] at hmul

private noncomputable def constRestrictionMulChar {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : MulChar F ℂ :=
  MulChar.ofUnitHom
    (χ.toUnitHom.comp (Units.map (algebraMap F (F[X] ⧸ Ideal.span {Q})).toMonoidHom))

private lemma constRestrictionMulChar_unit {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (c : Fˣ) :
    constRestrictionMulChar χ c.1 = PaperLib.MulChar.polyEval χ (C c.1) := by
  rw [PaperLib.MulChar.polyEval_C, constRestrictionMulChar, MulChar.ofUnitHom_eq,
    MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply, MulChar.toUnitHom_eq,
    MulChar.coe_equivToUnitHom]; rfl

/-- Constant-field Gauss sum $g_\infty(\chi, \psi) := \sum_{c \in F^\times} \chi(c)\,\psi(c)$. -/
noncomputable def constGaussSum {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ) : ℂ :=
  ∑ᶠ c : Fˣ, PaperLib.MulChar.polyEval χ (C c.1) * ψ c.1

/-- `Finset.univ` evaluation of `PaperLib.Polynomial.constGaussSum` under `[Fintype Fˣ]`. -/
theorem constGaussSum_def [Fintype Fˣ] {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (ψ : AddChar F ℂ) :
    constGaussSum χ ψ = ∑ c : Fˣ, PaperLib.MulChar.polyEval χ (C c.1) * ψ c.1 :=
  finsum_eq_sum_of_fintype _

/-- **Norm of the conjugate constant-field Gauss sum** (`\label{lem:pd-gauss-functional-eq}`(ii)):
if $\chi$ is odd at infinity and $\psi \neq 1$, $\|g_\infty(\chi^{-1}, \psi)\| = \sqrt{|F|}$. -/
theorem norm_constGaussSum_inv [Fintype F] {Q : F[X]}
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : ‖constGaussSum χ⁻¹ ψ‖ = Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨c₀, hc₀⟩ := PaperLib.MulChar.isOddAtInfty_iff.mp (isOddAtInfty_inv hodd)
  have hne1 : constRestrictionMulChar χ⁻¹ ≠ 1 :=
    fun h1 ↦ hc₀ (by rw [← constRestrictionMulChar_unit, h1, MulChar.one_apply c₀.isUnit])
  have heq : constGaussSum χ⁻¹ ψ = gaussSum (constRestrictionMulChar χ⁻¹) ψ := by
    rw [constGaussSum_def, gaussSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)),
      (constRestrictionMulChar χ⁻¹).map_nonunit not_isUnit_zero, zero_mul, add_zero]
    exact Finset.sum_bij (fun c _ ↦ c.1)
      (fun c _ ↦ Finset.mem_erase.mpr ⟨c.ne_zero, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Units.ext h)
      (fun a ha ↦ ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
      (fun c _ ↦ by rw [constRestrictionMulChar_unit])
  rw [heq]; exact TauCeti.norm_gaussSum hne1 (AddChar.IsPrimitive.of_ne_one hψ)
end ConstGaussSumDef

section OddPrimitiveFunctionalEq
private lemma monicOfCoeff_eq_X_pow_add_sum {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (a : Fin n → K) :
    TauCeti.Polynomial.monicOfCoeff a = X ^ n + ∑ j : Fin n, C (a j) * X ^ (j : ℕ) := by
  ext k; rw [coeff_add, coeff_X_pow, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_boole]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, zero_add, TauCeti.Polynomial.coeff_monicOfCoeff a ⟨k, hlt⟩,
      Finset.sum_eq_single ⟨k, hlt⟩ (fun j _ hj ↦ ite_eq_right fun hkj ↦ hj (Fin.ext hkj.symm))
        (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  · rw [ite_eq_left rfl, TauCeti.Polynomial.coeff_monicOfCoeff_self,
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right j.2.ne', add_zero]
  · rw [ite_eq_right hgt.ne', zero_add,
      coeff_eq_zero_of_natDegree_lt (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact hgt),
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right (j.2.trans hgt).ne']

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M] (φ : AddChar A M)
    (s : Finset ι) (f : ι → A) : φ (∑ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, φ.map_add_eq_mul, ih]

private lemma modTopAddChar_mk_C_mul {F : Type*} [Field F] {Q : F[X]} (hQ : Q.Monic)
    (ψ : AddChar F ℂ) (b : F) (p : F[X]) :
    modTopAddChar Q ψ (Ideal.Quotient.mk (Ideal.span {Q}) (C b * p)) =
      ψ (b * (p %ₘ Q).coeff (Q.natDegree - 1)) := by
  rw [modTopAddChar_mk hQ, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

private lemma coeff_monic_mul_X_pow_modByMonic {F : Type*} [Field F] {Q h : F[X]} (hQ : Q.Monic)
    (hh : h.Monic) {k : ℕ} (hdeg : h.natDegree + k ≤ Q.natDegree - 1) (hd : 1 ≤ Q.natDegree) :
    ((h * X ^ k) %ₘ Q).coeff (Q.natDegree - 1) =
      if h.natDegree + k = Q.natDegree - 1 then 1 else 0 := by
  have hm : (h * X ^ k).Monic := hh.mul (monic_X_pow k)
  have hnd : (h * X ^ k).natDegree = h.natDegree + k := by
    rw [hh.natDegree_mul (monic_X_pow k), natDegree_X_pow]
  rw [(modByMonic_eq_self_iff hQ).mpr (by
    rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hQ.ne_zero, hnd]
    exact Nat.cast_lt.mpr (by omega))]
  split_ifs with heq
  · rw [← heq, ← hnd, hm.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

variable {F : Type*} [Field F] [Fintype F]

private lemma sum_monicOfDegreeFinset_modTopAddChar {Q h : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hh : h.Monic)
    (hh_lt : h.natDegree < Q.natDegree) {n : ℕ} (hn : n < Q.natDegree) (c : Fˣ) :
    ∑ f ∈ monicOfDegreeFinset F n,
        modTopAddChar Q ψ (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h * f)) =
      if h.natDegree < Q.natDegree - 1 - n then (Fintype.card F : ℂ) ^ n
      else if h.natDegree = Q.natDegree - 1 - n then ψ c.1 * (Fintype.card F : ℂ) ^ n
      else 0 := by
  classical
  rw [monicOfDegreeFinset_def, Finset.sum_map]
  change ∑ a : Fin n → F, modTopAddChar Q ψ
    (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h * TauCeti.Polynomial.monicOfCoeff a)) = _
  let w : Fin n → F := fun j ↦ c.1 * ((h * X ^ (j : ℕ)) %ₘ Q).coeff (Q.natDegree - 1)
  have hexpand : ∀ a : Fin n → F,
      modTopAddChar Q ψ
        (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h * TauCeti.Polynomial.monicOfCoeff a)) =
        ψ (c.1 * ((h * X ^ n) %ₘ Q).coeff (Q.natDegree - 1)) * ∏ j : Fin n, ψ (a j * w j) :=
    fun a ↦ by
      rw [show C c.1 * h * TauCeti.Polynomial.monicOfCoeff a =
            C c.1 * (h * X ^ n) + ∑ j : Fin n, C (a j * c.1) * (h * X ^ (j : ℕ)) by
          rw [monicOfCoeff_eq_X_pow_add_sum, mul_add, Finset.mul_sum]
          exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring),
        map_add, AddChar.map_add_eq_mul, modTopAddChar_mk_C_mul hQ, map_sum, addChar_map_sum]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
        rw [modTopAddChar_mk_C_mul hQ]; dsimp only [w]; ring_nf)
  rw [Finset.sum_congr rfl fun a _ ↦ hexpand a, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (j : Fin n) (b : F) ↦ ψ (b * w j))]
  simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  by_cases hle : h.natDegree ≤ Q.natDegree - 1 - n
  · have hw0 : ∀ j : Fin n, w j = 0 := fun j ↦ by
      dsimp only [w]
      rw [coeff_monic_mul_X_pow_modByMonic hQ hh (by omega) hd, ite_eq_right (by omega), mul_zero]
    rw [Finset.prod_congr rfl fun j _ ↦ by rw [hw0 j, ite_eq_left rfl], Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [ite_eq_left hlt, coeff_monic_mul_X_pow_modByMonic hQ hh (by omega) hd,
        ite_eq_right (by omega), mul_zero, AddChar.map_zero_eq_one, one_mul]
    · rw [ite_eq_right (by omega), ite_eq_left heq,
        coeff_monic_mul_X_pow_modByMonic hQ hh (by omega) hd, ite_eq_left (by omega), mul_one]
  · let j₀ : Fin n := ⟨Q.natDegree - 1 - h.natDegree, by omega⟩
    have hw_ne : w j₀ ≠ 0 := by
      dsimp only [w, j₀]
      rw [coeff_monic_mul_X_pow_modByMonic hQ hh (by omega) hd, ite_eq_left (by omega), mul_one]
      exact c.ne_zero
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hw_ne]), mul_zero]

private lemma sum_quotient_eq_sum_fin_monicOfDegreeFinset_units {Q : F[X]}
    [Fintype (F[X] ⧸ Ideal.span {Q})] [Fintype Fˣ] (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    (Φ : (F[X] ⧸ Ideal.span {Q}) → ℂ) (hΦ0 : Φ 0 = 0) :
    ∑ x : F[X] ⧸ Ideal.span {Q}, Φ x =
      ∑ m : Fin Q.natDegree, ∑ h ∈ monicOfDegreeFinset F m.1, ∑ c : Fˣ,
        Φ (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h)) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F[X] ⧸ Ideal.span {Q})), hΦ0, add_zero]
  let S : Finset (Σ m : Fin Q.natDegree, F[X] × Fˣ) :=
    Finset.univ.sigma fun m ↦ monicOfDegreeFinset F m.1 ×ˢ Finset.univ
  have hS : ∀ {p : Σ _ : Fin Q.natDegree, F[X] × Fˣ},
      p ∈ S → p.2.1.Monic ∧ p.2.1.natDegree = p.1.1 :=
    fun hp ↦ mem_monicOfDegreeFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
  rw [show (∑ m : Fin Q.natDegree, ∑ h ∈ monicOfDegreeFinset F m.1, ∑ c : Fˣ,
        Φ (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h))) =
      ∑ p ∈ S, Φ (Ideal.Quotient.mk (Ideal.span {Q}) (C p.2.2.1 * p.2.1)) by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun m _ ↦
      (Finset.sum_product (monicOfDegreeFinset F m.1) (Finset.univ : Finset Fˣ)
        (fun p ↦ Φ (Ideal.Quotient.mk (Ideal.span {Q}) (C p.2.1 * p.1)))).symm]
  refine (Finset.sum_bij (fun p _ ↦ Ideal.Quotient.mk (Ideal.span {Q}) (C p.2.2.1 * p.2.1))
    ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp; obtain ⟨hh_mon, hh_deg⟩ := hS hp
    exact Finset.mem_erase.mpr ⟨fun h0 ↦ mul_ne_zero (C_ne_zero.mpr p.2.2.ne_zero) hh_mon.ne_zero
      (eq_of_mk_eq_of_natDegree_lt (h0.trans (map_zero _).symm)
        (by rw [natDegree_C_mul p.2.2.ne_zero, hh_deg]; exact p.1.2)
        (by rw [natDegree_zero]; omega)), Finset.mem_univ _⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hh₁_mon, hh₁_deg⟩ := hS hp₁; obtain ⟨hh₂_mon, hh₂_deg⟩ := hS hp₂
    have hpoly_eq := eq_of_mk_eq_of_natDegree_lt heq
      (by rw [natDegree_C_mul p₁.2.2.ne_zero, hh₁_deg]; exact p₁.1.2)
      (by rw [natDegree_C_mul p₂.2.2.ne_zero, hh₂_deg]; exact p₂.1.2)
    have hm_eq : p₁.1 = p₂.1 := Fin.ext <| by
      have hnd := congrArg natDegree hpoly_eq
      rwa [natDegree_C_mul p₁.2.2.ne_zero, natDegree_C_mul p₂.2.2.ne_zero, hh₁_deg, hh₂_deg] at hnd
    have hc_eq : p₁.2.2 = p₂.2.2 := Units.ext <| by
      have hlc := congrArg leadingCoeff hpoly_eq
      rwa [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
        hh₁_mon.leadingCoeff, hh₂_mon.leadingCoeff, mul_one, mul_one] at hlc
    have hh_eq := mul_left_cancel₀ (C_ne_zero.mpr p₂.2.2.ne_zero) (hc_eq ▸ hpoly_eq)
    rcases p₁ with ⟨m₁, h₁, c₁⟩; rcases p₂ with ⟨m₂, h₂, c₂⟩
    dsimp only at hm_eq hh_eq hc_eq; subst hm_eq hh_eq hc_eq; rfl
  · intro x hx; obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
    set r : F[X] := A %ₘ Q
    have hmk_r : Ideal.Quotient.mk (Ideal.span {Q}) r = _ := quotient_mk_modByMonic Q A
    have hr0 : r ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx).1 (by rw [← hmk_r, h0, map_zero])
    have hr_lt : r.natDegree < Q.natDegree :=
      natDegree_modByMonic_lt A hQ fun h1 ↦ by subst h1; simp at hd
    let c : Fˣ := Units.mk0 r.leadingCoeff (leadingCoeff_ne_zero.mpr hr0)
    let h : F[X] := C c⁻¹.1 * r
    have hcr : C c.1 * h = r := by
      dsimp only [h]; rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        map_one, one_mul]
    have hh_mon : h.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C]
      exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hr0)
    exact ⟨⟨⟨r.natDegree, hr_lt⟩, (h, c)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨mem_monicOfDegreeFinset.mpr ⟨hh_mon, natDegree_C_mul c⁻¹.ne_zero⟩,
        Finset.mem_univ _⟩⟩, by dsimp only; rw [hcr, hmk_r]⟩

/-- **Degree-slice Gauss-sum functional equation** (`\label{lem:pd-gauss-functional-eq}`(ii)):
$G(\chi^{-1}, \psi) \sum_{f \in \mathcal{M}_{n, |F|}} \chi(f) = |F|^n\,g_\infty(\chi^{-1}, \psi)
\sum_{h \in \mathcal{M}_{\deg Q - 1 - n, |F|}} \chi^{-1}(h)$ for $n < \deg Q$. -/
theorem polyGaussSum_inv_mul_sum_monicOfDegreeFinset {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ) (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : n < Q.natDegree) :
    polyGaussSum χ⁻¹ ψ * (∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f) =
      (Fintype.card F : ℂ) ^ n * constGaussSum χ⁻¹ ψ *
        (∑ h ∈ monicOfDegreeFinset F (Q.natDegree - 1 - n), PaperLib.MulChar.polyEval χ⁻¹ h) := by
  classical
  let _ := finite_quotient_span hQ.ne_zero
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
  have _ : Nontrivial (F[X] ⧸ Ideal.span {Q}) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega)
  have hlhs_expand :
      polyGaussSum χ⁻¹ ψ * (∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f) =
      ∑ x, χ⁻¹ x * (∑ f ∈ monicOfDegreeFinset F n,
        modTopAddChar Q ψ (x * Ideal.Quotient.mk (Ideal.span {Q}) f)) := by
    have hterm : ∀ f ∈ monicOfDegreeFinset F n,
        polyGaussSum χ⁻¹ ψ * PaperLib.MulChar.polyEval χ f =
        ∑ x, χ⁻¹ x * modTopAddChar Q ψ (x * Ideal.Quotient.mk (Ideal.span {Q}) f) := fun f _ ↦ by
      rw [mul_comm, PaperLib.MulChar.polyEval_def, ← sum_inv_mul_modTopAddChar_mul hQ ψ hprim]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm x]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs_expand, sum_quotient_eq_sum_fin_monicOfDegreeFinset_units hQ hd _
    (by rw [χ⁻¹.map_nonunit not_isUnit_zero, zero_mul])]
  let m₀ : Fin Q.natDegree := ⟨Q.natDegree - 1 - n, by omega⟩
  have hcongr : ∀ (m : Fin Q.natDegree), ∀ h ∈ monicOfDegreeFinset F m.1,
      (∑ c : Fˣ, χ⁻¹ (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h)) *
        ∑ f ∈ monicOfDegreeFinset F n, modTopAddChar Q ψ
          (Ideal.Quotient.mk (Ideal.span {Q}) (C c.1 * h) *
            Ideal.Quotient.mk (Ideal.span {Q}) f)) =
        if m = m₀ then
          (Fintype.card F : ℂ) ^ n * constGaussSum χ⁻¹ ψ * PaperLib.MulChar.polyEval χ⁻¹ h
        else 0 :=
    fun m h hh ↦ by
      obtain ⟨hh_mon, hh_deg⟩ := mem_monicOfDegreeFinset.mp hh
      simp_rw [← PaperLib.MulChar.polyEval_def, PaperLib.MulChar.polyEval_mul, ← map_mul,
        sum_monicOfDegreeFinset_modTopAddChar hQ hd hψ hh_mon (hh_deg ▸ m.2) hn _, hh_deg]
      rcases lt_trichotomy m.1 (Q.natDegree - 1 - n) with hlt | heq | hgt
      · rw [ite_eq_right (fun hm ↦ hlt.ne (congrArg Fin.val hm))]; simp_rw [ite_eq_left hlt]
        rw [show ∑ c : Fˣ,
            (PaperLib.MulChar.polyEval χ⁻¹ (C c.1) * PaperLib.MulChar.polyEval χ⁻¹ h) *
              (Fintype.card F : ℂ) ^ n =
            (∑ c : Fˣ, PaperLib.MulChar.polyEval χ⁻¹ (C c.1)) *
              (PaperLib.MulChar.polyEval χ⁻¹ h * (Fintype.card F : ℂ) ^ n) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          PaperLib.MulChar.sum_units_polyEval_C_eq_zero (isOddAtInfty_inv hodd), zero_mul]
      · rw [ite_eq_left (Fin.ext heq)]
        simp_rw [ite_eq_right (by omega : ¬ m.1 < Q.natDegree - 1 - n), ite_eq_left heq]
        rw [constGaussSum_def, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [ite_eq_right (fun hm ↦ hgt.ne' (congrArg Fin.val hm))]
        simp_rw [ite_eq_right (by omega : ¬ m.1 < Q.natDegree - 1 - n), ite_eq_right hgt.ne',
          mul_zero]; exact Finset.sum_const_zero
  trans ∑ m : Fin Q.natDegree, if m = m₀ then
      (Fintype.card F : ℂ) ^ n * constGaussSum χ⁻¹ ψ *
        ∑ h ∈ monicOfDegreeFinset F m.1, PaperLib.MulChar.polyEval χ⁻¹ h else 0
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_congr rfl (hcongr m)]
    by_cases hm : m = m₀
    · simp_rw [ite_eq_left hm]; exact (Finset.mul_sum _ _ _).symm
    · simp_rw [ite_eq_right hm]; exact Finset.sum_const_zero
  · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m₀)]

/-- **Exact norm of the top degree-slice sum** (`\label{lem:pd-gauss-functional-eq}`(ii)):
$\bigl\|\sum_{f \in \mathcal{M}_{\deg Q - 1, |F|}} \chi(f)\bigr\| = (\sqrt{|F|})^{\deg Q - 1}$. -/
theorem norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ) (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ‖∑ f ∈ monicOfDegreeFinset F (Q.natDegree - 1), PaperLib.MulChar.polyEval χ f‖ =
      Real.sqrt (Fintype.card F) ^ (Q.natDegree - 1) := by
  obtain ⟨ψ, hψ⟩ := exists_addChar_complex_ne_one (F := F)
  have hfe := polyGaussSum_inv_mul_sum_monicOfDegreeFinset hQ hd hodd hprim hψ
    (by omega : Q.natDegree - 1 < Q.natDegree)
  rw [Nat.sub_self, monicOfDegreeFinset_zero, Finset.sum_singleton, PaperLib.MulChar.polyEval_one,
    mul_one] at hfe
  have hnorm := congrArg norm hfe
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_polyGaussSum_inv,
    norm_polyGaussSum hQ hd hψ hprim, norm_constGaussSum_inv hodd hψ] at hnorm
  set s : ℝ := Real.sqrt (Fintype.card F)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [show s ^ Q.natDegree = s ^ (Q.natDegree - 1) * s by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ],
      show (Fintype.card F : ℝ) = s ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg _)).symm, ← pow_mul,
      show 2 * (Q.natDegree - 1) = (Q.natDegree - 1) + (Q.natDegree - 1) by omega, pow_add] at hnorm
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hs_pos.ne') hs_pos.ne')
    (by linear_combination hnorm)

/-- Nonvanishing of the top degree-slice sum for odd primitive $\chi$. -/
theorem sum_monicOfDegreeFinset_sub_one_ne_zero_of_odd_primitive {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ) (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ∑ f ∈ monicOfDegreeFinset F (Q.natDegree - 1), PaperLib.MulChar.polyEval χ f ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive hQ hd hodd hprim]
  exact pow_ne_zero _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'

/-- **Unit-norm root-number functional equation** (`\label{lem:pd-gauss-functional-eq}`(ii)):
$(\sqrt{|F|})^{\deg Q - 1} \sum_{f \in \mathcal{M}_{n, |F|}} \chi(f) = \varepsilon\,|F|^n
\sum_{h \in \mathcal{M}_{\deg Q - 1 - n, |F|}} \chi^{-1}(h)$ with $\|\varepsilon\| = 1$. -/
theorem exists_unit_norm_functional_eq {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ) (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ n < Q.natDegree,
      (Real.sqrt (Fintype.card F) : ℂ) ^ (Q.natDegree - 1) *
        (∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f) =
        ε * (Fintype.card F : ℂ) ^ n *
          (∑ h ∈ monicOfDegreeFinset F (Q.natDegree - 1 - n), PaperLib.MulChar.polyEval χ⁻¹ h) := by
  obtain ⟨ψ, hψ⟩ := exists_addChar_complex_ne_one (F := F)
  have hs_pos : 0 < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hG_norm : ‖polyGaussSum χ⁻¹ ψ‖ = Real.sqrt (Fintype.card F) ^ Q.natDegree := by
    rw [norm_polyGaussSum_inv, norm_polyGaussSum hQ hd hψ hprim]
  have hG_ne : polyGaussSum χ⁻¹ ψ ≠ 0 := by
    rw [← norm_ne_zero_iff, hG_norm]; exact pow_ne_zero _ hs_pos.ne'
  refine ⟨(((Real.sqrt (Fintype.card F) : ℂ) ^ (Q.natDegree - 1) * constGaussSum χ⁻¹ ψ) /
      polyGaussSum χ⁻¹ ψ), ?_, fun n hn ↦ ?_⟩
  · rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hs_pos.le,
      norm_constGaussSum_inv hodd hψ, hG_norm, ← pow_succ, Nat.sub_add_cancel hd]
    exact div_self (pow_ne_zero _ hs_pos.ne')
  · have hfe := polyGaussSum_inv_mul_sum_monicOfDegreeFinset hQ hd hodd hprim hψ hn
    apply mul_left_cancel₀ hG_ne
    rw [show polyGaussSum χ⁻¹ ψ * ((Real.sqrt (Fintype.card F) : ℂ) ^ (Q.natDegree - 1) *
          ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f) =
      (Real.sqrt (Fintype.card F) : ℂ) ^ (Q.natDegree - 1) *
        (polyGaussSum χ⁻¹ ψ *
          ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f) by ring, hfe]
    field_simp [hG_ne]
end OddPrimitiveFunctionalEq

section Witnesses
/-- **Sharpness of $\psi \neq 1$**: $G(\chi, 1) = 0$ for $\chi \neq 1$ modulo $Q \neq 0$. -/
theorem polyGaussSum_one_right {F : Type*} [Field F] [Finite F] {Q : F[X]} (hQ : Q ≠ 0)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) : polyGaussSum χ 1 = 0 := by
  let _ := finite_quotient_span hQ
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
  rw [polyGaussSum_eq_sum hQ, show (∑ x, χ x * modTopAddChar Q 1 x) = gaussSum χ (modTopAddChar Q 1)
    from rfl, modTopAddChar_one]; exact gaussSum_one_right hχ

/-- **Non-vacuity witness over $\mathbb{F}_5$** ($Q = X(X - 1)$): $\exists \psi \neq 1$ and
$\chi \in \mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q)$ with $\|G(\chi, \psi)\| = 5$ and
$\bigl\|\sum_{f \in \mathcal{M}_{1, 5}} \chi(f)\bigr\| = \sqrt{5}$. -/
theorem exists_oddPrimitive_gaussSum_zmod_five :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (ψ : AddChar (ZMod 5) ℂ) (χ : MulChar ((ZMod 5)[X] ⧸
        Ideal.span {((X : (ZMod 5)[X]) * (X - C 1))}) ℂ),
      ψ ≠ 1 ∧ χ ∈ oddPrimitiveChars ((X : (ZMod 5)[X]) * (X - C 1)) ∧
        ‖polyGaussSum χ ψ‖ = 5 ∧
        ‖∑ f ∈ monicOfDegreeFinset (ZMod 5) 1, PaperLib.MulChar.polyEval χ f‖ = Real.sqrt 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Q : (ZMod 5)[X] := X * (X - C 1)
  have hQ_mon : Q.Monic := monic_X.mul (monic_X_sub_C (1 : ZMod 5))
  have hQ_deg : Q.natDegree = 2 := by
    dsimp only [Q]; rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
  have hsq : Squarefree Q := squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr ⟨1, -1, by simp⟩,
    irreducible_X.squarefree, (irreducible_X_sub_C (1 : ZMod 5)).squarefree⟩
  obtain ⟨ψ, hψ⟩ := exists_addChar_complex_ne_one (F := ZMod 5)
  obtain ⟨χ, hχ⟩ := oddPrimitiveChars_nonempty hQ_mon hsq (by omega) (by rw [hQ_deg, ZMod.card])
  obtain ⟨hodd, hprim⟩ := (mem_oddPrimitiveChars hQ_mon.ne_zero).mp hχ
  refine ⟨ψ, χ, hψ, hχ, ?_, ?_⟩
  · rw [norm_polyGaussSum hQ_mon (by omega) hψ hprim, hQ_deg, ZMod.card]
    exact Real.sq_sqrt (by positivity)
  · simpa [hQ_deg, ZMod.card] using
      norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive hQ_mon (by omega) hodd hprim
end Witnesses
end PaperLib.Polynomial
