module

public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.LinearAlgebra.Submodule.FiniteUnion
import PaperLib.NumberTheory.DiophantineApproximation.LaurentBivar
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Centered Sublattice Coset Representatives and Bivariate Resultant Zero Estimate

Triangular-basis centered coset representatives for finite-index subgroups $L \le \mathbb{Z}^2$,
bivariate resultant zero estimate on sublattice sumsets $(S_1, S_2, S_{12})$ over $\mathbb{Q}$, and
row-independence nonsingular column extraction.

## Main declarations

- `exists_centered_coset_finset_shift`: centered coset system of cardinality $d$ bounded in
  weighted $\ell_1$-norm by `if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2`.
- `evalBivar_sum_rat`: finite-sum linearity of `Polynomial.evalEval` over $\mathbb{Q}$.
- `zero_estimate_rat_sublattice`: lifted-triangle resultant zero estimate on sublattice sumsets.
- `exists_det_ne_zero_of_row_li_rat`: injective column selection for linearly independent rational
  rows, with concrete $2 \times 2$ ground witness `exists_det_ne_zero_ground_two`.
-/

public section

open Polynomial Finset
open scoped Matrix

namespace NumberTheory.DiophantineApproximation.PadicSublatBase

/-! ### 1. Centered Triangular Sublattice Coset Representatives -/

private theorem centered_Icc_norm_le_shift {g₁ g₂ d : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hmul : g₁ * g₂ = d) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) {x y : ℤ}
    (hx : x ∈ Finset.Icc (-((g₁ / 2 : ℕ) : ℤ)) (((g₁ - 1) / 2 : ℕ) : ℤ))
    (hy : y ∈ Finset.Icc (-((g₂ / 2 : ℕ) : ℤ)) (((g₂ - 1) / 2 : ℕ) : ℤ)) :
    a₁ * |(x : ℝ)| + a₂ * |(y : ℝ)| ≤ if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2 := by
  rw [Finset.mem_Icc] at hx hy
  have hx_abs : |(x : ℝ)| ≤ (g₁ : ℝ) / 2 := abs_le.mpr
    ⟨by linarith [show -(g₁ : ℝ) ≤ 2 * (x : ℝ) by exact_mod_cast (by omega : -(g₁ : ℤ) ≤ 2 * x)],
     by linarith [show 2 * (x : ℝ) ≤ (g₁ : ℝ) by exact_mod_cast (by omega : 2 * x ≤ (g₁ : ℤ))]⟩
  have hy_abs : |(y : ℝ)| ≤ (g₂ : ℝ) / 2 := abs_le.mpr
    ⟨by linarith [show -(g₂ : ℝ) ≤ 2 * (y : ℝ) by exact_mod_cast (by omega : -(g₂ : ℤ) ≤ 2 * y)],
     by linarith [show 2 * (y : ℝ) ≤ (g₂ : ℝ) by exact_mod_cast (by omega : 2 * y ≤ (g₂ : ℤ))]⟩
  split_ifs with hd1
  · subst hd1
    have hg1_1 : g₁ = 1 := by nlinarith
    have hg2_1 : g₂ = 1 := by nlinarith
    subst hg1_1
    subst hg2_1
    simp [show x = 0 by omega, show y = 0 by omega]
  · have hm1 : a₁ ≤ max a₁ a₂ := le_max_left a₁ a₂
    have hm2 : a₂ ≤ max a₁ a₂ := le_max_right a₁ a₂
    have hmax_pos : 0 < max a₁ a₂ := ha₁.trans_le hm1
    by_cases h1 : g₁ = 1
    · subst h1
      rw [one_mul] at hmul
      subst hmul
      rw [show x = 0 by omega, Int.cast_zero, abs_zero, mul_zero, zero_add]
      nlinarith [hy_abs, hm2, hmax_pos, Nat.cast_nonneg (α := ℝ) g₂]
    · by_cases h2 : g₂ = 1
      · subst h2
        rw [mul_one] at hmul
        subst hmul
        rw [show y = 0 by omega, Int.cast_zero, abs_zero, mul_zero, add_zero]
        nlinarith [hx_abs, hm1, hmax_pos, Nat.cast_nonneg (α := ℝ) g₁]
      · have hg₁2 : 2 ≤ g₁ := by omega
        have hg₂2 : 2 ≤ g₂ := by omega
        have hsum_r : (g₁ : ℝ) + (g₂ : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (by nlinarith : g₁ + g₂ ≤ d)
        nlinarith [abs_nonneg (x : ℝ), abs_nonneg (y : ℝ), hx_abs, hy_abs, hm1, hm2, hmax_pos]

/-- **Centered Triangular Coset System**: every subgroup $L \le \mathbb{Z} \times \mathbb{Z}$ of
finite index $d \ge 1$ admits a finite coset transversal $R_{\mathrm{cos}}$ of cardinality $d$
whose elements satisfy $a_1 |c_1| + a_2 |c_2| \le 0$ for $d = 1$ and $\le d \max(a_1, a_2) / 2$ for
$d \ge 2$. -/
theorem exists_centered_coset_finset_shift (L : AddSubgroup (ℤ × ℤ)) {d : ℕ} (hd : 1 ≤ d)
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∃ (R_cos : Finset (ℤ × ℤ)) (e_cos : ((ℤ × ℤ) ⧸ L) ≃ ↥R_cos),
      R_cos.card = d ∧
      (∀ c ∈ R_cos, a₁ * |(c.1 : ℝ)| + a₂ * |(c.2 : ℝ)| ≤
        if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2) ∧
      (∀ q : (ℤ × ℤ) ⧸ L, QuotientAddGroup.mk (e_cos q).1 = q) := by
  classical
  have : Finite ((ℤ × ℤ) ⧸ L) := Nat.finite_of_card_ne_zero (hcard ▸ by omega)
  have hd_mem : ∀ v : ℤ × ℤ, d • v ∈ L := fun v ↦ by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hcard, card_nsmul_eq_zero']
  have hex₁ : ∃ n : ℕ, 1 ≤ n ∧ ((n : ℤ), (0 : ℤ)) ∈ L := ⟨d, hd, by simpa using hd_mem (1, 0)⟩
  have hex₂ : ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℤ, (c, (n : ℤ)) ∈ L :=
    ⟨d, hd, 0, by simpa using hd_mem (0, 1)⟩
  set g₁ : ℕ := Nat.find hex₁
  set g₂ : ℕ := Nat.find hex₂
  have hg₁_spec : 1 ≤ g₁ ∧ ((g₁ : ℤ), (0 : ℤ)) ∈ L := Nat.find_spec hex₁
  obtain ⟨hg₁_pos, hg₁_mem⟩ := hg₁_spec
  have hg₂_spec : 1 ≤ g₂ ∧ ∃ c : ℤ, (c, (g₂ : ℤ)) ∈ L := Nat.find_spec hex₂
  obtain ⟨hg₂_pos, c_tri, hg₂_mem⟩ := hg₂_spec
  have hmem_eq : ∀ {u v : ℤ × ℤ}, v ∈ L → v.1 = u.1 → v.2 = u.2 → u ∈ L :=
    fun hv h1 h2 ↦ Prod.ext h1 h2 ▸ hv
  have hmod_dvd : ∀ (z : ℤ) {g : ℕ}, 1 ≤ g →
      (∀ r : ℕ, 1 ≤ r → r < g → (r : ℤ) ≠ z % (g : ℤ)) → (g : ℤ) ∣ z := fun z {g} hg hno ↦ by
    by_contra hnd
    have hdiv := Int.mul_ediv_add_emod z (g : ℤ)
    have hnn := Int.emod_nonneg z (by omega : (g : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < (g : ℤ))
    have hne : z % (g : ℤ) ≠ 0 := fun h0 ↦ hnd ⟨z / (g : ℤ), by linarith⟩
    exact hno (z % (g : ℤ)).toNat (by omega) (by omega) (Int.toNat_of_nonneg hnn)
  have hdvd_x : ∀ x : ℤ, (x, (0 : ℤ)) ∈ L → (g₁ : ℤ) ∣ x := fun x hx ↦
    hmod_dvd x hg₁_pos fun r hr1 hrg hreq ↦ Nat.find_min hex₁ hrg ⟨hr1,
      hmem_eq (AddSubgroup.sub_mem L hx (AddSubgroup.zsmul_mem L hg₁_mem (x / (g₁ : ℤ))))
        (by simpa [smul_eq_mul] using by linarith [Int.mul_ediv_add_emod x (g₁ : ℤ), hreq])
        (by simp)⟩
  have hdvd_y : ∀ x y : ℤ, (x, y) ∈ L → (g₂ : ℤ) ∣ y := fun x y hxy ↦
    hmod_dvd y hg₂_pos fun r hr1 hrg hreq ↦
      Nat.find_min hex₂ hrg ⟨hr1, x - (y / (g₂ : ℤ)) * c_tri,
        hmem_eq (AddSubgroup.sub_mem L hxy (AddSubgroup.zsmul_mem L hg₂_mem (y / (g₂ : ℤ))))
          (by simp)
          (by simpa [smul_eq_mul] using by linarith [Int.mul_ediv_add_emod y (g₂ : ℤ), hreq])⟩
  let I₁ : Finset ℤ := Finset.Icc (-((g₁ / 2 : ℕ) : ℤ)) (((g₁ - 1) / 2 : ℕ) : ℤ)
  let I₂ : Finset ℤ := Finset.Icc (-((g₂ / 2 : ℕ) : ℤ)) (((g₂ - 1) / 2 : ℕ) : ℤ)
  let R_cos : Finset (ℤ × ℤ) := I₁ ×ˢ I₂
  have hsep : ∀ c₁ ∈ R_cos, ∀ c₂ ∈ R_cos, c₁ - c₂ ∈ L → c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ hdiff ↦ by
    dsimp only [R_cos, I₁, I₂] at hc₁ hc₂
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc₁ hc₂
    obtain ⟨k₂, hk₂⟩ := hdvd_y (c₁ - c₂).1 (c₁ - c₂).2 hdiff
    change c₁.2 - c₂.2 = (g₂ : ℤ) * k₂ at hk₂
    have hbd_y : -(g₂ : ℤ) < c₁.2 - c₂.2 ∧ c₁.2 - c₂.2 < (g₂ : ℤ) := ⟨by omega, by omega⟩
    have hk₂0 : k₂ = 0 := by nlinarith [hk₂, hbd_y.1, hbd_y.2]
    rw [hk₂0, mul_zero] at hk₂
    have hy_eq : c₁.2 = c₂.2 := by linarith
    obtain ⟨k₁, hk₁⟩ := hdvd_x (c₁.1 - c₂.1) (hmem_eq hdiff rfl (by simp [hy_eq]))
    have hbd_x : -(g₁ : ℤ) < c₁.1 - c₂.1 ∧ c₁.1 - c₂.1 < (g₁ : ℤ) := ⟨by omega, by omega⟩
    have hk₁0 : k₁ = 0 := by nlinarith [hk₁, hbd_x.1, hbd_x.2]
    rw [hk₁0, mul_zero] at hk₁
    exact Prod.ext (by linarith) hy_eq
  have hdiv_rem : ∀ (z : ℤ) (g : ℕ), 1 ≤ g → ∃ q r : ℤ, z = q * (g : ℤ) + r ∧
      r ∈ Finset.Icc (-((g / 2 : ℕ) : ℤ)) (((g - 1) / 2 : ℕ) : ℤ) := fun z g hg ↦ by
    have hg_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
    have hdiv := Int.mul_ediv_add_emod (z + ((g / 2 : ℕ) : ℤ)) (g : ℤ)
    have hnn := Int.emod_nonneg (z + ((g / 2 : ℕ) : ℤ)) hg_pos.ne'
    have hlt := Int.emod_lt_of_pos (z + ((g / 2 : ℕ) : ℤ)) hg_pos
    exact ⟨(z + ((g / 2 : ℕ) : ℤ)) / (g : ℤ),
      (z + ((g / 2 : ℕ) : ℤ)) % (g : ℤ) - ((g / 2 : ℕ) : ℤ), by linarith [hdiv],
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let toQuot : ↥R_cos → (ℤ × ℤ) ⧸ L := fun c ↦ QuotientAddGroup.mk c.1
  have hbij : Function.Bijective toQuot := ⟨fun c₁ c₂ heq ↦ Subtype.ext
    (hsep c₁.1 c₁.2 c₂.1 c₂.2 (by
      have hneg := AddSubgroup.neg_mem L (QuotientAddGroup.eq.mp heq)
      rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at hneg)), fun q ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨q₂, r₂, hy_eq, hr₂_mem⟩ := hdiv_rem y g₂ hg₂_pos
      obtain ⟨q₁, r₁, hx_eq, hr₁_mem⟩ := hdiv_rem (x - q₂ * c_tri) g₁ hg₁_pos
      refine ⟨⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁_mem, hr₂_mem⟩⟩, ?_⟩
      dsimp only [toQuot]
      rw [QuotientAddGroup.eq]
      have hlin : -(r₁, r₂) + (x, y) = q₁ • ((g₁ : ℤ), (0 : ℤ)) + q₂ • (c_tri, (g₂ : ℤ)) := by
        ext
        · dsimp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
          linarith
        · dsimp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
          linarith
      rw [hlin]
      exact AddSubgroup.add_mem L (AddSubgroup.zsmul_mem L hg₁_mem q₁)
        (AddSubgroup.zsmul_mem L hg₂_mem q₂)⟩
  let e_cos : ((ℤ × ℤ) ⧸ L) ≃ ↥R_cos := (Equiv.ofBijective toQuot hbij).symm
  have hcard_R : R_cos.card = d := by
    have hc := Nat.card_congr e_cos
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    exact hc.symm
  have hmul_d : g₁ * g₂ = d := by
    have hprod_card : R_cos.card = g₁ * g₂ := by
      dsimp only [R_cos, I₁, I₂]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
        show (((g₁ - 1) / 2 : ℕ) : ℤ) + 1 - -((g₁ / 2 : ℕ) : ℤ) = (g₁ : ℤ) by omega,
        show (((g₂ - 1) / 2 : ℕ) : ℤ) + 1 - -((g₂ / 2 : ℕ) : ℤ) = (g₂ : ℤ) by omega,
        Int.toNat_natCast, Int.toNat_natCast]
    exact hprod_card.symm.trans hcard_R
  exact ⟨R_cos, e_cos, hcard_R, fun c hc ↦ centered_Icc_norm_le_shift hg₁_pos hg₂_pos hmul_d ha₁ ha₂
    (Finset.mem_product.mp hc).1 (Finset.mem_product.mp hc).2,
    fun q ↦ (Equiv.ofBijective toQuot hbij).apply_symm_apply q⟩

/-! ### 2. Bivariate Resultant Zero Estimate on Sublattice Sumsets -/

open PaperLib.NumberTheory.DiophantineApproximation in
private theorem exists_coprime_translate_linComb_sublat (xPt : ℤ × ℤ → ℚ) {α₁ α₂ : ℚ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (Cpoly : (ℚ[X])[X]) (hC_prim : Cpoly.IsPrimitive) (hC_ne : Cpoly ≠ 0)
    (hC_0 : Cpoly.coeff 0 ≠ 0) (S₁' : Finset (ℤ × ℤ)) (hS₁'_card : S₁'.card = Cpoly.natDegree + 1)
    (σ₀ : ℤ × ℤ) (hσ₀ : σ₀ ∈ S₁') :
    ∃ (Q : (ℚ[X])[X]) (μ : ℤ × ℤ → ℚ),
      Q = ∑ σ ∈ S₁', Polynomial.C (Polynomial.C (μ σ)) *
          translateBivar (xPt σ) (α₁ ^ σ.1 * α₂ ^ σ.2) Cpoly ∧
      Q.natDegree = Cpoly.natDegree ∧
      Polynomial.resultant (translateBivar (xPt σ₀) (α₁ ^ σ₀.1 * α₂ ^ σ₀.2) Cpoly) Q
        Cpoly.natDegree Cpoly.natDegree ≠ 0 := by
  classical
  let yPt : ℤ × ℤ → ℚ := fun p ↦ α₁ ^ p.1 * α₂ ^ p.2
  have hyPt_ne : ∀ p, yPt p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hα₁) (zpow_ne_zero _ hα₂)
  let e : ℕ := Cpoly.natDegree
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  let Cσ : (ℤ × ℤ) → (ℚ[X])[X] := fun σ ↦ translateBivar (xPt σ) (yPt σ) Cpoly
  have hCσ_prim : ∀ σ, (Cσ σ).IsPrimitive := fun σ ↦
    isPrimitive_translateBivar (hyPt_ne σ).isUnit hC_prim
  have hCσ_deg : ∀ σ, (Cσ σ).natDegree = e := fun σ ↦
    natDegree_translateBivar (hyPt_ne σ) Cpoly
  have hprim_dvd : ∀ {f P : (ℚ[X])[X]}, P.IsPrimitive → f ∣ P → f.IsPrimitive :=
    fun hP hfP ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP) r (hr.trans hfP)
  have hdeg_pos_of_irr_prim : ∀ {f : (ℚ[X])[X]}, Irreducible f → f.IsPrimitive →
      1 ≤ f.natDegree := fun {f} hfirr hfp ↦ by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hunit : IsUnit (f.coeff 0) := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hfp) _
      ⟨1, by rw [mul_one, ← Polynomial.eq_C_of_natDegree_eq_zero hd0]⟩
    exact hfirr.not_isUnit
      (Polynomial.eq_C_of_natDegree_eq_zero hd0 ▸ Polynomial.isUnit_C.mpr hunit)
  let facs : Multiset (ℚ[X])[X] := UniqueFactorizationMonoid.factors Cpoly
  have hfacs_card : facs.card ≤ e := by
    have hcard_gen : ∀ s : Multiset (ℚ[X])[X],
        (∀ F ∈ s, F ≠ 0 ∧ 1 ≤ F.natDegree) → s.card ≤ s.prod.natDegree := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha := hs a (Multiset.mem_cons_self _ _)
        have hs_ne := Multiset.prod_ne_zero fun h0 ↦ (hs 0 (Multiset.mem_cons_of_mem h0)).1 rfl
        rw [Multiset.card_cons, Multiset.prod_cons, Polynomial.natDegree_mul ha.1 hs_ne]
        linarith [ih fun F hF ↦ hs F (Multiset.mem_cons_of_mem hF)]
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hC_ne
    have hp_ne : facs.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
      (UniqueFactorizationMonoid.irreducible_of_factor 0 h0).ne_zero rfl
    have hp_deg : facs.prod.natDegree = e := by
      change facs.prod.natDegree = Cpoly.natDegree
      rw [← hu, Polynomial.natDegree_mul hp_ne u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    exact hp_deg ▸ hcard_gen facs fun F hF ↦
      have hFirr := UniqueFactorizationMonoid.irreducible_of_factor F hF
      ⟨hFirr.ne_zero, hdeg_pos_of_irr_prim hFirr
        (hprim_dvd hC_prim (UniqueFactorizationMonoid.dvd_of_mem_factors hF))⟩
  let facs₀ : Multiset (ℚ[X])[X] := UniqueFactorizationMonoid.factors (Cσ σ₀)
  have hnot_all_dvd : ∀ g ∈ facs₀, ∃ σ ∈ S₁', ¬ (g.map ι ∣ (Cσ σ).map ι) := fun g hg ↦ by
    have hg_irr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hg
    have hg_prim := hprim_dvd (hCσ_prim σ₀) (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
    have hback_dvd : ∀ {σ}, g.map ι ∣ (Cσ σ).map ι →
        translateBivar (-xPt σ) (yPt σ)⁻¹ g ∣ Cpoly := fun {σ} ⟨q, hq⟩ ↦ by
      obtain ⟨q', hq'⟩ := (hg_prim.mul_map_mem_lifts_iff (K := RatFunc ℚ)).mp
        ⟨Cσ σ, by rw [Polynomial.coe_mapRingHom, mul_comm, ← hq]⟩
      rw [Polynomial.coe_mapRingHom] at hq'
      have hgdvd : Cσ σ = g * q' :=
        Polynomial.map_injective ι hinj (by rw [hq, Polynomial.map_mul, hq', mul_comm])
      have h1 := congr_arg (translateBivar (-xPt σ) (yPt σ)⁻¹) hgdvd
      rw [map_mul, translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
        translateBivar_zero_one] at h1
      exact ⟨_, h1⟩
    have hbad_sub : ∀ σ, g.map ι ∣ (Cσ σ).map ι →
        ∃ F ∈ facs.toFinset, Associated (translateBivar (-xPt σ) (yPt σ)⁻¹ g) F :=
      fun σ hGdvd ↦ by
        let trEq : (ℚ[X])[X] ≃* (ℚ[X])[X] :=
          { toFun := translateBivar (-xPt σ) (yPt σ)⁻¹
            invFun := translateBivar (xPt σ) (yPt σ)
            left_inv := fun P ↦ by
              rw [translateBivar_comp, add_neg_cancel, mul_inv_cancel₀ (hyPt_ne σ),
                translateBivar_zero_one]
            right_inv := fun P ↦ by
              rw [translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
                translateBivar_zero_one]
            map_mul' := map_mul _ }
        obtain ⟨F, hF, hassF⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hC_ne
          ((MulEquiv.irreducible_iff trEq).mpr hg_irr) (hback_dvd hGdvd)
        exact ⟨F, Multiset.mem_toFinset.mpr hF, hassF⟩
    have hstab : ∀ {σ₁ σ₂}, g.map ι ∣ (Cσ σ₁).map ι → g.map ι ∣ (Cσ σ₂).map ι →
        Associated (translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g)
          (translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g) → σ₁ = σ₂ :=
      fun {σ₁ σ₂} _ hG2 hass ↦ by
        let f₂ := translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g
        have hf₁_eq : translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g =
            translateBivar (xPt σ₂ - xPt σ₁) (yPt σ₂ * (yPt σ₁)⁻¹) f₂ := by
          simp only [f₂, translateBivar_comp]
          rw [show xPt σ₂ - xPt σ₁ + -xPt σ₂ = -xPt σ₁ by ring,
            show yPt σ₂ * (yPt σ₁)⁻¹ * (yPt σ₂)⁻¹ = (yPt σ₁)⁻¹ by field_simp [hyPt_ne σ₂]]
        rw [hf₁_eq] at hass
        have hf₂_0 : f₂.coeff 0 ≠ 0 := fun h0 ↦ by
          obtain ⟨r, hr⟩ := hback_dvd hG2
          exact hC_0 (by rw [hr, Polynomial.mul_coeff_zero, h0, zero_mul])
        have hf₂_deg : 1 ≤ f₂.natDegree :=
          (natDegree_translateBivar (inv_ne_zero (hyPt_ne σ₂)) g).symm ▸
            hdeg_pos_of_irr_prim hg_irr hg_prim
        have hlam_pow := pow_natDegree_eq_one_of_associated_translateBivar hf₂_0 hass
        have hlam_eq : yPt σ₂ * (yPt σ₁)⁻¹ = α₁ ^ (σ₂.1 - σ₁.1) * α₂ ^ (σ₂.2 - σ₁.2) := by
          simp only [yPt, mul_inv_rev, ← zpow_neg]
          rw [show α₁ ^ σ₂.1 * α₂ ^ σ₂.2 * (α₂ ^ (-σ₁.2) * α₁ ^ (-σ₁.1)) =
            (α₁ ^ σ₂.1 * α₁ ^ (-σ₁.1)) * (α₂ ^ σ₂.2 * α₂ ^ (-σ₁.2)) by ring,
            ← zpow_add₀ hα₁, ← zpow_add₀ hα₂, ← sub_eq_add_neg, ← sub_eq_add_neg]
        rw [hlam_eq, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul] at hlam_pow
        obtain ⟨hk₁, hk₂⟩ := hindep _ _ hlam_pow
        have hd_ne : (f₂.natDegree : ℤ) ≠ 0 := by omega
        have hdr := (mul_eq_zero.mp hk₁).resolve_right hd_ne
        have hds := (mul_eq_zero.mp hk₂).resolve_right hd_ne
        exact Prod.ext (by omega) (by omega)
    set bad := S₁'.filter fun σ ↦ g.map ι ∣ (Cσ σ).map ι
    choose φ_f hφ_mem hφ_ass using fun x : ↥bad ↦ hbad_sub x.1 (Finset.mem_filter.mp x.2).2
    have hbad_le : bad.card ≤ facs.toFinset.card := by
      rw [← Finset.card_attach]
      exact Finset.card_le_card_of_injOn φ_f (fun x _ ↦ hφ_mem x) fun x₁ _ x₂ _ heq ↦
        Subtype.ext (hstab (Finset.mem_filter.mp x₁.2).2 (Finset.mem_filter.mp x₂.2).2
          ((hφ_ass x₁).trans (heq ▸ (hφ_ass x₂).symm)))
    have hlt : bad.card < S₁'.card :=
      lt_of_le_of_lt (hbad_le.trans ((Multiset.toFinset_card_le facs).trans hfacs_card)) (by omega)
    by_contra! hall
    have hsub : S₁' ⊆ bad := fun σ hσ ↦ Finset.mem_filter.mpr ⟨hσ, hall σ hσ⟩
    exact (not_le_of_gt hlt) (Finset.card_le_card hsub)
  let facList := (facs₀.map (Polynomial.map ι)).toFinset.toList
  let lc : ((ℤ × ℤ) → ℚ) → (ℚ[X])[X] := fun μ ↦ ∑ σ ∈ S₁', Polynomial.C (Polynomial.C (μ σ)) * Cσ σ
  have hlc_add : ∀ μ₁ μ₂, lc (μ₁ + μ₂) = lc μ₁ + lc μ₂ := fun μ₁ μ₂ ↦ by
    simp only [lc, ← Finset.sum_add_distrib, Pi.add_apply, Polynomial.C_add, add_mul]
  have hlc_smul : ∀ (c : ℚ) μ, lc (c • μ) = Polynomial.C (Polynomial.C c) * lc μ := fun c μ ↦ by
    simp only [lc, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, mul_assoc]
  have hlc_zero : lc 0 = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
  have hδ_lc : ∀ {σ}, σ ∈ S₁' → lc (fun τ ↦ if τ = σ then 1 else 0) = Cσ σ := fun {σ} hσ ↦ by
    dsimp only [lc]
    rw [Finset.sum_eq_single σ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hσ h)]
    simp
  have hC0_coeff_e : (Cσ σ₀).coeff e ≠ 0 :=
    hCσ_deg σ₀ ▸ Polynomial.leadingCoeff_ne_zero.mpr (hCσ_prim σ₀).ne_zero
  let W_lead : Submodule ℚ ((ℤ × ℤ) → ℚ) :=
    { carrier := { μ | (lc μ).coeff e = 0 }
      add_mem' := fun {a b} ha hb ↦ show (lc (a + b)).coeff e = 0 by
        rw [hlc_add, Polynomial.coeff_add, ha, hb, add_zero]
      zero_mem' := show (lc 0).coeff e = 0 by rw [hlc_zero, Polynomial.coeff_zero]
      smul_mem' := fun c {a} ha ↦ show (lc (c • a)).coeff e = 0 by
        rw [hlc_smul, Polynomial.coeff_C_mul, ha, mul_zero] }
  let W_fac : (RatFunc ℚ)[X] → Submodule ℚ ((ℤ × ℤ) → ℚ) := fun G ↦
    { carrier := { μ | G ∣ (lc μ).map ι }
      add_mem' := fun {a b} ha hb ↦ show G ∣ (lc (a + b)).map ι by
        simpa only [hlc_add, Polynomial.map_add] using dvd_add ha hb
      zero_mem' := show G ∣ (lc 0).map ι by simp [hlc_zero]
      smul_mem' := fun c {a} ha ↦ show G ∣ (lc (c • a)).map ι by
        simpa only [hlc_smul, Polynomial.map_mul] using dvd_mul_of_dvd_right ha _ }
  let W_all : Fin (facList.length + 1) → Submodule ℚ ((ℤ × ℤ) → ℚ) :=
    Fin.cases W_lead fun j ↦ W_fac (facList.get j)
  have hW_proper : ∀ i, W_all i ≠ ⊤ := fun i ↦ Fin.cases
    (fun htop ↦ by
      have hmem : (fun τ ↦ if τ = σ₀ then (1 : ℚ) else 0) ∈ W_lead := by
        rw [show W_lead = ⊤ from htop]
        trivial
      change (lc (fun τ ↦ if τ = σ₀ then (1 : ℚ) else 0)).coeff e = 0 at hmem
      exact hC0_coeff_e (by rwa [hδ_lc hσ₀] at hmem))
    (fun j htop ↦ by
      obtain ⟨g, hg, hgeq⟩ := Multiset.mem_map.mp
        (Multiset.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem facList j)))
      obtain ⟨σ₁, hσ₁, hndvd⟩ := hnot_all_dvd g hg
      have hmem : (fun τ ↦ if τ = σ₁ then (1 : ℚ) else 0) ∈ W_fac (facList.get j) := by
        rw [show W_fac (facList.get j) = ⊤ from htop]
        trivial
      change facList.get j ∣ (lc _).map ι at hmem
      rw [hδ_lc hσ₁, ← hgeq] at hmem
      exact hndvd hmem) i
  obtain ⟨μ, hμ⟩ := Submodule.exists_notMem_of_ne_top hW_proper
  let Q := lc μ
  have hQ_deg : Q.natDegree = e :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp only [Q, lc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      exact Finset.sum_eq_zero fun σ _ ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hCσ_deg σ).trans_lt hk), mul_zero])
      (Polynomial.le_natDegree_of_ne_zero (hμ 0))
  refine ⟨Q, μ, rfl, hQ_deg, ?_⟩
  let g_gcd := EuclideanDomain.gcd ((Cσ σ₀).map ι) (Q.map ι)
  have hC0map_ne : ((Cσ σ₀).map ι) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (hCσ_prim σ₀).ne_zero
  have hg_ne : g_gcd ≠ 0 := fun h ↦
    hC0map_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg_unit : IsUnit g_gcd := by
    by_contra hnu
    obtain ⟨G, hGirr, hGdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    have hGC := hGdvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hGQ := hGdvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨u₀, hu₀⟩ := UniqueFactorizationMonoid.factors_prod (hCσ_prim σ₀).ne_zero
    have hG_prod : G ∣ (facs₀.map (Polynomial.map ι)).prod := by
      have h1 : G ∣ (facs₀.prod * ↑u₀).map ι := hu₀.symm ▸ hGC
      rw [Polynomial.map_mul, ← Polynomial.coe_mapRingHom ι,
        ← Multiset.prod_hom facs₀ (Polynomial.mapRingHom ι), Polynomial.coe_mapRingHom ι] at h1
      exact (IsUnit.dvd_mul_right (by
        rw [← Polynomial.coe_mapRingHom ι]
        exact u₀.isUnit.map (Polynomial.mapRingHom ι))).mp h1
    obtain ⟨G', hG'mem, hGG'⟩ :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hGirr).exists_mem_multiset_dvd hG_prod
    rcases Multiset.mem_map.mp hG'mem with ⟨g, hg, rfl⟩
    have hgp := hprim_dvd (hCσ_prim σ₀) (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
    have hg_map_irr : Irreducible (g.map ι) :=
      (hgp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).mp
        (UniqueFactorizationMonoid.irreducible_of_factor g hg)
    obtain ⟨j, hj⟩ :=
      List.mem_iff_get.mp (Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr hG'mem))
    have hdvd_Q : facList.get j ∣ Q.map ι := by
      rw [hj]
      exact (hGirr.associated_of_dvd hg_map_irr hGG').symm.dvd.trans hGQ
    exact hμ j.succ hdvd_Q
  obtain ⟨u_g, hu_g⟩ := hg_unit
  have hcop_map : IsCoprime ((Cσ σ₀).map ι) (Q.map ι) :=
    ⟨↑u_g⁻¹ * EuclideanDomain.gcdA ((Cσ σ₀).map ι) (Q.map ι),
     ↑u_g⁻¹ * EuclideanDomain.gcdB ((Cσ σ₀).map ι) (Q.map ι), by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab ((Cσ σ₀).map ι) (Q.map ι)
      calc ↑u_g⁻¹ * EuclideanDomain.gcdA ((Cσ σ₀).map ι) (Q.map ι) * (Cσ σ₀).map ι +
            ↑u_g⁻¹ * EuclideanDomain.gcdB ((Cσ σ₀).map ι) (Q.map ι) * Q.map ι
          = ↑u_g⁻¹ * ((Cσ σ₀).map ι * EuclideanDomain.gcdA ((Cσ σ₀).map ι) (Q.map ι) +
              Q.map ι * EuclideanDomain.gcdB ((Cσ σ₀).map ι) (Q.map ι)) := by ring
        _ = ↑u_g⁻¹ * g_gcd := by rw [← hbez]
        _ = 1 := by rw [← hu_g, Units.inv_mul]⟩
  intro h0
  have hmap0 : Polynomial.resultant ((Cσ σ₀).map ι) (Q.map ι)
      ((Cσ σ₀).map ι).natDegree (Q.map ι).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hCσ_deg σ₀,
      Polynomial.natDegree_map_eq_of_injective hinj, hQ_deg, Polynomial.resultant_map_map, h0,
      map_zero]
  exact (Polynomial.resultant_eq_zero_iff.mp hmap0).2 hcop_map

/-- Finite-sum linearity of `Polynomial.evalEval` over $\mathbb{Q}$. -/
theorem evalBivar_sum_rat {α : Type*} (s : Finset α) (f : α → (ℚ[X])[X]) (x y : ℚ) :
    (∑ a ∈ s, f a).evalEval x y = ∑ a ∈ s, (f a).evalEval x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.evalEval_add, Finset.sum_insert has, ih]

private theorem card_filter_eval_eq_zero_le {α : Type*} (Ω : Finset α) (φ : α → ℚ)
    (hinj : Set.InjOn φ (Ω : Set α)) {F : ℚ[X]} (hF : F ≠ 0) :
    (Ω.filter fun z ↦ F.eval (φ z) = 0).card ≤ F.natDegree := by
  classical
  rw [← Finset.card_image_of_injOn
    (fun z₁ hz₁ z₂ hz₂ h ↦ hinj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h)]
  refine (Finset.card_le_card fun x hx ↦ ?_).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' F))
  rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr (Finset.mem_filter.mp hz).2)

/-- **Sublattice Lifted-Triangle Zero Estimate**: no nonzero bivariate polynomial $P \in
(\mathbb{Q}[X])[Y]$ with $\deg_Y P \le 2 M$ and $\deg_X [Y^l] P \le d_l(M, q, c_0)$ can vanish at
all points $(r d_2 + s d_1, \alpha_1^r \alpha_2^s)$ for $(r, s)$ in a sumset $S_1 + S_2 \subseteq
S_{12}$ on which $(r, s) \mapsto r d_2 + s d_1$ is injective. -/
theorem zero_estimate_rat_sublattice {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) {M q c₀ : ℕ}
    (hM : 1 ≤ M) (hq : 3 ≤ q) {d₁ d₂ : ℤ} (S₁ S₂ S₁₂ : Finset (ℤ × ℤ))
    (hcard₁ : 2 * M + 1 ≤ S₁.card)
    (hcard₂ : 2 * (q * M ^ 2 + 2 * M * c₀) + 1 ≤ S₂.card)
    (hsum_mem : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, p₁ + p₂ ∈ S₁₂)
    (hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * d₂ + p.2 * d₁) (S₁₂ : Set (ℤ × ℤ)))
    (P : (ℚ[X])[X]) (hP_ne : P ≠ 0) (hP_Y : P.natDegree ≤ 2 * M)
    (hP_X : ∀ l, (P.coeff l).natDegree ≤ LaurentZero.liftedTriDeg M q c₀ l)
    (hvanish : ∀ p ∈ S₁₂,
      P.evalEval ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (α₁ ^ p.1 * α₂ ^ p.2) = 0) :
    False := by
  classical
  let xPt : ℤ × ℤ → ℚ := fun p ↦ ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ)
  let yPt : ℤ × ℤ → ℚ := fun p ↦ α₁ ^ p.1 * α₂ ^ p.2
  have hyPt_ne : ∀ p, yPt p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hα₁) (zpow_ne_zero _ hα₂)
  have hinj_y : Function.Injective yPt := fun p₁ p₂ heq ↦ by
    have hmul : α₁ ^ p₁.1 * (α₁ ^ p₂.1)⁻¹ * (α₂ ^ p₁.2 * (α₂ ^ p₂.2)⁻¹) = yPt p₁ * (yPt p₂)⁻¹ := by
      simp only [yPt, mul_inv_rev]
      ring
    obtain ⟨hr, hs⟩ := hindep (p₁.1 - p₂.1) (p₁.2 - p₂.2) (by
      rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hα₁, zpow_add₀ hα₂, zpow_neg, zpow_neg, hmul,
        heq, mul_inv_cancel₀ (hyPt_ne p₂)])
    exact Prod.ext (by omega) (by omega)
  have hxPt_add : ∀ p₁ p₂ : ℤ × ℤ, xPt (p₁ + p₂) = xPt p₁ + xPt p₂ := fun _ _ ↦ by
    simp only [xPt, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have hyPt_add : ∀ p₁ p₂ : ℤ × ℤ, yPt (p₁ + p₂) = yPt p₁ * yPt p₂ := fun _ _ ↦ by
    simp only [yPt, Prod.fst_add, Prod.snd_add, zpow_add₀ hα₁, zpow_add₀ hα₂]
    ring
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hinj_x₂ : Set.InjOn xPt (S₂ : Set (ℤ × ℤ)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hsum_eq : (p₀ + z₁).1 * d₂ + (p₀ + z₁).2 * d₁ = (p₀ + z₂).1 * d₂ + (p₀ + z₂).2 * d₁ :=
      Int.cast_injective (by
        change xPt (p₀ + z₁) = xPt (p₀ + z₂)
        rw [hxPt_add, hxPt_add, heq])
    exact add_left_cancel (hinj_x (hsum_mem p₀ hp₀ z₁ hz₁) (hsum_mem p₀ hp₀ z₂ hz₂) hsum_eq)
  set l₀ : ℕ := P.natTrailingDegree
  obtain ⟨P₁, hP_eq₁⟩ : (Polynomial.X : (ℚ[X])[X]) ^ l₀ ∣ P := Polynomial.X_pow_dvd_iff.mpr
    fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ hP_ne (by rw [hP_eq₁, h, mul_zero])
  have hP₁_0 : P₁.coeff 0 ≠ 0 := by
    have hcoeff := Polynomial.coeff_X_pow_mul P₁ l₀ 0
    rw [zero_add] at hcoeff
    exact hcoeff ▸ hP_eq₁ ▸ Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP_ne
  set A : ℚ[X] := P₁.content
  set P₂ : (ℚ[X])[X] := P₁.primPart
  have hP₁_eq₂ : P₁ = Polynomial.C A * P₂ := P₁.eq_C_content_mul_primPart
  have hA_ne : A ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₁_ne
  have hP₂_prim : P₂.IsPrimitive := P₁.isPrimitive_primPart
  set Btilde : ℚ[X] := (Polynomial.Bivariate.swap P₂).content
  set Cpoly : (ℚ[X])[X] := Polynomial.Bivariate.swap (Polynomial.Bivariate.swap P₂).primPart
  have hP₂_eq₃ : P₂ = Btilde.map Polynomial.C * Cpoly := by
    have h := congr_arg Polynomial.Bivariate.swap
      (Polynomial.Bivariate.swap P₂).eq_C_content_mul_primPart
    rwa [Polynomial.Bivariate.swap_swap_apply, map_mul, ← Polynomial.Bivariate.swap_map_C Btilde,
      Polynomial.Bivariate.swap_swap_apply] at h
  have hBtilde_ne : Btilde ≠ 0 := fun h0 ↦
    hP₂_prim.ne_zero (by rw [hP₂_eq₃, h0, Polynomial.map_zero, zero_mul])
  have hC_ne : Cpoly ≠ 0 := fun h0 ↦ hP₂_prim.ne_zero (by rw [hP₂_eq₃, h0, mul_zero])
  have hBtilde_0 : Btilde.coeff 0 ≠ 0 := fun h0 ↦ hP₁_0 (by
    rw [hP₁_eq₂, Polynomial.coeff_C_mul, hP₂_eq₃, Polynomial.mul_coeff_zero, Polynomial.coeff_map,
      h0, map_zero, zero_mul, mul_zero])
  have hC_0 : Cpoly.coeff 0 ≠ 0 := fun h0 ↦ hP₁_0 (by
    simp [hP₁_eq₂, hP₂_eq₃, Polynomial.mul_coeff_zero, h0])
  have hC_prim : Cpoly.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP₂_prim) r
      (hr.trans ⟨Btilde.map Polynomial.C, by rw [hP₂_eq₃, mul_comm]⟩)
  set dA : ℕ := A.natDegree
  set eB' : ℕ := Btilde.natDegree
  set e : ℕ := Cpoly.natDegree
  have hsum_deg : l₀ + eB' + e ≤ 2 * M := by
    have hd1 : P.natDegree = l₀ + P₁.natDegree := by
      rw [hP_eq₁, Polynomial.natDegree_mul (pow_ne_zero l₀ Polynomial.X_ne_zero) hP₁_ne,
        Polynomial.natDegree_X_pow]
    have hd2 : P₁.natDegree = eB' + e := by
      rw [hP₁_eq₂, Polynomial.natDegree_C_mul hA_ne, hP₂_eq₃,
        Polynomial.natDegree_mul
          ((Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hBtilde_ne) hC_ne,
        Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective Btilde]
    omega
  have hP₂_deg : ∀ l, P₂.coeff l = 0 ∨ ((P₂.coeff l).natDegree : ℤ) + (dA : ℤ) ≤
      (q : ℤ) * (min (l₀ + l) (2 * M - l₀ - l) : ℕ) + (c₀ : ℤ) := fun l ↦ by
    by_cases h0 : P₂.coeff l = 0
    · exact Or.inl h0
    · right
      have hdeg := hP_X (l₀ + l)
      rw [show P.coeff (l₀ + l) = A * P₂.coeff l by
        rw [add_comm l₀ l, hP_eq₁, Polynomial.coeff_X_pow_mul, hP₁_eq₂, Polynomial.coeff_C_mul],
        Polynomial.natDegree_mul hA_ne h0, LaurentZero.liftedTriDeg_def,
        show 2 * M - (l₀ + l) = 2 * M - l₀ - l by omega] at hdeg
      omega
  have hC_Xdeg : ∀ k ≤ e, Cpoly.coeff k = 0 ∨ ((Cpoly.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
      (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := by
    let f : ℕ → ℤ := fun k ↦ (q : ℤ) * ((l₀ + k : ℕ) : ℤ) + (c₀ : ℤ) - (dA : ℤ)
    let g : ℕ → ℤ := fun k ↦ (q : ℤ) * ((2 * M - l₀ - eB' - k : ℕ) : ℤ) + (c₀ : ℤ) - (dA : ℤ)
    have hf_mono : Monotone f := fun a b hab ↦ by
      have hle : ((l₀ + a : ℕ) : ℤ) ≤ ((l₀ + b : ℕ) : ℤ) := by
        exact_mod_cast Nat.add_le_add_left hab l₀
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℤ) q)
      dsimp only [f]
      linarith
    have hg_anti : Antitone g := fun a b hab ↦ by
      have hle : ((2 * M - l₀ - eB' - b : ℕ) : ℤ) ≤ ((2 * M - l₀ - eB' - a : ℕ) : ℤ) := by
        exact_mod_cast Nat.sub_le_sub_left hab (2 * M - l₀ - eB')
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℤ) q)
      dsimp only [g]
      linarith
    have hC_mono :=
      PaperLib.NumberTheory.DiophantineApproximation.coeff_natDegree_le_of_mul_map_C_of_monotone
        hBtilde_0 hf_mono (n := e) fun l _ ↦ by
          rw [← hP₂_eq₃]
          rcases hP₂_deg l with hz | hdeg
          · exact Or.inl hz
          · right
            have hmin : ((min (l₀ + l) (2 * M - l₀ - l) : ℕ) : ℤ) ≤ ((l₀ + l : ℕ) : ℤ) := by
              exact_mod_cast min_le_left _ _
            have hmul := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℤ) q)
            dsimp only [f]
            linarith
    have hC_anti :=
      PaperLib.NumberTheory.DiophantineApproximation.coeff_natDegree_le_of_mul_map_C_of_antitone
        hBtilde_ne (le_rfl : Cpoly.natDegree ≤ e) hg_anti fun k _ ↦ by
          rw [← hP₂_eq₃]
          change P₂.coeff (k + eB') = 0 ∨ _
          rcases hP₂_deg (k + eB') with hz | hdeg
          · exact Or.inl hz
          · right
            have hmin : ((min (l₀ + (k + eB')) (2 * M - l₀ - (k + eB')) : ℕ) : ℤ) ≤
                ((2 * M - l₀ - eB' - k : ℕ) : ℤ) := by
              exact_mod_cast (min_le_right (l₀ + (k + eB')) (2 * M - l₀ - (k + eB'))).trans_eq
                (by omega)
            have hmul := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℤ) q)
            dsimp only [g]
            linarith
    intro k hk
    by_cases hck : Cpoly.coeff k = 0
    · exact Or.inl hck
    · right
      rcases le_total (l₀ + k) (2 * M - l₀ - eB' - k) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 := (hC_mono k hk).resolve_left hck
        dsimp only [f] at h1
        omega
      · rw [min_eq_right hmin]
        have h1 := (hC_anti k hk).resolve_left hck
        dsimp only [g] at h1
        omega
  have hdA_le : dA ≤ q * M + c₀ := by
    have h0 := (hC_Xdeg 0 (Nat.zero_le e)).resolve_left hC_0
    have hmin_z : ((min (l₀ + 0) (2 * M - l₀ - eB' - 0) : ℕ) : ℤ) ≤ (M : ℤ) := by omega
    nlinarith [Nat.cast_nonneg (α := ℤ) q]
  have hbad_pair : ∀ σ, ((S₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
      (S₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0)).card ≤ dA + eB' := fun σ ↦
    (Finset.card_union_le _ _).trans (add_le_add
      (card_filter_eval_eq_zero_le S₂ (fun z ↦ xPt σ + xPt z)
        (fun z₁ hz₁ z₂ hz₂ h ↦ hinj_x₂ hz₁ hz₂ (add_left_cancel h)) hA_ne)
      (card_filter_eval_eq_zero_le S₂ (fun z ↦ yPt σ * yPt z)
        (fun _ _ _ _ h ↦ hinj_y (mul_left_cancel₀ (hyPt_ne σ) h)) hBtilde_ne))
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · have hC_const := Polynomial.eq_C_of_natDegree_eq_zero he0
    have hC0_deg0 := Polynomial.natDegree_eq_zero_of_isUnit
      ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hC_prim) _ ⟨1, by rw [mul_one, ← hC_const]⟩)
    set cC : ℚ := (Cpoly.coeff 0).coeff 0
    have hcC_ne : cC ≠ 0 := fun h ↦ hC_0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hC0_deg0, show (Cpoly.coeff 0).coeff 0 = 0 from h,
        map_zero])
    have hsub : S₂ ⊆ (S₂.filter fun z ↦ A.eval (xPt p₀ + xPt z) = 0) ∪
        (S₂.filter fun z ↦ Btilde.eval (yPt p₀ * yPt z) = 0) := fun z hz ↦ by
      have hv : P.evalEval (xPt (p₀ + z)) (yPt (p₀ + z)) = 0 :=
        hvanish (p₀ + z) (hsum_mem p₀ hp₀ z hz)
      rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃, hC_const,
        Polynomial.eq_C_of_natDegree_eq_zero hC0_deg0] at hv
      simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
        Polynomial.evalEval_C, Polynomial.evalEval_map_C, Polynomial.eval_C] at hv
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
        (pow_ne_zero l₀ (mul_ne_zero (hyPt_ne p₀) (hyPt_ne z)))) with h21 | h22
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h21⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, (mul_eq_zero.mp h22).resolve_right hcC_ne⟩)
    have htot := (Finset.card_le_card hsub).trans (hbad_pair p₀)
    nlinarith
  · obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ := Finset.exists_subset_card_eq (by omega : e + 1 ≤ S₁.card)
    obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁'.card)
    set Cσ : (ℤ × ℤ) → (ℚ[X])[X] := fun σ ↦
      PaperLib.NumberTheory.DiophantineApproximation.translateBivar (xPt σ) (yPt σ) Cpoly
    have hCσ_Xdeg : ∀ σ, ∀ k ≤ e, (Cσ σ).coeff k = 0 ∨
        (((Cσ σ).coeff k).natDegree : ℤ) + (dA : ℤ) ≤
          (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := fun σ k hk ↦ by
      rcases hC_Xdeg k hk with hz | hdeg
      · exact Or.inl (by simp [Cσ, hz])
      · exact Or.inr (by
          rwa [PaperLib.NumberTheory.DiophantineApproximation.natDegree_coeff_translateBivar
            (hyPt_ne σ) Cpoly k])
    obtain ⟨Q, μ, hQ_eq, hQ_deg, hres_ne⟩ := exists_coprime_translate_linComb_sublat xPt hα₁ hα₂
      hindep Cpoly hC_prim hC_ne hC_0 S₁' hS₁'_card σ₀ hσ₀
    have hQ_Xdeg : ∀ k ≤ e, Q.coeff k = 0 ∨ ((Q.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := fun k hk ↦ by
      by_cases hzk : Q.coeff k = 0
      · exact Or.inl hzk
      · right
        have hsum_eq : Q.coeff k = ∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k := by
          simp only [hQ_eq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
          rfl
        rw [hsum_eq] at hzk ⊢
        let B : ℤ := (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) - (dA : ℤ)
        have hterm : ∀ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k = 0 ∨
            ((Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree : ℤ) ≤ B := fun σ _ ↦ by
          rcases eq_or_ne (μ σ) 0 with hμ0 | hμ0
          · exact Or.inl (by simp [hμ0])
          · rcases hCσ_Xdeg σ k hk with h0 | hdeg
            · exact Or.inl (by simp [h0])
            · right
              rw [Polynomial.natDegree_C_mul hμ0]
              linarith
        have hB0 : 0 ≤ B := by
          obtain ⟨σ, hσ, hnz⟩ : ∃ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hzk (Finset.sum_eq_zero hall)
          have h1 := (hterm σ hσ).resolve_left hnz
          omega
        have hnat : (∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree ≤ B.toNat :=
          (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ hσ ↦ by
            rcases hterm σ hσ with hz | hle
            · simp [hz]
            · dsimp only [Function.comp_apply]
              omega)
        omega
    have hres_deg :=
      LaurentZero.sylvester_natDegree_le hM hq he_pos hsum_deg (hCσ_Xdeg σ₀) hQ_Xdeg hres_ne
    set badZ := S₂.filter fun z ↦
      ∃ σ ∈ S₁', A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0
    have hbadZ_card : badZ.card ≤ (e + 1) * (dA + eB') := by
      have hsub : badZ ⊆ S₁'.biUnion fun σ ↦
          (S₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
            (S₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0) := fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨hz2, σ, hσ, hA0 | hB0⟩
        · exact Finset.mem_biUnion.mpr
            ⟨σ, hσ, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz2, hA0⟩)⟩
        · exact Finset.mem_biUnion.mpr
            ⟨σ, hσ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz2, hB0⟩)⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun σ _ ↦ hbad_pair σ).trans_eq
          (by rw [Finset.sum_const, hS₁'_card, smul_eq_mul]))
    obtain ⟨p_bez, q_bez, _, _, hbez_eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Cσ σ₀) Q
      (PaperLib.NumberTheory.DiophantineApproximation.natDegree_translateBivar
        (hyPt_ne σ₀) Cpoly).le hQ_deg.le (Or.inl (by omega))
    have hgood_sub : S₂ \ badZ ⊆
        S₂.filter fun z ↦ (Polynomial.resultant (Cσ σ₀) Q e e).eval (xPt z) = 0 := fun z hz ↦ by
      rw [Finset.mem_sdiff] at hz
      refine Finset.mem_filter.mpr ⟨hz.1, ?_⟩
      have hCσ_zero : ∀ σ ∈ S₁', (Cσ σ).evalEval (xPt z) (yPt z) = 0 := fun σ hσ ↦ by
        have hnotbad : ¬ (A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0) :=
          fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨hz.1, σ, hσ, h⟩)
        have hv : P.evalEval (xPt (σ + z)) (yPt (σ + z)) = 0 :=
          hvanish (σ + z) (hsum_mem σ (hS₁'_sub hσ) z hz.1)
        rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃] at hv
        simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
          Polynomial.evalEval_C, Polynomial.evalEval_map_C] at hv
        have hBC := (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
          (pow_ne_zero l₀ (mul_ne_zero (hyPt_ne σ) (hyPt_ne z))))).resolve_left
          fun h ↦ hnotbad (Or.inl h)
        have hC0 := (mul_eq_zero.mp hBC).resolve_left fun h ↦ hnotbad (Or.inr h)
        rwa [add_comm (xPt σ) (xPt z),
          ← PaperLib.NumberTheory.DiophantineApproximation.evalEval_translateBivar] at hC0
      have hQ_zero : Q.evalEval (xPt z) (yPt z) = 0 := by
        rw [hQ_eq, evalBivar_sum_rat]
        exact Finset.sum_eq_zero fun σ hσ ↦ by
          rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, hCσ_zero σ hσ,
            mul_zero]
      have hres_eval := congr_arg (fun F ↦ F.evalEval (xPt z) (yPt z)) hbez_eq
      rw [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_mul,
        Polynomial.evalEval_C, hCσ_zero σ₀ hσ₀, hQ_zero, zero_mul, zero_mul,
        add_zero] at hres_eval
      exact hres_eval.symm
    have hgood_card :=
      (Finset.card_le_card hgood_sub).trans (card_filter_eval_eq_zero_le S₂ xPt hinj_x₂ hres_ne)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S₂ : badZ ⊆ S₂)
    have hS2_le : S₂.card ≤ 2 * (q * M ^ 2 + 2 * M * c₀) :=
      hsplit ▸ (add_le_add hgood_card hbadZ_card).trans hres_deg
    exact absurd (hcard₂.trans hS2_le) (by omega)

/-! ### 3. Nonsingular Column Extraction for Linearly Independent Rational Rows -/

/-- **Row-Linear-Independence Column Selection**: $N$ $\mathbb{Q}$-linearly independent functions
$f_i : \alpha \to \mathbb{Q}$ possess an injective $N$-tuple of points with nonzero $N \times N$
evaluation determinant. -/
theorem exists_det_ne_zero_of_row_li_rat {α : Type*} :
    ∀ {N : ℕ} (f : Fin N → α → ℚ), LinearIndependent ℚ f →
      ∃ pts : Fin N → α, Function.Injective pts ∧
        (Matrix.of fun i j : Fin N ↦ f i (pts j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, Function.injective_of_subsingleton _, by simp⟩
  | m + 1, f, hli => by
    obtain ⟨pts₀, hinj₀, hdet₀⟩ := exists_det_ne_zero_of_row_li_rat (fun i : Fin m ↦ f i.succ)
      (hli.comp Fin.succ (Fin.succ_injective m))
    let d : α → ℚ := fun x ↦
      (Matrix.of fun i j : Fin (m + 1) ↦ f i (@Fin.cons m (fun _ ↦ α) x pts₀ j)).det
    have hex : ∃ x, d x ≠ 0 := by
      by_contra! hall
      let minor : Fin (m + 1) → ℚ := fun i ↦
        (Matrix.of fun r c : Fin m ↦ f (i.succAbove r) (pts₀ c)).det
      have hlin : ∑ i : Fin (m + 1), ((-1 : ℚ) ^ (i : ℕ) * minor i) • f i = 0 :=
        funext fun x ↦ by
          have hx0 := hall x
          dsimp only [d] at hx0
          rw [Matrix.det_succ_column_zero] at hx0
          have hsub : ∀ i : Fin (m + 1),
              ((Matrix.of fun r c : Fin (m + 1) ↦
                f r (@Fin.cons m (fun _ ↦ α) x pts₀ c)).submatrix i.succAbove Fin.succ).det =
              minor i := fun i ↦ congrArg Matrix.det (Matrix.ext fun r c ↦ by simp)
          simp_rw [hsub] at hx0
          simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            Matrix.of_apply, Fin.cons_zero, mul_comm, mul_left_comm, mul_assoc] using hx0
      have h0 := Fintype.linearIndependent_iff.mp hli _ hlin 0
      simp only [minor, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at h0
      exact hdet₀ h0
    obtain ⟨x, hx⟩ := hex
    refine ⟨@Fin.cons m (fun _ ↦ α) x pts₀,
      (@Fin.cons_injective_iff m α x pts₀).mpr ⟨fun hmem ↦ hx ?_, hinj₀⟩, hx⟩
    obtain ⟨k, rfl⟩ := Set.mem_range.mp hmem
    exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero k).symm (fun i ↦ by simp)

/-- Concrete $2 \times 2$ ground witness for `exists_det_ne_zero_of_row_li_rat` on
$\mathrm{Fin}\,3$. -/
theorem exists_det_ne_zero_ground_two :
    ∃ pts : Fin 2 → Fin 3, Function.Injective pts ∧
      (Matrix.of fun i j : Fin 2 ↦ (![(fun _ : Fin 3 ↦ (1 : ℚ)),
        (fun x : Fin 3 ↦ ((x : ℕ) : ℚ))] i) (pts j)).det ≠ 0 := by
  refine exists_det_ne_zero_of_row_li_rat _ (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_)
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one] at h0 h1
  intro i
  fin_cases i
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith

end NumberTheory.DiophantineApproximation.PadicSublatBase
