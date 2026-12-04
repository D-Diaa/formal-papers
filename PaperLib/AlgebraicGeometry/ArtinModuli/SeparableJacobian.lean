module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPowerSeries.Basic

import PaperLib.AlgebraicGeometry.ArtinModuli.SeparableBasis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Triangular Minimal-Polynomial Kernels and Nondegenerate Jacobian Systems

Using the Mac Lane separating transcendence basis from `SeparableBasis`, we build a triangular
system of polynomials `g₀, …, g_{h-1}` over `k[X₀, …, X_{r-1}, Y₀, …, Y_{M-1}]` cutting out any
finite family of polynomial relations `Q ℓ` vanishing at `y : Fin M → k⟦X⟧` up to a nonvanishing
multiplier `s`, such that the `h × h` Jacobian determinant with respect to `Y₀, …, Y_{h-1}` does
not vanish at `(X, y ∘ e)`.

## Main declarations

- `TauCeti.Deformation.exists_triangular_jacobian_system`: given polynomial equations `Q ℓ`
  vanishing at `(X, y)` for `y : Fin M → MvPowerSeries (Fin r) k`, produces a coordinate
  permutation `e`, a square triangular system `g : Fin h → MvPolynomial (Fin r ⊕ Fin M) k`
  vanishing at `(X, y ∘ e)` with nonvanishing `h × h` Jacobian determinant at `(X, y ∘ e)`, and a
  polynomial `s` not vanishing at `(X, y ∘ e)` such that `s * Q'_ℓ ∈ Ideal.span (Set.range g)` for
  all `ℓ`.
-/

@[expose] public section

universe u

namespace TauCeti.Deformation

open MvPolynomial

/-! ### 1. Triangular Minimal-Polynomial Kernel Over a Base Field -/

section TriangularKernel

private theorem aeval_range_eq_adjoin_of_isIntegral {E L : Type u} [Field E] [Field L]
    [Algebra E L] {h : ℕ} (z : Fin h → L) (hz : ∀ i, IsIntegral E (z i)) :
    ∀ x ∈ IntermediateField.adjoin E (Set.range z),
      ∃ p : MvPolynomial (Fin h) E, MvPolynomial.aeval z p = x := by
  let A : Subalgebra E L := (MvPolynomial.aeval z).range
  have hint_A : Algebra.IsIntegral E A := by
    have hgen : A = Algebra.adjoin E (Set.range z) := by
      ext x
      simp only [A, MvPolynomial.aeval_range]
    constructor
    intro ⟨x, hx⟩
    rw [hgen] at hx
    have hx_int : IsIntegral E x :=
      Algebra.adjoin_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hz i) (fun _ ↦ isIntegral_algebraMap)
        (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ _ _ ha hb ↦ ha.mul hb) hx
    exact (isIntegral_algebraMap_iff (A := A) (B := L)).mp hx_int
  let F : IntermediateField E L :=
    { A with
      inv_mem' := fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have _ : IsField A :=
            (Algebra.IsIntegral.isField_iff_isField (R := E) (S := A)
              (FaithfulSMul.algebraMap_injective E A)).mp (Field.toIsField E)
          obtain ⟨y, hy⟩ := ‹IsField A›.mul_inv_cancel (show (⟨x, hx⟩ : A) ≠ 0 from
            fun h0 ↦ hx0 (congrArg Subtype.val h0))
          have hyL : x * y.1 = 1 := congrArg Subtype.val hy
          have hinv : x⁻¹ = y.1 := inv_eq_of_mul_eq_one_right hyL
          rw [hinv]
          exact y.2 }
  have hle : IntermediateField.adjoin E (Set.range z) ≤ F := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp⟩
  intro x hx
  exact hle hx

private theorem exists_monic_triangular_kernel {E L : Type u} [Field E] [Field L] [Algebra E L]
    {h : ℕ} (z : Fin h → L) (hz : ∀ i, IsSeparable E (z i)) :
    ∃ P : Fin h → MvPolynomial (Fin h) E,
      (∀ i, MvPolynomial.aeval z (P i) = 0) ∧
      (∀ i j : Fin h, i < j → MvPolynomial.pderiv j (P i) = 0) ∧
      (∀ i : Fin h, MvPolynomial.aeval z (MvPolynomial.pderiv i (P i)) ≠ 0) ∧
      RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin h) E →ₐ[E] L).toRingHom =
        Ideal.span (Set.range P) := by
  classical
  induction h with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    ext p
    rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have hp : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        rw [MvPolynomial.totalDegree]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d _ ↦ by
          have : d = 0 := Subsingleton.elim _ _
          simp [this]))
    constructor
    · intro h0
      rw [hp, MvPolynomial.aeval_C] at h0
      have hc0 : p.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective E L) (by simpa using h0)
      rw [hp, hc0, map_zero]
    · intro h0; simp [h0]
  | succ h ih =>
    let z₀ : Fin h → L := fun i ↦ z i.castSucc
    have hz₀ : ∀ i, IsSeparable E (z₀ i) := fun i ↦ hz i.castSucc
    obtain ⟨P₀, hP₀_zero, hP₀_tri, hP₀_diag, hP₀_ker⟩ := ih z₀ hz₀
    let E_h : IntermediateField E L := IntermediateField.adjoin E (Set.range z₀)
    let φ : MvPolynomial (Fin h) E →ₐ[E] E_h :=
      MvPolynomial.aeval (fun i : Fin h ↦
        (⟨z₀ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩ : E_h))
    have hφ_val : ∀ p : MvPolynomial (Fin h) E, (φ p : L) = MvPolynomial.aeval z₀ p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [φ, MvPolynomial.aeval_C]
        rfl
      | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
      | mul_X p i hp =>
        have hX : ((φ (MvPolynomial.X i) : E_h) : L) = z₀ i := by simp [φ]
        rw [map_mul, IntermediateField.coe_mul, hp, hX, map_mul, MvPolynomial.aeval_X]
    have hsurj : Function.Surjective φ := by
      intro ⟨x, hx⟩
      obtain ⟨p, hp⟩ := aeval_range_eq_adjoin_of_isIntegral z₀ (fun i ↦ (hz₀ i).isIntegral) x hx
      exact ⟨p, Subtype.ext ((hφ_val p).trans hp)⟩
    have hsep_last : IsSeparable E_h (z (Fin.last h)) :=
      IsSeparable.tower_top (L := E_h) (hz (Fin.last h))
    let μ : Polynomial E_h := minpoly E_h (z (Fin.last h))
    have hμ_monic : μ.Monic := minpoly.monic hsep_last.isIntegral
    have hμ_aeval : Polynomial.aeval (z (Fin.last h)) μ = 0 := minpoly.aeval E_h (z (Fin.last h))
    have hμ'_ne : Polynomial.aeval (z (Fin.last h)) μ.derivative ≠ 0 := by
      intro h0
      have hdvd : μ ∣ μ.derivative := minpoly.dvd E_h (z (Fin.last h)) h0
      have hcop : IsCoprime μ μ.derivative := hsep_last
      have hunit : IsUnit μ := by
        obtain ⟨a, b, hab⟩ := hcop
        obtain ⟨q, hq⟩ := hdvd
        exact IsUnit.of_mul_eq_one (a + b * q) (by
          rw [mul_add, ← mul_assoc, mul_comm μ b, mul_assoc, ← hq]
          linear_combination hab)
      exact (minpoly.irreducible hsep_last.isIntegral).not_isUnit hunit
    let coeffLift : ℕ → MvPolynomial (Fin h) E := fun n ↦
      if n = μ.natDegree then 1
      else if n < μ.natDegree then (hsurj (μ.coeff n)).choose
      else 0
    let μLift : Polynomial (MvPolynomial (Fin h) E) :=
      ∑ n ∈ Finset.range (μ.natDegree + 1), Polynomial.monomial n (coeffLift n)
    have hμLift_coeff : ∀ n, μLift.coeff n = coeffLift n := by
      intro n
      have hsum : μLift.coeff n =
          ∑ m ∈ Finset.range (μ.natDegree + 1), (Polynomial.monomial m (coeffLift m)).coeff n := by
        simp [μLift]
      rw [hsum]
      by_cases hn : n < μ.natDegree + 1
      · rw [Finset.sum_eq_single n]
        · rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl]
        · intro m _ hmn; rw [Polynomial.coeff_monomial_apply, ite_eq_right hmn]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · rw [Finset.sum_eq_zero]
        · have h1 : n ≠ μ.natDegree := by omega
          have h2 : ¬ n < μ.natDegree := by omega
          simp [coeffLift, h1, h2]
        · intro m hm
          have hmn : m ≠ n := by have := Finset.mem_range.mp hm; omega
          rw [Polynomial.coeff_monomial_apply, ite_eq_right hmn]
    have hμLift_deg : μLift.natDegree = μ.natDegree := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        rw [hμLift_coeff]
        simp [coeffLift, ne_of_gt hn, not_lt.mpr hn.le]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hμLift_coeff]
        simp [coeffLift]
    have hμLift_monic : μLift.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hμLift_deg, hμLift_coeff]
      simp [coeffLift]
    have hμLift_map : μLift.map φ.toRingHom = μ := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      change (μLift.map φ.toRingHom).coeff n = μ.coeff n
      rw [Polynomial.coeff_map, hμLift_coeff]
      simp only [coeffLift]
      split_ifs with h1 h2
      · subst h1; rw [map_one]; exact hμ_monic.leadingCoeff.symm
      · exact (hsurj (μ.coeff n)).choose_spec
      · rw [map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    let eFin : Fin (h + 1) ≃ Option (Fin h) :=
      { toFun := Fin.lastCases none some
        invFun := Option.elim' (Fin.last h) Fin.castSucc
        left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun o ↦ by cases o <;> simp }
    let toPoly : MvPolynomial (Fin (h + 1)) E ≃ₐ[E] Polynomial (MvPolynomial (Fin h) E) :=
      (MvPolynomial.renameEquiv E eFin).trans (MvPolynomial.optionEquivLeft E (Fin h))
    have htoPoly_C : ∀ a : E, toPoly (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      intro a
      simp [toPoly, MvPolynomial.optionEquivLeft_C]
    have htoPoly_castSucc : ∀ (q : MvPolynomial (Fin h) E),
        toPoly (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.rename_C, htoPoly_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        simp only [map_mul, hp, MvPolynomial.rename_X]
        congr 1
        simp [toPoly, eFin]
    have htoPoly_last : toPoly (MvPolynomial.X (Fin.last h)) = Polynomial.X := by
      simp [toPoly, eFin]
    have htoPoly_eval : ∀ (q : MvPolynomial (Fin (h + 1)) E),
        Polynomial.aeval (z (Fin.last h)) ((toPoly q).map φ.toRingHom) =
          MvPolynomial.aeval z q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [htoPoly_C, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
        exact (hφ_val (MvPolynomial.C a)).trans (by simp)
      | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, Polynomial.map_mul, map_mul, hp, map_mul]
        congr 1
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [htoPoly_last]
        · have hX : toPoly (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
            simpa using htoPoly_castSucc (MvPolynomial.X j)
          rw [hX, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_X]
          exact (hφ_val (MvPolynomial.X j)).trans (by simp [z₀])
    have htoPoly_pderiv_last : ∀ (q : MvPolynomial (Fin (h + 1)) E),
        toPoly (MvPolynomial.pderiv (Fin.last h) q) = (toPoly q).derivative := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [htoPoly_C, Polynomial.derivative_C, MvPolynomial.pderiv_C, map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul,
          Polynomial.derivative_mul, hp]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [htoPoly_last]
        · have hne : j.castSucc ≠ Fin.last h := Fin.castSucc_ne_last j
          have hX : toPoly (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
            simpa using htoPoly_castSucc (MvPolynomial.X j)
          simp [hX, MvPolynomial.pderiv_X_of_ne hne]
    have hpderiv_castSucc : ∀ (j' : Fin h) (q : MvPolynomial (Fin h) E),
        MvPolynomial.pderiv j'.castSucc (MvPolynomial.rename Fin.castSucc q) =
          MvPolynomial.rename Fin.castSucc (MvPolynomial.pderiv j' q) := by
      intro j' q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m hp =>
        rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
          map_mul, hp, MvPolynomial.rename_X]
        by_cases hm : m = j'
        · subst hm; simp
        · have hm' : m.castSucc ≠ j'.castSucc := fun heq ↦ hm (Fin.castSucc_injective h heq)
          simp [MvPolynomial.pderiv_X_of_ne hm, MvPolynomial.pderiv_X_of_ne hm']
    let P : Fin (h + 1) → MvPolynomial (Fin (h + 1)) E :=
      Fin.lastCases (toPoly.symm μLift) (fun i ↦ MvPolynomial.rename Fin.castSucc (P₀ i))
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [P, Fin.lastCases_last]
        rw [← htoPoly_eval, AlgEquiv.apply_symm_apply, hμLift_map, hμ_aeval]
      · simp only [P, Fin.lastCases_castSucc, MvPolynomial.aeval_rename]
        exact hP₀_zero j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _
          simp only [P, Fin.lastCases_castSucc]
          apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
          intro hmem
          have hsub := MvPolynomial.vars_rename Fin.castSucc (P₀ i') hmem
          obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hsub
          exact Fin.castSucc_ne_last k' hk'
        · intro hij
          simp only [P, Fin.lastCases_castSucc]
          have hlt : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
          rw [hpderiv_castSucc j' (P₀ i'), hP₀_tri i' j' hlt, map_zero]
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [P, Fin.lastCases_last]
        rw [← htoPoly_eval, htoPoly_pderiv_last, AlgEquiv.apply_symm_apply,
          ← Polynomial.derivative_map, hμLift_map]
        exact hμ'_ne
      · simp only [P, Fin.lastCases_castSucc]
        rw [hpderiv_castSucc i' (P₀ i'), MvPolynomial.aeval_rename]
        exact hP₀_diag i'
    · refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
      · intro Q hQ
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hQ
        let Qp : Polynomial (MvPolynomial (Fin h) E) := toPoly Q
        let quot := Qp /ₘ μLift
        let rem := Qp %ₘ μLift
        have hdiv : Qp = rem + μLift * quot := (Polynomial.modByMonic_add_div Qp μLift).symm
        have hrem_deg : rem.degree < μLift.degree := Polynomial.degree_modByMonic_lt Qp hμLift_monic
        have hrem_map_zero : rem.map φ.toRingHom = 0 := by
          have hrem_eval : Polynomial.aeval (z (Fin.last h)) (rem.map φ.toRingHom) = 0 := by
            have h1 : Polynomial.aeval (z (Fin.last h)) (Qp.map φ.toRingHom) = 0 := by
              rw [htoPoly_eval Q, hQ]
            rw [hdiv, Polynomial.map_add, Polynomial.map_mul, hμLift_map, map_add, map_mul,
              hμ_aeval, zero_mul, add_zero] at h1
            exact h1
          by_contra hne
          have hdvd : μ ∣ rem.map φ.toRingHom := minpoly.dvd E_h (z (Fin.last h)) hrem_eval
          have hle : μ.degree ≤ (rem.map φ.toRingHom).degree :=
            Polynomial.degree_le_of_dvd hdvd hne
          have hle2 : (rem.map φ.toRingHom).degree ≤ rem.degree := Polynomial.degree_map_le
          have hμ_deg_eq : μ.degree = μLift.degree := by
            rw [Polynomial.degree_eq_natDegree hμ_monic.ne_zero,
              Polynomial.degree_eq_natDegree hμLift_monic.ne_zero, hμLift_deg]
          exact not_lt_of_ge (hμ_deg_eq ▸ hle.trans hle2) hrem_deg
        have hrem_mem : toPoly.symm rem ∈ Ideal.span (Set.range P) := by
          rw [rem.as_sum_range, map_sum]
          refine Ideal.sum_mem _ fun n _ ↦ ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          have hc_ker : rem.coeff n ∈ RingHom.ker (MvPolynomial.aeval z₀ :
              MvPolynomial (Fin h) E →ₐ[E] L).toRingHom := by
            rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hφ_val]
            have hcn := congrArg (fun f : Polynomial E_h ↦ f.coeff n) hrem_map_zero
            rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcn
            exact congrArg Subtype.val hcn
          rw [hP₀_ker] at hc_ker
          have hC_eq : toPoly.symm (Polynomial.C (rem.coeff n)) =
              MvPolynomial.rename Fin.castSucc (rem.coeff n) := by
            apply toPoly.injective
            rw [AlgEquiv.apply_symm_apply, htoPoly_castSucc]
          rw [hC_eq]
          refine Ideal.mul_mem_right _ _ ?_
          have hmap_le :
              (Ideal.span (Set.range P₀)).map (MvPolynomial.rename Fin.castSucc).toRingHom ≤
                Ideal.span (Set.range P) := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            exact Ideal.subset_span ⟨j.castSucc, by simp [P]⟩
          exact hmap_le (Ideal.mem_map_of_mem _ hc_ker)
        have hQ_eq : Q = toPoly.symm rem + toPoly.symm μLift * toPoly.symm quot := by
          apply toPoly.injective
          simp [Qp, hdiv]
        rw [hQ_eq]
        refine Ideal.add_mem _ hrem_mem (Ideal.mul_mem_right _ _ ?_)
        exact Ideal.subset_span ⟨Fin.last h, by simp [P]⟩
      · rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [P, Fin.lastCases_last]
          rw [← htoPoly_eval, AlgEquiv.apply_symm_apply, hμLift_map, hμ_aeval]
        · simp only [P, Fin.lastCases_castSucc, MvPolynomial.aeval_rename]
          exact hP₀_zero j

end TriangularKernel

/-! ### 2. Clearing Denominators and Main Triangular Jacobian System Theorem -/

section MainTheorem

private theorem exists_clear_denom_adjoin {k : Type u} [Field k] {r : ℕ}
    {S : Type*} (y : S → MvPowerSeries (Fin r) k)
    (hy_indep : ∀ F : MvPolynomial S (MvPolynomial (Fin r) k),
      MvPolynomial.aeval y F = 0 → F = 0) :
    let R₀ := MvPolynomial (Fin r) k
    let P := MvPowerSeries (Fin r) k
    let K₀ := FractionRing R₀
    let L := FractionRing P
    let _ : Algebra K₀ L := (fracPolyToPowerSeries (k := k) r).toAlgebra
    let E : IntermediateField K₀ L :=
      IntermediateField.adjoin K₀ (Set.range fun i : S ↦ algebraMap P L (y i))
    ∀ x : E, ∃ a b : MvPolynomial S R₀, b ≠ 0 ∧
      algebraMap P L (MvPolynomial.aeval y b) * x.1 =
        algebraMap P L (MvPolynomial.aeval y a) := by
  intro R₀ P K₀ L _ E x
  have hinj_PL : Function.Injective (algebraMap P L) := FaithfulSMul.algebraMap_injective P L
  let ι : K₀ →+* L := fracPolyToPowerSeries (k := k) r
  let H : IntermediateField K₀ L :=
    { carrier := { z : L | ∃ a b : MvPolynomial S R₀, b ≠ 0 ∧
        algebraMap P L (MvPolynomial.aeval y b) * z = algebraMap P L (MvPolynomial.aeval y a) }
      mul_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_mul]
        calc
          algebraMap P L (MvPolynomial.aeval y b₁) * algebraMap P L (MvPolynomial.aeval y b₂) *
              (z₁ * z₂)
              = (algebraMap P L (MvPolynomial.aeval y b₁) * z₁) *
                (algebraMap P L (MvPolynomial.aeval y b₂) * z₂) := by ring
          _ = _ := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_add, map_mul]
        calc
          algebraMap P L (MvPolynomial.aeval y b₁) * algebraMap P L (MvPolynomial.aeval y b₂) *
              (z₁ + z₂)
              = (algebraMap P L (MvPolynomial.aeval y b₁) * z₁) *
                  algebraMap P L (MvPolynomial.aeval y b₂) +
                (algebraMap P L (MvPolynomial.aeval y b₂) * z₂) *
                  algebraMap P L (MvPolynomial.aeval y b₁) := by ring
          _ = _ := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro z ⟨a, b, hb, h⟩
        by_cases hz : z = 0
        · refine ⟨0, 1, one_ne_zero, by simp [hz]⟩
        · have ha : a ≠ 0 := by
            intro ha0
            rw [ha0, map_zero, map_zero] at h
            rcases mul_eq_zero.mp h with hb0 | hz0
            · exact hb (hy_indep b (hinj_PL (by simpa using hb0)))
            · exact hz hz0
          refine ⟨b, a, ha, ?_⟩
          rw [← h, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      algebraMap_mem' := fun c ↦ by
        obtain ⟨num, den, hden_nzd, hden⟩ := IsFractionRing.div_surjective (A := R₀) c
        refine ⟨MvPolynomial.C num, MvPolynomial.C den, ?_, ?_⟩
        · intro hC
          have hden0 : den = 0 := by
            have h0 := congrArg (fun p : MvPolynomial S R₀ ↦ p.coeff 0) hC
            simpa using h0
          exact mem_nonZeroDivisors_iff_ne_zero.mp hden_nzd hden0
        · have hden_K0 : algebraMap R₀ K₀ den ≠ 0 := by
            intro h0
            have : den = 0 := (FaithfulSMul.algebraMap_injective R₀ K₀) (by simpa using h0)
            exact mem_nonZeroDivisors_iff_ne_zero.mp hden_nzd this
          have hc : ι (algebraMap R₀ K₀ den) * ι c = ι (algebraMap R₀ K₀ num) := by
            rw [← map_mul, ← hden, mul_div_cancel₀ _ hden_K0]
          simp only [MvPolynomial.aeval_C]
          change algebraMap P L (algebraMap R₀ P den) * ι c =
            algebraMap P L (algebraMap R₀ P num)
          dsimp only [ι] at hc
          rwa [fracPolyToPowerSeries_algebraMap, fracPolyToPowerSeries_algebraMap] at hc }
  have hle : E ≤ H := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
  exact hle x.2

private theorem exists_common_denom_finset {k : Type u} [Field k] {r : ℕ}
    {S : Type*} {E : Type u} [Field E] {ψ : MvPolynomial S (MvPolynomial (Fin r) k) →+* E}
    (hfrac : ∀ x : E, ∃ a b : MvPolynomial S (MvPolynomial (Fin r) k), b ≠ 0 ∧ ψ b * x = ψ a)
    {α : Type*} (s : Finset α) (f : s → E) :
    ∃ (d : MvPolynomial S (MvPolynomial (Fin r) k))
      (num : s → MvPolynomial S (MvPolynomial (Fin r) k)),
      d ≠ 0 ∧ ∀ i, ψ d * f i = ψ (num i) := by
  classical
  have hchoose : ∀ i : s, ∃ ab : MvPolynomial S (MvPolynomial (Fin r) k) ×
      MvPolynomial S (MvPolynomial (Fin r) k), ab.2 ≠ 0 ∧ ψ ab.2 * f i = ψ ab.1 := fun i ↦
    let ⟨a, b, hb, h⟩ := hfrac (f i); ⟨(a, b), hb, h⟩
  choose ab hab_ne hab_eq using hchoose
  let d := ∏ i ∈ s.attach, (ab i).2
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hab_ne i
  refine ⟨d, fun i ↦ (∏ j ∈ s.attach.erase i, (ab j).2) * (ab i).1, hd_ne, fun i ↦ ?_⟩
  have hsplit : d = (∏ j ∈ s.attach.erase i, (ab j).2) * (ab i).2 := by
    dsimp only [d]
    rw [mul_comm, Finset.mul_prod_erase s.attach (fun j ↦ (ab j).2) (Finset.mem_attach s i)]
  rw [hsplit, map_mul, mul_assoc, hab_eq i, ← map_mul]

private noncomputable def toBigEquiv {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M) :
    MvPolynomial (Fin h) (MvPolynomial S (MvPolynomial (Fin r) k)) ≃ₐ[k]
      MvPolynomial (Fin r ⊕ Fin M) k :=
  (((MvPolynomial.sumAlgEquiv (MvPolynomial (Fin r) k) (Fin h) S).symm.restrictScalars k).trans
    ((MvPolynomial.sumAlgEquiv k (Fin h ⊕ S) (Fin r)).symm.trans
      (MvPolynomial.renameEquiv k ((Equiv.sumComm (Fin h ⊕ S) (Fin r)).trans
        (Equiv.sumCongr (Equiv.refl (Fin r)) eSum)))))

private theorem toBigEquiv_X {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M) (j : Fin h) :
    toBigEquiv (k := k) (r := r) eSum (MvPolynomial.X j) =
      MvPolynomial.X (Sum.inr (eSum (Sum.inl j))) := by
  dsimp only [toBigEquiv]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.sumAlgEquiv_symm_X,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rfl

private theorem toBigEquiv_C_X {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M) (j : S) :
    toBigEquiv (k := k) (r := r) eSum (MvPolynomial.C (MvPolynomial.X j)) =
      MvPolynomial.X (Sum.inr (eSum (Sum.inr j))) := by
  dsimp only [toBigEquiv]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.sumAlgEquiv_symm_X,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rfl

private theorem toBigEquiv_C_C {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M) (p : MvPolynomial (Fin r) k) :
    toBigEquiv (k := k) (r := r) eSum (MvPolynomial.C (MvPolynomial.C p)) =
      MvPolynomial.rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C]
    change toBigEquiv (k := k) (r := r) eSum (algebraMap k _ a) = MvPolynomial.C a
    rw [AlgEquiv.commutes]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    simp only [map_mul, hp, MvPolynomial.rename_X]
    congr 1
    dsimp only [toBigEquiv]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
      MvPolynomial.sumAlgEquiv_symm_C_C, MvPolynomial.sumAlgEquiv_symm_C_X,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rfl

private theorem toBigEquiv_pderiv {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M) (j : Fin h)
    (q : MvPolynomial (Fin h) (MvPolynomial S (MvPolynomial (Fin r) k))) :
    MvPolynomial.pderiv (Sum.inr (eSum (Sum.inl j))) (toBigEquiv (k := k) (r := r) eSum q) =
      toBigEquiv (k := k) (r := r) eSum (MvPolynomial.pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero]
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    induction a using MvPolynomial.induction_on with
    | C p =>
      rw [toBigEquiv_C_C]
      intro hmem
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Sum.inl p hmem)
      cases ht
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, map_add]
      intro hmem
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h0 | h0
      · exact h₁ h0
      · exact h₂ h0
    | mul_X a₁ s h₁ =>
      rw [map_mul, map_mul, toBigEquiv_C_X]
      intro hmem
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem) with h0 | h0
      · exact h₁ h0
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h0
        have h3 := eSum.injective (Sum.inr.inj h0.symm)
        cases h3
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      hp, toBigEquiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (Sum.inr (eSum (Sum.inl i)) : Fin r ⊕ Fin M) ≠ Sum.inr (eSum (Sum.inl j)) :=
        fun h0 ↦ hij (Sum.inl.inj (eSum.injective (Sum.inr.inj h0)))
      simp [MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_X_of_ne hij']

private theorem toBigEquiv_eval {k : Type u} [Field k] {r M h : ℕ} {S : Type*}
    (eSum : (Fin h ⊕ S) ≃ Fin M)
    {E : Type u} [Field E] {L : Type u} [Field L] [Algebra E L]
    (y' : Fin M → MvPowerSeries (Fin r) k) (yS : S → MvPowerSeries (Fin r) k)
    (heSum_inr : ∀ j : S, y' (eSum (Sum.inr j)) = yS j)
    (ψ : MvPolynomial S (MvPolynomial (Fin r) k) →+* E)
    (iPL : MvPowerSeries (Fin r) k →+* L)
    (hψ_val : ∀ a : MvPolynomial S (MvPolynomial (Fin r) k),
      algebraMap E L (ψ a) = iPL (MvPolynomial.aeval yS a))
    (q : MvPolynomial (Fin h) (MvPolynomial S (MvPolynomial (Fin r) k))) :
    iPL (MvPolynomial.aeval (Sum.elim MvPowerSeries.X y')
      (toBigEquiv (k := k) (r := r) eSum q)) =
      MvPolynomial.aeval (fun j : Fin h ↦ iPL (y' (eSum (Sum.inl j))))
        (MvPolynomial.map ψ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C, hψ_val a]
    congr 1
    induction a using MvPolynomial.induction_on with
    | C p =>
      rw [toBigEquiv_C_C, MvPolynomial.aeval_rename, MvPolynomial.aeval_C]
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C]
        ext d
        change MvPowerSeries.coeff d (MvPowerSeries.C c) =
          MvPowerSeries.coeff d ((MvPolynomial.C c : MvPolynomial (Fin r) k) :
            MvPowerSeries (Fin r) k)
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
        by_cases h0 : 0 = d
        · subst h0; simp
        · simp [h0, Ne.symm h0]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p₁ t h₁ =>
        simp only [map_mul, h₁, MvPolynomial.aeval_X]
        congr 1
        ext d
        change MvPowerSeries.coeff d (MvPowerSeries.X t) =
          MvPowerSeries.coeff d ((MvPolynomial.X t : MvPolynomial (Fin r) k) :
            MvPowerSeries (Fin r) k)
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
        by_cases h0 : Finsupp.single t 1 = d
        · subst h0; simp
        · simp [h0, Ne.symm h0]
    | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X a₁ j h₁ =>
      simp only [map_mul, h₁, toBigEquiv_C_X, MvPolynomial.aeval_X, Sum.elim_inr, heSum_inr]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, toBigEquiv_X, MvPolynomial.map_X, MvPolynomial.aeval_X, Sum.elim_inr]

private theorem exists_clear_denom_mvPoly {k : Type u} [Field k] {r h : ℕ}
    {S : Type*} {E : Type u} [Field E]
    {ψ : MvPolynomial S (MvPolynomial (Fin r) k) →+* E}
    (hfrac : ∀ x : E, ∃ a b : MvPolynomial S (MvPolynomial (Fin r) k), b ≠ 0 ∧ ψ b * x = ψ a)
    (p : MvPolynomial (Fin h) E) :
    ∃ (d : MvPolynomial S (MvPolynomial (Fin r) k))
      (gP : MvPolynomial (Fin h) (MvPolynomial S (MvPolynomial (Fin r) k))),
      d ≠ 0 ∧ MvPolynomial.C (ψ d) * p = MvPolynomial.map ψ gP := by
  classical
  let supp := p.support
  obtain ⟨d, num, hd_ne, hnum⟩ := exists_common_denom_finset hfrac supp
    (fun e : supp ↦ p.coeff e.1)
  let gP : MvPolynomial (Fin h) (MvPolynomial S (MvPolynomial (Fin r) k)) :=
    ∑ e ∈ supp.attach, MvPolynomial.monomial e.1 (num e)
  refine ⟨d, gP, hd_ne, ?_⟩
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ supp
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      exact hnum ⟨m, hm⟩
    · intro e _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hne (Subtype.ext heq))]
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨m, hm⟩) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, Finset.sum_eq_zero]
    · rw [map_zero]
    · intro e _
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (heq : e.1 = m) ↦ hm (heq ▸ e.2))]

/-- Given a finite family of polynomials `Q ℓ ∈ k[X₀, …, X_{r-1}, Y₀, …, Y_{M-1}]` vanishing at
`(X, y)` for `y : Fin M → k⟦X⟧`, there exist a natural number `h ≤ M`, a coordinate permutation
`e : Fin M ≃ Fin M`, a square polynomial system `g : Fin h → k[X, Y]` vanishing at `(X, y ∘ e)`
whose `h × h` Jacobian determinant with respect to `Y₀, …, Y_{h-1}` does not vanish at
`(X, y ∘ e)`, and a polynomial `s ∈ k[X, Y]` not vanishing at `(X, y ∘ e)` such that
`s * Q'_ℓ ∈ Ideal.span (Set.range g)` for every `ℓ`, where `Q'_ℓ` is `Q ℓ` with `Y`-variables
renamed by `e.symm`. -/
theorem exists_triangular_jacobian_system {k : Type u} [Field k] {r M K : ℕ}
    (Q : Fin K → MvPolynomial (Fin r ⊕ Fin M) k)
    (y : Fin M → MvPowerSeries (Fin r) k)
    (hQ : ∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X y) (Q ℓ) = 0) :
    ∃ (h : ℕ) (hh : h ≤ M) (e : Fin M ≃ Fin M)
      (g : Fin h → MvPolynomial (Fin r ⊕ Fin M) k)
      (s : MvPolynomial (Fin r ⊕ Fin M) k),
      (∀ i, MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e)) (g i) = 0) ∧
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e))
        (Matrix.det (Matrix.of fun (i j : Fin h) ↦
          MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i))) ≠ 0 ∧
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e)) s ≠ 0 ∧
      (∀ ℓ, s * MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) e.symm) (Q ℓ) ∈
        Ideal.span (Set.range g)) := by
  classical
  obtain ⟨S, hy_indep, hSgood⟩ := algIndep_of_minimal_separating y
  let R₀ := MvPolynomial (Fin r) k
  let P := MvPowerSeries (Fin r) k
  let K₀ := FractionRing R₀
  let L := FractionRing P
  have hinj_PL : Function.Injective (algebraMap P L) := FaithfulSMul.algebraMap_injective P L
  let ι : K₀ →+* L := fracPolyToPowerSeries (k := k) r
  let _ : Algebra K₀ L := ι.toAlgebra
  let E : IntermediateField K₀ L :=
    IntermediateField.adjoin K₀ ((fun i : Fin M ↦ algebraMap P L (y i)) '' (S : Set (Fin M)))
  let h : ℕ := Sᶜ.card
  have hh : h ≤ M := by
    have := Finset.card_le_univ Sᶜ
    simpa [h] using this
  have hS_card : S.card = M - h := by
    have hsum := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at hsum
    omega
  let eCompl : Fin h ≃ {i : Fin M // i ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let eS : Fin (M - h) ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let eSplit : Fin h ⊕ Fin (M - h) ≃ Fin M :=
    (Equiv.sumCongr eCompl eS).trans
      ((Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeEquivRight (fun i ↦ by simp [Finset.mem_compl]))).trans
        (Equiv.sumCompl (· ∈ Sᶜ)))
  let eFinSum : Fin h ⊕ Fin (M - h) ≃ Fin M :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hh))
  let e : Fin M ≃ Fin M := eFinSum.symm.trans eSplit
  have he_ge : ∀ j : Fin (M - h),
      e (finCongr (Nat.add_sub_cancel' hh) (Fin.natAdd h j)) = (eS j).1 := by
    intro j
    have h1 : eFinSum (Sum.inr j) = finCongr (Nat.add_sub_cancel' hh) (Fin.natAdd h j) := by
      apply Fin.ext; simp [eFinSum]
    have h2 : eFinSum.symm (finCongr (Nat.add_sub_cancel' hh) (Fin.natAdd h j)) = Sum.inr j := by
      rw [← h1, Equiv.symm_apply_apply]
    dsimp only [e]
    rw [Equiv.trans_apply, h2]
    simp [eSplit]
  let z : Fin h → L := fun j ↦ algebraMap P L (y (e (Fin.castLE hh j)))
  have hz : ∀ j, IsSeparable E (z j) := fun j ↦ hSgood (e (Fin.castLE hh j))
  obtain ⟨P_E, hP_zero, hP_tri, hP_diag, hP_ker⟩ := exists_monic_triangular_kernel z hz
  let ψ : MvPolynomial S R₀ →+* E :=
    MvPolynomial.eval₂Hom ((algebraMap K₀ E).comp (algebraMap R₀ K₀))
      (fun j : S ↦ ⟨algebraMap P L (y j.1),
        IntermediateField.subset_adjoin K₀ _ ⟨j.1, j.2, rfl⟩⟩)
  have hψ_val : ∀ a : MvPolynomial S R₀,
      (ψ a : L) = algebraMap P L (MvPolynomial.aeval (fun j : S ↦ y j.1) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have h1 : ψ (MvPolynomial.C c) = algebraMap K₀ E (algebraMap R₀ K₀ c) := by simp [ψ]
      rw [h1, MvPolynomial.aeval_C]
      change ι (algebraMap R₀ K₀ c) = algebraMap P L (algebraMap R₀ P c)
      exact IsFractionRing.lift_algebraMap _ c
    | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
    | mul_X p j hp =>
      have hX : ((ψ (MvPolynomial.X j) : E) : L) = algebraMap P L (y j.1) := by simp [ψ]
      rw [map_mul, IntermediateField.coe_mul, hp, hX, map_mul, MvPolynomial.aeval_X, map_mul]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hval : algebraMap P L (MvPolynomial.aeval (fun j : S ↦ y j.1) (a - b)) = 0 := by
      rw [map_sub, map_sub, ← hψ_val a, ← hψ_val b, hab, sub_self]
    exact sub_eq_zero.mp (hy_indep (a - b) (hinj_PL (by simpa using hval)))
  have hfrac : ∀ x : E, ∃ a b : MvPolynomial S R₀, b ≠ 0 ∧ ψ b * x = ψ a := by
    intro x
    have hset : (fun i ↦ algebraMap P L (y i)) '' (S : Set (Fin M)) =
        Set.range (fun i : S ↦ algebraMap P L (y i.1)) := by
      ext t
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    have hE_eq :
        E = IntermediateField.adjoin K₀ (Set.range fun i : S ↦ algebraMap P L (y i.1)) := by
      dsimp only [E]
      rw [hset]
    obtain ⟨a, b, hb, hcl⟩ := exists_clear_denom_adjoin (fun i : S ↦ y i.1) hy_indep
      ⟨x.1, hE_eq ▸ x.2⟩
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    simpa [hψ_val] using hcl
  let eSum : (Fin h ⊕ S) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl (Fin h)) eS.symm).trans eFinSum
  have heSum_inl : ∀ j : Fin h, eSum (Sum.inl j) = Fin.castLE hh j := by
    intro j; apply Fin.ext; simp [eSum, eFinSum]
  have heSum_inr : ∀ j : S, e (eSum (Sum.inr j)) = j.1 := by
    intro j
    simp only [eSum, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
    have h1 : eFinSum (Sum.inr (eS.symm j)) =
        finCongr (Nat.add_sub_cancel' hh) (Fin.natAdd h (eS.symm j)) := by
      apply Fin.ext; simp [eFinSum]
    rw [h1, he_ge (eS.symm j), Equiv.apply_symm_apply]
  let toBig := toBigEquiv (k := k) (r := r) eSum
  have htoBig_eval : ∀ q : MvPolynomial (Fin h) (MvPolynomial S R₀),
      algebraMap P L (MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e)) (toBig q)) =
        MvPolynomial.aeval z (MvPolynomial.map ψ q) := by
    intro q
    have h1 := toBigEquiv_eval (k := k) (r := r) eSum (y ∘ e) (fun j : S ↦ y j.1)
      (fun j ↦ by simp [heSum_inr]) ψ (algebraMap P L) (fun a ↦ hψ_val a) q
    have hz_eq : (fun j : Fin h ↦ algebraMap P L ((y ∘ e) (eSum (Sum.inl j)))) = z := by
      funext j; simp [z, heSum_inl]
    rwa [hz_eq] at h1
  have htoBig_pderiv : ∀ (j : Fin h) (q : MvPolynomial (Fin h) (MvPolynomial S R₀)),
      MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (toBig q) =
        toBig (MvPolynomial.pderiv j q) := fun j q ↦ by
    rw [← heSum_inl j]
    exact toBigEquiv_pderiv eSum j q
  have hclear_P : ∀ i : Fin h, ∃ (d : MvPolynomial S R₀)
      (gP : MvPolynomial (Fin h) (MvPolynomial S R₀)),
      d ≠ 0 ∧ MvPolynomial.C (ψ d) * P_E i = MvPolynomial.map ψ gP :=
    fun i ↦ exists_clear_denom_mvPoly hfrac (P_E i)
  choose dP gPoly hdP_ne hgPoly_eq using hclear_P
  let g : Fin h → MvPolynomial (Fin r ⊕ Fin M) k := fun i ↦ toBig (gPoly i)
  let Q' : Fin K → MvPolynomial (Fin r ⊕ Fin M) k :=
    fun ℓ ↦ MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) e.symm) (Q ℓ)
  have hQ'_eval : ∀ ℓ, MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e)) (Q' ℓ) = 0 := by
    intro ℓ
    simp only [Q', MvPolynomial.aeval_rename]
    have hcomp : Sum.elim MvPowerSeries.X (y ∘ e) ∘ ⇑(Equiv.sumCongr (Equiv.refl _) e.symm) =
        Sum.elim MvPowerSeries.X y := by
      ext t; cases t with
      | inl i => rfl
      | inr j => simp
    rw [hcomp]
    exact hQ ℓ
  have hQ'_mem : ∀ ℓ : Fin K, ∃ a : Fin h → MvPolynomial (Fin h) E,
      MvPolynomial.map ψ (toBig.symm (Q' ℓ)) = ∑ i : Fin h, a i * P_E i := by
    intro ℓ
    have hker : MvPolynomial.map ψ (toBig.symm (Q' ℓ)) ∈
        RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin h) E →ₐ[E] L).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← htoBig_eval,
        AlgEquiv.apply_symm_apply, hQ'_eval ℓ, map_zero]
    rw [hP_ker, Ideal.mem_span_range_iff_exists_fun] at hker
    obtain ⟨a, ha⟩ := hker
    exact ⟨a, ha.symm⟩
  choose aQ haQ using hQ'_mem
  let bQ : Fin K → Fin h → MvPolynomial (Fin h) E :=
    fun ℓ i ↦ MvPolynomial.C (ψ (dP i))⁻¹ * aQ ℓ i
  have hbQ_eq : ∀ ℓ, MvPolynomial.map ψ (toBig.symm (Q' ℓ)) =
      ∑ i : Fin h, bQ ℓ i * MvPolynomial.map ψ (gPoly i) := by
    intro ℓ
    rw [haQ ℓ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hgPoly_eq i, show bQ ℓ i = MvPolynomial.C (ψ (dP i))⁻¹ * aQ ℓ i from rfl]
    have hψne : ψ (dP i) ≠ 0 := fun h0 ↦ hdP_ne i (hψ_inj (by simpa using h0))
    calc
      aQ ℓ i * P_E i =
          (MvPolynomial.C (ψ (dP i))⁻¹ * MvPolynomial.C (ψ (dP i))) * (aQ ℓ i * P_E i) := by
        rw [← map_mul, inv_mul_cancel₀ hψne, map_one, one_mul]
      _ = MvPolynomial.C (ψ (dP i))⁻¹ * aQ ℓ i * (MvPolynomial.C (ψ (dP i)) * P_E i) := by ring
  let allMonoms : Finset (Fin K × Fin h × (Fin h →₀ ℕ)) :=
    Finset.univ.biUnion fun ℓ ↦ Finset.univ.biUnion fun i ↦
      (bQ ℓ i).support.image fun m ↦ (ℓ, i, m)
  obtain ⟨s₀, numS, hs₀_ne, hnumS⟩ := exists_common_denom_finset hfrac allMonoms
    (fun t : allMonoms ↦ (bQ t.1.1 t.1.2.1).coeff t.1.2.2)
  let cQ : Fin K → Fin h → MvPolynomial (Fin h) (MvPolynomial S R₀) :=
    fun ℓ i ↦ ∑ m ∈ (bQ ℓ i).support.attach,
      MvPolynomial.monomial m.1 (numS ⟨(ℓ, i, m.1),
        Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨m.1, m.2, rfl⟩⟩⟩⟩)
  have hcQ_eq : ∀ ℓ i, MvPolynomial.C (ψ s₀) * bQ ℓ i = MvPolynomial.map ψ (cQ ℓ i) := by
    intro ℓ i
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ (bQ ℓ i).support
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
        exact hnumS ⟨(ℓ, i, m), _⟩
      · intro e _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hne (Subtype.ext heq))]
      · intro hnot; exact absurd (Finset.mem_attach _ ⟨m, hm⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, Finset.sum_eq_zero]
      · rw [map_zero]
      · intro e _
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (heq : e.1 = m) ↦ hm (heq ▸ e.2))]
  let s : MvPolynomial (Fin r ⊕ Fin M) k := toBig (MvPolynomial.C s₀)
  refine ⟨h, hh, e, g, s, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hinj_PL
    rw [map_zero, htoBig_eval (gPoly i), ← hgPoly_eq i, map_mul, hP_zero i, mul_zero]
  · let Mjac : Matrix (Fin h) (Fin h) (MvPolynomial (Fin r ⊕ Fin M) k) :=
      Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inr (Fin.castLE hh j)) (g i)
    have htri : Mjac.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change j > i at hij
      simp only [Mjac, Matrix.of_apply, g, htoBig_pderiv]
      suffices MvPolynomial.pderiv j (gPoly i) = 0 by rw [this, map_zero]
      have hmap_zero : MvPolynomial.map ψ (MvPolynomial.pderiv j (gPoly i)) = 0 := by
        rw [← MvPolynomial.pderiv_map, ← hgPoly_eq i, MvPolynomial.pderiv_C_mul,
          hP_tri i j hij, mul_zero]
      exact MvPolynomial.map_injective ψ hψ_inj (by simpa using hmap_zero)
    rw [Matrix.det_of_isLowerTriangular Mjac htri]
    intro hdet0
    have hdetL : algebraMap P L (MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e))
        (∏ i : Fin h, Mjac i i)) = 0 := by
      rw [hdet0, map_zero]
    rw [map_prod, map_prod] at hdetL
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hdetL
    simp only [Mjac, Matrix.of_apply, g, htoBig_pderiv] at hi0
    rw [htoBig_eval (MvPolynomial.pderiv i (gPoly i)), ← MvPolynomial.pderiv_map,
      ← hgPoly_eq i, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C] at hi0
    rcases mul_eq_zero.mp hi0 with hd0 | hdiag0
    · have hψ0 : ψ (dP i) = 0 := Subtype.ext hd0
      exact hdP_ne i (hψ_inj (by simpa using hψ0))
    · exact hP_diag i hdiag0
  · intro hs0
    have hsL : algebraMap P L (MvPolynomial.aeval (Sum.elim MvPowerSeries.X (y ∘ e)) s) = 0 := by
      rw [hs0, map_zero]
    rw [htoBig_eval (MvPolynomial.C s₀), MvPolynomial.map_C, MvPolynomial.aeval_C] at hsL
    have hψ0 : ψ s₀ = 0 := Subtype.ext hsL
    exact hs₀_ne (hψ_inj (by simpa using hψ0))
  · intro ℓ
    have heq_small : MvPolynomial.C s₀ * toBig.symm (Q' ℓ) =
        ∑ i : Fin h, cQ ℓ i * gPoly i := by
      apply MvPolynomial.map_injective ψ hψ_inj
      rw [map_mul, MvPolynomial.map_C, hbQ_eq ℓ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← hcQ_eq ℓ i, ← mul_assoc]
    have heq_big : s * Q' ℓ = ∑ i : Fin h, toBig (cQ ℓ i) * g i := by
      have h := congrArg toBig heq_small
      simpa [s, g, map_mul, map_sum] using h
    rw [heq_big]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end MainTheorem

end TauCeti.Deformation
