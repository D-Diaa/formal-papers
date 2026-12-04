module

public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RingHom.StandardSyntomic

import PaperLib.RingTheory.Syntomic.CompleteIntersection.MiracleFlatness
import PaperLib.RingTheory.Syntomic.CompleteIntersection.Quotient
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Extension.Cotangent.Rank

/-!
# Sharp Non-Complete-Intersection and Separation Witnesses

This module constructs explicit `[Nontrivial]` separation witnesses for relative global complete
intersections and locally standard syntomic algebras:

1. **Artinian Cohen–Macaulay non-complete-intersection witness over `ℚ`**
   (`Algebra.mvPolynomial_fin_two_quad_properties`,
   `Algebra.not_isRelativeCompleteIntersection_mvPolynomial_fin_two_quad`,
   `Algebra.not_locally_isStandardSyntomic_mvPolynomial_fin_two_quad`): the algebra
   `ℚ[X₀, X₁] ⧸ (X₀², X₀ X₁, X₁²)` is flat, finitely presented, nontrivial, local, Artinian, and
   Cohen–Macaulay of Krull dimension `0`, yet is neither a relative global complete intersection
   nor locally standard syntomic of any relative dimension `n : ℕ`.
2. **`[Nontrivial]` positive and negative witnesses over `ℤ`**
   (`Algebra.isRelativeCompleteIntersection_dualNumber_int_and_not_isReduced`,
   `Algebra.not_isRelativeCompleteIntersection_int_quotient_two`): `DualNumber ℤ` is nontrivial,
   a relative global complete intersection of relative dimension `0`, and non-reduced; `ℤ ⧸ (2)`
   is nontrivial and fails to be a relative global complete intersection of any dimension.

## Main declarations

- `Algebra.mvPolynomial_fin_two_quad_properties`
- `Algebra.not_isRelativeCompleteIntersection_mvPolynomial_fin_two_quad`
- `Algebra.not_locally_isStandardSyntomic_mvPolynomial_fin_two_quad`
- `Algebra.isRelativeCompleteIntersection_dualNumber_int_and_not_isReduced`
- `Algebra.not_isRelativeCompleteIntersection_int_quotient_two`
-/

public section

open TensorProduct IsLocalRing

namespace Algebra

private noncomputable abbrev quadIdealRat : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

private abbrev QuadAlgRat : Type :=
  MvPolynomial (Fin 2) ℚ ⧸ quadIdealRat

private lemma quadMonomial_eq (i j : Fin 2) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma coeff_eq_zero_of_mem_quadIdealRat {g : MvPolynomial (Fin 2) ℚ}
    (hg : g ∈ quadIdealRat) {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 < 2) :
    g.coeff d = 0 := by
  let J : Ideal (MvPolynomial (Fin 2) ℚ) :=
    { carrier := { f | ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 2 → f.coeff m = 0 }
      add_mem' {a b} ha hb m hm := by simp [ha m hm, hb m hm]
      zero_mem' m _ := by simp
      smul_mem' p {f} hf m hm := by
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        have h0 : x.1 0 + x.2 0 = m 0 := DFunLike.congr_fun hsum 0
        have h1 : x.1 1 + x.2 1 = m 1 := DFunLike.congr_fun hsum 1
        rw [hf x.2 (by omega), mul_zero] }
  have hle : quadIdealRat ≤ J := by
    rw [Ideal.span_le]
    rintro f (rfl | rfl | rfl) m hm
    · rw [sq, quadMonomial_eq, MvPolynomial.coeff_monomial]
      split_ifs with heq <;> [(subst heq; simp at hm); rfl]
    · rw [quadMonomial_eq, MvPolynomial.coeff_monomial]
      split_ifs with heq <;> [(subst heq; simp at hm); rfl]
    · rw [sq, quadMonomial_eq, MvPolynomial.coeff_monomial]
      split_ifs with heq <;> [(subst heq; simp at hm); rfl]
  exact hle hg d hd

private noncomputable def augQuadAlgRat : QuadAlgRat →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ quadIdealRat (MvPolynomial.aeval 0) fun a ha ↦ by
    have hle : quadIdealRat ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom := by
      rw [Ideal.span_le]; rintro f (rfl | rfl | rfl) <;> simp
    exact hle ha

private lemma mk_sub_augQuadAlgRat_sq_eq_zero (x : QuadAlgRat) :
    (x - algebraMap ℚ QuadAlgRat (augQuadAlgRat x)) ^ 2 = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hlin : p - MvPolynomial.C (MvPolynomial.aeval (0 : Fin 2 → ℚ) p) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
    induction p using MvPolynomial.induction_on with
    | C q => simp
    | add f g ihf ihg =>
      have hrew : f + g - MvPolynomial.C (MvPolynomial.aeval (0 : Fin 2 → ℚ) (f + g)) =
          (f - MvPolynomial.C (MvPolynomial.aeval 0 f)) +
            (g - MvPolynomial.C (MvPolynomial.aeval 0 g)) := by rw [map_add, map_add]; ring
      exact hrew ▸ Ideal.add_mem _ ihf ihg
    | mul_X f i _ =>
      simp only [map_mul, MvPolynomial.aeval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f (Ideal.subset_span (by fin_cases i <;> simp))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hlin
  have hmk : Ideal.Quotient.mk quadIdealRat p -
        algebraMap ℚ QuadAlgRat (augQuadAlgRat (Ideal.Quotient.mk quadIdealRat p)) =
      Ideal.Quotient.mk quadIdealRat (p - MvPolynomial.C (MvPolynomial.aeval 0 p)) := by
    rw [map_sub]; rfl
  rw [hmk, ← hab, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have hexpand : (a * MvPolynomial.X 0 + b * MvPolynomial.X 1) ^ 2 =
      a ^ 2 * MvPolynomial.X 0 ^ 2 + (2 * a * b) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        b ^ 2 * MvPolynomial.X 1 ^ 2 := by ring
  rw [hexpand]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private lemma quadAlgRat_module_finite : Module.Finite ℚ QuadAlgRat := by
  let v : Fin 3 → QuadAlgRat :=
    ![1, Ideal.Quotient.mk quadIdealRat (MvPolynomial.X 0),
      Ideal.Quotient.mk quadIdealRat (MvPolynomial.X 1)]
  let φ : (Fin 3 → ℚ) →ₗ[ℚ] QuadAlgRat :=
    { toFun c := c 0 • v 0 + c 1 • v 1 + c 2 • v 2
      map_add' c d := by simp only [Pi.add_apply, add_smul]; abel
      map_smul' q c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
        smul_add] }
  refine Module.Finite.of_surjective φ fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk quadIdealRat p ∈ LinearMap.range φ
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨![q, 0, 0], ?_⟩
    have h0 : (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 0 = q := rfl
    have h1 : (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 1 = 0 := rfl
    have h2 : (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 2 = 0 := rfl
    change (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 0 • v 0 +
        (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 1 • v 1 +
        (![q, (0 : ℚ), 0] : Fin 3 → ℚ) 2 • v 2 = _
    rw [h0, h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    change q • (1 : QuadAlgRat) = _
    rw [← Algebra.algebraMap_eq_smul_one]; rfl
  | add f g ihf ihg => rw [map_add]; exact Submodule.add_mem _ ihf ihg
  | mul_X f i ihf =>
    obtain ⟨c, hc⟩ := ihf
    rw [map_mul, ← hc]
    have hmul (j k : Fin 2) :
        Ideal.Quotient.mk quadIdealRat (MvPolynomial.X j) *
          Ideal.Quotient.mk quadIdealRat (MvPolynomial.X k) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      fin_cases j <;> fin_cases k
      · rw [← sq]; exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · rw [mul_comm]; exact Ideal.subset_span (by simp)
      · rw [← sq]; exact Ideal.subset_span (by simp)
    fin_cases i
    · exact ⟨![0, c 0, 0], by simp [φ, v, add_mul, hmul]⟩
    · exact ⟨![0, 0, c 0], by simp [φ, v, add_mul, hmul]⟩

/-- The non-complete-intersection Artinian algebra
`A = MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}` is flat and finitely
presented over `ℚ`, nontrivial, local, Artinian, Cohen–Macaulay, and of Krull dimension `0`. -/
theorem mvPolynomial_fin_two_quad_properties :
    let A := MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
    Module.Flat ℚ A ∧ FinitePresentation ℚ A ∧ IsLocalRing A ∧ IsArtinianRing A ∧
      TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 0 ∧ Nontrivial A := by
  let A := QuadAlgRat
  have hnt : Nontrivial A := augQuadAlgRat.toRingHom.domain_nontrivial
  have hfin : Module.Finite ℚ A := quadAlgRat_module_finite
  have hart : IsArtinianRing A := isArtinian_of_tower ℚ inferInstance
  have hfp : FinitePresentation ℚ A :=
    FinitePresentation.quotient
      ⟨{MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}, by simp⟩
  have hnoeth : IsNoetherianRing A := FiniteType.isNoetherianRing ℚ A
  have hnil_iff : ∀ x : A, IsNilpotent x ↔ ¬ IsUnit x := fun x ↦ by
    by_cases hx : augQuadAlgRat x = 0
    · have hnil : IsNilpotent x := ⟨2, by simpa [hx] using mk_sub_augQuadAlgRat_sq_eq_zero x⟩
      exact ⟨fun _ hu ↦ not_isUnit_zero (hx ▸ hu.map augQuadAlgRat), fun _ ↦ hnil⟩
    · let q := augQuadAlgRat x
      let y := x - algebraMap ℚ A q
      have hy2 : y ^ 2 = 0 := mk_sub_augQuadAlgRat_sq_eq_zero x
      have hu_x : IsUnit x := by
        refine IsUnit.of_mul_eq_one (algebraMap ℚ A q⁻¹ - algebraMap ℚ A (q⁻¹ ^ 2) * y) ?_
        have hq_inv : algebraMap ℚ A q * algebraMap ℚ A q⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hx, map_one]
        have hq_inv2 : algebraMap ℚ A q * algebraMap ℚ A (q⁻¹ ^ 2) = algebraMap ℚ A q⁻¹ := by
          rw [← map_mul, sq, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
        have hx_eq : x = algebraMap ℚ A q + y := (add_sub_cancel _ _).symm
        calc x * (algebraMap ℚ A q⁻¹ - algebraMap ℚ A (q⁻¹ ^ 2) * y)
            = algebraMap ℚ A q * algebraMap ℚ A q⁻¹ +
                (algebraMap ℚ A q⁻¹ - algebraMap ℚ A q * algebraMap ℚ A (q⁻¹ ^ 2)) * y -
                algebraMap ℚ A (q⁻¹ ^ 2) * y ^ 2 := by rw [hx_eq]; ring
          _ = 1 := by rw [hq_inv, hq_inv2, sub_self, zero_mul, add_zero, hy2, mul_zero, sub_zero]
      refine ⟨fun ⟨k, hk⟩ _ ↦ pow_ne_zero k hx ?_, fun hnu ↦ absurd hu_x hnu⟩
      simpa [q, ← map_pow] using congrArg augQuadAlgRat hk
  obtain ⟨hkd0, hloc⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae A).out 3 1 rfl rfl).mp hnil_iff
  have hcm : TauCeti.Ring.IsCohenMacaulay A := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have hdim0 : ringKrullDim A = 0 := ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hkd0
  exact ⟨inferInstance, hfp, hloc, hart, hcm, hdim0, hnt⟩

/-- Over `ℚ`, the Artinian Cohen–Macaulay algebra
`MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}` is not a relative global
complete intersection of any relative dimension `n : ℕ`. -/
theorem not_isRelativeCompleteIntersection_mvPolynomial_fin_two_quad (n : ℕ) :
    ¬ IsRelativeCompleteIntersection n ℚ
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
          MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  intro hci
  obtain ⟨_, _, _, _, _, hdim0, hnt⟩ := mvPolynomial_fin_two_quad_properties
  have hnt_q : Nontrivial (ℚ ⊗[ℚ] QuadAlgRat) :=
    (Algebra.TensorProduct.lid ℚ QuadAlgRat).toEquiv.nontrivial
  have hn0 : n = 0 := by
    have hdim_n := hci.ringKrullDim_tensorProduct_of_field ℚ
    rw [ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.lid ℚ QuadAlgRat).toRingEquiv,
      hdim0] at hdim_n
    exact Nat.cast_eq_zero.mp (WithBot.coe_inj.mp hdim_n.symm)
  subst hn0
  obtain ⟨ι, σ, _, _, P', hcard⟩ := hci.exists_presentation
  rw [zero_add] at hcard
  let G : Generators ℚ QuadAlgRat (Fin 2) := Generators.naive
  have hG_ker : G.ker = quadIdealRat := Generators.ker_naive _ _
  let : Algebra QuadAlgRat ℚ := augQuadAlgRat.toRingHom.toAlgebra
  let : Algebra G.Ring ℚ := (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom.toAlgebra
  have halg_G : algebraMap G.Ring ℚ = (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom := rfl
  have : @IsScalarTower G.Ring QuadAlgRat ℚ G.algebra.toSMul _ _ :=
    @IsScalarTower.of_algebraMap_eq G.Ring QuadAlgRat ℚ _ _ _ G.algebra _ _ fun p ↦ by
      have h := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp quadIdealRat
        (MvPolynomial.aeval (0 : Fin 2 → ℚ)) (fun a ha ↦ by
          have hle : quadIdealRat ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom := by
            rw [Ideal.span_le]; rintro f (rfl | rfl | rfl) <;> simp
          exact hle ha)) p
      exact h.symm
  have hbound := G.finrank_tensor_cotangent_add_card_le ℚ P'
  rw [G.finrank_tensor_cotangent ℚ, hcard, Nat.card_fin] at hbound
  have hfinrank_le : Module.finrank ℚ (ℚ ⊗[G.Ring] G.ker) ≤ 2 := by omega
  let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 0 1
  let m1 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m2 : Fin 2 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 1 1
  have haeval0 : (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom = MvPolynomial.constantCoeff := by
    ext <;> simp
  have hcoeff_smul (p : G.Ring) (y : G.ker) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2) :
      (p * y.1).coeff m = algebraMap G.Ring ℚ p * y.1.coeff m := by
    rw [halg_G, haeval0, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_mul,
      Finset.sum_eq_single (0, m)]
    · intro x hx hne
      have hsum := Finset.mem_antidiagonal.mp hx
      have h0 : x.1 0 + x.2 0 = m 0 := DFunLike.congr_fun hsum 0
      have h1 : x.1 1 + x.2 1 = m 1 := DFunLike.congr_fun hsum 1
      have hx1_pos : 0 < x.1 0 + x.1 1 := by
        by_contra hzero; apply hne; refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp <;> omega
        · ext i; fin_cases i <;> dsimp at h0 h1 ⊢ <;> omega
      have hy_mem : y.1 ∈ quadIdealRat := (SetLike.ext_iff.mp hG_ker y.1).mp y.2
      have hy2 : y.1.coeff x.2 = 0 :=
        coeff_eq_zero_of_mem_quadIdealRat hy_mem (by omega)
      rw [hy2, mul_zero]
    · intro hnot; exact absurd (by simp) hnot
  let V := Fin 3 → ℚ
  let : Module G.Ring V := Module.compHom V (algebraMap G.Ring ℚ)
  have : IsScalarTower G.Ring ℚ V := .of_algebraMap_smul fun _ _ ↦ rfl
  let L_ker : G.ker →ₗ[G.Ring] V :=
    { toFun y := ![y.1.coeff m0, y.1.coeff m1, y.1.coeff m2]
      map_add' a b := by
        ext i; rw [Pi.add_apply]
        fin_cases i <;> simp
      map_smul' p y := by
        ext i; rw [RingHom.id_apply]
        fin_cases i
        · exact hcoeff_smul p y m0 (by simp [m0])
        · exact hcoeff_smul p y m1 (by simp [m1])
        · exact hcoeff_smul p y m2 (by simp [m2]) }
  let L_Q : ℚ ⊗[G.Ring] G.ker →ₗ[ℚ] V := L_ker.liftBaseChange ℚ
  have hL_surj : Function.Surjective L_Q := fun w ↦ by
    let g_w : G.Ring :=
      MvPolynomial.C (w 0) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (w 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (w 2) * MvPolynomial.X 1 ^ 2
    have hgw_mem : g_w ∈ G.ker := by
      rw [hG_ker]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    refine ⟨(1 : ℚ) ⊗ₜ[G.Ring] ⟨g_w, hgw_mem⟩, ?_⟩
    have hm10 : m1 ≠ m0 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [m0, m1] at this
    have hm20 : m2 ≠ m0 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [m0, m2] at this
    have hm21 : m2 ≠ m1 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [m1, m2] at this
    have hg_eq : g_w =
        MvPolynomial.monomial m0 (w 0) + MvPolynomial.monomial m1 (w 1) +
          MvPolynomial.monomial m2 (w 2) := by
      dsimp only [g_w]
      rw [sq, quadMonomial_eq 0 0, quadMonomial_eq 0 1, sq, quadMonomial_eq 1 1,
        MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        mul_one, mul_one, mul_one]
    ext i
    simp only [L_Q, LinearMap.liftBaseChange_tmul, one_smul]
    fin_cases i
    · change g_w.coeff m0 = w 0
      rw [hg_eq]; simp [hm10, hm20]
    · change g_w.coeff m1 = w 1
      rw [hg_eq]; simp [hm10.symm, hm21]
    · change g_w.coeff m2 = w 2
      rw [hg_eq]; simp [hm20.symm, hm21.symm]
  have hle_three : 3 ≤ Module.finrank ℚ (ℚ ⊗[G.Ring] G.ker) := by
    have hrange := LinearMap.finrank_range_le L_Q
    rwa [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hrange
  omega

/-- Over `ℚ`, the local Artinian Cohen–Macaulay algebra
`MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}` is not locally standard syntomic
of any relative dimension `n : ℕ`. -/
theorem not_locally_isStandardSyntomic_mvPolynomial_fin_two_quad (n : ℕ) :
    ¬ RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n)
      (algebraMap ℚ
        (MvPolynomial (Fin 2) ℚ ⧸
          Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
            MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)))) := by
  intro hloc_syn
  obtain ⟨_, _, hlocal, _, _, _, _⟩ := mvPolynomial_fin_two_quad_properties
  obtain ⟨s, hs, hst⟩ := hloc_syn
  have hex_unit : ∃ t ∈ s, IsUnit t := by
    by_contra hno
    push Not at hno
    have hle : Ideal.span s ≤ maximalIdeal QuadAlgRat :=
      Ideal.span_le.mpr fun t hts ↦ by
        by_contra ht; exact hno t hts (notMem_maximalIdeal.mp ht)
    rw [hs] at hle
    exact (maximalIdeal.isMaximal QuadAlgRat).ne_top (top_le_iff.mp hle)
  obtain ⟨t, hts, ht_unit⟩ := hex_unit
  have ht_syn :
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n ℚ (Localization.Away t) := by
    rw [← TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap,
      IsScalarTower.algebraMap_eq ℚ QuadAlgRat (Localization.Away t)]
    exact hst t hts
  let e_unit : QuadAlgRat ≃ₐ[QuadAlgRat] Localization.Away t :=
    IsLocalization.atUnits QuadAlgRat (Submonoid.powers t) (by
      rintro _ ⟨k, rfl⟩; exact IsUnit.pow k ht_unit)
  exact not_isRelativeCompleteIntersection_mvPolynomial_fin_two_quad n
    ((isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension n ℚ
      QuadAlgRat).mpr (ht_syn.of_algEquiv (e_unit.restrictScalars ℚ).symm))

/-- `[Nontrivial]` positive separation witness over `ℤ`: `DualNumber ℤ` is nontrivial, is a
relative global complete intersection of relative dimension `0` over `ℤ`, and is not reduced. -/
theorem isRelativeCompleteIntersection_dualNumber_int_and_not_isReduced :
    Nontrivial (DualNumber ℤ) ∧ IsRelativeCompleteIntersection 0 ℤ (DualNumber ℤ) ∧
      ¬ IsReduced (DualNumber ℤ) := by
  refine ⟨inferInstance, inferInstance, fun hred ↦ ?_⟩
  have hzero : (DualNumber.eps : DualNumber ℤ) = 0 :=
    IsNilpotent.eq_zero ⟨2, DualNumber.eps_pow_two⟩
  have hsnd := congrArg TrivSqZeroExt.snd hzero
  simp at hsnd

/-- `[Nontrivial]` negative separation witness over `ℤ`: `ℤ ⧸ Ideal.span {(2 : ℤ)}` is nontrivial
and is not a relative global complete intersection over `ℤ` for any relative dimension `n : ℕ`. -/
theorem not_isRelativeCompleteIntersection_int_quotient_two :
    Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      ∀ n : ℕ, ¬ IsRelativeCompleteIntersection n ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  have h1_notMem : (1 : ℤ) ∉ Ideal.span {(2 : ℤ)} := by rw [Ideal.mem_span_singleton]; omega
  have hnt : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ h1_notMem (htop ▸ Submodule.mem_top)
  refine ⟨hnt, fun n hci ↦ ?_⟩
  have hsyn := (isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension n ℤ
    (ℤ ⧸ Ideal.span {(2 : ℤ)})).mp hci
  have : Module.Flat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := hsyn.flat
  have : Module.IsTorsionFree ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := inferInstance
  have hreg : IsSMulRegular (ℤ ⧸ Ideal.span {(2 : ℤ)}) (2 : ℤ) :=
    IsSMulRegular.of_ne_zero (by decide)
  have hsmul : (2 : ℤ) • (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = (2 : ℤ) • 0 := by
    rw [smul_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self 2
  exact one_ne_zero (hreg hsmul)

end Algebra
