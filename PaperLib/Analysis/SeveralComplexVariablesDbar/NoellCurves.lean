module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Absence of Harmonic Holomorphic Curves for Noell Bumping

Proves `Complex.no_harmonic_holomorphic_curve`: if a smooth positively `2 * k`-homogeneous
function `P : ℂ^n → ℝ` (`k ≥ 1`) has no harmonic complex lines through `0`, then `P ∘ f`
cannot agree with the real part of a holomorphic function along any nonconstant holomorphic curve
germ `f : ball 0 r → ℂ^n`.

The proof proceeds in four (under standard Lean axioms) steps:
1. **Segre polarization** (`NoellAlgebra`): `P` agrees with `Re w₀` (`deg w₀ ≤ 2 * k`) on the
   Zariski closure `zeroLocus ℂ I` of `f (ball 0 (r / 4))`.
2. **Linear-shear homogeneous Noether normalization**: an invertible `ℂ`-linear change of
   variables puts `I` into triangular monic form of preserved total degrees over `s ≤ n` free
   coordinates, with the quotient integral and faithful over the free polynomial subring.
3. **Nullstellensatz + Going-Up asymptotic cone**: `s = 0` forces `zeroLocus ℂ I` finite and `f`
   constant; for `s ≥ 1`, lifting rays `R * c` (`‖c‖ = 1`) and dividing by `R` yields a finite
   asymptotic cone `S_∞` independent of `c`, with `P (c • A u) = Re (c ^ (2 * k) * α_u)`.
4. **Trigonometric-polynomial pigeonhole**: applying pigeonhole across `4 * k * |S_∞| + 1` angles
   produces a nonzero vector `v = A u` with `P (ζ • v) = Re (ζ ^ (2 * k) * α_u)` for all `ζ`,
   contradicting `hno_harm v`.
-/

@[expose] public section

open Filter Metric MvPolynomial Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex

/-! ### Linear-Shear Homogeneous Noether Normalization -/

section HomogeneousNoether

private def tailEmbed (n s : ℕ) (hs : s ≤ n) : Fin s → Fin n :=
  fun j ↦ ⟨n - s + j.1, by omega⟩

private def shiftEmbed (n r : ℕ) (hr : r < n) : Fin ((n - 1 - r) + 1) → Fin n :=
  fun j ↦ ⟨r + j.1, by omega⟩

private noncomputable def liftTailEquiv {m : ℕ}
    (A' : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun y := Fin.cons (y 0) (A' (y ∘ Fin.succ))
  map_add' x y := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ j => exact congrFun (A'.map_add (x ∘ Fin.succ) (y ∘ Fin.succ)) j
  map_smul' c x := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ j => exact congrFun (A'.map_smul c (x ∘ Fin.succ)) j
  invFun y := Fin.cons (y 0) (A'.symm (y ∘ Fin.succ))
  left_inv y := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have h : (Fin.cons (y 0) (A' (y ∘ Fin.succ))) ∘ Fin.succ = A' (y ∘ Fin.succ) := by
        ext k; simp
      simp [h]
  right_inv y := by
    ext i; cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have h : (Fin.cons (y 0) (A'.symm (y ∘ Fin.succ))) ∘ Fin.succ =
          A'.symm (y ∘ Fin.succ) := by
        ext k; simp
      simp [h]

private lemma linearPullback_trans {n : ℕ}
    (B A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ) :
    linearPullback (B.trans A) p = linearPullback B (linearPullback A p) :=
  MvPolynomial.funext fun y ↦ by simp [eval_linearPullback]

private lemma linearPullback_liftTail_rename {m : ℕ}
    (A' : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) (p : MvPolynomial (Fin m) ℂ) :
    linearPullback (liftTailEquiv A') (MvPolynomial.rename Fin.succ p) =
      MvPolynomial.rename Fin.succ (linearPullback A' p) :=
  MvPolynomial.funext fun y ↦ by
    have hcomp : (liftTailEquiv A' y) ∘ Fin.succ = A' (y ∘ Fin.succ) := by
      ext k; simp [liftTailEquiv]
    simp [eval_linearPullback, MvPolynomial.eval_rename, hcomp]

private lemma finSuccEquiv_rename_succ {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  have hcomp :
      (MvPolynomial.finSuccEquiv ℂ m).toAlgHom.toRingHom.comp
        (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom =
      (Polynomial.C : MvPolynomial (Fin m) ℂ →+* Polynomial (MvPolynomial (Fin m) ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]
  exact congrArg (fun φ ↦ φ p) hcomp

private lemma finSuccEquiv_linearPullback_liftTail {m : ℕ}
    (A' : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) (q : MvPolynomial (Fin (m + 1)) ℂ) :
    MvPolynomial.finSuccEquiv ℂ m (linearPullback (liftTailEquiv A') q) =
      Polynomial.map (linearPullback A').toRingHom (MvPolynomial.finSuccEquiv ℂ m q) := by
  have hX0 : linearPullback (liftTailEquiv A') (MvPolynomial.X 0) = MvPolynomial.X 0 :=
    MvPolynomial.funext fun y ↦ by simp [eval_linearPullback, liftTailEquiv]
  have hcomp :
      (MvPolynomial.finSuccEquiv ℂ m).toAlgHom.toRingHom.comp
        (linearPullback (liftTailEquiv A')).toAlgHom.toRingHom =
      (Polynomial.mapRingHom (linearPullback A').toRingHom).comp
        (MvPolynomial.finSuccEquiv ℂ m).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hC : linearPullback (liftTailEquiv A') (MvPolynomial.C c) = MvPolynomial.C c :=
        MvPolynomial.funext fun y ↦ by simp [eval_linearPullback]
      have hC' : linearPullback A' (MvPolynomial.C c) = MvPolynomial.C c :=
        MvPolynomial.funext fun y ↦ by simp [eval_linearPullback]
      simp [hC, hC', MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    · intro i
      cases i using Fin.cases with
      | zero => simp [hX0, MvPolynomial.finSuccEquiv_X_zero]
      | succ j =>
        have hXj : MvPolynomial.X j.succ =
            MvPolynomial.rename (R := ℂ) Fin.succ (MvPolynomial.X j) := by simp
        change MvPolynomial.finSuccEquiv ℂ m
            (linearPullback (liftTailEquiv A') (MvPolynomial.X j.succ)) =
          Polynomial.map (linearPullback A').toRingHom
            (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.X j.succ))
        rw [hXj, linearPullback_liftTail_rename, finSuccEquiv_rename_succ, finSuccEquiv_rename_succ,
          Polynomial.map_C]
        rfl
  exact congrArg (fun φ ↦ φ q) hcomp

private lemma isIntegral_quotient_rename_succ_of_monic {m : ℕ}
    {J : Ideal (MvPolynomial (Fin (m + 1)) ℂ)} {q : MvPolynomial (Fin (m + 1)) ℂ}
    (hq_mem : q ∈ J) (hq_monic : (MvPolynomial.finSuccEquiv ℂ m q).Monic) :
    ((Ideal.Quotient.mk J).comp
      (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom).IsIntegral := by
  let e := MvPolynomial.finSuccEquiv ℂ m
  let I_poly : Ideal (Polynomial (MvPolynomial (Fin m) ℂ)) := J.map e.toRingHom
  have h1_int : ((Ideal.Quotient.mk I_poly).comp Polynomial.C).IsIntegral := by
    have hq_poly : e q ∈ I_poly := Ideal.mem_map_of_mem e.toRingHom hq_mem
    exact hq_monic.quotient_isIntegral hq_poly
  have hmap_eq : I_poly.map e.symm.toRingHom = J := by
    rw [Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      e.toRingEquiv.symm_toRingHom_comp_toRingHom
    rw [hcomp, Ideal.map_id]
  let eqv := Ideal.quotientEquiv I_poly J e.symm.toRingEquiv hmap_eq.symm
  have heqv_int : eqv.toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ eqv.surjective
  have hcomp_eq : eqv.toRingHom.comp ((Ideal.Quotient.mk I_poly).comp Polynomial.C) =
      (Ideal.Quotient.mk J).comp (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom := by
    apply RingHom.ext
    intro p
    change Ideal.Quotient.mk J (e.symm (Polynomial.C p)) =
      Ideal.Quotient.mk J (MvPolynomial.rename Fin.succ p)
    rw [← finSuccEquiv_rename_succ p, e.symm_apply_apply]
  rw [← hcomp_eq]
  exact h1_int.trans _ _ heqv_int

/-- Linear-shear homogeneous Noether normalization: for any proper ideal `I` in
`ℂ[X_0,…,X_{n-1}]`, there exist `s ≤ n` and an invertible linear map `A` such that
`J = I.map (linearPullback A)` satisfies:
- the free coordinates `tailEmbed n s hs` map injectively and integrally into `ℂ[X] ⧸ J`;
- every dependent coordinate `r < n - s` satisfies a polynomial `p_r` in variables `r,…,n-1`
  in `J`, monic of degree `D_r ≥ 1` in its leading variable with `totalDegree ≤ D_r`. -/
private lemma linear_noether_normalization (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hI : I ≠ ⊤) :
    ∃ (s : ℕ) (hs : s ≤ n) (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)),
      let J := I.map (linearPullback A).toRingHom
      let g := (Ideal.Quotient.mk J).comp
        (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom
      Function.Injective g ∧ g.IsIntegral ∧
        ∀ r : Fin (n - s),
          ∃ (D : ℕ) (p : MvPolynomial (Fin ((n - 1 - r.1) + 1)) ℂ),
            1 ≤ D ∧
              MvPolynomial.rename (shiftEmbed n r.1 (by omega)) p ∈ J ∧
              p.totalDegree ≤ D ∧
              (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) p).Monic ∧
              (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) p).natDegree = D := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, LinearEquiv.refl ℂ _, ?_, ?_, fun r ↦ Fin.elim0 r⟩
    · intro a b hab
      have hJ :
          I.map (linearPullback (LinearEquiv.refl ℂ (Fin 0 → ℂ))).toRingHom ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin 0) ℂ) ∈ I := by
          have hmem : (1 : MvPolynomial (Fin 0) ℂ) ∈
              I.map (linearPullback (LinearEquiv.refl ℂ _)).toRingHom :=
            htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective
            (linearPullback (LinearEquiv.refl ℂ (Fin 0 → ℂ))).toRingHom
            (linearPullback _).surjective] at hmem
          rcases hmem with ⟨u, huI, hu1⟩
          have : u = 1 := (linearPullback _).injective (hu1.trans (map_one _).symm)
          exact this ▸ huI
        exact hI ((Ideal.eq_top_iff_one I).mpr h1)
      have hren_id : MvPolynomial.rename (R := ℂ) (tailEmbed 0 0 le_rfl) = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext; intro i; exact Fin.elim0 i
      simp only [RingHom.comp_apply, hren_id] at hab
      rw [Ideal.Quotient.eq] at hab
      by_contra hne
      have heq := MvPolynomial.eq_C_of_isEmpty (a - b)
      have hc_ne : (a - b).coeff 0 ≠ 0 := by
        intro h0; rw [h0, map_zero] at heq; exact hne (sub_eq_zero.mp heq)
      have h1 : MvPolynomial.C ((a - b).coeff 0)⁻¹ * (a - b) = 1 := by
        calc MvPolynomial.C ((a - b).coeff 0)⁻¹ * (a - b)
            = MvPolynomial.C ((a - b).coeff 0)⁻¹ * MvPolynomial.C ((a - b).coeff 0) := by
              rw [← heq]
          _ = MvPolynomial.C (((a - b).coeff 0)⁻¹ * (a - b).coeff 0) := (map_mul _ _ _).symm
          _ = 1 := by rw [inv_mul_cancel₀ hc_ne, map_one]
      exact hJ ((Ideal.eq_top_iff_one _).mpr (h1 ▸ Ideal.mul_mem_left _ _ hab))
    · have hren_id : MvPolynomial.rename (R := ℂ) (tailEmbed 0 0 le_rfl) = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext; intro i; exact Fin.elim0 i
      simp only [hren_id]
      exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
  | succ m ih =>
    by_cases hI0 : I = ⊥
    · refine ⟨m + 1, le_rfl, LinearEquiv.refl ℂ _, ?_, ?_, fun r ↦ absurd r.2 (by omega)⟩
      · have hren_id : MvPolynomial.rename (R := ℂ) (tailEmbed (m + 1) (m + 1) le_rfl) =
            AlgHom.id ℂ _ := by
          apply MvPolynomial.algHom_ext; intro i
          simp [tailEmbed]
        have hJ0 : I.map (linearPullback (LinearEquiv.refl ℂ _)).toRingHom = ⊥ := by
          rw [hI0, Ideal.map_bot]
        intro a b hab
        simp only [RingHom.comp_apply, hren_id, hJ0, Ideal.Quotient.eq, Ideal.mem_bot] at hab
        exact sub_eq_zero.mp hab
      · have hren_id : MvPolynomial.rename (R := ℂ) (tailEmbed (m + 1) (m + 1) le_rfl) =
            AlgHom.id ℂ _ := by
          apply MvPolynomial.algHom_ext; intro i; simp [tailEmbed]
        simp only [hren_id]
        exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
    · obtain ⟨f, hfI, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      have hf_deg : 1 ≤ f.totalDegree := by
        by_contra hlt
        have h0 : f.totalDegree = 0 := by omega
        have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
        have hc_ne : f.coeff 0 ≠ 0 := by
          intro hc0; rw [hc0, map_zero] at hfC; exact hf_ne hfC
        have h1 : MvPolynomial.C (f.coeff 0)⁻¹ * f = 1 := by
          calc MvPolynomial.C (f.coeff 0)⁻¹ * f
              = MvPolynomial.C (f.coeff 0)⁻¹ * MvPolynomial.C (f.coeff 0) := by rw [← hfC]
            _ = MvPolynomial.C ((f.coeff 0)⁻¹ * f.coeff 0) := (map_mul _ _ _).symm
            _ = 1 := by rw [inv_mul_cancel₀ hc_ne, map_one]
        exact hI ((Ideal.eq_top_iff_one I).mpr (h1 ▸ Ideal.mul_mem_left I _ hfI))
      obtain ⟨A₁, c, hc_ne, hq0_deg, hq0_monic, hq0_nat⟩ := linear_shear_monic hf_deg
      set q₀ : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.C c * linearPullback A₁ f
      set I₁ : Ideal (MvPolynomial (Fin (m + 1)) ℂ) := I.map (linearPullback A₁).toRingHom
      have hI₁_top : I₁ ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin (m + 1)) ℂ) ∈ I₁ := htop ▸ Submodule.mem_top
        rw [Ideal.mem_map_iff_of_surjective (linearPullback A₁).toRingHom
          (linearPullback A₁).surjective] at h1
        rcases h1 with ⟨u, huI, hu1⟩
        have : u = 1 := (linearPullback A₁).injective (hu1.trans (map_one _).symm)
        exact hI ((Ideal.eq_top_iff_one I).mpr (this ▸ huI))
      have hq0_mem : q₀ ∈ I₁ := Ideal.mul_mem_left I₁ _ (Ideal.mem_map_of_mem _ hfI)
      set I' : Ideal (MvPolynomial (Fin m) ℂ) :=
        I₁.comap (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom
      have hI'_top : I' ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin m) ℂ) ∈ I' := htop ▸ Submodule.mem_top
        have h1' : (1 : MvPolynomial (Fin (m + 1)) ℂ) ∈ I₁ := by simpa [I'] using h1
        exact hI₁_top ((Ideal.eq_top_iff_one I₁).mpr h1')
      obtain ⟨s, hs, A', hg'_inj, hg'_int, htri'⟩ := ih I' hI'_top
      let A₂ := liftTailEquiv A'
      let A := A₂.trans A₁
      set J : Ideal (MvPolynomial (Fin (m + 1)) ℂ) := I.map (linearPullback A).toRingHom
      set J' : Ideal (MvPolynomial (Fin m) ℂ) := I'.map (linearPullback A').toRingHom
      have hJ_eq : J = I₁.map (linearPullback A₂).toRingHom := by
        change I.map (linearPullback (A₂.trans A₁)).toRingHom = _
        rw [Ideal.map_map]
        congr 1
        apply RingHom.ext
        intro p
        exact linearPullback_trans A₂ A₁ p
      have hJ'_eq : J.comap (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom = J' := by
        ext p
        rw [Ideal.mem_comap, hJ_eq,
          Ideal.mem_map_iff_of_surjective (linearPullback A₂).toRingHom
            (linearPullback A₂).surjective,
          Ideal.mem_map_iff_of_surjective (linearPullback A').toRingHom
            (linearPullback A').surjective]
        constructor
        · rintro ⟨u, huI₁, hu_eq⟩
          refine ⟨(linearPullback A').symm p, ?_, (linearPullback A').apply_symm_apply p⟩
          have hren_eq :
              linearPullback A₂ (MvPolynomial.rename Fin.succ ((linearPullback A').symm p)) =
                MvPolynomial.rename Fin.succ p := by
            rw [linearPullback_liftTail_rename, (linearPullback A').apply_symm_apply]
          have hu_is : u = MvPolynomial.rename Fin.succ ((linearPullback A').symm p) :=
            (linearPullback A₂).injective (hu_eq.trans hren_eq.symm)
          simpa [I', hu_is] using huI₁
        · rintro ⟨v, hvI', rfl⟩
          exact ⟨MvPolynomial.rename Fin.succ v, hvI', linearPullback_liftTail_rename A' v⟩
      set q₀' : MvPolynomial (Fin (m + 1)) ℂ := linearPullback A₂ q₀
      have hq0'_mem : q₀' ∈ J := hJ_eq ▸ Ideal.mem_map_of_mem _ hq0_mem
      have hq0'_deg : q₀'.totalDegree ≤ f.totalDegree :=
        (totalDegree_linearPullback_le A₂ q₀).trans hq0_deg
      have hq0'_map : MvPolynomial.finSuccEquiv ℂ m q₀' =
          Polynomial.map (linearPullback A').toRingHom (MvPolynomial.finSuccEquiv ℂ m q₀) :=
        finSuccEquiv_linearPullback_liftTail A' q₀
      have hq0'_monic : (MvPolynomial.finSuccEquiv ℂ m q₀').Monic := by
        rw [hq0'_map]; exact hq0_monic.map _
      have hq0'_nat : (MvPolynomial.finSuccEquiv ℂ m q₀').natDegree = f.totalDegree := by
        rw [hq0'_map,
          Polynomial.natDegree_map_eq_of_injective (f := (linearPullback A').toRingHom)
            (linearPullback A').injective,
          hq0_nat]
      let ψ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin (m + 1)) ℂ ⧸ J :=
        (Ideal.Quotient.mk J).comp (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom
      have hψ_ker : RingHom.ker ψ = J' := by
        ext p; simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, ← hJ'_eq]
      have hψ_int : ψ.IsIntegral := isIntegral_quotient_rename_succ_of_monic hq0'_mem hq0'_monic
      let φ : MvPolynomial (Fin m) ℂ ⧸ J' →+* MvPolynomial (Fin (m + 1)) ℂ ⧸ J :=
        Ideal.Quotient.lift J' ψ (fun p hp ↦ by rw [← hψ_ker] at hp; exact hp)
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        change ψ p = 0 at hx
        have hp : p ∈ J' := hψ_ker ▸ hx
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
      have hφ_int : φ.IsIntegral := by
        intro y
        obtain ⟨P, hP_monic, hPy⟩ := hψ_int y
        refine ⟨P.map (Ideal.Quotient.mk J'), hP_monic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : φ.comp (Ideal.Quotient.mk J') = ψ := by apply RingHom.ext; intro p; rfl
        simpa [hcomp] using hPy
      have htail_eq : tailEmbed (m + 1) s (Nat.le_succ_of_le hs) =
          Fin.succ ∘ tailEmbed m s hs := by
        ext j; simp [tailEmbed]; omega
      have hcomp_g :
          (Ideal.Quotient.mk J).comp
            (MvPolynomial.rename (R := ℂ)
              (tailEmbed (m + 1) s (Nat.le_succ_of_le hs))).toRingHom =
          φ.comp ((Ideal.Quotient.mk J').comp
            (MvPolynomial.rename (R := ℂ) (tailEmbed m s hs)).toRingHom) := by
        apply RingHom.ext
        intro p
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ,
          Ideal.Quotient.lift_mk, ψ, htail_eq]
        congr 1
        exact congrArg (fun f ↦ f p) (MvPolynomial.rename_comp_rename _ _).symm
      refine ⟨s, Nat.le_succ_of_le hs, A, ?_, ?_, fun r ↦ ?_⟩
      · rw [hcomp_g]; exact hφ_inj.comp hg'_inj
      · rw [hcomp_g]; exact hg'_int.trans _ _ hφ_int
      · by_cases hr0 : r.1 = 0
        · have hdim : m + 1 - 1 - r.1 = m := by omega
          refine ⟨f.totalDegree,
            MvPolynomial.rename (finCongr (congrArg (· + 1) hdim.symm)) q₀', hf_deg,
            ?_, ?_, ?_, ?_⟩
          · have hren : MvPolynomial.rename (shiftEmbed (m + 1) r.1 (by omega))
                (MvPolynomial.rename (finCongr (congrArg (· + 1) hdim.symm)) q₀') = q₀' := by
              rw [MvPolynomial.rename_rename]
              have hid : shiftEmbed (m + 1) r.1 (by omega) ∘
                  finCongr (congrArg (· + 1) hdim.symm) = id := by
                ext j; simp [shiftEmbed, hr0]
              rw [hid, MvPolynomial.rename_id_apply]
            rw [hren]; exact hq0'_mem
          · exact (MvPolynomial.totalDegree_rename_le _ _).trans hq0'_deg
          · generalize hdim_k : m + 1 - 1 - r.1 = k at hdim ⊢
            subst hdim
            simpa using hq0'_monic
          · generalize hdim_k : m + 1 - 1 - r.1 = k at hdim ⊢
            subst hdim
            simpa using hq0'_nat
        · let r' : Fin (m - s) := ⟨r.1 - 1, by omega⟩
          obtain ⟨D', p', hD', hp'_mem, hp'_deg, hp'_monic, hp'_nat⟩ := htri' r'
          have hdim : m + 1 - 1 - r.1 = m - 1 - r'.1 := by simp [r']; omega
          refine ⟨D', MvPolynomial.rename (finCongr (congrArg (· + 1) hdim.symm)) p', hD',
            ?_, ?_, ?_, ?_⟩
          · have hmemJ : MvPolynomial.rename Fin.succ
                (MvPolynomial.rename (shiftEmbed m r'.1 (by omega)) p') ∈ J := by
              rw [← Ideal.mem_comap]
              change _ ∈ J.comap (MvPolynomial.rename (R := ℂ) Fin.succ).toRingHom
              rw [hJ'_eq]
              exact hp'_mem
            have hren_eq : MvPolynomial.rename (shiftEmbed (m + 1) r.1 (by omega))
                (MvPolynomial.rename (finCongr (congrArg (· + 1) hdim.symm)) p') =
                MvPolynomial.rename Fin.succ
                  (MvPolynomial.rename (shiftEmbed m r'.1 (by omega)) p') := by
              rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
              have hfun : shiftEmbed (m + 1) r.1 (by omega) ∘
                  finCongr (congrArg (· + 1) hdim.symm) =
                  Fin.succ ∘ shiftEmbed m r'.1 (by omega) := by
                ext j; simp [shiftEmbed, r']; omega
              rw [hfun]
            rw [hren_eq]; exact hmemJ
          · exact (MvPolynomial.totalDegree_rename_le _ _).trans hp'_deg
          · generalize hdim_k : m + 1 - 1 - r.1 = k at hdim ⊢
            subst hdim
            simpa using hp'_monic
          · generalize hdim_k : m + 1 - 1 - r.1 = k at hdim ⊢
            subst hdim
            simpa using hp'_nat

end HomogeneousNoether

/-! ### Nullstellensatz Lift, Zero-Dimensional Finiteness, and Finite Asymptotic Cone -/

section AsymptoticCone

/-- Going-Up + Hilbert's Nullstellensatz: when `tailEmbed` maps injectively and integrally into
`ℂ[X] ⧸ J`, every tuple `t : Fin s → ℂ` lifts to a point of `zeroLocus ℂ J`. -/
private lemma exists_zeroLocus_lift {n s : ℕ} (hs : s ≤ n)
    {J : Ideal (MvPolynomial (Fin n) ℂ)}
    (h_inj : Function.Injective ((Ideal.Quotient.mk J).comp
      (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom))
    (h_int : ((Ideal.Quotient.mk J).comp
      (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom).IsIntegral)
    (t : Fin s → ℂ) :
    ∃ y ∈ MvPolynomial.zeroLocus ℂ J, ∀ j : Fin s, y (tailEmbed n s hs j) = t j := by
  let g : MvPolynomial (Fin s) ℂ →+* MvPolynomial (Fin n) ℂ ⧸ J :=
    (Ideal.Quotient.mk J).comp (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom
  let mt : Ideal (MvPolynomial (Fin s) ℂ) := MvPolynomial.vanishingIdeal ℂ {t}
  have hmt_max : mt.IsMaximal := inferInstance
  have hker : RingHom.ker g ≤ mt := by
    rw [(RingHom.injective_iff_ker_eq_bot g).mp h_inj]; exact bot_le
  obtain ⟨Q', hQ'_max, hQ'_under⟩ :=
    @Ideal.exists_ideal_over_maximal_of_isIntegral (MvPolynomial (Fin s) ℂ) _
      (MvPolynomial (Fin n) ℂ ⧸ J) _ g.toAlgebra
      (@Algebra.IsIntegral.mk _ _ _ _ g.toAlgebra h_int) mt hmt_max hker
  let M : Ideal (MvPolynomial (Fin n) ℂ) := Q'.comap (Ideal.Quotient.mk J)
  have hM_max : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨y, hyM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM_max
  refine ⟨y, ?_, fun j ↦ ?_⟩
  · intro p hpJ
    have hpM : p ∈ M := by
      change Ideal.Quotient.mk J p ∈ Q'
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hpJ]
      exact Q'.zero_mem
    rw [hyM] at hpM
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff y p).mp hpM
  · have hlin_mt : MvPolynomial.X j - MvPolynomial.C (t j) ∈ mt := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have hlin_Q' : g (MvPolynomial.X j - MvPolynomial.C (t j)) ∈ Q' := by
      rw [← hQ'_under] at hlin_mt
      exact hlin_mt
    have hlin_M : MvPolynomial.X (tailEmbed n s hs j) - MvPolynomial.C (t j) ∈ M := by
      simpa [M, g] using hlin_Q'
    rw [hyM, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hlin_M
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hlin_M
    exact sub_eq_zero.mp hlin_M

/-- Generic finiteness of solutions to a triangular monic polynomial system with prescribed tail. -/
private lemma finite_of_triangular_monic {n s : ℕ} (hs : s ≤ n) (t₀ : Fin s → ℂ)
    {P_tri : ∀ r : Fin (n - s), MvPolynomial (Fin ((n - 1 - r.1) + 1)) ℂ}
    (hmonic : ∀ r : Fin (n - s), (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) (P_tri r)).Monic) :
    Set.Finite {y : Fin n → ℂ |
      (∀ j : Fin s, y (tailEmbed n s hs j) = t₀ j) ∧
      ∀ r : Fin (n - s), MvPolynomial.eval (fun j ↦ y (shiftEmbed n r.1 (by omega) j))
        (P_tri r) = 0} := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n - s) →
      Set.Finite {v : Fin (s + k) → ℂ |
        (∀ j : Fin s, v ⟨k + j.1, by omega⟩ = t₀ j) ∧
        ∀ r : Fin (n - s), (hr : n - s - k ≤ r.1) →
          MvPolynomial.eval
            (fun j : Fin ((n - 1 - r.1) + 1) ↦ v ⟨r.1 - (n - s - k) + j.1, by omega⟩)
            (P_tri r) = 0} := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Set.Finite.subset (Set.finite_singleton t₀) ?_
      intro v hv
      simp only [Set.mem_singleton_iff]
      ext j
      simpa using hv.1 j
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let r₀ : Fin (n - s) := ⟨n - s - (k + 1), by omega⟩
      have hdim : n - 1 - r₀.1 = s + k := by simp [r₀]; omega
      let S_prev := {w : Fin (s + k) → ℂ |
        (∀ j : Fin s, w ⟨k + j.1, by omega⟩ = t₀ j) ∧
        ∀ r : Fin (n - s), (hr : n - s - k ≤ r.1) →
          MvPolynomial.eval
            (fun j : Fin ((n - 1 - r.1) + 1) ↦ w ⟨r.1 - (n - s - k) + j.1, by omega⟩)
            (P_tri r) = 0}
      let fiber (w : Fin (s + k) → ℂ) : Set (Fin (s + (k + 1)) → ℂ) :=
        (fun x : ℂ ↦ (Fin.cons x w ∘ finCongr (by omega : s + (k + 1) = (s + k) + 1))) ''
          {x : ℂ | Polynomial.eval x
            (Polynomial.map (MvPolynomial.eval (w ∘ finCongr hdim))
              (MvPolynomial.finSuccEquiv ℂ (n - 1 - r₀.1) (P_tri r₀))) = 0}
      have hfiber_fin : ∀ w, (fiber w).Finite := fun w ↦ by
        refine Set.Finite.image _ ?_
        let q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval (w ∘ finCongr hdim))
          (MvPolynomial.finSuccEquiv ℂ (n - 1 - r₀.1) (P_tri r₀))
        have hq_ne : q ≠ 0 := ((hmonic r₀).map _).ne_zero
        refine Set.Finite.subset q.roots.toFinset.finite_toSet fun x hx ↦ ?_
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        exact hx
      refine Set.Finite.subset (hprev.biUnion fun w _ ↦ hfiber_fin w) ?_
      intro v hv
      let w : Fin (s + k) → ℂ := fun j ↦ v ⟨j.1 + 1, by omega⟩
      have hw : w ∈ S_prev := by
        refine ⟨fun j ↦ ?_, fun r hr ↦ ?_⟩
        · have := hv.1 j
          convert this using 2; apply Fin.ext; dsimp; omega
        · have hfun : (fun j : Fin ((n - 1 - r.1) + 1) ↦ w ⟨r.1 - (n - s - k) + j.1, by omega⟩) =
              fun j ↦ v ⟨r.1 - (n - s - (k + 1)) + j.1, by omega⟩ := by
            ext j; dsimp [w]; congr 1; apply Fin.ext; dsimp; omega
          rw [hfun]
          exact hv.2 r (by omega)
      refine Set.mem_biUnion hw ⟨v 0, ?_, ?_⟩
      · have hev0 := hv.2 r₀ (by simp [r₀])
        have hcons_eq : (fun j : Fin ((n - 1 - r₀.1) + 1) ↦
            v ⟨r₀.1 - (n - s - (k + 1)) + j.1, by omega⟩) =
            Fin.cons (v 0) (w ∘ finCongr hdim) := by
          ext j
          cases j using Fin.cases with
          | zero => congr 1; apply Fin.ext; simp [r₀]
          | succ i => simp [w, r₀]
        rw [hcons_eq, MvPolynomial.eval_eq_eval_mv_eval'] at hev0
        exact hev0
      · ext i
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          change Fin.cons (α := fun _ ↦ ℂ) (v 0) w j.succ = v j.succ
          rw [Fin.cons_succ]; rfl
  have hfull := hstep (n - s) le_rfl
  let e : Fin (s + (n - s)) ≃ Fin n := finCongr (by omega)
  refine Set.Finite.subset (hfull.image (fun v ↦ v ∘ e.symm)) ?_
  intro y hy
  refine ⟨y ∘ e, ⟨fun j ↦ ?_, fun r _ ↦ ?_⟩, by ext i; simp⟩
  · have hidx : e ⟨n - s + j.1, by omega⟩ = tailEmbed n s hs j := by
      apply Fin.ext; simp [e, tailEmbed]
    simpa [Function.comp_def, hidx] using hy.1 j
  · have hfun : (fun j : Fin ((n - 1 - r.1) + 1) ↦
        (y ∘ e) ⟨r.1 - (n - s - (n - s)) + j.1, by omega⟩) =
        fun j ↦ y (shiftEmbed n r.1 (by omega) j) := by
      ext j
      simp only [Function.comp_apply]
      congr 1
      apply Fin.ext
      simp [e, shiftEmbed]
    rw [hfun]
    exact hy.2 r

private lemma monic_homogeneousComponent_of_monic_totalDegree_le {m D : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hD : 1 ≤ D) (hp_deg : p.totalDegree ≤ D)
    (hmon : (MvPolynomial.finSuccEquiv ℂ m p).Monic)
    (hnat : (MvPolynomial.finSuccEquiv ℂ m p).natDegree = D) :
    (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D p)).Monic := by
  have hsplit := split_homogeneousComponent_of_totalDegree_le hp_deg
  have hlow_coeff :
      (MvPolynomial.finSuccEquiv ℂ m
        (∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d p)).coeff D = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [MvPolynomial.natDegree_finSuccEquiv]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_le_totalDegree _ 0) ?_
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by omega : 0 < D)]
    intro d hd
    have hhd := MvPolynomial.homogeneousComponent_isHomogeneous d p
    exact lt_of_le_of_lt hhd.totalDegree_le (Finset.mem_range.mp hd)
  have hcoeffD :
      (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D p)).coeff D = 1 := by
    have hadd : (MvPolynomial.finSuccEquiv ℂ m p).coeff D =
        (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D p)).coeff D +
        (MvPolynomial.finSuccEquiv ℂ m
          (∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d p)).coeff D := by
      conv_lhs => rw [hsplit]
      rw [map_add, Polynomial.coeff_add]
    have hlead : (MvPolynomial.finSuccEquiv ℂ m p).coeff D = 1 := by
      rw [← hnat]; exact hmon.leadingCoeff
    rw [hlow_coeff, add_zero] at hadd
    exact hadd.symm.trans hlead
  have hnat_top :
      (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D p)).natDegree = D := by
    apply le_antisymm
    · rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ 0).trans
        (MvPolynomial.homogeneousComponent_isHomogeneous D p).totalDegree_le
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeffD]; exact one_ne_zero
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat_top, hcoeffD]

/-- Homogeneous Cauchy root bound: if `p` has `totalDegree ≤ D` and is monic of degree `D ≥ 1`
in `X 0`, then any root `x` of `p(x, v) = 0` satisfies `‖x‖ ≤ C * M` when `‖v_j‖ ≤ M` and
`1 ≤ M`. -/
private lemma homogeneous_cauchy_root_bound {m D : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hD : 1 ≤ D) (hp_deg : p.totalDegree ≤ D)
    (hmon : (MvPolynomial.finSuccEquiv ℂ m p).Monic)
    (hnat : (MvPolynomial.finSuccEquiv ℂ m p).natDegree = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (x : ℂ) (v : Fin m → ℂ),
      (∀ j, ‖v j‖ ≤ M) → MvPolynomial.eval (Fin.cons x v) p = 0 →
      ‖x‖ ≤ C * M := by
  let coeffP : ℕ → MvPolynomial (Fin m) ℂ :=
    fun i ↦ (MvPolynomial.finSuccEquiv ℂ m p).coeff i
  let B : ℕ → ℝ := fun i ↦ ∑ s ∈ (coeffP i).support, ‖(coeffP i).coeff s‖
  refine ⟨1 + ∑ i ∈ Finset.range D, B i, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ i ∈ Finset.range D, B i :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ norm_nonneg _
    linarith
  · intro M hM x v hv hroot
    have hM_pos : 0 < M := by linarith
    by_cases hxM : ‖x‖ ≤ M
    · have hnn : 0 ≤ ∑ i ∈ Finset.range D, B i :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ norm_nonneg _
      nlinarith
    · push Not at hxM
      have hx_pos : 0 < ‖x‖ := hM_pos.trans hxM
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at hroot
      let q : Polynomial ℂ :=
        Polynomial.map (MvPolynomial.eval v) (MvPolynomial.finSuccEquiv ℂ m p)
      have hq_mon : q.Monic := hmon.map _
      have hq_nat : q.natDegree = D := by rw [hmon.natDegree_map, hnat]
      have hq_eval : q.eval x = x ^ D + ∑ i ∈ Finset.range D, q.coeff i * x ^ i := by
        rw [Polynomial.eval_eq_sum_range, hq_nat, Finset.sum_range_succ, add_comm]
        have hlead : q.coeff D = 1 := by rw [← hq_nat]; exact hq_mon.leadingCoeff
        rw [hlead, one_mul]
      have hxD_eq : x ^ D = -(∑ i ∈ Finset.range D, q.coeff i * x ^ i) := by
        have h0 : q.eval x = 0 := hroot
        rw [hq_eval] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hcoeff_bd : ∀ i ∈ Finset.range D, ‖q.coeff i‖ ≤ B i * M ^ (D - i) := by
        intro i hi
        have hi_lt : i < D := Finset.mem_range.mp hi
        rw [Polynomial.coeff_map]
        change ‖MvPolynomial.eval v (coeffP i)‖ ≤ B i * M ^ (D - i)
        by_cases hci0 : coeffP i = 0
        · simp [hci0, B]
        · have hdeg_i : (coeffP i).totalDegree ≤ D - i := by
            have hadd := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i hci0
            dsimp only [coeffP]
            omega
          rw [MvPolynomial.eval_eq']
          calc ‖∑ s ∈ (coeffP i).support, (coeffP i).coeff s * ∏ j : Fin m, v j ^ s j‖
              ≤ ∑ s ∈ (coeffP i).support,
                  ‖(coeffP i).coeff s * ∏ j : Fin m, v j ^ s j‖ :=
                norm_sum_le _ _
            _ ≤ ∑ s ∈ (coeffP i).support, ‖(coeffP i).coeff s‖ * M ^ (D - i) := by
                refine Finset.sum_le_sum fun s hs ↦ ?_
                rw [norm_mul, norm_prod]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have hs_deg : ∑ j : Fin m, s j ≤ D - i := by
                  have h1 : s.sum (fun _ k ↦ k) ≤ (coeffP i).totalDegree :=
                    Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ k ↦ k) hs
                  simpa [Finsupp.sum_fintype] using h1.trans hdeg_i
                calc ∏ j : Fin m, ‖v j ^ s j‖
                    = ∏ j : Fin m, ‖v j‖ ^ s j := by simp [norm_pow]
                  _ ≤ ∏ j : Fin m, M ^ s j := by
                      gcongr with j
                      exact hv j
                  _ = M ^ (∑ j : Fin m, s j) := by rw [Finset.prod_pow_eq_pow_sum]
                  _ ≤ M ^ (D - i) := pow_le_pow_right₀ hM hs_deg
            _ = B i * M ^ (D - i) := by rw [← Finset.sum_mul]
      have hpow_bd : ‖x‖ * ‖x‖ ^ (D - 1) ≤
          (1 + ∑ i ∈ Finset.range D, B i) * M * ‖x‖ ^ (D - 1) := by
        have hD_eq : D = (D - 1) + 1 := by omega
        calc ‖x‖ * ‖x‖ ^ (D - 1)
            = ‖x ^ D‖ := by rw [norm_pow, hD_eq, pow_succ, mul_comm]; simp
          _ = ‖∑ i ∈ Finset.range D, q.coeff i * x ^ i‖ := by rw [hxD_eq, norm_neg]
          _ ≤ ∑ i ∈ Finset.range D, ‖q.coeff i‖ * ‖x‖ ^ i := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [norm_mul, norm_pow]
          _ ≤ ∑ i ∈ Finset.range D, B i * M * ‖x‖ ^ (D - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_lt : i < D := Finset.mem_range.mp hi
              have hB_nn : 0 ≤ B i := Finset.sum_nonneg fun s _ ↦ norm_nonneg _
              have hexp : D - i = 1 + (D - 1 - i) := by omega
              have hsum_exp : D - 1 - i + i = D - 1 := by omega
              calc ‖q.coeff i‖ * ‖x‖ ^ i
                  ≤ (B i * M ^ (D - i)) * ‖x‖ ^ i :=
                    mul_le_mul_of_nonneg_right (hcoeff_bd i hi) (pow_nonneg (norm_nonneg _) _)
                _ = B i * M * (M ^ (D - 1 - i) * ‖x‖ ^ i) := by
                    rw [hexp, pow_add, pow_one]; ring
                _ ≤ B i * M * (‖x‖ ^ (D - 1 - i) * ‖x‖ ^ i) := by
                    refine mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ hM_pos.le hxM.le _) (pow_nonneg (norm_nonneg _) _))
                      (mul_nonneg hB_nn hM_pos.le)
                _ = B i * M * ‖x‖ ^ (D - 1) := by rw [← pow_add, hsum_exp]
          _ = (∑ i ∈ Finset.range D, B i) * M * ‖x‖ ^ (D - 1) := by
              simp_rw [← Finset.sum_mul]
          _ ≤ (1 + ∑ i ∈ Finset.range D, B i) * M * ‖x‖ ^ (D - 1) := by
              have hxpow_nn : 0 ≤ ‖x‖ ^ (D - 1) := pow_nonneg (norm_nonneg _) _
              nlinarith
      exact le_of_mul_le_mul_right hpow_bd (pow_pos hx_pos (D - 1))

/-- Global linear growth bound on solutions of a triangular monic system of preserved degrees. -/
private lemma triangular_linear_growth_bound {n s : ℕ} (hs : s ≤ n)
    {D_tri : Fin (n - s) → ℕ}
    {P_tri : ∀ r : Fin (n - s), MvPolynomial (Fin ((n - 1 - r.1) + 1)) ℂ}
    (hD_pos : ∀ r, 1 ≤ D_tri r)
    (hdeg : ∀ r, (P_tri r).totalDegree ≤ D_tri r)
    (hmonic : ∀ r, (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) (P_tri r)).Monic)
    (hnat : ∀ r, (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) (P_tri r)).natDegree = D_tri r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (M : ℝ), 1 ≤ M → ∀ y : Fin n → ℂ,
      (∀ j : Fin s, ‖y (tailEmbed n s hs j)‖ ≤ M) →
      (∀ r : Fin (n - s),
        MvPolynomial.eval (fun j ↦ y (shiftEmbed n r.1 (by omega) j)) (P_tri r) = 0) →
      ∀ i : Fin n, ‖y i‖ ≤ K * M := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n - s) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ (M : ℝ), 1 ≤ M → ∀ y : Fin n → ℂ,
        (∀ j : Fin s, ‖y (tailEmbed n s hs j)‖ ≤ M) →
        (∀ r : Fin (n - s),
          MvPolynomial.eval (fun j ↦ y (shiftEmbed n r.1 (by omega) j)) (P_tri r) = 0) →
        ∀ i : Fin n, n - s - k ≤ i.1 → ‖y i‖ ≤ K * M := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, le_rfl, fun M _ y hy _ i hi ↦ ?_⟩
      let j : Fin s := ⟨i.1 - (n - s), by omega⟩
      have hij : i = tailEmbed n s hs j := by apply Fin.ext; simp [tailEmbed, j]; omega
      simpa [hij] using hy j
    | succ k ih =>
      intro hk
      obtain ⟨K, hK1, hKbd⟩ := ih (by omega)
      let r₀ : Fin (n - s) := ⟨n - s - (k + 1), by omega⟩
      obtain ⟨C, hC1, hCbd⟩ :=
        homogeneous_cauchy_root_bound (hD_pos r₀) (hdeg r₀) (hmonic r₀) (hnat r₀)
      refine ⟨C * K, one_le_mul_of_one_le_of_one_le hC1 hK1, fun M hM y hy hP i hi ↦ ?_⟩
      have hKM1 : 1 ≤ K * M := one_le_mul_of_one_le_of_one_le hK1 hM
      by_cases hi_gt : n - s - k ≤ i.1
      · calc ‖y i‖ ≤ K * M := hKbd M hM y hy hP i hi_gt
          _ ≤ C * (K * M) := le_mul_of_one_le_left (by linarith) hC1
          _ = C * K * M := by ring
      · have hi_eq : i.1 = r₀.1 := by simp [r₀]; omega
        let v : Fin (n - 1 - r₀.1) → ℂ := fun j ↦ y (shiftEmbed n r₀.1 (by omega) j.succ)
        have hv_bd : ∀ j, ‖v j‖ ≤ K * M := fun j ↦
          hKbd M hM y hy hP _ (by simp [shiftEmbed, r₀]; omega)
        have hcons : (fun j : Fin ((n - 1 - r₀.1) + 1) ↦ y (shiftEmbed n r₀.1 (by omega) j)) =
            Fin.cons (y i) v := by
          ext j
          cases j using Fin.cases with
          | zero => congr 1; apply Fin.ext; simp [shiftEmbed, hi_eq]
          | succ t => rfl
        have hroot : MvPolynomial.eval (Fin.cons (y i) v) (P_tri r₀) = 0 := by
          rw [← hcons]; exact hP r₀
        have hxi := hCbd (K * M) hKM1 (y i) v hv_bd hroot
        linarith
  obtain ⟨K, hK1, hKbd⟩ := hstep (n - s) le_rfl
  exact ⟨K, hK1, fun M hM y hy hP i ↦ hKbd M hM y hy hP i (by omega)⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun m ↦ ∑ i ∈ insert a s, f i m) =
        fun m ↦ f a m + ∑ i ∈ s, f i m := by
      ext m; exact Finset.sum_insert ha
    rw [hsum]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite asymptotic cone lemma: for `1 ≤ s ≤ n`, lifting rays `R * c` (`‖c‖ = 1`) along `J`
and extracting a subsequence of `u_m = (R_m * c)⁻¹ • y_m` produces a finite cone `S_inf`
independent of `c` on which `P (c • A u) = Re (c ^ (2 * k) * W_{2k}(u))`. -/
private lemma exists_finite_asymptotic_cone {n k s : ℕ} (hs_pos : 0 < s) (hs : s ≤ n)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} (hP_cont : Continuous P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    {A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    (h_inj : Function.Injective ((Ideal.Quotient.mk J).comp
      (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom))
    (h_int : ((Ideal.Quotient.mk J).comp
      (MvPolynomial.rename (R := ℂ) (tailEmbed n s hs)).toRingHom).IsIntegral)
    {D_tri : Fin (n - s) → ℕ}
    {P_tri : ∀ r : Fin (n - s), MvPolynomial (Fin ((n - 1 - r.1) + 1)) ℂ}
    (hD_pos : ∀ r, 1 ≤ D_tri r)
    (hmem : ∀ r, MvPolynomial.rename (shiftEmbed n r.1 (by omega)) (P_tri r) ∈ J)
    (hdeg : ∀ r, (P_tri r).totalDegree ≤ D_tri r)
    (hmonic : ∀ r, (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) (P_tri r)).Monic)
    (hnat : ∀ r, (MvPolynomial.finSuccEquiv ℂ (n - 1 - r.1) (P_tri r)).natDegree = D_tri r)
    {W : MvPolynomial (Fin n) ℂ} (hW_deg : W.totalDegree ≤ 2 * k)
    (hPW : ∀ y ∈ MvPolynomial.zeroLocus ℂ J,
      P (WithLp.toLp 2 (A y)) = (MvPolynomial.eval y W).re) :
    ∃ S_inf : Set (Fin n → ℂ), S_inf.Finite ∧
      (∀ u ∈ S_inf, u ≠ 0) ∧
      ∀ c : ℂ, ‖c‖ = 1 →
        ∃ u ∈ S_inf,
          P (c • WithLp.toLp 2 (A u)) =
            (c ^ (2 * k) *
              MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) W)).re := by
  let t₀ : Fin s → ℂ := fun j ↦ if j.1 = 0 then 1 else 0
  let S_inf : Set (Fin n → ℂ) :=
    {u : Fin n → ℂ |
      (∀ j : Fin s, u (tailEmbed n s hs j) = t₀ j) ∧
      ∀ r : Fin (n - s),
        MvPolynomial.eval (fun j ↦ u (shiftEmbed n r.1 (by omega) j))
          (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r)) = 0}
  have hS_fin : S_inf.Finite :=
    finite_of_triangular_monic hs t₀ fun r ↦
      monic_homogeneousComponent_of_monic_totalDegree_le (hD_pos r) (hdeg r) (hmonic r) (hnat r)
  have hS_nz : ∀ u ∈ S_inf, u ≠ 0 := fun u hu h0 ↦ by
    have h1 := hu.1 ⟨0, hs_pos⟩
    simp [h0, t₀] at h1
  obtain ⟨K, hK1, hKbd⟩ := triangular_linear_growth_bound hs hD_pos hdeg hmonic hnat
  refine ⟨S_inf, hS_fin, hS_nz, fun c hc ↦ ?_⟩
  have hc_ne : c ≠ 0 := by intro h0; subst h0; simp at hc
  let ζ : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * c
  have hζ_norm : ∀ m : ℕ, ‖ζ m‖ = (m + 1 : ℝ) := fun m ↦ by
    simp only [ζ, norm_mul, hc, mul_one, Complex.norm_natCast]
    push_cast; rfl
  have hζ_ge1 : ∀ m : ℕ, 1 ≤ ‖ζ m‖ := fun m ↦ by
    rw [hζ_norm]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ_ne : ∀ m : ℕ, ζ m ≠ 0 := fun m ↦ by
    rw [← norm_ne_zero_iff]; linarith [hζ_ge1 m]
  have hy_ex : ∀ m : ℕ, ∃ y ∈ MvPolynomial.zeroLocus ℂ J,
      ∀ j : Fin s, y (tailEmbed n s hs j) = ζ m * t₀ j := fun m ↦
    exists_zeroLocus_lift hs h_inj h_int (fun j ↦ ζ m * t₀ j)
  choose y hy_loc hy_tail using hy_ex
  let u_seq : ℕ → (Fin n → ℂ) := fun m ↦ (ζ m)⁻¹ • y m
  have hu_mem_ball : ∀ m : ℕ, u_seq m ∈ Metric.closedBall (0 : Fin n → ℂ) K := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have hy_tail_bd : ∀ j : Fin s, ‖y m (tailEmbed n s hs j)‖ ≤ ‖ζ m‖ := fun j ↦ by
      rw [hy_tail m j, norm_mul]
      by_cases hj : j.1 = 0
      · simp [t₀, hj]
      · simp [t₀, hj, norm_nonneg]
    have hy_P : ∀ r : Fin (n - s),
        MvPolynomial.eval (fun j ↦ y m (shiftEmbed n r.1 (by omega) j)) (P_tri r) = 0 := by
      intro r
      have h0 := hy_loc m _ (hmem r)
      simpa only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, Function.comp_def] using h0
    have hyi := hKbd ‖ζ m‖ (hζ_ge1 m) (y m) hy_tail_bd hy_P i
    simp only [u_seq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    calc ‖ζ m‖⁻¹ * ‖y m i‖ ≤ ‖ζ m‖⁻¹ * (K * ‖ζ m‖) :=
          mul_le_mul_of_nonneg_left hyi (inv_nonneg.mpr (norm_nonneg _))
      _ = K := by field_simp [norm_ne_zero_iff.mpr (hζ_ne m)]
  obtain ⟨u, _, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) K).tendsto_subseq hu_mem_ball
  have hinv_lim : Tendsto (fun m : ℕ ↦ (ζ (φ m))⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun m : ℕ ↦ ‖(ζ (φ m))⁻¹‖) = fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹ := by
      ext m; rw [norm_inv, hζ_norm]
    rw [hnorm]
    have h1 : Tendsto (fun m : ℕ ↦ (φ m : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  have hu_tail : ∀ j : Fin s, u (tailEmbed n s hs j) = t₀ j := fun j ↦ by
    have hconst : ∀ m : ℕ, u_seq (φ m) (tailEmbed n s hs j) = t₀ j := fun m ↦ by
      simp only [u_seq, Pi.smul_apply, smul_eq_mul, hy_tail]
      rw [← mul_assoc, inv_mul_cancel₀ (hζ_ne (φ m)), one_mul]
    have ht1 : Tendsto (fun m ↦ u_seq (φ m) (tailEmbed n s hs j)) atTop
        (𝓝 (u (tailEmbed n s hs j))) := (continuous_apply _).continuousAt.tendsto.comp hu_lim
    have ht2 : Tendsto (fun m ↦ u_seq (φ m) (tailEmbed n s hs j)) atTop (𝓝 (t₀ j)) := by
      simpa only [hconst] using tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hu_cone : ∀ r : Fin (n - s),
      MvPolynomial.eval (fun j ↦ u (shiftEmbed n r.1 (by omega) j))
        (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r)) = 0 := fun r ↦ by
    have hterm_eq : ∀ m : ℕ,
        MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
          (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r)) +
        ∑ d ∈ Finset.range (D_tri r),
          (ζ (φ m))⁻¹ ^ (D_tri r - d) *
            MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
              (MvPolynomial.homogeneousComponent d (P_tri r)) = 0 := fun m ↦ by
      have h0 := hy_loc (φ m) _ (hmem r)
      have hev0 : MvPolynomial.eval (fun j ↦ y (φ m) (shiftEmbed n r.1 (by omega) j))
          (P_tri r) = 0 := by
        simpa only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename,
          Function.comp_def] using h0
      have hscale : (fun j ↦ y (φ m) (shiftEmbed n r.1 (by omega) j)) =
          ζ (φ m) • (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j)) := by
        ext j
        simp only [u_seq, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (hζ_ne (φ m)), one_mul]
      have hmul0 : (ζ (φ m))⁻¹ ^ D_tri r *
          MvPolynomial.eval (fun j ↦ y (φ m) (shiftEmbed n r.1 (by omega) j)) (P_tri r) = 0 := by
        rw [hev0, mul_zero]
      rw [hscale] at hmul0
      conv_lhs at hmul0 => rw [split_homogeneousComponent_of_totalDegree_le (hdeg r)]
      rw [map_add, map_sum, mul_add, Finset.mul_sum] at hmul0
      rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hζ_ne (φ m)), one_pow, one_mul] at hmul0
      have hsum_rw : ∑ d ∈ Finset.range (D_tri r), (ζ (φ m))⁻¹ ^ D_tri r *
            MvPolynomial.eval (ζ (φ m) • fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
              (MvPolynomial.homogeneousComponent d (P_tri r)) =
          ∑ d ∈ Finset.range (D_tri r), (ζ (φ m))⁻¹ ^ (D_tri r - d) *
            MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
              (MvPolynomial.homogeneousComponent d (P_tri r)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_lt : d < D_tri r := Finset.mem_range.mp hd
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
          ← mul_assoc]
        congr 1
        have hexp : D_tri r = (D_tri r - d) + d := by omega
        conv_lhs => rw [hexp]
        rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (hζ_ne (φ m)), one_pow, mul_one]
      rwa [hsum_rw] at hmul0
    have hcont_ev : ∀ q : MvPolynomial (Fin ((n - 1 - r.1) + 1)) ℂ,
        Continuous (fun v : Fin n → ℂ ↦
          MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simpa using continuous_const
      | add p₁ p₂ h₁ h₂ =>
        have hadd : (fun v : Fin n → ℂ ↦
            MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) (p₁ + p₂)) =
            fun v ↦ MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) p₁ +
              MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) p₂ := by
          ext v; simp [map_add]
        rw [hadd]; exact h₁.add h₂
      | mul_X p₁ j h₁ =>
        have hmul : (fun v : Fin n → ℂ ↦
            MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) (p₁ * X j)) =
            fun v ↦ MvPolynomial.eval (fun j ↦ v (shiftEmbed n r.1 (by omega) j)) p₁ *
              v (shiftEmbed n r.1 (by omega) j) := by
          ext v; simp [map_mul, eval_X]
        rw [hmul]; exact h₁.mul (continuous_apply _)
    have hlim_top : Tendsto (fun m ↦
        MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
          (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r))) atTop
        (𝓝 (MvPolynomial.eval (fun j ↦ u (shiftEmbed n r.1 (by omega) j))
          (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r)))) :=
      (hcont_ev _).continuousAt.tendsto.comp hu_lim
    have hlim_low : Tendsto (fun m ↦ ∑ d ∈ Finset.range (D_tri r),
        (ζ (φ m))⁻¹ ^ (D_tri r - d) *
          MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
            (MvPolynomial.homogeneousComponent d (P_tri r))) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero _ _ fun d hd ↦ ?_
      have hd_lt : d < D_tri r := Finset.mem_range.mp hd
      have hpow : Tendsto (fun m ↦ (ζ (φ m))⁻¹ ^ (D_tri r - d)) atTop (𝓝 (0 : ℂ)) := by
        simpa [zero_pow (by omega : D_tri r - d ≠ 0)] using hinv_lim.pow (D_tri r - d)
      simpa [zero_mul] using hpow.mul ((hcont_ev _).continuousAt.tendsto.comp hu_lim)
    have hlim_sum := hlim_top.add hlim_low
    rw [add_zero] at hlim_sum
    have hlim_zero : Tendsto (fun m ↦
        MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
          (MvPolynomial.homogeneousComponent (D_tri r) (P_tri r)) +
        ∑ d ∈ Finset.range (D_tri r),
          (ζ (φ m))⁻¹ ^ (D_tri r - d) *
            MvPolynomial.eval (fun j ↦ u_seq (φ m) (shiftEmbed n r.1 (by omega) j))
              (MvPolynomial.homogeneousComponent d (P_tri r))) atTop (𝓝 0) := by
      simpa only [hterm_eq] using tendsto_const_nhds
    exact tendsto_nhds_unique hlim_sum hlim_zero
  refine ⟨u, ⟨hu_tail, hu_cone⟩, ?_⟩
  have hP_eq : ∀ m : ℕ,
      P (c • WithLp.toLp 2 (A (u_seq (φ m)))) =
        (c ^ (2 * k) * MvPolynomial.eval (u_seq (φ m))
            (MvPolynomial.homogeneousComponent (2 * k) W) +
          ∑ d ∈ Finset.range (2 * k),
            (((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹ ^ (2 * k - d) *
              (c ^ d * MvPolynomial.eval (u_seq (φ m))
                (MvPolynomial.homogeneousComponent d W))).re := fun m ↦ by
    set R : ℝ := (φ m : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hζ_eq : ζ (φ m) = (R : ℂ) * c := by simp [ζ, R]
    have hy_eq : y (φ m) = (R : ℂ) • (c • u_seq (φ m)) := by
      rw [smul_smul, ← hζ_eq]
      ext i
      simp only [u_seq, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hζ_ne (φ m))]
    have hAy : WithLp.toLp 2 (A (y (φ m))) =
        R • (c • WithLp.toLp 2 (A (u_seq (φ m)))) := by
      ext i
      rw [hy_eq, map_smul, map_smul]
      simp [Complex.real_smul]
    have hhom_P : P (WithLp.toLp 2 (A (y (φ m)))) =
        R ^ (2 * k) * P (c • WithLp.toLp 2 (A (u_seq (φ m)))) := by
      rw [hAy]
      have hh := hP_hom R hR_pos.le (c • WithLp.toLp 2 (A (u_seq (φ m))))
      have hcast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast] at hh
      exact hh
    have hPW_m := hPW (y (φ m)) (hy_loc (φ m))
    rw [hhom_P] at hPW_m
    have hdiv : P (c • WithLp.toLp 2 (A (u_seq (φ m)))) =
        (((R : ℂ)⁻¹ ^ (2 * k)) * MvPolynomial.eval (y (φ m)) W).re := by
      have h1 : (((R : ℂ)⁻¹ ^ (2 * k)) * MvPolynomial.eval (y (φ m)) W).re =
          R⁻¹ ^ (2 * k) * (MvPolynomial.eval (y (φ m)) W).re := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [h1, ← hPW_m, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_pos.ne', one_pow, one_mul]
    rw [hdiv]
    congr 1
    rw [hy_eq]
    conv_lhs => rw [split_homogeneousComponent_of_totalDegree_le hW_deg]
    rw [map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    · rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_ne, one_pow, one_mul]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_lt : d < 2 * k := Finset.mem_range.mp hd
      rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        ← mul_assoc]
      congr 1
      have hexp : 2 * k = (2 * k - d) + d := by omega
      conv_lhs => rw [hexp]
      rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_ne, one_pow, mul_one]
  have hcont_evW : ∀ q : MvPolynomial (Fin n) ℂ,
      Continuous (fun v : Fin n → ℂ ↦ MvPolynomial.eval v q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p₁ p₂ h₁ h₂ =>
      have hadd : (fun v : Fin n → ℂ ↦ MvPolynomial.eval v (p₁ + p₂)) =
          fun v ↦ MvPolynomial.eval v p₁ + MvPolynomial.eval v p₂ := by
        ext v; simp [map_add]
      rw [hadd]; exact h₁.add h₂
    | mul_X p₁ j h₁ =>
      have hmul : (fun v : Fin n → ℂ ↦ MvPolynomial.eval v (p₁ * X j)) =
          fun v ↦ MvPolynomial.eval v p₁ * v j := by
        ext v; simp [map_mul, eval_X]
      rw [hmul]; exact h₁.mul (continuous_apply _)
  have hcont_A : Continuous (fun v : Fin n → ℂ ↦ c • WithLp.toLp 2 (A v)) := by
    have h1 : Continuous (fun v : Fin n → ℂ ↦ WithLp.toLp 2 (A v)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp A.toContinuousLinearEquiv.continuous
    exact h1.const_smul c
  have hlim_lhs : Tendsto (fun m ↦ P (c • WithLp.toLp 2 (A (u_seq (φ m))))) atTop
      (𝓝 (P (c • WithLp.toLp 2 (A u)))) :=
    (hP_cont.comp hcont_A).continuousAt.tendsto.comp hu_lim
  have hinvR_lim :
      Tendsto (fun m : ℕ ↦ (((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun m : ℕ ↦ ‖(((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹‖) =
        fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹ := by
      ext m; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hlim_rhs_c : Tendsto (fun m ↦
      c ^ (2 * k) * MvPolynomial.eval (u_seq (φ m))
          (MvPolynomial.homogeneousComponent (2 * k) W) +
        ∑ d ∈ Finset.range (2 * k),
          (((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹ ^ (2 * k - d) *
            (c ^ d * MvPolynomial.eval (u_seq (φ m))
              (MvPolynomial.homogeneousComponent d W))) atTop
      (𝓝 (c ^ (2 * k) * MvPolynomial.eval u
        (MvPolynomial.homogeneousComponent (2 * k) W))) := by
    have htop : Tendsto (fun m ↦
        c ^ (2 * k) * MvPolynomial.eval (u_seq (φ m))
          (MvPolynomial.homogeneousComponent (2 * k) W)) atTop
        (𝓝 (c ^ (2 * k) * MvPolynomial.eval u
          (MvPolynomial.homogeneousComponent (2 * k) W))) :=
      tendsto_const_nhds.mul
        ((hcont_evW (MvPolynomial.homogeneousComponent (2 * k) W)).continuousAt.tendsto.comp
          hu_lim)
    have hlow : Tendsto (fun m ↦ ∑ d ∈ Finset.range (2 * k),
        (((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹ ^ (2 * k - d) *
          (c ^ d * MvPolynomial.eval (u_seq (φ m))
            (MvPolynomial.homogeneousComponent d W))) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero _ _ fun d hd ↦ ?_
      have hd_lt : d < 2 * k := Finset.mem_range.mp hd
      have hpow :
          Tendsto (fun m ↦ (((φ m : ℝ) + 1 : ℝ) : ℂ)⁻¹ ^ (2 * k - d)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : 2 * k - d ≠ 0)] using hinvR_lim.pow (2 * k - d)
      have hfac : Tendsto (fun m ↦
          c ^ d * MvPolynomial.eval (u_seq (φ m)) (MvPolynomial.homogeneousComponent d W)) atTop
          (𝓝 (c ^ d * MvPolynomial.eval u (MvPolynomial.homogeneousComponent d W))) :=
        tendsto_const_nhds.mul
          ((hcont_evW (MvPolynomial.homogeneousComponent d W)).continuousAt.tendsto.comp hu_lim)
      simpa [zero_mul] using hpow.mul hfac
    simpa using htop.add hlow
  have hlim_rhs : Tendsto (fun m ↦ P (c • WithLp.toLp 2 (A (u_seq (φ m))))) atTop
      (𝓝 (c ^ (2 * k) * MvPolynomial.eval u
        (MvPolynomial.homogeneousComponent (2 * k) W)).re) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hlim_rhs_c).congr fun m ↦ (hP_eq m).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma isHarmonicOnComplexLine_of_eq_re_pow {n k : ℕ}
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (α : ℂ) (hEq : ∀ ζ : ℂ, P (ζ • v) = (ζ ^ (2 * k) * α).re) :
    IsHarmonicOnComplexLine n P v := by
  have hhol : Differentiable ℂ (fun ζ : ℂ ↦ ζ ^ (2 * k) * α) :=
    (differentiable_id.pow (2 * k)).mul (differentiable_const α)
  have hpsh1 : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (P (ζ • v) : EReal)) univ := by
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Complex.differentiable_exp.comp hhol).differentiableOn).congr fun ζ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, hEq ζ]
  have hpsh2 : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-P (ζ • v) : EReal)) univ := by
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Complex.differentiable_exp.comp hhol.neg).differentiableOn).congr fun ζ _ ↦ ?_
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
      Complex.neg_re, hEq ζ, EReal.coe_neg]
  exact ⟨hv, hpsh1, hpsh2⟩

/-- Main theorem of `NoellCurves`: if `P` is smooth and positively `2 * k`-homogeneous (`k ≥ 1`)
with no harmonic complex lines through `0`, then any holomorphic curve `f` on `ball 0 r` along
which `P ∘ f` agrees with the real part of a holomorphic function `h` must be constant. -/
theorem no_harmonic_holomorphic_curve {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ}
    (hP_sm : ContDiff ℝ ∞ P) (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine n P v)
    {r : ℝ} (hr : 0 < r) {f : ℂ → EuclideanSpace ℂ (Fin n)} {h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hPf : ∀ ζ ∈ ball 0 r, P (f ζ) = (h ζ).re) :
    ∀ ζ ∈ ball 0 r, f ζ = f 0 := by
  have hP_hom_nat : IsRealHomogeneous n ((2 * k : ℕ) : ℝ) P := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hP_hom
  obtain ⟨Q, hQ_hom, hPQ⟩ := exists_mvPoly_of_contDiff_isRealHomogeneous hP_sm hP_hom_nat
  let I : Ideal (MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.vanishingIdeal ℂ ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) (r / 4))
  obtain ⟨w₀, hw₀_deg, hw₀_eq⟩ := segre_variety_harmonic_poly hQ_hom hPQ hr hf hh hPf
  have hI_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ I := htop ▸ Submodule.mem_top
    have h0 := h1 (f 0).ofLp ⟨0, mem_ball_self (by linarith), rfl⟩
    simp at h0
  obtain ⟨s, hs, A, h_inj, h_int, htri⟩ := linear_noether_normalization n I hI_top
  let J : Ideal (MvPolynomial (Fin n) ℂ) := I.map (linearPullback A).toRingHom
  choose D_tri P_tri hD_pos hmem hdeg hmonic hnat using htri
  by_cases hs0 : s = 0
  · subst hs0
    have hJ_fin : (MvPolynomial.zeroLocus ℂ J).Finite := by
      refine Set.Finite.subset (finite_of_triangular_monic hs (fun j ↦ Fin.elim0 j) hmonic) ?_
      intro y hy
      refine ⟨fun j ↦ Fin.elim0 j, fun r' ↦ ?_⟩
      have h0 := hy _ (hmem r')
      simpa only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, Function.comp_def] using h0
    have hI_fin : (MvPolynomial.zeroLocus ℂ I).Finite := by
      refine Set.Finite.subset (hJ_fin.image A) ?_
      intro z hz
      refine ⟨A.symm z, ?_, A.apply_symm_apply z⟩
      intro q hqJ
      rw [Ideal.mem_map_iff_of_surjective (linearPullback A).toRingHom
        (linearPullback A).surjective] at hqJ
      rcases hqJ with ⟨p, hpI, rfl⟩
      simpa [MvPolynomial.aeval_eq_eval, eval_linearPullback, A.apply_symm_apply] using
        hz p hpI
    have himg_fin : (f '' ball (0 : ℂ) (r / 4)).Finite := by
      refine Set.Finite.subset (hI_fin.image (WithLp.toLp 2)) ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      refine ⟨(f ζ).ofLp, ?_, rfl⟩
      intro p hpI
      exact hpI (f ζ).ofLp ⟨ζ, hζ, rfl⟩
    have hex_freq :
        ∃ y₀ ∈ f '' ball (0 : ℂ) (r / 4), ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), f ζ = y₀ := by
      by_contra hno
      push Not at hno
      have hev_not :
          ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ∀ y₀ ∈ himg_fin.toFinset, f ζ ≠ y₀ := by
        rw [Filter.eventually_all_finset]
        intro y₀ hy₀
        exact hno y₀ (himg_fin.mem_toFinset.mp hy₀)
      have hev_ball : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ ball (0 : ℂ) (r / 4) :=
        eventually_nhdsWithin_of_eventually_nhds
          (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
      have hfalse : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), False := by
        filter_upwards [hev_not, hev_ball] with ζ hnot hball
        exact hnot (f ζ) (himg_fin.mem_toFinset.mpr ⟨ζ, hball, rfl⟩) rfl
      exact hfalse.exists.elim fun _ h ↦ h
    obtain ⟨y₀, _, hfreq⟩ := hex_freq
    have hdiff_ana : AnalyticOnNhd ℂ (fun ζ ↦ f ζ - y₀) (ball 0 r) :=
      hf.sub analyticOnNhd_const
    have hfreq0 : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), f ζ - y₀ = 0 :=
      hfreq.mono fun ζ hζ ↦ sub_eq_zero.mpr hζ
    have hall : ∀ ζ ∈ ball (0 : ℂ) r, f ζ = y₀ := fun ζ hζ ↦
      sub_eq_zero.mp (hdiff_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hfreq0 hζ)
    have hf0 : f 0 = y₀ := hall 0 (mem_ball_self hr)
    intro ζ hζ
    exact (hall ζ hζ).trans hf0.symm
  · exfalso
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    let W : MvPolynomial (Fin n) ℂ := linearPullback A w₀
    have hW_deg : W.totalDegree ≤ 2 * k := (totalDegree_linearPullback_le A w₀).trans hw₀_deg
    have hPW : ∀ y ∈ MvPolynomial.zeroLocus ℂ J,
        P (WithLp.toLp 2 (A y)) = (MvPolynomial.eval y W).re := fun y hy ↦ by
      have hAy : A y ∈ MvPolynomial.zeroLocus ℂ I := fun p hpI ↦ by
        have h0 := hy (linearPullback A p) (Ideal.mem_map_of_mem _ hpI)
        simpa [MvPolynomial.aeval_eq_eval, eval_linearPullback] using h0
      rw [hw₀_eq (A y) hAy, ← eval_linearPullback A y w₀]
    obtain ⟨S_inf, hS_fin, hS_nz, hS_ray⟩ :=
      exists_finite_asymptotic_cone hs_pos hs hP_sm.continuous hP_hom h_inj h_int hD_pos hmem hdeg
        hmonic hnat hW_deg hPW
    let N : ℕ := 4 * k * hS_fin.toFinset.card + 1
    have hN_pos : 0 < N := by positivity
    let ang : ℕ → ℂ :=
      fun j ↦ Complex.exp ((((j : ℝ) / (N : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    have hang_norm : ∀ j : ℕ, ‖ang j‖ = 1 := fun j ↦ Complex.norm_exp_ofReal_mul_I _
    have hang_inj :
        ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ang i = ang j → i = j := by
      intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      rw [Complex.exp_eq_exp_iff_exists_int] at hij
      rcases hij with ⟨m, hm⟩
      have hre : (i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = (m : ℝ) := by
        have him := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        apply mul_right_cancel₀ h2pi
        linarith
      have habs : |(i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| < 1 := by
        have hiR : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hi
        have hjR : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hj
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        rw [abs_lt, ← sub_div]
        constructor
        · rw [lt_div_iff₀ hNR]; linarith
        · rw [div_lt_iff₀ hNR]; linarith
      have hm0 : m = 0 := by
        by_contra hne
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rw [← hre] at hm1
        linarith
      subst hm0
      simp only [Int.cast_zero, sub_eq_zero] at hre
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      exact Nat.cast_injective ((div_left_inj₀ hNR).mp hre)
    choose u_of hu_mem hu_eq using fun j : ℕ ↦ hS_ray (ang j) (hang_norm j)
    have hpig : ∃ u ∈ hS_fin.toFinset,
        4 * k < (Finset.filter (fun j ↦ u_of j = u) (Finset.range N)).card := by
      refine Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun j _ ↦ hS_fin.mem_toFinset.mpr (hu_mem j)) ?_
      simp only [Finset.card_range, N]
      rw [mul_comm]
      omega
    obtain ⟨u, hu_fin, hcard_gt⟩ := hpig
    have hu_in : u ∈ S_inf := hS_fin.mem_toFinset.mp hu_fin
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (A u)
    have hv_nz : v ≠ 0 := by
      intro h0
      have hAu0 : A u = 0 := by
        ext i
        have := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z.ofLp i) h0
        simpa [v] using this
      exact hS_nz u hu_in (A.injective (hAu0.trans (map_zero A).symm))
    let α : ℂ := MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) W)
    let R_u : Polynomial ℂ :=
      (∑ s ∈ (polarizeRealPoly n Q).support,
        Polynomial.monomial (2 * ∑ j : Fin n, s (Sum.inl j))
          (2 * (polarizeRealPoly n Q).coeff s *
            (∏ j : Fin n, v.ofLp j ^ s (Sum.inl j)) *
            (∏ j : Fin n, conj (v.ofLp j) ^ s (Sum.inr j)))) -
      (Polynomial.monomial (4 * k) α + Polynomial.C (conj α))
    have hR_deg : R_u.natDegree ≤ 4 * k := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
        refine (Polynomial.natDegree_monomial_le _).trans ?_
        have hhom := isHomogeneous_polarizeRealPoly hQ_hom
        have hs_deg : ∑ x : Fin n ⊕ Fin n, s x = 2 * k := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
            hhom (MvPolynomial.mem_support_iff.mp hs)
        rw [Fintype.sum_sum_type] at hs_deg
        omega
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_monomial_le _) (by simp))
    have hR_eval : ∀ c : ℂ, ‖c‖ = 1 →
        R_u.eval c = c ^ (2 * k) *
          (2 * ((P (c • v) : ℝ) : ℂ) - 2 * ((c ^ (2 * k) * α).re : ℂ)) := by
      intro c hc
      have hc_ne : c ≠ 0 := by intro h0; subst h0; simp at hc
      have hconj_c : conj c = c⁻¹ := by
        have hmul : c * conj c = 1 := by
          rw [Complex.mul_conj', hc]; norm_num
        exact mul_left_cancel₀ hc_ne (hmul.trans (mul_inv_cancel₀ hc_ne).symm)
      have hP_pol : 2 * ((P (c • v) : ℝ) : ℂ) =
          2 * MvPolynomial.eval
            (Sum.elim (fun j ↦ c * v.ofLp j) (fun j ↦ conj c * conj (v.ofLp j)))
            (polarizeRealPoly n Q) := by
        have h1 := eval_polarizeRealPoly_self Q (c • v)
        rw [← hPQ (c • v)] at h1
        have hev : (Sum.elim (fun j ↦ (c • v).ofLp j) (fun j ↦ conj ((c • v).ofLp j))) =
            Sum.elim (fun j ↦ c * v.ofLp j) (fun j ↦ conj c * conj (v.ofLp j)) := by
          ext x; cases x with
          | inl j => simp
          | inr j => simp [map_mul]
        rw [hev] at h1
        rw [← h1]
      have hre_eq : 2 * ((c ^ (2 * k) * α).re : ℂ) =
          c ^ (2 * k) * α + c⁻¹ ^ (2 * k) * conj α := by
        have h2 := Complex.add_conj (c ^ (2 * k) * α)
        simp only [map_mul, map_pow, hconj_c, Complex.ofReal_mul, Complex.ofReal_ofNat] at h2
        exact h2.symm
      rw [hP_pol, hre_eq, mul_sub]
      simp only [R_u, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_monomial,
        Polynomial.eval_C]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      congr 1
      · rw [MvPolynomial.eval_eq', Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hhom := isHomogeneous_polarizeRealPoly hQ_hom
        have hs_deg : ∑ x : Fin n ⊕ Fin n, s x = 2 * k := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
            hhom (MvPolynomial.mem_support_iff.mp hs)
        rw [Fintype.sum_sum_type] at hs_deg
        set dL := ∑ j : Fin n, s (Sum.inl j)
        set dR := ∑ j : Fin n, s (Sum.inr j)
        rw [Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, hconj_c]
        have hpow_c : c ^ (2 * dL) = c ^ (2 * k) * (c ^ dL * c⁻¹ ^ dR) := by
          have h1 : 2 * k = dL + dR := hs_deg.symm
          have h2 : 2 * dL = dL + dL := by omega
          rw [h1, h2, pow_add, pow_add]
          calc c ^ dL * c ^ dL
              = c ^ dL * c ^ dL * (c * c⁻¹) ^ dR := by
                rw [mul_inv_cancel₀ hc_ne, one_pow, mul_one]
            _ = c ^ dL * c ^ dR * (c ^ dL * c⁻¹ ^ dR) := by rw [mul_pow]; ring
        rw [hpow_c]; ring
      · have h4k : 4 * k = 2 * k + 2 * k := by omega
        rw [h4k, pow_add, mul_add]
        have hcan : c ^ (2 * k) * (c⁻¹ ^ (2 * k) * conj α) = conj α := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_ne, one_pow, one_mul]
        rw [hcan]; ring
    have hR_zero : R_u = 0 := by
      by_contra hR_ne
      let F := Finset.filter (fun j ↦ u_of j = u) (Finset.range N)
      have hF : 4 * k < F.card := hcard_gt
      have himg_sub : F.image ang ⊆ R_u.roots.toFinset := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨j, hjF, rfl⟩
        have hj_u : u_of j = u := (Finset.mem_filter.mp hjF).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def,
          hR_eval (ang j) (hang_norm j)]
        have heq_j := hu_eq j
        rw [hj_u] at heq_j
        change ang j ^ (2 * k) * (2 * ((P (ang j • v) : ℝ) : ℂ) -
            2 * ((ang j ^ (2 * k) * α).re : ℂ)) = 0
        rw [heq_j]; ring
      have hcard_img : (F.image ang).card = F.card :=
        Finset.card_image_of_injOn fun i hi j hj hij ↦
          hang_inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      have hcard_le : (F.image ang).card ≤ R_u.natDegree :=
        (Finset.card_le_card himg_sub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R_u))
      omega
    have hP_circle :
        ∀ c : ℂ, ‖c‖ = 1 → P (c • v) = (c ^ (2 * k) * α).re := fun c hc ↦ by
      have hc_ne : c ≠ 0 := by intro h0; subst h0; simp at hc
      have h0 := hR_eval c hc
      rw [hR_zero, Polynomial.eval_zero] at h0
      have hdiff0 : 2 * ((P (c • v) : ℝ) : ℂ) - 2 * ((c ^ (2 * k) * α).re : ℂ) = 0 :=
        (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero (2 * k) hc_ne)
      exact Complex.ofReal_injective (mul_left_cancel₀ (two_ne_zero' ℂ) (sub_eq_zero.mp hdiff0))
    have hP_line : ∀ ζ : ℂ, P (ζ • v) = (ζ ^ (2 * k) * α).re := fun ζ ↦ by
      by_cases hζ0 : ζ = 0
      · subst hζ0
        have hP0 : P 0 = 0 := by
          have h2 := hP_hom 2 (by norm_num) 0
          have hcast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
          simp only [smul_zero, hcast, Real.rpow_natCast] at h2
          have hpow : (2 : ℝ) ^ (2 * k) > 1 := one_lt_pow₀ (by norm_num) (by omega)
          nlinarith
        simp [zero_pow (by omega : 2 * k ≠ 0), hP0]
      · set t : ℝ := ‖ζ‖
        have ht_pos : 0 < t := norm_pos_iff.mpr hζ0
        let c : ℂ := ((t : ℂ)⁻¹) * ζ
        have hc_norm : ‖c‖ = 1 := by
          simp [c, t, norm_inv, inv_mul_cancel₀ ht_pos.ne']
        have hζ_eq : ζ = (t : ℂ) * c := by
          simp [c, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
        have hsmul : ζ • v = t • (c • v) := by
          rw [hζ_eq, mul_smul, Complex.coe_smul]
        rw [hsmul]
        have hh := hP_hom t ht_pos.le (c • v)
        have hcast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_natCast] at hh
        rw [hh, hP_circle c hc_norm]
        have hpow_ζ : ζ ^ (2 * k) * α = ((t ^ (2 * k) : ℝ) : ℂ) * (c ^ (2 * k) * α) := by
          rw [hζ_eq, mul_pow, Complex.ofReal_pow]; ring
        rw [hpow_ζ, Complex.re_ofReal_mul]
    exact hno_harm v (isHarmonicOnComplexLine_of_eq_re_pow hv_nz α hP_line)

end AsymptoticCone

end Complex

