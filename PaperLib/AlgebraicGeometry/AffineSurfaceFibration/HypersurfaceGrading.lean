module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Linear Hypersurface Structure and Associated Graded Ring

This module develops the structural algebra of linear hypersurfaces `P(X) Y + f(Z) + h(X)` over a
field `K`, establishing exact kernel, domain, and transcendence-degree results for general linear
hypersurfaces, together with the fibered hypersurface family `FiberQuot`, `GradedFiberQuot`,
`BaseQuot`, the `ℤ`-grading `gradedComp`, and the graded-piece divisibility lemmas used in the
Ghosh–Gupta–Pal rigidity proof.

## Main declarations
- `MvPolynomial.linearHypersurfaceFracHom`, `MvPolynomial.ker_linearHypersurfaceFracHom`,
  `MvPolynomial.isDomain_quotient_linearHypersurface`,
  `MvPolynomial.trdeg_quotient_linearHypersurface`:
  exact kernel, integral domain property, and transcendence degree of general linear hypersurfaces.
- `MvPolynomial.fiberCoeff`, `MvPolynomial.fiberPoly`, `MvPolynomial.basePoly`,
  `MvPolynomial.FiberQuot`, `MvPolynomial.GradedFiberQuot`, `MvPolynomial.BaseQuot`:
  unified fibered hypersurface family and its associated graded and base quotients.
- `MvPolynomial.fiberVarWeight`, `MvPolynomial.fiberMonoWeight`, `MvPolynomial.fiberCompS`,
  `MvPolynomial.gradedComp`: polynomial and quotient `ℤ`-grading projections.
- `MvPolynomial.x_dvd_of_gradedComp_neg`, `MvPolynomial.y_dvd_of_gradedComp_pos`,
  `MvPolynomial.x_dvd_of_gradedComp_not_dvd`,
  `MvPolynomial.exists_deg_zero_mul_y_pow_of_gradedComp`: graded-piece divisibility lemmas.
-/

@[expose] public section

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra

/-! ### 1. General linear hypersurface kernel, domain, and transcendence degree -/

section GeneralHypersurface

variable {K : Type*} [Field K] {τ : Type*}

/-- Every irreducible polynomial in `MvPolynomial (Fin 2) K` has a nonzero monomial in its
support. -/
theorem exists_mem_support_ne_zero_of_irreducible {f : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) : ∃ m ∈ f.support, m ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfC : f = C (f.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp [coeff_C]
    · have h0 : f.coeff m = 0 := by
        by_contra hne
        exact hm (hall m (mem_support_iff.mpr hne))
      simp [h0, coeff_C, Ne.symm hm]
  rcases eq_or_ne (f.coeff 0) 0 with hc0 | hcne
  · exact hf.ne_zero (by rw [hfC, hc0, map_zero])
  · exact hf.not_isUnit (by rw [hfC]; exact (IsUnit.mk0 _ hcne).map C)

/-- Canonical `K`-algebra homomorphism from `K[X_τ, Y, Z_0, Z_1]` into
`FractionRing K[X_τ, Z_0, Z_1]` sending `Y ↦ -(f(Z) + h(X)) / P(X)`. -/
noncomputable def linearHypersurfaceFracHom (P : MvPolynomial τ K) (f : MvPolynomial (Fin 2) K)
    (h : MvPolynomial τ K) :
    MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K →ₐ[K] FractionRing (MvPolynomial (τ ⊕ Fin 2) K) :=
  aeval (Sum.elim
    (fun i ↦ algebraMap (MvPolynomial (τ ⊕ Fin 2) K) _ (X (Sum.inl i)))
    (Sum.elim
      (fun _ ↦ -(algebraMap (MvPolynomial (τ ⊕ Fin 2) K) _ (rename Sum.inr f + rename Sum.inl h)) /
        algebraMap (MvPolynomial (τ ⊕ Fin 2) K) _ (rename Sum.inl P))
      (fun j ↦ algebraMap (MvPolynomial (τ ⊕ Fin 2) K) _ (X (Sum.inr j)))))

/-- Helper: `linearHypersurfaceFracHom` kills `linearHypersurface P f h` when `P ≠ 0`. -/
theorem linearHypersurfaceFracHom_self {P : MvPolynomial τ K} (hP : P ≠ 0)
    (f : MvPolynomial (Fin 2) K) (h : MvPolynomial τ K) :
    linearHypersurfaceFracHom P f h (linearHypersurface P f h) = 0 := by
  let R₀ := MvPolynomial (τ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  have hP0 : algebraMap R₀ L₀ (rename Sum.inl P) ≠ 0 := by
    intro h0
    have h1 : rename (Sum.inl : τ → τ ⊕ Fin 2) P = 0 :=
      IsFractionRing.injective R₀ L₀ (h0.trans (map_zero _).symm)
    exact hP (rename_injective Sum.inl Sum.inl_injective (h1.trans (map_zero _).symm))
  have haeval_inl : ∀ q : MvPolynomial τ K,
      aeval (fun i : τ ↦ algebraMap R₀ L₀ (X (Sum.inl i))) q =
        algebraMap R₀ L₀ (rename Sum.inl q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, rename_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | mul_X p i ih => simp only [map_mul, ih, aeval_X, rename_X]
  have haeval_inr : ∀ q : MvPolynomial (Fin 2) K,
      aeval (fun j : Fin 2 ↦ algebraMap R₀ L₀ (X (Sum.inr j))) q =
        algebraMap R₀ L₀ (rename Sum.inr q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, rename_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | mul_X p j ih => simp only [map_mul, ih, aeval_X, rename_X]
  rw [linearHypersurfaceFracHom, aeval_linearHypersurface]
  change aeval (fun i : τ ↦ algebraMap R₀ L₀ (X (Sum.inl i))) P *
      (-(algebraMap R₀ L₀ (rename Sum.inr f + rename Sum.inl h)) /
        algebraMap R₀ L₀ (rename Sum.inl P)) +
      aeval (fun j : Fin 2 ↦ algebraMap R₀ L₀ (X (Sum.inr j))) f +
      aeval (fun i : τ ↦ algebraMap R₀ L₀ (X (Sum.inl i))) h = 0
  rw [haeval_inl, haeval_inl, haeval_inr, mul_div_cancel₀ _ hP0, map_add]
  ring

/-- Linear pseudo-division in `Polynomial R`: for any `a b : R` and `Q : Polynomial R`,
there exist `k : ℕ`, `q : Polynomial R`, and `r : R` with
`C (a ^ k) * Q = (C a * X + C b) * q + C r`. -/
private lemma poly_linear_pseudo_div {R : Type*} [CommRing R] (a b : R) (Q : Polynomial R) :
    ∃ (k : ℕ) (q : Polynomial R) (r : R),
      Polynomial.C (a ^ k) * Q = (Polynomial.C a * Polynomial.X + Polynomial.C b) * q +
        Polynomial.C r := by
  suffices h : ∀ (n : ℕ) (Q : Polynomial R), Q.natDegree ≤ n →
      ∃ (k : ℕ) (q : Polynomial R) (r : R),
        Polynomial.C (a ^ k) * Q = (Polynomial.C a * Polynomial.X + Polynomial.C b) * q +
          Polynomial.C r from h Q.natDegree Q le_rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ
    refine ⟨0, 0, Q.coeff 0, ?_⟩
    rw [pow_zero, map_one, one_mul, mul_zero, zero_add]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
  | succ n ih =>
    intro Q hQ
    let c : R := Q.coeff (n + 1)
    let Q' : Polynomial R :=
      Polynomial.C a * Q - (Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.C c * Polynomial.X ^ n)
    have hQ'_deg : Q'.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      have hm1 : n + 1 ≤ m := hm
      dsimp only [Q']
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add]
      have hterm1 : ((Polynomial.C a * Polynomial.X) *
          (Polynomial.C c * Polynomial.X ^ n)).coeff m = a * (if m = n + 1 then c else 0) := by
        have hrew : (Polynomial.C a * Polynomial.X) * (Polynomial.C c * Polynomial.X ^ n) =
            Polynomial.C (a * c) * Polynomial.X ^ (n + 1) := by
          rw [map_mul, pow_succ']; ring
        rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> simp
      have hterm2 : (Polynomial.C b * (Polynomial.C c * Polynomial.X ^ n)).coeff m = 0 := by
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [show m ≠ n by omega]
      rw [hterm1, hterm2, add_zero]
      by_cases heq : m = n + 1
      · subst heq; simp [c]
      · have hQm : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [heq, hQm]
    obtain ⟨k, q', r, hrec⟩ := ih Q' hQ'_deg
    refine ⟨k + 1, Polynomial.C (a ^ k) * (Polynomial.C c * Polynomial.X ^ n) + q', r, ?_⟩
    have hlhs : Polynomial.C (a ^ (k + 1)) * Q =
        Polynomial.C (a ^ k) * Q' + (Polynomial.C a * Polynomial.X + Polynomial.C b) *
          (Polynomial.C (a ^ k) * (Polynomial.C c * Polynomial.X ^ n)) := by
      dsimp only [Q']
      rw [pow_succ, map_mul]
      ring
    rw [hlhs, hrec]
    ring

/-- Lex-max non-zero-divisor criterion in `MvPolynomial (Fin 2) A`: if `F` has a lex-maximum
monomial `mF` whose coefficient is a unit, then `F * g = 0 → g = 0`. -/
private lemma mvFin2_right_eq_zero_of_mul_eq_zero {A : Type*} [CommRing A]
    {F g : MvPolynomial (Fin 2) A} (a₀ a₁ : ℕ)
    (hsupp : ∀ m ∈ F.support, m 0 < a₀ ∨ (m 0 = a₀ ∧ m 1 ≤ a₁))
    (hunit : IsUnit (F.coeff (Finsupp.single 0 a₀ + Finsupp.single 1 a₁)))
    (hmul : F * g = 0) : g = 0 := by
  classical
  by_contra hg0
  have hne : g.support.Nonempty := support_nonempty.mpr hg0
  let b₀ : ℕ := g.support.sup (fun m ↦ m 0)
  let S₀ : Finset (Fin 2 →₀ ℕ) := g.support.filter (fun m ↦ m 0 = b₀)
  have hS₀ : S₀.Nonempty := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hne (fun m : Fin 2 →₀ ℕ ↦ m 0)
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    rw [← hmeq, Finset.sup'_eq_sup]
  let b₁ : ℕ := S₀.sup (fun m ↦ m 1)
  have hmg_mem : Finsupp.single (0 : Fin 2) b₀ + Finsupp.single 1 b₁ ∈ g.support := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hS₀ (fun m : Fin 2 →₀ ℕ ↦ m 1)
    have hm' := Finset.mem_filter.mp hm
    have hm1 : m 1 = b₁ := by rw [← hmeq, Finset.sup'_eq_sup]
    have hmeq2 : m = Finsupp.single 0 b₀ + Finsupp.single 1 b₁ := by
      ext i; fin_cases i
      · simp [hm'.2]
      · simp [hm1]
    rw [← hmeq2]; exact hm'.1
  let mF : Fin 2 →₀ ℕ := Finsupp.single 0 a₀ + Finsupp.single 1 a₁
  let mg : Fin 2 →₀ ℕ := Finsupp.single 0 b₀ + Finsupp.single 1 b₁
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) A ↦ p.coeff (mF + mg)) hmul
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_mul] at hc
  rw [Finset.sum_eq_single (mF, mg)] at hc
  · have hg_ne : g.coeff mg ≠ 0 := mem_support_iff.mp hmg_mem
    exact hg_ne (hunit.mul_right_eq_zero.mp hc)
  · intro uv huv hne_uv
    have hadd : uv.1 + uv.2 = mF + mg := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    by_cases hu : uv.1 ∈ F.support
    · by_cases hv : uv.2 ∈ g.support
      · exfalso
        have hu0 : uv.1 0 ≤ a₀ := by rcases hsupp uv.1 hu with h | h <;> omega
        have hv0 : uv.2 0 ≤ b₀ := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hv
        have hsum0 : uv.1 0 + uv.2 0 = a₀ + b₀ := by
          have h0 := DFunLike.congr_fun hadd 0
          simp only [Finsupp.coe_add, Pi.add_apply, mF, mg, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
          exact h0
        have hu0_eq : uv.1 0 = a₀ := by omega
        have hv0_eq : uv.2 0 = b₀ := by omega
        have hu1 : uv.1 1 ≤ a₁ := by rcases hsupp uv.1 hu with h | h <;> omega
        have hv1 : uv.2 1 ≤ b₁ :=
          Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) (Finset.mem_filter.mpr ⟨hv, hv0_eq⟩)
        have hsum1 : uv.1 1 + uv.2 1 = a₁ + b₁ := by
          have h1 := DFunLike.congr_fun hadd 1
          simp only [Finsupp.coe_add, Pi.add_apply, mF, mg, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
          exact h1
        have hu1_eq : uv.1 1 = a₁ := by omega
        have hv1_eq : uv.2 1 = b₁ := by omega
        apply hne_uv
        apply Prod.ext
        · ext i; fin_cases i <;> simp [mF, hu0_eq, hu1_eq]
        · ext i; fin_cases i <;> simp [mg, hv0_eq, hv1_eq]
      · rw [notMem_support_iff.mp hv, mul_zero]
    · rw [notMem_support_iff.mp hu, zero_mul]
  · intro hnot; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot; exact absurd rfl hnot

/-- Exact kernel of `linearHypersurfaceFracHom P f h` when `P ≠ 0` and `f` is non-constant:
`ker(linearHypersurfaceFracHom P f h) = Ideal.span {linearHypersurface P f h}`. -/
theorem ker_linearHypersurfaceFracHom {P : MvPolynomial τ K} (hP : P ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : ∃ m ∈ f.support, m ≠ 0) (h : MvPolynomial τ K) :
    RingHom.ker (linearHypersurfaceFracHom P f h).toRingHom =
      Ideal.span {linearHypersurface P f h} := by
  classical
  let Rτ := MvPolynomial τ K
  let R₁ := MvPolynomial (Fin 2) Rτ
  let R₀ := MvPolynomial (τ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  let S := MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K
  let G := linearHypersurface P f h
  refine le_antisymm ?_ ?_
  swap
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact linearHypersurfaceFracHom_self hP f h
  -- Express S ≃ Polynomial R₁ by isolating the Y-variable
  let toPoly : S →+* Polynomial R₁ :=
    eval₂Hom (Polynomial.C.comp (C.comp (C : K →+* Rτ)))
      (Sum.elim (fun i ↦ Polynomial.C (C (X i)))
        (Sum.elim (fun _ ↦ Polynomial.X) (fun j ↦ Polynomial.C (X j))))
  let liftR₁ : R₁ →+* S :=
    eval₂Hom (rename (Sum.inl : τ → τ ⊕ Unit ⊕ Fin 2)).toRingHom
      (fun j ↦ X (Sum.inr (Sum.inr j)))
  let ofPoly : Polynomial R₁ →+* S :=
    Polynomial.eval₂RingHom liftR₁ (X (Sum.inr (Sum.inl ())))
  have hof_to : ∀ H : S, ofPoly (toPoly H) = H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      simp [toPoly, ofPoly, liftR₁, S, R₁, Rτ]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      rcases v with i | ⟨⟨⟩ | j⟩
      · simp [toPoly, ofPoly, liftR₁, S, R₁, Rτ]
      · simp [toPoly, ofPoly, S, R₁, Rτ]
      · simp [toPoly, ofPoly, liftR₁, S, R₁, Rτ]
  let F : R₁ := MvPolynomial.map (C : K →+* Rτ) f + C h
  have hto_inl : ∀ q : Rτ, toPoly (rename Sum.inl q) = Polynomial.C (C q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [toPoly, S, R₁, Rτ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih => simp [map_mul, ih, toPoly, S, R₁, Rτ]
  have hto_inr : ∀ q : MvPolynomial (Fin 2) K,
      toPoly (rename (Sum.inr ∘ Sum.inr) q) = Polynomial.C (MvPolynomial.map (C : K →+* Rτ) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [toPoly, S, R₁, Rτ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p j ih => simp [map_mul, ih, toPoly, S, R₁, Rτ]
  have hto_G : toPoly G = Polynomial.C (C P) * Polynomial.X + Polynomial.C F := by
    dsimp only [G, F]
    rw [linearHypersurface_def, map_add, map_add, map_mul, hto_inl, hto_inr, hto_inl]
    simp only [toPoly, S, R₁, Rτ, eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, map_add]
    ring
  -- Injective ring hom ι₀ : R₁ →+* L₀ matching linearHypersurfaceFracHom
  let evalR₁ : R₁ →+* R₀ :=
    eval₂Hom (rename (Sum.inl : τ → τ ⊕ Fin 2)).toRingHom (fun j ↦ X (Sum.inr j))
  let invR₁ : R₀ →+* R₁ :=
    eval₂Hom (C.comp (C : K →+* Rτ)) (Sum.elim (fun i ↦ C (X i)) (fun j ↦ X j))
  have hinv_eval : ∀ r : R₁, invR₁ (evalR₁ r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C p =>
      induction p using MvPolynomial.induction_on with
      | C a => simp [evalR₁, invR₁, R₁, R₀, Rτ]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ i ih =>
        rw [map_mul, map_mul, map_mul, ih]
        simp [evalR₁, invR₁, R₁, R₀, Rτ]
    | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul_X r₁ j ih =>
      rw [map_mul, map_mul, ih]
      simp [evalR₁, invR₁, R₁, R₀, Rτ]
  have hevalR₁_inj : Function.Injective evalR₁ :=
    Function.LeftInverse.injective hinv_eval
  let ι₀ : R₁ →+* L₀ := (algebraMap R₀ L₀).comp evalR₁
  have hι₀_inj : Function.Injective ι₀ :=
    (IsFractionRing.injective R₀ L₀).comp hevalR₁_inj
  have hι₀_CP : ι₀ (C P) = algebraMap R₀ L₀ (rename Sum.inl P) := by
    simp [ι₀, evalR₁, R₁, R₀, Rτ]
  have hι₀_F : ι₀ F = algebraMap R₀ L₀ (rename Sum.inr f + rename Sum.inl h) := by
    dsimp only [F, ι₀]
    rw [RingHom.comp_apply, map_add]
    congr 1
    have hmap : ∀ q : MvPolynomial (Fin 2) K,
        evalR₁ (MvPolynomial.map (C : K →+* Rτ) q) = rename Sum.inr q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [evalR₁, R₁, R₀, Rτ]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p j ih => rw [map_mul, map_mul, map_mul, ih]; simp [evalR₁, R₁, R₀, Rτ]
    rw [hmap, eval₂Hom_C]
    rfl
  let y₀ : L₀ := -(ι₀ F) / ι₀ (C P)
  have hfrac_eq : ∀ H : S,
      linearHypersurfaceFracHom P f h H = Polynomial.eval₂ ι₀ y₀ (toPoly H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      simp only [linearHypersurfaceFracHom, aeval_C, toPoly, ι₀, evalR₁, S, R₁, R₀, Rτ, L₀,
        eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe]
      rw [RingHom.coe_coe, rename_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q ihp ihq => simp [map_add, Polynomial.eval₂_add, ihp, ihq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, Polynomial.eval₂_mul, ih]
      congr 1
      rcases v with i | ⟨⟨⟩ | j⟩
      · simp [linearHypersurfaceFracHom, toPoly, ι₀, evalR₁, S, R₁, R₀, Rτ, L₀]
      · simp [linearHypersurfaceFracHom, toPoly, y₀, hι₀_F, hι₀_CP, S, R₁, R₀, Rτ, L₀]
      · simp [linearHypersurfaceFracHom, toPoly, ι₀, evalR₁, S, R₁, R₀, Rτ, L₀]
  -- Key divisibility: C P ∣ F * c → C P ∣ c in R₁
  have hdvd_F : ∀ c : R₁, C P ∣ F * c → C P ∣ c := by
    intro c hc
    by_cases hPu : IsUnit P
    · exact (hPu.map C).dvd
    · let I : Ideal Rτ := Ideal.span {P}
      have hI_ne_top : I ≠ ⊤ := by
        rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        exact fun h1 ↦ hPu (isUnit_of_dvd_one h1)
      let A := Rτ ⧸ I
      let _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
      let π : Rτ →+* A := Ideal.Quotient.mk I
      let Fbar : MvPolynomial (Fin 2) A := MvPolynomial.map π F
      let g : MvPolynomial (Fin 2) A := MvPolynomial.map π c
      have hmul0 : Fbar * g = 0 := by
        rcases hc with ⟨q, hq⟩
        rw [← map_mul, hq, map_mul, map_C]
        have hπP : π P = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
        rw [hπP, map_zero, zero_mul]
      have hne_f : f.support.Nonempty := by obtain ⟨m, hm, _⟩ := hf; exact ⟨m, hm⟩
      let a₀ : ℕ := f.support.sup (fun m ↦ m 0)
      let Sf : Finset (Fin 2 →₀ ℕ) := f.support.filter (fun m ↦ m 0 = a₀)
      have hSf : Sf.Nonempty := by
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hne_f (fun m : Fin 2 →₀ ℕ ↦ m 0)
        refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
        rw [← hmeq, Finset.sup'_eq_sup]
      let a₁ : ℕ := Sf.sup (fun m ↦ m 1)
      let mF : Fin 2 →₀ ℕ := Finsupp.single 0 a₀ + Finsupp.single 1 a₁
      have hmF_supp : mF ∈ f.support := by
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' hSf (fun m : Fin 2 →₀ ℕ ↦ m 1)
        have hm' := Finset.mem_filter.mp hm
        have hm1 : m 1 = a₁ := by rw [← hmeq, Finset.sup'_eq_sup]
        have hmeq2 : m = mF := by
          ext i; fin_cases i <;> simp [mF, hm'.2, hm1]
        rw [← hmeq2]; exact hm'.1
      have hmF_ne0 : mF ≠ 0 := by
        obtain ⟨m₁, hm₁, hm₁_ne0⟩ := hf
        intro h0
        have ha₀0 : a₀ = 0 := by
          have := DFunLike.congr_fun h0 0; simpa [mF] using this
        have ha₁0 : a₁ = 0 := by
          have := DFunLike.congr_fun h0 1; simpa [mF] using this
        have hm₁0 : m₁ 0 = 0 :=
          Nat.le_zero.mp (ha₀0 ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hm₁)
        have hm₁1 : m₁ 1 = 0 :=
          Nat.le_zero.mp (ha₁0 ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1)
            (Finset.mem_filter.mpr ⟨hm₁, hm₁0.trans ha₀0.symm⟩))
        apply hm₁_ne0
        ext i; fin_cases i <;> simp [hm₁0, hm₁1]
      have hFbar_eq : Fbar = MvPolynomial.map (π.comp C) f + C (π h) := by
        dsimp only [Fbar, F]
        rw [map_add, MvPolynomial.map_map, map_C]
      have hFbar_supp : ∀ m ∈ Fbar.support, m 0 < a₀ ∨ (m 0 = a₀ ∧ m 1 ≤ a₁) := by
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          by_cases ha : 0 < a₀
          · exact Or.inl ha
          · exact Or.inr ⟨by omega, Nat.zero_le _⟩
        · have hmf : m ∈ f.support := by
            rw [mem_support_iff] at hm ⊢
            simp only [hFbar_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
              Ne.symm hm0, ↓reduceIte, add_zero, coeff_map] at hm
            exact fun h0 ↦ hm (by rw [h0, map_zero])
          have hle0 : m 0 ≤ a₀ := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 0) hmf
          rcases lt_or_eq_of_le hle0 with hlt | heq0
          · exact Or.inl hlt
          · exact Or.inr ⟨heq0, Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 1)
              (Finset.mem_filter.mpr ⟨hmf, heq0⟩)⟩
      have hFbar_unit : IsUnit (Fbar.coeff mF) := by
        simp only [hFbar_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
          Ne.symm hmF_ne0, ↓reduceIte, add_zero, coeff_map]
        exact (IsUnit.mk0 (f.coeff mF) (mem_support_iff.mp hmF_supp)).map (π.comp C)
      have hg0 : g = 0 := mvFin2_right_eq_zero_of_mul_eq_zero a₀ a₁ hFbar_supp hFbar_unit hmul0
      have hcdvd : ∀ m : Fin 2 →₀ ℕ, P ∣ c.coeff m := fun m ↦ by
        have h0 := congr_arg (fun p : MvPolynomial (Fin 2) A ↦ p.coeff m) hg0
        rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
        exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      refine ⟨∑ m ∈ c.support, monomial m (Classical.choose (hcdvd m)), ?_⟩
      conv_lhs => rw [c.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [C_mul_monomial, ← Classical.choose_spec (hcdvd m)]
  -- Conclude G ∣ H for any H ∈ ker
  intro H hH
  rw [RingHom.mem_ker] at hH
  change linearHypersurfaceFracHom P f h H = 0 at hH
  rw [Ideal.mem_span_singleton]
  obtain ⟨k, q, r, hdiv⟩ := poly_linear_pseudo_div (C P) F (toPoly H)
  have hr0 : r = 0 := by
    have hev := congr_arg (Polynomial.eval₂ ι₀ y₀) hdiv
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hfrac_eq H, hH, mul_zero] at hev
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at hev
    have hCP_ne : ι₀ (C P) ≠ 0 :=
      fun h0 ↦ hP (C_eq_zero.mp (hι₀_inj (h0.trans (map_zero _).symm)))
    have hkill : ι₀ (C P) * y₀ + ι₀ F = 0 := by
      dsimp only [y₀]; rw [mul_div_cancel₀ _ hCP_ne]; ring
    rw [hkill, zero_mul, zero_add] at hev
    exact hι₀_inj (hev.symm.trans (map_zero _).symm)
  rw [hr0, map_zero, add_zero] at hdiv
  have hcancel : ∀ (k : ℕ) (q : Polynomial R₁),
      Polynomial.C (C P ^ k) * toPoly H =
        (Polynomial.C (C P) * Polynomial.X + Polynomial.C F) * q →
      ∃ q₀ : Polynomial R₁,
        toPoly H = (Polynomial.C (C P) * Polynomial.X + Polynomial.C F) * q₀ := by
    intro k
    induction k with
    | zero =>
      intro q hq
      rw [pow_zero, map_one, one_mul] at hq
      exact ⟨q, hq⟩
    | succ k ih =>
      intro q hq
      have hqdvd : ∀ n : ℕ, C P ∣ q.coeff n := fun n ↦ by
        apply hdvd_F
        have hcn := congr_arg (fun Q : Polynomial R₁ ↦ Q.coeff n) hq
        rw [pow_succ', map_mul, mul_assoc, add_mul, Polynomial.coeff_add] at hcn
        have hX : (Polynomial.C (C P) * Polynomial.X * q).coeff n =
            C P * (if n = 0 then 0 else q.coeff (n - 1)) := by
          rw [mul_assoc, Polynomial.coeff_C_mul]
          cases n with
          | zero => simp
          | succ m => simp
        rw [hX] at hcn
        simp only [Polynomial.coeff_C_mul] at hcn
        refine ⟨(Polynomial.C (C P ^ k) * toPoly H).coeff n -
          (if n = 0 then 0 else q.coeff (n - 1)), ?_⟩
        rw [Polynomial.coeff_C_mul]
        linear_combination -hcn
      let q' : Polynomial R₁ := ∑ n ∈ q.support, Polynomial.monomial n (Classical.choose (hqdvd n))
      have hq_eq : q = Polynomial.C (C P) * q' := by
        conv_lhs => rw [q.as_sum_support]
        dsimp only [q']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.C_mul_monomial, ← Classical.choose_spec (hqdvd n)]
      have hCP_ne : (Polynomial.C (C P) : Polynomial R₁) ≠ 0 := by
        intro h0
        exact hP (C_eq_zero.mp (Polynomial.C_eq_zero.mp h0))
      rw [pow_succ', map_mul, mul_assoc, hq_eq] at hq
      have hq' : Polynomial.C (C P ^ k) * toPoly H =
          (Polynomial.C (C P) * Polynomial.X + Polynomial.C F) * q' := by
        apply mul_left_cancel₀ hCP_ne
        linear_combination hq
      exact ih q' hq'
  obtain ⟨q₀, hq₀⟩ := hcancel k q hdiv
  refine ⟨ofPoly q₀, ?_⟩
  have h1 := congr_arg ofPoly hq₀
  rw [hof_to, map_mul, ← hto_G, hof_to] at h1
  exact h1

/-- The quotient `K[X_τ, Y, Z_0, Z_1] / (P(X) Y + f(Z) + h(X))` is an integral domain whenever
`P ≠ 0` and `f` is non-constant. -/
theorem isDomain_quotient_linearHypersurface {P : MvPolynomial τ K} (hP : P ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : ∃ m ∈ f.support, m ≠ 0) (h : MvPolynomial τ K) :
    IsDomain (MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸
      Ideal.span {linearHypersurface P f h}) := by
  let φ := linearHypersurfaceFracHom P f h
  let lift : MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸ Ideal.span {linearHypersurface P f h} →+*
      FractionRing (MvPolynomial (τ ⊕ Fin 2) K) :=
    Ideal.Quotient.lift (Ideal.span {linearHypersurface P f h}) φ.toRingHom (fun a ha ↦ by
      rw [← ker_linearHypersurfaceFracHom hP hf h] at ha
      exact ha)
  have hlift_inj : Function.Injective lift := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      ((ker_linearHypersurfaceFracHom hP hf h).symm ▸ ha)
  exact Function.Injective.isDomain lift hlift_inj

/-- The transcendence degree of `K[X_τ, Y, Z_0, Z_1] / (P(X) Y + f(Z) + h(X))` over `K` equals
`Fintype.card τ + 2` whenever `P ≠ 0` and `f` is non-constant. -/
theorem trdeg_quotient_linearHypersurface [Fintype τ] {P : MvPolynomial τ K} (hP : P ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : ∃ m ∈ f.support, m ≠ 0) (h : MvPolynomial τ K) :
    Algebra.trdeg K (MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸
      Ideal.span {linearHypersurface P f h}) = ((Fintype.card τ + 2 : ℕ) : Cardinal) := by
  let R₀ := MvPolynomial (τ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  let I := Ideal.span {linearHypersurface P f h}
  let A := MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸ I
  let φ := linearHypersurfaceFracHom P f h
  let lift : A →ₐ[K] L₀ :=
    Ideal.Quotient.liftₐ I φ (fun a ha ↦ by
      dsimp only [I] at ha
      rw [← ker_linearHypersurfaceFracHom hP hf h] at ha
      exact ha)
  have hlift_inj : Function.Injective lift := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
    dsimp only [I]
    rw [← ker_linearHypersurfaceFracHom hP hf h]
    exact ha
  let emb : R₀ →ₐ[K] A :=
    (Ideal.Quotient.mkₐ K I).comp (rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))
  have hcomp : lift.comp emb = IsScalarTower.toAlgHom K R₀ L₀ := by
    refine algHom_ext fun v ↦ ?_
    rcases v with i | j
    · simp only [AlgHom.comp_apply, emb, rename_X, Sum.elim_inl, Ideal.Quotient.mkₐ_eq_mk]
      change φ (X (Sum.inl i)) = algebraMap R₀ L₀ (X (Sum.inl i))
      simp [φ, linearHypersurfaceFracHom, R₀, L₀]
    · simp only [AlgHom.comp_apply, emb, rename_X, Sum.elim_inr, Function.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      change φ (X (Sum.inr (Sum.inr j))) = algebraMap R₀ L₀ (X (Sum.inr j))
      simp [φ, linearHypersurfaceFracHom, R₀, L₀]
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h1 := congr_arg lift hxy
    change (lift.comp emb) x = (lift.comp emb) y at h1
    rw [hcomp] at h1
    exact IsFractionRing.injective R₀ L₀ h1
  have htr_R₀ : Algebra.trdeg K R₀ = ((Fintype.card τ + 2 : ℕ) : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast,
      Fintype.card_sum, Fintype.card_fin]
  have htr_L₀ : Algebra.trdeg K L₀ = Algebra.trdeg K R₀ := by
    have halg : Algebra.IsAlgebraic R₀ L₀ := by
      refine ⟨fun q ↦ ?_⟩
      obtain ⟨c, d, hd_mem, rfl⟩ := IsFractionRing.div_surjective (A := R₀) q
      refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C c, ?_, ?_⟩
      · intro h0
        have hc1 := congr_arg (fun p : Polynomial R₀ ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
        exact nonZeroDivisors.ne_zero hd_mem hc1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_div_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero hd_mem
          (IsFractionRing.injective R₀ L₀ (h0.trans (map_zero _).symm))), sub_self]
    have hadd := _root_.trdeg_add_eq K R₀ (A := L₀)
    rw [_root_.trdeg_eq_zero (R := R₀) (A := L₀), add_zero] at hadd
    exact hadd.symm
  have hle1 : Algebra.trdeg K R₀ ≤ Algebra.trdeg K A := _root_.trdeg_le_of_injective emb hemb_inj
  have hle2 : Algebra.trdeg K A ≤ Algebra.trdeg K L₀ := _root_.trdeg_le_of_injective lift hlift_inj
  rw [htr_L₀] at hle2
  exact (le_antisymm hle2 hle1).trans htr_R₀

/-- Every variable `X (Sum.inl i)` in the linear hypersurface quotient lies outside the base
field `⊥ : Subalgebra K A`. -/
theorem mk_X_inl_not_mem_bot {P : MvPolynomial τ K} (hP : P ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : ∃ m ∈ f.support, m ≠ 0) (h : MvPolynomial τ K) (i : τ) :
    Ideal.Quotient.mk (Ideal.span {linearHypersurface P f h}) (X (Sum.inl i)) ∉
      (⊥ : Subalgebra K (MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸
        Ideal.span {linearHypersurface P f h})) := by
  classical
  intro hmem
  rcases Algebra.mem_bot.mp hmem with ⟨c, hc⟩
  let φ := linearHypersurfaceFracHom P f h
  let lift : MvPolynomial (τ ⊕ Unit ⊕ Fin 2) K ⧸ Ideal.span {linearHypersurface P f h} →ₐ[K]
      FractionRing (MvPolynomial (τ ⊕ Fin 2) K) :=
    Ideal.Quotient.liftₐ _ φ (fun a ha ↦ by
      rw [← ker_linearHypersurfaceFracHom hP hf h] at ha; exact ha)
  have h1 := congr_arg lift hc
  simp only [AlgHom.commutes] at h1
  let R₀ := MvPolynomial (τ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  have hlift_X : lift (Ideal.Quotient.mk _ (X (Sum.inl i))) =
      algebraMap R₀ L₀ (X (Sum.inl i)) := by
    change φ (X (Sum.inl i)) = _
    simp [φ, linearHypersurfaceFracHom, R₀, L₀]
  rw [hlift_X, IsScalarTower.algebraMap_apply K R₀ L₀, ← C_eq_algebraMap] at h1
  have h2 : (C c : MvPolynomial (τ ⊕ Fin 2) K) = X (Sum.inl i) :=
    IsFractionRing.injective _ _ h1
  have h3 := congr_arg (fun p : MvPolynomial (τ ⊕ Fin 2) K ↦ p.coeff (Finsupp.single (Sum.inl i) 1))
    h2
  have hne : (0 : τ ⊕ Fin 2 →₀ ℕ) ≠ Finsupp.single (Sum.inl i) 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_C, coeff_X] at h3
  simp only [hne, ↓reduceIte] at h3
  exact zero_ne_one h3

end GeneralHypersurface

/-! ### 2. Fibered linear hypersurface family and associated `ℤ`-grading -/

section FiberFamily

variable {K : Type*} [Field K] {σ : Type*}

/-- The coefficient polynomial `Q(X_σ) * x^d * b(x)` in `MvPolynomial (Option σ) K`, where
`X none` represents the distinguished variable `x`. -/
noncomputable def fiberCoeff (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K) :
    MvPolynomial (Option σ) K :=
  rename Option.some Q * X none ^ d * Polynomial.aeval (X none) b

/-- The fibered linear hypersurface polynomial `Q(X_σ) x^d b(x) Y + f(Z_0, Z_1) + ε x`. -/
noncomputable def fiberPoly (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K :=
  linearHypersurface (fiberCoeff Q d b) f (C ε * X none)

/-- The homogeneous `(m - 1)`-variable base linear hypersurface `Q(X_σ) Y + f(Z_0, Z_1)`. -/
noncomputable def basePoly (Q : MvPolynomial σ K) (f : MvPolynomial (Fin 2) K) :
    MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K :=
  linearHypersurface Q f 0

/-- Quotient ring of the fibered linear hypersurface `fiberPoly Q d b f ε`. -/
abbrev FiberQuot (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :=
  MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K ⧸ Ideal.span {fiberPoly Q d b f ε}

/-- Associated `ℤ`-graded quotient ring `B = FiberQuot Q d (Polynomial.C c) f 0`. -/
abbrev GradedFiberQuot (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K) :=
  FiberQuot Q d (Polynomial.C c) f 0

/-- Base linear hypersurface quotient `BaseQuot Q f = K[X_σ, Y, Z_0, Z_1] / (Q Y + f)`. -/
abbrev BaseQuot (Q : MvPolynomial σ K) (f : MvPolynomial (Fin 2) K) :=
  MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K ⧸ Ideal.span {basePoly Q f}

/-- Unfolding lemma for `fiberCoeff`. -/
theorem fiberCoeff_def (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K) :
    fiberCoeff Q d b = rename Option.some Q * X none ^ d * Polynomial.aeval (X none) b := rfl

/-- Unfolding lemma for `fiberPoly`. -/
theorem fiberPoly_def (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    fiberPoly Q d b f ε = linearHypersurface (fiberCoeff Q d b) f (C ε * X none) := rfl

/-- Unfolding lemma for `basePoly`. -/
theorem basePoly_def (Q : MvPolynomial σ K) (f : MvPolynomial (Fin 2) K) :
    basePoly Q f = linearHypersurface Q f 0 := rfl

/-- `fiberCoeff Q d b ≠ 0` whenever `Q ≠ 0` and `b.eval 0 ≠ 0`. -/
theorem fiberCoeff_ne_zero {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) : fiberCoeff Q d b ≠ 0 := by
  have h1 : rename (Option.some : σ → Option σ) Q ≠ 0 :=
    fun h0 ↦ hQ
      (rename_injective Option.some (Option.some_injective σ) (h0.trans (map_zero _).symm))
  have h2 : (X none : MvPolynomial (Option σ) K) ^ d ≠ 0 := pow_ne_zero d (X_ne_zero none)
  have h3 : Polynomial.aeval (X none : MvPolynomial (Option σ) K) b ≠ 0 := by
    intro h0
    have hev := congr_arg (aeval (fun _ : Option σ ↦ (0 : K))) h0
    rw [← Polynomial.aeval_algHom_apply, aeval_X, map_zero, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] at hev
    exact hb0 hev
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Integer weight on variables of `Option σ ⊕ Unit ⊕ Fin 2`: `x ↦ -1`, `Y ↦ d`, others `↦ 0`. -/
def fiberVarWeight (d : ℕ) : Option σ ⊕ Unit ⊕ Fin 2 → ℤ
  | Sum.inl none => -1
  | Sum.inl (some _) => 0
  | Sum.inr (Sum.inl ()) => (d : ℤ)
  | Sum.inr (Sum.inr _) => 0

/-- Value of `fiberVarWeight d` at `x = Sum.inl none`. -/
@[simp]
theorem fiberVarWeight_none (d : ℕ) :
    fiberVarWeight (σ := σ) d (Sum.inl none) = -1 := rfl

/-- Value of `fiberVarWeight d` at `Sum.inl (some i)`. -/
@[simp]
theorem fiberVarWeight_some (d : ℕ) (i : σ) :
    fiberVarWeight d (Sum.inl (some i)) = 0 := rfl

/-- Value of `fiberVarWeight d` at `Y = Sum.inr (Sum.inl ())`. -/
@[simp]
theorem fiberVarWeight_Y (d : ℕ) :
    fiberVarWeight (σ := σ) d (Sum.inr (Sum.inl ())) = (d : ℤ) := rfl

/-- Value of `fiberVarWeight d` at `Z_j = Sum.inr (Sum.inr j)`. -/
@[simp]
theorem fiberVarWeight_Z (d : ℕ) (j : Fin 2) :
    fiberVarWeight (σ := σ) d (Sum.inr (Sum.inr j)) = 0 := rfl

/-- Integer weight of a monomial `m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ`: `m(Y) * d - m(x)`. -/
def fiberMonoWeight (d : ℕ) (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) : ℤ :=
  (m (Sum.inr (Sum.inl ())) : ℤ) * (d : ℤ) - (m (Sum.inl none) : ℤ)

/-- Unfolding lemma for `fiberMonoWeight`. -/
theorem fiberMonoWeight_def (d : ℕ) (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) :
    fiberMonoWeight d m = (m (Sum.inr (Sum.inl ())) : ℤ) * (d : ℤ) - (m (Sum.inl none) : ℤ) :=
  rfl

/-- Weight of the zero monomial is `0`. -/
@[simp]
theorem fiberMonoWeight_zero (d : ℕ) :
    fiberMonoWeight (σ := σ) d 0 = 0 := by simp [fiberMonoWeight]

/-- Weight is additive on monomials. -/
theorem fiberMonoWeight_add (d : ℕ) (m₁ m₂ : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) :
    fiberMonoWeight d (m₁ + m₂) = fiberMonoWeight d m₁ + fiberMonoWeight d m₂ := by
  simp only [fiberMonoWeight, Finsupp.add_apply, Nat.cast_add]; ring

/-- Weight of a single variable monomial equals `fiberVarWeight`. -/
@[simp]
theorem fiberMonoWeight_single (d : ℕ) (v : Option σ ⊕ Unit ⊕ Fin 2) :
    fiberMonoWeight d (Finsupp.single v 1) = fiberVarWeight d v := by
  classical
  rcases v with ⟨_ | i⟩ | ⟨⟨⟩ | j⟩ <;> simp [fiberMonoWeight, fiberVarWeight]

/-- `fiberMonoWeight` equals the weighted sum over the monomial's support. -/
theorem fiberMonoWeight_eq_sum (d : ℕ) (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) :
    (∑ v ∈ m.support, (m v : ℤ) * fiberVarWeight d v) = fiberMonoWeight d m := by
  classical
  let s : Finset (Option σ ⊕ Unit ⊕ Fin 2) := m.support ∪ {Sum.inl none, Sum.inr (Sum.inl ())}
  have h1 : ∑ v ∈ m.support, (m v : ℤ) * fiberVarWeight d v =
      ∑ v ∈ s, (m v : ℤ) * fiberVarWeight d v := by
    refine Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hv]; simp
  have h2 : ∑ v ∈ s, (m v : ℤ) * fiberVarWeight d v =
      ∑ v ∈ ({Sum.inl none, Sum.inr (Sum.inl ())} : Finset (Option σ ⊕ Unit ⊕ Fin 2)),
        (m v : ℤ) * fiberVarWeight d v := by
    symm
    refine Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases v with ⟨_ | i⟩ | ⟨⟨⟩ | j⟩
    · exact absurd rfl hv.1
    · simp
    · exact absurd rfl hv.2
    · simp
  rw [h1, h2, Finset.sum_pair Sum.inl_ne_inr]
  simp only [fiberVarWeight_none, fiberVarWeight_Y, fiberMonoWeight]
  ring

/-- Polynomial-level weight-`k` homogeneous component projection on
`MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K`. -/
noncomputable def fiberCompS (d : ℕ) (k : ℤ) :
    MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K →ₗ[K] MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K where
  toFun H := by
    classical
    exact ∑ m ∈ H.support.filter (fun m ↦ fiberMonoWeight d m = k), monomial m (H.coeff m)
  map_add' H₁ H₂ := by
    classical
    ext m
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    split_ifs <;> simp_all
  map_smul' c H := by
    classical
    ext m
    simp only [RingHom.id_apply, coeff_smul, smul_eq_mul, coeff_sum, coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    split_ifs <;> simp_all

/-- Coefficient formula for `fiberCompS`. -/
theorem coeff_fiberCompS (d : ℕ) (k : ℤ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K)
    (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) :
    (fiberCompS d k H).coeff m = if fiberMonoWeight d m = k then H.coeff m else 0 := by
  classical
  change (∑ s ∈ H.support.filter (fun s ↦ fiberMonoWeight d s = k),
      monomial s (H.coeff s)).coeff m = _
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
  split_ifs <;> simp_all

/-- Characterization of weight-`k` homogeneous polynomials under `fiberCompS`. -/
theorem fiberCompS_eq_self_iff (d : ℕ) (k : ℤ)
    (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    fiberCompS d k H = H ↔ ∀ m ∈ H.support, fiberMonoWeight d m = k := by
  constructor
  · intro heq m hm
    have hc := congr_arg (fun p : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K ↦ p.coeff m) heq
    rw [coeff_fiberCompS] at hc
    by_contra hne
    simp only [hne, ↓reduceIte] at hc
    exact mem_support_iff.mp hm hc.symm
  · intro hall
    ext m
    rw [coeff_fiberCompS]
    by_cases hm : m ∈ H.support
    · simp [hall m hm]
    · rw [notMem_support_iff.mp hm]; split_ifs <;> rfl

/-- `fiberCompS d k` is idempotent. -/
theorem fiberCompS_idem (d : ℕ) (k : ℤ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    fiberCompS d k (fiberCompS d k H) = fiberCompS d k H := by
  ext m; rw [coeff_fiberCompS, coeff_fiberCompS]; split_ifs <;> rfl

/-- Distinct `fiberCompS` projections are orthogonal. -/
theorem fiberCompS_orth (d : ℕ) (k l : ℤ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K)
    (hkl : k ≠ l) : fiberCompS d k (fiberCompS d l H) = 0 := by
  ext m
  rw [coeff_fiberCompS, coeff_fiberCompS, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hkl
  · rfl
  · rfl

/-- Every polynomial is a finite sum of its `fiberCompS` homogeneous components. -/
theorem fiberCompS_sum (d : ℕ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    ∃ s : Finset ℤ, H = ∑ k ∈ s, fiberCompS d k H := by
  classical
  refine ⟨H.support.image (fiberMonoWeight d), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_fiberCompS]
  by_cases hm : m ∈ H.support
  · rw [Finset.sum_eq_single (fiberMonoWeight d m)]
    · simp
    · intro k _ hkne; simp [Ne.symm hkne]
    · intro hnot; exact absurd (Finset.mem_image_of_mem _ hm) hnot
  · rw [notMem_support_iff.mp hm]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> rfl

/-- `1` is homogeneous of weight `0` under `fiberCompS`. -/
theorem fiberCompS_one (d : ℕ) :
    fiberCompS (K := K) (σ := σ) d 0 1 = 1 := by
  classical
  rw [fiberCompS_eq_self_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have h0 : (1 : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).coeff m = 0 := by
      rw [coeff_one]; simp [Ne.symm hne]
    exact mem_support_iff.mp hm h0
  subst hm0
  exact fiberMonoWeight_zero d

/-- Product of homogeneous polynomials is homogeneous of the sum of their weights. -/
theorem fiberCompS_mul_hom (d : ℕ) (k l : ℤ)
    {H₁ H₂ : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (h₁ : fiberCompS d k H₁ = H₁) (h₂ : fiberCompS d l H₂ = H₂) :
    fiberCompS d (k + l) (H₁ * H₂) = H₁ * H₂ := by
  classical
  rw [fiberCompS_eq_self_iff] at h₁ h₂ ⊢
  intro m hm
  rw [mem_support_iff, coeff_mul] at hm
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hadd : uv.1 + uv.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hu : uv.1 ∈ H₁.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hv : uv.2 ∈ H₂.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hadd, fiberMonoWeight_add, h₁ uv.1 hu, h₂ uv.2 hv]

/-- Multiplication by a weight-`0` homogeneous polynomial commutes with `fiberCompS`. -/
theorem fiberCompS_mul_hom_zero (d : ℕ) (k : ℤ)
    {G₀ : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K} (hG₀ : fiberCompS d 0 G₀ = G₀)
    (q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    fiberCompS d k (G₀ * q) = G₀ * fiberCompS d k q := by
  obtain ⟨s, hs⟩ := fiberCompS_sum d q
  conv_lhs => rw [hs, Finset.mul_sum, map_sum]
  have hterm : ∀ l : ℤ, fiberCompS d k (G₀ * fiberCompS d l q) =
      if l = k then G₀ * fiberCompS d l q else 0 := fun l ↦ by
    have hhom : fiberCompS d l (G₀ * fiberCompS d l q) = G₀ * fiberCompS d l q := by
      simpa using fiberCompS_mul_hom d 0 l hG₀ (fiberCompS_idem d l q)
    split_ifs with hlk
    · subst hlk; exact hhom
    · rw [← hhom]; exact fiberCompS_orth d k l _ (Ne.symm hlk)
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hq0 : fiberCompS d k q = 0 := by
      conv_lhs => rw [hs, map_sum]
      exact Finset.sum_eq_zero fun l hl ↦
        fiberCompS_orth d k l q (fun h ↦ hk (h ▸ hl))
    rw [hq0, mul_zero]

/-- Each variable `X v` is homogeneous of weight `fiberVarWeight d v`. -/
theorem fiberCompS_X (d : ℕ) (v : Option σ ⊕ Unit ⊕ Fin 2) :
    fiberCompS (K := K) d (fiberVarWeight d v) (X v) = X v := by
  classical
  rw [fiberCompS_eq_self_iff]
  intro m hm
  have hmeq : m = Finsupp.single v 1 := by
    by_contra hne
    have h0 : (X v : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).coeff m = 0 := by
      rw [coeff_X]; simp [Ne.symm hne]
    exact mem_support_iff.mp hm h0
  subst hmeq
  exact fiberMonoWeight_single d v

/-- Constant polynomials are homogeneous of weight `0` under `fiberCompS`. -/
theorem fiberCompS_C (d : ℕ) (c : K) :
    fiberCompS (σ := σ) d 0 (C c) = C c := by
  rw [C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, fiberCompS_one]

/-- Powers of homogeneous polynomials are homogeneous of the scaled weight. -/
theorem fiberCompS_pow_hom (d : ℕ) (k : ℤ)
    {H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K} (hH : fiberCompS d k H = H) (n : ℕ) :
    fiberCompS d ((n : ℤ) * k) (H ^ n) = H ^ n := by
  induction n with
  | zero => simpa using fiberCompS_one (K := K) (σ := σ) d
  | succ n ih =>
    rw [pow_succ]
    have h := fiberCompS_mul_hom d ((n : ℤ) * k) k ih hH
    have heq : (n : ℤ) * k + k = ((n + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [heq] at h

/-- The graded defining polynomial `fiberPoly Q d (Polynomial.C c) f 0` is homogeneous of weight
`0`. -/
theorem fiberCompS_gradedPoly (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) :
    fiberCompS d 0 (fiberPoly Q d (Polynomial.C c) f 0) =
      fiberPoly Q d (Polynomial.C c) f 0 := by
  have hQ : fiberCompS d 0 (rename (Sum.inl ∘ Option.some) Q) =
      rename (Sum.inl ∘ Option.some) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [fiberCompS_C]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p i ih =>
      rw [map_mul, rename_X]
      simpa using fiberCompS_mul_hom d 0 0 ih (fiberCompS_X d (Sum.inl (some i)))
  have hf : fiberCompS (σ := σ) d 0 (rename (Sum.inr ∘ Sum.inr) f) =
      rename (Sum.inr ∘ Sum.inr) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [fiberCompS_C]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p j ih =>
      rw [map_mul, rename_X]
      simpa using fiberCompS_mul_hom d 0 0 ih (fiberCompS_X (σ := σ) d (Sum.inr (Sum.inr j)))
  have hxdY : fiberCompS (K := K) (σ := σ) d 0
      (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) =
      X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) := by
    have hx := fiberCompS_pow_hom d (-1) (fiberCompS_X (K := K) (σ := σ) d (Sum.inl none)) d
    have hy := fiberCompS_X (K := K) (σ := σ) d (Sum.inr (Sum.inl ()))
    have hmul := fiberCompS_mul_hom d ((d : ℤ) * (-1)) (d : ℤ) hx hy
    have heq : (d : ℤ) * (-1) + (d : ℤ) = 0 := by ring
    rwa [heq] at hmul
  have hG₀ : fiberPoly Q d (Polynomial.C c) f 0 =
      C c * rename (Sum.inl ∘ Option.some) Q *
        (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) +
      rename (Sum.inr ∘ Sum.inr) f := by
    simp only [fiberPoly_def, fiberCoeff_def, linearHypersurface_def, Polynomial.aeval_C,
      map_zero, zero_mul, add_zero, map_mul, map_pow, rename_X, rename_rename,
      ← C_eq_algebraMap, rename_C]
    ring
  rw [hG₀, map_add, hf]
  congr 1
  have h1 := fiberCompS_mul_hom d 0 0 (fiberCompS_C d c) hQ
  have h2 := fiberCompS_mul_hom d 0 0 (by simpa using h1) hxdY
  simpa using h2

/-- The `ℤ`-grading component projection `comp k : B →ₗ[K] B` on
`B = GradedFiberQuot Q d c f`. -/
noncomputable def gradedComp (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) (k : ℤ) :
    GradedFiberQuot Q d c f →ₗ[K] GradedFiberQuot Q d c f where
  toFun := fun b ↦ Quotient.liftOn' b (fun H ↦ Ideal.Quotient.mk _ (fiberCompS d k H))
    (fun H₁ H₂ hrel ↦ by
      change Ideal.Quotient.mk _ (fiberCompS d k H₁) = Ideal.Quotient.mk _ (fiberCompS d k H₂)
      rw [Ideal.Quotient.eq]
      have hmem : H₁ - H₂ ∈ Ideal.span {fiberPoly Q d (Polynomial.C c) f 0} := by
        have h1 : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) H₁ =
            Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) H₂ :=
          Quotient.sound' hrel
        exact Ideal.Quotient.eq.mp h1
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      rw [← map_sub, hq, fiberCompS_mul_hom_zero d k (fiberCompS_gradedPoly Q d c f)]
      exact Ideal.mem_span_singleton.mpr ⟨fiberCompS d k q, rfl⟩)
  map_add' a b := by
    obtain ⟨H₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨H₂, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk _ (fiberCompS d k (H₁ + H₂)) =
      Ideal.Quotient.mk _ (fiberCompS d k H₁) + Ideal.Quotient.mk _ (fiberCompS d k H₂)
    rw [map_add, map_add]
  map_smul' r a := by
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk _ (fiberCompS d k (r • H)) =
      r • Ideal.Quotient.mk _ (fiberCompS d k H)
    rw [map_smul]
    exact map_smul (Ideal.Quotient.mkₐ K _) r (fiberCompS d k H)

/-- Action of `gradedComp` on a quotient class `Ideal.Quotient.mk _ H`. -/
@[simp]
theorem gradedComp_mk (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (k : ℤ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    gradedComp Q d c f k (Ideal.Quotient.mk _ H) = Ideal.Quotient.mk _ (fiberCompS d k H) := rfl

/-- `gradedComp` is idempotent. -/
theorem gradedComp_idem (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (k : ℤ) (b : GradedFiberQuot Q d c f) :
    gradedComp Q d c f k (gradedComp Q d c f k b) = gradedComp Q d c f k b := by
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [gradedComp_mk, gradedComp_mk, fiberCompS_idem]

/-- Distinct `gradedComp` projections are orthogonal. -/
theorem gradedComp_orth (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (k l : ℤ) (b : GradedFiberQuot Q d c f) (hkl : k ≠ l) :
    gradedComp Q d c f k (gradedComp Q d c f l b) = 0 := by
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [gradedComp_mk, gradedComp_mk, fiberCompS_orth d k l H hkl, map_zero]

/-- Every element of `GradedFiberQuot Q d c f` is a finite sum of homogeneous components. -/
theorem gradedComp_sum (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (b : GradedFiberQuot Q d c f) :
    ∃ s : Finset ℤ, b = ∑ k ∈ s, gradedComp Q d c f k b := by
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s, hs⟩ := fiberCompS_sum d H
  refine ⟨s, ?_⟩
  conv_lhs => rw [hs, map_sum]
  rfl

/-- `1` is homogeneous of degree `0` in `GradedFiberQuot Q d c f`. -/
theorem gradedComp_one (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K) :
    gradedComp Q d c f 0 1 = 1 := by
  change gradedComp Q d c f 0 (Ideal.Quotient.mk _ 1) = Ideal.Quotient.mk _ 1
  rw [gradedComp_mk, fiberCompS_one]

/-- Product of homogeneous elements in `GradedFiberQuot Q d c f` is homogeneous of the sum
of their degrees. -/
theorem gradedComp_mul (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (k l : ℤ) (a b : GradedFiberQuot Q d c f)
    (ha : gradedComp Q d c f k a = a) (hb : gradedComp Q d c f l b = b) :
    gradedComp Q d c f (k + l) (a * b) = a * b := by
  obtain ⟨H₁, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨H₂, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← ha, ← hb, gradedComp_mk, gradedComp_mk, ← map_mul, gradedComp_mk,
    fiberCompS_mul_hom d k l (fiberCompS_idem d k H₁) (fiberCompS_idem d l H₂)]

/-- Every variable `X v` is homogeneous of degree `fiberVarWeight d v`. -/
theorem gradedComp_mk_X (Q : MvPolynomial σ K) (d : ℕ) (c : K) (f : MvPolynomial (Fin 2) K)
    (v : Option σ ⊕ Unit ⊕ Fin 2) :
    gradedComp Q d c f (fiberVarWeight d v) (Ideal.Quotient.mk _ (X v)) =
      Ideal.Quotient.mk _ (X v) := by
  rw [gradedComp_mk, fiberCompS_X]

private lemma var_dvd_of_gradedComp (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) {k : ℤ} {v : Option σ ⊕ Unit ⊕ Fin 2}
    (hv : ∀ m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ, fiberMonoWeight d m = k → 1 ≤ m v)
    {b : GradedFiberQuot Q d c f} (hb : gradedComp Q d c f k b = b) :
    Ideal.Quotient.mk _ (X v) ∣ b := by
  classical
  obtain ⟨H₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  let H := fiberCompS d k H₀
  have hH_mk : Ideal.Quotient.mk _ H = Ideal.Quotient.mk _ H₀ := hb
  have hH_hom : ∀ m ∈ H.support, fiberMonoWeight d m = k :=
    (fiberCompS_eq_self_iff d k H).mp (fiberCompS_idem d k H₀)
  let q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K :=
    ∑ m ∈ H.support, monomial (m - Finsupp.single v 1) (H.coeff m)
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  rw [← hH_mk, ← map_mul]
  congr 1
  conv_lhs => rw [H.as_sum]
  dsimp only [q]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmv : 1 ≤ m v := hv m (hH_hom m hm)
  have hadd : Finsupp.single v 1 + (m - Finsupp.single v 1) = m := by
    ext w
    by_cases hw : w = v
    · subst hw; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hw]
  rw [X, monomial_mul_monomial, one_mul, hadd]

/-- Every homogeneous element of negative degree in `GradedFiberQuot Q d c f` is divisible by
`x = Ideal.Quotient.mk _ (X (Sum.inl none))`. -/
theorem x_dvd_of_gradedComp_neg (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) {k : ℤ} (hk : k < 0) {b : GradedFiberQuot Q d c f}
    (hb : gradedComp Q d c f k b = b) :
    Ideal.Quotient.mk _ (X (Sum.inl none)) ∣ b :=
  var_dvd_of_gradedComp Q d c f (fun m hwm ↦ by
    simp only [fiberMonoWeight] at hwm
    have hnn : (0 : ℤ) ≤ (m (Sum.inr (Sum.inl ())) : ℤ) * d :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    omega) hb

/-- Every homogeneous element of positive degree in `GradedFiberQuot Q d c f` is divisible by
`y = Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))`. -/
theorem y_dvd_of_gradedComp_pos (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) {k : ℤ} (hk : 0 < k) {b : GradedFiberQuot Q d c f}
    (hb : gradedComp Q d c f k b = b) :
    Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ()))) ∣ b :=
  var_dvd_of_gradedComp Q d c f (fun m hwm ↦ by
    simp only [fiberMonoWeight] at hwm
    by_contra h0
    have hm0 : m (Sum.inr (Sum.inl ())) = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hwm
    omega) hb

/-- Every homogeneous element of `GradedFiberQuot Q d c f` whose degree is not divisible by `d`
is divisible by `x = Ideal.Quotient.mk _ (X (Sum.inl none))`. -/
theorem x_dvd_of_gradedComp_not_dvd (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) {k : ℤ} (hndvd : ¬ ((d : ℤ) ∣ k))
    {b : GradedFiberQuot Q d c f} (hb : gradedComp Q d c f k b = b) :
    Ideal.Quotient.mk _ (X (Sum.inl none)) ∣ b :=
  var_dvd_of_gradedComp Q d c f (fun m hwm ↦ by
    by_contra h0
    have hm0 : m (Sum.inl none) = 0 := by omega
    simp only [fiberMonoWeight, hm0, Nat.cast_zero, sub_zero] at hwm
    exact hndvd ⟨m (Sum.inr (Sum.inl ())), by linarith⟩) hb

/-- Every homogeneous element of degree `r * d` (`r : ℕ`, `1 ≤ d`) in `GradedFiberQuot Q d c f`
factors as `b₀ * y ^ r` with `b₀` homogeneous of degree `0`. -/
theorem exists_deg_zero_mul_y_pow_of_gradedComp (Q : MvPolynomial σ K) {d : ℕ} (hd : 1 ≤ d)
    (c : K) (f : MvPolynomial (Fin 2) K) (r : ℕ) {b : GradedFiberQuot Q d c f}
    (hb : gradedComp Q d c f ((r : ℤ) * d) b = b) :
    ∃ b₀ : GradedFiberQuot Q d c f,
      gradedComp Q d c f 0 b₀ = b₀ ∧
      b = b₀ * Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ()))) ^ r := by
  classical
  obtain ⟨H₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  let H := fiberCompS d ((r : ℤ) * d) H₀
  have hH_mk : Ideal.Quotient.mk _ H = Ideal.Quotient.mk _ H₀ := hb
  have hH_hom : ∀ m ∈ H.support, fiberMonoWeight d m = (r : ℤ) * d :=
    (fiberCompS_eq_self_iff d ((r : ℤ) * d) H).mp (fiberCompS_idem d ((r : ℤ) * d) H₀)
  let q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K :=
    ∑ m ∈ H.support, monomial (m - Finsupp.single (Sum.inr (Sum.inl ())) r) (H.coeff m)
  have hq_hom : fiberCompS d 0 q = q := by
    rw [fiberCompS_eq_self_iff]
    intro s hs
    have hcoeff_ne : q.coeff s ≠ 0 := mem_support_iff.mp hs
    dsimp only [q] at hcoeff_ne
    rw [coeff_sum] at hcoeff_ne
    obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    rw [coeff_monomial] at hterm
    have hseq : m - Finsupp.single (Sum.inr (Sum.inl ())) r = s := by
      by_contra hne; exact hterm (by simp [hne])
    have hwm := hH_hom m hm
    have hmr : r ≤ m (Sum.inr (Sum.inl ())) := by
      simp only [fiberMonoWeight] at hwm
      have : (r : ℤ) * d ≤ (m (Sum.inr (Sum.inl ())) : ℤ) * d := by omega
      have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
      have : (r : ℤ) ≤ m (Sum.inr (Sum.inl ())) := le_of_mul_le_mul_right this hdpos
      exact_mod_cast this
    rw [← hseq]
    simp only [fiberMonoWeight, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, Sum.inr_ne_inl, ↓reduceIte, Nat.sub_zero]
    rw [Nat.cast_sub hmr]
    simp only [fiberMonoWeight] at hwm
    linarith
  refine ⟨Ideal.Quotient.mk _ q, by rw [gradedComp_mk, hq_hom], ?_⟩
  rw [← hH_mk, ← map_pow, ← map_mul]
  congr 1
  conv_lhs => rw [H.as_sum]
  dsimp only [q]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwm := hH_hom m hm
  have hmr : r ≤ m (Sum.inr (Sum.inl ())) := by
    simp only [fiberMonoWeight] at hwm
    have : (r : ℤ) * d ≤ (m (Sum.inr (Sum.inl ())) : ℤ) * d := by omega
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
    have : (r : ℤ) ≤ m (Sum.inr (Sum.inl ())) := le_of_mul_le_mul_right this hdpos
    exact_mod_cast this
  have hadd : (m - Finsupp.single (Sum.inr (Sum.inl ())) r) +
      Finsupp.single (Sum.inr (Sum.inl ())) r = m := by
    ext v
    by_cases hv : v = Sum.inr (Sum.inl ())
    · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hv]
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hadd]

end FiberFamily

end MvPolynomial
