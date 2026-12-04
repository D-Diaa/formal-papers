/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronFieldLift
public import Mathlib.RingTheory.AdicCompletion.Algebra

import Mathlib.RingTheory.Smooth.Flat

/-!
# Ring-Element Elkik Lifting, Local-to-Global, and Completion Reduction

This module builds on `Algebra.exists_smooth_factorization_of_elkik_D1` to establish ring-element
Elkik lifting over a reduced base, the master Noetherian induction criterion (`Algebra.FactorsMod`),
Zariski local-to-global reduction, and completion reduction for smooth factorizations.

## Main declarations

- `Algebra.exists_smooth_factorization_reduced_elkik`: Elkik lifting along `R → R ⧸ (r⁴)` for an
  arbitrary element `r ∈ R` over a reduced base `A`.
- `Algebra.FactorsMod`, `Algebra.factorsMod_def`, `Algebra.factorsMod_iff`,
  `Algebra.factorsMod_of_smooth`: the modulo-`J` smooth-factorization predicate and its basic API.
- `Algebra.hasSmoothFactorization_of_atPrime_or_factorsMod`: master Noetherian induction theorem
  over a reduced base ring `A`.
- `Algebra.hasSmoothFactorization_of_atPrime`: Zariski local-to-global theorem over a reduced
  base.
- `Algebra.hasSmoothFactorization_of_adicCompletion`: completion reduction over a reduced base.
- `Algebra.factorsMod_bot_rat`, `Algebra.not_factorsMod_bot_int_quot_two`: proved in Lean with
  standard axioms, nontrivial
  positive and negative witnesses for `Algebra.FactorsMod`.
-/

public section

universe u

open MvPolynomial

namespace Algebra

/-! ### 1. Ring-Element Elkik Lifting Over a Reduced Base -/

section ReducedElkikLift

private theorem pderiv_rename_eq_zero_of_notMem_range {R : Type*} [CommRing R]
    {σ τ : Type*} (f : σ → τ) (j : τ) (hj : j ∉ Set.range f)
    (p : MvPolynomial σ R) :
    MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne (fun h ↦ hj ⟨i, h⟩)]
    simp

/-- **Reduced-Base Ring-Element Elkik Lifting**:
Given a reduced base ring `A`, a denominator-cleared presentation `D = A[X] ⧸ (f, g) → R` with
`r = ψD (mk h)`, `r² · a = 0 → r · a = 0`, `J_f H ≡ h I (mod f)`, `h · g_l ∈ (f)`, `D_h` smooth
over `A`, and a smooth `A`-algebra factoring `D → R ⧸ (r⁴)`, then `D → R` factors through a
smooth `A`-algebra. -/
theorem exists_smooth_factorization_reduced_elkik {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] {n m t : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (g : Fin t → MvPolynomial (Fin n) A)
    (h : MvPolynomial (Fin n) A) (H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A))
    (ψD : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)) →ₐ[A] R)
    (hJH : ∀ i j : Fin m,
      (∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0) ∈
        Ideal.span (Set.range f))
    (hfg : ∀ l : Fin t, h * g l ∈ Ideal.span (Set.range f))
    (hDh_sm : Algebra.Smooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) h)))
    (hann : ∀ a : R,
      (ψD (Ideal.Quotient.mk _ h)) ^ 2 * a = 0 → ψD (Ideal.Quotient.mk _ h) * a = 0)
    (hmod : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (gC : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)) →ₐ[A] C)
      (ψC : C →ₐ[A] R ⧸ Ideal.span {(ψD (Ideal.Quotient.mk _ h)) ^ 4}),
      Algebra.Smooth A C ∧ ψC.comp gC = (Ideal.Quotient.mkₐ A _).comp ψD) :
    let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (gC : D →ₐ[A] C) (ψC : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψC.comp gC = ψD := by
  classical
  intro D
  let r : R := ψD (Ideal.Quotient.mk _ h)
  let Ir4 : Ideal R := Ideal.span {r ^ 4}
  -- Step 1: Replace `C` by a standard smooth `A`-algebra and unpack its presentation.
  obtain ⟨C₀, _, _, gC₀, ψC₀, hC₀_sm, hC₀_comp⟩ := hmod
  obtain ⟨C, _, _, g₁, ψC, hC_std, hψC_comp⟩ := exists_isStandardSmooth_factorization ψC₀
  let gC : D →ₐ[A] C := g₁.comp gC₀
  have hcomp : ψC.comp gC = (Ideal.Quotient.mkₐ A Ir4).comp ψD := by
    dsimp only [gC]
    rw [← AlgHom.comp_assoc, hψC_comp, hC₀_comp]
  obtain ⟨n₁, m₁, q, col, u_q, hcol, hu_q, ⟨eC⟩⟩ :=
    exists_standardSmooth_presentation (A := A) (C := C)
  let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
  let gDC : D →ₐ[A] Cpres := eC.symm.toAlgHom.comp gC
  let ψCR : Cpres →ₐ[A] R ⧸ Ir4 := ψC.comp eC.toAlgHom
  have hDC_comm : ψCR.comp gDC = (Ideal.Quotient.mkₐ A Ir4).comp ψD := by
    ext z
    simp only [ψCR, gDC, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact AlgHom.congr_fun hcomp z
  -- Step 2: Lift `Cpres → R ⧸ (r⁴)` and `D → Cpres`.
  have hy_ex (α : Fin n₁) : ∃ y : R,
      Ideal.Quotient.mk Ir4 y = ψCR (Ideal.Quotient.mk _ (X α)) :=
    Ideal.Quotient.mk_surjective _
  choose y hy using hy_ex
  have hψCR_eval (p : MvPolynomial (Fin n₁) A) :
      Ideal.Quotient.mk Ir4 (MvPolynomial.aeval y p) = ψCR (Ideal.Quotient.mk _ p) := by
    have h1 : (Ideal.Quotient.mkₐ A Ir4).comp (MvPolynomial.aeval y) =
        ψCR.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))) := by
      ext α
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact hy α
    exact AlgHom.congr_fun h1 p
  have hξ_ex (β : Fin m₁) : ∃ ξ : R, MvPolynomial.aeval y (q β) = r ^ 4 * ξ := by
    have h0 : Ideal.Quotient.mk Ir4 (MvPolynomial.aeval y (q β)) = 0 := by
      rw [hψCR_eval (q β), Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self β)), map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  choose ξ hξ using hξ_ex
  have hP₀_ex (k : Fin n) : ∃ p : MvPolynomial (Fin n₁) A,
      Ideal.Quotient.mk (Ideal.span (Set.range q)) p = gDC (Ideal.Quotient.mk _ (X k)) :=
    Ideal.Quotient.mk_surjective _
  choose P₀ hP₀ using hP₀_ex
  have hgDC_eval (p : MvPolynomial (Fin n) A) :
      Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.aeval P₀ p) =
        gDC (Ideal.Quotient.mk _ p) := by
    have h1 : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range q))).comp (MvPolynomial.aeval P₀) =
        gDC.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range f ∪ Set.range g))) := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact hP₀ k
    exact AlgHom.congr_fun h1 p
  have hw_ex (k : Fin n) : ∃ w : R,
      MvPolynomial.aeval y (P₀ k) + r ^ 4 * w = ψD (Ideal.Quotient.mk _ (X k)) := by
    have hdiff : Ideal.Quotient.mk Ir4 (ψD (Ideal.Quotient.mk _ (X k)) -
        MvPolynomial.aeval y (P₀ k)) = 0 := by
      rw [map_sub, hψCR_eval (P₀ k), hP₀ k, ← AlgHom.comp_apply, hDC_comm, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdiff)
    exact ⟨w, by linear_combination -hw⟩
  choose w hw using hw_ex
  let h₀ : MvPolynomial (Fin n₁) A := MvPolynomial.aeval P₀ h
  have hzh_ex : ∃ z_h : R, MvPolynomial.aeval y h₀ = r + r ^ 4 * z_h := by
    have hdiff : Ideal.Quotient.mk Ir4 (MvPolynomial.aeval y h₀ - r) = 0 := by
      rw [map_sub, hψCR_eval h₀, hgDC_eval h, ← AlgHom.comp_apply, hDC_comm, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, sub_self]
    obtain ⟨z_h, hz_h⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdiff)
    exact ⟨z_h, by linear_combination hz_h⟩
  obtain ⟨z_h, hz_h⟩ := hzh_ex
  -- Step 3: Build `D₁ = A[U, c, Ξ, Z_h] ⧸ (q(U) - c⁴ Ξ, h₀(U) - c - c⁴ Z_h)`.
  let Var₁ := (Fin n₁ ⊕ Unit) ⊕ (Fin m₁ ⊕ Unit)
  let Poly₁ := MvPolynomial Var₁ A
  let Rel₁ := Fin m₁ ⊕ Unit
  let renU : MvPolynomial (Fin n₁) A →ₐ[A] Poly₁ :=
    MvPolynomial.rename (Sum.inl ∘ Sum.inl)
  let X_c : Poly₁ := X (Sum.inl (Sum.inr ()))
  let Q : Rel₁ → Poly₁ := Sum.elim
    (fun β ↦ renU (q β) - X_c ^ 4 * X (Sum.inr (Sum.inl β)))
    (fun _ ↦ renU h₀ - X_c - X_c ^ 4 * X (Sum.inr (Sum.inr ())))
  let col₁ : Rel₁ → Var₁ := Sum.elim
    (fun j ↦ Sum.inl (Sum.inl (col j)))
    (fun _ ↦ Sum.inl (Sum.inr ()))
  have hcol₁ : Function.Injective col₁ := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [col₁, Sum.elim_inl] at hab
        exact congrArg Sum.inl (hcol (Sum.inl.inj (Sum.inl.inj hab)))
      | inr v =>
        simp only [col₁, Sum.elim_inl, Sum.elim_inr] at hab
        cases Sum.inl.inj hab
    | inr u =>
      cases b with
      | inl j =>
        simp only [col₁, Sum.elim_inl, Sum.elim_inr] at hab
        cases Sum.inl.inj hab
      | inr v =>
        cases u; cases v; rfl
  let I₁ : Ideal Poly₁ := Ideal.span (Set.range Q)
  let D₁ := Poly₁ ⧸ I₁
  let val₁ : Var₁ → R := Sum.elim (Sum.elim y (fun _ ↦ r)) (Sum.elim ξ (fun _ ↦ z_h))
  have hval₁_renU (p : MvPolynomial (Fin n₁) A) :
      MvPolynomial.aeval val₁ (renU p) = MvPolynomial.aeval y p := by
    have hcomp1 : (MvPolynomial.aeval val₁).comp renU = MvPolynomial.aeval y := by
      ext α; simp [renU, val₁]
    exact AlgHom.congr_fun hcomp1 p
  have hψ₁_ker : I₁ ≤ RingHom.ker (MvPolynomial.aeval val₁).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    cases i with
    | inl β =>
      dsimp only [Q, Sum.elim_inl, X_c]
      rw [map_sub, map_mul, map_pow, hval₁_renU, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [val₁, Sum.elim_inl, Sum.elim_inr]
      rw [hξ β, sub_self]
    | inr u =>
      dsimp only [Q, Sum.elim_inr, X_c]
      rw [map_sub, map_sub, map_mul, map_pow, hval₁_renU, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X]
      dsimp only [val₁, Sum.elim_inl, Sum.elim_inr]
      rw [hz_h]; ring
  let ψ₁ : D₁ →ₐ[A] R :=
    Ideal.Quotient.liftₐ I₁ (MvPolynomial.aeval val₁) fun p hp ↦ hψ₁_ker hp
  let c : D₁ := Ideal.Quotient.mk I₁ X_c
  have hψ₁_c : ψ₁ c = r := by
    change MvPolynomial.aeval val₁ X_c = r
    simp [X_c, val₁]
  -- Step 4: Smoothness of `(D₁)_{Δ₁}` and `Δ₁ ≡ -Δ_q (mod c)`.
  let J₁ : Matrix Rel₁ Rel₁ Poly₁ :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (col₁ j) (Q i)
  let Δ₁_poly : Poly₁ := J₁.det
  let Δ₁ : D₁ := Ideal.Quotient.mk I₁ Δ₁_poly
  have hD₁_Δ : Algebra.Smooth A (Localization.Away Δ₁) :=
    smooth_localizationAway_det_fintype Q col₁ hcol₁
  let Δ_q : MvPolynomial (Fin n₁) A :=
    Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i))
  have hΔ₁_mod : Δ₁_poly + renU Δ_q ∈ Ideal.span {X_c} := by
    let Ic : Ideal Poly₁ := Ideal.span {X_c}
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add]
    have hXc0 : Ideal.Quotient.mk Ic X_c = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hnot_xc : (Sum.inl (Sum.inr ()) : Var₁) ∉
        Set.range (Sum.inl ∘ Sum.inl : Fin n₁ → Var₁) := by
      rintro ⟨α, hα⟩; cases Sum.inl.inj hα
    let A₀ : Matrix (Fin m₁) (Fin m₁) (Poly₁ ⧸ Ic) :=
      Matrix.of fun i j ↦ Ideal.Quotient.mk Ic (renU (MvPolynomial.pderiv (col j) (q i)))
    let C₀ : Matrix Unit (Fin m₁) (Poly₁ ⧸ Ic) :=
      Matrix.of fun _ j ↦
        Ideal.Quotient.mk Ic (MvPolynomial.pderiv (col₁ (Sum.inl j)) (Q (Sum.inr ())))
    let D₀ : Matrix Unit Unit (Poly₁ ⧸ Ic) := Matrix.of fun _ _ ↦ -1
    have hmap_blocks :
        (Ideal.Quotient.mk Ic).mapMatrix J₁ = Matrix.fromBlocks A₀ 0 C₀ D₀ := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J₁, Matrix.of_apply,
            Matrix.fromBlocks_apply₁₁, A₀, Q, Sum.elim_inl, col₁]
          dsimp only [renU, X_c]
          rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
            MvPolynomial.pderiv_X]
          have hinj : Function.Injective (Sum.inl ∘ Sum.inl : Fin n₁ → Var₁) :=
            Sum.inl_injective.comp Sum.inl_injective
          have hren := MvPolynomial.pderiv_rename hinj (col j) (q i)
          change Ideal.Quotient.mk Ic
            (MvPolynomial.pderiv ((Sum.inl ∘ Sum.inl) (col j))
              (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (q i)) - _) = _
          rw [hren]
          rw [Pi.single_eq_of_ne (by simp),
            Pi.single_eq_of_ne (fun h ↦ by cases Sum.inl.inj h)]
          simp
        | inr u =>
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J₁, Matrix.of_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Q, Sum.elim_inl, Sum.elim_inr, col₁]
          have h1 : MvPolynomial.pderiv (Sum.inl (Sum.inr ()) : Var₁) (renU (q i)) = 0 :=
            pderiv_rename_eq_zero_of_notMem_range (Sum.inl ∘ Sum.inl) _ hnot_xc (q i)
          have hpd : MvPolynomial.pderiv (Sum.inl (Sum.inr ()) : Var₁)
              (renU (q i) - X_c ^ 4 * X (Sum.inr (Sum.inl i))) =
              -(X (Sum.inr (Sum.inl i)) * ((4 : Poly₁) * X_c ^ 3)) := by
            rw [map_sub, h1, zero_sub]
            dsimp only [X_c]
            rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
              MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by simp),
              smul_zero, zero_add, smul_eq_mul, mul_one]
            norm_num
          rw [hpd, map_neg, map_mul, map_mul, map_pow, hXc0, zero_pow (by omega),
            mul_zero, mul_zero, neg_zero]
      | inr u =>
        cases j with
        | inl j =>
          cases u
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J₁, Matrix.of_apply,
            Matrix.fromBlocks_apply₂₁, C₀]
        | inr v =>
          cases u; cases v
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J₁, Matrix.of_apply,
            Matrix.fromBlocks_apply₂₂, D₀, Q, Sum.elim_inr, col₁]
          have h1 : MvPolynomial.pderiv (Sum.inl (Sum.inr ()) : Var₁) (renU h₀) = 0 :=
            pderiv_rename_eq_zero_of_notMem_range (Sum.inl ∘ Sum.inl) _ hnot_xc h₀
          have hpd : MvPolynomial.pderiv (Sum.inl (Sum.inr ()) : Var₁)
              (renU h₀ - X_c - X_c ^ 4 * X (Sum.inr (Sum.inr ()))) =
              -1 - X (Sum.inr (Sum.inr ())) * ((4 : Poly₁) * X_c ^ 3) := by
            rw [map_sub, map_sub, h1, zero_sub]
            dsimp only [X_c]
            rw [MvPolynomial.pderiv_X, Derivation.leibniz, MvPolynomial.pderiv_pow,
              MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_eq_same,
              Pi.single_eq_of_ne (by simp), smul_zero, zero_add, smul_eq_mul, mul_one]
            norm_num
          rw [hpd, map_sub, map_neg, map_one, map_mul, map_mul, map_pow, hXc0,
            zero_pow (by omega), mul_zero, mul_zero, sub_zero]
    have hdet₁ : Ideal.Quotient.mk Ic Δ₁_poly = A₀.det * (-1) := by
      calc Ideal.Quotient.mk Ic Δ₁_poly
          = ((Ideal.Quotient.mk Ic).mapMatrix J₁).det := RingHom.map_det _ _
        _ = (Matrix.fromBlocks A₀ 0 C₀ D₀).det := by rw [hmap_blocks]
        _ = A₀.det * D₀.det := Matrix.det_fromBlocks_zero₁₂ A₀ C₀ D₀
        _ = A₀.det * (-1) := by rw [Matrix.det_unique D₀]; rfl
    have hdet_q : Ideal.Quotient.mk Ic (renU Δ_q) = A₀.det := by
      change ((Ideal.Quotient.mk Ic).comp renU.toRingHom) Δ_q = A₀.det
      rw [RingHom.map_det]
      rfl
    rw [hdet₁, hdet_q]
    ring
  -- Show `ψ₁ Δ₁ * (-ψ₁ (renU u_q)) ≡ 1 (mod r)`.
  have hΔ₁_unit : ∃ u v : R, u * ψ₁ Δ₁ + v * ψ₁ c = 1 := by
    have hq_mem_c (β : Fin m₁) :
        Ideal.Quotient.mk I₁ (renU (q β)) ∈ Ideal.span {c ^ 4} := by
      have h0 : Ideal.Quotient.mk I₁ (Q (Sum.inl β)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl β, rfl⟩)
      have heq : Ideal.Quotient.mk I₁ (renU (q β)) =
          c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr (Sum.inl β))) := by
        simp only [Q, Sum.elim_inl, map_sub, map_mul, map_pow] at h0
        exact sub_eq_zero.mp h0
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have huq_mem : Ideal.Quotient.mk I₁ (renU (u_q * Δ_q - 1)) ∈ Ideal.span {c} := by
      have h4 : Ideal.Quotient.mk I₁ (renU (u_q * Δ_q - 1)) ∈ Ideal.span {c ^ 4} := by
        refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
          (fun p₁ p₂ _ _ hp₁ hp₂ ↦ by
            rw [map_add, map_add]; exact Ideal.add_mem _ hp₁ hp₂)
          (fun a p _ hp ↦ by
            rw [smul_eq_mul, map_mul, map_mul]
            exact Ideal.mul_mem_left _ _ hp) hu_q
        obtain ⟨β, rfl⟩ := hp
        exact hq_mem_c β
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h4
      exact Ideal.mem_span_singleton.mpr ⟨c ^ 3 * b, by rw [hb]; ring⟩
    obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hΔ₁_mod
    obtain ⟨b₂, hb₂⟩ := Ideal.mem_span_singleton.mp huq_mem
    have hD₁_eq : (-Ideal.Quotient.mk I₁ (renU u_q)) * Δ₁ +
        (Ideal.Quotient.mk I₁ (renU u_q) * Ideal.Quotient.mk I₁ b₁ - b₂) * c = 1 := by
      have h1 : Δ₁ + Ideal.Quotient.mk I₁ (renU Δ_q) = c * Ideal.Quotient.mk I₁ b₁ := by
        have := congrArg (Ideal.Quotient.mk I₁) hb₁
        simpa [c, Δ₁] using this
      have h2 : Ideal.Quotient.mk I₁ (renU u_q) * Ideal.Quotient.mk I₁ (renU Δ_q) - 1 =
          c * b₂ := by
        simpa [map_sub, map_mul, map_one] using hb₂
      linear_combination -(Ideal.Quotient.mk I₁ (renU u_q)) * h1 + h2
    refine ⟨ψ₁ (-Ideal.Quotient.mk I₁ (renU u_q)),
      ψ₁ (Ideal.Quotient.mk I₁ (renU u_q) * Ideal.Quotient.mk I₁ b₁ - b₂), ?_⟩
    have := congrArg ψ₁ hD₁_eq
    simpa [map_add, map_mul, map_one] using this
  -- Step 5: Smoothness of `(D₁)_c ≃ₐ[A] Localization.Away (X (Sum.inr ()) : A[U, c])`.
  have hD₁_c : Algebra.Smooth A (Localization.Away c) := by
    let PolyUc := MvPolynomial (Fin n₁ ⊕ Unit) A
    let xc : PolyUc := X (Sum.inr ())
    let LUc := Localization.Away xc
    have hLUc_sm : Algebra.Smooth A LUc := by
      have : Algebra.Smooth PolyUc LUc := Algebra.Smooth.of_isLocalization_Away xc
      exact Algebra.Smooth.comp A PolyUc LUc
    have hxc_u : IsUnit (algebraMap PolyUc LUc xc) := IsLocalization.Away.algebraMap_isUnit xc
    let xcInv : LUc := ↑(hxc_u.unit⁻¹)
    have hxc_mul : algebraMap PolyUc LUc xc * xcInv = 1 := hxc_u.mul_val_inv
    let renUc : MvPolynomial (Fin n₁) A →ₐ[A] PolyUc := MvPolynomial.rename Sum.inl
    let valFwd : Var₁ → LUc := Sum.elim
      (fun v ↦ algebraMap PolyUc LUc (X v))
      (Sum.elim
        (fun β ↦ xcInv ^ 4 * algebraMap PolyUc LUc (renUc (q β)))
        (fun _ ↦ xcInv ^ 4 * (algebraMap PolyUc LUc (renUc h₀) - algebraMap PolyUc LUc xc)))
    have hfwd_renU (p : MvPolynomial (Fin n₁) A) :
        MvPolynomial.aeval valFwd (renU p) = algebraMap PolyUc LUc (renUc p) := by
      have h1 : (MvPolynomial.aeval valFwd).comp renU =
          (IsScalarTower.toAlgHom A PolyUc LUc).comp renUc := by
        ext α
        change MvPolynomial.aeval valFwd (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (X α)) =
          algebraMap PolyUc LUc (MvPolynomial.rename Sum.inl (X α))
        rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.rename_X]
        rfl
      exact AlgHom.congr_fun h1 p
    have hfwd_ker : I₁ ≤ RingHom.ker (MvPolynomial.aeval valFwd).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h4 : algebraMap PolyUc LUc xc ^ 4 * xcInv ^ 4 = 1 := by
        rw [← mul_pow, hxc_mul, one_pow]
      cases i with
      | inl β =>
        dsimp only [Q, Sum.elim_inl, X_c]
        rw [map_sub, map_mul, map_pow, hfwd_renU, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        dsimp only [valFwd, Sum.elim_inl, Sum.elim_inr]
        change algebraMap PolyUc LUc (renUc (q β)) -
          algebraMap PolyUc LUc xc ^ 4 * (xcInv ^ 4 * algebraMap PolyUc LUc (renUc (q β))) = 0
        rw [← mul_assoc, h4, one_mul, sub_self]
      | inr u =>
        dsimp only [Q, Sum.elim_inr, X_c]
        rw [map_sub, map_sub, map_mul, map_pow, hfwd_renU, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X]
        dsimp only [valFwd, Sum.elim_inl, Sum.elim_inr]
        change algebraMap PolyUc LUc (renUc h₀) - algebraMap PolyUc LUc xc -
          algebraMap PolyUc LUc xc ^ 4 *
            (xcInv ^ 4 * (algebraMap PolyUc LUc (renUc h₀) - algebraMap PolyUc LUc xc)) = 0
        rw [← mul_assoc, h4, one_mul, sub_self]
    let fwd₀ : D₁ →ₐ[A] LUc :=
      Ideal.Quotient.liftₐ I₁ (MvPolynomial.aeval valFwd) fun p hp ↦ hfwd_ker hp
    have hfwd₀_u : IsUnit (fwd₀ c) := by
      change IsUnit (MvPolynomial.aeval valFwd X_c)
      simp only [X_c, MvPolynomial.aeval_X, valFwd, Sum.elim_inl]
      exact hxc_u
    let fwd : Localization.Away c →ₐ[A] LUc := IsLocalization.Away.liftAlgHom c hfwd₀_u
    let bwdPoly : PolyUc →ₐ[A] Localization.Away c :=
      MvPolynomial.aeval (fun v : Fin n₁ ⊕ Unit ↦
        algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X (Sum.inl v))))
    have hbwd_u : IsUnit (bwdPoly xc) := by
      dsimp only [bwdPoly, xc]
      rw [MvPolynomial.aeval_X]
      exact IsLocalization.Away.algebraMap_isUnit c
    let bwd : LUc →ₐ[A] Localization.Away c := IsLocalization.Away.liftAlgHom xc hbwd_u
    have hfb : fwd.comp bwd = AlgHom.id A LUc := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers xc)
      apply MvPolynomial.ringHom_ext
      · intro a
        change fwd (bwd (algebraMap PolyUc LUc (MvPolynomial.C a))) =
          algebraMap PolyUc LUc (MvPolynomial.C a)
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply A PolyUc LUc,
          AlgHom.commutes, AlgHom.commutes]
      · intro v
        change fwd (bwd (algebraMap PolyUc LUc (X v))) = algebraMap PolyUc LUc (X v)
        have h1 : bwd (algebraMap PolyUc LUc (X v)) = bwdPoly (X v) :=
          IsLocalization.lift_eq _ (X v)
        rw [h1]
        dsimp only [bwdPoly]
        rw [MvPolynomial.aeval_X]
        have h2 : fwd (algebraMap D₁ (Localization.Away c)
            (Ideal.Quotient.mk I₁ (X (Sum.inl v)))) =
            fwd₀ (Ideal.Quotient.mk I₁ (X (Sum.inl v))) := IsLocalization.lift_eq _ _
        rw [h2]
        change MvPolynomial.aeval valFwd (X (Sum.inl v)) = _
        simp [valFwd]
    have hbf : bwd.comp fwd = AlgHom.id A (Localization.Away c) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers c)
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change bwd (fwd (algebraMap D₁ (Localization.Away c) (algebraMap A D₁ a))) =
          algebraMap D₁ (Localization.Away c) (algebraMap A D₁ a)
        rw [← IsScalarTower.algebraMap_apply A D₁ (Localization.Away c),
          AlgHom.commutes, AlgHom.commutes]
      · intro v
        have hlift : fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))) =
            valFwd v := by
          have h1 : fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))) =
              fwd₀ (Ideal.Quotient.mk I₁ (X v)) := IsLocalization.lift_eq _ _
          rw [h1]
          change MvPolynomial.aeval valFwd (X v) = valFwd v
          exact MvPolynomial.aeval_X valFwd v
        change bwd (fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v)))) =
          algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))
        rw [hlift]
        have hbwd_ren (p : MvPolynomial (Fin n₁) A) :
            bwd (algebraMap PolyUc LUc (renUc p)) =
              algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (renU p)) := by
          have h1 : bwd (algebraMap PolyUc LUc (renUc p)) = bwdPoly (renUc p) :=
            IsLocalization.lift_eq _ _
          rw [h1]
          have hcomp2 : bwdPoly.comp renUc =
              (IsScalarTower.toAlgHom A D₁ (Localization.Away c)).comp
                ((Ideal.Quotient.mkₐ A I₁).comp renU) := by
            ext α
            change bwdPoly (MvPolynomial.rename Sum.inl (X α)) =
              algebraMap D₁ (Localization.Away c)
                (Ideal.Quotient.mk I₁ (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (X α)))
            rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
            exact MvPolynomial.aeval_X _ _
          exact AlgHom.congr_fun hcomp2 p
        have hbwd_xc : bwd (algebraMap PolyUc LUc xc) =
            algebraMap D₁ (Localization.Away c) c := by
          have h1 : bwd (algebraMap PolyUc LUc xc) = bwdPoly xc := IsLocalization.lift_eq _ _
          rw [h1]
          dsimp only [bwdPoly, xc, c, X_c]
          rw [MvPolynomial.aeval_X]
        have hbwd_inv : bwd xcInv * algebraMap D₁ (Localization.Away c) c = 1 := by
          rw [← hbwd_xc, ← map_mul, mul_comm xcInv, hxc_mul, map_one]
        cases v with
        | inl u =>
          dsimp only [valFwd, Sum.elim_inl]
          have h1 : bwd (algebraMap PolyUc LUc (X u)) = bwdPoly (X u) :=
            IsLocalization.lift_eq _ _
          rw [h1]
          dsimp only [bwdPoly]
          rw [MvPolynomial.aeval_X]
        | inr w =>
          have hcu4 : IsUnit (algebraMap D₁ (Localization.Away c) c ^ 4) :=
            (IsLocalization.Away.algebraMap_isUnit c).pow 4
          apply hcu4.mul_left_cancel
          cases w with
          | inl β =>
            dsimp only [valFwd, Sum.elim_inr, Sum.elim_inl]
            rw [map_mul, map_pow, hbwd_ren (q β), ← mul_assoc, ← mul_pow,
              mul_comm (algebraMap D₁ (Localization.Away c) c), hbwd_inv, one_pow, one_mul]
            have h0 : Ideal.Quotient.mk I₁ (Q (Sum.inl β)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl β, rfl⟩)
            have heq : Ideal.Quotient.mk I₁ (renU (q β)) =
                c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr (Sum.inl β))) := by
              simp only [Q, Sum.elim_inl, map_sub, map_mul, map_pow] at h0
              exact sub_eq_zero.mp h0
            rw [heq, map_mul, map_pow]
          | inr u =>
            cases u
            dsimp only [valFwd, Sum.elim_inr]
            rw [map_mul, map_pow, map_sub, hbwd_ren h₀, hbwd_xc, ← mul_assoc, ← mul_pow,
              mul_comm (algebraMap D₁ (Localization.Away c) c), hbwd_inv, one_pow, one_mul]
            have h0 : Ideal.Quotient.mk I₁ (Q (Sum.inr ())) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inr (), rfl⟩)
            have heq : Ideal.Quotient.mk I₁ (renU h₀) - c =
                c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr (Sum.inr ()))) := by
              simp only [Q, Sum.elim_inr, map_sub, map_mul, map_pow] at h0
              exact sub_eq_zero.mp h0
            rw [← map_sub, heq, map_mul, map_pow]
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom bwd fwd hbf hfb)
  -- Step 6: Check `f(P), g(P) ∈ (c⁴)` and `h(P) = c + c⁴ * Z_h`, then call Elkik D₁ assembly.
  let P : Fin n → D₁ := fun k ↦ Ideal.Quotient.mk I₁ (renU (P₀ k))
  have hP_eval (p : MvPolynomial (Fin n) A) :
      MvPolynomial.aeval P p = Ideal.Quotient.mk I₁ (renU (MvPolynomial.aeval P₀ p)) := by
    have h1 : MvPolynomial.aeval P =
        ((Ideal.Quotient.mkₐ A I₁).comp renU).comp (MvPolynomial.aeval P₀) := by
      ext k; simp [P]
    exact AlgHom.congr_fun h1 p
  have hq_c4 (p : MvPolynomial (Fin n₁) A) (hp : p ∈ Ideal.span (Set.range q)) :
      ∃ v : D₁, Ideal.Quotient.mk I₁ (renU p) = c ^ 4 * v := by
    have hmem : Ideal.Quotient.mk I₁ (renU p) ∈ Ideal.span {c ^ 4} := by
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, map_add]; exact Ideal.add_mem _ ha hb)
        (fun s z _ hz ↦ by
          rw [smul_eq_mul, map_mul, map_mul]
          exact Ideal.mul_mem_left _ _ hz) hp
      obtain ⟨β, rfl⟩ := hz
      have h0 : Ideal.Quotient.mk I₁ (Q (Sum.inl β)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl β, rfl⟩)
      have heq : Ideal.Quotient.mk I₁ (renU (q β)) =
          c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr (Sum.inl β))) := by
        simp only [Q, Sum.elim_inl, map_sub, map_mul, map_pow] at h0
        exact sub_eq_zero.mp h0
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact Ideal.mem_span_singleton.mp hmem
  have hvf_ex (j : Fin m) : ∃ v : D₁, MvPolynomial.aeval P (f j) = c ^ 4 * v := by
    rw [hP_eval (f j)]
    refine hq_c4 _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [hgDC_eval (f j), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl (Set.mem_range_self j))), map_zero]
  have hvg_ex (l : Fin t) : ∃ v : D₁, MvPolynomial.aeval P (g l) = c ^ 4 * v := by
    rw [hP_eval (g l)]
    refine hq_c4 _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [hgDC_eval (g l), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inr (Set.mem_range_self l))), map_zero]
  choose v_f hv_f using hvf_ex
  choose v_g hv_g using hvg_ex
  have hh_P : MvPolynomial.aeval P h =
      c + c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr (Sum.inr ()))) := by
    rw [hP_eval h]
    have h0 : Ideal.Quotient.mk I₁ (Q (Sum.inr ())) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inr (), rfl⟩)
    simp only [Q, Sum.elim_inr, map_sub, map_mul, map_pow] at h0
    change Ideal.Quotient.mk I₁ (renU h₀) = _
    linear_combination h0
  have hx_P (k : Fin n) : ψ₁ (P k) + (ψ₁ c) ^ 4 * w k = ψD (Ideal.Quotient.mk _ (X k)) := by
    rw [hψ₁_c]
    have h1 : ψ₁ (P k) = MvPolynomial.aeval y (P₀ k) := by
      change MvPolynomial.aeval val₁ (renU (P₀ k)) = MvPolynomial.aeval y (P₀ k)
      exact hval₁_renU (P₀ k)
    rw [h1]
    exact hw k
  have hann' : ∀ a : R, (ψ₁ c) ^ 2 * a = 0 → ψ₁ c * a = 0 := by
    rw [hψ₁_c]; exact hann
  exact exists_smooth_factorization_of_elkik_D1 ψ₁ c Δ₁ hD₁_Δ hD₁_c hΔ₁_unit f g h H ψD hψ₁_c
    hJH hfg hDh_sm P w v_f v_g _ hx_P hv_f hv_g hh_P hann'

end ReducedElkikLift

/-! ### 2. Local-to-Global and Completion Reduction over Reduced Rings -/

section LocalGlobalAndCompletion

/-- Every finitely presented `A`-algebra `B` mapping to `R` factors modulo `J` through a smooth
`A`-algebra. -/
def FactorsMod (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] (J : Ideal R) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (φ : B →ₐ[A] R),
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (g : B →ₐ[A] C) (ψ : C →ₐ[A] R ⧸ J),
      Algebra.Smooth A C ∧ ψ.comp g = (Ideal.Quotient.mkₐ A J).comp φ

/-- Definitional unfolding of `Algebra.FactorsMod`. -/
theorem factorsMod_def (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] (J : Ideal R) :
    FactorsMod A R J =
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
        (φ : B →ₐ[A] R),
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
          (g : B →ₐ[A] C) (ψ : C →ₐ[A] R ⧸ J),
          Algebra.Smooth A C ∧ ψ.comp g = (Ideal.Quotient.mkₐ A J).comp φ := by
  rfl

/-- Characterization of `Algebra.FactorsMod`. -/
@[grind =]
theorem factorsMod_iff (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] (J : Ideal R) :
    FactorsMod A R J ↔
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
        (φ : B →ₐ[A] R),
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
          (g : B →ₐ[A] C) (ψ : C →ₐ[A] R ⧸ J),
          Algebra.Smooth A C ∧ ψ.comp g = (Ideal.Quotient.mkₐ A J).comp φ :=
  Iff.rfl

/-- Every smooth `A`-algebra `R` satisfies `Algebra.FactorsMod A R J` for every ideal `J`. -/
theorem factorsMod_of_smooth {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.Smooth A R] (J : Ideal R) : FactorsMod A R J := fun _ _ _ _ φ ↦
  ⟨R, inferInstance, inferInstance, φ, Ideal.Quotient.mkₐ A J, inferInstance, rfl⟩

private theorem factorsMod_top {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] :
    FactorsMod A R ⊤ := by
  intro B _ _ _ φ
  let C := Localization.Away (0 : A)
  have hsubC : Subsingleton C := by
    refine subsingleton_of_zero_eq_one ?_
    have hu : IsUnit (0 : C) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (0 : A) : IsUnit (algebraMap A C 0))
    exact isUnit_zero_iff.mp hu
  have hsubR : Subsingleton (R ⧸ (⊤ : Ideal R)) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  let g : B →ₐ[A] C :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  let ψ : C →ₐ[A] R ⧸ (⊤ : Ideal R) :=
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨C, inferInstance, inferInstance, g, ψ, Algebra.Smooth.of_isLocalization_Away (0 : A),
    by ext x; exact Subsingleton.elim _ _⟩

private theorem exists_ann_stabilize {S : Type*} [CommRing S] [IsNoetherianRing S] (s : S) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → ∀ a : S, s ^ n * a = 0 → s ^ M * a = 0 := by
  let ann : ℕ →o Ideal S :=
    { toFun := fun n ↦
        { carrier := { a : S | s ^ n * a = 0 }
          add_mem' := fun ha hb ↦ by
            change s ^ n * (_ + _) = 0
            rw [mul_add, ha, hb, add_zero]
          zero_mem' := by change s ^ n * 0 = 0; rw [mul_zero]
          smul_mem' := fun r x hx ↦ by
            change s ^ n * (r * x) = 0
            rw [mul_left_comm, hx, mul_zero] }
      monotone' := fun m n hmn a ha ↦ by
        change s ^ n * a = 0
        rw [← Nat.add_sub_of_le hmn, pow_add, mul_comm (s ^ m), mul_assoc, ha, mul_zero] }
  obtain ⟨M₀, hM₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ann
  let M := max M₀ 1
  refine ⟨M, le_max_right _ _, fun n hn a ha ↦ ?_⟩
  have heq : ann n = ann M :=
    (hM₀ n (le_trans (le_max_left _ _) hn)).symm.trans (hM₀ M (le_max_left _ _))
  have hmem : a ∈ ann n := ha
  rw [heq] at hmem
  exact hmem

private noncomputable def localizationAwayPowEquiv {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (s : R) (M : ℕ) (hM : 1 ≤ M) :
    Localization.Away s ≃ₐ[A] Localization.Away (s ^ M) := by
  have hu₁ : IsUnit ((IsScalarTower.toAlgHom A R (Localization.Away (s ^ M))) s) := by
    have hpow : IsUnit (algebraMap R (Localization.Away (s ^ M)) s ^ M) := by
      rw [← map_pow]
      exact IsLocalization.Away.algebraMap_isUnit (s ^ M)
    exact (isUnit_pow_iff (Nat.ne_of_gt hM)).mp hpow
  have hu₂ : IsUnit ((IsScalarTower.toAlgHom A R (Localization.Away s)) (s ^ M)) := by
    change IsUnit (algebraMap R (Localization.Away s) (s ^ M))
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit s).pow M
  let fwd : Localization.Away s →ₐ[A] Localization.Away (s ^ M) :=
    IsLocalization.Away.liftAlgHom s hu₁
  let bwd : Localization.Away (s ^ M) →ₐ[A] Localization.Away s :=
    IsLocalization.Away.liftAlgHom (s ^ M) hu₂
  have hfb : fwd.comp bwd = AlgHom.id A (Localization.Away (s ^ M)) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (s ^ M))
    apply RingHom.ext; intro x
    have h1 : bwd (algebraMap R (Localization.Away (s ^ M)) x) =
        algebraMap R (Localization.Away s) x := IsLocalization.lift_eq _ _
    change fwd (bwd (algebraMap R (Localization.Away (s ^ M)) x)) = _
    rw [h1]
    exact IsLocalization.lift_eq _ _
  have hbf : bwd.comp fwd = AlgHom.id A (Localization.Away s) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext; intro x
    have h1 : fwd (algebraMap R (Localization.Away s) x) =
        algebraMap R (Localization.Away (s ^ M)) x := IsLocalization.lift_eq _ _
    change bwd (fwd (algebraMap R (Localization.Away s) x)) = _
    rw [h1]
    exact IsLocalization.lift_eq _ _
  exact AlgEquiv.ofAlgHom fwd bwd hfb hbf

/-- **Master Local-Global / Completion Reduction Theorem over a Reduced Base**:
If `A` is reduced, `R` is Noetherian, and for every proper ideal `J ≠ ⊤` of `R` either there is
a prime `q ≥ J` with `HasSmoothFactorization A (Localization.AtPrime q)` or `FactorsMod A R J`
already holds, then `HasSmoothFactorization A R`. -/
theorem hasSmoothFactorization_of_atPrime_or_factorsMod {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] [IsNoetherianRing R]
    (hstep : ∀ J : Ideal R, J ≠ ⊤ →
      (∃ (q : Ideal R) (_ : q.IsPrime),
        J ≤ q ∧ HasSmoothFactorization A (Localization.AtPrime q)) ∨
      FactorsMod A R J) :
    HasSmoothFactorization A R := by
  classical
  have hbot : FactorsMod A R ⊥ := by
    by_contra hnot
    obtain ⟨J, hJ_not, hJ_max⟩ :=
      set_has_maximal_iff_noetherian.mpr inferInstance { J : Ideal R | ¬ FactorsMod A R J }
        ⟨⊥, hnot⟩
    have hJ_ne_top : J ≠ ⊤ := fun htop ↦ hJ_not (htop ▸ factorsMod_top)
    rcases hstep J hJ_ne_top with ⟨q, hq_prime, hJq, hq_sm⟩ | hJ_yes
    · apply hJ_not
      intro B _ _ _ φ
      obtain ⟨s₀, hs₀_not, C₀, _, _, g₀, ψ₀, hC₀_sm, hψ₀_comp⟩ :=
        exists_away_factorization_of_atPrime φ q hq_sm
      let Rbar := R ⧸ J
      let πJ : R →ₐ[A] Rbar := Ideal.Quotient.mkₐ A J
      obtain ⟨M, hM1, hM_stab⟩ := exists_ann_stabilize (πJ s₀)
      let s : R := s₀ ^ M
      have hs_not : s ∉ q := fun hm ↦ hs₀_not (hq_prime.mem_of_pow_mem M hm)
      have hs_sm : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (gC : B →ₐ[A] C)
          (ψC : C →ₐ[A] Localization.Away s),
          Algebra.Smooth A C ∧
          ψC.comp gC = (IsScalarTower.toAlgHom A R (Localization.Away s)).comp φ := by
        let ePow := localizationAwayPowEquiv (A := R) s₀ M hM1
        refine ⟨C₀, inferInstance, inferInstance, g₀,
          (ePow.toAlgHom.restrictScalars A).comp ψ₀, hC₀_sm, ?_⟩
        rw [AlgHom.comp_assoc, hψ₀_comp]
        ext b
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
          IsScalarTower.coe_toAlgHom']
        exact ePow.commutes (φ b)
      obtain ⟨n, m, t, L, f, g, h, H, ιD, ψD, hψD_ιD, hψD_h, hJH, hfg, hDh_sm⟩ :=
        exists_denominator_cleared_presentation φ s hs_sm
      let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
      have hD_fp : Algebra.FinitePresentation A D :=
        Algebra.FinitePresentation.quotient
          (Submodule.fg_span ((Set.finite_range f).union (Set.finite_range g)))
      let r : R := s ^ L
      have hr_not : r ∉ q := fun hm ↦ hs_not (hq_prime.mem_of_pow_mem L hm)
      have hr4_not_J : r ^ 4 ∉ J := fun hmem ↦ hr_not (hq_prime.mem_of_pow_mem 4 (hJq hmem))
      let J' : Ideal R := J ⊔ Ideal.span {r ^ 4}
      have hJ_lt : J < J' := by
        refine lt_of_le_of_ne le_sup_left fun heq ↦ hr4_not_J ?_
        rw [heq]
        exact (le_sup_right : Ideal.span {r ^ 4} ≤ J') (Ideal.subset_span rfl)
      have hJ'_fac : FactorsMod A R J' := by
        by_contra hnot'
        exact hJ_max J' hnot' hJ_lt
      obtain ⟨C₁, _, _, g₁, ψ₁, hC₁_sm, hψ₁_comp⟩ := hJ'_fac D ψD
      -- Transfer `R ⧸ J' ≃ₐ[A] Rbar ⧸ Ideal.span {(πJ r) ^ 4}`.
      have hmap_span : (Ideal.span {r ^ 4}).map (Ideal.Quotient.mk J) =
          Ideal.span {(πJ r) ^ 4} := by
        rw [Ideal.map_span, Set.image_singleton, map_pow]
        rfl
      let eQuot : (R ⧸ J') ≃ₐ[A] (Rbar ⧸ Ideal.span {(πJ r) ^ 4}) :=
        (DoubleQuot.quotQuotEquivQuotSupₐ A J (Ideal.span {r ^ 4})).symm.trans
          (Ideal.quotientEquivAlgOfEq A hmap_span)
      let ψDbar : D →ₐ[A] Rbar := πJ.comp ψD
      have hψDbar_h : ψDbar (Ideal.Quotient.mk _ h) = πJ r := by
        simp only [ψDbar, AlgHom.comp_apply, hψD_h]
        rfl
      have hann_bar : ∀ a : Rbar,
          (ψDbar (Ideal.Quotient.mk _ h)) ^ 2 * a = 0 →
            ψDbar (Ideal.Quotient.mk _ h) * a = 0 := by
        rw [hψDbar_h]
        intro a ha
        cases L with
        | zero =>
          have hr1 : πJ r = 1 := by simp [r, s]
          rw [hr1] at ha ⊢
          simpa using ha
        | succ L' =>
          have hr_eq : πJ r = (πJ s₀) ^ (M * (L' + 1)) := by
            simp only [r, s, ← pow_mul, map_pow]
          rw [hr_eq] at ha ⊢
          have h2 : (πJ s₀) ^ (M * (L' + 1) * 2) * a = 0 := by
            rwa [pow_mul]
          have hM_le : M ≤ M * (L' + 1) * 2 := by
            calc M = M * 1 := (mul_one M).symm
              _ ≤ M * ((L' + 1) * 2) := Nat.mul_le_mul_left M (by omega)
              _ = M * (L' + 1) * 2 := (mul_assoc _ _ _).symm
          have hkill : (πJ s₀) ^ M * a = 0 := hM_stab _ hM_le a h2
          have hmul_eq : M * (L' + 1) = M * L' + M := by ring
          rw [hmul_eq, pow_add, mul_assoc, hkill, mul_zero]
      have hmod_bar : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
          (gC : D →ₐ[A] C)
          (ψC : C →ₐ[A] Rbar ⧸ Ideal.span {(ψDbar (Ideal.Quotient.mk _ h)) ^ 4}),
          Algebra.Smooth A C ∧ ψC.comp gC = (Ideal.Quotient.mkₐ A _).comp ψDbar := by
        have hEq : Ideal.span {(πJ r) ^ 4} =
            Ideal.span {(ψDbar (Ideal.Quotient.mk _ h)) ^ 4} := by rw [hψDbar_h]
        let eEq := Ideal.quotientEquivAlgOfEq A hEq
        refine ⟨C₁, inferInstance, inferInstance, g₁,
          (eEq.toAlgHom.comp eQuot.toAlgHom).comp ψ₁, hC₁_sm, ?_⟩
        rw [AlgHom.comp_assoc, hψ₁_comp]
        ext z
        simp only [AlgHom.comp_apply, eEq, eQuot, ψDbar, πJ]
        change Ideal.Quotient.mk _ (Ideal.Quotient.mk J (ψD z)) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk J (ψD z))
        rfl
      obtain ⟨C, _, _, gDC, ψC, hC_sm, hψC_comp⟩ :=
        exists_smooth_factorization_reduced_elkik f g h H ψDbar hJH hfg hDh_sm hann_bar hmod_bar
      refine ⟨C, inferInstance, inferInstance, gDC.comp ιD, ψC, hC_sm, ?_⟩
      rw [← AlgHom.comp_assoc, hψC_comp]
      change (πJ.comp ψD).comp ιD = πJ.comp φ
      rw [AlgHom.comp_assoc, hψD_ιD]
    · exact hJ_not hJ_yes
  intro B _ _ _ φ
  obtain ⟨C, _, _, g, ψ, hC_sm, hψ_comp⟩ := hbot B φ
  let eBot : (R ⧸ (⊥ : Ideal R)) ≃ₐ[A] R := AlgEquiv.quotientBot A R
  refine ⟨C, inferInstance, inferInstance, g, eBot.toAlgHom.comp ψ, hC_sm, ?_⟩
  rw [AlgHom.comp_assoc, hψ_comp]
  ext b
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk, eBot,
    AlgEquiv.quotientBot_mk]

/-- **Zariski Local-to-Global Theorem over a Reduced Base**:
If `A` is reduced, `R` is Noetherian, and `HasSmoothFactorization A (Localization.AtPrime q)`
holds for every prime ideal `q` of `R`, then `HasSmoothFactorization A R`. -/
theorem hasSmoothFactorization_of_atPrime {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] [IsNoetherianRing R]
    (hq : ∀ (q : Ideal R) [q.IsPrime], HasSmoothFactorization A (Localization.AtPrime q)) :
    HasSmoothFactorization A R := by
  refine hasSmoothFactorization_of_atPrime_or_factorsMod fun J hJ ↦ Or.inl ?_
  obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hJ
  exact ⟨m, hm_max.isPrime, hJm, hq m⟩

/-- **Completion Reduction Theorem over a Reduced Base**:
If `A` is reduced, `(R, 𝔪)` is a Noetherian local `A`-algebra, `HasSmoothFactorization A R̂`
holds for the `𝔪`-adic completion `R̂`, and `HasSmoothFactorization A R_q` holds for every
non-maximal prime `q ≠ 𝔪`, then `HasSmoothFactorization A R`. -/
theorem hasSmoothFactorization_of_adicCompletion {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] [IsNoetherianRing R] [IsLocalRing R]
    (hcomp : HasSmoothFactorization A (AdicCompletion (IsLocalRing.maximalIdeal R) R))
    (hnonmax : ∀ (q : Ideal R) [q.IsPrime],
      q ≠ IsLocalRing.maximalIdeal R → HasSmoothFactorization A (Localization.AtPrime q)) :
    HasSmoothFactorization A R := by
  classical
  refine hasSmoothFactorization_of_atPrime_or_factorsMod fun J hJ ↦ ?_
  let 𝔪 := IsLocalRing.maximalIdeal R
  by_cases hq_ex : ∃ (q : Ideal R) (_ : q.IsPrime), J ≤ q ∧ q ≠ 𝔪
  · obtain ⟨q, hqp, hJq, hq_ne⟩ := hq_ex
    exact Or.inl ⟨q, hqp, hJq, hnonmax q hq_ne⟩
  · right
    have hle_rad : 𝔪 ≤ J.radical := by
      rw [Ideal.radical_eq_sInf, le_sInf_iff]
      rintro q ⟨hJq, hqp⟩
      by_contra hnot
      have hne : q ≠ 𝔪 := fun heq ↦ hnot (heq ▸ le_rfl)
      exact hq_ex ⟨q, hqp, hJq, hne⟩
    obtain ⟨e, he⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian 𝔪)
    let π : AdicCompletion 𝔪 R →ₐ[A] R ⧸ J :=
      ((Ideal.Quotient.factorₐ R he).comp (AdicCompletion.evalₐ 𝔪 e)).restrictScalars A
    intro B _ _ _ φ
    let φhat : B →ₐ[A] AdicCompletion 𝔪 R :=
      (IsScalarTower.toAlgHom A R (AdicCompletion 𝔪 R)).comp φ
    obtain ⟨C, _, _, g, ψhat, hC_sm, hψhat_comp⟩ := hcomp B φhat
    refine ⟨C, inferInstance, inferInstance, g, π.comp ψhat, hC_sm, ?_⟩
    rw [AlgHom.comp_assoc, hψhat_comp]
    ext b
    simp only [AlgHom.comp_apply, φhat, IsScalarTower.coe_toAlgHom', π,
      AlgHom.coe_restrictScalars', Ideal.Quotient.mkₐ_eq_mk]
    change Ideal.Quotient.factor he
      (AdicCompletion.evalₐ 𝔪 e (AdicCompletion.of 𝔪 R (φ b))) =
      Ideal.Quotient.mk J (φ b)
    rw [AdicCompletion.evalₐ_of]
    rfl

end LocalGlobalAndCompletion

/-! ### 3. standard Lean axioms Nontrivial Witnesses for `Algebra.FactorsMod` -/

section FactorsModWitnesses

/-- Under standard Lean axioms, nontrivial positive witness: `ℚ` is nontrivial and satisfies
`Algebra.FactorsMod ℚ ℚ ⊥`. -/
theorem factorsMod_bot_rat : Nontrivial ℚ ∧ FactorsMod ℚ ℚ ⊥ :=
  have : Algebra.Smooth ℚ ℚ := {}
  ⟨inferInstance, factorsMod_of_smooth ⊥⟩

/-- Under standard Lean axioms, nontrivial negative witness: `ℤ ⧸ (2)` is nontrivial and does not
satisfy
`Algebra.FactorsMod ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊥`, since every smooth `ℤ`-algebra is flat over
`ℤ` and therefore has no nonzero `2`-torsion. -/
theorem not_factorsMod_bot_int_quot_two :
    Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧ ¬ FactorsMod ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊥ := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hne : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    omega
  have hnt : Nontrivial (ℤ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine ⟨hnt, fun hfac ↦ ?_⟩
  have hfp : Algebra.FinitePresentation ℤ (ℤ ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  obtain ⟨C, _, _, g, ψ, hsm, hcomp⟩ := hfac (ℤ ⧸ I) (AlgHom.id ℤ (ℤ ⧸ I))
  have : Algebra.Smooth ℤ C := hsm
  have hreg : IsSMulRegular C (algebraMap ℤ C 2) :=
    IsSMulRegular.of_flat (R := ℤ) (S := C) (x := (2 : ℤ))
      (fun a b h ↦ by simp only [smul_eq_mul] at h; omega)
  have h2_zero : algebraMap ℤ C 2 • (1 : C) = algebraMap ℤ C 2 • (0 : C) := by
    rw [smul_zero, smul_eq_mul, mul_one]
    have h1 : algebraMap ℤ (ℤ ⧸ I) 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    calc algebraMap ℤ C 2 = g (algebraMap ℤ (ℤ ⧸ I) 2) := (g.commutes 2).symm
      _ = g 0 := by rw [h1]
      _ = 0 := map_zero g
  have h10 : (1 : C) = 0 := hreg h2_zero
  have hq10 : (1 : (ℤ ⧸ I) ⧸ (⊥ : Ideal (ℤ ⧸ I))) = 0 := by
    calc (1 : (ℤ ⧸ I) ⧸ (⊥ : Ideal (ℤ ⧸ I)))
        = ((Ideal.Quotient.mkₐ ℤ (⊥ : Ideal (ℤ ⧸ I))).comp (AlgHom.id ℤ (ℤ ⧸ I))) 1 := by simp
      _ = (ψ.comp g) 1 := (AlgHom.congr_fun hcomp 1).symm
      _ = ψ (g 1) := rfl
      _ = ψ 1 := by rw [map_one]
      _ = ψ 0 := by rw [h10]
      _ = 0 := map_zero ψ
  have hntq : Nontrivial ((ℤ ⧸ I) ⧸ (⊥ : Ideal (ℤ ⧸ I))) :=
    (AlgEquiv.quotientBot ℤ (ℤ ⧸ I)).symm.injective.nontrivial
  exact one_ne_zero hq10

end FactorsModWitnesses

end Algebra
