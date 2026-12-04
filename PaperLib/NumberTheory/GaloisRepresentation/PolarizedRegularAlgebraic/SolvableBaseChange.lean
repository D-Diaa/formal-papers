/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CompatibleSystemAssembly

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frobenius Power Laws and Finite-Extension Solvable Base-Change Patching

Under standard Lean axioms, this module develops the purely representation-theoretic and
polynomial-algebraic foundations for restricting and patching $\ell$-adic Galois representations
along finite Galois extensions $E' / E$ (Arthur–Clozel 1989; Clozel–Harris–Taylor 2008;
Chenevier–Harris 2013), cleanly separated from automorphic input:

1. **Frobenius power law**: `PaperLib.GaloisRep.charpolyRev_pow_of_charpolyRev_eq_prod`,
   `PaperLib.GaloisRep.trace_pow_of_charpolyRev_eq_prod`, and
   `PaperLib.GaloisRep.padic_frobenius_pow_charpolyRev_and_trace_of_satake`.
2. **Finite Galois restriction and conjugate self-intertwining**:
   `PaperLib.GaloisRep.galoisFixingSubgroup`, `PaperLib.GaloisRep.conjSubgroupRep`, and
   `PaperLib.GaloisRep.padic_galois_conj_intertwining`.
3. **Chebotarev trace and Brauer–Nesbitt semisimplification uniqueness on $H$**:
   `PaperLib.GaloisRep.dense_fixingSubgroup_arithFrobSet`,
   `PaperLib.GaloisRep.trace_eq_on_fixingSubgroup_of_inter_arithFrobSet`,
   `PaperLib.GaloisRep.semisimplification_equiv_on_fixingSubgroup_of_inter_arithFrobSet`, and
   `PaperLib.GaloisRep.exists_conj_gl_on_fixingSubgroup_of_semisimple`.
4. **Concrete sharpness realizations**:
   `PaperLib.GaloisRep.exists_frob_square_rank_two_shear_sharpness` and
   `PaperLib.GaloisRep.exists_dihedral_sign_restriction_sharpness`.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField Topology

namespace PaperLib

namespace GaloisRep

/-! ### 1. Frobenius Power and Inertia-Degree Characteristic Polynomial Law -/

section FrobeniusPowerLaw

/-- Substituting $P \in R[X]$ into `M.charpolyRev` equals $\det(1 - P \cdot M.\mathrm{map}\,C)$. -/
theorem charpolyRev_comp {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (P : R[X]) :
    M.charpolyRev.comp P =
      ((1 : Matrix (Fin n) (Fin n) R[X]) - P • M.map (C : R → R[X])).det := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom C P
  let B : Matrix (Fin n) (Fin n) R[X] :=
    (1 : Matrix (Fin n) (Fin n) R[X]) - (X : R[X]) • M.map (C : R → R[X])
  have hdet : φ B.det = (φ.mapMatrix B).det := RingHom.map_det φ B
  change φ B.det = ((1 : Matrix (Fin n) (Fin n) R[X]) - P • M.map (C : R → R[X])).det
  rw [hdet]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [B, φ, Polynomial.eval₂_sub, Polynomial.eval₂_mul]; ring
  · simp [B, hij, φ, Polynomial.eval₂_mul]; ring

/-- The reversed characteristic polynomial of the $n \times n$ identity matrix is $(1 - X)^n$. -/
@[simp, grind =]
theorem charpolyRev_one {R : Type*} [CommRing R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).charpolyRev = ∏ _ : Fin n, (1 - X : R[X]) := by
  have hmat : ((1 : Matrix (Fin n) (Fin n) R[X]) -
      (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R).map (C : R → R[X])) =
      Matrix.diagonal (fun _ : Fin n ↦ (1 - X : R[X])) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Matrix.charpolyRev, hmat, Matrix.det_diagonal]

/-- Precomposition with $X^f$ on $R[X]$ is injective whenever $f > 0$. -/
theorem comp_X_pow_injective {R : Type*} [Semiring R] {f : ℕ} (hf : 0 < f) :
    Function.Injective (fun P : R[X] ↦ P.comp (X ^ f)) := by
  have hcoeff : ∀ (P : R[X]) (k : ℕ), (P.comp (X ^ f)).coeff (k * f) = P.coeff k := by
    intro P k
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hterm : ∀ m : ℕ, (C (P.coeff m) * (X ^ f) ^ m).coeff (k * f) =
        if k = m then P.coeff m else 0 := by
      intro m
      rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkm : k = m
      · subst hkm
        simp [mul_comm]
      · have hne : ¬(k * f = f * m) := by
          rw [mul_comm f m]
          exact fun h ↦ hkm ((Nat.mul_left_inj hf.ne').mp h)
        simp [hkm, hne]
    simp_rw [hterm]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [hmk.symm]
      · intro hnot
        exact absurd hk hnot
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hk).symm
      · intro m hm
        have hkm : k ≠ m := fun heq ↦ hk (heq ▸ hm)
        simp [hkm]
  intro P Q hPQ
  dsimp only at hPQ
  ext k
  rw [← hcoeff P k, ← hcoeff Q k, hPQ]

private lemma list_prod_one_sub_C_inv_mul_X {K : Type*} [Field K] :
    ∀ (xs : List K), (∀ ω ∈ xs, ω ≠ 0) →
      (xs.map (fun ω ↦ (1 - C ω⁻¹ * X : K[X]))).prod =
        C (xs.map (fun ω ↦ -ω⁻¹)).prod * (xs.map (fun ω ↦ X - C ω)).prod
  | [], _ => by simp
  | ω :: tl, hxs => by
    have hω : ω ≠ 0 := hxs ω List.mem_cons_self
    have htl : ∀ u ∈ tl, u ≠ 0 := fun u hu ↦ hxs u (List.mem_cons_of_mem ω hu)
    have hlin : (1 - C ω⁻¹ * X : K[X]) = C (-ω⁻¹) * (X - C ω) := by
      calc
        (1 - C ω⁻¹ * X : K[X]) = C ω⁻¹ * C ω - C ω⁻¹ * X := by
          rw [← map_mul, inv_mul_cancel₀ hω, map_one]
        _ = C (-ω⁻¹) * (X - C ω) := by
          rw [map_neg]
          ring
    simp only [List.map_cons, List.prod_cons]
    rw [hlin, list_prod_one_sub_C_inv_mul_X tl htl, map_mul]
    ring

private lemma eval_zero_list_prod_one_sub_C_mul_X {R : Type*} [CommRing R] :
    ∀ (L : List R), Polynomial.eval 0 (L.map (fun ζ ↦ (1 - C ζ * X : R[X]))).prod = 1
  | [] => by simp
  | ζ :: tl => by
    simp [Polynomial.eval_mul, eval_zero_list_prod_one_sub_C_mul_X tl]

/-- Over any algebraically closed field $K$ (of arbitrary characteristic) and $f > 0$, the
polynomial $1 - X^f \in K[X]$ factors into a finite list product $\prod_{\zeta} (1 - \zeta X)$. -/
theorem exists_list_prod_one_sub_C_mul_X_eq_one_sub_X_pow {K : Type*} [Field K] [IsAlgClosed K]
    {f : ℕ} (hf : 0 < f) :
    ∃ L : List K, (L.map (fun ζ ↦ (1 - C ζ * X : K[X]))).prod = 1 - X ^ f := by
  let Q : K[X] := X ^ f - C 1
  have hmon : Q.Monic := Polynomial.monic_X_pow_sub_C 1 hf.ne'
  obtain ⟨ms, hms⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits Q)
  rw [hmon.leadingCoeff, map_one, one_mul] at hms
  obtain ⟨L₀, rfl⟩ := Quotient.exists_rep ms
  change Q = ((L₀.map (fun ω ↦ X - C ω) : List K[X]) : Multiset K[X]).prod at hms
  rw [Multiset.prod_coe] at hms
  have hQ_def : Q = X ^ f - 1 := by simp [Q]
  rw [hQ_def] at hms
  have hne0 : ∀ ω ∈ L₀, ω ≠ 0 := by
    intro ω hω h0
    subst h0
    have hev := congrArg (Polynomial.eval 0) hms
    have hlhs : Polynomial.eval 0 (X ^ f - 1 : K[X]) = -1 := by
      simp [zero_pow hf.ne']
    have hrhs : Polynomial.eval 0 (L₀.map (fun r ↦ (X - C r : K[X]))).prod = 0 := by
      rw [Polynomial.eval_list_prod, List.map_map]
      apply List.prod_eq_zero
      rw [List.mem_map]
      exact ⟨0, hω, by simp⟩
    rw [hlhs, hrhs] at hev
    exact neg_ne_zero.mpr one_ne_zero hev
  refine ⟨L₀.map (fun ω ↦ ω⁻¹), ?_⟩
  rw [List.map_map]
  have hrel := list_prod_one_sub_C_inv_mul_X L₀ hne0
  change (L₀.map (fun ω ↦ (1 - C ω⁻¹ * X : K[X]))).prod = 1 - X ^ f
  rw [hrel, ← hms]
  set c : K := (L₀.map (fun ω ↦ -ω⁻¹)).prod
  have hev0 : Polynomial.eval 0 (C c * (X ^ f - 1 : K[X])) = 1 := by
    rw [hms, ← hrel]
    have hmap : L₀.map (fun ω ↦ (1 - C ω⁻¹ * X : K[X])) =
        (L₀.map (fun ω ↦ ω⁻¹)).map (fun ζ ↦ (1 - C ζ * X : K[X])) := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact eval_zero_list_prod_one_sub_C_mul_X _
  have hc : c = -1 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, zero_pow hf.ne'] at hev0
    linear_combination -hev0
  rw [hc, map_neg, map_one]
  ring

private lemma det_list_prod {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (ms : List (Matrix (Fin n) (Fin n) R)), (ms.prod).det = (ms.map Matrix.det).prod
  | [] => by simp
  | A :: tl => by simp [Matrix.det_mul, det_list_prod tl]

private lemma list_prod_finset_prod_comm {α R ι : Type*} [CommRing R] (s : Finset ι) :
    ∀ (L : List α) (g : α → ι → R),
      (L.map (fun ζ ↦ ∏ j ∈ s, g ζ j)).prod = ∏ j ∈ s, (L.map (fun ζ ↦ g ζ j)).prod
  | [], _ => by simp
  | ζ :: tl, g => by
    simp only [List.map_cons, List.prod_cons]
    rw [list_prod_finset_prod_comm s tl g, ← Finset.prod_mul_distrib]

private lemma prod_one_sub_C_mul_X_comp {R ι : Type*} [CommRing R] (s : Finset ι)
    (b : ι → R) (P : R[X]) :
    (∏ j ∈ s, (1 - C (b j) * X)).comp P = ∏ j ∈ s, (1 - C (b j) * P) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom C P
  change φ (∏ j ∈ s, (1 - C (b j) * X)) = ∏ j ∈ s, (1 - C (b j) * P)
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [φ, Polynomial.eval₂_sub, Polynomial.eval₂_mul]

/-- **Frobenius Power / Inertia-Degree Reversed Characteristic Polynomial Law**: over any
algebraically closed field $K$ (including $\overline{\mathbb{Q}}_\ell$, $\mathbb{C}$, and
$\overline{\mathbb{Q}}$), if $M \in M_n(K)$ satisfies
$M.\mathrm{charpolyRev} = \prod_{j : \mathrm{Fin}\,n} (1 - \beta_j X)$, then for every $f \in
\mathbb{N}$, $(M^f).\mathrm{charpolyRev} = \prod_{j : \mathrm{Fin}\,n} (1 - \beta_j^f X)$. -/
theorem charpolyRev_pow_of_charpolyRev_eq_prod {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (β : Fin n → K) (f : ℕ)
    (hM : M.charpolyRev = ∏ j : Fin n, (1 - C (β j) * X)) :
    (M ^ f).charpolyRev = ∏ j : Fin n, (1 - C (β j ^ f) * X) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [pow_zero, charpolyRev_one]
    simp [pow_zero]
  · apply comp_X_pow_injective hf
    obtain ⟨L, hL⟩ := exists_list_prod_one_sub_C_mul_X_eq_one_sub_X_pow (K := K) hf
    let scalarMat : K →+* Matrix (Fin n) (Fin n) K[X] := (Matrix.scalar (Fin n)).comp C
    let MC : Matrix (Fin n) (Fin n) K[X] := M.map (C : K → K[X])
    let MfC : Matrix (Fin n) (Fin n) K[X] := (M ^ f).map (C : K → K[X])
    let I_mat : Matrix (Fin n) (Fin n) K[X] := 1
    let A : Matrix (Fin n) (Fin n) K[X] := (X : K[X]) • MC
    have hcomm : ∀ c : K, Commute (scalarMat c) A := fun c ↦
      Matrix.scalar_commute (C c) (fun r' ↦ mul_comm _ r') A
    let Φ : K[X] →+* Matrix (Fin n) (Fin n) K[X] := Polynomial.eval₂RingHom' scalarMat A hcomm
    have hΦ_X : Φ X = A := Polynomial.eval₂_X scalarMat A
    have hΦ_C : ∀ c : K, Φ (C c) = scalarMat c := fun c ↦ Polynomial.eval₂_C scalarMat A
    have hΦ_apply := congrArg Φ hL
    have hΦ_rhs : Φ (1 - X ^ f) = I_mat - (X ^ f : K[X]) • MfC := by
      have hApow : A ^ f = (X ^ f : K[X]) • MfC := by
        dsimp only [A, MC, MfC]
        rw [smul_pow]
        congr 1
        change ((C : K →+* K[X]).mapMatrix M) ^ f = (C : K →+* K[X]).mapMatrix (M ^ f)
        rw [← map_pow]
      rw [map_sub, map_one, map_pow, hΦ_X, hApow]
    have hΦ_factor : ∀ ζ : K, Φ (1 - C ζ * X) = I_mat - (C ζ * X) • MC := fun ζ ↦ by
      rw [map_sub, map_one, map_mul, hΦ_C, hΦ_X]
      congr 1; ext i j
      simp [scalarMat, A, MC, Matrix.scalar_apply, Matrix.diagonal_mul, mul_assoc]
    have hΦ_lhs : Φ (L.map (fun ζ ↦ (1 - C ζ * X : K[X]))).prod =
        (L.map (fun ζ ↦ I_mat - (C ζ * X) • MC)).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun ζ _ ↦ hΦ_factor ζ)
    rw [hΦ_lhs, hΦ_rhs] at hΦ_apply
    have hdet_eq := congrArg Matrix.det hΦ_apply
    rw [← charpolyRev_comp (M ^ f) (X ^ f), det_list_prod, List.map_map] at hdet_eq
    have hstep1 : (L.map ((Matrix.det ∘ fun ζ ↦ I_mat - (C ζ * X) • MC))).prod =
        (L.map (fun ζ ↦ M.charpolyRev.comp (C ζ * X))).prod := by
      refine congrArg List.prod (List.map_congr_left fun ζ _ ↦ ?_)
      exact (charpolyRev_comp M (C ζ * X)).symm
    rw [hstep1] at hdet_eq
    have hstep2 : (L.map (fun ζ ↦ M.charpolyRev.comp (C ζ * X))).prod =
        ∏ j : Fin n, (L.map (fun ζ ↦ (1 - C ζ * (C (β j) * X) : K[X]))).prod := by
      have hinner : ∀ ζ : K, M.charpolyRev.comp (C ζ * X) =
          ∏ j : Fin n, (1 - C ζ * (C (β j) * X) : K[X]) := by
        intro ζ
        rw [hM, prod_one_sub_C_mul_X_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hinner]
      exact list_prod_finset_prod_comm Finset.univ L (fun ζ j ↦ (1 - C ζ * (C (β j) * X) : K[X]))
    have hstep3 : ∏ j : Fin n, (L.map (fun ζ ↦ (1 - C ζ * (C (β j) * X) : K[X]))).prod =
        (∏ j : Fin n, (1 - C (β j ^ f) * X)).comp (X ^ f) := by
      rw [prod_one_sub_C_mul_X_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      let ψ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (C (β j) * X)
      have hψ := congrArg ψ hL
      have hψ_lhs : ψ (L.map (fun ζ ↦ (1 - C ζ * X : K[X]))).prod =
          (L.map (fun ζ ↦ (1 - C ζ * (C (β j) * X) : K[X]))).prod := by
        rw [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun ζ _ ↦ ?_)
        simp [ψ, Polynomial.eval₂_sub, Polynomial.eval₂_mul]
      have hψ_rhs : ψ (1 - X ^ f) = 1 - C (β j ^ f) * X ^ f := by
        simp [ψ, Polynomial.eval₂_sub, mul_pow, ← map_pow]
      rw [← hψ_lhs, hψ, hψ_rhs]
    exact hdet_eq.symm.trans (hstep2.trans hstep3)

private lemma coeff_one_prod_linear {R : Type*} [CommRing R] {n : ℕ} (γ : Fin n → R) :
    (∏ j : Fin n, (1 - C (γ j) * X)).coeff 1 = -∑ j : Fin n, γ j := by
  classical
  have h0 : ∀ s : Finset (Fin n), (∏ j ∈ s, (1 - C (γ j) * X)).coeff 0 = 1 := fun s ↦ by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp
  suffices ∀ s : Finset (Fin n), (∏ j ∈ s, (1 - C (γ j) * X)).coeff 1 = -∑ j ∈ s, γ j from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    set Pt : R[X] := ∏ j ∈ t, (1 - C (γ j) * X)
    have hexp : (1 - C (γ a) * X) * Pt = Pt - C (γ a) * (X * Pt) := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, h0 t,
      mul_one, ih]
    ring

/-- **Frobenius Power Trace Newton Sum Law**: over any algebraically closed field $K$, if
$M.\mathrm{charpolyRev} = \prod_{j : \mathrm{Fin}\,n} (1 - \beta_j X)$, then for every
$f \in \mathbb{N}$, $\mathrm{tr}(M^f) = \sum_{j : \mathrm{Fin}\,n} \beta_j^f$. -/
theorem trace_pow_of_charpolyRev_eq_prod {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (β : Fin n → K) (f : ℕ)
    (hM : M.charpolyRev = ∏ j : Fin n, (1 - C (β j) * X)) :
    (M ^ f).trace = ∑ j : Fin n, β j ^ f := by
  rw [trace_eq_neg_coeff_one_charpolyRev, charpolyRev_pow_of_charpolyRev_eq_prod M β f hM,
    coeff_one_prod_linear, neg_neg]

/-- Group-representation form of the Frobenius power reversed characteristic polynomial law for
`glRepresentation ρ`. -/
theorem projectiveCharpolyRev_pow_glRepresentation {G K : Type*} [Group G] [Field K]
    [IsAlgClosed K] {n : ℕ} (ρ : G →* GL (Fin n) K) (g : G) (β : Fin n → K) (f : ℕ)
    (hg : (glRepresentation ρ g).projectiveCharpolyRev = ∏ j : Fin n, (1 - C (β j) * X)) :
    (glRepresentation ρ (g ^ f)).projectiveCharpolyRev = ∏ j : Fin n, (1 - C (β j ^ f) * X) := by
  rw [projectiveCharpolyRev_glRepresentation] at hg ⊢
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact charpolyRev_pow_of_charpolyRev_eq_prod (ρ g : Matrix (Fin n) (Fin n) K) β f hg

/-- Group-representation form of the Frobenius power trace law for `glRepresentation ρ`. -/
theorem trace_pow_glRepresentation {G K : Type*} [Group G] [Field K] [IsAlgClosed K] {n : ℕ}
    (ρ : G →* GL (Fin n) K) (g : G) (β : Fin n → K) (f : ℕ)
    (hg : (glRepresentation ρ g).projectiveCharpolyRev = ∏ j : Fin n, (1 - C (β j) * X)) :
    Matrix.trace (ρ (g ^ f) : Matrix (Fin n) (Fin n) K) = ∑ j : Fin n, β j ^ f := by
  rw [projectiveCharpolyRev_glRepresentation] at hg
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact trace_pow_of_charpolyRev_eq_prod (ρ g : Matrix (Fin n) (Fin n) K) β f hg

end FrobeniusPowerLaw

/-! ### 1b. $\overline{\mathbb{Q}}$-Rationality of Inertia-Degree Satake Powers -/

section SatakePowerRationality

/-- Whenever `AutomorphicForm.unramifiedSatakeInvPoly β` lifts to $\overline{\mathbb{Q}}[X]$ along
$i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$, every individual Satake eigenvalue $\beta_k$
lies in `i_inf.range`. -/
theorem forall_mem_range_of_unramifiedSatakeInvPoly_lifts {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    ∀ k : Fin n, β k ∈ i_inf.range := by
  obtain ⟨P, hP⟩ := hβ
  intro k
  by_cases hk0 : β k = 0
  · exact hk0 ▸ ⟨0, map_zero i_inf⟩
  · have hP0 : P ≠ 0 := by
      intro h0
      subst h0
      have hev := congrArg (Polynomial.eval 0) hP
      rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.map_zero, Polynomial.eval_zero,
        Polynomial.eval_prod] at hev
      simp at hev
    obtain ⟨ms, hms⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
    have hev_zero : Polynomial.eval (β k)⁻¹ (P.map i_inf) = 0 := by
      rw [hP, AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [mul_inv_cancel₀ hk0]
    rw [hms, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_multiset_prod, Multiset.map_map] at hev_zero
    have hlead : i_inf P.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff i_inf i_inf.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    have hprod0 : (ms.map (fun q : AlgebraicClosure ℚ ↦ (β k)⁻¹ - i_inf q)).prod = 0 := by
      rcases mul_eq_zero.mp hev_zero with h1 | h2
      · exact absurd h1 hlead
      · exact (by simpa using h2)
    obtain ⟨q, _, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have hinv_eq : i_inf q = (β k)⁻¹ := (sub_eq_zero.mp hq0).symm
    refine ⟨q⁻¹, ?_⟩
    rw [map_inv₀, hinv_eq, inv_inv]

/-- Whenever `unramifiedSatakeInvPoly β` lifts along $i_\infty$, so does the $f$-th power Satake
polynomial `unramifiedSatakeInvPoly (fun k ↦ β k ^ f)` for every inertia degree $f \in
\mathbb{N}$. -/
theorem exists_map_eq_unramifiedSatakeInvPoly_pow {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (f : ℕ) :
    ∃ Pf : (AlgebraicClosure ℚ)[X],
      Pf.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ β k ^ f) := by
  have hmem := forall_mem_range_of_unramifiedSatakeInvPoly_lifts i_inf hβ
  refine ⟨∏ k : Fin n, (1 - C (algebraicClosurePullback i_inf (β k) ^ f) * X), ?_⟩
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [apply_algebraicClosurePullback_of_mem_range (hmem k)]

/-- Explicit product formula for `satakeRationalPoly i_inf (fun k ↦ β k ^ f)` when
`unramifiedSatakeInvPoly β` lifts along $i_\infty$. -/
theorem satakeRationalPoly_pow_eq {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (f : ℕ) :
    satakeRationalPoly i_inf (fun k ↦ β k ^ f) =
      ∏ k : Fin n, (1 - C (algebraicClosurePullback i_inf (β k) ^ f) * X) := by
  have hmem := forall_mem_range_of_unramifiedSatakeInvPoly_lifts i_inf hβ
  have hfn : (fun k ↦ β k ^ f) =
      (fun k ↦ i_inf (algebraicClosurePullback i_inf (β k) ^ f)) := by
    funext k
    rw [map_pow, apply_algebraicClosurePullback_of_mem_range (hmem k)]
  rw [hfn, satakeRationalPoly_comp_apply]

/-- Explicit Newton-sum formula for `satakeRationalTrace i_inf (fun k ↦ β k ^ f)` when
`unramifiedSatakeInvPoly β` lifts along $i_\infty$. -/
theorem satakeRationalTrace_pow_eq {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (f : ℕ) :
    satakeRationalTrace i_inf (fun k ↦ β k ^ f) =
      ∑ k : Fin n, algebraicClosurePullback i_inf (β k) ^ f := by
  have hmem := forall_mem_range_of_unramifiedSatakeInvPoly_lifts i_inf hβ
  have hfn : (fun k ↦ β k ^ f) =
      (fun k ↦ i_inf (algebraicClosurePullback i_inf (β k) ^ f)) := by
    funext k
    rw [map_pow, apply_algebraicClosurePullback_of_mem_range (hmem k)]
  rw [hfn, satakeRationalTrace_comp_apply]

/-- **$\ell$-Adic Base-Change Inertia-Degree Frobenius Law**: if
$\rho(\mathrm{frob}_v) \in \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ matches
`(satakeRationalPoly i_inf β).map j` for an $i_\infty$-rational Satake tuple $\beta$, then for
every inertia degree $f \in \mathbb{N}$, $\rho(\mathrm{frob}_v^f)$ has reversed characteristic
polynomial `(satakeRationalPoly i_inf (fun k ↦ β k ^ f)).map j` and trace
`j (satakeRationalTrace i_inf (fun k ↦ β k ^ f))`, completely independent of $(\ell, j)$. -/
theorem padic_frobenius_pow_charpolyRev_and_trace_of_satake (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type*} [Group G] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (ρ : G →* GL (Fin n) (PadicAlgCl ℓ)) (frob_v : G) (f : ℕ)
    (hchar : (glRepresentation ρ frob_v).projectiveCharpolyRev =
      (satakeRationalPoly i_inf β).map j) :
    (glRepresentation ρ (frob_v ^ f)).projectiveCharpolyRev =
        (satakeRationalPoly i_inf (fun k ↦ β k ^ f)).map j ∧
      Matrix.trace (ρ (frob_v ^ f) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        j (satakeRationalTrace i_inf (fun k ↦ β k ^ f)) := by
  let γ : Fin n → AlgebraicClosure ℚ := fun k ↦ algebraicClosurePullback i_inf (β k)
  have hpoly1 : satakeRationalPoly i_inf β = ∏ k : Fin n, (1 - C (γ k) * X) := by
    simpa [γ] using satakeRationalPoly_pow_eq i_inf hβ 1
  have hchar_prod : (glRepresentation ρ frob_v).projectiveCharpolyRev =
      ∏ k : Fin n, (1 - C (j (γ k)) * X) := by
    rw [hchar, hpoly1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  have hpow_poly := projectiveCharpolyRev_pow_glRepresentation ρ frob_v (fun k ↦ j (γ k)) f
    hchar_prod
  have hpow_rhs : ∏ k : Fin n, (1 - C (j (γ k) ^ f) * X) =
      (satakeRationalPoly i_inf (fun k ↦ β k ^ f)).map j := by
    rw [satakeRationalPoly_pow_eq i_inf hβ f, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [γ]
  have hpow_char : (glRepresentation ρ (frob_v ^ f)).projectiveCharpolyRev =
      (satakeRationalPoly i_inf (fun k ↦ β k ^ f)).map j :=
    hpow_poly.trans hpow_rhs
  refine ⟨hpow_char, ?_⟩
  have hpow_lift := exists_map_eq_unramifiedSatakeInvPoly_pow i_inf hβ f
  exact (padic_frobenius_trace_eq_map_satakeRationalTrace ℓ i_inf j
    (map_satakeRationalPoly_of_exists_map_eq hpow_lift) ρ (frob_v ^ f) hpow_char).2

end SatakePowerRationality

/-! ### 2. Finite Galois Extension Restriction and Conjugate Self-Intertwining -/

section ConjugateSelfIntertwining

/-- Restriction $\rho|_H = \rho \circ \iota_H$ of a matrix group representation $\rho : G \to
\mathrm{GL}_n(k)$ to a subgroup $H \le G$. -/
def restrictSubgroup {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) (ρ : G →* GL (Fin n) k) : H →* GL (Fin n) k :=
  ρ.comp H.subtype

/-- Pointwise evaluation of `restrictSubgroup H ρ`. -/
@[simp, grind =]
theorem restrictSubgroup_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) (ρ : G →* GL (Fin n) k) (h : H) :
    restrictSubgroup H ρ h = ρ (h : G) := by
  simp [restrictSubgroup]

/-- Conjugation automorphism $h \mapsto g h g^{-1}$ of a normal subgroup $H \trianglelefteq G$
induced by an element $g \in G$. -/
def normalConjAut {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal] (g : G) :
    H ≃* H where
  toFun h := ⟨g * (h : G) * g⁻¹, hN.conj_mem (h : G) h.2 g⟩
  invFun h := ⟨g⁻¹ * (h : G) * g, by simpa using hN.conj_mem (h : G) h.2 g⁻¹⟩
  left_inv h := Subtype.ext (by group)
  right_inv h := Subtype.ext (by group)
  map_mul' h₁ h₂ := Subtype.ext (by simp [mul_assoc])

/-- Coercion of `normalConjAut H g h` to the ambient group $G$. -/
@[simp, grind =]
theorem normalConjAut_apply_coe {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (g : G) (h : H) :
    ((normalConjAut H g h : H) : G) = g * (h : G) * g⁻¹ := by
  simp [normalConjAut]

/-- Outer $g$-conjugate $\tau^g(h) := \tau(g h g^{-1})$ of a representation
$\tau : H \to \mathrm{GL}_n(k)$ of a normal subgroup $H \trianglelefteq G$. -/
def conjSubgroupRep {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) [H.Normal] (g : G) (τ : H →* GL (Fin n) k) : H →* GL (Fin n) k :=
  τ.comp (normalConjAut H g).toMonoidHom

/-- Pointwise evaluation of `conjSubgroupRep H g τ`. -/
@[simp, grind =]
theorem conjSubgroupRep_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) [H.Normal] (g : G) (τ : H →* GL (Fin n) k) (h : H) :
    conjSubgroupRep H g τ h = τ (normalConjAut H g h) := by
  simp [conjSubgroupRep]

/-- Explicit matrix conjugation law $\rho(g h g^{-1}) = \rho(g)\rho(h)\rho(g)^{-1}$ for any
subgroup $H \le G$. -/
theorem apply_conj_eq_mul_inv_of_normal {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) (ρ : G →* GL (Fin n) k) (g : G) (h : H) :
    ρ (g * (h : G) * g⁻¹) = ρ g * ρ (h : G) * (ρ g)⁻¹ := by
  simp [map_mul, map_inv]

/-- Explicit $\mathrm{GL}_n(k)$ self-intertwining of `ρ.comp H.subtype` with its $g$-conjugate
`conjSubgroupRep H g (ρ.comp H.subtype)` via the matrix $\rho(g) \in \mathrm{GL}_n(k)$. -/
theorem conjSubgroupRep_restrict_intertwined {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) [H.Normal] (ρ : G →* GL (Fin n) k) (g : G) (h : H) :
    ρ g * (ρ.comp H.subtype) h * (ρ g)⁻¹ = conjSubgroupRep H g (ρ.comp H.subtype) h := by
  simp [conjSubgroupRep, map_mul, map_inv]

/-- Module-level $H$-equivariant isomorphism $(\rho|_H)^g \cong \rho|_H$ for any normal subgroup
$H \trianglelefteq G$ and $g \in G$. -/
theorem nonempty_equiv_conjSubgroupRep_restrict {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (H : Subgroup G) [H.Normal] (ρ : G →* GL (Fin n) k) (g : G) :
    Nonempty ((glRepresentation (conjSubgroupRep H g (ρ.comp H.subtype))).Equiv
      (glRepresentation (ρ.comp H.subtype))) := by
  rw [nonempty_equiv_glRepresentation_iff_exists_conj_gl]
  refine ⟨(ρ g)⁻¹, fun h ↦ ?_⟩
  rw [inv_inv, ← conjSubgroupRep_restrict_intertwined H ρ g h]
  group

/-- Fixing subgroup $\mathrm{Gal}(\overline{E} / E') \le \mathrm{Gal}(\overline{E} / E)$ of a
finite Galois intermediate extension $E' / E$, typed as a subgroup of `Field.absoluteGaloisGroup E`
so it inherits the Krull subspace topology automatically. -/
abbrev galoisFixingSubgroup {E : Type*} [Field E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E)) :
    Subgroup (Field.absoluteGaloisGroup E) :=
  E'.toIntermediateField.fixingSubgroup

/-- Normality of `galoisFixingSubgroup E'` inside `Field.absoluteGaloisGroup E`. -/
instance instNormalGaloisFixingSubgroup {E : Type*} [Field E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E)) :
    (galoisFixingSubgroup E').Normal :=
  inferInstanceAs E'.fixingSubgroup.Normal

/-- For any finite Galois intermediate extension $E' / E$ inside $\overline{E}$, the fixing
subgroup `galoisFixingSubgroup E'` is open in `Field.absoluteGaloisGroup E`. -/
theorem isOpen_fixingSubgroup_finiteGalois {E : Type*} [Field E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E)) :
    IsOpen (galoisFixingSubgroup E' : Set (Field.absoluteGaloisGroup E)) :=
  IntermediateField.fixingSubgroup_isOpen E'.toIntermediateField

/-- **Finite-Extension Base-Change Conjugation Self-Intertwining (`E' / E`)**: for any finite
Galois intermediate extension `E' : FiniteGaloisIntermediateField E (AlgebraicClosure E)`, letting
`H := galoisFixingSubgroup E'` (`= E'.toIntermediateField.fixingSubgroup`), and any $\ell$-adic
Galois representation $\rho : \mathrm{Gal}(\overline{E} / E) \to
\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ and $g \in \mathrm{Gal}(\overline{E} / E)$, $\rho(g)$
explicitly conjugates $\rho|_H$ onto $(\rho|_H)^g$, inducing an $H$-equivariant isomorphism
$(\rho \circ H.\mathrm{subtype})^g \cong \rho \circ H.\mathrm{subtype}$ and preserving all traces
on $H$. -/
theorem padic_galois_conj_intertwining {E : Type*} [Field E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ))
    (g : Field.absoluteGaloisGroup E) :
    let H := galoisFixingSubgroup E'
    (∀ h : H, ρ (g * (h : Field.absoluteGaloisGroup E) * g⁻¹) =
      ρ g * ρ (h : Field.absoluteGaloisGroup E) * (ρ g)⁻¹) ∧
    (∀ h : H, ρ g * (ρ.comp H.subtype) h * (ρ g)⁻¹ =
      conjSubgroupRep H g (ρ.comp H.subtype) h) ∧
    Nonempty ((glRepresentation (conjSubgroupRep H g (ρ.comp H.subtype))).Equiv
      (glRepresentation (ρ.comp H.subtype))) ∧
    (∀ h : H,
      Matrix.trace (conjSubgroupRep H g (ρ.comp H.subtype) h :
        Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace ((ρ.comp H.subtype) h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by
  intro H
  refine ⟨apply_conj_eq_mul_inv_of_normal H ρ g,
    conjSubgroupRep_restrict_intertwined H ρ g,
    nonempty_equiv_conjSubgroupRep_restrict H ρ g, fun h ↦ ?_⟩
  rw [← conjSubgroupRep_restrict_intertwined H ρ g h, Units.val_mul, Units.val_mul,
    Matrix.trace_mul_comm]
  have hmul1 : ((ρ g)⁻¹ : GL (Fin n) (PadicAlgCl ℓ)).val *
      ((ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) *
        ((ρ.comp H.subtype) h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) =
      ((ρ.comp H.subtype) h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hmul1]

end ConjugateSelfIntertwining

/-! ### 3. Open-Subgroup Chebotarev Density and Trace / Semisimplification Patching on $H$ -/

section ChebotarevSubgroupPatching

/-- If $U$ is open in $X$ and $D$ is dense in $X$, then the preimage $\{u : U \mid u \in D\}$ is
dense in the subspace $U$. -/
theorem dense_preimage_subtype_of_isOpen {X : Type*} [TopologicalSpace X]
    {U D : Set X} (hU : IsOpen U) (hD : Dense D) :
    Dense ((Subtype.val : U → X) ⁻¹' D) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨u₀, hu₀⟩
  have himg_open : IsOpen ((Subtype.val : U → X) '' W) :=
    hU.isOpenMap_subtype_val W hW
  have himg_ne : ((Subtype.val : U → X) '' W).Nonempty := ⟨u₀.1, u₀, hu₀, rfl⟩
  obtain ⟨x, ⟨u, huW, rfl⟩, hxD⟩ := (dense_iff_inter_open.mp hD) _ himg_open himg_ne
  exact ⟨u, huW, hxD⟩

/-- **Chebotarev Density Inside Open Galois Subgroups**: for any number field $E$, finite Galois
intermediate extension `E' : FiniteGaloisIntermediateField E (AlgebraicClosure E)`, and finite set
$S$ of height-one primes of $\mathcal{O}_E$, the subset of `galoisFixingSubgroup E'` consisting of
arithmetic Frobenius elements of $E$ outside $S$ is dense in `galoisFixingSubgroup E'`. -/
theorem dense_fixingSubgroup_arithFrobSet {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) :
    Dense { h : galoisFixingSubgroup E' |
      (h : Field.absoluteGaloisGroup E) ∈ arithFrobSet E S } :=
  dense_preimage_subtype_of_isOpen (isOpen_fixingSubgroup_finiteGalois E')
    (dense_arithFrobSet_compl hS)

/-- **Chebotarev Trace Uniqueness for Intrinsic $H$-Representations**: any two continuous
representations $\tau_1, \tau_2 : H \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ on
$H := \mathrm{galoisFixingSubgroup}\,E'$ whose traces agree on all $h \in H$ lying in
`arithFrobSet E S` (for finite $S$) have equal traces across all of $H$. -/
theorem trace_eq_on_fixingSubgroup_of_subgroupReps {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    {τ₁ τ₂ : galoisFixingSubgroup E' →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun h : galoisFixingSubgroup E' ↦
      (τ₁ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun h : galoisFixingSubgroup E' ↦
      (τ₂ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (heq : ∀ h : galoisFixingSubgroup E',
      (h : Field.absoluteGaloisGroup E) ∈ arithFrobSet E S →
      Matrix.trace (τ₁ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (τ₂ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :
    ∀ h : galoisFixingSubgroup E',
      Matrix.trace (τ₁ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (τ₂ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) :=
  congrFun (Continuous.ext_on (dense_fixingSubgroup_arithFrobSet E' hS)
    (continuous_matrixTrace_of_continuous hcont₁)
    (continuous_matrixTrace_of_continuous hcont₂)
    fun h hh ↦ heq h hh)

/-- **Brauer–Nesbitt Semisimplification Uniqueness for Intrinsic $H$-Representations**: under the
hypotheses of `trace_eq_on_fixingSubgroup_of_subgroupReps`, any finite-dimensional
semisimplifications of `glRepresentation τ₁` and `glRepresentation τ₂` over `PadicAlgCl ℓ` are
$H$-equivariantly isomorphic. -/
theorem semisimplification_equiv_on_fixingSubgroup_of_subgroupReps
    {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    {τ₁ τ₂ : galoisFixingSubgroup E' →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun h : galoisFixingSubgroup E' ↦
      (τ₁ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun h : galoisFixingSubgroup E' ↦
      (τ₂ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (heq : ∀ h : galoisFixingSubgroup E',
      (h : Field.absoluteGaloisGroup E) ∈ arithFrobSet E S →
      Matrix.trace (τ₁ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (τ₂ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (PadicAlgCl ℓ) W₁]
    [FiniteDimensional (PadicAlgCl ℓ) W₁]
    [AddCommGroup W₂] [Module (PadicAlgCl ℓ) W₂]
    [FiniteDimensional (PadicAlgCl ℓ) W₂]
    {τ₁_ss : Representation (PadicAlgCl ℓ) (galoisFixingSubgroup E') W₁}
    {τ₂_ss : Representation (PadicAlgCl ℓ) (galoisFixingSubgroup E') W₂}
    (hss₁ : IsSemisimplificationOf (glRepresentation τ₁) τ₁_ss)
    (hss₂ : IsSemisimplificationOf (glRepresentation τ₂) τ₂_ss) :
    Nonempty (τ₁_ss.Equiv τ₂_ss) := by
  have _ : τ₁_ss.IsSemisimpleRepresentation := hss₁.1
  have _ : τ₂_ss.IsSemisimpleRepresentation := hss₂.1
  have htr := trace_eq_on_fixingSubgroup_of_subgroupReps E' ℓ hS hcont₁ hcont₂ heq
  have hchar : (glRepresentation τ₁).character = (glRepresentation τ₂).character := by
    ext h
    rw [character_glRepresentation, character_glRepresentation, htr h]
  exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation τ₁_ss τ₂_ss
    (hss₁.2.trans (hchar.trans hss₂.2.symm))

/-- **Chebotarev Trace Uniqueness on $H = \mathrm{Gal}(\overline{E} / E')$ from
$H \cap \mathrm{arithFrobSet}(E, S)$**: if two continuous representations
$\rho_1, \rho_2 : \mathrm{Gal}(\overline{E} / E) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$
agree in trace on `(galoisFixingSubgroup E' : Set _) ∩ arithFrobSet E S` for a finite place set
$S$, then their traces agree across all of `galoisFixingSubgroup E'`. -/
theorem trace_eq_on_fixingSubgroup_of_inter_arithFrobSet
    {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (heq : ∀ g ∈ (galoisFixingSubgroup E' : Set (Field.absoluteGaloisGroup E)) ∩
        arithFrobSet E S,
      Matrix.trace (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :
    ∀ h : galoisFixingSubgroup E',
      Matrix.trace (ρ₁ (h : Field.absoluteGaloisGroup E) :
        Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ₂ (h : Field.absoluteGaloisGroup E) :
        Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  let H := galoisFixingSubgroup E'
  exact trace_eq_on_fixingSubgroup_of_subgroupReps E' ℓ hS
    (τ₁ := ρ₁.comp H.subtype) (τ₂ := ρ₂.comp H.subtype)
    (hcont₁.comp continuous_subtype_val)
    (hcont₂.comp continuous_subtype_val)
    (fun h hh ↦ heq (h : Field.absoluteGaloisGroup E) ⟨h.2, hh⟩)

/-- **Brauer–Nesbitt Semisimplification Uniqueness on $H = \mathrm{Gal}(\overline{E} / E')$**: if
two continuous representations $\rho_1, \rho_2$ of $\mathrm{Gal}(\overline{E} / E)$ agree in trace
on `(galoisFixingSubgroup E' : Set _) ∩ arithFrobSet E S` for finite $S$, then any
finite-dimensional semisimplifications of `glRepresentation (ρ₁.comp H.subtype)` and
`glRepresentation (ρ₂.comp H.subtype)` on $H$ are $H$-equivariantly isomorphic. -/
theorem semisimplification_equiv_on_fixingSubgroup_of_inter_arithFrobSet
    {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (heq : ∀ g ∈ (galoisFixingSubgroup E' : Set (Field.absoluteGaloisGroup E)) ∩
        arithFrobSet E S,
      Matrix.trace (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (PadicAlgCl ℓ) W₁]
    [FiniteDimensional (PadicAlgCl ℓ) W₁]
    [AddCommGroup W₂] [Module (PadicAlgCl ℓ) W₂]
    [FiniteDimensional (PadicAlgCl ℓ) W₂]
    {ρ₁_H_ss : Representation (PadicAlgCl ℓ) (galoisFixingSubgroup E') W₁}
    {ρ₂_H_ss : Representation (PadicAlgCl ℓ) (galoisFixingSubgroup E') W₂}
    (hss₁ : IsSemisimplificationOf
      (glRepresentation (ρ₁.comp (galoisFixingSubgroup E').subtype)) ρ₁_H_ss)
    (hss₂ : IsSemisimplificationOf
      (glRepresentation (ρ₂.comp (galoisFixingSubgroup E').subtype)) ρ₂_H_ss) :
    Nonempty (ρ₁_H_ss.Equiv ρ₂_H_ss) :=
  semisimplification_equiv_on_fixingSubgroup_of_subgroupReps E' ℓ hS
    (hcont₁.comp continuous_subtype_val)
    (hcont₂.comp continuous_subtype_val)
    (fun h hh ↦ heq (h : Field.absoluteGaloisGroup E) ⟨h.2, hh⟩)
    hss₁ hss₂

/-- **$\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ Conjugacy Uniqueness on $H$ for Semisimple
Restrictions**: if $\rho_1, \rho_2$ are continuous on $\mathrm{Gal}(\overline{E} / E)$, semisimple
upon restriction to $H := \mathrm{galoisFixingSubgroup}\,E'$, and agree in trace on
$H \cap \mathrm{arithFrobSet}(E, S)$ for finite $S$, then $\rho_1|_H$ and $\rho_2|_H$ are
conjugate in $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$. -/
theorem exists_conj_gl_on_fixingSubgroup_of_semisimple
    {E : Type*} [Field E] [NumberField E]
    (E' : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun g : Field.absoluteGaloisGroup E ↦
      (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsemi₁ : Representation.IsSemisimpleRepresentation
      (glRepresentation (ρ₁.comp (galoisFixingSubgroup E').subtype)))
    (hsemi₂ : Representation.IsSemisimpleRepresentation
      (glRepresentation (ρ₂.comp (galoisFixingSubgroup E').subtype)))
    (heq : ∀ g ∈ (galoisFixingSubgroup E' : Set (Field.absoluteGaloisGroup E)) ∩
        arithFrobSet E S,
      Matrix.trace (ρ₁ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ₂ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :
    ∃ P : GL (Fin n) (PadicAlgCl ℓ),
      ∀ h : galoisFixingSubgroup E',
        P * ρ₁ (h : Field.absoluteGaloisGroup E) * P⁻¹ =
          ρ₂ (h : Field.absoluteGaloisGroup E) := by
  let H := galoisFixingSubgroup E'
  have _ := hsemi₁
  have _ := hsemi₂
  have hequiv := semisimplification_equiv_on_fixingSubgroup_of_inter_arithFrobSet E' ℓ hS
    hcont₁ hcont₂ heq (isSemisimplificationOf_self _) (isSemisimplificationOf_self _)
  exact (nonempty_equiv_glRepresentation_iff_exists_conj_gl
    (ρ₁.comp H.subtype) (ρ₂.comp H.subtype)).mp hequiv

end ChebotarevSubgroupPatching

/-! ### 4. Concrete Ground Witnesses -/

section Witnesses

/-- **Concrete $f = 2$ Rank-$2$ Eigenvalue-Squaring Witness**: over `PadicAlgCl ℓ`, the
non-diagonal shear matrix $M = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}$ has
$M.\mathrm{charpolyRev} = (1 - X)(1 + X)$ and $\mathrm{tr}(M) = 0$, while its square $M^2$ has
$(M^2).\mathrm{charpolyRev} = (1 - 1^2 X)(1 - (-1)^2 X) = (1 - X)^2$ and
$\mathrm{tr}(M^2) = 2 \ne \mathrm{tr}(M)$. -/
theorem exists_frob_square_rank_two_shear_sharpness (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) (β : Fin 2 → PadicAlgCl ℓ),
      M 0 1 ≠ 0 ∧
      M.charpolyRev = ∏ j : Fin 2, (1 - C (β j) * X) ∧
      (M ^ 2).charpolyRev = ∏ j : Fin 2, (1 - C (β j ^ 2) * X) ∧
      M.trace = 0 ∧
      (M ^ 2).trace = 2 ∧
      (M ^ 2).trace ≠ M.trace := by
  let M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := !![1, 1; 0, -1]
  let β : Fin 2 → PadicAlgCl ℓ := ![1, -1]
  have hchar : M.charpolyRev = ∏ j : Fin 2, (1 - C (β j) * X) := by
    rw [Matrix.charpolyRev, Matrix.det_fin_two, Fin.prod_univ_two]
    simp [M, β]
  have hpow := charpolyRev_pow_of_charpolyRev_eq_prod M β 2 hchar
  have htr1 : M.trace = 0 := by
    simp [M, Matrix.trace_fin_two]
  have htr2 : (M ^ 2).trace = 2 := by
    rw [trace_pow_of_charpolyRev_eq_prod M β 2 hchar, Fin.sum_univ_two]
    norm_num [β]
  refine ⟨M, β, by simp [M], hchar, hpow, htr1, htr2, ?_⟩
  rw [htr1, htr2]
  exact two_ne_zero

/-- **Concrete Non-Commuting Dihedral ($S_3 / A_3$) Conjugation & Sign-Restriction Witness**: for
the normal alternating subgroup $H = \ker(\mathrm{sign}) \trianglelefteq S_3 =
\mathrm{Perm}(\mathrm{Fin}\,3)$ over `PadicAlgCl ℓ`, there exist a permutation representation
$\rho : S_3 \to \mathrm{GL}_3(\overline{\mathbb{Q}}_\ell)$, a transposition $s \notin H$, a
$3$-cycle $c \in H$, and a sign character representation $\rho_{\mathrm{sign}} : S_3 \to
\mathrm{GL}_1(\overline{\mathbb{Q}}_\ell)$ such that:
1. $s c s^{-1} \ne c$ and $\rho(s c s^{-1}) \ne \rho(c)$ (non-commuting outer action on $H$),
2. $\rho(s c s^{-1}) = \rho(s)\rho(c)\rho(s)^{-1}$ and $(\rho|_H)^s \cong \rho|_H$,
3. $\mathrm{tr}(\rho_{\mathrm{sign}}(s)) \ne \mathrm{tr}(1(s))$ on $S_3$ while
   $\rho_{\mathrm{sign}}|_H = 1|_H$ on $H$. -/
theorem exists_dihedral_sign_restriction_sharpness (ℓ : ℕ) [Fact ℓ.Prime] :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker
    ∃ (ρ : Equiv.Perm (Fin 3) →* GL (Fin 3) (PadicAlgCl ℓ))
      (ρ_sign : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ))
      (s : Equiv.Perm (Fin 3)) (c : H),
      s ∉ H ∧
      s * (c : Equiv.Perm (Fin 3)) * s⁻¹ ≠ (c : Equiv.Perm (Fin 3)) ∧
      ρ (s * (c : Equiv.Perm (Fin 3)) * s⁻¹) ≠ ρ (c : Equiv.Perm (Fin 3)) ∧
      ρ (s * (c : Equiv.Perm (Fin 3)) * s⁻¹) =
        ρ s * ρ (c : Equiv.Perm (Fin 3)) * (ρ s)⁻¹ ∧
      Nonempty ((glRepresentation (conjSubgroupRep H s (ρ.comp H.subtype))).Equiv
        (glRepresentation (ρ.comp H.subtype))) ∧
      Matrix.trace (ρ_sign s : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) ≠
        Matrix.trace ((1 : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ)) s :
          Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) ∧
      ρ_sign.comp H.subtype =
        (1 : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ)).comp H.subtype := by
  intro H
  let permMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) (PadicAlgCl ℓ) :=
    Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3), permMat σ * permMat τ = permMat (σ * τ) := by
    intro σ τ
    ext i j
    simp [permMat, Matrix.mul_apply]
    by_cases h : i = σ (τ j) <;> simp [h]
  have hone : permMat 1 = 1 := by
    ext i j
    simp [permMat, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  let ρ : Equiv.Perm (Fin 3) →* GL (Fin 3) (PadicAlgCl ℓ) :=
    { toFun := fun σ ↦
        ⟨permMat σ, permMat σ⁻¹,
          by rw [hmul, mul_inv_cancel, hone],
          by rw [hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun σ τ ↦ Units.ext (hmul σ τ).symm }
  let signMat (u : ℤˣ) : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ) :=
    Matrix.of fun _ _ ↦ ((u : ℤ) : PadicAlgCl ℓ)
  have hsign_mul : ∀ u v : ℤˣ, signMat u * signMat v = signMat (u * v) := by
    intro u v
    ext i j
    fin_cases i
    fin_cases j
    simp [signMat, Matrix.mul_apply]
  have hsign_one : signMat 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [signMat]
  let signGL : ℤˣ →* GL (Fin 1) (PadicAlgCl ℓ) :=
    { toFun := fun u ↦
        ⟨signMat u, signMat u⁻¹,
          by rw [hsign_mul, mul_inv_cancel, hsign_one],
          by rw [hsign_mul, inv_mul_cancel, hsign_one]⟩
      map_one' := Units.ext hsign_one
      map_mul' := fun u v ↦ Units.ext (hsign_mul u v).symm }
  let ρ_sign : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ) :=
    signGL.comp Equiv.Perm.sign
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c_val : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
  have hc_mem : c_val ∈ H := by
    change Equiv.Perm.sign c_val = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  let c : H := ⟨c_val, hc_mem⟩
  have hs_not_H : s ∉ H := by
    change Equiv.Perm.sign s ≠ 1
    rw [hs_sign]
    decide
  have h0_ne : ((Equiv.swap (0 : Fin 3) 1 *
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) *
      (Equiv.swap (0 : Fin 3) 1)⁻¹ : Equiv.Perm (Fin 3)) 0) ≠
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) := by
    decide
  have hsc_ne : s * (c : Equiv.Perm (Fin 3)) * s⁻¹ ≠ (c : Equiv.Perm (Fin 3)) :=
    fun heq ↦ h0_ne (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) heq)
  have hρ_ne : ρ (s * (c : Equiv.Perm (Fin 3)) * s⁻¹) ≠ ρ (c : Equiv.Perm (Fin 3)) := by
    intro heq
    have hmat : permMat (s * c_val * s⁻¹) = permMat c_val := congrArg Units.val heq
    have hcol := congrArg
      (fun M : Matrix (Fin 3) (Fin 3) (PadicAlgCl ℓ) ↦ M ((s * c_val * s⁻¹) 0) 0) hmat
    have hlhs : permMat (s * c_val * s⁻¹) ((s * c_val * s⁻¹) 0) 0 = 1 := by
      simp [permMat]
    have hrhs : permMat c_val ((s * c_val * s⁻¹) 0) 0 = 0 := by
      change (if (s * c_val * s⁻¹) 0 = c_val 0 then (1 : PadicAlgCl ℓ) else 0) = 0
      split_ifs with h0
      · exact absurd h0 h0_ne
      · rfl
    rw [hlhs, hrhs] at hcol; exact one_ne_zero hcol
  have htr_sign : Matrix.trace (ρ_sign s : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) = -1 := by
    simp [ρ_sign, signGL, signMat, hs_sign, Matrix.trace]
  have htr_one : Matrix.trace ((1 : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ)) s :
      Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) = 1 := by simp [Matrix.trace]
  have htr_ne : Matrix.trace (ρ_sign s : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) ≠
      Matrix.trace ((1 : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ)) s :
        Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) := by
    rw [htr_sign, htr_one]; intro h
    exact two_ne_zero (by linear_combination -h : (2 : PadicAlgCl ℓ) = 0)
  have hrest_eq : ρ_sign.comp H.subtype =
      (1 : Equiv.Perm (Fin 3) →* GL (Fin 1) (PadicAlgCl ℓ)).comp H.subtype := by
    apply MonoidHom.ext; intro h
    change signGL (Equiv.Perm.sign (h : Equiv.Perm (Fin 3))) = 1
    rw [(h.2 : Equiv.Perm.sign (h : Equiv.Perm (Fin 3)) = 1), map_one]
  exact ⟨ρ, ρ_sign, s, c, hs_not_H, hsc_ne, hρ_ne,
    apply_conj_eq_mul_inv_of_normal H ρ s c,
    nonempty_equiv_conjSubgroupRep_restrict H ρ s,
    htr_ne, hrest_eq⟩

end Witnesses

end GaloisRep

end PaperLib
