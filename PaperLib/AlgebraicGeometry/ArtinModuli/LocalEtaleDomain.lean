module

public import PaperLib.AlgebraicGeometry.ArtinModuli.GradedLeadingForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Local Étale Domain Criterion and Unit-Denominator Upgrade

Given a PID `A` with irreducible element `ϖ`, a DVR `B`, and a homomorphism `φ : A →+* B` with
`φ ϖ` irreducible in `B` and surjective residue map `A/(ϖ) → B/(φ ϖ)`, if `g : Fin h → A[X]`
vanishes at `y : Fin N → B` with Jacobian determinant `det(∂g_i/∂X_{σ j})(y)` a unit in `B`,
then the local ring `(A[X]/(g))_𝔭` at `𝔭 = ev_y⁻¹((φ ϖ))` is an integral domain. Consequently,
any generic localization relation `s₀ * ker(ev_y) ⊆ (g)` with `ev_y(s₀) ≠ 0` upgrades to a
unit-denominator relation `t * ker(ev_y) ⊆ (g)` with `IsUnit (ev_y t)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.isDomain_local_etale_of_newton`: abstract local-ring domain
  criterion for the localization of `A[X]/(g)` at `(C ϖ, X_j)` under a nonvanishing Jacobian
  minor modulo `ϖ`.
* `TauCeti.AlgebraicGeometry.exists_unit_mul_mem_span_of_jacobian_unit`: upgrades a generic
  localization denominator `s₀` with `ev_y(s₀) ≠ 0` to a unit denominator `t` with
  `IsUnit (ev_y t)`.
-/

universe u

open MvPolynomial

namespace TauCeti.AlgebraicGeometry

section NewtonLifting

/-- Explicit Hensel–Newton lifting modulo `M ^ n` for a maximal ideal `M` of a commutative ring
`R`: if `G : Fin h → R[Y_0, ..., Y_{h-1}]` satisfies `G_i(0) ∈ M` and `det(∂G_i/∂Y_j)(0) ∉ M`,
then for every `n ≥ 1` there exists `a : Fin h → R` with `a_j ∈ M` and `G_i(a) ∈ M ^ n`. -/
private lemma exists_newton_lift_mod_pow
    {R : Type*} [CommRing R] {M : Ideal R} (hM : M.IsMaximal)
    {h : ℕ} (G : Fin h → MvPolynomial (Fin h) R)
    (hG0 : ∀ i : Fin h, aeval (0 : Fin h → R) (G i) ∈ M)
    (hdet0 : (Matrix.of fun i j : Fin h ↦ aeval (0 : Fin h → R) (pderiv j (G i))).det ∉ M)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ a : Fin h → R, (∀ j : Fin h, a j ∈ M) ∧ (∀ i : Fin h, aeval a (G i) ∈ M ^ n) := by
  classical
  have hcongr_M : ∀ (a : Fin h → R), (∀ j, a j ∈ M) →
      ∀ P : MvPolynomial (Fin h) R, aeval a P - aeval (0 : Fin h → R) P ∈ M := by
    intro a ha P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ hp₁ hp₂ =>
      have : aeval a (p₁ + p₂) - aeval (0 : Fin h → R) (p₁ + p₂) =
          (aeval a p₁ - aeval 0 p₁) + (aeval a p₂ - aeval 0 p₂) := by simp [map_add]; ring
      rw [this]; exact Ideal.add_mem M hp₁ hp₂
    | mul_X p k _ =>
      have : aeval a (p * X k) - aeval (0 : Fin h → R) (p * X k) = aeval a p * a k := by
        simp [map_mul, aeval_X]
      rw [this]; exact Ideal.mul_mem_left M _ (ha k)
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨0, fun _ ↦ M.zero_mem, fun i ↦ by simpa using hG0 i⟩
  | succ m hm ih =>
    obtain ⟨a, ha_mem, hGa_mem⟩ := ih
    let J : Matrix (Fin h) (Fin h) R := Matrix.of fun i j ↦ aeval a (pderiv j (G i))
    let J₀ : Matrix (Fin h) (Fin h) R := Matrix.of fun i j ↦ aeval (0 : Fin h → R) (pderiv j (G i))
    have hdet_congr : J.det - J₀.det ∈ M := by
      let πM : R →+* R ⧸ M := Ideal.Quotient.mk M
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        RingHom.map_det πM J, RingHom.map_det πM J₀]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J, J₀, Matrix.of_apply]
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hcongr_M a ha_mem (pderiv j (G i))
    have hdet_notM : J.det ∉ M := by
      intro hJM
      apply hdet0
      have : J₀.det = J.det - (J.det - J₀.det) := by ring
      rw [this]; exact M.sub_mem hJM hdet_congr
    obtain ⟨u, hu⟩ := exists_mul_sub_one_mem_pow_of_notMem_maximal hM hdet_notM (m + 1)
    let U : Matrix (Fin h) (Fin h) R := u • J.adjugate
    let v : Fin h → R := fun i ↦ aeval a (G i)
    let δ : Fin h → R := -(U.mulVec v)
    have hδ_mem : ∀ j : Fin h, δ j ∈ M ^ m := fun j ↦ by
      change -(∑ k : Fin h, U j k * v k) ∈ M ^ m
      exact (M ^ m).neg_mem (Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hGa_mem k))
    have hspanδ_sq : Ideal.span (Set.range δ) ^ 2 ≤ M ^ (m + 1) := by
      have hle : Ideal.span (Set.range δ) ≤ M ^ m := by
        rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hδ_mem j
      calc Ideal.span (Set.range δ) ^ 2
          ≤ (M ^ m) ^ 2 := by rw [sq, sq]; exact Ideal.mul_mono hle hle
        _ = M ^ (m * 2) := (pow_mul M m 2).symm
        _ ≤ M ^ (m + 1) := Ideal.pow_le_pow_right (by omega : m + 1 ≤ m * 2)
    refine ⟨a + δ, fun j ↦ M.add_mem (ha_mem j) (Ideal.pow_le_self (by omega) (hδ_mem j)), ?_⟩
    intro i
    have htaylor : aeval (a + δ) (G i) - v i - ∑ j : Fin h, J i j * δ j ∈ M ^ (m + 1) :=
      hspanδ_sq (aeval_add_sub_linear_mem_span_sq a δ (G i))
    have hlin_eq : v i + ∑ j : Fin h, J i j * δ j = (1 - u * J.det) * v i := by
      have hmul : J * U = (u * J.det) • (1 : Matrix (Fin h) (Fin h) R) := by
        dsimp [U]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm]
      have hmv : J.mulVec δ = -(u * J.det) • v := by
        dsimp [δ]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec,
          Matrix.one_mulVec, neg_smul]
      have hrow : ∑ j : Fin h, J i j * δ j = -(u * J.det) * v i := by
        have := congr_fun hmv i
        simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using this
      rw [hrow]; ring
    have hlin_mem : v i + ∑ j : Fin h, J i j * δ j ∈ M ^ (m + 1) := by
      rw [hlin_eq]
      have hneg : 1 - u * J.det ∈ M ^ (m + 1) := by
        have : 1 - u * J.det = -(u * J.det - 1) := by ring
        rw [this]; exact (M ^ (m + 1)).neg_mem hu
      exact Ideal.mul_mem_right _ _ hneg
    have hsplit : aeval (a + δ) (G i) =
        (aeval (a + δ) (G i) - v i - ∑ j : Fin h, J i j * δ j) +
        (v i + ∑ j : Fin h, J i j * δ j) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ htaylor hlin_mem

/-- The canonical maximal ideal `(C ϖ, X_i)` in `MvPolynomial ι A`. -/
private noncomputable abbrev origMaxIdeal {A : Type u} [CommRing A] (ϖ : A) (ι : Type*) :
    Ideal (MvPolynomial ι A) :=
  Ideal.span ({C ϖ} ∪ Set.range (X : ι → MvPolynomial ι A))

/-- Nakayama step: in the localization `R_loc` of `Q = A[X]/(g)` at `𝔭 = (C ϖ, X_j) Q`,
if `det(∂g_i/∂X_{σ j})(0) ∉ (ϖ)`, then `𝔪 = I₀.map toLocB`. -/
private lemma maximalIdeal_eq_map_other_of_jacobian_unit
    {A : Type u} [CommRing A]
    {ϖ : A} {N h : ℕ} (σ : Fin h ↪ Fin N)
    (g : Fin h → MvPolynomial (Fin N) A)
    (hg0 : ∀ i : Fin h, ϖ ∣ (g i).coeff 0)
    (hdet0 : ¬ (ϖ ∣ (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det))
    (hI_le : Ideal.span (Set.range g) ≤ origMaxIdeal ϖ (Fin N))
    (h𝔭_prime : ((origMaxIdeal ϖ (Fin N)).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime)
    (R_loc : Type u) [CommRing R_loc] [IsLocalRing R_loc] [IsNoetherianRing R_loc]
    [Algebra (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc]
    [IsLocalization ((origMaxIdeal ϖ (Fin N)).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).primeCompl R_loc] :
    let other := {ν : Fin N // ν ∉ Set.range σ}
    let toLocB : MvPolynomial other A →+* R_loc :=
      ((algebraMap (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc).comp
        (Ideal.Quotient.mk (Ideal.span (Set.range g)))).comp (rename Subtype.val).toRingHom
    IsLocalRing.maximalIdeal R_loc = (origMaxIdeal ϖ other).map toLocB := by
  classical
  intro other toLocB
  let I₀ : Ideal (MvPolynomial other A) := origMaxIdeal ϖ other
  let 𝔓 : Ideal (MvPolynomial (Fin N) A) := origMaxIdeal ϖ (Fin N)
  let I_g : Ideal (MvPolynomial (Fin N) A) := Ideal.span (Set.range g)
  let Q := MvPolynomial (Fin N) A ⧸ I_g
  let 𝔭 : Ideal Q := 𝔓.map (Ideal.Quotient.mk I_g)
  let 𝔪 : Ideal R_loc := IsLocalRing.maximalIdeal R_loc
  let toLocP : MvPolynomial (Fin N) A →+* R_loc :=
    (algebraMap Q R_loc).comp (Ideal.Quotient.mk I_g)
  have hmap_𝔪 : 𝔭.map (algebraMap Q R_loc) = 𝔪 :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R_loc
  have hcomap_𝔓 : Ideal.comap (Ideal.Quotient.mk I_g) 𝔭 = 𝔓 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    have hbot : Ideal.comap (Ideal.Quotient.mk I_g) ⊥ = I_g := Ideal.mk_ker
    rw [hbot, sup_eq_left.mpr hI_le]
  have htoLocP_𝔓 : ∀ f ∈ 𝔓, toLocP f ∈ 𝔪 := fun f hf ↦ by
    rw [← hmap_𝔪]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hf)
  apply le_antisymm
  · let K_mod : Ideal R_loc := I₀.map toLocB ⊔ 𝔪 • 𝔪
    have hX_other : ∀ ν : other, toLocP (X ν.1) ∈ K_mod := fun ν ↦ by
      have : toLocP (X ν.1) = toLocB (X ν) := by
        change algebraMap Q R_loc (Ideal.Quotient.mk I_g (X ν.1)) =
          algebraMap Q R_loc (Ideal.Quotient.mk I_g (rename Subtype.val (X ν)))
        rw [rename_X]
      rw [this]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨ν, rfl⟩)))
    have hX_σ : ∀ j : Fin h, toLocP (X (σ j)) ∈ K_mod := by
      let πK : R_loc →+* R_loc ⧸ K_mod := Ideal.Quotient.mk K_mod
      let M_R : Matrix (Fin h) (Fin h) R_loc :=
        Matrix.of fun i j ↦ toLocP (C ((pderiv (σ j) (g i)).coeff 0))
      have hdet_unit : IsUnit M_R.det := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        let dA : A := (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det
        have hMR_det : M_R.det = toLocP (C dA) := by
          change M_R.det = (toLocP.comp C) dA
          rw [RingHom.map_det (toLocP.comp C)]; rfl
        rw [hMR_det] at hmem
        have h𝔭_mem : Ideal.Quotient.mk I_g (C dA) ∈ 𝔭 :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff R_loc 𝔭 _).mp hmem
        have h𝔓_mem : C dA ∈ 𝔓 := by rw [← hcomap_𝔓]; exact h𝔭_mem
        exact hdet0 (by simpa using (mem_span_C_union_X_iff_dvd_coeff_zero (C dA)).mp h𝔓_mem)
      let vX : Fin h → R_loc ⧸ K_mod := fun j ↦ πK (toLocP (X (σ j)))
      have hMv0 : (M_R.map πK).mulVec vX = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, M_R,
          Matrix.of_apply, vX]
        simp_rw [← map_mul]
        rw [← map_sum, Ideal.Quotient.eq_zero_iff_mem]
        let g_R : MvPolynomial (Fin N) R_loc := MvPolynomial.map (toLocP.comp C) (g i)
        let δ : Fin N → R_loc := fun ν ↦ toLocP (X ν)
        have hδ_sq : Ideal.span (Set.range δ) ^ 2 ≤ K_mod := by
          have hle_𝔪 : Ideal.span (Set.range δ) ≤ 𝔪 := by
            rw [Ideal.span_le]; rintro _ ⟨ν, rfl⟩
            exact htoLocP_𝔓 (X ν) (Ideal.subset_span (Or.inr ⟨ν, rfl⟩))
          calc Ideal.span (Set.range δ) ^ 2
              ≤ 𝔪 ^ 2 := by rw [sq, sq]; exact Ideal.mul_mono hle_𝔪 hle_𝔪
            _ = 𝔪 • 𝔪 := by rw [sq]; rfl
            _ ≤ K_mod := le_sup_right
        have hRem : aeval (0 + δ) g_R - aeval (0 : Fin N → R_loc) g_R -
            ∑ ν : Fin N, aeval (0 : Fin N → R_loc) (pderiv ν g_R) * δ ν ∈ K_mod :=
          hδ_sq (aeval_add_sub_linear_mem_span_sq (0 : Fin N → R_loc) δ g_R)
        have hgi_eval : aeval (0 + δ) g_R = 0 := by
          rw [zero_add]
          have hhom : eval₂Hom (toLocP.comp C) δ = toLocP := by
            apply MvPolynomial.ringHom_ext <;> simp [δ]
          have heq : aeval δ g_R = toLocP (g i) := by
            change eval δ (MvPolynomial.map (toLocP.comp C) (g i)) = toLocP (g i)
            rw [eval_map]
            exact congrArg (fun φ ↦ φ (g i)) hhom
          rw [heq]
          change algebraMap Q R_loc (Ideal.Quotient.mk I_g (g i)) = 0
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_range_self i)),
            map_zero]
        have hgi_0 : aeval (0 : Fin N → R_loc) g_R ∈ K_mod := by
          have h0eq : aeval (0 : Fin N → R_loc) g_R = toLocP (C ((g i).coeff 0)) := by
            change eval (0 : Fin N → R_loc) (MvPolynomial.map (toLocP.comp C) (g i)) = _
            rw [eval_map]
            exact eval₂Hom_zero_eq_coeff_zero (toLocP.comp C) (g i)
          rw [h0eq]
          obtain ⟨r, hr⟩ := hg0 i
          have : toLocP (C ((g i).coeff 0)) = toLocB (C ϖ) * toLocP (C r) := by
            rw [hr, map_mul, map_mul]
            congr 1
            change algebraMap Q R_loc (Ideal.Quotient.mk I_g (C ϖ)) =
              algebraMap Q R_loc (Ideal.Quotient.mk I_g (rename Subtype.val (C ϖ)))
            rw [rename_C]
          rw [this]
          exact Ideal.mem_sup_left
            (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl))))
        have hpderiv_0 : ∀ ν : Fin N,
            aeval (0 : Fin N → R_loc) (pderiv ν g_R) = toLocP (C ((pderiv ν (g i)).coeff 0)) := by
          intro ν
          have hp : pderiv ν g_R = MvPolynomial.map (toLocP.comp C) (pderiv ν (g i)) := by
            dsimp [g_R]; exact MvPolynomial.pderiv_map (φ := toLocP.comp C) (f := g i)
          rw [hp]
          change eval (0 : Fin N → R_loc) (MvPolynomial.map (toLocP.comp C) (pderiv ν (g i))) = _
          rw [eval_map]
          exact eval₂Hom_zero_eq_coeff_zero (toLocP.comp C) (pderiv ν (g i))
        have hsum_all_mem : ∑ ν : Fin N,
            toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν) ∈ K_mod := by
          have hEq : ∑ ν : Fin N,
              toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν) =
              -(aeval (0 + δ) g_R - aeval (0 : Fin N → R_loc) g_R -
                ∑ ν : Fin N, aeval (0 : Fin N → R_loc) (pderiv ν g_R) * δ ν) -
              aeval (0 : Fin N → R_loc) g_R := by
            rw [hgi_eval]; simp_rw [hpderiv_0, δ]; ring
          rw [hEq]
          exact K_mod.sub_mem (K_mod.neg_mem hRem) hgi_0
        have hsplit : ∑ ν : Fin N, toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν) =
            (∑ j : Fin h, toLocP (C ((pderiv (σ j) (g i)).coeff 0)) * toLocP (X (σ j))) +
            (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν ∉ Set.range σ),
              toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ν : Fin N ↦ ν ∈ Set.range σ)]
          congr 1
          have hfilt : Finset.univ.filter (fun ν : Fin N ↦ ν ∈ Set.range σ) =
              Finset.univ.image σ := by ext ν; simp
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
        have hother_mem : ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν ∉ Set.range σ),
            toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν) ∈ K_mod :=
          Submodule.sum_mem K_mod fun ν hν ↦
            Ideal.mul_mem_left K_mod _ (hX_other ⟨ν, (Finset.mem_filter.mp hν).2⟩)
        have hEqσ : ∑ j : Fin h, toLocP (C ((pderiv (σ j) (g i)).coeff 0)) * toLocP (X (σ j)) =
            (∑ ν : Fin N, toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν)) -
            (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν ∉ Set.range σ),
              toLocP (C ((pderiv ν (g i)).coeff 0)) * toLocP (X ν)) := by
          rw [hsplit]; ring
        simp_rw [map_mul]
        rw [hEqσ]
        exact K_mod.sub_mem hsum_all_mem hother_mem
      obtain ⟨u, hu⟩ := hdet_unit
      let U_K : Matrix (Fin h) (Fin h) (R_loc ⧸ K_mod) :=
        (πK (u⁻¹ : R_locˣ)) • (M_R.adjugate.map πK)
      have hUM : U_K * M_R.map πK = 1 := by
        dsimp [U_K]
        rw [Matrix.smul_mul, ← Matrix.map_mul (f := πK), Matrix.adjugate_mul]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [← map_mul, ← hu]
        · simp [hij]
      have hv0 : vX = 0 := by
        calc vX = (1 : Matrix (Fin h) (Fin h) (R_loc ⧸ K_mod)).mulVec vX :=
              (Matrix.one_mulVec vX).symm
          _ = (U_K * M_R.map πK).mulVec vX := by rw [hUM]
          _ = U_K.mulVec ((M_R.map πK).mulVec vX) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hMv0, Matrix.mulVec_zero]
      intro j
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (congr_fun hv0 j)
    have hle_add : 𝔪 ≤ I₀.map toLocB ⊔ 𝔪 • 𝔪 := by
      conv_lhs => rw [← hmap_𝔪]
      rw [Ideal.map_le_iff_le_comap]
      intro q hq
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hf_𝔓 : f ∈ 𝔓 := by rw [← hcomap_𝔓]; exact hq
      have h𝔓_le : 𝔓 ≤ K_mod.comap toLocP := by
        rw [Ideal.span_le]
        rintro x (rfl | ⟨ν, rfl⟩)
        · change toLocP (C ϖ) ∈ K_mod
          have : toLocP (C ϖ) = toLocB (C ϖ) := by
            change algebraMap Q R_loc (Ideal.Quotient.mk I_g (C ϖ)) =
              algebraMap Q R_loc (Ideal.Quotient.mk I_g (rename Subtype.val (C ϖ)))
            rw [rename_C]
          rw [this]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl)))
        · by_cases hν : ν ∈ Set.range σ
          · obtain ⟨j, rfl⟩ := hν; exact hX_σ j
          · exact hX_other ⟨ν, hν⟩
      exact h𝔓_le hf_𝔓
    exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian 𝔪)
      (IsLocalRing.ringJacobson_eq_maximalIdeal R_loc).ge hle_add
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro x (rfl | ⟨ν, rfl⟩)
    · change toLocP (rename Subtype.val (C ϖ)) ∈ 𝔪
      rw [rename_C]; exact htoLocP_𝔓 (C ϖ) (Ideal.subset_span (Or.inl rfl))
    · change toLocP (rename Subtype.val (X ν)) ∈ 𝔪
      rw [rename_X]; exact htoLocP_𝔓 (X ν.1) (Ideal.subset_span (Or.inr ⟨ν.1, rfl⟩))

/-- Surjectivity of `B₀ → R_loc / 𝔪 ^ n` for all `n : ℕ` once `𝔪 = I₀.map toLocB`. -/
private lemma surj_mod_pow_of_maximalIdeal_eq_map
    {A : Type u} [CommRing A] [IsPrincipalIdealRing A]
    {ϖ : A} (hϖ : Irreducible ϖ) {N h : ℕ} (σ : Fin h ↪ Fin N)
    (g : Fin h → MvPolynomial (Fin N) A)
    (h𝔭_prime : ((origMaxIdeal ϖ (Fin N)).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime)
    (R_loc : Type u) [CommRing R_loc] [IsLocalRing R_loc]
    [Algebra (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc]
    [IsLocalization ((origMaxIdeal ϖ (Fin N)).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).primeCompl R_loc]
    (h𝔪_eq : IsLocalRing.maximalIdeal R_loc =
      (origMaxIdeal ϖ {ν : Fin N // ν ∉ Set.range σ}).map
        (((algebraMap (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc).comp
          (Ideal.Quotient.mk (Ideal.span (Set.range g)))).comp (rename Subtype.val).toRingHom))
    (n : ℕ) (x : R_loc) :
    ∃ b : MvPolynomial {ν : Fin N // ν ∉ Set.range σ} A,
      x - (((algebraMap (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc).comp
        (Ideal.Quotient.mk (Ideal.span (Set.range g)))).comp (rename Subtype.val).toRingHom) b ∈
        IsLocalRing.maximalIdeal R_loc ^ n := by
  classical
  let other := {ν : Fin N // ν ∉ Set.range σ}
  let B₀ := MvPolynomial other A
  let I₀ : Ideal B₀ := origMaxIdeal ϖ other
  let I_g : Ideal (MvPolynomial (Fin N) A) := Ideal.span (Set.range g)
  let Q := MvPolynomial (Fin N) A ⧸ I_g
  let 𝔓 : Ideal (MvPolynomial (Fin N) A) := origMaxIdeal ϖ (Fin N)
  let 𝔭 : Ideal Q := 𝔓.map (Ideal.Quotient.mk I_g)
  let 𝔪 : Ideal R_loc := IsLocalRing.maximalIdeal R_loc
  let toLocP : MvPolynomial (Fin N) A →+* R_loc :=
    (algebraMap Q R_loc).comp (Ideal.Quotient.mk I_g)
  let toLocB : B₀ →+* R_loc := toLocP.comp (rename Subtype.val).toRingHom
  have _ : (Ideal.span ({ϖ} : Set A)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let k_res := A ⧸ Ideal.span ({ϖ} : Set A)
  let _ : Field k_res := Ideal.Quotient.field (Ideal.span ({ϖ} : Set A))
  let π_A : A →+* k_res := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set A))
  have hsurj_1 : ∀ y : R_loc, ∃ a : A, y - toLocB (C a) ∈ 𝔪 := by
    intro y
    obtain ⟨⟨q, ⟨s, hs⟩⟩, hy⟩ := IsLocalization.surj 𝔭.primeCompl y
    obtain ⟨fq, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨fs, hfs⟩ := Ideal.Quotient.mk_surjective s
    have hfs_not : fs ∉ 𝔓 := fun h ↦ hs (hfs ▸ Ideal.mem_map_of_mem _ h)
    have hfs0_ne : π_A (fs.coeff 0) ≠ 0 := by
      intro h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      exact hfs_not ((mem_span_C_union_X_iff_dvd_coeff_zero fs).mpr h0)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (π_A (fq.coeff 0) * (π_A (fs.coeff 0))⁻¹)
    refine ⟨a, ?_⟩
    have hdiff_𝔓 : fs * C a - fq ∈ 𝔓 := by
      rw [mem_span_C_union_X_iff_dvd_coeff_zero, coeff_sub, mul_comm fs (C a), coeff_C_mul,
        ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      change π_A a * π_A (fs.coeff 0) - π_A (fq.coeff 0) = 0
      rw [ha, mul_assoc, inv_mul_cancel₀ hfs0_ne, mul_one, sub_self]
    have hdiff_𝔪 : toLocP (fs * C a - fq) ∈ 𝔪 := by
      change toLocP (fs * C a - fq) ∈ IsLocalRing.maximalIdeal R_loc
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R_loc]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hdiff_𝔓)
    have hmul_eq : algebraMap Q R_loc s * (y - toLocB (C a)) = -(toLocP (fs * C a - fq)) := by
      have hsy : y * algebraMap Q R_loc s = algebraMap Q R_loc (Ideal.Quotient.mk I_g fq) := hy
      have hfs_eq : toLocP fs = algebraMap Q R_loc s := by rw [← hfs]; rfl
      have hCa_eq : toLocB (C a) = toLocP (C a) := by
        change toLocP (rename Subtype.val (C a)) = toLocP (C a); rw [rename_C]
      rw [mul_sub, mul_comm (algebraMap Q R_loc s) y, hsy, hCa_eq, map_sub, map_mul, hfs_eq]
      change toLocP fq - algebraMap Q R_loc s * toLocP (C a) =
        -(algebraMap Q R_loc s * toLocP (C a) - toLocP fq)
      ring
    obtain ⟨u, hu⟩ := IsLocalization.map_units R_loc (⟨s, hs⟩ : 𝔭.primeCompl)
    have hEq : y - toLocB (C a) = (u⁻¹ : R_locˣ) * (-(toLocP (fs * C a - fq))) := by
      rw [← hmul_eq, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hEq]
    exact Ideal.mul_mem_left 𝔪 _ (𝔪.neg_mem hdiff_𝔪)
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih x
    have hpow_eq : 𝔪 ^ m = (I₀ ^ m).map toLocB := by
      change IsLocalRing.maximalIdeal R_loc ^ m = (I₀ ^ m).map toLocB
      rw [h𝔪_eq, Ideal.map_pow]
    have hstep : ∀ z ∈ 𝔪 ^ m, ∃ b' : B₀, z - toLocB b' ∈ 𝔪 ^ (m + 1) := by
      intro z hz
      rw [hpow_eq] at hz
      refine Submodule.span_induction
        (p := fun z _ ↦ z ∈ 𝔪 ^ m → ∃ b' : B₀, z - toLocB b' ∈ 𝔪 ^ (m + 1)) ?_ ?_ ?_ ?_ hz
        (hpow_eq.symm ▸ hz)
      · rintro _ ⟨p, hp, rfl⟩ _
        exact ⟨p, by rw [sub_self]; exact (𝔪 ^ (m + 1)).zero_mem⟩
      · intro _; exact ⟨0, by simp⟩
      · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ _
        obtain ⟨b₁, hb₁⟩ := ih₁ (hpow_eq.symm ▸ hz₁)
        obtain ⟨b₂, hb₂⟩ := ih₂ (hpow_eq.symm ▸ hz₂)
        refine ⟨b₁ + b₂, ?_⟩
        have : z₁ + z₂ - toLocB (b₁ + b₂) = (z₁ - toLocB b₁) + (z₂ - toLocB b₂) := by
          rw [map_add]; ring
        rw [this]; exact (𝔪 ^ (m + 1)).add_mem hb₁ hb₂
      · intro r z₁ hz₁ ih₁ _
        have hz₁_m : z₁ ∈ 𝔪 ^ m := hpow_eq.symm ▸ hz₁
        obtain ⟨b₁, hb₁⟩ := ih₁ hz₁_m
        obtain ⟨a, ha⟩ := hsurj_1 r
        refine ⟨C a * b₁, ?_⟩
        have hEq : r • z₁ - toLocB (C a * b₁) =
            (r - toLocB (C a)) * z₁ + toLocB (C a) * (z₁ - toLocB b₁) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [hEq]
        refine (𝔪 ^ (m + 1)).add_mem ?_ (Ideal.mul_mem_left _ _ hb₁)
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha hz₁_m
    obtain ⟨b', hb'⟩ := hstep (x - toLocB b) hb
    refine ⟨b + b', ?_⟩
    have : x - toLocB (b + b') = (x - toLocB b) - toLocB b' := by rw [map_add]; ring
    rwa [this]

/-- Abstract local-ring domain criterion: over a PID `A` with irreducible `ϖ`, given a Noetherian
local ring `R_loc` realizing the localization of `Q = A[X]/(g)` at the prime ideal
`𝔭 = (C ϖ, X_j) Q`, where `g_i(0) ∈ (ϖ)` and `det(∂g_i/∂X_{σ j})(0) ∉ (ϖ)`, proves
`IsDomain R_loc`. -/
public lemma isDomain_local_etale_of_newton
    {A : Type u} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    {ϖ : A} (hϖ : Irreducible ϖ)
    {N h : ℕ} (σ : Fin h ↪ Fin N)
    (g : Fin h → MvPolynomial (Fin N) A)
    (hg0 : ∀ i : Fin h, ϖ ∣ (g i).coeff 0)
    (hdet0 : ¬ (ϖ ∣ (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det))
    (hI_le : Ideal.span (Set.range g) ≤
      Ideal.span ({C ϖ} ∪ Set.range (X : Fin N → MvPolynomial (Fin N) A)))
    (h𝔭_prime : ((Ideal.span ({C ϖ} ∪ Set.range (X : Fin N → MvPolynomial (Fin N) A))).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).IsPrime)
    (R_loc : Type u) [CommRing R_loc] [IsLocalRing R_loc] [IsNoetherianRing R_loc]
    [Algebra (MvPolynomial (Fin N) A ⧸ Ideal.span (Set.range g)) R_loc]
    [IsLocalization ((Ideal.span ({C ϖ} ∪ Set.range (X : Fin N → MvPolynomial (Fin N) A))).map
      (Ideal.Quotient.mk (Ideal.span (Set.range g)))).primeCompl R_loc] :
    IsDomain R_loc := by
  classical
  let other := {ν : Fin N // ν ∉ Set.range σ}
  let B₀ := MvPolynomial other A
  let I₀ : Ideal B₀ := origMaxIdeal ϖ other
  let I_g : Ideal (MvPolynomial (Fin N) A) := Ideal.span (Set.range g)
  let Q := MvPolynomial (Fin N) A ⧸ I_g
  let 𝔭 : Ideal Q := (origMaxIdeal ϖ (Fin N)).map (Ideal.Quotient.mk I_g)
  let 𝔪 : Ideal R_loc := IsLocalRing.maximalIdeal R_loc
  let toLocB : B₀ →+* R_loc :=
    ((algebraMap Q R_loc).comp (Ideal.Quotient.mk I_g)).comp (rename Subtype.val).toRingHom
  have hI₀_max : I₀.IsMaximal := isMaximal_span_C_union_X hϖ other
  have h𝔪_eq : 𝔪 = I₀.map toLocB :=
    maximalIdeal_eq_map_other_of_jacobian_unit σ g hg0 hdet0 hI_le h𝔭_prime R_loc
  let eN : Fin N ≃ Fin h ⊕ other :=
    { toFun := fun ν ↦ if hν : ν ∈ Set.range σ then Sum.inl (Classical.choose hν)
        else Sum.inr ⟨ν, hν⟩
      invFun := Sum.elim σ Subtype.val
      left_inv := fun ν ↦ by
        dsimp
        split_ifs with hν
        · exact Classical.choose_spec hν
        · rfl
      right_inv := fun x ↦ by
        cases x with
        | inl j =>
          dsimp
          split_ifs with h1
          · exact congrArg Sum.inl (σ.injective (Classical.choose_spec h1))
          · exact absurd ⟨j, rfl⟩ h1
        | inr ν =>
          dsimp
          split_ifs with h1
          · exact absurd h1 ν.2
          · rfl }
  let toB₀Y : MvPolynomial (Fin N) A ≃ₐ[A] MvPolynomial (Fin h) B₀ :=
    (renameEquiv A eN).trans (sumAlgEquiv A (Fin h) other)
  have htoB₀Y_σ : ∀ j : Fin h, toB₀Y (X (σ j)) = X j := fun j ↦ by
    have heN_σ : eN (σ j) = Sum.inl j := by
      change (if h1 : σ j ∈ Set.range σ then Sum.inl (Classical.choose h1)
        else Sum.inr _) = Sum.inl j
      split_ifs with h1
      · exact congrArg Sum.inl (σ.injective (Classical.choose_spec h1))
      · exact absurd ⟨j, rfl⟩ h1
    change sumAlgEquiv A (Fin h) other (rename eN (X (σ j))) = X j
    rw [rename_X, heN_σ, sumAlgEquiv_X_inl]
  have htoB₀Y_other : ∀ ν : other, toB₀Y (X ν.1) = C (X ν) := fun ν ↦ by
    have heN_o : eN ν.1 = Sum.inr ν := by
      change (if h1 : ν.1 ∈ Set.range σ then Sum.inl (Classical.choose h1)
        else Sum.inr (⟨ν.1, h1⟩ : other)) = Sum.inr ν
      simp [ν.2]
    change sumAlgEquiv A (Fin h) other (rename eN (X ν.1)) = C (X ν)
    rw [rename_X, heN_o, sumAlgEquiv_X_inr]
  have htoB₀Y_C : ∀ a : A, toB₀Y (C a) = C (C a) := fun a ↦ by
    change sumAlgEquiv A (Fin h) other (rename eN (C a)) = C (C a)
    rw [rename_C, sumAlgEquiv_C_inl]
  have hpderiv_toB₀Y : ∀ (j : Fin h) (f : MvPolynomial (Fin N) A),
      pderiv j (toB₀Y f) = toB₀Y (pderiv (σ j) f) := by
    intro j f
    induction f using MvPolynomial.induction_on with
    | C a => rw [pderiv_C, map_zero, htoB₀Y_C, pderiv_C]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p ν hp =>
      simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul]
      by_cases hν : ν = σ j
      · subst hν; simp [htoB₀Y_σ]
      · have hX : pderiv j (toB₀Y (X ν)) = 0 := by
          by_cases hr : ν ∈ Set.range σ
          · obtain ⟨j', rfl⟩ := hr
            rw [htoB₀Y_σ, pderiv_X_of_ne (fun h ↦ hν (congrArg σ h))]
          · rw [htoB₀Y_other ⟨ν, hr⟩, pderiv_C]
        rw [hX, pderiv_X_of_ne hν, map_add, map_mul, map_mul, map_zero, mul_zero]
  have hconst_eval0 : ∀ f : MvPolynomial (Fin N) A,
      (aeval (0 : Fin h → B₀) (toB₀Y f)).coeff 0 = f.coeff 0 := by
    intro f
    have hcomp : (eval₂Hom (RingHom.id A) (fun _ : other ↦ (0 : A))).comp
        ((aeval (0 : Fin h → B₀)).toRingHom.comp toB₀Y.toRingHom) =
        eval₂Hom (RingHom.id A) (fun _ : Fin N ↦ (0 : A)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change eval₂Hom (RingHom.id A) (fun _ : other ↦ (0 : A))
          (aeval (0 : Fin h → B₀) (toB₀Y (C a))) = eval₂Hom (RingHom.id A) _ (C a)
        rw [htoB₀Y_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          eval₂Hom_zero_eq_coeff_zero, MvPolynomial.coeff_C]; simp
      · intro ν
        by_cases hν : ν ∈ Set.range σ
        · obtain ⟨j, rfl⟩ := hν; simp [htoB₀Y_σ]
        · simp [htoB₀Y_other ⟨ν, hν⟩]
    have hval := congrArg (fun φ : MvPolynomial (Fin N) A →+* A ↦ φ f) hcomp
    change eval₂Hom (RingHom.id A) (fun _ : other ↦ (0 : A))
      (aeval (0 : Fin h → B₀) (toB₀Y f)) =
      eval₂Hom (RingHom.id A) (fun _ : Fin N ↦ (0 : A)) f at hval
    rw [eval₂Hom_zero_eq_coeff_zero, eval₂Hom_zero_eq_coeff_zero] at hval
    exact hval
  let G : Fin h → MvPolynomial (Fin h) B₀ := fun i ↦ toB₀Y (g i)
  have hG0 : ∀ i : Fin h, aeval (0 : Fin h → B₀) (G i) ∈ I₀ := fun i ↦ by
    rw [mem_span_C_union_X_iff_dvd_coeff_zero]
    exact (hconst_eval0 (g i)).symm ▸ hg0 i
  have hdet0_B₀ :
      (Matrix.of fun i j : Fin h ↦ aeval (0 : Fin h → B₀) (pderiv j (G i))).det ∉ I₀ := by
    intro hmem
    apply hdet0
    have hdiv := (mem_span_C_union_X_iff_dvd_coeff_zero _).mp hmem
    let ev0 : B₀ →+* A := eval₂Hom (RingHom.id A) (fun _ : other ↦ (0 : A))
    have hcoeff_det :
        ((Matrix.of fun i j : Fin h ↦ aeval (0 : Fin h → B₀) (pderiv j (G i))).det).coeff 0 =
          (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det := by
      have h0 : ev0 (Matrix.of fun i j : Fin h ↦ aeval (0 : Fin h → B₀) (pderiv j (G i))).det =
          ((Matrix.of fun i j : Fin h ↦ aeval (0 : Fin h → B₀) (pderiv j (G i))).det).coeff 0 :=
        eval₂Hom_zero_eq_coeff_zero (RingHom.id A) _
      rw [← h0, RingHom.map_det ev0]
      congr 1; ext i j
      change ev0 (aeval (0 : Fin h → B₀) (pderiv j (G i))) = (pderiv (σ j) (g i)).coeff 0
      dsimp only [G]
      rw [eval₂Hom_zero_eq_coeff_zero, RingHom.id_apply, hpderiv_toB₀Y, hconst_eval0]
    rwa [hcoeff_det] at hdiv
  have hexists_θ : ∀ n : ℕ, 1 ≤ n →
      ∃ θ : R_loc →+* B₀ ⧸ I₀ ^ n,
        (∀ b : B₀, θ (toLocB b) = Ideal.Quotient.mk (I₀ ^ n) b) ∧
        (∀ k : ℕ, ∀ x ∈ 𝔪 ^ k, θ x ∈ (I₀ ^ k).map (Ideal.Quotient.mk (I₀ ^ n))) := by
    intro n hn
    obtain ⟨a, ha_mem, hGa_mem⟩ := exists_newton_lift_mod_pow hI₀_max G hG0 hdet0_B₀ n hn
    let mk_n : B₀ →+* B₀ ⧸ I₀ ^ n := Ideal.Quotient.mk (I₀ ^ n)
    let ev_a : MvPolynomial (Fin N) A →+* B₀ ⧸ I₀ ^ n :=
      mk_n.comp ((aeval a).toRingHom.comp toB₀Y.toRingHom)
    have hev_a_g : I_g ≤ RingHom.ker ev_a := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change mk_n (aeval a (G i)) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hGa_mem i)
    let ev_Q : Q →+* B₀ ⧸ I₀ ^ n := Ideal.Quotient.lift I_g ev_a hev_a_g
    have hev_Q_unit : ∀ s : 𝔭.primeCompl, IsUnit (ev_Q s.1) := by
      intro ⟨s, hs⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
      have h0_not : ¬ (ϖ ∣ f.coeff 0) :=
        fun h ↦ hs (Ideal.mem_map_of_mem _ ((mem_span_C_union_X_iff_dvd_coeff_zero f).mpr h))
      have hval_not : aeval a (toB₀Y f) ∉ I₀ := by
        intro hmem
        apply h0_not
        have hdiff : aeval a (toB₀Y f) - aeval (0 : Fin h → B₀) (toB₀Y f) ∈ I₀ := by
          have hP : ∀ P : MvPolynomial (Fin h) B₀,
              aeval a P - aeval (0 : Fin h → B₀) P ∈ I₀ := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C r => simp
            | add p₁ p₂ hp₁ hp₂ =>
              have : aeval a (p₁ + p₂) - aeval (0 : Fin h → B₀) (p₁ + p₂) =
                  (aeval a p₁ - aeval 0 p₁) + (aeval a p₂ - aeval 0 p₂) := by simp [map_add]; ring
              rw [this]; exact I₀.add_mem hp₁ hp₂
            | mul_X p k _ =>
              have : aeval a (p * X k) - aeval (0 : Fin h → B₀) (p * X k) = aeval a p * a k := by
                simp [map_mul, aeval_X]
              rw [this]; exact I₀.mul_mem_left _ (ha_mem k)
          exact hP (toB₀Y f)
        have h0_mem : aeval (0 : Fin h → B₀) (toB₀Y f) ∈ I₀ := by
          have : aeval (0 : Fin h → B₀) (toB₀Y f) =
              aeval a (toB₀Y f) - (aeval a (toB₀Y f) - aeval (0 : Fin h → B₀) (toB₀Y f)) := by ring
          rw [this]; exact I₀.sub_mem hmem hdiff
        exact hconst_eval0 f ▸ (mem_span_C_union_X_iff_dvd_coeff_zero _).mp h0_mem
      obtain ⟨u, hu⟩ := exists_mul_sub_one_mem_pow_of_notMem_maximal hI₀_max hval_not n
      refine isUnit_iff_exists_inv.mpr ⟨mk_n u, ?_⟩
      change mk_n (aeval a (toB₀Y f)) * mk_n u = 1
      rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one mk_n, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hu
    let θ : R_loc →+* B₀ ⧸ I₀ ^ n :=
      IsLocalization.lift (S := R_loc) (M := 𝔭.primeCompl) (g := ev_Q) hev_Q_unit
    have hθ_B₀ : ∀ b : B₀, θ (toLocB b) = mk_n b := fun b ↦ by
      change θ (algebraMap Q R_loc (Ideal.Quotient.mk I_g (rename Subtype.val b))) = mk_n b
      rw [IsLocalization.lift_eq]
      change mk_n (aeval a (toB₀Y (rename Subtype.val b))) = mk_n b
      congr 1
      have hhom : ((aeval a).toRingHom.comp toB₀Y.toRingHom).comp (rename Subtype.val).toRingHom =
          RingHom.id B₀ := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change aeval a (toB₀Y (rename Subtype.val (C c))) = C c
          rw [rename_C, htoB₀Y_C, aeval_C]; rfl
        · intro ν
          change aeval a (toB₀Y (rename Subtype.val (X ν))) = X ν
          rw [rename_X, htoB₀Y_other ν, aeval_C]; rfl
      exact congrArg (fun f : B₀ →+* B₀ ↦ f b) hhom
    refine ⟨θ, hθ_B₀, fun k x hx ↦ ?_⟩
    have hpow : 𝔪 ^ k = (I₀ ^ k).map toLocB := by rw [h𝔪_eq, Ideal.map_pow]
    rw [hpow] at hx
    have hle : (I₀ ^ k).map toLocB ≤ ((I₀ ^ k).map mk_n).comap θ := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      change θ (toLocB b) ∈ (I₀ ^ k).map mk_n
      rw [hθ_B₀]
      exact Ideal.mem_map_of_mem _ hb
    exact hle hx
  have _ : NoZeroDivisors R_loc := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hx0, hy0⟩ := hne
    have hinf_bot : (⨅ n : ℕ, 𝔪 ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 (IsLocalRing.maximalIdeal.isMaximal R_loc).ne_top
    have hx_ex : ∃ n : ℕ, x ∉ 𝔪 ^ n := by
      by_contra hall; push Not at hall
      exact hx0 (Ideal.mem_bot.mp (hinf_bot ▸ Ideal.mem_iInf.mpr hall))
    have hy_ex : ∃ n : ℕ, y ∉ 𝔪 ^ n := by
      by_contra hall; push Not at hall
      exact hy0 (Ideal.mem_bot.mp (hinf_bot ▸ Ideal.mem_iInf.mpr hall))
    let na := Nat.find hx_ex
    let nb := Nat.find hy_ex
    have hna_pos : 0 < na := by
      by_contra h0
      have hnot : x ∉ 𝔪 ^ na := Nat.find_spec hx_ex
      rw [show na = 0 by omega, pow_zero, Ideal.one_eq_top] at hnot
      exact hnot trivial
    have hnb_pos : 0 < nb := by
      by_contra h0
      have hnot : y ∉ 𝔪 ^ nb := Nat.find_spec hy_ex
      rw [show nb = 0 by omega, pow_zero, Ideal.one_eq_top] at hnot
      exact hnot trivial
    let a := na - 1
    let b := nb - 1
    have hxa : x ∈ 𝔪 ^ a := not_not.mp (Nat.find_min hx_ex (by omega))
    have hxa1 : x ∉ 𝔪 ^ (a + 1) := by rw [show a + 1 = na by omega]; exact Nat.find_spec hx_ex
    have hyb : y ∈ 𝔪 ^ b := not_not.mp (Nat.find_min hy_ex (by omega))
    have hyb1 : y ∉ 𝔪 ^ (b + 1) := by rw [show b + 1 = nb by omega]; exact Nat.find_spec hy_ex
    let N_deg := a + b + 1
    obtain ⟨fx, hfx⟩ :=
      surj_mod_pow_of_maximalIdeal_eq_map hϖ σ g h𝔭_prime R_loc h𝔪_eq N_deg x
    obtain ⟨fy, hfy⟩ :=
      surj_mod_pow_of_maximalIdeal_eq_map hϖ σ g h𝔭_prime R_loc h𝔪_eq N_deg y
    obtain ⟨θ, hθ_B₀, hθ_pow⟩ := hexists_θ N_deg (by omega)
    have hpull : ∀ (k : ℕ) (f : B₀), k ≤ N_deg → toLocB f ∈ 𝔪 ^ k → f ∈ I₀ ^ k := by
      intro k f hk hmem
      have hm := hθ_pow k (toLocB f) hmem
      rw [hθ_B₀] at hm
      have hcomap : Ideal.comap (Ideal.Quotient.mk (I₀ ^ N_deg))
          ((I₀ ^ k).map (Ideal.Quotient.mk (I₀ ^ N_deg))) = I₀ ^ k := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        have hbot : Ideal.comap (Ideal.Quotient.mk (I₀ ^ N_deg)) ⊥ = I₀ ^ N_deg := Ideal.mk_ker
        rw [hbot, sup_eq_left.mpr (Ideal.pow_le_pow_right hk)]
      rw [← hcomap]; exact hm
    have hfx_a : fx ∈ I₀ ^ a := hpull a fx (by omega) (by
      have : toLocB fx = x - (x - toLocB fx) := by ring
      rw [this]; exact (𝔪 ^ a).sub_mem hxa (Ideal.pow_le_pow_right (by omega) hfx))
    have hfx_a1 : fx ∉ I₀ ^ (a + 1) := fun hmem ↦ hxa1 (by
      have h1 : toLocB fx ∈ 𝔪 ^ (a + 1) := by
        rw [h𝔪_eq, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hmem
      have : x = toLocB fx + (x - toLocB fx) := by ring
      rw [this]; exact (𝔪 ^ (a + 1)).add_mem h1 (Ideal.pow_le_pow_right (by omega) hfx))
    have hfy_b : fy ∈ I₀ ^ b := hpull b fy (by omega) (by
      have : toLocB fy = y - (y - toLocB fy) := by ring
      rw [this]; exact (𝔪 ^ b).sub_mem hyb (Ideal.pow_le_pow_right (by omega) hfy))
    have hfy_b1 : fy ∉ I₀ ^ (b + 1) := fun hmem ↦ hyb1 (by
      have h1 : toLocB fy ∈ 𝔪 ^ (b + 1) := by
        rw [h𝔪_eq, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hmem
      have : y = toLocB fy + (y - toLocB fy) := by ring
      rw [this]; exact (𝔪 ^ (b + 1)).add_mem h1 (Ideal.pow_le_pow_right (by omega) hfy))
    have hfxy_not : fx * fy ∉ I₀ ^ N_deg :=
      notMem_pow_add_one_mul_of_notMem_pow_add_one hϖ hfx_a hfx_a1 hfy_b hfy_b1
    have hdiff_xy : x * y - toLocB (fx * fy) ∈ 𝔪 ^ N_deg := by
      have hEq : x * y - toLocB (fx * fy) =
          (x - toLocB fx) * y + toLocB fx * (y - toLocB fy) := by rw [map_mul]; ring
      rw [hEq]
      exact (𝔪 ^ N_deg).add_mem (Ideal.mul_mem_right _ _ hfx) (Ideal.mul_mem_left _ _ hfy)
    have hθ_diff : θ (x * y - toLocB (fx * fy)) = 0 := by
      have hmem := hθ_pow N_deg _ hdiff_xy
      have hmap_bot : (I₀ ^ N_deg).map (Ideal.Quotient.mk (I₀ ^ N_deg)) = ⊥ := by
        rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
        intro z hz; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hz
      rw [hmap_bot, Ideal.mem_bot] at hmem
      exact hmem
    have hθ_prod : θ (toLocB (fx * fy)) = 0 := by
      rw [map_sub, hxy, map_zero, zero_sub, neg_eq_zero] at hθ_diff
      exact hθ_diff
    rw [hθ_B₀, Ideal.Quotient.eq_zero_iff_mem] at hθ_prod
    exact hfxy_not hθ_prod
  exact IsDomain.mk

end NewtonLifting

section UnitDenominatorUpgrade

/-- Unit-denominator upgrade in the shifted case where `φ ϖ ∣ y j` for all `j`. -/
private lemma exists_unit_mul_mem_span_of_jacobian_unit_zero
    {A B : Type u} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (φ : A →+* B) {ϖ : A} (hϖ_A : Irreducible ϖ) (hϖ_B : Irreducible (φ ϖ))
    {N h : ℕ} (y : Fin N → B) (hy : ∀ j : Fin N, φ ϖ ∣ y j)
    (σ : Fin h ↪ Fin N) (g : Fin h → MvPolynomial (Fin N) A)
    (hg : ∀ i : Fin h, eval₂Hom φ y (g i) = 0)
    (hdet_unit :
      IsUnit (eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))))
    (s₀ : MvPolynomial (Fin N) A) (hs₀ : eval₂Hom φ y s₀ ≠ 0)
    (hloc : ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y q = 0 → s₀ * q ∈ Ideal.span (Set.range g)) :
    ∃ t : MvPolynomial (Fin N) A,
      IsUnit (eval₂Hom φ y t) ∧
      ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y q = 0 → t * q ∈ Ideal.span (Set.range g) := by
  classical
  have hcongr : ∀ f : MvPolynomial (Fin N) A, φ ϖ ∣ eval₂Hom φ y f - φ (f.coeff 0) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ hp₁ hp₂ =>
      have : eval₂Hom φ y (p₁ + p₂) - φ ((p₁ + p₂).coeff 0) =
          (eval₂Hom φ y p₁ - φ (p₁.coeff 0)) + (eval₂Hom φ y p₂ - φ (p₂.coeff 0)) := by
        simp [map_add]; ring
      rw [this]; exact dvd_add hp₁ hp₂
    | mul_X p k _ =>
      have h0 : (p * X k).coeff 0 = 0 := by rw [coeff_mul_X']; simp
      rw [h0, map_zero, sub_zero, map_mul, eval₂Hom_X']
      exact dvd_mul_of_dvd_right (hy k) _
  have hdvd_ev : ∀ f : MvPolynomial (Fin N) A, φ ϖ ∣ eval₂Hom φ y f ↔ ϖ ∣ f.coeff 0 := by
    intro f
    rw [← dvd_iff_map_dvd_of_irreducible φ hϖ_A hϖ_B]
    have hc := hcongr f
    constructor
    · intro h1
      have : φ (f.coeff 0) = eval₂Hom φ y f - (eval₂Hom φ y f - φ (f.coeff 0)) := by ring
      rw [this]; exact dvd_sub h1 hc
    · intro h1
      have : eval₂Hom φ y f = φ (f.coeff 0) + (eval₂Hom φ y f - φ (f.coeff 0)) := by ring
      rw [this]; exact dvd_add h1 hc
  have hg0 : ∀ i : Fin h, ϖ ∣ (g i).coeff 0 := fun i ↦
    (hdvd_ev (g i)).mp (by rw [hg i]; exact dvd_zero _)
  have hdet0 : ¬ (ϖ ∣ (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det) := by
    intro hdiv
    have hcoeff_det :
        (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))).coeff 0 =
          (Matrix.of fun i j : Fin h ↦ (pderiv (σ j) (g i)).coeff 0).det := by
      let ev0 : MvPolynomial (Fin N) A →+* A :=
        eval₂Hom (RingHom.id A) (fun _ : Fin N ↦ (0 : A))
      have h0 : ev0 (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) =
          (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))).coeff 0 :=
        eval₂Hom_zero_eq_coeff_zero (RingHom.id A) _
      rw [← h0, RingHom.map_det ev0]
      congr 1; ext i j
      change ev0 (pderiv (σ j) (g i)) = (pderiv (σ j) (g i)).coeff 0
      exact eval₂Hom_zero_eq_coeff_zero (RingHom.id A) _
    have hndvd : ¬ (φ ϖ ∣ eval₂Hom φ y
        (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) :=
      (isUnit_iff_not_dvd_of_irreducible_dvr hϖ_B _).mp hdet_unit
    exact hndvd ((hdvd_ev _).mpr (hcoeff_det.symm ▸ hdiv))
  let 𝔓 : Ideal (MvPolynomial (Fin N) A) :=
    Ideal.span ({C ϖ} ∪ Set.range (X : Fin N → MvPolynomial (Fin N) A))
  let I_g : Ideal (MvPolynomial (Fin N) A) := Ideal.span (Set.range g)
  have hI_le : I_g ≤ 𝔓 := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact (mem_span_C_union_X_iff_dvd_coeff_zero (g i)).mpr (hg0 i)
  let Q := MvPolynomial (Fin N) A ⧸ I_g
  let 𝔭 : Ideal Q := 𝔓.map (Ideal.Quotient.mk I_g)
  have h𝔭_prime : 𝔭.IsPrime := by
    have _ : (Ideal.span ({ϖ} : Set A)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hϖ_A
    let k_res := A ⧸ Ideal.span ({ϖ} : Set A)
    let _ : Field k_res := Ideal.Quotient.field (Ideal.span ({ϖ} : Set A))
    let π_A : A →+* k_res := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set A))
    let ev₀ : MvPolynomial (Fin N) A →+* k_res := eval₂Hom π_A (fun _ : Fin N ↦ (0 : k_res))
    have hker₀ : RingHom.ker ev₀ = 𝔓 := by
      ext f
      rw [RingHom.mem_ker, eval₂Hom_zero_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, mem_span_C_union_X_iff_dvd_coeff_zero]
    let evQ : Q →+* k_res :=
      Ideal.Quotient.lift I_g ev₀ (fun f hf ↦ RingHom.mem_ker.mp (hker₀.symm ▸ hI_le hf))
    have hsurjQ : Function.Surjective evQ := fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk I_g (C a), ?_⟩
      change Ideal.Quotient.lift I_g ev₀ _ (Ideal.Quotient.mk I_g (C a)) = π_A a
      rw [Ideal.Quotient.lift_mk]; simp [ev₀]
    have hkerQ : RingHom.ker evQ = 𝔭 := by
      ext q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker]
      change ev₀ f = 0 ↔ Ideal.Quotient.mk I_g f ∈ 𝔓.map (Ideal.Quotient.mk I_g)
      rw [← RingHom.mem_ker, hker₀]
      have hcomap : Ideal.comap (Ideal.Quotient.mk I_g) (𝔓.map (Ideal.Quotient.mk I_g)) = 𝔓 := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        have hbot : Ideal.comap (Ideal.Quotient.mk I_g) ⊥ = I_g := Ideal.mk_ker
        rw [hbot, sup_eq_left.mpr hI_le]
      exact ⟨fun hf ↦ Ideal.mem_map_of_mem _ hf, fun hf ↦ hcomap ▸ hf⟩
    rw [← hkerQ]
    exact (RingHom.ker_isMaximal_of_surjective evQ hsurjQ).isPrime
  have _ : IsNoetherianRing Q :=
    isNoetherianRing_of_surjective (MvPolynomial (Fin N) A) Q (Ideal.Quotient.mk I_g)
      Ideal.Quotient.mk_surjective
  let R_loc := Localization 𝔭.primeCompl
  have _ : IsNoetherianRing R_loc :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl R_loc inferInstance
  have hdom : IsDomain R_loc :=
    isDomain_local_etale_of_newton hϖ_A σ g hg0 hdet0 hI_le h𝔭_prime R_loc
  have hs₀_ne : algebraMap Q R_loc (Ideal.Quotient.mk I_g s₀) ≠ 0 := by
    intro h0
    obtain ⟨⟨u, hu⟩, hus⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl R_loc _).mp h0
    obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hfu_not : fu ∉ 𝔓 := fun h ↦ hu (Ideal.mem_map_of_mem _ h)
    have hfu_unit : IsUnit (eval₂Hom φ y fu) :=
      (isUnit_iff_not_dvd_of_irreducible_dvr hϖ_B _).mpr fun hd ↦
        hfu_not ((mem_span_C_union_X_iff_dvd_coeff_zero fu).mpr ((hdvd_ev fu).mp hd))
    have hprod_I : fu * s₀ ∈ I_g := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hus
    have hI_ker : I_g ≤ RingHom.ker (eval₂Hom φ y) := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hg i
    have hprod0 : eval₂Hom φ y fu * eval₂Hom φ y s₀ = 0 := by
      rw [← map_mul]; exact hI_ker hprod_I
    exact hs₀ ((mul_eq_zero.mp hprod0).resolve_left hfu_unit.ne_zero)
  have hper_q : ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y q = 0 →
      ∃ u : MvPolynomial (Fin N) A, IsUnit (eval₂Hom φ y u) ∧ u * q ∈ I_g := by
    intro q hq
    have hmul0 : algebraMap Q R_loc (Ideal.Quotient.mk I_g s₀) *
        algebraMap Q R_loc (Ideal.Quotient.mk I_g q) = 0 := by
      rw [← map_mul, ← map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (hloc q hq), map_zero]
    have hq0 : algebraMap Q R_loc (Ideal.Quotient.mk I_g q) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hs₀_ne
    obtain ⟨⟨u, hu⟩, huq⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl R_loc _).mp hq0
    obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hfu_not : fu ∉ 𝔓 := fun h ↦ hu (Ideal.mem_map_of_mem _ h)
    refine ⟨fu, (isUnit_iff_not_dvd_of_irreducible_dvr hϖ_B _).mpr fun hd ↦
        hfu_not ((mem_span_C_union_X_iff_dvd_coeff_zero fu).mpr ((hdvd_ev fu).mp hd)), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact huq
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker (eval₂Hom φ y)))
  have hS_ker : ∀ q : S, eval₂Hom φ y q.1 = 0 := fun q ↦ by
    have : q.1 ∈ Submodule.span (MvPolynomial (Fin N) A) (S : Set (MvPolynomial (Fin N) A)) :=
      Submodule.subset_span q.2
    rw [hS] at this; exact this
  choose u hu_unit hu_mem using fun q : S ↦ hper_q q.1 (hS_ker q)
  let t : MvPolynomial (Fin N) A := ∏ q : S, u q
  refine ⟨t, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      (fun q _ ↦ hu_unit q)
  · intro q hq
    have hq_mem : q ∈ Submodule.span (MvPolynomial (Fin N) A)
        (S : Set (MvPolynomial (Fin N) A)) := by
      rw [hS]; exact hq
    have hle : Submodule.span (MvPolynomial (Fin N) A) (S : Set (MvPolynomial (Fin N) A)) ≤
        Submodule.comap (LinearMap.mulLeft (MvPolynomial (Fin N) A) t) I_g := by
      rw [Submodule.span_le]
      intro f hf
      change t * f ∈ I_g
      have ht_dvd : u ⟨f, hf⟩ ∣ t := Finset.dvd_prod_of_mem u (Finset.mem_univ (⟨f, hf⟩ : S))
      obtain ⟨r, hr⟩ := ht_dvd
      rw [hr, mul_comm (u ⟨f, hf⟩) r, mul_assoc]
      exact Ideal.mul_mem_left I_g r (hu_mem ⟨f, hf⟩)
    exact hle hq_mem

public section

/-- **Unit-denominator upgrade under unit Jacobian minor**: for a homomorphism `φ : A →+* B` from
a PID `A` with irreducible `ϖ` to a DVR `B` with `φ ϖ` irreducible and surjective residue map
`A/(ϖ) → B/(φ ϖ)`, if `g : Fin h → A[X]` vanishes at `y : Fin N → B` with
`det(∂g_i/∂X_{σ j})(y)` a unit in `B`, and `s₀ * ker(ev_y) ⊆ (g)` for some `s₀` with
`ev_y(s₀) ≠ 0`, then there exists `t ∈ A[X]` with `IsUnit (ev_y t)` such that
`t * ker(ev_y) ⊆ (g)`. -/
theorem exists_unit_mul_mem_span_of_jacobian_unit
    {A B : Type u} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (φ : A →+* B) {ϖ : A} (hϖ_A : Irreducible ϖ) (hϖ_B : Irreducible (φ ϖ))
    (hres : ∀ b : B, ∃ a : A, φ ϖ ∣ b - φ a)
    {N h : ℕ} (y : Fin N → B) (σ : Fin h ↪ Fin N)
    (g : Fin h → MvPolynomial (Fin N) A)
    (hg : ∀ i : Fin h, eval₂Hom φ y (g i) = 0)
    (hdet_unit :
      IsUnit (eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))))
    (s₀ : MvPolynomial (Fin N) A) (hs₀ : eval₂Hom φ y s₀ ≠ 0)
    (hloc : ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y q = 0 → s₀ * q ∈ Ideal.span (Set.range g)) :
    ∃ t : MvPolynomial (Fin N) A,
      IsUnit (eval₂Hom φ y t) ∧
      ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y q = 0 → t * q ∈ Ideal.span (Set.range g) := by
  classical
  choose c hc using fun j : Fin N ↦ hres (y j)
  let y' : Fin N → B := fun j ↦ y j - φ (c j)
  let shiftF : MvPolynomial (Fin N) A →ₐ[A] MvPolynomial (Fin N) A :=
    aeval fun j : Fin N ↦ X j + C (c j)
  let shiftB : MvPolynomial (Fin N) A →ₐ[A] MvPolynomial (Fin N) A :=
    aeval fun j : Fin N ↦ X j - C (c j)
  have hFB : shiftF.comp shiftB = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext; intro j; simp [shiftF, shiftB]
  have hBF : shiftB.comp shiftF = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext; intro j; simp [shiftF, shiftB]
  have hev_shift : ∀ p : MvPolynomial (Fin N) A, eval₂Hom φ y' (shiftF p) = eval₂Hom φ y p := by
    intro p
    have hcomp : (eval₂Hom φ y').comp shiftF.toRingHom = eval₂Hom φ y := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [shiftF]
      · intro j; simp [shiftF, y']
    exact congrArg (fun f ↦ f p) hcomp
  have hpderiv_shift : ∀ (j : Fin N) (p : MvPolynomial (Fin N) A),
      pderiv j (shiftF p) = shiftF (pderiv j p) := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C a => simp [shiftF]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p k hp =>
      simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simp [shiftF]
      · simp [shiftF, hjk]
  let g' : Fin h → MvPolynomial (Fin N) A := fun i ↦ shiftF (g i)
  have hg' : ∀ i : Fin h, eval₂Hom φ y' (g' i) = 0 := fun i ↦ (hev_shift (g i)).trans (hg i)
  have hdet' :
      IsUnit (eval₂Hom φ y' (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g' i)))) := by
    have hdet_eq : Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g' i)) =
        shiftF.toRingHom (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) := by
      rw [RingHom.map_det shiftF.toRingHom]
      congr 1; ext i j
      simp [g', hpderiv_shift]
    rw [hdet_eq]
    change IsUnit (eval₂Hom φ y' (shiftF _))
    rw [hev_shift]
    exact hdet_unit
  have hs₀' : eval₂Hom φ y' (shiftF s₀) ≠ 0 := by rwa [hev_shift]
  have hloc' : ∀ q : MvPolynomial (Fin N) A, eval₂Hom φ y' q = 0 →
      shiftF s₀ * q ∈ Ideal.span (Set.range g') := by
    intro q hq
    have hq_orig : eval₂Hom φ y (shiftB q) = 0 := by
      rw [← hev_shift, ← AlgHom.comp_apply, hFB, AlgHom.id_apply]; exact hq
    have hmem := hloc (shiftB q) hq_orig
    have hmap_span : (Ideal.span (Set.range g)).map shiftF.toRingHom =
        Ideal.span (Set.range g') := by
      rw [Ideal.map_span]
      congr 1; ext x
      simp [g']
    have hmapped : shiftF (s₀ * shiftB q) ∈ Ideal.span (Set.range g') := by
      rw [← hmap_span]; exact Ideal.mem_map_of_mem _ hmem
    have hEq : shiftF (s₀ * shiftB q) = shiftF s₀ * q := by
      rw [map_mul, ← AlgHom.comp_apply, hFB, AlgHom.id_apply]
    rwa [hEq] at hmapped
  obtain ⟨t', ht'_unit, ht'_loc⟩ :=
    exists_unit_mul_mem_span_of_jacobian_unit_zero φ hϖ_A hϖ_B y' hc σ g' hg' hdet'
      (shiftF s₀) hs₀' hloc'
  refine ⟨shiftB t', ?_, ?_⟩
  · have hEq : eval₂Hom φ y (shiftB t') = eval₂Hom φ y' t' := by
      rw [← hev_shift, ← AlgHom.comp_apply, hFB, AlgHom.id_apply]
    rwa [hEq]
  · intro q hq
    have hq' : eval₂Hom φ y' (shiftF q) = 0 := (hev_shift q).trans hq
    have hmem := ht'_loc (shiftF q) hq'
    have hmap_span : (Ideal.span (Set.range g')).map shiftB.toRingHom =
        Ideal.span (Set.range g) := by
      rw [Ideal.map_span]
      congr 1; ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by
          symm
          exact congrArg (fun f : MvPolynomial (Fin N) A →ₐ[A] _ ↦ f (g i)) hBF⟩
      · rintro ⟨i, rfl⟩
        exact ⟨g' i, ⟨i, rfl⟩, congrArg (fun f : MvPolynomial (Fin N) A →ₐ[A] _ ↦ f (g i)) hBF⟩
    have hmapped : shiftB (t' * shiftF q) ∈ Ideal.span (Set.range g) := by
      rw [← hmap_span]; exact Ideal.mem_map_of_mem _ hmem
    have hEq : shiftB (t' * shiftF q) = shiftB t' * q := by
      rw [map_mul, ← AlgHom.comp_apply, hBF, AlgHom.id_apply]
    rwa [hEq] at hmapped

end

end UnitDenominatorUpgrade

end TauCeti.AlgebraicGeometry
