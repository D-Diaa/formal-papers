module

public import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
public import PaperLib.RingTheory.Polynomial.GaussianSubspace

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Graded Fiber-Cone Algebra and Rank-One Theorem for Gaussian Polynomials

This module establishes Lucas's graded fiber-cone rank-one theorem using the subspace rank-one
theorem from `PaperLib.RingTheory.Polynomial.GaussianSubspace`:

1. **Fiber-cone linear-form polynomial**: defines `Polynomial.fiberConeHomPoly`, the polynomial
   $\sum_{i=0}^{m-1} \varphi(X_i) T^i \in Q[T]$ associated to a $k$-algebra homomorphism
   $\varphi \colon k[X_0, \dots, X_{m-1}] \to_k Q$, together with its definitional and coefficient
   API (`Polynomial.fiberConeHomPoly_def`, `Polynomial.coeff_fiberConeHomPoly`).
2. **Lucas graded fiber-cone rank-one theorem**
   (`Polynomial.exists_finrank_homogeneousSubmodule_quotient_le_one`): if $k$ is a field and
   $J \subseteq k[X_0, \dots, X_{m-1}]$ is a homogeneous ideal satisfying the universal
   $k$-algebra Gaussian coefficient-span identity
   $c_k(F_\varphi H_Q) = V_\varphi \cdot c_k(H_Q)$ for $V_\varphi = \varphi((k[\underline{X}])_1)$,
   then some graded piece $(k[\underline{X}] / J)_N$ ($N \ge 1$) has $k$-dimension at most $1$.
3. **Fiber-cone quotient witnesses**: verifies every hypothesis and the rank-one conclusion for
   $m = 1$, $J = \bot$ over $\mathbb{Q}$ (`Polynomial.fiberCone_rank_one_rat_one_var`) and exhibits
   the rank-at-least-two obstruction for $m = 2$, $J = \bot$ over $\mathbb{Q}$ via
   $\varphi \colon \mathbb{Q}[X_0, X_1] \to_{\mathbb{Q}} \mathrm{Frac}(\mathbb{Q}[X])$ sending
   $(X_0, X_1) \mapsto (1, X)$ (`Polynomial.not_fiberCone_gaussian_rat_two_vars`).

## Main declarations

- `Polynomial.fiberConeHomPoly`, `Polynomial.fiberConeHomPoly_def`,
  `Polynomial.coeff_fiberConeHomPoly`.
- `Polynomial.exists_finrank_homogeneousSubmodule_quotient_le_one`.
- `Polynomial.fiberCone_rank_one_rat_one_var`,
  `Polynomial.not_fiberCone_gaussian_rat_two_vars`.
-/

public section

open scoped Polynomial

namespace Polynomial

universe u

section Helpers

private lemma coeff_sum_monomial_fin {m : ℕ} {R : Type*} [Semiring R] (g : Fin m → R) (d : ℕ) :
    (∑ i : Fin m, monomial i.1 (g i)).coeff d = if hd : d < m then g ⟨d, hd⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ d from fun h ↦ hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [show b.1 ≠ d by omega]

private lemma finiteDimensional_homogeneousSubmodule_map {m N : ℕ} {k Q : Type*} [Field k]
    [CommRing Q] [Algebra k Q] (φ : MvPolynomial (Fin m) k →ₐ[k] Q) :
    FiniteDimensional k
      (Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k N)) :=
  Module.Finite.iff_fg.mpr ((MvPolynomial.homogeneousSubmodule_fg (Fin m) k N).map φ.toLinearMap)

private lemma span_homogeneousSubmodule_one_map {m : ℕ} {k Q : Type*} [CommRing k] [CommRing Q]
    [Algebra k Q] (φ : MvPolynomial (Fin m) k →ₐ[k] Q) :
    Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) =
      Submodule.span k (Set.range fun i : Fin m ↦ φ (MvPolynomial.X i)) := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  congr 2

private lemma exists_le_span_singleton_of_finrank_le_one {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {S : Submodule k V} [FiniteDimensional k S] (hfin : Module.finrank k S ≤ 1) :
    ∃ u ∈ S, S ≤ Submodule.span k {u} := by
  by_cases h0 : S = ⊥
  · subst h0; exact ⟨0, Submodule.zero_mem ⊥, bot_le⟩
  · obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    let U : Submodule k S := Submodule.span k {⟨u, huS⟩}
    have hU_fin : Module.finrank k U = 1 := finrank_span_singleton (Subtype.coe_ne_coe.mp hu0)
    have hle := Submodule.finrank_le U
    have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    refine ⟨u, huS, fun x hx ↦ ?_⟩
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (hU_top.symm ▸ Submodule.mem_top : ⟨x, hx⟩ ∈ U)
    exact Submodule.mem_span_singleton.mpr ⟨c, congr_arg Subtype.val hc⟩

end Helpers

section FiberConeHomPoly

/-- The univariate polynomial `∑ i : Fin m, φ (MvPolynomial.X i) * T ^ i` over `Q` associated to
a `k`-algebra homomorphism `φ : MvPolynomial (Fin m) k →ₐ[k] Q`. -/
noncomputable def fiberConeHomPoly {m : ℕ} {k Q : Type*} [CommSemiring k] [Semiring Q]
    [Algebra k Q] (φ : MvPolynomial (Fin m) k →ₐ[k] Q) : Q[X] :=
  ∑ i : Fin m, monomial i.1 (φ (MvPolynomial.X i))

/-- Definitional characterization of `Polynomial.fiberConeHomPoly`. -/
theorem fiberConeHomPoly_def {m : ℕ} {k Q : Type*} [CommSemiring k] [Semiring Q] [Algebra k Q] :
    (fiberConeHomPoly : (MvPolynomial (Fin m) k →ₐ[k] Q) → Q[X]) =
      fun φ ↦ ∑ i : Fin m, monomial i.1 (φ (MvPolynomial.X i)) := by
  funext φ; rfl

/-- Coefficient formula for `Polynomial.fiberConeHomPoly φ`. -/
@[simp]
theorem coeff_fiberConeHomPoly {m : ℕ} {k Q : Type*} [CommSemiring k] [Semiring Q] [Algebra k Q]
    (φ : MvPolynomial (Fin m) k →ₐ[k] Q) (d : ℕ) :
    (fiberConeHomPoly φ).coeff d = if hd : d < m then φ (MvPolynomial.X ⟨d, hd⟩) else 0 :=
  coeff_sum_monomial_fin (fun i : Fin m ↦ φ (MvPolynomial.X i)) d

end FiberConeHomPoly

section Refutation

private lemma ideal_span_range_pow_eq_bot {m : ℕ} {R : Type*} [CommRing R] (w : Fin m → R)
    (s : Fin m → ℕ) (hs : ∀ i : Fin m, w i ^ s i = 0) :
    Ideal.span (Set.range w) ^ (∑ i : Fin m, s i + 1) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous w x).mp hx
  rw [MvPolynomial.as_sum Q, map_sum, Submodule.mem_bot]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg : ∑ i : Fin m, d i = ∑ i : Fin m, s i + 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_one] using
      hQ (MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, s i ≤ d i := by
    by_contra! hlt
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.le_of_lt (hlt i); omega
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype d _ (fun _ ↦ pow_zero _),
    Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [← Nat.sub_add_cancel hi₀, pow_add, hs i₀, mul_zero]), mul_zero]

private lemma submodule_mul_mono {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {U₁ U₂ V₁ V₂ : Submodule k A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) : U₁ * V₁ ≤ U₂ * V₂ :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (hU hx) (hV hy)

private lemma submodule_pow_mono {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {U V : Submodule k A} (h : U ≤ V) : ∀ n : ℕ, U ^ n ≤ V ^ n
  | 0 => le_rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact submodule_mul_mono (submodule_pow_mono h n) h

private lemma submodule_sup_pow_le {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
    (U W : Submodule k A) :
    ∀ n : ℕ, (U ⊔ W) ^ n ≤ ⨆ a : Fin (n + 1), U ^ a.1 * W ^ (n - a.1)
  | 0 => by simp only [pow_zero]; exact le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ (by simp)
  | n + 1 => by
    rw [pow_succ']
    refine (submodule_mul_mono le_rfl (submodule_sup_pow_le U W n)).trans ?_
    change (U + W) * _ ≤ _; rw [add_mul, Submodule.mul_iSup, Submodule.mul_iSup]
    exact sup_le
      (iSup_le fun a ↦ le_iSup_of_le ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩
        (by rw [← mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub]))
      (iSup_le fun a ↦ le_iSup_of_le ⟨a.1, Nat.lt_succ_of_lt a.2⟩
        (by rw [show n + 1 - a.1 = n - a.1 + 1 by omega, pow_succ', mul_left_comm]))

private lemma exists_sub_C_mul_mem_of_finrank_le_one {k : Type*} [Field k] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) k)}
    (hfin : Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k I).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k 1)) ≤ 1)
    {U : MvPolynomial (Fin m) k}
    (hU_mem : U ∈ MvPolynomial.homogeneousSubmodule (Fin m) k 1) (hU_not : U ∉ I)
    {P : MvPolynomial (Fin m) k}
    (hP_mem : P ∈ MvPolynomial.homogeneousSubmodule (Fin m) k 1) :
    ∃ α : k, P - MvPolynomial.C α * U ∈ I := by
  let π := Ideal.Quotient.mkₐ k I
  have : FiniteDimensional k
      (Submodule.map π.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1)) :=
    finiteDimensional_homogeneousSubmodule_map π
  obtain ⟨u₀, _, hu₀_span⟩ := exists_le_span_singleton_of_finrank_le_one hfin
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp (hu₀_span (Submodule.mem_map_of_mem hU_mem))
  change γ • u₀ = π U at hγ
  have hγ_ne : γ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hγ
    exact hU_not (Ideal.Quotient.eq_zero_iff_mem.mp hγ.symm)
  obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp (hu₀_span (Submodule.mem_map_of_mem hP_mem))
  change δ • u₀ = π P at hδ
  refine ⟨δ * γ⁻¹, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π _ = 0
  rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def,
    mul_smul, (inv_smul_eq_iff₀ hγ_ne).mpr hγ.symm, hδ, sub_self]

private lemma mem_ideal_span_pow_of_mem_span_pow {k A : Type*} [CommSemiring k] [CommRing A]
    [Algebra k A] (s : Set A) : ∀ {n : ℕ} {x : A}, x ∈ Submodule.span k s ^ n → x ∈ Ideal.span s ^ n
  | 0, _, _ => by simp [Ideal.one_eq_top]
  | n + 1, _, hx => by
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ Submodule.mul_mem_mul
      (mem_ideal_span_pow_of_mem_span_pow s ha) ?_) fun _ _ ↦ add_mem
    exact (Submodule.span_le (p := (Ideal.span s).restrictScalars k)).mpr Ideal.subset_span hb

private lemma refute_square_zero_perturbation {k H : Type*} [Field k] [CommRing H] [Algebra k H]
    {m : ℕ} (φ : MvPolynomial (Fin m) k →ₐ[k] H) (c : Fin m → k) (uH : H) (wH : Fin m → H)
    (i₁ : Fin m) (hφ_X : ∀ i : Fin m, φ (MvPolynomial.X i) = c i • uH + wH i)
    (huH_mem : uH ∈ Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1))
    (hWH_mul : ∀ x ∈ Submodule.span k (Set.range wH),
      ∀ y ∈ Submodule.span k (Set.range wH), x * y = 0)
    (huH_nonnil : uH ^ 2 ≠ 0) (huv_ne : uH * wH i₁ ≠ 0)
    (huH_not_uW : ∀ y ∈ Submodule.span k (Set.range wH), uH ^ 2 ≠ uH * y)
    (hgauss : ∀ H_Q : H[X],
      (∀ j : ℕ, H_Q.coeff j ∈
        Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ 1) →
      coeffSpan k (fiberConeHomPoly φ * H_Q) =
        Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
          coeffSpan k H_Q) :
    False := by
  let WH : Submodule k H := Submodule.span k (Set.range wH)
  let V₁ : Submodule k H :=
    Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1)
  have huH_disj : ∀ α : k, α • uH ∈ WH → α = 0 := fun α hα ↦ by
    by_contra hα0
    have hsq := hWH_mul _ hα _ hα; rw [smul_mul_smul_comm, ← sq uH] at hsq
    exact huH_nonnil ((smul_eq_zero.mp hsq).resolve_left (mul_ne_zero hα0 hα0))
  have hwH_V₁ : ∀ i : Fin m, wH i ∈ V₁ := fun i ↦ by
    have hXi : φ (MvPolynomial.X i) ∈ V₁ := by
      dsimp only [V₁]; rw [span_homogeneousSubmodule_one_map]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [show wH i = φ (MvPolynomial.X i) - c i • uH by rw [hφ_X i]; abel]
    exact sub_mem hXi (Submodule.smul_mem _ _ huH_mem)
  let A_poly : H[X] := ∑ i : Fin m, monomial i.1 (c i • uH)
  let Q_W : H[X] := ∑ i : Fin m, monomial i.1 (wH i)
  let H_poly : H[X] := A_poly - Q_W
  have hFH_eq : fiberConeHomPoly φ = A_poly + Q_W := by
    ext d
    simp only [A_poly, Q_W, coeff_add, coeff_fiberConeHomPoly, coeff_sum_monomial_fin]
    split_ifs with hd
    · exact hφ_X ⟨d, hd⟩
    · simp
  have hH_coeff : ∀ j : ℕ, H_poly.coeff j ∈ V₁ ^ 1 := fun j ↦ by
    rw [pow_one]; simp only [H_poly, A_poly, Q_W, coeff_sub, coeff_sum_monomial_fin]
    split_ifs with hj
    · exact sub_mem (Submodule.smul_mem _ _ huH_mem) (hwH_V₁ ⟨j, hj⟩)
    · simp
  have hv_mem_H : wH i₁ ∈ coeffSpan k H_poly := by
    have hv_V₁ := hwH_V₁ i₁; dsimp only [V₁] at hv_V₁
    rw [span_homogeneousSubmodule_one_map] at hv_V₁
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hv_V₁
    simp only [hφ_X, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hα
    have hsum_zero : ∑ i : Fin m, α i * c i = 0 := huH_disj _ <| by
      rw [eq_sub_of_add_eq hα]
      exact sub_mem (Submodule.subset_span ⟨i₁, rfl⟩)
        (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hsum_w : ∑ i : Fin m, α i • wH i = wH i₁ := by rwa [hsum_zero, zero_smul, zero_add] at hα
    have hH_at : ∀ i : Fin m, H_poly.coeff i.1 = c i • uH - wH i := fun i ↦ by
      simp only [H_poly, A_poly, Q_W, coeff_sub, coeff_sum_monomial_fin, i.2, ↓reduceDIte]
    rw [show wH i₁ = ∑ i : Fin m, (-α i) • H_poly.coeff i.1 by
      simp only [hH_at, smul_sub, neg_smul, sub_neg_eq_add, Finset.sum_add_distrib, smul_smul,
        neg_mul, Finset.sum_neg_distrib, ← Finset.sum_smul, hsum_zero, zero_smul, neg_zero,
        zero_add, hsum_w]]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (mem_coeffSpan_of_coeff k H_poly i.1)
  have huv_mem : uH * wH i₁ ∈ coeffSpan k (fiberConeHomPoly φ * H_poly) :=
    hgauss H_poly hH_coeff ▸ Submodule.mul_mem_mul huH_mem hv_mem_H
  have hQW_sq : Q_W ^ 2 = 0 := by
    ext d; rw [sq, coeff_mul, coeff_zero]
    refine Finset.sum_eq_zero fun uv _ ↦ hWH_mul _ ?_ _ ?_ <;>
    · simp only [Q_W, coeff_sum_monomial_fin]
      split_ifs with h <;> [exact Submodule.subset_span ⟨⟨_, h⟩, rfl⟩; exact zero_mem _]
  have hprod_span : coeffSpan k (fiberConeHomPoly φ * H_poly) ≤ Submodule.span k {uH ^ 2} := by
    have hprod_eq : fiberConeHomPoly φ * H_poly = A_poly ^ 2 := by
      rw [hFH_eq]; dsimp only [H_poly]; rw [← sq_sub_sq, hQW_sq, sub_zero]
    rw [hprod_eq, coeffSpan_le_iff]; intro d
    rw [sq A_poly, coeff_mul]; refine sum_mem fun uv _ ↦ ?_
    simp only [A_poly, coeff_sum_monomial_fin]
    split_ifs with h₁ h₂
    · rw [smul_mul_smul_comm, ← sq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    all_goals simp
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hprod_span huv_mem)
  have hβ_ne : β ≠ 0 := by rintro rfl; rw [zero_smul] at hβ; exact huv_ne hβ.symm
  exact huH_not_uW (β⁻¹ • wH i₁) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₁, rfl⟩))
    (by rw [mul_smul_comm, eq_inv_smul_iff₀ hβ_ne]; exact hβ)

private lemma refute_fiberCone_case1_quot {k G' : Type u} [Field k] [CommRing G'] [Algebra k G']
    {m : ℕ} {J : Ideal (MvPolynomial (Fin m) k)} (c : Fin m → k) (s : Fin m → ℕ)
    (ψ : MvPolynomial (Fin m) k →ₐ[k] G') (hker_ψ : ∀ P ∈ J, ψ P = 0)
    (u' : G') (w' : Fin m → G') (hψ_X : ∀ i : Fin m, ψ (MvPolynomial.X i) = c i • u' + w' i)
    (hu'_mem : u' ∈ Submodule.map ψ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1))
    (hu'_nonnil : ∀ r : ℕ, u' ^ r ≠ 0) (hu'_reg : ∀ {x : G'}, u' * x = 0 → x = 0)
    (hw'_nil : ∀ i : Fin m, w' i ^ s i = 0) (hw'_ne : ∃ i₁ : Fin m, w' i₁ ≠ 0)
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q) :
    False := by
  classical
  let S := ∑ i : Fin m, s i + 1
  let I_W : Ideal G' := Ideal.span (Set.range w')
  have hIW_pow : I_W ^ S = ⊥ := ideal_span_range_pow_eq_bot w' s hw'_nil
  obtain ⟨i₁, hi₁_not⟩ : ∃ i₁ : Fin m, u' * w' i₁ ∉ I_W ^ 2 := by
    by_contra! hall_in
    have hmul_IW : ∀ x ∈ I_W, u' * x ∈ I_W ^ 2 := fun x hx ↦
      Submodule.span_induction (fun _ ⟨i, h⟩ ↦ h ▸ hall_in i) (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by
          rw [smul_eq_mul, mul_left_comm u' r a]
          exact (I_W ^ 2).mul_mem_left r ha) hx
    have hind : ∀ r : ℕ, ∀ x ∈ I_W, u' ^ r * x ∈ I_W ^ (r + 1) := by
      intro r; induction r with
      | zero => intro x hx; simpa [Submodule.pow_one] using hx
      | succ r ih =>
        intro x hx; rw [pow_succ' u' r, mul_assoc u']
        have hx' := ih x hx
        rw [Submodule.pow_succ, Submodule.mul_comm] at hx'
        refine Submodule.mul_induction_on hx' (fun a ha b hb ↦ ?_) fun _ _ ha hb ↦
          by rw [mul_add]; exact add_mem ha hb
        rcases r with _ | r
        · rw [← mul_assoc, show I_W ^ 2 = I_W ^ 2 * I_W ^ 0 by
            rw [Submodule.pow_zero, Submodule.mul_one]]
          exact Submodule.mul_mem_mul (hmul_IW a ha) hb
        · rw [← mul_assoc, show r + 1 + 1 + 1 = 2 + (r + 1) by omega,
            Submodule.pow_add _ (Nat.succ_ne_zero r)]
          exact Submodule.mul_mem_mul (hmul_IW a ha) hb
    obtain ⟨i₁, hi₁_ne⟩ := hw'_ne
    have hzero : u' ^ (S - 1) * w' i₁ = 0 := by
      have hmem := hind (S - 1) (w' i₁) (Ideal.subset_span ⟨i₁, rfl⟩)
      rwa [show S - 1 + 1 = S by omega, hIW_pow, Submodule.mem_bot] at hmem
    have hcancel : ∀ n : ℕ, ∀ {x : G'}, u' ^ n * x = 0 → x = 0 := by
      intro n; induction n with
      | zero => intro _ hx; simpa using hx
      | succ n ih =>
        intro _ hx; exact ih (hu'_reg (by rwa [pow_succ' u' n, mul_assoc u'] at hx))
    exact hi₁_ne (hcancel (S - 1) hzero)
  let I_W2 : Ideal G' := I_W ^ 2
  have : I_W2.IsTwoSided := ⟨fun b ha ↦ mul_comm _ b ▸ I_W2.mul_mem_left b ha⟩
  let q₂ := Ideal.Quotient.mkₐ k I_W2
  let φ : MvPolynomial (Fin m) k →ₐ[k] G' ⧸ I_W2 := q₂.comp ψ
  have hker_φ : ∀ P ∈ J, φ P = 0 := fun P hP ↦ by
    simp [φ, hker_ψ P hP]
  refine refute_square_zero_perturbation φ c (q₂ u') (fun i ↦ q₂ (w' i)) i₁
    (fun i ↦ by dsimp only [φ]; rw [AlgHom.comp_apply, hψ_X i, map_add, map_smul])
    (Submodule.mem_map.mpr
      (let ⟨P, hP, hPu⟩ := Submodule.mem_map.mp hu'_mem; ⟨P, hP, congr_arg q₂ hPu⟩))
    (fun x hx ↦ Submodule.span_induction
      (fun _ ⟨i, hi⟩ y hy ↦ hi ▸ Submodule.span_induction
        (fun _ ⟨j, hj⟩ ↦ hj ▸ by
          rw [← map_mul]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          have hsq : I_W2 = I_W * I_W := by
            dsimp only [I_W2]; rw [Submodule.pow_succ, Submodule.pow_one]
          exact hsq ▸ Submodule.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩)
            (Ideal.subset_span ⟨j, rfl⟩))
        (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
        (fun α a _ ha ↦ by rw [mul_smul_comm, ha, smul_zero]) hy)
      (by simp) (fun a b _ _ ha hb y hy ↦ by rw [add_mul, ha y hy, hb y hy, add_zero])
      (fun α a _ ha y hy ↦ by rw [smul_mul_assoc, ha y hy, smul_zero]) hx)
    (fun hr ↦ by
      have hpowS := Ideal.pow_mem_pow
        (Ideal.pow_le_self (by norm_num)
          (Ideal.Quotient.eq_zero_iff_mem.mp (map_pow q₂ u' 2 ▸ hr))) S
      rw [hIW_pow, Submodule.mem_bot, ← pow_mul] at hpowS; exact hu'_nonnil (2 * S) hpowS)
    (fun h0 ↦ hi₁_not (Ideal.Quotient.eq_zero_iff_mem.mp (map_mul q₂ u' (w' i₁) ▸ h0)))
    (fun y hy heq ↦ by
      have hy_id : y ∈ Submodule.map q₂.toLinearMap (I_W.restrictScalars k) := by
        refine (Submodule.span_le.mpr ?_) hy
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_map.mpr ⟨w' i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      obtain ⟨y', hy'_mem, rfl⟩ := Submodule.mem_map.mp hy_id
      have hdiff : u' ^ 2 - u' * y' ∈ I_W ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp
        (sub_eq_zero.mpr (by simpa [map_pow, map_mul] using heq))
      have hu2 : u' ^ 2 ∈ I_W := by
        simpa using add_mem (Ideal.pow_le_self (by norm_num) hdiff) (I_W.mul_mem_left u' hy'_mem)
      have hpowS := Ideal.pow_mem_pow hu2 S
      rw [hIW_pow, Submodule.mem_bot, ← pow_mul] at hpowS; exact hu'_nonnil (2 * S) hpowS)
    (hJ_gauss φ hker_φ 1)

private lemma refute_fiberCone_case1 {k : Type u} [Field k] {m : ℕ}
    {J : Ideal (MvPolynomial (Fin m) k)}
    (hJ_dim : ∀ N : ℕ, 1 ≤ N →
      2 ≤ Module.finrank k
        (Submodule.map (Ideal.Quotient.mkₐ k J).toLinearMap
          (MvPolynomial.homogeneousSubmodule (Fin m) k N)))
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q)
    (hcase1 : Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k J.radical).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k 1)) ≤ 1) :
    False := by
  classical
  let π := Ideal.Quotient.mkₐ k J
  obtain ⟨i₀, hXi₀⟩ : ∃ i₀ : Fin m, MvPolynomial.X i₀ ∉ J.radical := by
    by_contra! hall; choose r hr using hall
    let N := ∑ i : Fin m, r i + 1
    have hbot := ideal_span_range_pow_eq_bot (fun i : Fin m ↦ π (MvPolynomial.X i)) r fun i ↦ by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hr i)
    have hGN_bot : Submodule.map π.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k N) = ⊥ := by
      rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
        span_homogeneousSubmodule_one_map, eq_bot_iff]
      intro x hx; have hx' := mem_ideal_span_pow_of_mem_span_pow _ hx
      rw [hbot, Submodule.mem_bot] at hx'; exact (Submodule.mem_bot k).mpr hx'
    have h2 := hJ_dim N (by omega)
    dsimp only [π] at hGN_bot; rw [hGN_bot, finrank_bot] at h2; omega
  have hX_mem1 : ∀ i : Fin m, MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin m) k 1 :=
    fun i ↦ (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X k i)
  choose c hc_rad using fun i : Fin m ↦
    exists_sub_C_mul_mem_of_finrank_le_one hcase1 (hX_mem1 i₀) hXi₀ (hX_mem1 i)
  choose s hs_pow using hc_rad
  let G := MvPolynomial (Fin m) k ⧸ J
  let u : G := π (MvPolynomial.X i₀)
  let w : Fin m → G := fun i ↦ π (MvPolynomial.X i - MvPolynomial.C (c i) * MvPolynomial.X i₀)
  have hπ_X : ∀ i : Fin m, π (MvPolynomial.X i) = c i • u + w i := fun i ↦ by
    dsimp only [w, u]
    rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]; abel
  have hu_nonnil : ∀ r : ℕ, u ^ r ≠ 0 := fun r hr ↦
    hXi₀ ⟨r, Ideal.Quotient.eq_zero_iff_mem.mp (map_pow π _ r ▸ hr)⟩
  have hw_nil : ∀ i : Fin m, w i ^ s i = 0 := fun i ↦ by
    dsimp only [w]; rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs_pow i)
  let S := ∑ i : Fin m, s i + 1
  let 𝔮 : Ideal G :=
    { carrier := { x : G | ∃ M : ℕ, u ^ M * x = 0 }
      zero_mem' := ⟨0, mul_zero _⟩
      add_mem' := fun {x y} ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨M₁ + M₂, by
        rw [show u ^ (M₁ + M₂) * (x + y) = u ^ M₂ * (u ^ M₁ * x) + u ^ M₁ * (u ^ M₂ * y) by
          rw [pow_add]; ring, hM₁, hM₂, mul_zero, mul_zero, add_zero]⟩
      smul_mem' := fun r _ ⟨M, hM⟩ ↦ ⟨M, by rw [smul_eq_mul, mul_left_comm, hM, mul_zero]⟩ }
  let G' := G ⧸ 𝔮
  let q₁ := Ideal.Quotient.mkₐ k 𝔮
  let u' : G' := q₁ u
  let w' : Fin m → G' := fun i ↦ q₁ (w i)
  have hu'_nonnil : ∀ r : ℕ, u' ^ r ≠ 0 := fun r hr ↦ by
    obtain ⟨M, hM⟩ := Ideal.Quotient.eq_zero_iff_mem.mp (map_pow q₁ u r ▸ hr)
    exact hu_nonnil (M + r) (by rwa [pow_add])
  have hu'_reg : ∀ {x : G'}, u' * x = 0 → x = 0 := fun {x} hx ↦ by
    obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨M, hM⟩ := Ideal.Quotient.eq_zero_iff_mem.mp (map_mul q₁ u x₀ ▸ hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨M + 1, by rwa [pow_succ, mul_assoc]⟩
  have hw'_ne : ∃ i₁ : Fin m, w' i₁ ≠ 0 := by
    by_contra! hall0
    choose M_fn hM_fn using fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hall0 i)
    let M₀ := ∑ i : Fin m, M_fn i
    have huM₀ : ∀ i : Fin m, u ^ M₀ * w i = 0 := fun i ↦ by
      have hle : M_fn i ≤ M₀ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hM_fn i, mul_zero]
    let N := M₀ + S
    let U_u : Submodule k G := Submodule.span k {u}
    let W_sub : Submodule k G := Submodule.span k (Set.range w)
    have hG1_le : Submodule.map π.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ≤ U_u ⊔ W_sub := by
      rw [span_homogeneousSubmodule_one_map, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only; rw [SetLike.mem_coe, hπ_X i]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.subset_span ⟨i, rfl⟩)
    have hW_pow_S : ∀ b : ℕ, S ≤ b → W_sub ^ b = ⊥ := fun b hb ↦ eq_bot_iff.mpr fun x hx ↦ by
      have hx' : x ∈ Ideal.span (Set.range w) ^ S :=
        Ideal.pow_le_pow_right hb (mem_ideal_span_pow_of_mem_span_pow (Set.range w) hx)
      rw [ideal_span_range_pow_eq_bot w s hw_nil, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot k).mpr hx'
    have huW_kill : Submodule.span k ({u ^ M₀} : Set G) * W_sub = ⊥ := by
      rw [eq_bot_iff, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩; exact (Submodule.mem_bot k).mpr (huM₀ i)
    have hGN_le : Submodule.map π.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k N) ≤ Submodule.span k {u ^ N} := by
      rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow]
      refine (submodule_pow_mono hG1_le N).trans ((submodule_sup_pow_le U_u W_sub N).trans ?_)
      refine iSup_le fun a ↦ ?_
      by_cases haN : a.1 = N
      · rw [haN]; simp [U_u, Submodule.span_pow, Set.singleton_pow]
      · by_cases haM₀ : M₀ ≤ a.1
        · rw [show U_u ^ a.1 = Submodule.span k ({u ^ (a.1 - M₀)} : Set G) *
              Submodule.span k ({u ^ M₀} : Set G) by
              simp only [U_u, Submodule.span_pow, Set.singleton_pow, Submodule.span_mul_span,
                Set.singleton_mul_singleton, ← pow_add, Nat.sub_add_cancel haM₀],
            show W_sub ^ (N - a.1) = W_sub * W_sub ^ (N - a.1 - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N - a.1), Submodule.pow_succ,
                Submodule.mul_comm],
            mul_assoc (Submodule.span k {u ^ (a.1 - M₀)}),
            ← mul_assoc (Submodule.span k {u ^ M₀}), huW_kill, Submodule.bot_mul, Submodule.mul_bot]
          exact bot_le
        · rw [hW_pow_S (N - a.1) (by omega), Submodule.mul_bot]; exact bot_le
    let G_N := Submodule.map π.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k N)
    have : FiniteDimensional k G_N := finiteDimensional_homogeneousSubmodule_map π
    have hfin_le : Module.finrank k G_N ≤ Module.finrank k (Submodule.span k ({u ^ N} : Set G)) :=
      Submodule.finrank_mono hGN_le
    dsimp only [G_N, π] at hfin_le
    have := (finrank_span_singleton (K := k) (hu_nonnil N)).le
    have := hJ_dim N (by omega); omega
  let ψ : MvPolynomial (Fin m) k →ₐ[k] G' := q₁.comp π
  refine refute_fiberCone_case1_quot c s ψ
    (fun P hP ↦ by
      have h0 : π P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hP
      dsimp only [ψ]; rw [AlgHom.comp_apply, h0, map_zero])
    u' w'
    (fun i ↦ by
      dsimp only [ψ, u', w', u, w]
      rw [AlgHom.comp_apply, hπ_X i, map_add, map_smul])
    (Submodule.mem_map.mpr ⟨MvPolynomial.X i₀, hX_mem1 i₀, rfl⟩)
    hu'_nonnil hu'_reg
    (fun i ↦ by dsimp only [w']; rw [← map_pow, hw_nil i, map_zero])
    hw'_ne hJ_gauss

private lemma coeff_eq_zero_of_mem_colon_pow {k : Type*} [Field k] {m : ℕ}
    {𝔯 : Ideal (MvPolynomial (Fin m) k)} (h𝔯_rad : 𝔯.IsRadical)
    {U W : MvPolynomial (Fin m) k} (hUW : W * U ∈ 𝔯) (hU_not : U ∉ 𝔯)
    {e : ℕ} (he : 1 ≤ e) {c₁ c₂ : k}
    (hmem : MvPolynomial.C c₁ * U ^ e + MvPolynomial.C c₂ * W ^ e ∈ 𝔯.colon ({U} : Set _)) :
    c₁ = 0 := by
  by_contra hc₁
  have h1 : (MvPolynomial.C c₁ * U ^ e + MvPolynomial.C c₂ * W ^ e) * U ∈ 𝔯 := by
    simpa [smul_eq_mul] using Submodule.mem_colon_singleton.mp hmem
  have hWU : MvPolynomial.C c₂ * W ^ e * U ∈ 𝔯 := by
    rw [show MvPolynomial.C c₂ * W ^ e * U = (MvPolynomial.C c₂ * W ^ (e - 1)) * (W * U) by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
      ring]
    exact 𝔯.mul_mem_left _ hUW
  have h2 : MvPolynomial.C c₁ * U ^ (e + 1) ∈ 𝔯 := by
    simpa [show (MvPolynomial.C c₁ * U ^ e + MvPolynomial.C c₂ * W ^ e) * U -
      MvPolynomial.C c₂ * W ^ e * U = MvPolynomial.C c₁ * U ^ (e + 1) by ring] using sub_mem h1 hWU
  exact hU_not <| h𝔯_rad ⟨e + 1, by
    simpa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc₁] using
      𝔯.mul_mem_left (MvPolynomial.C c₁⁻¹) h2⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma refute_fiberCone_not_isPrime {k : Type u} [Field k] {m : ℕ}
    {J 𝔯 : Ideal (MvPolynomial (Fin m) k)}
    (hJ_le : J ≤ 𝔯)
    (h𝔯_hom : 𝔯.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    (h𝔯_rad : 𝔯.IsRadical)
    (h𝔯_dim : 2 ≤ Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k 𝔯).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k 1)))
    (h𝔯_max : ∀ 𝔯' : Ideal (MvPolynomial (Fin m) k),
      J ≤ 𝔯' → 𝔯'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) →
      𝔯'.IsRadical →
      2 ≤ Module.finrank k
        (Submodule.map (Ideal.Quotient.mkₐ k 𝔯').toLinearMap
          (MvPolynomial.homogeneousSubmodule (Fin m) k 1)) →
      𝔯 ≤ 𝔯' → 𝔯' = 𝔯)
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q)
    (hnot_prime : ¬ 𝔯.IsPrime) :
    False := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin m) k
  have hcolon_finrank : ∀ {h g : MvPolynomial (Fin m) k},
      SetLike.IsHomogeneousElem 𝒜 h → h ∉ 𝔯 → g ∉ 𝔯 → g * h ∈ 𝔯 →
      Module.finrank k (Submodule.map (Ideal.Quotient.mkₐ k (𝔯.colon ({h} : Set _))).toLinearMap
        (𝒜 1)) ≤ 1 := fun {h g} hh hh_not hg_not hgh ↦ by
    let 𝔠 := 𝔯.colon ({h} : Set _)
    have hle : 𝔯 ≤ 𝔠 := fun z hz ↦ Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right h hz)
    have h𝔠_rad : 𝔠.IsRadical := fun z ⟨n, hzn⟩ ↦ by
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hzn ⊢
      rcases n with _ | n
      · simp only [pow_zero, one_mul] at hzn; exact absurd hzn hh_not
      · exact h𝔯_rad ⟨n + 1, by
          rw [show (z * h) ^ (n + 1) = (z ^ (n + 1) * h) * h ^ n by ring]
          exact 𝔯.mul_mem_right (h ^ n) hzn⟩
    by_contra! hgt
    exact hg_not (h𝔯_max 𝔠 (hJ_le.trans hle) (h𝔯_hom.colon_singleton hh) h𝔠_rad
      (Nat.succ_le_of_lt hgt) hle ▸ Submodule.mem_colon_singleton.mpr hgh)
  have hex_ker : ∀ {𝔠 : Ideal (MvPolynomial (Fin m) k)} (hle : 𝔯 ≤ 𝔠),
      Module.finrank k (Submodule.map (Ideal.Quotient.mkₐ k 𝔠).toLinearMap (𝒜 1)) ≤ 1 →
      ∃ P ∈ 𝒜 1, P ∉ 𝔯 ∧ P ∈ 𝔠 := fun {𝔠} hle hfin ↦ by
    let π_𝔯 := Ideal.Quotient.mkₐ k 𝔯
    let π_𝔠 := Ideal.Quotient.mkₐ k 𝔠
    let A₁ := Submodule.map π_𝔯.toLinearMap (𝒜 1)
    let C₁ := Submodule.map π_𝔠.toLinearMap (𝒜 1)
    have : FiniteDimensional k A₁ := finiteDimensional_homogeneousSubmodule_map π_𝔯
    have : FiniteDimensional k C₁ := finiteDimensional_homogeneousSubmodule_map π_𝔠
    let fac := (Ideal.Quotient.factorₐ k hle).toLinearMap
    let T : A₁ →ₗ[k] C₁ :=
      { toFun := fun x ↦ ⟨fac x.1, let ⟨P, hP, hPx⟩ := Submodule.mem_map.mp x.2
          hPx ▸ Submodule.mem_map.mpr ⟨P, hP, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add fac x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul fac c x.1) }
    have hrng : Module.finrank k T.range ≤ 1 := (Submodule.finrank_le T.range).trans hfin
    have hsum := LinearMap.finrank_range_add_finrank_ker T; dsimp only [A₁, π_𝔯, 𝒜] at hsum
    obtain ⟨⟨x, hxA₁⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h0 ↦ by rw [h0, finrank_bot] at hsum; omega : T.ker ≠ ⊥)
    obtain ⟨P, hP_mem, rfl⟩ := Submodule.mem_map.mp hxA₁
    exact ⟨P, hP_mem, fun hP𝔯 ↦ hx_ne (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hP𝔯)),
      Ideal.Quotient.eq_zero_iff_mem.mp (congr_arg Subtype.val hx_ker)⟩
  have h𝔯_ne_top : 𝔯 ≠ ⊤ := by
    rintro rfl
    have : Subsingleton (MvPolynomial (Fin m) k ⧸ (⊤ : Ideal (MvPolynomial (Fin m) k))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have h0 : Module.finrank k
        (Submodule.map (Ideal.Quotient.mkₐ k (⊤ : Ideal (MvPolynomial (Fin m) k))).toLinearMap
          (𝒜 1)) = 0 := Module.finrank_zero_of_subsingleton
    dsimp only [𝒜] at h0; omega
  have hnot_all : ¬ ∀ {x y : MvPolynomial (Fin m) k},
      SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ 𝔯 → x ∈ 𝔯 ∨ y ∈ 𝔯 := fun hall ↦
    hnot_prime ((h𝔯_hom.isPrime_iff).mpr ⟨h𝔯_ne_top, hall⟩)
  push Not at hnot_all
  obtain ⟨x, y, hx_hom, _, hxy, hx_not, hy_not⟩ := hnot_all
  obtain ⟨W_poly, hW_mem1, hW_not, hWx⟩ := hex_ker
    (fun z hz ↦ Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right x hz))
    (hcolon_finrank hx_hom hx_not hy_not (mul_comm x y ▸ hxy))
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hWx
  obtain ⟨V_poly, hV_mem1, hV_not, hVW⟩ := hex_ker
    (fun z hz ↦ Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right W_poly hz))
    (hcolon_finrank ⟨1, hW_mem1⟩ hW_not hx_not (mul_comm W_poly x ▸ hWx))
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hVW
  have hWV : W_poly * V_poly ∈ 𝔯 := mul_comm V_poly W_poly ▸ hVW
  let 𝔠_V := 𝔯.colon ({V_poly} : Set _); let 𝔠_W := 𝔯.colon ({W_poly} : Set _)
  have hV_not_cV : V_poly ∉ 𝔠_V := fun h ↦
    hV_not (h𝔯_rad ⟨2, sq V_poly ▸ Submodule.mem_colon_singleton.mp h⟩)
  have hW_not_cW : W_poly ∉ 𝔠_W := fun h ↦
    hW_not (h𝔯_rad ⟨2, sq W_poly ▸ Submodule.mem_colon_singleton.mp h⟩)
  let 𝔦 := 𝔠_V ⊓ 𝔠_W; let B := MvPolynomial (Fin m) k ⧸ 𝔦
  let φ : MvPolynomial (Fin m) k →ₐ[k] B := Ideal.Quotient.mkₐ k 𝔦
  have hker_φ : ∀ P ∈ J, φ P = 0 := fun P hP ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    ⟨Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right V_poly (hJ_le hP)),
     Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right W_poly (hJ_le hP))⟩
  let vB : B := φ V_poly; let wB : B := φ W_poly
  have hvw_zero : vB * wB = 0 := by
    dsimp only [vB, wB]; rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right V_poly hVW),
       Submodule.mem_colon_singleton.mpr (𝔯.mul_mem_right W_poly hVW)⟩
  have hfin_V := hcolon_finrank ⟨1, hV_mem1⟩ hV_not hW_not hWV
  have hfin_W := hcolon_finrank ⟨1, hW_mem1⟩ hW_not hx_not (mul_comm W_poly x ▸ hWx)
  choose α β hφ_X using fun i : Fin m ↦ show ∃ α β : k, φ (MvPolynomial.X i) = α • vB + β • wB by
    have hXi := (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X k i)
    obtain ⟨α, hα⟩ := exists_sub_C_mul_mem_of_finrank_le_one hfin_V hV_mem1 hV_not_cV hXi
    obtain ⟨β, hβ⟩ := exists_sub_C_mul_mem_of_finrank_le_one hfin_W hW_mem1 hW_not_cW hXi
    refine ⟨α, β, sub_eq_zero.mp ?_⟩
    have h0 : φ (MvPolynomial.X i - MvPolynomial.C α * V_poly - MvPolynomial.C β * W_poly) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ⟨sub_mem hα (𝔠_V.mul_mem_left _ (Submodule.mem_colon_singleton.mpr hWV)), by
          rw [show MvPolynomial.X i - MvPolynomial.C α * V_poly - MvPolynomial.C β * W_poly =
            (MvPolynomial.X i - MvPolynomial.C β * W_poly) - MvPolynomial.C α * V_poly by ring]
          exact sub_mem hβ (𝔠_W.mul_mem_left _ (Submodule.mem_colon_singleton.mpr hVW))⟩
    rw [map_sub, map_sub, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def] at h0
    change φ (MvPolynomial.X i) - α • vB - β • wB = 0 at h0; rwa [sub_sub] at h0
  have hlin_pow : ∀ {e : ℕ} (he : 1 ≤ e) (c₁ c₂ : k),
      c₁ • vB ^ e + c₂ • wB ^ e = 0 → c₁ = 0 ∧ c₂ = 0 := fun {e} he c₁ c₂ h0 ↦ by
    have hmem : MvPolynomial.C c₁ * V_poly ^ e + MvPolynomial.C c₂ * W_poly ^ e ∈ 𝔦 :=
      Ideal.Quotient.eq_zero_iff_mem.mp <|
        (by simp [vB, wB, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def] :
          φ (MvPolynomial.C c₁ * V_poly ^ e + MvPolynomial.C c₂ * W_poly ^ e) =
            c₁ • vB ^ e + c₂ • wB ^ e).trans h0
    exact ⟨coeff_eq_zero_of_mem_colon_pow h𝔯_rad hWV hV_not he hmem.1,
      coeff_eq_zero_of_mem_colon_pow h𝔯_rad hVW hW_not he
        (add_comm (MvPolynomial.C c₁ * V_poly ^ e) (MvPolynomial.C c₂ * W_poly ^ e) ▸ hmem.2)⟩
  let p : k[X] := ∑ i : Fin m, monomial i.1 (α i)
  let q : k[X] := ∑ i : Fin m, monomial i.1 (β i)
  let H_B : B[X] := C vB * q.map (algebraMap k B) + C wB * p.map (algebraMap k B)
  have hFB_eq : fiberConeHomPoly φ =
      C vB * p.map (algebraMap k B) + C wB * q.map (algebraMap k B) := by
    ext d; simp only [p, q, Polynomial.map_sum, map_monomial, coeff_add, coeff_C_mul,
      coeff_fiberConeHomPoly, coeff_sum_monomial_fin]
    split_ifs with hd
    · rw [hφ_X ⟨d, hd⟩, mul_comm vB, mul_comm wB, ← Algebra.smul_def, ← Algebra.smul_def]
    · simp
  have hvB_mem : vB ∈ Submodule.map φ.toLinearMap (𝒜 1) := Submodule.mem_map_of_mem hV_mem1
  have hwB_mem : wB ∈ Submodule.map φ.toLinearMap (𝒜 1) := Submodule.mem_map_of_mem hW_mem1
  have hHB_coeff : ∀ j : ℕ, H_B.coeff j ∈ Submodule.map φ.toLinearMap (𝒜 1) ^ 1 := fun j ↦ by
    rw [pow_one]; simp only [H_B, coeff_add, coeff_C_mul, coeff_map, mul_comm vB, mul_comm wB,
      ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ _ hvB_mem) (Submodule.smul_mem _ _ hwB_mem)
  have hvB_in_HB : vB ∈ coeffSpan k H_B := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (span_homogeneousSubmodule_one_map φ ▸ hwB_mem)
    simp only [hφ_X, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hc
    obtain ⟨hcα, hcβ⟩ := hlin_pow le_rfl (∑ i : Fin m, c i * α i) ((∑ i : Fin m, c i * β i) - 1)
      (by simp only [pow_one, sub_smul, one_smul, ← add_sub_assoc, hc, sub_self])
    have hHB_at : ∀ i : Fin m, H_B.coeff i.1 = β i • vB + α i • wB := fun i ↦ by
      simp only [H_B, p, q, coeff_add, coeff_C_mul, coeff_map, coeff_sum_monomial_fin, i.2,
        ↓reduceDIte, mul_comm vB, mul_comm wB]
      rw [← Algebra.smul_def, ← Algebra.smul_def]
    rw [show vB = ∑ i : Fin m, c i • H_B.coeff i.1 by
      simp only [hHB_at, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
        sub_eq_zero.mp hcβ, hcα, one_smul, zero_smul, add_zero]]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (mem_coeffSpan_of_coeff k H_B i.1)
  have hv2_mem : vB ^ 2 ∈ coeffSpan k (fiberConeHomPoly φ * H_B) := by
    rw [hJ_gauss φ hker_φ 1 H_B hHB_coeff, sq]; exact Submodule.mul_mem_mul hvB_mem hvB_in_HB
  have hprod_eq :
      fiberConeHomPoly φ * H_B = C (vB ^ 2 + wB ^ 2) * (p * q).map (algebraMap k B) := by
    rw [hFB_eq]; dsimp only [H_B]
    have hCvw : C vB * C wB = (0 : B[X]) := by rw [← C_mul, hvw_zero, C_0]
    have hCwv : C wB * C vB = (0 : B[X]) := by rw [← C_mul, mul_comm, hvw_zero, C_0]
    rw [Polynomial.map_mul, C_add, C_pow, C_pow]
    calc
      (C vB * p.map (algebraMap k B) + C wB * q.map (algebraMap k B)) *
          (C vB * q.map (algebraMap k B) + C wB * p.map (algebraMap k B)) =
          C vB ^ 2 * (p.map (algebraMap k B) * q.map (algebraMap k B)) +
            (C vB * C wB) * (p.map (algebraMap k B) * p.map (algebraMap k B)) +
            (C wB * C vB) * (q.map (algebraMap k B) * q.map (algebraMap k B)) +
            C wB ^ 2 * (q.map (algebraMap k B) * p.map (algebraMap k B)) := by ring
      _ = C vB ^ 2 * (p.map (algebraMap k B) * q.map (algebraMap k B)) +
            C wB ^ 2 * (p.map (algebraMap k B) * q.map (algebraMap k B)) := by
          rw [hCvw, hCwv, zero_mul, zero_mul, add_zero, add_zero,
            mul_comm (q.map (algebraMap k B)) (p.map (algebraMap k B))]
      _ = (C vB ^ 2 + C wB ^ 2) * (p.map (algebraMap k B) * q.map (algebraMap k B)) := by ring
  have hprod_span :
      coeffSpan k (fiberConeHomPoly φ * H_B) ≤ Submodule.span k {vB ^ 2 + wB ^ 2} := by
    rw [hprod_eq, coeffSpan_le_iff]; intro d
    rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp (hprod_span hv2_mem)
  obtain ⟨hγ1, hγ0⟩ := hlin_pow (e := 2) (by norm_num) (γ - 1) γ
    (by rw [sub_smul, one_smul, sub_add_eq_add_sub, ← smul_add, hγ, sub_self])
  rw [hγ0, zero_sub, neg_eq_zero] at hγ1; exact one_ne_zero hγ1

private lemma refute_fiberCone_isPrime {k : Type u} [Field k] {m : ℕ}
    {J 𝔯 : Ideal (MvPolynomial (Fin m) k)}
    (hJ_le : J ≤ 𝔯)
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q)
    (h𝔯_dim : 2 ≤ Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k 𝔯).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k 1)))
    (h𝔯_prime : 𝔯.IsPrime) :
    False := by
  classical
  let A := MvPolynomial (Fin m) k ⧸ 𝔯
  have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime 𝔯).mpr h𝔯_prime
  let L := FractionRing A
  let π_𝔯 := Ideal.Quotient.mkₐ k 𝔯
  let ι := IsScalarTower.toAlgHom k A L
  let φ : MvPolynomial (Fin m) k →ₐ[k] L := ι.comp π_𝔯
  have hker_φ : ∀ P ∈ J, φ P = 0 := fun P hP ↦ by
    have h0 : π_𝔯 P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ_le hP); simp [φ, h0]
  let A₁ := Submodule.map π_𝔯.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1)
  let W₁ := Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1)
  have : FiniteDimensional k A₁ := finiteDimensional_homogeneousSubmodule_map π_𝔯
  have : FiniteDimensional k W₁ := finiteDimensional_homogeneousSubmodule_map φ
  have hι_inj : Function.Injective ι := IsFractionRing.injective A L
  have hW₁_eq : W₁ = Submodule.map ι.toLinearMap A₁ := by
    dsimp only [W₁, A₁, φ]
    rw [AlgHom.comp_toLinearMap, Submodule.map_comp]
  let e_A₁ : A₁ ≃ₗ[k] Submodule.map ι.toLinearMap A₁ :=
    A₁.equivMapOfInjective ι.toLinearMap hι_inj
  have hW₁_dim : 2 ≤ Module.finrank k W₁ := by
    rw [hW₁_eq, ← e_A₁.finrank_eq]; exact h𝔯_dim
  obtain ⟨u, hu_W₁, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h0 ↦ by rw [h0, finrank_bot] at hW₁_dim; omega : W₁ ≠ ⊥)
  let V : Submodule k L := Submodule.map (LinearMap.mulLeft k u⁻¹) W₁
  have : FiniteDimensional k V := Module.Finite.map _ _
  let e_V : W₁ ≃ₗ[k] V :=
    W₁.equivMapOfInjective (LinearMap.mulLeft k u⁻¹) (mul_right_injective₀ (inv_ne_zero hu_ne))
  have hV_dim : 2 ≤ Module.finrank k V := e_V.finrank_eq ▸ hW₁_dim
  have h1V : (1 : L) ∈ V := ⟨u, hu_W₁, inv_mul_cancel₀ hu_ne⟩
  let f₀ : L[X] := C u⁻¹ * fiberConeHomPoly φ
  obtain ⟨i_u, hi_u_ne⟩ : ∃ i : Fin m, φ (MvPolynomial.X i) ≠ 0 := by
    by_contra! hall
    have hbot : W₁ = ⊥ := by
      rw [eq_bot_iff, show W₁ = _ from span_homogeneousSubmodule_one_map φ, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact (Submodule.mem_bot k).mpr (hall i)
    exact hu_ne ((Submodule.mem_bot k).mp (hbot ▸ hu_W₁))
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun q ↦ q.coeff i_u.1) h0
    simp only [f₀, coeff_C_mul, coeff_fiberConeHomPoly, i_u.2, ↓reduceDIte, coeff_zero] at this
    exact hi_u_ne ((mul_eq_zero.mp this).resolve_left (inv_ne_zero hu_ne))
  have hV_span : V = Submodule.span k {u⁻¹} * W₁ := by
    refine le_antisymm ?_ (Submodule.mul_le.mpr ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact Submodule.mul_mem_mul (Submodule.subset_span rfl) hw
    · intro a ha w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      exact ⟨c • w, W₁.smul_mem c hw, by simp⟩
  have hVN_eq : ∀ N : ℕ, V ^ N = Submodule.span k {u⁻¹ ^ N} * W₁ ^ N := fun N ↦ by
    rw [hV_span, mul_pow, Submodule.span_pow, Set.singleton_pow]
  have hgauss_V : ∀ (N : ℕ) (H : L[X]), (∀ j : ℕ, H.coeff j ∈ V ^ N) →
      coeffSpan k (f₀ * H) = V * coeffSpan k H := fun N H hH ↦ by
    let H' : L[X] := C (u ^ N) * H
    have hH'_coeff : ∀ j : ℕ, H'.coeff j ∈ W₁ ^ N := fun j ↦ by
      have hj := hH j; rw [hVN_eq N] at hj
      have hmem : u ^ N * H.coeff j ∈ W₁ ^ N := by
        refine Submodule.mul_induction_on hj (fun a ha b hb ↦ ?_) fun a b ha hb ↦ by
          rw [mul_add]; exact add_mem ha hb
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
        rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne,
          one_pow, one_mul]
        exact (W₁ ^ N).smul_mem c hb
      dsimp only [H']; rw [coeff_C_mul]; exact hmem
    have hg := hJ_gauss φ hker_φ N H' hH'_coeff
    have hF_H' : C (u⁻¹ ^ (N + 1)) * (fiberConeHomPoly φ * H') = f₀ * H := by
      dsimp only [f₀, H']
      have hu1 : u⁻¹ ^ (N + 1) * u ^ N = u⁻¹ := by
        rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hu_ne, one_pow, mul_one]
      calc
        C (u⁻¹ ^ (N + 1)) * (fiberConeHomPoly φ * (C (u ^ N) * H))
          = C (u⁻¹ ^ (N + 1) * u ^ N) * fiberConeHomPoly φ * H := by
            rw [C_mul]; ring
        _ = C u⁻¹ * fiberConeHomPoly φ * H := by rw [hu1]
    have hmap_lhs : Submodule.map (LinearMap.mulLeft k (u⁻¹ ^ (N + 1)))
        (coeffSpan k (fiberConeHomPoly φ * H')) = coeffSpan k (f₀ * H) := by
      rw [← hF_H', coeffSpan_eq_span_range, coeffSpan_eq_span_range, Submodule.map_span,
        ← Set.range_comp]
      congr 2; funext d; simp [coeff_C_mul]
    have hmap_rhs : Submodule.map (LinearMap.mulLeft k (u⁻¹ ^ (N + 1))) (W₁ * coeffSpan k H') =
        V * coeffSpan k H := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.mul_le.mpr ?_))
        (Submodule.mul_le.mpr ?_)
      · intro w hw y hy
        rw [coeffSpan_eq_span_range k H'] at hy
        refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by
            change (LinearMap.mulLeft k (u⁻¹ ^ (N + 1))) (w * (a + b)) ∈ V * coeffSpan k H
            rw [mul_add, map_add]; exact add_mem ha hb)
          (fun c a _ ha ↦ by
            change (LinearMap.mulLeft k (u⁻¹ ^ (N + 1))) (w * (c • a)) ∈ V * coeffSpan k H
            rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ _ ha) hy
        subst hj
        change u⁻¹ ^ (N + 1) * (w * (C (u ^ N) * H).coeff j) ∈ V * coeffSpan k H
        rw [coeff_C_mul, show u⁻¹ ^ (N + 1) * (w * (u ^ N * H.coeff j)) =
          (u⁻¹ * w) * ((u⁻¹ * u) ^ N * H.coeff j) by rw [pow_succ', mul_pow]; ring,
          inv_mul_cancel₀ hu_ne, one_pow, one_mul]
        exact Submodule.mul_mem_mul ⟨w, hw, rfl⟩ (mem_coeffSpan_of_coeff k H j)
      · rintro _ ⟨w, hw, rfl⟩ y hy
        rw [coeffSpan_eq_span_range k H] at hy
        refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
          (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hy
        subst hj
        refine ⟨w * H'.coeff j, Submodule.mul_mem_mul hw (mem_coeffSpan_of_coeff k H' j), ?_⟩
        dsimp only [H']
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, coeff_C_mul,
          show u⁻¹ ^ (N + 1) * (w * (u ^ N * H.coeff j)) =
            (u⁻¹ * w) * ((u⁻¹ * u) ^ N * H.coeff j) by rw [pow_succ', mul_pow]; ring,
          inv_mul_cancel₀ hu_ne, one_pow, one_mul]
    rw [← hmap_lhs, hg, hmap_rhs]
  have hV_le := finrank_le_one_of_coeffSpan_mul h1V hf₀_ne hgauss_V
  omega

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma refute_fiberCone {k : Type u} [Field k] {m : ℕ}
    {J : Ideal (MvPolynomial (Fin m) k)}
    (hJ_hom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    (hJ_dim : ∀ N : ℕ, 1 ≤ N →
      2 ≤ Module.finrank k
        (Submodule.map (Ideal.Quotient.mkₐ k J).toLinearMap
          (MvPolynomial.homogeneousSubmodule (Fin m) k N)))
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q) :
    False := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin m) k
  by_cases hcase1 :
      Module.finrank k (Submodule.map (Ideal.Quotient.mkₐ k J.radical).toLinearMap (𝒜 1)) ≤ 1
  · exact refute_fiberCone_case1 hJ_dim hJ_gauss hcase1
  · let S_rad : Set (Ideal (MvPolynomial (Fin m) k)) :=
      { 𝔯 | J ≤ 𝔯 ∧ 𝔯.IsHomogeneous 𝒜 ∧ 𝔯.IsRadical ∧
        2 ≤ Module.finrank k (Submodule.map (Ideal.Quotient.mkₐ k 𝔯).toLinearMap (𝒜 1)) }
    have hrad_mem : J.radical ∈ S_rad :=
      ⟨Ideal.le_radical, hJ_hom.radical, Ideal.radical_isRadical J, by omega⟩
    obtain ⟨𝔯, ⟨hJ_le, h𝔯_hom, h𝔯_rad, h𝔯_dim⟩, h𝔯_max⟩ :=
      (set_has_maximal_iff_noetherian.mpr
        (inferInstance : IsNoetherian (MvPolynomial (Fin m) k) (MvPolynomial (Fin m) k)))
        S_rad ⟨J.radical, hrad_mem⟩
    by_cases hprime : Ideal.IsPrime 𝔯
    · exact refute_fiberCone_isPrime hJ_le hJ_gauss h𝔯_dim hprime
    · exact refute_fiberCone_not_isPrime hJ_le h𝔯_hom h𝔯_rad h𝔯_dim
        (fun 𝔯' h1 h2 h3 h4 hle ↦ (eq_of_le_of_not_lt hle (h𝔯_max 𝔯' ⟨h1, h2, h3, h4⟩)).symm)
        hJ_gauss hprime

end Refutation

section PublicTheorems

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Lucas graded fiber-cone rank-one theorem**: if `k` is a field and `J` is a homogeneous ideal
of `MvPolynomial (Fin m) k` satisfying the universal `k`-algebra Gaussian coefficient-span identity
for `fiberConeHomPoly φ`, then there exists `N ≥ 1` such that the degree-`N` graded piece of
`MvPolynomial (Fin m) k ⧸ J` has `k`-dimension at most `1`. -/
theorem exists_finrank_homogeneousSubmodule_quotient_le_one {k : Type u} [Field k] {m : ℕ}
    {J : Ideal (MvPolynomial (Fin m) k)}
    (hJ_hom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    (hJ_gauss : ∀ {Q : Type u} [CommRing Q] [Algebra k Q]
      (φ : MvPolynomial (Fin m) k →ₐ[k] Q), (∀ P ∈ J, φ P = 0) →
      ∀ (N : ℕ) (H_Q : Q[X]),
        (∀ j : ℕ, H_Q.coeff j ∈
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) ^ N) →
        coeffSpan k (fiberConeHomPoly φ * H_Q) =
          Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin m) k 1) *
            coeffSpan k H_Q) :
    ∃ N : ℕ, 1 ≤ N ∧ Module.finrank k
      (Submodule.map (Ideal.Quotient.mkₐ k J).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin m) k N)) ≤ 1 := by
  by_contra! hdim
  exact refute_fiberCone hJ_hom hdim hJ_gauss

end PublicTheorems

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For `m = 1` and `J = ⊥` over `ℚ`, every hypothesis of
`Polynomial.exists_finrank_homogeneousSubmodule_quotient_le_one` holds unconditionally, and every
homogeneous piece of the quotient has `ℚ`-dimension at most `1`. -/
theorem fiberCone_rank_one_rat_one_var :
    let J : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) ∧
      (∀ {Q : Type} [CommRing Q] [Algebra ℚ Q]
        (φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Q), (∀ P ∈ J, φ P = 0) →
        ∀ (N : ℕ) (H_Q : Q[X]),
          (∀ j : ℕ, H_Q.coeff j ∈
            Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 1) ^ N) →
          coeffSpan ℚ (fiberConeHomPoly φ * H_Q) =
            Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 1) *
              coeffSpan ℚ H_Q) ∧
      (∀ N : ℕ, Module.finrank ℚ
        (Submodule.map (Ideal.Quotient.mkₐ ℚ J).toLinearMap
          (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ N)) ≤ 1) := by
  intro J
  refine ⟨Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ),
    fun {Q} _ _ φ _ _ H_Q _ ↦ ?_, fun N ↦ ?_⟩
  · have hF_eq : fiberConeHomPoly φ = C (φ (MvPolynomial.X 0)) := by
      ext d
      rw [coeff_fiberConeHomPoly, coeff_C]
      rcases d with _ | d
      · simp
      · simp [show ¬ d + 1 < 1 by omega]
    rw [hF_eq, span_homogeneousSubmodule_one_map]
    have hspan_eq : Submodule.span ℚ (Set.range fun i : Fin 1 ↦ φ (MvPolynomial.X i)) =
        Submodule.span ℚ {φ (MvPolynomial.X 0)} := by
      congr 1; ext x; constructor
      · rintro ⟨i, rfl⟩; fin_cases i; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rw [hspan_eq]
    refine le_antisymm ?_ ?_
    · rw [coeffSpan_le_iff]; intro d
      rw [coeff_C_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span rfl) (mem_coeffSpan_of_coeff ℚ H_Q d)
    · rw [coeffSpan_eq_span_range ℚ H_Q, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, rfl, _, ⟨d, rfl⟩, rfl⟩
      rw [SetLike.mem_coe]
      change φ (MvPolynomial.X 0) * H_Q.coeff d ∈ coeffSpan ℚ (C (φ (MvPolynomial.X 0)) * H_Q)
      rw [← coeff_C_mul]
      exact mem_coeffSpan_of_coeff ℚ (C (φ (MvPolynomial.X 0)) * H_Q) d
  · let π := Ideal.Quotient.mkₐ ℚ J
    have hle : Submodule.map π.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ N) ≤
        Submodule.span ℚ {π (MvPolynomial.X 0 ^ N)} := by
      rintro _ ⟨P, hP, rfl⟩
      have hP_hom : P.IsHomogeneous N := (MvPolynomial.mem_homogeneousSubmodule N P).mp hP
      have hP_eq : P = P.coeff (Finsupp.single 0 N) • (MvPolynomial.X 0 ^ N) := by
        conv_lhs => rw [MvPolynomial.as_sum P]
        have hsupp : ∀ d ∈ P.support, d = Finsupp.single 0 N := fun d hd ↦ by
          have hdeg : ∑ i : Fin 1, d i = N := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_one] using
              hP_hom (MvPolynomial.mem_support_iff.mp hd)
          exact Finsupp.ext fun i ↦ by fin_cases i; simpa using hdeg
        rw [Finset.sum_eq_single (Finsupp.single 0 N)]
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        · intro d hd hne; exact absurd (hsupp d hd) hne
        · intro hnot
          simp [MvPolynomial.notMem_support_iff.mp hnot]
      rw [hP_eq, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have : FiniteDimensional ℚ
        (Submodule.map π.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ N)) :=
      finiteDimensional_homogeneousSubmodule_map π
    have : FiniteDimensional ℚ (Submodule.span ℚ {π (MvPolynomial.X 0 ^ N)}) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card (R := ℚ) {π (MvPolynomial.X 0 ^ N)}).trans (by simp))

/-- For `m = 2` and `J = ⊥` over `ℚ`, the degree-`1` piece of the quotient has `ℚ`-dimension at
least `2`, and the `ℚ`-algebra homomorphism `φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] FractionRing ℚ[X]`
sending `(X 0, X 1) ↦ (1, X)` fails the Gaussian coefficient-span identity. -/
theorem not_fiberCone_gaussian_rat_two_vars :
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := ⊥
    let xK : FractionRing ℚ[X] := algebraMap ℚ[X] (FractionRing ℚ[X]) X
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] FractionRing ℚ[X] := MvPolynomial.aeval ![1, xK]
    let H_Q : (FractionRing ℚ[X])[X] := 1 - C xK * X
    2 ≤ Module.finrank ℚ
      (Submodule.map (Ideal.Quotient.mkₐ ℚ J).toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1)) ∧
      (∀ P ∈ J, φ P = 0) ∧
      (∀ j : ℕ, H_Q.coeff j ∈
        Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1) ^ 1) ∧
      coeffSpan ℚ (fiberConeHomPoly φ * H_Q) ≠
        Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1) *
          coeffSpan ℚ H_Q := by
  intro J xK φ H_Q
  let π := Ideal.Quotient.mkₐ ℚ J
  let G₁ := Submodule.map π.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1)
  have hX_mem : ∀ i : Fin 2, MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1 :=
    fun i ↦ (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ i)
  let v : Fin 2 → G₁ := fun i ↦ ⟨π (MvPolynomial.X i), Submodule.mem_map_of_mem (hX_mem i)⟩
  have hv_lin : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congr_arg Subtype.val hc
    simp only [v, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, ← map_smul,
      ← map_sum] at hval
    have hmem : (∑ j : Fin 2, c j • MvPolynomial.X j) ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp hval
    have h0 : (∑ j : Fin 2, c j • MvPolynomial.X j) = 0 := (Submodule.mem_bot ℚ).mp hmem
    have hcoeff := congr_arg (fun P : MvPolynomial (Fin 2) ℚ ↦ P.coeff (Finsupp.single i 1)) h0
    fin_cases i <;> simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] using hcoeff
  have : FiniteDimensional ℚ G₁ := finiteDimensional_homogeneousSubmodule_map π
  have hdim : 2 ≤ Module.finrank ℚ G₁ := by
    simpa using hv_lin.fintype_card_le_finrank
  have hker : ∀ P ∈ J, φ P = 0 := fun P hP ↦ by
    rw [(Submodule.mem_bot ℚ).mp hP, map_zero]
  have hF_eq : fiberConeHomPoly φ = 1 + C xK * X := by
    ext d
    rw [coeff_fiberConeHomPoly]
    rcases d with _ | _ | d
    · simp [φ]
    · simp [φ, xK, coeff_one]
    · simp [coeff_one, show ¬ d + 2 < 2 by omega]
  have hV_eq : Submodule.map φ.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1) =
      Submodule.span ℚ {(1 : FractionRing ℚ[X]), xK} := by
    rw [span_homogeneousSubmodule_one_map]
    congr 1; ext y; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [φ]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [φ]⟩
      · exact ⟨1, by simp [φ]⟩
  obtain ⟨hH_mem, hx_in, hx_notin⟩ := exists_not_coeffSpan_mul_span_one_X_rat
  refine ⟨hdim, hker, ?_, ?_⟩
  · simpa only [hV_eq] using hH_mem
  · rw [hF_eq, hV_eq]
    intro heq
    exact hx_notin (heq ▸ hx_in)

end Witnesses

end Polynomial
