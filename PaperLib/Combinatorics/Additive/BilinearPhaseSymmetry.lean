module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.LinearAlgebra.BilinearForm.FiniteFieldRegularity
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Bilinear Derivative-Phase Symmetry and Quadratic Integration over $\mathbb{F}_2^n$

This module proves the quantitative symmetry and quadratic-integration theorems for bilinear
multiplicative-derivative correlations on finite vector spaces over `ZMod 2` (Samorodnitsky,
*Proc. 39th ACM STOC* (2007), 506–515; Green–Tao, *Proc. Edinb. Math. Soc.* **51** (2008), 73–153
and *Math. Proc. Cambridge Philos. Soc.* **149** (2010), 1–19; Lovett, *Combinatorica* **32**
(2012), 607–618), proved under standard Lean axioms:

1. **Heisenberg projection bound for skew-rank of bilinear derivative phases**: for any finite
   `ZMod 2`-vector space `V`, any bilinear form `B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2`, and any
   `f : V → ℂ`, decomposing `f` along the commuting projective Weyl operators associated to an
   isotropic subspace of the alternating form `B + B.flip` proves
   `𝔼 a : V, ‖𝔼 x : V, mulDeriv a f x * (-1) ^ (B a x).val‖ ^ 2 ≤
     2 * 2 ^ (-((B + B.flip).bilinRank : ℝ) / 2) * (𝔼 x : V, ‖f x‖ ^ 2) ^ 2`.
   In particular, when `‖f x‖ ≤ 1` and the left-hand side is at least `γ > 0`, the kernel
   `LinearMap.ker (B + B.flip)` has cardinality at least `(γ ^ 2 / 4) * Fintype.card V`.
2. **Affine shift elimination**: replacing `B x h + ℓ x` by `B h x` via parallelogram variable
   switching eliminates any linear shift `ℓ : V →ₗ[ZMod 2] ZMod 2` without loss.
3. **Alternating restriction, quadratic polynomial integration, and coset Fourier extension**: on
   `Fin n → ZMod 2`, restricting to the diagonal-zero hyperplane inside `ker (B + B.flip)`,
   integrating the resulting alternating bilinear form to a degree-`≤ 2` multivariate polynomial,
   averaging over complementary cosets, and expanding the coset indicator in `AddChar` produces
   `P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ 2` and normalized correlation at least
   `(1 / 8) * γ ^ (5 / 2)`.

## Main declarations

* `LinearMap.expect_mulDeriv_bilinForm_norm_sq_le`: sharp-exponent Heisenberg upper bound on
  `𝔼 a, ‖𝔼 x, mulDeriv a f x * (-1) ^ (B a x).val‖ ^ 2` in terms of `(B + B.flip).bilinRank`.
* `LinearMap.card_ker_skew_ge_of_expect_mulDeriv_bilinForm`: polynomial lower bound
  `γ ^ 2 / 4 * Fintype.card V ≤ Nat.card (LinearMap.ker (B + B.flip))` for `1`-bounded `f`.
* `AddCommGroup.expect_mulDeriv_bilinForm_add_linear_le`: elimination of linear shifts `ℓ x` and
  transposition of `B x h` to `B h x` in mean-square derivative correlations.
* `AddCommGroup.exists_quadratic_mvPolynomial_of_expect_mulDeriv_affine`: integration of affine
  derivative-frequency correlations on `Fin n → ZMod 2` into correlation `(1 / 8) * γ ^ (5 / 2)`
  with a quadratic multivariate polynomial `P` (`P.totalDegree ≤ 2`).
* `LinearMap.expect_mulDeriv_asymBilin_fin_two_eq_half`,
  `AddCommGroup.exists_quadratic_mvPolynomial_bent_fin_two_witness`: concrete non-vacuity and
  sharpness witnesses on `Fin 2 → ZMod 2`.
-/

public section

open Finset
open scoped BigOperators

section ZModTwoHelpers

private lemma add_self_zmod2_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc
    x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul (ZMod 2) x

private lemma neg_eq_self_zmod2_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := neg_eq_iff_add_eq_zero.mpr (add_self_zmod2_mod x)

private lemma sub_eq_add_zmod2_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by rw [sub_eq_add_neg, neg_eq_self_zmod2_mod]

private lemma zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma neg_one_pow_zmod2_inj {a b : ZMod 2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rcases zmod2_zero_or_one a with rfl | rfl <;> rcases zmod2_zero_or_one b with rfl | rfl
  · rfl
  · norm_num [ZMod.val_zero, ZMod.val_one] at h
  · norm_num [ZMod.val_zero, ZMod.val_one] at h
  · rfl

private lemma neg_one_pow_zmod2_conj_complex (a : ZMod 2) :
    starRingEnd ℂ ((-1 : ℂ) ^ a.val) = (-1 : ℂ) ^ a.val := by simp

private lemma norm_expect_le_expect_norm {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

private lemma norm_expect_mul_sq_le_expect {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖𝔼 i ∈ s, u i * v i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i‖ ^ 2) * (𝔼 i ∈ s, ‖v i‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_expect_le_expect_norm s _) 2).trans ?_
  simp_rw [norm_mul]; exact Finset.expect_mul_sq_le_sq_mul_sq s _ _

private lemma card_pi_zmod2_nat (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card]

private lemma sum_neg_one_pow_dot_complex {m : ℕ} (v : Fin m → ZMod 2) [Decidable (v = 0)] :
    (∑ ξ : Fin m → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin m, ξ i * v i).val) =
      if v = 0 then ((2 : ℂ) ^ m) else 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.dotBilinForm (ZMod 2) m v
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
      simpa [φ, Pi.single_apply] using DFunLike.congr_fun h0 (Pi.single i 1)
    have hreal : (∑ ξ : Fin m → ZMod 2, (-1 : ℝ) ^ (φ ξ).val) = 0 := by
      classical simpa [hφ_ne] using LinearMap.sum_neg_one_pow_linearMap φ
    have hcast := congrArg Complex.ofReal hreal
    simp only [hv, ↓reduceIte]
    refine (Finset.sum_congr rfl fun ξ _ ↦ ?_).trans (by simpa using hcast)
    rw [show (∑ i : Fin m, ξ i * v i) = φ ξ from Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]

private lemma expect_neg_one_pow_dot_complex {m : ℕ} (v : Fin m → ZMod 2) [Decidable (v = 0)] :
    (𝔼 ξ : Fin m → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin m, ξ i * v i).val) =
      if v = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, card_pi_zmod2_nat, Nat.cast_pow, Nat.cast_ofNat,
    sum_neg_one_pow_dot_complex]
  split_ifs
  · exact div_self (pow_ne_zero m (by norm_num))
  · exact zero_div _

private def quadUpperCoord {m : ℕ} (M : Fin m → Fin m → ZMod 2) (u : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then M i j * u i * u j else 0

private lemma quadUpperCoord_zero {m : ℕ} (M : Fin m → Fin m → ZMod 2) :
    quadUpperCoord M 0 = 0 := by simp [quadUpperCoord]

private lemma quadUpperCoord_add {m : ℕ} (M : Fin m → Fin m → ZMod 2)
    (hdiag : ∀ i, M i i = 0) (hsymm : ∀ i j, M i j = M j i) (u v : Fin m → ZMod 2) :
    quadUpperCoord M (u + v) =
      quadUpperCoord M u + quadUpperCoord M v +
        ∑ i : Fin m, ∑ j : Fin m, M i j * (u i * v j) := by
  have hpair :
      (∑ i : Fin m, ∑ j : Fin m, M i j * (u i * v j)) =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then M i j * (u i * v j + v i * u j) else 0 := by
    have hsplit : ∀ i j : Fin m,
        M i j * (u i * v j) =
          (if i < j then M i j * (u i * v j) else 0) +
          (if j < i then M j i * (u i * v j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := asymm hij
        simp only [hij, hnot, ↓reduceIte, add_zero]
      · have hnot : ¬ i < i := lt_irrefl i
        simp only [hnot, ↓reduceIte, hdiag i, zero_mul, add_zero]
      · have hnot : ¬ i < j := asymm hji
        simp only [hnot, hji, ↓reduceIte, zero_add, hsymm i j]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if j < i then M j i * (u i * v j) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  dsimp only [quadUpperCoord, Pi.add_apply]
  rw [hpair, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

end ZModTwoHelpers

namespace LinearMap

section IsotropicExtraction

private lemma skew_apply_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (x : V) :
    (B + B.flip) x x = 0 :=
  add_self_zmod2_mod (B x x)

private lemma skew_symm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (x y : V) :
    (B + B.flip) x y = (B + B.flip) y x := by
  simp [add_comm]

private lemma exists_maximal_isotropic_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (Λ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hAlt : ∀ x, Λ x x = 0)
    (hSymm : ∀ x y, Λ x y = Λ y x) (W : Submodule (ZMod 2) V) :
    ∀ (fuel : ℕ) (I : Submodule (ZMod 2) V),
      I ≤ W → (∀ x ∈ I, ∀ y ∈ I, Λ x y = 0) →
      Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) I ≤ fuel →
      ∃ J : Submodule (ZMod 2) V, J ≤ W ∧ (∀ x ∈ J, ∀ y ∈ J, Λ x y = 0) ∧
        Module.finrank (ZMod 2) W ≤ 2 * Module.finrank (ZMod 2) J
  | 0, I, hIW, hIso, hfuel => ⟨I, hIW, hIso, by omega⟩
  | fuel + 1, I, hIW, hIso, hfuel => by
    classical
    by_cases hmax : ∀ w ∈ W, (∀ y ∈ I, Λ w y = 0) → w ∈ I
    · let d := Module.finrank (ZMod 2) I
      let bI : Module.Basis (Fin d) (ZMod 2) I := Module.finBasis (ZMod 2) I
      let ψ : W →ₗ[ZMod 2] (Fin d → ZMod 2) :=
        { toFun := fun w r ↦ Λ w.1 (bI r).1
          map_add' := fun w₁ w₂ ↦ by ext r; simp
          map_smul' := fun c w ↦ by ext r; simp }
      have hker_le : LinearMap.ker ψ ≤ I.comap W.subtype := by
        intro w hw
        refine hmax w.1 w.2 fun y hy ↦ ?_
        have hy_val : y = ∑ r : Fin d, bI.repr ⟨y, hy⟩ r • (bI r).1 := by
          have hsub := congrArg Subtype.val (bI.sum_repr ⟨y, hy⟩).symm
          rwa [Submodule.coe_sum] at hsub
        rw [hy_val, map_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr : Λ w.1 (bI r).1 = 0 := congrFun (LinearMap.mem_ker.mp hw) r
        simp [map_smul, hr]
      have hmap : Submodule.map W.subtype (I.comap W.subtype) = I := by
        apply Submodule.map_comap_eq_self
        rwa [Submodule.range_subtype]
      have hcomap_eq : Module.finrank (ZMod 2) (I.comap W.subtype) = d := by
        have heq :=
          (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
            (I.comap W.subtype)).finrank_eq
        rwa [hmap] at heq
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ) ≤ d :=
        (Submodule.finrank_mono hker_le).trans_eq hcomap_eq
      have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ d :=
        (Submodule.finrank_le (LinearMap.range ψ)).trans_eq (Module.finrank_fin_fun (ZMod 2))
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      refine ⟨I, hIW, hIso, ?_⟩
      change Module.finrank (ZMod 2) W ≤ 2 * d
      omega
    · push Not at hmax
      obtain ⟨w, hwW, hwOrth, hwNotI⟩ := hmax
      let I' : Submodule (ZMod 2) V := I ⊔ Submodule.span (ZMod 2) {w}
      have hI'W : I' ≤ W :=
        sup_le hIW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW))
      have hI'Iso : ∀ x ∈ I', ∀ y ∈ I', Λ x y = 0 := by
        intro x hx y hy
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases Submodule.mem_span_singleton.mp hx₂ with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy₂ with ⟨b, rfl⟩
        have h1 : Λ x₁ y₁ = 0 := hIso x₁ hx₁ y₁ hy₁
        have h2 : Λ x₁ w = 0 := by rw [hSymm]; exact hwOrth x₁ hx₁
        have h3 : Λ w y₁ = 0 := hwOrth y₁ hy₁
        have h4 : Λ w w = 0 := hAlt w
        simp [map_add, map_smul, h1, h2, h3, h4]
      have hlt : I < I' := lt_of_le_of_ne le_sup_left fun heq ↦
        hwNotI (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
      have hdim_lt : Module.finrank (ZMod 2) I < Module.finrank (ZMod 2) I' :=
        Submodule.finrank_lt_finrank_of_lt hlt
      exact exists_maximal_isotropic_le Λ hAlt hSymm W fuel I' hI'W hI'Iso (by omega)

private lemma exists_isotropic_coord_embedding {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :
    ∃ (m₀ : ℕ) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V) (q : (Fin m₀ → ZMod 2) → ZMod 2),
      (B + B.flip).bilinRank ≤ 2 * m₀ + 2 ∧
      (∀ u v, B (ι u) (ι v) = B (ι v) (ι u)) ∧
      (∀ u, B (ι u) (ι u) = 0) ∧
      (∀ u, (∀ z : V, (B + B.flip) (ι u) z = 0) → u = 0) ∧
      q 0 = 0 ∧
      (∀ u v, q (u + v) = q u + q v + B (ι u) (ι v)) := by
  classical
  let Λ := B + B.flip
  let V₀ := LinearMap.ker Λ
  obtain ⟨W, hCompl⟩ := Submodule.exists_isCompl V₀
  have hW_dim : Module.finrank (ZMod 2) W = Λ.bilinRank := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCompl
    have h2 := LinearMap.finrank_ker_add_bilinRank Λ
    dsimp [V₀] at h1
    omega
  obtain ⟨I, hIW, hIso, hI_dim⟩ := exists_maximal_isotropic_le Λ (skew_apply_self B)
    (skew_symm B) W (Module.finrank (ZMod 2) W) ⊥ bot_le
    (fun x hx _ _ ↦ by rw [(Submodule.mem_bot (R := ZMod 2)).mp hx]; simp) (by simp)
  let dI : I →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ B y.1 y.1
      map_add' := fun x y ↦ by
        have hsymm : B x.1 y.1 + B y.1 x.1 = 0 := hIso x.1 x.2 y.1 y.2
        calc
          B (x.1 + y.1) (x.1 + y.1) = B x.1 x.1 + B y.1 y.1 + (B x.1 y.1 + B y.1 x.1) := by
            simp only [map_add, LinearMap.add_apply]; abel
          _ = B x.1 x.1 + B y.1 y.1 := by rw [hsymm, add_zero]
      map_smul' := fun c x ↦ by rcases zmod2_zero_or_one c with rfl | rfl <;> simp }
  let K₀ := LinearMap.ker dI
  let I₀ := K₀.map I.subtype
  have hI₀_dim : Module.finrank (ZMod 2) I ≤ Module.finrank (ZMod 2) I₀ + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dI
    have hr_le : Module.finrank (ZMod 2) (LinearMap.range dI) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
    have hmap_eq : Module.finrank (ZMod 2) I₀ = Module.finrank (ZMod 2) (LinearMap.ker dI) :=
      (Submodule.equivMapOfInjective I.subtype Subtype.val_injective K₀).finrank_eq.symm
    omega
  let m₀ := Module.finrank (ZMod 2) I₀
  let b : Module.Basis (Fin m₀) (ZMod 2) I₀ := Module.finBasis (ZMod 2) I₀
  let ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V := I₀.subtype.comp b.equivFun.symm.toLinearMap
  have hι_mem : ∀ u, ι u ∈ I₀ := fun u ↦ (b.equivFun.symm u).2
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp b.equivFun.symm.injective
  have hι_symm : ∀ u v, B (ι u) (ι v) = B (ι v) (ι u) := by
    intro u v
    rcases hι_mem u with ⟨xu, _, hxu⟩
    rcases hι_mem v with ⟨xv, _, hxv⟩
    have h0 : B (ι u) (ι v) + B (ι v) (ι u) = 0 := by
      rw [← hxu, ← hxv]; exact hIso xu.1 xu.2 xv.1 xv.2
    calc
      B (ι u) (ι v) = B (ι u) (ι v) + (B (ι u) (ι v) + B (ι v) (ι u)) := by rw [h0, add_zero]
      _ = B (ι v) (ι u) := by rw [← add_assoc, add_self_zmod2_mod, zero_add]
  have hι_diag : ∀ u, B (ι u) (ι u) = 0 := by
    intro u; rcases hι_mem u with ⟨xu, hxuK, hxu⟩; rw [← hxu]; exact hxuK
  have hι_sep : ∀ u, (∀ z : V, Λ (ι u) z = 0) → u = 0 := by
    intro u hu
    have hV₀ : ι u ∈ V₀ := LinearMap.mem_ker.mpr (LinearMap.ext hu)
    rcases hι_mem u with ⟨xu, _, hxu⟩
    have hW : ι u ∈ W := hIW (hxu ▸ xu.2)
    have hbot : ι u = 0 :=
      (Submodule.mem_bot (R := ZMod 2)).mp (hCompl.symm.disjoint.le_bot ⟨hW, hV₀⟩)
    exact hι_inj (hbot.trans (map_zero ι).symm)
  let M : Fin m₀ → Fin m₀ → ZMod 2 := fun i j ↦ B (ι (Pi.single i 1)) (ι (Pi.single j 1))
  have hu_expand : ∀ u : Fin m₀ → ZMod 2, ι u = ∑ i : Fin m₀, u i • ι (Pi.single i 1) := by
    intro u
    conv_lhs => rw [show u = ∑ i : Fin m₀, u i • Pi.single i (1 : ZMod 2) by
      ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul]
  have hB_exp : ∀ u v, B (ι u) (ι v) = ∑ i : Fin m₀, ∑ j : Fin m₀, M i j * (u i * v j) := by
    intro u v
    have hleft : B (ι u) (ι v) = ∑ i : Fin m₀, u i * B (ι (Pi.single i 1)) (ι v) := by
      rw [hu_expand u, map_sum]; simp [LinearMap.sum_apply]
    rw [hleft]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hright : B (ι (Pi.single i 1)) (ι v) = ∑ j : Fin m₀, v j * M i j := by
      rw [hu_expand v, map_sum]; simp [M]
    rw [hright, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_add : ∀ u v, quadUpperCoord M (u + v) =
      quadUpperCoord M u + quadUpperCoord M v + B (ι u) (ι v) := by
    intro u v
    rw [quadUpperCoord_add M (fun i ↦ hι_diag (Pi.single i 1))
      (fun i j ↦ hι_symm (Pi.single i 1) (Pi.single j 1)) u v, hB_exp u v]
  have hrank_bound : (B + B.flip).bilinRank ≤ 2 * m₀ + 2 := by
    change Λ.bilinRank ≤ 2 * Module.finrank (ZMod 2) I₀ + 2
    omega
  exact ⟨m₀, ι, quadUpperCoord M, hrank_bound, hι_symm, hι_diag, hι_sep,
    quadUpperCoord_zero M, hq_add⟩

end IsotropicExtraction

section HeisenbergBound

private def skewCoordMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {m₀ : ℕ}
    (Λ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V) :
    V →ₗ[ZMod 2] (Fin m₀ → ZMod 2) where
  toFun z i := Λ (ι (Pi.single i 1)) z
  map_add' z₁ z₂ := by ext i; simp
  map_smul' c z := by ext i; simp

private lemma surjective_skewCoordMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m₀ : ℕ} (Λ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (hsep : ∀ u, (∀ z : V, Λ (ι u) z = 0) → u = 0) :
    (∀ u z, ∑ i : Fin m₀, skewCoordMap Λ ι z i * u i = Λ (ι u) z) ∧
      Function.Surjective (skewCoordMap Λ ι) := by
  let lamMap := skewCoordMap Λ ι
  have hdot : ∀ u z, ∑ i : Fin m₀, lamMap z i * u i = Λ (ι u) z := by
    intro u z
    have hu : ι u = ∑ i : Fin m₀, u i • ι (Pi.single i 1) := by
      conv_lhs => rw [show u = ∑ i : Fin m₀, u i • Pi.single i (1 : ZMod 2) by
        ext j; simp [Pi.single_apply]]
      simp [map_sum, map_smul]
    rw [hu, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, lamMap,
      skewCoordMap]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨hdot, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  obtain ⟨Rc, hCompl⟩ := Submodule.exists_isCompl (LinearMap.range lamMap)
  have hRc_ne : Rc ≠ ⊥ := by
    intro hbot; apply hne_top
    have hsup := hCompl.sup_eq_top
    rwa [hbot, sup_bot_eq] at hsup
  obtain ⟨w, hwRc, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRc_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  let projRc := Rc.projectionOnto (LinearMap.range lamMap) hCompl.symm
  let φ : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ (projRc v).1 i₀
      map_add' := fun v₁ v₂ ↦ by simp [map_add]
      map_smul' := fun c v ↦ by simp [map_smul] }
  let u : Fin m₀ → ZMod 2 := fun i ↦ φ (Pi.single i 1)
  have hφ_eval : ∀ v : Fin m₀ → ZMod 2, φ v = ∑ i : Fin m₀, v i * u i := by
    intro v
    conv_lhs => rw [show v = ∑ i : Fin m₀, v i • Pi.single i (1 : ZMod 2) by
      ext j; simp [Pi.single_apply]]
    simp [u, map_sum, map_smul, smul_eq_mul]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hφw : φ w = 0 := by rw [hφ_eval w, hu0]; simp
    have hproj : projRc w = ⟨w, hwRc⟩ :=
      Submodule.projectionOnto_apply_left hCompl.symm ⟨w, hwRc⟩
    have hwi : φ w = w i₀ := by dsimp [φ]; rw [hproj]
    exact hi₀ (hwi.symm.trans hφw)
  have hu_zero : ∀ z : V, Λ (ι u) z = 0 := by
    intro z
    rw [← hdot u z, ← hφ_eval (lamMap z)]
    have hproj0 : projRc (lamMap z) = 0 :=
      Submodule.projectionOnto_apply_right hCompl.symm ⟨lamMap z, LinearMap.mem_range_self _ z⟩
    dsimp [φ]; rw [hproj0]; rfl
  exact hu_ne (hsep u hu_zero)

private lemma expect_comp_surjective_linearMap {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (L : V →ₗ[ZMod 2] W) (hL : Function.Surjective L) (G : W → ℝ) :
    (𝔼 z : V, G (L z)) = 𝔼 w : W, G w := by
  classical
  let K := LinearMap.ker L
  have hfiber : ∀ w : W, #(Finset.univ.filter fun z : V ↦ L z = w) = Fintype.card K := by
    intro w
    obtain ⟨z₀, rfl⟩ := hL w
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun z ↦ ⟨z.1 - z₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp z.2).2, sub_self]⟩
        invFun := fun k ↦ ⟨z₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp k.2, add_zero]⟩⟩
        left_inv := fun z ↦ Subtype.ext (add_sub_cancel z₀ z.1)
        right_inv := fun k ↦ Subtype.ext (add_sub_cancel_left z₀ k.1) }
  have hsum : (∑ z : V, G (L z)) = (Fintype.card K : ℝ) * ∑ w : W, G w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl (fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]),
      Finset.sum_const, hfiber w, nsmul_eq_mul]
  have hcard : (Fintype.card V : ℝ) = (Fintype.card K : ℝ) * (Fintype.card W : ℝ) := by
    have hones : (∑ _z : V, (1 : ℝ)) = (Fintype.card K : ℝ) * ∑ _w : W, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_const, hfiber w, nsmul_eq_mul]
    simpa using hones
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hcard,
    mul_div_mul_left _ _ hK_ne]

private noncomputable def weylProj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {m₀ : ℕ}
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (q : (Fin m₀ → ZMod 2) → ZMod 2) (f : V → ℂ) (ξ : Fin m₀ → ZMod 2) (x : V) : ℂ :=
  𝔼 u : Fin m₀ → ZMod 2,
    (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i + q u + B (ι u) x).val * f (x + ι u)

private lemma weylProj_cov {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {m₀ : ℕ}
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (q : (Fin m₀ → ZMod 2) → ZMod 2) (hdiag : ∀ u, B (ι u) (ι u) = 0)
    (hq_add : ∀ u v, q (u + v) = q u + q v + B (ι u) (ι v))
    (f : V → ℂ) (ξ v : Fin m₀ → ZMod 2) (x : V) :
    weylProj B ι q f ξ (x + ι v) =
      (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) x).val * weylProj B ι q f ξ x := by
  dsimp only [weylProj]
  rw [← Fintype.expect_equiv (Equiv.addRight v)
    (fun u' : Fin m₀ → ZMod 2 ↦
      (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * (u' + v) i + q (u' + v) + B (ι (u' + v)) (x + ι v)).val *
        f ((x + ι v) + ι (u' + v)))
    (fun u : Fin m₀ → ZMod 2 ↦
      (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i + q u + B (ι u) (x + ι v)).val * f ((x + ι v) + ι u))
    (fun _ ↦ rfl), Finset.mul_expect]
  refine Finset.expect_congr rfl fun u' _ ↦ ?_
  have hexp :
      (∑ i : Fin m₀, ξ i * (u' + v) i + q (u' + v) + B (ι (u' + v)) (x + ι v)) =
      (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) x) +
        (∑ i : Fin m₀, ξ i * u' i + q u' + B (ι u') x) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hq_add u' v, map_add,
      LinearMap.add_apply, hdiag v, add_zero]
    have hcancel : B (ι u') (ι v) + B (ι u') (ι v) = 0 := add_self_zmod2_mod _
    calc
      (∑ i, ξ i * u' i + ∑ i, ξ i * v i + (q u' + q v + B (ι u') (ι v)) +
          (B (ι u') x + B (ι v) x + B (ι u') (ι v)))
        = (∑ i, ξ i * v i + q v + B (ι v) x) + (∑ i, ξ i * u' i + q u' + B (ι u') x) +
            (B (ι u') (ι v) + B (ι u') (ι v)) := by abel
      _ = _ := by rw [hcancel, add_zero]
  have harg : (x + ι v) + ι (u' + v) = x + ι u' := by
    rw [map_add]
    calc
      (x + ι v) + (ι u' + ι v) = x + ι u' + (ι v + ι v) := by abel
      _ = x + ι u' := by rw [add_self_zmod2_mod, add_zero]
  rw [hexp, LinearMap.neg_one_pow_zmod_two_add, harg, mul_assoc]

private lemma weylProj_inv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {m₀ : ℕ}
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (q : (Fin m₀ → ZMod 2) → ZMod 2) (f : V → ℂ) (u : Fin m₀ → ZMod 2) (x : V) :
    (∑ ξ : Fin m₀ → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val * weylProj B ι q f ξ x) =
      (-1 : ℂ) ^ (q u + B (ι u) x).val * f (x + ι u) := by
  dsimp only [weylProj]
  simp_rw [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  have hinner : ∀ v : Fin m₀ → ZMod 2,
      (∑ ξ : Fin m₀ → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val *
        ((-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) x).val * f (x + ι v))) =
      if u + v = 0 then ((2 : ℂ) ^ m₀) * ((-1 : ℂ) ^ (q v + B (ι v) x).val * f (x + ι v))
      else 0 := by
    intro v
    have hterm : ∀ ξ : Fin m₀ → ZMod 2,
        (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val *
          ((-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) x).val * f (x + ι v)) =
        (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * (u + v) i).val *
          ((-1 : ℂ) ^ (q v + B (ι v) x).val * f (x + ι v)) := fun ξ ↦ by
      have h1 : ∑ i : Fin m₀, ξ i * u i + (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) x) =
          (∑ i : Fin m₀, ξ i * (u + v) i) + (q v + B (ι v) x) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel
      rw [← mul_assoc, ← LinearMap.neg_one_pow_zmod_two_add, h1,
        LinearMap.neg_one_pow_zmod_two_add, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, sum_neg_one_pow_dot_complex (u + v)]
    split_ifs <;> simp
  simp_rw [hinner]
  have heq_iff : ∀ v : Fin m₀ → ZMod 2, u + v = 0 ↔ v = u := fun v ↦ by
    rw [← sub_eq_add_zmod2_mod, sub_eq_zero, eq_comm]
  simp_rw [heq_iff]
  rw [Fintype.expect_ite_eq', card_pi_zmod2_nat, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel_left₀ (pow_ne_zero m₀ (by norm_num)) _

private lemma weylProj_orthog {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {m₀ : ℕ} (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (q : (Fin m₀ → ZMod 2) → ZMod 2) (hdiag : ∀ u, B (ι u) (ι u) = 0)
    (hq_add : ∀ u v, q (u + v) = q u + q v + B (ι u) (ι v))
    (hdot : ∀ u z, ∑ i : Fin m₀, skewCoordMap (B + B.flip) ι z i * u i = (B + B.flip) (ι u) z)
    (f : V → ℂ) (ξ η : Fin m₀ → ZMod 2) (z : V)
    (hne : η ≠ ξ + skewCoordMap (B + B.flip) ι z) :
    (𝔼 x : V, (weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) *
      starRingEnd ℂ (weylProj B ι q f η x)) = 0 := by
  let lamMap := skewCoordMap (B + B.flip) ι
  have hdiff_ne : ξ + η + lamMap z ≠ 0 := by
    intro h0; apply hne
    calc
      η = η + (ξ + η + lamMap z) := by rw [h0, add_zero]
      _ = ξ + lamMap z + (η + η) := by abel
      _ = ξ + lamMap z := by rw [add_self_zmod2_mod, add_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdiff_ne
  have hi₀1 : (ξ + η + lamMap z) i₀ = 1 := (zmod2_zero_or_one _).resolve_left hi₀
  let v : Fin m₀ → ZMod 2 := Pi.single i₀ 1
  let S : ℂ := 𝔼 x : V,
    (weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) * starRingEnd ℂ (weylProj B ι q f η x)
  have hS_neg : S = -S := by
    have hshift : S = 𝔼 x : V,
        (weylProj B ι q f ξ ((x + ι v) + z) * (-1 : ℂ) ^ (B z (x + ι v)).val) *
          starRingEnd ℂ (weylProj B ι q f η (x + ι v)) :=
      (Fintype.expect_equiv (Equiv.addRight (ι v)) _ _ fun _ ↦ rfl).symm
    have hterm : ∀ x : V,
        (weylProj B ι q f ξ ((x + ι v) + z) * (-1 : ℂ) ^ (B z (x + ι v)).val) *
          starRingEnd ℂ (weylProj B ι q f η (x + ι v)) =
        (-1 : ℂ) ^ (∑ i : Fin m₀, (ξ + η + lamMap z) i * v i).val *
          ((weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) *
            starRingEnd ℂ (weylProj B ι q f η x)) := by
      intro x
      rw [show (x + ι v) + z = (x + z) + ι v by abel,
        weylProj_cov B ι q hdiag hq_add f ξ v (x + z),
        weylProj_cov B ι q hdiag hq_add f η v x, map_mul, neg_one_pow_zmod2_conj_complex]
      have hexp :
          (∑ i : Fin m₀, ξ i * v i + q v + B (ι v) (x + z)) + B z (x + ι v) +
            (∑ i : Fin m₀, η i * v i + q v + B (ι v) x) =
          (∑ i : Fin m₀, (ξ + η + lamMap z) i * v i) + B z x := by
        have hlam_v : ∑ i : Fin m₀, lamMap z i * v i = B (ι v) z + B z (ι v) := hdot v z
        have hsum_split : ∑ i : Fin m₀, (ξ + η + lamMap z) i * v i =
            ∑ i : Fin m₀, ξ i * v i + ∑ i : Fin m₀, η i * v i + ∑ i : Fin m₀, lamMap z i * v i := by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hsum_split, hlam_v, map_add (B (ι v)), map_add (B z)]
        calc
          (∑ i, ξ i * v i + q v + (B (ι v) x + B (ι v) z)) + (B z x + B z (ι v)) +
              (∑ i, η i * v i + q v + B (ι v) x)
            = (∑ i, ξ i * v i + ∑ i, η i * v i + (B (ι v) z + B z (ι v))) + B z x +
                (q v + q v) + (B (ι v) x + B (ι v) x) := by abel
          _ = _ := by
              rw [add_self_zmod2_mod (q v), add_self_zmod2_mod (B (ι v) x), add_zero, add_zero]
      calc
        ((-1 : ℂ) ^ (∑ i, ξ i * v i + q v + B (ι v) (x + z)).val * weylProj B ι q f ξ (x + z) *
            (-1 : ℂ) ^ (B z (x + ι v)).val) *
            ((-1 : ℂ) ^ (∑ i, η i * v i + q v + B (ι v) x).val *
              starRingEnd ℂ (weylProj B ι q f η x))
          = ((-1 : ℂ) ^ (∑ i, ξ i * v i + q v + B (ι v) (x + z)).val *
              (-1 : ℂ) ^ (B z (x + ι v)).val *
              (-1 : ℂ) ^ (∑ i, η i * v i + q v + B (ι v) x).val) *
              (weylProj B ι q f ξ (x + z) * starRingEnd ℂ (weylProj B ι q f η x)) := by ring
        _ = (-1 : ℂ) ^ ((∑ i, (ξ + η + lamMap z) i * v i) + B z x).val *
              (weylProj B ι q f ξ (x + z) * starRingEnd ℂ (weylProj B ι q f η x)) := by
            rw [← LinearMap.neg_one_pow_zmod_two_add, ← LinearMap.neg_one_pow_zmod_two_add, hexp]
        _ = _ := by rw [LinearMap.neg_one_pow_zmod_two_add]; ring
    have hv_sum : ∑ i : Fin m₀, (ξ + η + lamMap z) i * v i = 1 := by
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by simp [v, Pi.single_eq_of_ne hi])
        (fun habs ↦ absurd (Finset.mem_univ i₀) habs)]
      simp only [v, Pi.single_eq_same, mul_one]
      exact hi₀1
    calc
      S = 𝔼 x : V,
          (weylProj B ι q f ξ ((x + ι v) + z) * (-1 : ℂ) ^ (B z (x + ι v)).val) *
            starRingEnd ℂ (weylProj B ι q f η (x + ι v)) := hshift
      _ = 𝔼 x : V, (-1 : ℂ) ^ (∑ i : Fin m₀, (ξ + η + lamMap z) i * v i).val *
            ((weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) *
              starRingEnd ℂ (weylProj B ι q f η x)) :=
        Finset.expect_congr rfl fun x _ ↦ hterm x
      _ = (-1 : ℂ) ^ (∑ i : Fin m₀, (ξ + η + lamMap z) i * v i).val * S := by
        rw [← Finset.mul_expect]
      _ = -S := by rw [hv_sum, ZMod.val_one]; ring
  have h2S : (2 : ℂ) * S = 0 := by
    calc
      (2 : ℂ) * S = S + S := two_mul S
      _ = -S + S := by nth_rw 1 [hS_neg]
      _ = 0 := neg_add_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private lemma weylProj_coset_parseval {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {m₀ : ℕ} (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ι : (Fin m₀ → ZMod 2) →ₗ[ZMod 2] V)
    (q : (Fin m₀ → ZMod 2) → ZMod 2) (hdiag : ∀ u, B (ι u) (ι u) = 0) (hq0 : q 0 = 0)
    (hq_add : ∀ u v, q (u + v) = q u + q v + B (ι u) (ι v))
    (hdot : ∀ u z, ∑ i : Fin m₀, skewCoordMap (B + B.flip) ι z i * u i = (B + B.flip) (ι u) z)
    (f : V → ℂ) (z : V) :
    (𝔼 u : Fin m₀ → ZMod 2, ‖𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x *
        (-1 : ℂ) ^ (B (z + ι u) x).val‖ ^ 2) ≤
      ∑ ξ : Fin m₀ → ZMod 2,
        (𝔼 x : V, ‖weylProj B ι q f ξ x‖ ^ 2) *
          (𝔼 x : V, ‖weylProj B ι q f (ξ + skewCoordMap (B + B.flip) ι z) x‖ ^ 2) := by
  let Y := Fin m₀ → ZMod 2
  let c : Y → ℂ := fun ξ ↦
    𝔼 x : V, (weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) * starRingEnd ℂ (f x)
  have hfour : ∀ u : Y,
      (-1 : ℂ) ^ (q u + B (ι u) z).val *
        (𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x * (-1 : ℂ) ^ (B (z + ι u) x).val) =
      ∑ ξ : Y, (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val * c ξ := by
    intro u
    rw [Finset.mul_expect]
    have hpt' : ∀ x : V,
        (-1 : ℂ) ^ (q u + B (ι u) z).val *
          (AddCommGroup.mulDeriv (z + ι u) f x * (-1 : ℂ) ^ (B (z + ι u) x).val) =
        ((-1 : ℂ) ^ (q u + B (ι u) (x + z)).val * f ((x + z) + ι u)) *
          ((-1 : ℂ) ^ (B z x).val * starRingEnd ℂ (f x)) := by
      intro x
      have hexp : (q u + B (ι u) z) + B (z + ι u) x = (q u + B (ι u) (x + z)) + B z x := by
        simp only [map_add, LinearMap.add_apply]; abel
      rw [AddCommGroup.mulDeriv_apply, show x + (z + ι u) = (x + z) + ι u by abel]
      calc
        (-1 : ℂ) ^ (q u + B (ι u) z).val *
            (f ((x + z) + ι u) * starRingEnd ℂ (f x) * (-1 : ℂ) ^ (B (z + ι u) x).val)
          = ((-1 : ℂ) ^ (q u + B (ι u) z).val * (-1 : ℂ) ^ (B (z + ι u) x).val) *
              (f ((x + z) + ι u) * starRingEnd ℂ (f x)) := by ring
        _ = ((-1 : ℂ) ^ (q u + B (ι u) (x + z)).val * (-1 : ℂ) ^ (B z x).val) *
              (f ((x + z) + ι u) * starRingEnd ℂ (f x)) := by
            rw [← LinearMap.neg_one_pow_zmod_two_add, hexp, LinearMap.neg_one_pow_zmod_two_add]
        _ = _ := by ring
    simp_rw [hpt', ← weylProj_inv B ι q f u, Finset.sum_mul, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    dsimp [c]; rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun x _ ↦ by ring
  have hparseval :
      (𝔼 u : Y, ‖𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x *
          (-1 : ℂ) ^ (B (z + ι u) x).val‖ ^ 2) =
        ∑ ξ : Y, ‖c ξ‖ ^ 2 := by
    have hnorm_eq : ∀ u : Y,
        ‖𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x * (-1 : ℂ) ^ (B (z + ι u) x).val‖ ^ 2 =
        ‖∑ ξ : Y, (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val * c ξ‖ ^ 2 := fun u ↦ by
      rw [← hfour u, norm_mul, show ‖(-1 : ℂ) ^ (q u + B (ι u) z).val‖ = 1 by simp, one_mul]
    simp_rw [hnorm_eq]
    refine Complex.ofReal_inj.mp ?_
    rw [Complex.ofReal_expect, Complex.ofReal_sum]
    classical
    have hsq : ∀ u : Y,
        ((‖∑ ξ : Y, (-1 : ℂ) ^ (∑ i : Fin m₀, ξ i * u i).val * c ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ ξ₁ : Y, ∑ ξ₂ : Y, (c ξ₁ * starRingEnd ℂ (c ξ₂)) *
          (-1 : ℂ) ^ (∑ i : Fin m₀, u i * (ξ₁ + ξ₂) i).val := fun u ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
      rw [map_mul, neg_one_pow_zmod2_conj_complex]
      have hadd : ∑ i : Fin m₀, ξ₁ i * u i + ∑ i : Fin m₀, ξ₂ i * u i =
          ∑ i : Fin m₀, u i * (ξ₁ + ξ₂) i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [Y]; ring
      calc
        ((-1 : ℂ) ^ (∑ i, ξ₁ i * u i).val * c ξ₁) *
            ((-1 : ℂ) ^ (∑ i, ξ₂ i * u i).val * starRingEnd ℂ (c ξ₂))
          = (c ξ₁ * starRingEnd ℂ (c ξ₂)) *
              ((-1 : ℂ) ^ (∑ i, ξ₁ i * u i).val * (-1 : ℂ) ^ (∑ i, ξ₂ i * u i).val) := by ring
        _ = _ := by rw [← LinearMap.neg_one_pow_zmod_two_add, hadd]
    simp_rw [hsq, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
    have hterm_ξ₂ : ∀ ξ₂ : Fin m₀ → ZMod 2,
        (𝔼 u : Fin m₀ → ZMod 2, (c ξ₁ * starRingEnd ℂ (c ξ₂)) *
          (-1 : ℂ) ^ (∑ i : Fin m₀, u i * (ξ₁ + ξ₂) i).val) =
        if ξ₂ = ξ₁ then ((‖c ξ₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun ξ₂ ↦ by
      rw [← Finset.mul_expect, expect_neg_one_pow_dot_complex (ξ₁ + ξ₂)]
      have heq : ξ₁ + ξ₂ = 0 ↔ ξ₂ = ξ₁ := by rw [← sub_eq_add_zmod2_mod, sub_eq_zero, eq_comm]
      simp only [heq]; split_ifs with h
      · subst h; rw [mul_one, Complex.mul_conj', Complex.ofReal_pow]
      · exact mul_zero _
    rw [Finset.sum_congr rfl fun ξ₂ _ ↦ hterm_ξ₂ ξ₂, Finset.sum_ite_eq']
    simp
  rw [hparseval]
  have hsum_eq : ∀ x : V, (∑ η : Y, weylProj B ι q f η x) = f x := fun x ↦ by
    simpa [hq0] using weylProj_inv B ι q f 0 x
  refine Finset.sum_le_sum fun ξ _ ↦ ?_
  have hc_eq : c ξ = 𝔼 x : V, (weylProj B ι q f ξ (x + z) * (-1 : ℂ) ^ (B z x).val) *
      starRingEnd ℂ (weylProj B ι q f (ξ + skewCoordMap (B + B.flip) ι z) x) := by
    dsimp only [c]
    simp_rw [← hsum_eq, map_sum, Finset.mul_sum, Finset.expect_sum_comm]
    exact Finset.sum_eq_single (ξ + skewCoordMap (B + B.flip) ι z)
      (fun η _ hne ↦ weylProj_orthog B ι q hdiag hq_add hdot f ξ η z hne)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)
  rw [hc_eq]
  refine (norm_expect_mul_sq_le_expect Finset.univ _ _).trans_eq ?_
  congr 1
  · simp_rw [norm_mul, show ∀ x : V, ‖(-1 : ℂ) ^ (B z x).val‖ = 1 from fun _ ↦ by simp, mul_one]
    exact Fintype.expect_equiv (Equiv.addRight z) (fun x ↦ ‖weylProj B ι q f ξ (x + z)‖ ^ 2)
      (fun x ↦ ‖weylProj B ι q f ξ x‖ ^ 2) fun _ ↦ rfl
  · simp_rw [Complex.norm_conj]

/-- **Heisenberg projection bound on bilinear derivative-phase correlations**: for any finite
`ZMod 2`-vector space `V`, any bilinear form `B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2`, and any
function `f : V → ℂ`, the mean-square correlation of `AddCommGroup.mulDeriv a f` against
`(-1) ^ (B a x).val` is at most
`2 * 2 ^ (-((B + B.flip).bilinRank : ℝ) / 2) * (𝔼 x : V, ‖f x‖ ^ 2) ^ 2`, proved under standard
Lean axioms. -/
theorem expect_mulDeriv_bilinForm_norm_sq_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (f : V → ℂ) :
    (𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2) ≤
      2 * (2 : ℝ) ^ (-((B + B.flip).bilinRank : ℝ) / 2) * (𝔼 x : V, ‖f x‖ ^ 2) ^ 2 := by
  classical
  obtain ⟨m₀, ι, q, hrank_le, _, hι_diag, hι_sep, hq0, hq_add⟩ :=
    exists_isotropic_coord_embedding B
  obtain ⟨hlam_dot, hlam_surj⟩ := surjective_skewCoordMap (B + B.flip) ι hι_sep
  let Y := Fin m₀ → ZMod 2
  let E : Y → ℝ := fun ξ ↦ 𝔼 x : V, ‖weylProj B ι q f ξ x‖ ^ 2
  have hE_sum : ∑ ξ : Y, E ξ = 𝔼 x : V, ‖f x‖ ^ 2 := by
    have hsum_eq : ∀ x : V, (∑ ξ : Y, weylProj B ι q f ξ x) = f x := fun x ↦ by
      simpa [hq0] using weylProj_inv B ι q f 0 x
    refine Complex.ofReal_inj.mp ?_
    rw [Complex.ofReal_sum, Complex.ofReal_expect]
    have hpt : ∀ x : V, ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        ∑ ξ : Y, ∑ η : Y, weylProj B ι q f ξ x * starRingEnd ℂ (weylProj B ι q f η x) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← hsum_eq x, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ξ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hpt, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have horth0 : ∀ η : Y, η ≠ ξ →
        (𝔼 x : V, weylProj B ι q f ξ x * starRingEnd ℂ (weylProj B ι q f η x)) = 0 := fun η hne ↦ by
      simpa using weylProj_orthog B ι q hι_diag hq_add hlam_dot f ξ η 0 (by simpa using hne)
    rw [Finset.sum_eq_single ξ (fun η _ hne ↦ horth0 η hne)
      (fun habs ↦ absurd (Finset.mem_univ ξ) habs), Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun x _ ↦ by rw [Complex.ofReal_pow, ← Complex.mul_conj']
  have havg_eq :
      (𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2) =
      𝔼 z : V, 𝔼 u : Y,
        ‖𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x * (-1 : ℂ) ^ (B (z + ι u) x).val‖ ^ 2 := by
    calc
      (𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2)
        = 𝔼 u : Y,
            𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2 :=
          (Finset.expect_const Finset.univ_nonempty _).symm
      _ = 𝔼 u : Y, 𝔼 z : V,
            ‖𝔼 x : V, AddCommGroup.mulDeriv (z + ι u) f x *
              (-1 : ℂ) ^ (B (z + ι u) x).val‖ ^ 2 :=
          Finset.expect_congr rfl fun u _ ↦
            (Fintype.expect_equiv (Equiv.addRight (ι u)) _ _ fun _ ↦ rfl).symm
      _ = _ := by rw [Finset.expect_comm]
  have hstep1 :
      (𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2) ≤
      ((2 : ℝ) ^ m₀)⁻¹ * (𝔼 x : V, ‖f x‖ ^ 2) ^ 2 := by
    rw [havg_eq]
    refine (Finset.expect_le_expect fun z _ ↦
      weylProj_coset_parseval B ι q hι_diag hq0 hq_add hlam_dot f z).trans_eq ?_
    rw [Finset.expect_sum_comm]
    have hterm : ∀ ξ : Y, (𝔼 z : V, E ξ * E (ξ + skewCoordMap (B + B.flip) ι z)) =
        E ξ * (((2 : ℝ) ^ m₀)⁻¹ * ∑ η : Y, E η) := fun ξ ↦ by
      rw [← Finset.mul_expect,
        expect_comp_surjective_linearMap (skewCoordMap (B + B.flip) ι) hlam_surj
          (fun w ↦ E (ξ + w)),
        Fintype.expect_equiv (Equiv.addLeft ξ) (fun w ↦ E (ξ + w)) E (fun _ ↦ rfl),
        Fintype.expect_eq_sum_div_card, card_pi_zmod2_nat, Nat.cast_pow, Nat.cast_ofNat,
        div_eq_inv_mul]
    rw [Finset.sum_congr rfl fun ξ _ ↦ hterm ξ, ← Finset.sum_mul, hE_sum]
    ring
  refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hpow_le : -(m₀ : ℝ) ≤ 1 - ((B + B.flip).bilinRank : ℝ) / 2 := by
    have hr : ((B + B.flip).bilinRank : ℝ) ≤ 2 * (m₀ : ℝ) + 2 := by exact_mod_cast hrank_le
    linarith
  calc
    ((2 : ℝ) ^ m₀)⁻¹ = (2 : ℝ) ^ (-(m₀ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (1 - ((B + B.flip).bilinRank : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_le
    _ = 2 * (2 : ℝ) ^ (-((B + B.flip).bilinRank : ℝ) / 2) := by
      rw [show (1 : ℝ) - ((B + B.flip).bilinRank : ℝ) / 2 =
          1 + (-((B + B.flip).bilinRank : ℝ) / 2) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]

/-- **Kernel cardinality lower bound from bilinear derivative correlation**: if `f : V → ℂ` is
pointwise `1`-bounded and `0 < γ ≤ 𝔼 a, ‖𝔼 x, mulDeriv a f x * (-1) ^ (B a x).val‖ ^ 2`, then
`γ ^ 2 / 4 * Fintype.card V ≤ Nat.card (LinearMap.ker (B + B.flip))`, proved under standard Lean
axioms. -/
theorem card_ker_skew_ge_of_expect_mulDeriv_bilinForm {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    (hcorr : γ ≤ 𝔼 a : V, ‖𝔼 x : V, AddCommGroup.mulDeriv a f x * (-1 : ℂ) ^ (B a x).val‖ ^ 2) :
    γ ^ 2 / 4 * (Fintype.card V : ℝ) ≤ (Nat.card (LinearMap.ker (B + B.flip)) : ℝ) := by
  have hf_l2 : (𝔼 x : V, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x)
  have h1 : γ ≤ 2 * (2 : ℝ) ^ (-((B + B.flip).bilinRank : ℝ) / 2) := by
    refine hcorr.trans ((expect_mulDeriv_bilinForm_norm_sq_le B f).trans ?_)
    have hsq : (𝔼 x : V, ‖f x‖ ^ 2) ^ 2 ≤ 1 :=
      pow_le_one₀ (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) hf_l2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (mul_one _)
  have hsq : γ ^ 2 ≤ 4 * (2 : ℝ) ^ (-((B + B.flip).bilinRank : ℝ)) := by
    have h2 := pow_le_pow_left₀ hγ.le h1 2
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at h2
    have hexp : -((B + B.flip).bilinRank : ℝ) / 2 * ((2 : ℕ) : ℝ) =
        -((B + B.flip).bilinRank : ℝ) := by norm_num
    rw [hexp] at h2
    norm_num at h2 ⊢
    exact h2
  let r := (B + B.flip).bilinRank
  have hrn := LinearMap.finrank_ker_add_bilinRank (B + B.flip)
  have hV_card : (Fintype.card V : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]; norm_cast
  have hker_card : (Nat.card (LinearMap.ker (B + B.flip)) : ℝ) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker (B + B.flip)) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
    norm_cast
  have hprod : (Nat.card (LinearMap.ker (B + B.flip)) : ℝ) * (2 : ℝ) ^ r =
      (Fintype.card V : ℝ) := by
    rw [hker_card, hV_card, ← pow_add, hrn]
  have hrpow : (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ r)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [show (B + B.flip).bilinRank = r from rfl, hrpow] at hsq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have hmul := mul_le_mul_of_nonneg_right hsq hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  have hmul2 :=
    mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.card (LinearMap.ker (B + B.flip))))
  have hlhs : (Nat.card (LinearMap.ker (B + B.flip)) : ℝ) * (γ ^ 2 * (2 : ℝ) ^ r) =
      γ ^ 2 * (Fintype.card V : ℝ) := by
    calc
      (Nat.card (LinearMap.ker (B + B.flip)) : ℝ) * (γ ^ 2 * (2 : ℝ) ^ r)
        = γ ^ 2 * ((Nat.card (LinearMap.ker (B + B.flip)) : ℝ) * (2 : ℝ) ^ r) := by ring
      _ = γ ^ 2 * (Fintype.card V : ℝ) := by rw [hprod]
  rw [hlhs] at hmul2
  linarith

/-- Concrete non-vacuity and sharpness witness on `Fin 2 → ZMod 2`: for the asymmetric bilinear
form `B x y = x 0 * y 1` (whose skew-symmetrization `B + B.flip` has rank `2`) and the constant
unit function `1`, the mean-square derivative correlation equals `1 / 2`, proved under standard
Lean axioms. -/
theorem expect_mulDeriv_asymBilin_fin_two_eq_half :
    let B : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      LinearMap.mk₂ (ZMod 2) (fun x y ↦ x 0 * y 1)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (B + B.flip).bilinRank = 2 ∧
      (𝔼 a : Fin 2 → ZMod 2,
        ‖𝔼 x : Fin 2 → ZMod 2,
          AddCommGroup.mulDeriv a (1 : (Fin 2 → ZMod 2) → ℂ) x * (-1 : ℂ) ^ (B a x).val‖ ^ 2) =
        1 / 2 := by
  intro B
  refine ⟨?_, ?_⟩
  · let u : Fin 2 → (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i
    let v : Fin 2 → (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      fun i ↦ if i = 0 then LinearMap.proj 1 else LinearMap.proj 0
    have hu : LinearIndependent (ZMod 2) u := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      fin_cases j
      · simpa [u, Fin.sum_univ_two, Pi.single_apply] using DFunLike.congr_fun hc (Pi.single 0 1)
      · simpa [u, Fin.sum_univ_two, Pi.single_apply] using DFunLike.congr_fun hc (Pi.single 1 1)
    have hv : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      fin_cases j
      · simpa [v, Fin.sum_univ_two, Pi.single_apply] using DFunLike.congr_fun hc (Pi.single 1 1)
      · simpa [v, Fin.sum_univ_two, Pi.single_apply] using DFunLike.congr_fun hc (Pi.single 0 1)
    refine bilinRank_eq_of_linearIndependent (B + B.flip) u v hu hv fun x y ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp [B, u, v]
    ring
  · have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmod2_zero_or_one (x 0) with h0 | h0 <;>
        rcases zmod2_zero_or_one (x 1) with h1 | h1
      · left; ext i; fin_cases i <;> assumption
      · right; left; ext i; fin_cases i <;> assumption
      · right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; ext i; fin_cases i <;> assumption
    simp_rw [AddCommGroup.mulDeriv_one_right, Pi.one_apply, one_mul,
      Fintype.expect_eq_sum_div_card, card_pi_zmod2_nat, huniv]
    norm_num [B, ZMod.val_zero, ZMod.val_one]

end HeisenbergBound

end LinearMap

namespace AddCommGroup

section AffineShiftAndIntegration

/-- **Affine shift elimination and bilinear transposition**: for any finite `ZMod 2`-vector space
`V`, bilinear form `B`, linear functional `ℓ`, and `f : V → ℂ`, expanding the square and switching
parallelogram variables eliminates `ℓ` and flips `B x h` to `B k y`, proved under standard Lean
axioms. -/
theorem expect_mulDeriv_bilinForm_add_linear_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (ℓ : V →ₗ[ZMod 2] ZMod 2) (f : V → ℂ) :
    (𝔼 h : V, ‖𝔼 x : V, mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val‖ ^ 2) ≤
      𝔼 k : V, ‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2 := by
  let LHS : ℝ := 𝔼 h : V, ‖𝔼 x : V, mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val‖ ^ 2
  have hLHS_nn : 0 ≤ LHS := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hId : (LHS : ℂ) = 𝔼 k : V, (-1 : ℂ) ^ (ℓ k).val *
      ((‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [LHS]
    rw [Complex.ofReal_expect]
    have hsq_h' : ∀ h : V,
        ((‖𝔼 x : V, mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val‖ ^ 2 : ℝ) : ℂ) =
        𝔼 x : V, 𝔼 k : V,
          (mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val) *
            starRingEnd ℂ (mulDeriv h f (x + k) * (-1 : ℂ) ^ (B (x + k) h + ℓ (x + k)).val) := by
      intro h
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      have hreidx : ∀ x : V,
          starRingEnd ℂ (𝔼 x' : V, mulDeriv h f x' * (-1 : ℂ) ^ (B x' h + ℓ x').val) =
          𝔼 k : V, starRingEnd ℂ
            (mulDeriv h f (x + k) * (-1 : ℂ) ^ (B (x + k) h + ℓ (x + k)).val) := fun x ↦ by
        rw [map_expect]
        exact (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
      conv_lhs =>
        rw [Finset.expect_mul]
        arg 2; ext x
        rw [hreidx x, Finset.mul_expect]
    simp_rw [hsq_h']
    rw [Finset.expect_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.expect_comm]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun k _ ↦ ?_
    have hinner_x : ∀ x : V,
        (𝔼 h : V, (mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val) *
          starRingEnd ℂ (mulDeriv h f (x + k) * (-1 : ℂ) ^ (B (x + k) h + ℓ (x + k)).val)) =
        (-1 : ℂ) ^ (ℓ k).val * (mulDeriv k f x * (-1 : ℂ) ^ (B k x).val) *
          starRingEnd ℂ (𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val) := by
      intro x
      rw [← Fintype.expect_equiv (Equiv.addLeft x)
        (fun y : V ↦ (mulDeriv (x + y) f x * (-1 : ℂ) ^ (B x (x + y) + ℓ x).val) *
          starRingEnd ℂ
            (mulDeriv (x + y) f (x + k) * (-1 : ℂ) ^ (B (x + k) (x + y) + ℓ (x + k)).val))
        (fun h : V ↦ (mulDeriv h f x * (-1 : ℂ) ^ (B x h + ℓ x).val) *
          starRingEnd ℂ (mulDeriv h f (x + k) * (-1 : ℂ) ^ (B (x + k) h + ℓ (x + k)).val))
        (fun _ ↦ rfl), map_expect, Finset.mul_expect]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      have hx1 : x + (x + y) = y := by rw [← add_assoc, add_self_zmod2_mod, zero_add]
      have hx2 : (x + k) + (x + y) = y + k := by
        calc
          (x + k) + (x + y) = y + k + (x + x) := by abel
          _ = y + k := by rw [add_self_zmod2_mod, add_zero]
      have hexp :
          (B x (x + y) + ℓ x) + (B (x + k) (x + y) + ℓ (x + k)) = ℓ k + B k x + B k y := by
        have hsplit_B : B (x + k) (x + y) + ℓ (x + k) =
            (B x (x + y) + ℓ x) + (ℓ k + B k x + B k y) := by
          simp only [map_add, LinearMap.add_apply]; abel
        rw [hsplit_B, ← add_assoc, add_self_zmod2_mod, zero_add]
      simp only [mulDeriv_apply, hx1, hx2, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, neg_one_pow_zmod2_conj_complex]
      calc
        (f y * starRingEnd ℂ (f x) * (-1 : ℂ) ^ (B x (x + y) + ℓ x).val) *
            (starRingEnd ℂ (f (y + k)) * f (x + k) *
              (-1 : ℂ) ^ (B (x + k) (x + y) + ℓ (x + k)).val)
          = ((-1 : ℂ) ^ (B x (x + y) + ℓ x).val *
              (-1 : ℂ) ^ (B (x + k) (x + y) + ℓ (x + k)).val) *
              (f (x + k) * starRingEnd ℂ (f x) * (starRingEnd ℂ (f (y + k)) * f y)) := by ring
        _ = (-1 : ℂ) ^ (ℓ k + B k x + B k y).val *
              (f (x + k) * starRingEnd ℂ (f x) * (starRingEnd ℂ (f (y + k)) * f y)) := by
            rw [← LinearMap.neg_one_pow_zmod_two_add, hexp]
        _ = _ := by
            rw [LinearMap.neg_one_pow_zmod_two_add, LinearMap.neg_one_pow_zmod_two_add]
            ring
    simp_rw [hinner_x, mul_assoc ((-1 : ℂ) ^ (ℓ k).val)]
    rw [← Finset.mul_expect, ← Finset.expect_mul, Complex.mul_conj', ← Complex.ofReal_pow]
  calc
    LHS = ‖(LHS : ℂ)‖ := (Complex.norm_of_nonneg hLHS_nn).symm
    _ ≤ 𝔼 k : V, ‖(-1 : ℂ) ^ (ℓ k).val *
          ((‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [hId]; exact norm_expect_le_expect_norm Finset.univ _
    _ = 𝔼 k : V, ‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2 := by
        refine Finset.expect_congr rfl fun k _ ↦ ?_
        rw [norm_mul, show ‖(-1 : ℂ) ^ (ℓ k).val‖ = 1 by norm_num, one_mul,
          Complex.norm_of_nonneg (sq_nonneg _)]

private noncomputable def addCharToLinearZMod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (χ : AddChar G ℂ) : G →ₗ[ZMod 2] ZMod 2 where
  toFun g := by classical exact if χ g = 1 then 0 else 1
  map_add' g₁ g₂ := by
    classical
    have h11 : (-1 : ℂ) ≠ 1 := by norm_num
    have hval : ∀ g : G, (-1 : ℂ) ^ (if χ g = 1 then (0 : ZMod 2) else 1).val = χ g := by
      intro g
      have hsq : χ g * χ g = 1 := by
        rw [← AddChar.map_add_eq_mul, add_self_zmod2_mod, AddChar.map_zero_eq_one]
      rcases mul_self_eq_one_iff.mp hsq with h1 | hneg1
      · simp [h1]
      · simp [hneg1, h11, ZMod.val_one]
    apply neg_one_pow_zmod2_inj
    rw [LinearMap.neg_one_pow_zmod_two_add, hval, hval, hval, AddChar.map_add_eq_mul]
  map_smul' c g := by
    classical
    rcases zmod2_zero_or_one c with rfl | rfl <;> simp

private lemma addCharToLinearZMod2_spec {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (χ : AddChar G ℂ) (g : G) :
    (-1 : ℂ) ^ (addCharToLinearZMod2 χ g).val = χ g := by
  classical
  dsimp [addCharToLinearZMod2]
  have h11 : (-1 : ℂ) ≠ 1 := by norm_num
  have hsq : χ g * χ g = 1 := by
    rw [← AddChar.map_add_eq_mul, add_self_zmod2_mod, AddChar.map_zero_eq_one]
  rcases mul_self_eq_one_iff.mp hsq with h1 | hneg1
  · simp [h1]
  · simp [hneg1, h11, ZMod.val_one]

private lemma addChar_conj_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (χ : AddChar G ℂ) (g : G) :
    starRingEnd ℂ (χ g) = χ g := by
  rw [← addCharToLinearZMod2_spec χ g, neg_one_pow_zmod2_conj_complex]

private lemma charFourierCoeff_expect_mul_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] (F₁ F₂ : G → ℂ) (ψ : AddChar G ℂ) :
    AddChar.charFourierCoeff (fun w₁ ↦ 𝔼 w₂ : G, F₁ (w₂ + w₁) * F₂ w₂) ψ =
      AddChar.charFourierCoeff F₁ ψ * AddChar.charFourierCoeff F₂ ψ := by
  rw [AddChar.charFourierCoeff_apply, AddChar.charFourierCoeff_apply,
    AddChar.charFourierCoeff_apply]
  simp_rw [addChar_conj_zmod2, Finset.expect_mul]
  rw [Finset.expect_comm]
  have hinner : ∀ w₂ : G,
      (𝔼 w₁ : G, F₁ (w₂ + w₁) * F₂ w₂ * ψ w₁) =
        (F₂ w₂ * ψ w₂) * (𝔼 u : G, F₁ u * ψ u) := by
    intro w₂
    have hbij : (𝔼 w₁ : G, F₁ (w₂ + w₁) * F₂ w₂ * ψ w₁) =
        𝔼 u : G, F₁ u * F₂ w₂ * ψ (w₂ + u) :=
      Fintype.expect_equiv (Equiv.addLeft w₂) _ _ fun w₁ ↦ by
        have hψ : ψ w₁ = ψ (w₂ + (w₂ + w₁)) := by
          rw [← add_assoc, add_self_zmod2_mod, zero_add]
        rw [hψ]; rfl
    rw [hbij, Finset.mul_expect]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hinner, ← Finset.expect_mul, mul_comm]

private noncomputable def affineMvPoly {n : ℕ} (c₀ : ZMod 2)
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) : MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.C c₀ + ∑ i : Fin n, MvPolynomial.C (φ (Pi.single i 1)) * MvPolynomial.X i

private lemma totalDegree_affineMvPoly_le_one {n : ℕ} (c₀ : ZMod 2)
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (affineMvPoly c₀ φ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private lemma eval_affineMvPoly {n : ℕ} (c₀ : ZMod 2)
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : Fin n → ZMod 2) :
    MvPolynomial.eval x (affineMvPoly c₀ φ) = c₀ + φ x := by
  have hx : φ x = ∑ i : Fin n, φ (Pi.single i 1) * x i := by
    conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) by
      ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  simp [affineMvPoly, hx]

private lemma exists_alternating_subspace_and_quad {n : ℕ}
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    (hB_flip : γ ≤ 𝔼 k : Fin n → ZMod 2,
      ‖𝔼 y : Fin n → ZMod 2, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2) :
    ∃ (V₁ : Submodule (ZMod 2) (Fin n → ZMod 2)),
      γ ^ 2 / 8 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (Nat.card V₁ : ℝ) ∧
      (∀ w₁ w₂ : V₁, B w₁.1 w₂.1 = B w₂.1 w₁.1) ∧
      (∀ w : V₁, B w.1 w.1 = 0) := by
  let V := Fin n → ZMod 2
  let V₀ := LinearMap.ker (B + B.flip)
  have hV₀_card : γ ^ 2 / 4 * (Fintype.card V : ℝ) ≤ (Nat.card V₀ : ℝ) :=
    LinearMap.card_ker_skew_ge_of_expect_mulDeriv_bilinForm B hf hγ hB_flip
  have hV₀_symm : ∀ x ∈ V₀, ∀ y : V, B x y = B y x := by
    intro x hx y
    have h0 : B x y + B y x = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y
    calc
      B x y = B x y + (B x y + B y x) := by rw [h0, add_zero]
      _ = B y x := by rw [← add_assoc, add_self_zmod2_mod, zero_add]
  let d₀ : V₀ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ B v.1 v.1
      map_add' := fun u v ↦ by
        have hsymm : B u.1 v.1 + B v.1 u.1 = 0 := by
          rw [hV₀_symm u.1 u.2 v.1, add_self_zmod2_mod]
        calc
          B (u.1 + v.1) (u.1 + v.1) = B u.1 u.1 + B v.1 v.1 + (B u.1 v.1 + B v.1 u.1) := by
            simp only [map_add, LinearMap.add_apply]; abel
          _ = B u.1 u.1 + B v.1 v.1 := by rw [hsymm, add_zero]
      map_smul' := fun c u ↦ by rcases zmod2_zero_or_one c with rfl | rfl <;> simp }
  let V₁ : Submodule (ZMod 2) V := (LinearMap.ker d₀).map V₀.subtype
  have hV₁_card : γ ^ 2 / 8 * (Fintype.card V : ℝ) ≤ (Nat.card V₁ : ℝ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker d₀
    have hr_le : Module.finrank (ZMod 2) (LinearMap.range d₀) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
    have hmap_eq : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) (LinearMap.ker d₀) :=
      (Submodule.equivMapOfInjective V₀.subtype Subtype.val_injective
        (LinearMap.ker d₀)).finrank_eq.symm
    have hdim_le : Module.finrank (ZMod 2) V₀ ≤ Module.finrank (ZMod 2) V₁ + 1 := by omega
    have h0_card : (Nat.card V₀ : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) V₀ := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
      norm_cast
    have h1_card : (Nat.card V₁ : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) V₁ := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2]
      norm_cast
    have h2 : (Nat.card V₀ : ℝ) ≤ 2 * (Nat.card V₁ : ℝ) := by
      rw [h0_card, h1_card]
      calc
        (2 : ℝ) ^ Module.finrank (ZMod 2) V₀
          ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V₁ + 1) :=
            pow_le_pow_right₀ (by norm_num) hdim_le
        _ = 2 * (2 : ℝ) ^ Module.finrank (ZMod 2) V₁ := by rw [pow_succ, mul_comm]
    linarith
  refine ⟨V₁, hV₁_card, ?_, ?_⟩
  · intro w₁ w₂; rcases w₁.2 with ⟨u₁, _, hu₁⟩; rw [← hu₁]; exact hV₀_symm u₁.1 u₁.2 w₂.1
  · intro w; rcases w.2 with ⟨u, huK, hu⟩; rw [← hu]; exact huK

private noncomputable def isComplProdEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {V₁ Wc : Submodule (ZMod 2) V} (hCompl : IsCompl V₁ Wc) : Wc × V₁ ≃ V where
  toFun p := p.1.1 + p.2.1
  invFun x := (Wc.projectionOnto V₁ hCompl.symm x, V₁.projectionOnto Wc hCompl x)
  left_inv := fun ⟨t, w⟩ ↦ by
    apply Prod.ext <;> dsimp only
    · rw [map_add, Submodule.projectionOnto_apply_left hCompl.symm t,
        Submodule.projectionOnto_apply_right hCompl.symm w, add_zero]
    · rw [map_add, Submodule.projectionOnto_apply_right hCompl t,
        Submodule.projectionOnto_apply_left hCompl w, zero_add]
  right_inv x := by
    dsimp only
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : x ∈ V₁ ⊔ Wc) with
      ⟨v, hv, w, hw, rfl⟩
    have h1 : V₁.projectionOnto Wc hCompl (v + w) = ⟨v, hv⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hCompl ⟨v, hv⟩,
        Submodule.projectionOnto_apply_right hCompl ⟨w, hw⟩, add_zero]
    have h2 : Wc.projectionOnto V₁ hCompl.symm (v + w) = ⟨w, hw⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_right hCompl.symm ⟨v, hv⟩,
        Submodule.projectionOnto_apply_left hCompl.symm ⟨w, hw⟩, zero_add]
    rw [h1, h2]; exact add_comm w v

private lemma exists_coset_quad_char_corr {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {V₁ : Submodule (ZMod 2) V} [Fintype V₁] {Wc : Submodule (ZMod 2) V}
    (hCompl : IsCompl V₁ Wc) (hV₁_symm : ∀ w₁ w₂ : V₁, B w₁.1 w₂.1 = B w₂.1 w₁.1)
    (q₁ : V₁ → ZMod 2) (hq₁_add : ∀ w₁ w₂ : V₁, q₁ (w₁ + w₂) = q₁ w₁ + q₁ w₂ + B w₁.1 w₂.1)
    {γ : ℝ} (hB_flip : γ ≤ 𝔼 k : V, ‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2) :
    ∃ (tStar : V) (_ : tStar ∈ Wc) (χ : AddChar V₁ ℂ),
      Real.sqrt γ ≤
        ‖AddChar.charFourierCoeff (fun w : V₁ ↦ f (tStar + w.1) * (-1 : ℂ) ^ (q₁ w).val) χ‖ := by
  classical
  let decompEquiv : Wc × V₁ ≃ V := isComplProdEquiv hCompl
  have hexpect_r : ∀ G : V → ℝ, (𝔼 v : V, G v) = 𝔼 t : Wc, 𝔼 w : V₁, G (t.1 + w.1) := fun G ↦ by
    rw [← Fintype.expect_equiv decompEquiv (fun p ↦ G (p.1.1 + p.2.1)) G (fun _ ↦ rfl),
      ← Finset.expect_product', Finset.univ_product_univ]
  have hexpect_c : ∀ G : V → ℂ, (𝔼 v : V, G v) = 𝔼 t : Wc, 𝔼 w : V₁, G (t.1 + w.1) := fun G ↦ by
    rw [← Fintype.expect_equiv decompEquiv (fun p ↦ G (p.1.1 + p.2.1)) G (fun _ ↦ rfl),
      ← Finset.expect_product', Finset.univ_product_univ]
  let sliceFn : Wc × Wc → ℝ := fun p ↦ 𝔼 w₁ : V₁,
    ‖𝔼 w₂ : V₁, mulDeriv (p.1.1 + w₁.1) f (p.2.1 + w₂.1) *
      (-1 : ℂ) ^ (B (p.1.1 + w₁.1) (p.2.1 + w₂.1)).val‖ ^ 2
  have hcoset_avg : γ ≤ 𝔼 p : Wc × Wc, sliceFn p := by
    rw [hexpect_r] at hB_flip
    have hcs_t2 : ∀ (t₁ : Wc) (w₁ : V₁),
        ‖𝔼 y : V, mulDeriv (t₁.1 + w₁.1) f y * (-1 : ℂ) ^ (B (t₁.1 + w₁.1) y).val‖ ^ 2 ≤
        𝔼 t₂ : Wc, ‖𝔼 w₂ : V₁, mulDeriv (t₁.1 + w₁.1) f (t₂.1 + w₂.1) *
          (-1 : ℂ) ^ (B (t₁.1 + w₁.1) (t₂.1 + w₂.1)).val‖ ^ 2 := fun t₁ w₁ ↦ by
      rw [hexpect_c]
      simpa using norm_expect_mul_sq_le_expect (s := (Finset.univ : Finset Wc)) (fun _ ↦ (1 : ℂ))
        (fun t₂ ↦ 𝔼 w₂ : V₁, mulDeriv (t₁.1 + w₁.1) f (t₂.1 + w₂.1) *
          (-1 : ℂ) ^ (B (t₁.1 + w₁.1) (t₂.1 + w₂.1)).val)
    refine hB_flip.trans ((Finset.expect_le_expect fun t₁ _ ↦
      Finset.expect_le_expect fun w₁ _ ↦ hcs_t2 t₁ w₁).trans_eq ?_)
    rw [← Finset.univ_product_univ, Finset.expect_product]
    exact Finset.expect_congr rfl fun t₁ _ ↦ Finset.expect_comm _ _ _
  obtain ⟨⟨t₁, t₂⟩, _, hp_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty sliceFn
  have hγ_slice : γ ≤ sliceFn (t₁, t₂) := by
    rw [← hp_max]
    exact hcoset_avg.trans (Finset.expect_le Finset.univ_nonempty fun _ hp ↦ Finset.le_sup' _ hp)
  let tStar : V := t₁.1 + t₂.1
  let F₁ : V₁ → ℂ := fun w ↦ f (tStar + w.1) * (-1 : ℂ) ^ (q₁ w).val
  let F₂ : V₁ → ℂ := fun w ↦ starRingEnd ℂ (f (t₂.1 + w.1)) * (-1 : ℂ) ^ (q₁ w + B t₁.1 w.1).val
  have hslice_conv : γ ≤ 𝔼 w₁ : V₁, ‖𝔼 w₂ : V₁, F₁ (w₂ + w₁) * F₂ w₂‖ ^ 2 := by
    refine hγ_slice.trans_eq (Finset.expect_congr rfl fun w₁ _ ↦ ?_)
    have hpull : (𝔼 w₂ : V₁, mulDeriv (t₁.1 + w₁.1) f (t₂.1 + w₂.1) *
          (-1 : ℂ) ^ (B (t₁.1 + w₁.1) (t₂.1 + w₂.1)).val) =
        (-1 : ℂ) ^ (B t₁.1 t₂.1 + B w₁.1 t₂.1 + q₁ w₁).val *
          (𝔼 w₂ : V₁, F₁ (w₂ + w₁) * F₂ w₂) := by
      rw [Finset.mul_expect]; refine Finset.expect_congr rfl fun w₂ _ ↦ ?_
      have hB_split : B (t₁.1 + w₁.1) (t₂.1 + w₂.1) =
          (B t₁.1 t₂.1 + B w₁.1 t₂.1 + q₁ w₁) + q₁ (w₂ + w₁) + (q₁ w₂ + B t₁.1 w₂.1) := by
        have hq12 : B w₁.1 w₂.1 = q₁ (w₂ + w₁) + q₁ w₁ + q₁ w₂ := by
          rw [hq₁_add w₂ w₁, hV₁_symm w₂ w₁]
          calc
            B w₁.1 w₂.1 = B w₁.1 w₂.1 + (q₁ w₁ + q₁ w₁) + (q₁ w₂ + q₁ w₂) := by
              rw [add_self_zmod2_mod, add_self_zmod2_mod, add_zero, add_zero]
            _ = _ := by abel
        simp only [map_add, LinearMap.add_apply]; rw [hq12]; abel
      have harg : (t₂.1 + w₂.1) + (t₁.1 + w₁.1) = tStar + (w₂ + w₁).1 := by
        simp only [tStar, Submodule.coe_add]; abel
      dsimp only [F₁, F₂, mulDeriv_apply]
      rw [harg, hB_split, LinearMap.neg_one_pow_zmod_two_add, LinearMap.neg_one_pow_zmod_two_add]
      ring
    rw [hpull, norm_mul, show ‖(-1 : ℂ) ^ (B t₁.1 t₂.1 + B w₁.1 t₂.1 + q₁ w₁).val‖ = 1 by simp,
      one_mul]
  obtain ⟨χ, _, hχ_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ψ : AddChar V₁ ℂ ↦ ‖AddChar.charFourierCoeff F₁ ψ‖ ^ 2)
  refine ⟨tStar, Wc.add_mem t₁.2 t₂.2, χ, ?_⟩
  have hF₂_sum : ∑ ψ : AddChar V₁ ℂ, ‖AddChar.charFourierCoeff F₂ ψ‖ ^ 2 ≤ 1 := by
    rw [← AddChar.expect_norm_sq_eq_sum_charFourierCoeff F₂]
    refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ pow_le_one₀ (norm_nonneg _) ?_
    dsimp [F₂]; rw [norm_mul, Complex.norm_conj,
      show ‖(-1 : ℂ) ^ (q₁ w + B t₁.1 w.1).val‖ = 1 by simp, mul_one]; exact hf _
  have hχ_sq : γ ≤ ‖AddChar.charFourierCoeff F₁ χ‖ ^ 2 := calc
    γ ≤ 𝔼 w₁ : V₁, ‖𝔼 w₂ : V₁, F₁ (w₂ + w₁) * F₂ w₂‖ ^ 2 := hslice_conv
    _ = ∑ ψ : AddChar V₁ ℂ,
          ‖AddChar.charFourierCoeff F₁ ψ‖ ^ 2 * ‖AddChar.charFourierCoeff F₂ ψ‖ ^ 2 := by
        rw [AddChar.expect_norm_sq_eq_sum_charFourierCoeff]
        exact Finset.sum_congr rfl fun ψ _ ↦ by
          rw [charFourierCoeff_expect_mul_zmod2 F₁ F₂ ψ, norm_mul, mul_pow]
    _ ≤ ∑ ψ : AddChar V₁ ℂ,
          ‖AddChar.charFourierCoeff F₁ χ‖ ^ 2 * ‖AddChar.charFourierCoeff F₂ ψ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ψ hψ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← hχ_max]; exact Finset.le_sup' (fun ψ' ↦ ‖AddChar.charFourierCoeff F₁ ψ'‖ ^ 2) hψ
    _ ≤ ‖AddChar.charFourierCoeff F₁ χ‖ ^ 2 := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hF₂_sum (sq_nonneg _)).trans_eq (mul_one _)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hχ_sq

/-- **Quadratic polynomial integration of affine derivative-phase correlations**: if a pointwise
`1`-bounded function `f : (Fin n → ZMod 2) → ℂ` satisfies
`γ ≤ 𝔼 h, ‖𝔼 x, mulDeriv h f x * (-1) ^ (∑ i, x i * (L h i + c₀ i)).val‖ ^ 2` for some linear map
`L`, shift `c₀`, and `γ > 0`, then there exists `P : MvPolynomial (Fin n) (ZMod 2)` with
`P.totalDegree ≤ 2` and `(1 / 8) * γ ^ (5 / 2) ≤ ‖𝔼 x, f x * (-1) ^ (eval x P).val‖`, proved under
standard Lean axioms. -/
theorem exists_quadratic_mvPolynomial_of_expect_mulDeriv_affine {n : ℕ}
    {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (c₀ : Fin n → ZMod 2) {γ : ℝ} (hγ : 0 < γ)
    (hcorr : γ ≤ 𝔼 h : Fin n → ZMod 2,
      ‖𝔼 x : Fin n → ZMod 2, mulDeriv h f x *
        (-1 : ℂ) ^ (∑ i : Fin n, x i * (L h i + c₀ i)).val‖ ^ 2) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ 2 ∧
      (1 / 8 : ℝ) * γ ^ ((5 : ℝ) / 2) ≤
        ‖𝔼 x : Fin n → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x P).val‖ := by
  classical
  let V := Fin n → ZMod 2
  let B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun x y ↦ ∑ i : Fin n, x i * L y i)
      (fun x₁ x₂ y ↦ by simp only [V, Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c x y ↦ by
        simp only [V, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
      (fun x y₁ y₂ ↦ by simp only [V, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c x y ↦ by
        simp only [V, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  let ℓ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ ∑ i : Fin n, x i * c₀ i
      map_add' := fun x₁ x₂ ↦ by simp only [V, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [V, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ }
  have hB_flip : γ ≤ 𝔼 k : V, ‖𝔼 y : V, mulDeriv k f y * (-1 : ℂ) ^ (B k y).val‖ ^ 2 := by
    refine (hcorr.trans_eq ?_).trans (expect_mulDeriv_bilinForm_add_linear_le B ℓ f)
    refine Finset.expect_congr rfl fun h _ ↦ ?_
    congr 2; refine Finset.expect_congr rfl fun x _ ↦ ?_; congr 2
    simp [B, ℓ, mul_add, Finset.sum_add_distrib]
  obtain ⟨V₁, hV₁_nat, hV₁_symm, hV₁_diag⟩ :=
    exists_alternating_subspace_and_quad B hf hγ hB_flip
  have hV₁_card : γ ^ 2 / 8 * (Fintype.card V : ℝ) ≤ (Fintype.card V₁ : ℝ) := by
    rwa [Nat.card_eq_fintype_card] at hV₁_nat
  let m₁ := Module.finrank (ZMod 2) V₁
  let b₁ : Module.Basis (Fin m₁) (ZMod 2) V₁ := Module.finBasis (ZMod 2) V₁
  let M₁ : Fin m₁ → Fin m₁ → ZMod 2 := fun r₁ r₂ ↦ B (b₁ r₁).1 (b₁ r₂).1
  let q₁ : V₁ → ZMod 2 := fun w ↦ quadUpperCoord M₁ (b₁.repr w)
  have hq₁_add : ∀ w₁ w₂ : V₁, q₁ (w₁ + w₂) = q₁ w₁ + q₁ w₂ + B w₁.1 w₂.1 := by
    intro w₁ w₂
    have hw_exp : ∀ w : V₁, w.1 = ∑ r : Fin m₁, b₁.repr w r • (b₁ r).1 := fun w ↦ by
      have hsub := congrArg Subtype.val (b₁.sum_repr w).symm; rwa [Submodule.coe_sum] at hsub
    have hB_exp : B w₁.1 w₂.1 =
        ∑ r₁ : Fin m₁, ∑ r₂ : Fin m₁, M₁ r₁ r₂ * (b₁.repr w₁ r₁ * b₁.repr w₂ r₂) := by
      rw [hw_exp w₁, map_sum]; simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [hw_exp w₂, map_sum, Finset.mul_sum]; simp only [map_smul, smul_eq_mul, M₁]
      exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
    have hcoe_add : (b₁.repr (w₁ + w₂) : Fin m₁ → ZMod 2) = b₁.repr w₁ + b₁.repr w₂ := by
      ext r; simp
    dsimp only [q₁]; rw [hcoe_add, quadUpperCoord_add M₁ (fun r ↦ hV₁_diag (b₁ r))
      (fun r₁ r₂ ↦ hV₁_symm (b₁ r₁) (b₁ r₂)), hB_exp]
  obtain ⟨Wc, hCompl⟩ := Submodule.exists_isCompl V₁
  obtain ⟨tStar, htStar_mem, χ, hχ_ge⟩ :=
    exists_coset_quad_char_corr B hf hCompl hV₁_symm q₁ hq₁_add hB_flip
  let F₁ : V₁ → ℂ := fun w ↦ f (tStar + w.1) * (-1 : ℂ) ^ (q₁ w).val
  let π₁ : V →ₗ[ZMod 2] V₁ := V₁.projectionOnto Wc hCompl
  let πc : V →ₗ[ZMod 2] Wc := Wc.projectionOnto V₁ hCompl.symm
  let decompEquiv : Wc × V₁ ≃ V := isComplProdEquiv hCompl
  let lam₀ : V₁ →ₗ[ZMod 2] ZMod 2 := addCharToLinearZMod2 χ
  have hcoset_ind :
      (((Fintype.card V₁ : ℂ) / (Fintype.card V : ℂ)) * AddChar.charFourierCoeff F₁ χ) =
      𝔼 ψ : AddChar Wc ℂ, 𝔼 x : V,
        f x * (-1 : ℂ) ^ (q₁ (π₁ (x + tStar)) + lam₀ (π₁ (x + tStar))).val *
          ψ (πc (x + tStar)) := by
    have ht_π₁ : π₁ tStar = 0 := Submodule.projectionOnto_apply_right hCompl ⟨tStar, htStar_mem⟩
    have ht_πc : πc tStar = ⟨tStar, htStar_mem⟩ :=
      Submodule.projectionOnto_apply_left hCompl.symm ⟨tStar, htStar_mem⟩
    rw [Finset.expect_comm]
    have hite : ∀ x : V, (𝔼 ψ : AddChar Wc ℂ,
          f x * (-1 : ℂ) ^ (q₁ (π₁ (x + tStar)) + lam₀ (π₁ (x + tStar))).val *
            ψ (πc (x + tStar))) =
        if πc x = ⟨tStar, htStar_mem⟩ then f x * (-1 : ℂ) ^ (q₁ (π₁ x) + lam₀ (π₁ x)).val
        else 0 := fun x ↦ by
      rw [← Finset.mul_expect, AddChar.expect_apply_eq_ite]
      have hcond : πc (x + tStar) = 0 ↔ πc x = ⟨tStar, htStar_mem⟩ := by
        rw [map_add, ht_πc, ← sub_eq_add_zmod2_mod, sub_eq_zero]
      have hπ₁_add : π₁ (x + tStar) = π₁ x := by rw [map_add, ht_π₁, add_zero]
      simp only [hcond, hπ₁_add]; split_ifs <;> simp
    simp_rw [hite]
    rw [← Fintype.expect_equiv decompEquiv
      (fun p : Wc × V₁ ↦ if πc (p.1.1 + p.2.1) = ⟨tStar, htStar_mem⟩ then
        f (p.1.1 + p.2.1) * (-1 : ℂ) ^ (q₁ (π₁ (p.1.1 + p.2.1)) + lam₀ (π₁ (p.1.1 + p.2.1))).val
      else 0) _ (fun _ ↦ rfl), ← Finset.univ_product_univ, Finset.expect_product]
    have hsimp_t : ∀ t : Wc,
        (𝔼 w : V₁, if πc (t.1 + w.1) = ⟨tStar, htStar_mem⟩ then
            f (t.1 + w.1) * (-1 : ℂ) ^ (q₁ (π₁ (t.1 + w.1)) + lam₀ (π₁ (t.1 + w.1))).val
          else 0) =
        if t = ⟨tStar, htStar_mem⟩ then AddChar.charFourierCoeff F₁ χ else 0 := fun t ↦ by
      have hpair : ∀ w : V₁, πc (t.1 + w.1) = t ∧ π₁ (t.1 + w.1) = w := fun w ↦
        Prod.mk.inj (decompEquiv.left_inv (t, w))
      have hcongr : ∀ w : V₁,
          (if πc (t.1 + w.1) = ⟨tStar, htStar_mem⟩ then
            f (t.1 + w.1) * (-1 : ℂ) ^ (q₁ (π₁ (t.1 + w.1)) + lam₀ (π₁ (t.1 + w.1))).val
          else 0) =
          if t = ⟨tStar, htStar_mem⟩ then f (t.1 + w.1) * (-1 : ℂ) ^ (q₁ w + lam₀ w).val
          else 0 := fun w ↦ by rw [(hpair w).1, (hpair w).2]
      simp_rw [hcongr]; split_ifs with ht
      · subst ht; rw [AddChar.charFourierCoeff_apply]
        refine Finset.expect_congr rfl fun w _ ↦ ?_
        dsimp only [F₁, lam₀]
        rw [addChar_conj_zmod2, ← addCharToLinearZMod2_spec χ w,
          LinearMap.neg_one_pow_zmod_two_add, mul_assoc]
      · simp
    simp_rw [hsimp_t]
    rw [Fintype.expect_ite_eq', NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
    have hcard_prod : (Fintype.card V : ℂ) = (Fintype.card Wc : ℂ) * (Fintype.card V₁ : ℂ) := by
      exact_mod_cast (Fintype.card_congr decompEquiv).symm.trans (Fintype.card_prod Wc V₁)
    have hWc_ne : (Fintype.card Wc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hV₁_ne : (Fintype.card V₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hcard_prod]; field_simp
  let corrWc : AddChar Wc ℂ → ℝ := fun ψ' ↦ ‖𝔼 x : V,
    f x * (-1 : ℂ) ^ (q₁ (π₁ (x + tStar)) + lam₀ (π₁ (x + tStar))).val * ψ' (πc (x + tStar))‖
  obtain ⟨ψ, _, hψ_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty corrWc
  let μ₀ : Wc →ₗ[ZMod 2] ZMod 2 := addCharToLinearZMod2 ψ
  let ℓCoord : Fin m₁ → V →ₗ[ZMod 2] ZMod 2 := fun r ↦ (b₁.coord r).comp π₁
  let Lpoly : Fin m₁ → MvPolynomial (Fin n) (ZMod 2) :=
    fun r ↦ affineMvPoly (ℓCoord r tStar) (ℓCoord r)
  let linHom : V →ₗ[ZMod 2] ZMod 2 := lam₀.comp π₁ + μ₀.comp πc
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    (∑ r₁ : Fin m₁, ∑ r₂ : Fin m₁,
      if r₁ < r₂ then MvPolynomial.C (M₁ r₁ r₂) * Lpoly r₁ * Lpoly r₂ else 0) +
      affineMvPoly (linHom tStar) linHom
  have hP_deg : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun r₁ _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun r₂ _ ↦ ?_
      split_ifs
      · have hL1 : (Lpoly r₁).totalDegree ≤ 1 := totalDegree_affineMvPoly_le_one _ _
        have hL2 : (Lpoly r₂).totalDegree ≤ 1 := totalDegree_affineMvPoly_le_one _ _
        have hd1 : (MvPolynomial.C (M₁ r₁ r₂) * Lpoly r₁).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]; exact hL1
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · simp
    · exact (totalDegree_affineMvPoly_le_one _ _).trans (by decide)
  have hP_eval : ∀ x : V, (-1 : ℂ) ^ (MvPolynomial.eval x P).val =
      (-1 : ℂ) ^ (q₁ (π₁ (x + tStar)) + lam₀ (π₁ (x + tStar))).val * ψ (πc (x + tStar)) := by
    intro x
    have hL_eval : ∀ r : Fin m₁, MvPolynomial.eval x (Lpoly r) = b₁.repr (π₁ (x + tStar)) r := by
      intro r; rw [eval_affineMvPoly, add_comm, ← map_add (ℓCoord r)]; rfl
    have hQ_eval : MvPolynomial.eval x (∑ r₁ : Fin m₁, ∑ r₂ : Fin m₁,
          if r₁ < r₂ then MvPolynomial.C (M₁ r₁ r₂) * Lpoly r₁ * Lpoly r₂ else 0) =
        q₁ (π₁ (x + tStar)) := by
      simp only [map_sum, q₁, quadUpperCoord]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      split_ifs <;> simp [hL_eval]
    have hlin_eval : MvPolynomial.eval x (affineMvPoly (linHom tStar) linHom) =
        lam₀ (π₁ (x + tStar)) + μ₀ (πc (x + tStar)) := by
      rw [eval_affineMvPoly, add_comm, ← map_add linHom]; rfl
    have heval : MvPolynomial.eval x P =
        (q₁ (π₁ (x + tStar)) + lam₀ (π₁ (x + tStar))) + μ₀ (πc (x + tStar)) := by
      dsimp only [P]; rw [map_add, hQ_eval, hlin_eval, add_assoc]
    rw [heval, LinearMap.neg_one_pow_zmod_two_add, addCharToLinearZMod2_spec ψ (πc (x + tStar))]
  refine ⟨P, hP_deg, ?_⟩
  have hcorr_P : ((Fintype.card V₁ : ℝ) / (Fintype.card V : ℝ)) * Real.sqrt γ ≤
      ‖𝔼 x : V, f x * (-1 : ℂ) ^ (MvPolynomial.eval x P).val‖ := by
    have h1 : ((Fintype.card V₁ : ℝ) / (Fintype.card V : ℝ)) * ‖AddChar.charFourierCoeff F₁ χ‖ ≤
        corrWc ψ := by
      have hnorm_lhs :
          ‖((Fintype.card V₁ : ℂ) / (Fintype.card V : ℂ)) * AddChar.charFourierCoeff F₁ χ‖ =
          ((Fintype.card V₁ : ℝ) / (Fintype.card V : ℝ)) * ‖AddChar.charFourierCoeff F₁ χ‖ := by
        rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      rw [← hnorm_lhs, hcoset_ind, ← hψ_max]
      exact (norm_expect_le_expect_norm Finset.univ _).trans
        (Finset.expect_le Finset.univ_nonempty fun ψ' hψ' ↦ Finset.le_sup' corrWc hψ')
    refine ((mul_le_mul_of_nonneg_left hχ_ge (by positivity)).trans h1).trans_eq ?_
    dsimp only [corrWc]; congr 1
    exact Finset.expect_congr rfl fun x _ ↦ by rw [hP_eval x, mul_assoc]
  have hratio : γ ^ 2 / 8 ≤ (Fintype.card V₁ : ℝ) / (Fintype.card V : ℝ) := by
    rwa [le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := V)))]
  have hrpow_id : (1 / 8 : ℝ) * γ ^ ((5 : ℝ) / 2) = (γ ^ 2 / 8) * Real.sqrt γ := by
    rw [Real.sqrt_eq_rpow, show ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hγ, Real.rpow_natCast]; ring
  rw [hrpow_id]
  exact (mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg γ)).trans hcorr_P

/-- Concrete non-vacuity witness on `Fin 2 → ZMod 2`: for the inner-product bent phase
`f x = (-1) ^ (x 0 * x 1).val` and coordinate swap `L (h₀, h₁) = (h₁, h₀)`, the mean-square
derivative correlation equals `1`, and `exists_quadratic_mvPolynomial_of_expect_mulDeriv_affine`
produces a quadratic multivariate polynomial with correlation at least `1 / 8`, proved under
standard Lean axioms. -/
theorem exists_quadratic_mvPolynomial_bent_fin_two_witness :
    let f : (Fin 2 → ZMod 2) → ℂ := fun x ↦ (-1 : ℂ) ^ (x 0 * x 1).val
    let L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun h ↦ ![h 1, h 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
    (𝔼 h : Fin 2 → ZMod 2,
      ‖𝔼 x : Fin 2 → ZMod 2, mulDeriv h f x *
        (-1 : ℂ) ^ (∑ i : Fin 2, x i * L h i).val‖ ^ 2) = 1 ∧
    ∃ P : MvPolynomial (Fin 2) (ZMod 2), P.totalDegree ≤ 2 ∧
      (1 / 8 : ℝ) ≤ ‖𝔼 x : Fin 2 → ZMod 2, f x * (-1 : ℂ) ^ (MvPolynomial.eval x P).val‖ := by
  intro f L
  have h1 :
      (𝔼 h : Fin 2 → ZMod 2,
        ‖𝔼 x : Fin 2 → ZMod 2, mulDeriv h f x *
          (-1 : ℂ) ^ (∑ i : Fin 2, x i * L h i).val‖ ^ 2) = 1 := by
    have hinner : ∀ h : Fin 2 → ZMod 2,
        ‖𝔼 x : Fin 2 → ZMod 2, mulDeriv h f x *
          (-1 : ℂ) ^ (∑ i : Fin 2, x i * L h i).val‖ ^ 2 = 1 := by
      intro h
      have hpt : ∀ x : Fin 2 → ZMod 2,
          mulDeriv h f x * (-1 : ℂ) ^ (∑ i : Fin 2, x i * L h i).val =
            (-1 : ℂ) ^ (h 0 * h 1).val := fun x ↦ by
        rw [Fin.sum_univ_two]; dsimp [f, L, mulDeriv_apply]
        rw [neg_one_pow_zmod2_conj_complex, ← LinearMap.neg_one_pow_zmod_two_add,
          ← LinearMap.neg_one_pow_zmod_two_add]
        congr 2
        generalize x 0 = a, x 1 = b, h 0 = c, h 1 = d
        revert a b c d; decide
      simp_rw [hpt, Finset.expect_const Finset.univ_nonempty]; simp
    simp_rw [hinner, Finset.expect_const Finset.univ_nonempty]
  refine ⟨h1, ?_⟩
  have hf_le : ∀ x : Fin 2 → ZMod 2, ‖f x‖ ≤ 1 := fun x ↦ by dsimp [f]; simp
  have hcorr : (1 : ℝ) ≤ 𝔼 h : Fin 2 → ZMod 2,
      ‖𝔼 x : Fin 2 → ZMod 2, mulDeriv h f x *
        (-1 : ℂ) ^ (∑ i : Fin 2, x i * (L h i + (0 : Fin 2 → ZMod 2) i)).val‖ ^ 2 := by
    simpa using h1.ge
  obtain ⟨P, hP_deg, hP_corr⟩ :=
    exists_quadratic_mvPolynomial_of_expect_mulDeriv_affine hf_le L 0 zero_lt_one hcorr
  rw [Real.one_rpow, mul_one] at hP_corr
  exact ⟨P, hP_deg, hP_corr⟩

end AffineShiftAndIntegration

end AddCommGroup
