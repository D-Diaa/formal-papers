module

public import PaperLib.Combinatorics.BooleanFunction.AlmostPerfectNonlinear

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Yoshiara's Theorem on CCZ and EA Equivalence of Quadratic APN Functions

This module proves Yoshiara's theorem (S. Yoshiara, *Equivalences of quadratic APN functions*,
J. Algebraic Combin. 35 (2012), 481–486): any two Carlet–Charpin–Zinoviev (CCZ) equivalent
quadratic almost perfect nonlinear (APN) maps on a finite-dimensional vector space $V$ over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$ of dimension $\dim_{\mathbb{F}_2} V \ge 6$ are extended
affine (EA) equivalent.

## Main declarations

- `BooleanFunction.isEAEquiv_of_isCCZEquiv_of_quadraticMap`: Yoshiara's theorem showing that
  CCZ-equivalent quadratic APN maps on a finite $\mathbb{F}_2$-vector space of dimension at least
  $6$ are EA-equivalent.
- `BooleanFunction.isCCZEquiv_iff_isEAEquiv_of_quadraticMap`: equivalence of CCZ and EA
  equivalence for quadratic APN maps in dimension at least $6$.
- `BooleanFunction.goldCube_isCCZEquiv_self_galoisField_two_six`,
  `BooleanFunction.goldCube_isEAEquiv_self_galoisField_two_six`,
  `BooleanFunction.nonQuadratic_cczEquiv_not_eaEquiv_galoisField_two_six`: concrete
  non-vacuity and sharpness witnesses on $\mathbb{F}_{64} = \mathrm{GaloisField}\,2\,6$.
-/

public section

namespace BooleanFunction

/-! ### Characteristic-2 Quadratic and Linear Helpers -/

section Helpers

private lemma two_nsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    2 • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_smul]
private lemma two_zsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (2 : ℤ) • x = 0 := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, natCast_zsmul]; exact two_nsmul_eq_zero x
private lemma four_zsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (4 : ℤ) • x = 0 := by
  rw [show (4 : ℤ) = 2 * 2 from rfl, mul_smul, two_zsmul_eq_zero]
private lemma six_zsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (6 : ℤ) • x = 0 := by
  rw [show (6 : ℤ) = 3 * 2 from rfl, mul_smul, two_zsmul_eq_zero, smul_zero]
private lemma add_self_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by rw [← two_nsmul, two_nsmul_eq_zero]
private lemma sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero y)]
private lemma eq_iff_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x = y ↔ x + y = 0 :=
  ⟨fun h ↦ h ▸ add_self_eq_zero x, fun h ↦ by
    have h1 := congrArg (· + y) h; rwa [add_assoc, add_self_eq_zero, add_zero, zero_add] at h1⟩
private lemma add_cancel_left {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + (x + y) = y := by rw [← add_assoc, add_self_eq_zero, zero_add]
private lemma add_cancel_right {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y + y = x := by rw [add_assoc, add_self_eq_zero, add_zero]
private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 :=
  (zmod2_cases c).resolve_left hc
private lemma quadraticMap_polar_eq_add {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (Q : QuadraticMap (ZMod 2) V W) (a x : V) :
    QuadraticMap.polar Q a x = Q (a + x) + Q a + Q x := by
  rw [QuadraticMap.polar, sub_eq_add, sub_eq_add]
private lemma quadraticMap_add_eq {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (Q : QuadraticMap (ZMod 2) V W) (a x : V) :
    Q (a + x) = Q a + Q x + QuadraticMap.polar Q a x := by
  rw [quadraticMap_polar_eq_add]; abel_nf; simp only [two_zsmul_eq_zero, zero_add]
private lemma quadraticMap_polar_self_zero {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (Q : QuadraticMap (ZMod 2) V W) (a : V) :
    QuadraticMap.polar Q a a = 0 := by rw [QuadraticMap.polar_self, two_nsmul_eq_zero]
private lemma quadraticMap_add3_eq {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (Q : QuadraticMap (ZMod 2) V W) (u v w : V) :
    Q (u + v + w) = Q u + Q v + Q w +
      QuadraticMap.polar Q u v + QuadraticMap.polar Q u w + QuadraticMap.polar Q v w := by
  rw [quadraticMap_add_eq Q (u + v) w, quadraticMap_add_eq Q u v, QuadraticMap.polar_add_left]
  abel
private def linearToQuadraticMap {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (L : V →ₗ[ZMod 2] W) : QuadraticMap (ZMod 2) V W :=
  have hp : ∀ u v : V, QuadraticMap.polar L u v = 0 := fun u v ↦ by
    simp only [QuadraticMap.polar, map_add, sub_eq_add]; abel_nf
    simp only [two_zsmul_eq_zero, add_zero]
  QuadraticMap.ofPolar L (fun c x ↦ by rcases zmod2_cases c with rfl | rfl <;> simp)
    (fun x x' y ↦ by rw [hp (x + x') y, hp x y, hp x' y, add_zero])
    (fun c x y ↦ by rw [hp (c • x) y, hp x y, smul_zero])
private def shiftQuadraticMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticMap (ZMod 2) V V) (c : V) : QuadraticMap (ZMod 2) V V :=
  Q + linearToQuadraticMap ((QuadraticMap.polarBilin Q).flip c)
private lemma shiftQuadraticMap_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticMap (ZMod 2) V V) (c z : V) : shiftQuadraticMap Q c z = Q (z + c) + Q c := by
  change Q z + QuadraticMap.polar Q z c = Q (z + c) + Q c
  rw [quadraticMap_add_eq Q z c]; abel_nf; simp only [two_zsmul_eq_zero, add_zero]
private lemma shiftQuadraticMap_polar {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticMap (ZMod 2) V V) (c a x : V) :
    QuadraticMap.polar (shiftQuadraticMap Q c) a x = QuadraticMap.polar Q a x := by
  simp only [quadraticMap_polar_eq_add, shiftQuadraticMap_apply]
  rw [quadraticMap_add3_eq, quadraticMap_add_eq Q a c, quadraticMap_add_eq Q x c,
    quadraticMap_add_eq Q a x]
  abel_nf; simp only [two_zsmul_eq_zero, six_zsmul_eq_zero, zero_add, add_zero]
private def linearMapOfPolarZero {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (H : QuadraticMap (ZMod 2) V W)
    (hH : ∀ a x : V, QuadraticMap.polar H a x = 0) : V →ₗ[ZMod 2] W where
  toFun := H
  map_add' a x := by rw [quadraticMap_add_eq, hH a x, add_zero]
  map_smul' c x := by rcases zmod2_cases c with rfl | rfl <;> simp
private lemma exists_dual_eq_one_of_not_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (p : Submodule (ZMod 2) V) {v₀ : V} (hv₀ : v₀ ∉ p) :
    ∃ ψ : Module.Dual (ZMod 2) V, p ≤ LinearMap.ker ψ ∧ ψ v₀ = 1 := by
  let q₀ : V ⧸ p := Submodule.Quotient.mk v₀
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ hv₀ ((Submodule.Quotient.mk_eq_zero p).mp h0)
  let S : Submodule (ZMod 2) (V ⧸ p) := Submodule.span (ZMod 2) {q₀}
  let m : S → ZMod 2 := fun s ↦ Classical.choose (Submodule.mem_span_singleton.mp s.2)
  have hm : ∀ s : S, m s • q₀ = s.1 := fun s ↦
    Classical.choose_spec (Submodule.mem_span_singleton.mp s.2)
  let φ₀ : S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := m
      map_add' := fun s₁ s₂ ↦ smul_left_injective (ZMod 2) hq₀ (by
        dsimp only; rw [add_smul, hm s₁, hm s₂, hm (s₁ + s₂), Submodule.coe_add])
      map_smul' := fun c s ↦ smul_left_injective (ZMod 2) hq₀ (by
        dsimp only
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, hm s, hm (c • s), Submodule.coe_smul]) }
  have hmem : q₀ ∈ S := Submodule.subset_span (Set.mem_singleton q₀)
  have hφ₀_q₀ : φ₀ ⟨q₀, hmem⟩ = 1 := smul_left_injective (ZMod 2) hq₀ (by simpa [φ₀] using hm _)
  obtain ⟨psiExt, hpsiExt⟩ := LinearMap.exists_extend φ₀
  refine ⟨psiExt.comp (Submodule.mkQ p), fun x hx ↦ ?_, ?_⟩
  · simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero p).mpr hx]
  · simpa [hφ₀_q₀] using LinearMap.congr_fun hpsiExt ⟨q₀, hmem⟩
private lemma finrank_ker_comp_subtype_le {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite V] (M : Submodule (ZMod 2) V)
    (f : V →ₗ[ZMod 2] W) :
    Module.finrank (ZMod 2) (LinearMap.ker (f.comp M.subtype)) ≤
      Module.finrank (ZMod 2) (M ⊓ LinearMap.ker f : Submodule (ZMod 2) V) := by
  let g : LinearMap.ker (f.comp M.subtype) →ₗ[ZMod 2]
      (M ⊓ LinearMap.ker f : Submodule (ZMod 2) V) :=
    { toFun := fun x ↦ ⟨x.1.1, Submodule.mem_inf.mpr ⟨x.1.2, x.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := g) fun x y h ↦
    Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : (M ⊓ LinearMap.ker f : Submodule (ZMod 2) V) → V) h))
end Helpers
/-! ### Non-Existence of Hyperplane-Valued Quadratic APN Polar Maps -/
section HyperplaneObstruction
private def zmod2Sign (c : ZMod 2) : ℤ := if c = 0 then 1 else -1
private lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
private lemma zmod2Sign_one : zmod2Sign 1 = -1 := rfl
private lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
private lemma sq_sum_zmod2Sign {V : Type*} [AddCommGroup V] [Fintype V]
    (f : V → ZMod 2) (df : V → V → ZMod 2)
    (hdf : ∀ a x : V, f (a + x) = f a + f x + df a x) :
    (∑ x : V, zmod2Sign (f x)) ^ 2 =
      ∑ a : V, zmod2Sign (f a) * ∑ x : V, zmod2Sign (df a x) := by
  have hz2 : ∀ c : ZMod 2, zmod2Sign c ^ 2 = 1 := fun c ↦ by
    rcases zmod2_cases c with rfl | rfl <;> decide
  calc
    (∑ x : V, zmod2Sign (f x)) ^ 2
        = ∑ x : V, ∑ y : V, zmod2Sign (f x) * zmod2Sign (f y) := by rw [sq, Finset.sum_mul_sum]
    _ = ∑ x : V, ∑ a : V, zmod2Sign (f x) * zmod2Sign (f (a + x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simpa [add_comm] using
              (Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ zmod2Sign (f x) * zmod2Sign (f y))).symm
    _ = ∑ a : V, ∑ x : V, zmod2Sign (f x) * zmod2Sign (f (a + x)) := Finset.sum_comm
    _ = ∑ a : V, zmod2Sign (f a) * ∑ x : V, zmod2Sign (df a x) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hdf a x, zmod2Sign_add, zmod2Sign_add]
            have hmul : zmod2Sign (f x) * (zmod2Sign (f a) * zmod2Sign (f x) * zmod2Sign (df a x)) =
                zmod2Sign (f x) ^ 2 * zmod2Sign (f a) * zmod2Sign (df a x) := by ring
            rw [hmul, hz2, one_mul]
private lemma sum_zmod2Sign_linear_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (L : V →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) : ∑ x : V, zmod2Sign (L x) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : V, L a ≠ 0 := by by_contra! h0; exact hL (LinearMap.ext h0)
  have hshift : ∑ x : V, zmod2Sign (L (x + a)) = ∑ x : V, zmod2Sign (L x) :=
    Equiv.sum_comp (Equiv.addRight a) (fun x ↦ zmod2Sign (L x))
  have hneg : ∑ x : V, zmod2Sign (L (x + a)) = -∑ x : V, zmod2Sign (L x) := by
    simp only [map_add, zmod2Sign_add, zmod2_eq_one_of_ne_zero ha, zmod2Sign_one, mul_neg, mul_one,
      Finset.sum_neg_distrib]
  omega
private lemma sum_zmod2Sign_dual_eval {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [DecidableEq H] [Fintype (Module.Dual (ZMod 2) H)] (w : H) :
    ∑ φ : Module.Dual (ZMod 2) H, zmod2Sign (φ w) =
      if w = 0 then (Fintype.card (Module.Dual (ZMod 2) H) : ℤ) else 0 := by
  by_cases hw : w = 0
  · subst hw; simp [zmod2Sign_zero]
  · simp only [hw, ↓reduceIte]
    refine sum_zmod2Sign_linear_eq_zero (Module.Dual.eval (ZMod 2) H w) fun h0 ↦ ?_
    obtain ⟨ψ, _, hψ⟩ := exists_dual_eq_one_of_not_mem (⊥ : Submodule (ZMod 2) H)
      ((Submodule.mem_bot (ZMod 2)).not.mpr hw)
    have h1 := LinearMap.congr_fun h0 ψ; simp [hψ] at h1
private lemma two_pow_eq_sq_even {n s : ℕ} (h : 2 ^ n = s ^ 2) :
    ∃ m : ℕ, n = 2 * m ∧ s = 2 ^ m := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases n with _ | _ | n'
    · exact ⟨0, rfl, by simp at h; nlinarith⟩
    · rcases s with _ | _ | s <;> [simp at h; simp at h; (simp at h; ring_nf at h; omega)]
    · have h2 : 2 ∣ s ^ 2 := ⟨2 ^ (n' + 1), by rw [← h, pow_succ']⟩
      rcases Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow h2)) with
        ⟨s', rfl⟩
      have h' : 2 ^ n' = s' ^ 2 := by
        rw [show 2 ^ (n' + 2) = 4 * 2 ^ n' by ring] at h
        rw [show (s' + s') ^ 2 = 4 * s' ^ 2 by ring] at h; omega
      obtain ⟨m', hm', hs'⟩ := ih n' (by omega) h'
      exact ⟨m' + 1, by omega, by rw [hs', pow_succ]; ring⟩

private lemma not_exists_dual_polar_eq_zero_of_isAPN {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {G : QuadraticMap (ZMod 2) V V} (hG : Function.IsAPN G) (ψ : Module.Dual (ZMod 2) V)
    (hψ_polar : ∀ u v : V, ψ (QuadraticMap.polar G u v) = 0) : ψ = 0 := by
  classical
  have : Nontrivial V := hG.1
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hψ_ne
  obtain ⟨v_out, hv_out⟩ : ∃ v_out : V, ψ v_out ≠ 0 := by
    by_contra! hall; exact hψ_ne (LinearMap.ext hall)
  have hψ_vout : ψ v_out = 1 := zmod2_eq_one_of_ne_zero hv_out
  let ℓ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ ψ (G u)
      map_add' := fun u v ↦ by
        rw [quadraticMap_add_eq G u v, map_add, map_add, hψ_polar u v, add_zero]
      map_smul' := fun c u ↦ by rcases zmod2_cases c with rfl | rfl <;> simp }
  let G' : QuadraticMap (ZMod 2) V V :=
    G + (LinearMap.toSpanSingleton (ZMod 2) V v_out).compQuadraticMap (linearToQuadraticMap ℓ)
  let H_im : Submodule (ZMod 2) V := LinearMap.ker ψ
  have hG'_mem : ∀ u : V, G' u ∈ H_im := fun u ↦ by
    change ψ (G u + ℓ u • v_out) = 0
    rw [map_add, map_smul, smul_eq_mul, hψ_vout, mul_one]; exact add_self_eq_zero (ψ (G u))
  have hfinrank_H : Module.finrank (ZMod 2) H_im + 1 = Module.finrank (ZMod 2) V := by
    have h := LinearMap.finrank_range_add_finrank_ker ψ
    have htop : LinearMap.range ψ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun c ↦ ⟨c • v_out, by simp [hψ_vout]⟩
    rw [htop, finrank_top, Module.finrank_self, add_comm] at h; exact h
  let G_H : V → H_im := fun u ↦ ⟨G' u, hG'_mem u⟩
  have hG_H_add : ∀ a x : V, G_H (a + x) = G_H a + G_H x +
      ⟨QuadraticMap.polar G a x, LinearMap.mem_ker.mpr (hψ_polar a x)⟩ := fun a x ↦ by
    ext; change G (a + x) + ℓ (a + x) • v_out =
      (G a + ℓ a • v_out) + (G x + ℓ x • v_out) + QuadraticMap.polar G a x
    rw [quadraticMap_add_eq G a x, ℓ.map_add a x, add_smul]; abel
  have hlin_nonzero : ∀ φ : Module.Dual (ZMod 2) H_im, φ ≠ 0 → ∀ a : V, a ≠ 0 →
      (φ.comp ((QuadraticMap.polarBilin G a).codRestrict H_im
        (fun x ↦ LinearMap.mem_ker.mpr (hψ_polar a x)))) ≠ 0 := by
    intro φ hφ a ha hcomp
    let B_a : V →ₗ[ZMod 2] H_im :=
      (QuadraticMap.polarBilin G a).codRestrict H_im (fun x ↦ LinearMap.mem_ker.mpr (hψ_polar a x))
    have hrange_Ba : LinearMap.range B_a = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := LinearMap.finrank_range_add_finrank_ker B_a
      rw [LinearMap.ker_codRestrict, (isAPN_iff_ker_polarBilin G).mp hG a ha,
        finrank_span_singleton ha] at h; omega
    apply hφ; ext ⟨w, hw⟩
    obtain ⟨x, hx⟩ : (⟨w, hw⟩ : H_im) ∈ LinearMap.range B_a := by rw [hrange_Ba]; trivial
    have h1 := LinearMap.congr_fun hcomp x; change φ (B_a x) = 0 at h1; rwa [hx] at h1
  have : Finite (Module.Dual (ZMod 2) H_im) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) H_im) := Fintype.ofFinite _
  let walshSum : Module.Dual (ZMod 2) H_im → ℤ := fun φ ↦ ∑ x : V, zmod2Sign (φ (G_H x))
  have hcard_V : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hcard_dual : Fintype.card (Module.Dual (ZMod 2) H_im) =
      2 ^ Module.finrank (ZMod 2) H_im := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  have hwalsh_sq : ∀ φ : Module.Dual (ZMod 2) H_im, φ ≠ 0 →
      (walshSum φ) ^ 2 = (2 : ℤ) ^ Module.finrank (ZMod 2) V := by
    intro φ hφ
    rw [sq_sum_zmod2Sign (fun x ↦ φ (G_H x))
      (fun a x ↦ φ ⟨QuadraticMap.polar G a x, LinearMap.mem_ker.mpr (hψ_polar a x)⟩)
      (fun a x ↦ by rw [hG_H_add, map_add, map_add]), Finset.sum_eq_single 0]
    · have hz0 : ∀ x : V,
          (⟨QuadraticMap.polar G 0 x, LinearMap.mem_ker.mpr (hψ_polar 0 x)⟩ : H_im) = 0 :=
        fun x ↦ Subtype.ext (QuadraticMap.polar_zero_left G x)
      have hG0 : G_H 0 = 0 := Subtype.ext (QuadraticMap.map_zero G')
      simp only [hG0, map_zero, zmod2Sign_zero, one_mul, hz0, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hcard_V, Nat.cast_pow, Nat.cast_ofNat]
    · intro a _ ha
      have hsum0 := sum_zmod2Sign_linear_eq_zero _ (hlin_nonzero φ hφ a ha)
      change ∑ x : V, zmod2Sign (φ ⟨QuadraticMap.polar G a x, _⟩) = 0 at hsum0; rw [hsum0, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : Module.Dual (ZMod 2) H_im, φ₁ ≠ 0 := by
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : H_im, w₁ ≠ 0 := by
      by_contra! hall
      have hbot : H_im = ⊥ := (Submodule.eq_bot_iff H_im).mpr fun x hx ↦
        congrArg Subtype.val (hall ⟨x, hx⟩)
      rw [hbot, finrank_bot] at hfinrank_H; omega
    obtain ⟨φ₁, _, hφ₁_w₁⟩ := exists_dual_eq_one_of_not_mem (⊥ : Submodule (ZMod 2) H_im)
      (by simp only [Submodule.mem_bot]; exact hw₁)
    exact ⟨φ₁, fun h0 ↦ by simp [h0] at hφ₁_w₁⟩
  have hsq_nat : 2 ^ Module.finrank (ZMod 2) V = (walshSum φ₁).natAbs ^ 2 := by
    have h1 := hwalsh_sq φ₁ hφ₁; zify; rw [sq_abs]; exact h1.symm
  obtain ⟨m, hm_eq, _⟩ := two_pow_eq_sq_even hsq_nat
  have hm_ge : 3 ≤ m := by omega
  have hfinrank_H_eq : Module.finrank (ZMod 2) H_im = 2 * m - 1 := by omega
  let N₀ : ℕ := Finset.card (Finset.univ.filter fun x : V ↦ G_H x = 0)
  have hsum_all : ∑ φ : Module.Dual (ZMod 2) H_im, walshSum φ =
      (2 : ℤ) ^ (2 * m - 1) * (N₀ : ℤ) := by
    calc
      ∑ φ : Module.Dual (ZMod 2) H_im, walshSum φ
          = ∑ x : V, ∑ φ : Module.Dual (ZMod 2) H_im, zmod2Sign (φ (G_H x)) := Finset.sum_comm
      _ = ∑ x : V, if G_H x = 0 then (Fintype.card (Module.Dual (ZMod 2) H_im) : ℤ) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ sum_zmod2Sign_dual_eval (G_H x)
      _ = (Fintype.card (Module.Dual (ZMod 2) H_im) : ℤ) * (N₀ : ℤ) := by
            rw [← Finset.sum_boole, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = (2 : ℤ) ^ (2 * m - 1) * (N₀ : ℤ) := by rw [hcard_dual, hfinrank_H_eq]; push_cast; rfl
  let ε : Module.Dual (ZMod 2) H_im → ℤ := fun φ ↦ if walshSum φ = (2 : ℤ) ^ m then 1 else -1
  have hwalsh_factor : ∀ φ ∈ Finset.univ.erase (0 : Module.Dual (ZMod 2) H_im),
      walshSum φ = (2 : ℤ) ^ m * ε φ := by
    intro φ hφ
    have hsqφ := hwalsh_sq φ (Finset.mem_erase.mp hφ).1; rw [hm_eq] at hsqφ
    have hpm : walshSum φ = (2 : ℤ) ^ m ∨ walshSum φ = -((2 : ℤ) ^ m) := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [hsqφ, ← pow_mul, mul_comm 2 m]
    dsimp only [ε]; split_ifs with hc
    · rw [hc, mul_one]
    · rw [hpm.resolve_left hc]; ring
  have heq_mul : (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 1) * (N₀ : ℤ) - (2 : ℤ) ^ m) =
      (2 : ℤ) ^ m * ∑ φ ∈ Finset.univ.erase 0, ε φ := by
    have h1 : (2 : ℤ) ^ m * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ (2 * m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℤ) ^ m * (2 : ℤ) ^ m = (2 : ℤ) ^ (2 * m) := by rw [← pow_add]; congr 1; omega
    calc
      (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 1) * (N₀ : ℤ) - (2 : ℤ) ^ m)
          = (2 : ℤ) ^ (2 * m - 1) * (N₀ : ℤ) - (2 : ℤ) ^ (2 * m) := by
              rw [mul_sub, ← mul_assoc, h1, h2]
      _ = ∑ φ ∈ Finset.univ.erase 0, walshSum φ := by
            have hsplit := (Finset.add_sum_erase Finset.univ walshSum (Finset.mem_univ 0)).symm
            have hw0 : walshSum 0 = (2 : ℤ) ^ (2 * m) := by
              simp [walshSum, zmod2Sign_zero, hcard_V, hm_eq]
            rw [← hsum_all, hsplit, hw0]; ring
      _ = (2 : ℤ) ^ m * ∑ φ ∈ Finset.univ.erase 0, ε φ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl hwalsh_factor
  have heq_div : (2 : ℤ) ^ (m - 1) * (N₀ : ℤ) - (2 : ℤ) ^ m = ∑ φ ∈ Finset.univ.erase 0, ε φ :=
    mul_left_cancel₀ (by positivity) heq_mul
  have hlhs_even : ((2 : ℤ) ^ (m - 1) * (N₀ : ℤ) - (2 : ℤ) ^ m) % 2 = 0 := by
    obtain ⟨r₁, hr₁⟩ : ∃ r : ℕ, m - 1 = r + 1 := ⟨m - 2, by omega⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hr₁, hr₂, pow_succ', pow_succ', mul_assoc]; omega
  have hrhs_odd : (∑ φ ∈ Finset.univ.erase 0, ε φ) % 2 = 1 := by
    rw [Finset.sum_int_mod]
    have hsum1 : ∑ φ ∈ Finset.univ.erase (0 : Module.Dual (ZMod 2) H_im), ε φ % 2 =
        ∑ _φ ∈ Finset.univ.erase (0 : Module.Dual (ZMod 2) H_im), (1 : ℤ) :=
      Finset.sum_congr rfl fun φ _ ↦ by dsimp [ε]; split_ifs <;> norm_num
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard_dual, hfinrank_H_eq]
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * m - 1 = r + 1 := ⟨2 * m - 2, by omega⟩
    rw [hr, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ']
    omega
  omega

private lemma linearMap_eq_zero_of_comp_polar_eq_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {G : QuadraticMap (ZMod 2) V V} (hG : Function.IsAPN G)
    (L : V →ₗ[ZMod 2] V) (hL : ∀ u v : V, L (QuadraticMap.polar G u v) = 0) : L = 0 := by
  by_contra hL_ne
  obtain ⟨w, hw⟩ : ∃ w : V, L w ≠ 0 := by by_contra! hall; exact hL_ne (LinearMap.ext hall)
  obtain ⟨ψ, _, hψ_w⟩ := exists_dual_eq_one_of_not_mem (⊥ : Submodule (ZMod 2) V)
    ((Submodule.mem_bot (ZMod 2)).not.mpr hw)
  have hcomp_zero :=
    not_exists_dual_polar_eq_zero_of_isAPN hn hG (ψ.comp L) (fun u v ↦ by simp [hL u v])
  have h1 := LinearMap.congr_fun hcomp_zero w; simp [hψ_w] at h1
end HyperplaneObstruction
/-! ### Polarization Identities and Vanishing of the Nonlinear Component -/
section PolarVanishing
private def blockL₁ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) : V →ₗ[ZMod 2] V :=
  (LinearMap.fst (ZMod 2) V V).comp (ℒ.linear.toLinearMap.comp (LinearMap.inl (ZMod 2) V V))
private def blockL₂ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) : V →ₗ[ZMod 2] V :=
  (LinearMap.fst (ZMod 2) V V).comp (ℒ.linear.toLinearMap.comp (LinearMap.inr (ZMod 2) V V))
private def blockL₃ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) : V →ₗ[ZMod 2] V :=
  (LinearMap.snd (ZMod 2) V V).comp (ℒ.linear.toLinearMap.comp (LinearMap.inl (ZMod 2) V V))
private def blockL₄ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) : V →ₗ[ZMod 2] V :=
  (LinearMap.snd (ZMod 2) V V).comp (ℒ.linear.toLinearMap.comp (LinearMap.inr (ZMod 2) V V))
private lemma blockL_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) (x y : V) :
    ℒ (x, y) = (blockL₁ ℒ x + blockL₂ ℒ y + (ℒ (0, 0)).1,
      blockL₃ ℒ x + blockL₄ ℒ y + (ℒ (0, 0)).2) := by
  have hmap : ℒ (x, y) = ℒ.linear (x, y) + ℒ (0, 0) := by
    simpa [vadd_eq_add] using ℒ.map_vadd (0, 0) (x, y)
  have hxy : (x, y) = LinearMap.inl (ZMod 2) V V x + LinearMap.inr (ZMod 2) V V y := by ext <;> simp
  rw [hmap, hxy, map_add]; ext <;> simp [blockL₁, blockL₂, blockL₃, blockL₄]
private lemma blockL_inj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V)) (u v : V)
    (h1 : blockL₁ ℒ u + blockL₂ ℒ v = 0) (h2 : blockL₃ ℒ u + blockL₄ ℒ v = 0) :
    u = 0 ∧ v = 0 := by
  have hlin : ℒ.linear (u, v) = 0 := by
    have huv : (u, v) = LinearMap.inl (ZMod 2) V V u + LinearMap.inr (ZMod 2) V V v := by
      ext <;> simp
    rw [huv, map_add]; dsimp [blockL₁, blockL₂, blockL₃, blockL₄] at h1 h2; ext <;> simp [h1, h2]
  exact (Prod.mk.injEq ..).mp (ℒ.linear.map_eq_zero_iff.mp hlin)
private lemma linearMap_compQuadraticMap_polar {V W U : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Module (ZMod 2) U] (L : W →ₗ[ZMod 2] U)
    (Q : QuadraticMap (ZMod 2) V W) (a x : V) :
    QuadraticMap.polar (L.compQuadraticMap Q) a x = L (QuadraticMap.polar Q a x) := by
  simp only [quadraticMap_polar_eq_add, LinearMap.compQuadraticMap_apply, map_add]
private lemma finrank_le_one_of_inj_pair {V W : Type*} [Finite V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (f : W → V) (u v : V) (hf : Function.Injective f)
    (hmem : ∀ w : W, f w = u ∨ f w = v) : Module.finrank (ZMod 2) W ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W ≤ 2 := by
    have hinj : Function.Injective (fun w : W ↦ (⟨f w, by
        rcases hmem w with h0 | h1
        · exact Finset.mem_insert.mpr (Or.inl h0)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))⟩ :
        ({u, v} : Finset V))) := fun _ _ heq ↦ hf (congrArg Subtype.val heq)
    exact (Fintype.card_le_of_injective _ hinj).trans
      (by rw [Fintype.card_coe]; exact Finset.card_insert_le u {v})
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcard
  by_contra hgt
  have hpow : 2 ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) W := Nat.pow_le_pow_right (by decide) (by omega)
  omega
private lemma ccz_graph_bij {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {F G : QuadraticMap (ZMod 2) V V} (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V))
    (hℒ : ℒ '' Set.range (fun x : V ↦ (x, F x)) = Set.range (fun y : V ↦ (y, G y))) :
    let Φ : V → V := fun z ↦ blockL₁ ℒ z + (blockL₂ ℒ).compQuadraticMap F z + (ℒ (0, 0)).1
    Function.Bijective Φ ∧
      ∀ x : V, G (Φ x) = blockL₃ ℒ x + blockL₄ ℒ (F x) + (ℒ (0, 0)).2 := by
  intro Φ
  have hgraph : ∀ x : V, G (Φ x) = blockL₃ ℒ x + blockL₄ ℒ (F x) + (ℒ (0, 0)).2 := by
    intro x
    have hmem : ℒ (x, F x) ∈ Set.range (fun y : V ↦ (y, G y)) := by
      rw [← hℒ]; exact ⟨(x, F x), ⟨x, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy⟩; rw [blockL_apply, Prod.mk.injEq] at hy
    simp only [Φ, LinearMap.compQuadraticMap_apply]; rw [← hy.1, hy.2]
  refine ⟨⟨fun x₁ x₂ heq ↦ ?_, fun y ↦ ?_⟩, hgraph⟩
  · have hG_eq : G (Φ x₁) = G (Φ x₂) := congrArg G heq
    rw [hgraph x₁, hgraph x₂] at hG_eq
    have hℒ_eq : ℒ (x₁, F x₁) = ℒ (x₂, F x₂) := by
      rw [blockL_apply ℒ x₁ (F x₁), blockL_apply ℒ x₂ (F x₂)]; exact Prod.ext heq hG_eq
    exact (Prod.mk.injEq ..).mp (ℒ.injective hℒ_eq) |>.1
  · have hmem : (y, G y) ∈ ℒ '' Set.range (fun x : V ↦ (x, F x)) := by rw [hℒ]; exact ⟨y, rfl⟩
    rcases hmem with ⟨_, ⟨x, rfl⟩, hx⟩; rw [blockL_apply, Prod.mk.injEq] at hx; exact ⟨x, hx.1⟩
private lemma ccz_graph_props {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {F G : QuadraticMap (ZMod 2) V V} (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V))
    (hℒ : ℒ '' Set.range (fun x : V ↦ (x, F x)) = Set.range (fun y : V ↦ (y, G y))) :
    let H : QuadraticMap (ZMod 2) V V := (blockL₂ ℒ).compQuadraticMap F
    let PhiTilde : V → V := fun z ↦ blockL₁ ℒ z + H z
    let GTilde : QuadraticMap (ZMod 2) V V := shiftQuadraticMap G (ℒ (0, 0)).1
    Function.Bijective PhiTilde ∧
      (∀ z : V, (GTilde ∘ PhiTilde) z =
        blockL₃ ℒ z + blockL₄ ℒ (F z) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) ∧
      (∀ a x : V, QuadraticMap.polar (GTilde ∘ PhiTilde) a x =
        blockL₄ ℒ (QuadraticMap.polar F a x)) := by
  intro H PhiTilde GTilde
  obtain ⟨hΦ_bij, hgraph⟩ := ccz_graph_bij ℒ hℒ
  have hGTildePhiTilde : ∀ z : V, (GTilde ∘ PhiTilde) z =
      blockL₃ ℒ z + blockL₄ ℒ (F z) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1) := fun z ↦ by
    simp only [Function.comp_apply, GTilde, shiftQuadraticMap_apply]; rw [hgraph z, add_assoc]
  refine ⟨⟨fun x₁ x₂ h ↦ hΦ_bij.1 (congrArg (· + (ℒ (0, 0)).1) h),
    fun y ↦ by obtain ⟨x, hx⟩ := hΦ_bij.2 (y + (ℒ (0, 0)).1); exact ⟨x, add_right_cancel hx⟩⟩,
    hGTildePhiTilde, fun a x ↦ ?_⟩
  have h0_eq : (blockL₄ ℒ (F (a + x)) + blockL₄ ℒ (F a) + blockL₄ ℒ (F x)) +
      ((blockL₃ ℒ (a + x) + blockL₃ ℒ a + blockL₃ ℒ x) +
        ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1 + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1))) =
      blockL₄ ℒ (QuadraticMap.polar F a x) := by
    simp only [add_self_eq_zero, map_add (blockL₃ ℒ), add_zero]
    rw [← map_add (blockL₄ ℒ), ← map_add (blockL₄ ℒ), quadraticMap_polar_eq_add]
    rw [show (blockL₃ ℒ a + blockL₃ ℒ x) + blockL₃ ℒ a + blockL₃ ℒ x =
      (blockL₃ ℒ a + blockL₃ ℒ a) + (blockL₃ ℒ x + blockL₃ ℒ x) by abel,
      add_self_eq_zero, add_self_eq_zero, zero_add, add_zero]
  have h1_eq : (blockL₃ ℒ (a + x) + blockL₄ ℒ (F (a + x)) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) -
      (blockL₃ ℒ a + blockL₄ ℒ (F a) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) -
      (blockL₃ ℒ x + blockL₄ ℒ (F x) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) =
      (blockL₃ ℒ (a + x) + blockL₄ ℒ (F (a + x)) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) +
        (blockL₃ ℒ a + blockL₄ ℒ (F a) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) +
        (blockL₃ ℒ x + blockL₄ ℒ (F x) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) := by
    rw [sub_eq_add, sub_eq_add]
  have h2_eq : (blockL₃ ℒ (a + x) + blockL₄ ℒ (F (a + x)) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) +
      (blockL₃ ℒ a + blockL₄ ℒ (F a) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) +
      (blockL₃ ℒ x + blockL₄ ℒ (F x) + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1)) =
      (blockL₄ ℒ (F (a + x)) + blockL₄ ℒ (F a) + blockL₄ ℒ (F x)) +
        ((blockL₃ ℒ (a + x) + blockL₃ ℒ a + blockL₃ ℒ x) +
          ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1 + ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1))) +
        ((ℒ (0, 0)).2 + G (ℒ (0, 0)).1) := by abel
  have hGT_a := hGTildePhiTilde a; have hGT_x := hGTildePhiTilde x
  have hGT_ax := hGTildePhiTilde (a + x)
  change (GTilde ∘ PhiTilde) (a + x) - (GTilde ∘ PhiTilde) a - (GTilde ∘ PhiTilde) x = _
  rw [hGT_ax, hGT_a, hGT_x, h1_eq, h2_eq, h0_eq]
  have h0_val : (GTilde ∘ PhiTilde) 0 = 0 := by
    simp only [Function.comp_apply, PhiTilde, map_zero, add_zero]
  rw [hGTildePhiTilde 0] at h0_val
  simp only [map_zero, zero_add] at h0_val
  rw [h0_val, add_zero]
private lemma polar_comp_phi_formula {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (GTilde H : QuadraticMap (ZMod 2) V V) (L₁ : V →ₗ[ZMod 2] V) (a x : V) :
    let PhiTilde : V → V := fun z ↦ L₁ z + H z
    QuadraticMap.polar (GTilde ∘ PhiTilde) a x =
      GTilde (QuadraticMap.polar H a x) + QuadraticMap.polar GTilde (PhiTilde a) (PhiTilde x) +
        QuadraticMap.polar GTilde (PhiTilde a) (QuadraticMap.polar H a x) +
        QuadraticMap.polar GTilde (PhiTilde x) (QuadraticMap.polar H a x) := by
  intro PhiTilde
  have hPhi_add : PhiTilde (a + x) = PhiTilde a + PhiTilde x + QuadraticMap.polar H a x := by
    simp only [PhiTilde, map_add, quadraticMap_add_eq H a x]; abel
  rw [QuadraticMap.polar, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    sub_eq_add, sub_eq_add, hPhi_add, quadraticMap_add3_eq]
  abel_nf; simp only [two_zsmul_eq_zero, zero_add]

private lemma defect_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (G GTilde H : QuadraticMap (ZMod 2) V V) (L₁ : V →ₗ[ZMod 2] V)
    (hGTilde_polar : ∀ u v : V, QuadraticMap.polar GTilde u v = QuadraticMap.polar G u v)
    (hquad : ∀ a b x : V,
      QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) (a + b) x =
        QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) a x +
          QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) b x)
    (a b x : V) :
    let PhiTilde : V → V := fun z ↦ L₁ z + H z
    QuadraticMap.polar G (QuadraticMap.polar H a x) (QuadraticMap.polar H b x) +
      QuadraticMap.polar G (QuadraticMap.polar H a b) (PhiTilde x) +
      QuadraticMap.polar G (PhiTilde a) (QuadraticMap.polar H b x) +
      QuadraticMap.polar G (PhiTilde b) (QuadraticMap.polar H a x) +
      QuadraticMap.polar G (QuadraticMap.polar H a b) (QuadraticMap.polar H a x) +
      QuadraticMap.polar G (QuadraticMap.polar H a b) (QuadraticMap.polar H b x) = 0 := by
  intro PhiTilde
  have h0 : QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) (a + b) x +
      QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) a x +
      QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) b x = 0 := by
    rw [hquad a b x]; abel_nf; simp only [two_zsmul_eq_zero, add_zero]
  have hPhi_ab : L₁ (a + b) + H (a + b) =
      (L₁ a + H a) + (L₁ b + H b) + QuadraticMap.polar H a b := by
    rw [map_add, quadraticMap_add_eq H a b]; abel
  rw [polar_comp_phi_formula GTilde H L₁, polar_comp_phi_formula GTilde H L₁,
    polar_comp_phi_formula GTilde H L₁] at h0
  dsimp only at h0
  rw [hPhi_ab, QuadraticMap.polar_add_left H,
    quadraticMap_add_eq GTilde (QuadraticMap.polar H a x) (QuadraticMap.polar H b x)] at h0
  simp only [hGTilde_polar, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right] at h0
  dsimp only [PhiTilde]
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right]
  rw [← h0]; abel_nf; simp only [two_zsmul_eq_zero, add_zero]

private lemma four_alt_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (G GTilde H : QuadraticMap (ZMod 2) V V) (L₁ : V →ₗ[ZMod 2] V)
    (hGTilde_polar : ∀ u v : V, QuadraticMap.polar GTilde u v = QuadraticMap.polar G u v)
    (hquad : ∀ a b x : V,
      QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) (a + b) x =
        QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) a x +
          QuadraticMap.polar (GTilde ∘ fun z ↦ L₁ z + H z) b x)
    (a b x y : V) :
    QuadraticMap.polar G (QuadraticMap.polar H a b) (QuadraticMap.polar H x y) +
      QuadraticMap.polar G (QuadraticMap.polar H a x) (QuadraticMap.polar H b y) +
      QuadraticMap.polar G (QuadraticMap.polar H a y) (QuadraticMap.polar H b x) = 0 := by
  have hxy := defect_eq_zero G GTilde H L₁ hGTilde_polar hquad a b (x + y)
  have hx := defect_eq_zero G GTilde H L₁ hGTilde_polar hquad a b x
  have hy := defect_eq_zero G GTilde H L₁ hGTilde_polar hquad a b y
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hxy hx) hy
  dsimp only at hsum
  have hPhi_xy : L₁ (x + y) + H (x + y) =
      (L₁ x + H x) + (L₁ y + H y) + QuadraticMap.polar H x y := by
    rw [map_add, quadraticMap_add_eq H x y]; abel
  rw [QuadraticMap.polar_add_right H a, QuadraticMap.polar_add_right H b, hPhi_xy] at hsum
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, add_zero] at hsum
  rw [← hsum]; abel_nf; simp only [two_zsmul_eq_zero, add_zero]

private lemma ker_polarH_dim_bounds {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {F : QuadraticMap (ZMod 2) V V} (hF : Function.IsAPN F) (L₂ : V →ₗ[ZMod 2] V)
    {z : V} (hz : z ≠ 0) :
    let H : QuadraticMap (ZMod 2) V V := L₂.compQuadraticMap F
    let S : V →ₗ[ZMod 2] V := QuadraticMap.polarBilin H z
    Module.finrank (ZMod 2) (LinearMap.ker L₂) ≤ Module.finrank (ZMod 2) (LinearMap.ker S) ∧
      Module.finrank (ZMod 2) (LinearMap.ker S) ≤
        Module.finrank (ZMod 2) (LinearMap.ker L₂) + 1 := by
  intro H S
  have : Nontrivial V := hF.1
  have hS_eq : S = L₂.comp (QuadraticMap.polarBilin F z) := by
    ext x; simp [S, H, linearMap_compQuadraticMap_polar]
  have hlower : Module.finrank (ZMod 2) (LinearMap.ker L₂) ≤
      Module.finrank (ZMod 2) (LinearMap.ker S) := by
    have hfin_range_le : Module.finrank (ZMod 2) (LinearMap.range S) ≤
        Module.finrank (ZMod 2) (LinearMap.range L₂) := by
      rw [hS_eq]; exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have h1 := LinearMap.finrank_range_add_finrank_ker S
    have h2 := LinearMap.finrank_range_add_finrank_ker L₂; omega
  let T : LinearMap.ker S →ₗ[ZMod 2] LinearMap.ker L₂ :=
    ((QuadraticMap.polarBilin F z).comp (LinearMap.ker S).subtype).codRestrict
      (LinearMap.ker L₂) (fun x ↦ by
        have hx : S x.1 = 0 := x.2
        simp only [S, H, QuadraticMap.polarBilin_apply_apply,
          linearMap_compQuadraticMap_polar] at hx; exact hx)
  have hker_T_le : Module.finrank (ZMod 2) (LinearMap.ker T) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (QuadraticMap.polarBilin F z)) := by
    rw [show LinearMap.ker T = LinearMap.ker ((QuadraticMap.polarBilin F z).comp
        (LinearMap.ker S).subtype) from LinearMap.ker_codRestrict _ _ _]
    exact (finrank_ker_comp_subtype_le _ _).trans (Submodule.finrank_mono inf_le_right)
  have hker_Fz : Module.finrank (ZMod 2) (LinearMap.ker (QuadraticMap.polarBilin F z)) = 1 := by
    rw [(isAPN_iff_ker_polarBilin F).mp hF z hz, finrank_span_singleton hz]
  have hT_rk := LinearMap.finrank_range_add_finrank_ker T
  have hT_range_le : Module.finrank (ZMod 2) (LinearMap.range T) ≤
      Module.finrank (ZMod 2) (LinearMap.ker L₂) := Submodule.finrank_le _
  exact ⟨hlower, by omega⟩

private lemma polarH_ker_span_of_polar_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {F G : QuadraticMap (ZMod 2) V V} (hF : Function.IsAPN F) (hG : Function.IsAPN G)
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V))
    (hℒ : ℒ '' Set.range (fun x : V ↦ (x, F x)) = Set.range (fun y : V ↦ (y, G y)))
    {a₀ x₀ : V} (hne : QuadraticMap.polar ((blockL₂ ℒ).compQuadraticMap F) a₀ x₀ ≠ 0) :
    ∀ z : V, z ≠ 0 →
      LinearMap.ker (QuadraticMap.polarBilin ((blockL₂ ℒ).compQuadraticMap F) z) =
        Submodule.span (ZMod 2) {z} := by
  classical
  have : Nontrivial V := hF.1
  let _ : Fintype V := Fintype.ofFinite V
  let L₁ := blockL₁ ℒ; let L₂ := blockL₂ ℒ; let L₄ := blockL₄ ℒ
  let H : QuadraticMap (ZMod 2) V V := L₂.compQuadraticMap F
  let PhiTilde : V → V := fun z ↦ L₁ z + H z
  let GTilde : QuadraticMap (ZMod 2) V V := shiftQuadraticMap G (ℒ (0, 0)).1
  obtain ⟨hPhiTilde_bij, _, hL₄_polar⟩ := ccz_graph_props ℒ hℒ
  have hGTilde_polar : ∀ u v : V, QuadraticMap.polar GTilde u v = QuadraticMap.polar G u v :=
    shiftQuadraticMap_polar G (ℒ (0, 0)).1
  let S_map : V → V →ₗ[ZMod 2] V := fun z ↦ QuadraticMap.polarBilin H z
  let n : ℕ := Module.finrank (ZMod 2) V
  let k : ℕ := Module.finrank (ZMod 2) (LinearMap.ker L₂)
  have hquad : ∀ u v w : V, QuadraticMap.polar (GTilde ∘ PhiTilde) (u + v) w =
      QuadraticMap.polar (GTilde ∘ PhiTilde) u w +
        QuadraticMap.polar (GTilde ∘ PhiTilde) v w := fun u v w ↦ by
    rw [hL₄_polar (u + v) w, hL₄_polar u w, hL₄_polar v w, QuadraticMap.polar_add_left, map_add]
  have hpolarG_zero_iff : ∀ u w : V, u ≠ 0 →
      (QuadraticMap.polar G u w = 0 ↔ w = 0 ∨ w = u) := fun u w hu ↦
    ⟨((isAPN_iff_polar_eq_zero G).mp hG) u w hu, by
      rintro (rfl | rfl)
      · exact QuadraticMap.polar_zero_right G u
      · exact quadraticMap_polar_self_zero G _⟩
  have hker_inter_le_one : ∀ p q : V, QuadraticMap.polar H p q ≠ 0 →
      Module.finrank (ZMod 2)
        (LinearMap.ker (S_map p) ⊓ LinearMap.ker (S_map q) : Submodule (ZMod 2) V) ≤ 1 := by
    intro p q hpq
    let K_pq : Submodule (ZMod 2) V := LinearMap.ker (S_map p) ⊓ LinearMap.ker (S_map q)
    refine finrank_le_one_of_inj_pair (fun z : K_pq ↦ PhiTilde z.1) 0 (QuadraticMap.polar H p q)
      (fun z₁ z₂ heq ↦ Subtype.ext (hPhiTilde_bij.1 heq)) (fun z ↦ ?_)
    rcases Submodule.mem_inf.mp z.2 with ⟨hzp, hzq⟩
    rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] at hzp hzq
    have hdef := defect_eq_zero G GTilde H L₁ hGTilde_polar hquad p q z.1
    rw [hzp, hzq] at hdef
    simp only [QuadraticMap.polar_zero_right, zero_add, add_zero] at hdef
    exact (hpolarG_zero_iff (QuadraticMap.polar H p q) (PhiTilde z.1) hpq).mp hdef
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hne (by rw [h0, QuadraticMap.polar_zero_left])
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hne (by rw [h0, QuadraticMap.polar_zero_right])
  have h2k_le : 2 * k ≤ n + 1 := by
    have hk_bounds_a := ker_polarH_dim_bounds hF L₂ ha₀_ne
    have hk_bounds_x := ker_polarH_dim_bounds hF L₂ hx₀_ne
    have hinter_ax := hker_inter_le_one a₀ x₀ hne
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (S_map a₀))
      (LinearMap.ker (S_map x₀))
    have hle_n : Module.finrank (ZMod 2)
        (LinearMap.ker (S_map a₀) ⊔ LinearMap.ker (S_map x₀) : Submodule (ZMod 2) V) ≤ n :=
      Submodule.finrank_le _
    dsimp only [S_map, H] at *; omega
  have hrange_ge_two : ∀ z : V, z ≠ 0 →
      2 ≤ Module.finrank (ZMod 2) (LinearMap.range (S_map z)) := fun z hz ↦ by
    have hbz := ker_polarH_dim_bounds hF L₂ hz
    have hrk := LinearMap.finrank_range_add_finrank_ker (S_map z)
    dsimp only [S_map, H] at *; omega
  have hpolarH_ker_zero : ∀ z : V, z ≠ 0 →
      ∀ p ∈ LinearMap.ker (S_map z), ∀ q ∈ LinearMap.ker (S_map z),
        QuadraticMap.polar H p q = 0 := by
    intro z hz p hp q hq
    rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] at hp hq
    have hrange_z := hrange_ge_two z hz
    obtain ⟨w, hw⟩ : ∃ w : V, QuadraticMap.polar H z w ≠ 0 := by
      by_contra! hall
      have hbot : LinearMap.range (S_map z) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr (by rintro _ ⟨w, rfl⟩; exact hall w)
      rw [hbot, finrank_bot] at hrange_z; omega
    have h4 := four_alt_eq_zero G GTilde H L₁ hGTilde_polar hquad z w p q
    rw [hp, hq, QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_left,
      add_zero, add_zero] at h4
    rcases (hpolarG_zero_iff (QuadraticMap.polar H z w) (QuadraticMap.polar H p q) hw).mp h4 with
      h0 | hu
    · exact h0
    · exfalso
      have hle1 : Module.finrank (ZMod 2) (LinearMap.range (S_map z)) ≤ 1 := by
        refine finrank_le_one_of_inj_pair (fun r : LinearMap.range (S_map z) ↦ r.1)
          0 (QuadraticMap.polar H z w) Subtype.val_injective fun ⟨_, y, hy⟩ ↦ ?_
        have h4' := four_alt_eq_zero G GTilde H L₁ hGTilde_polar hquad p q z y
        rw [QuadraticMap.polar_comm H p z, QuadraticMap.polar_comm H q z, hp, hq, hu] at h4'
        simp only [QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right, add_zero] at h4'
        change QuadraticMap.polar H z y = _ at hy
        simpa [← hy] using
          (hpolarG_zero_iff (QuadraticMap.polar H z w) (QuadraticMap.polar H z y) hw).mp h4'
      omega
  have hcontra_pair : ∀ z₀ x₀ b₀ y₀ : V,
      QuadraticMap.polar H z₀ b₀ ≠ 0 → QuadraticMap.polar H z₀ x₀ = 0 →
      QuadraticMap.polar H z₀ y₀ = QuadraticMap.polar H b₀ x₀ → QuadraticMap.polar H b₀ x₀ ≠ 0 →
      (∀ q : V, QuadraticMap.polar H x₀ q = 0 → QuadraticMap.polar H z₀ q = 0) →
      (∀ q : V, QuadraticMap.polar H (x₀ + z₀) q = 0 → QuadraticMap.polar H z₀ q = 0) →
      False := by
    intro z₀ x₀ b₀ y₀ hzb hzx hzy hbx hMx hMxz
    have h4 := four_alt_eq_zero G GTilde H L₁ hGTilde_polar hquad z₀ b₀ x₀ y₀
    rw [hzx, QuadraticMap.polar_zero_left, add_zero, hzy,
      quadraticMap_polar_self_zero G (QuadraticMap.polar H b₀ x₀), add_zero] at h4
    rcases (hpolarG_zero_iff (QuadraticMap.polar H z₀ b₀) (QuadraticMap.polar H x₀ y₀)
      hzb).mp h4 with h0 | heq
    · exact hbx (hzy ▸ hMx y₀ h0)
    · have hby0 : QuadraticMap.polar H (x₀ + z₀) (b₀ + y₀) = 0 := by
        rw [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
          QuadraticMap.polar_comm H x₀ b₀, heq, hzy]; abel_nf
        simp only [two_zsmul_eq_zero, add_zero]
      have hz_by := hMxz (b₀ + y₀) hby0
      rw [QuadraticMap.polar_add_right, hzy] at hz_by
      exact hzb (hMxz b₀ (by
        rw [QuadraticMap.polar_add_left, QuadraticMap.polar_comm H x₀ b₀, add_comm]; exact hz_by))
  have hno_ge3 : ∀ z : V, z ≠ 0 → Module.finrank (ZMod 2) (LinearMap.ker (S_map z)) ≤ 2 := by
    by_contra hex3; push Not at hex3
    let nzSet : Finset V := Finset.univ.erase 0
    have hnz_ne : nzSet.Nonempty := ⟨a₀, Finset.mem_erase.mpr ⟨ha₀_ne, Finset.mem_univ a₀⟩⟩
    obtain ⟨z_max, hz_max_mem, hz_max_ge⟩ := Finset.exists_max_image nzSet
      (fun z ↦ Module.finrank (ZMod 2) (LinearMap.ker (S_map z))) hnz_ne
    have hz_max_ne : z_max ≠ 0 := (Finset.mem_erase.mp hz_max_mem).1
    let M : Submodule (ZMod 2) V := LinearMap.ker (S_map z_max)
    have hM_ge3 : 3 ≤ Module.finrank (ZMod 2) M := by
      rcases hex3 with ⟨z₀, hz₀, hz₀_gt⟩
      have hle := hz_max_ge z₀ (Finset.mem_erase.mpr ⟨hz₀, Finset.mem_univ z₀⟩)
      dsimp only [M] at *; omega
    have hM_le_n2 : Module.finrank (ZMod 2) M ≤ n - 2 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (S_map z_max)
      have hrg := hrange_ge_two z_max hz_max_ne; dsimp only [M] at *; omega
    have hM_eq : ∀ p ∈ M, p ≠ 0 → LinearMap.ker (S_map p) = M := fun p hp hp_ne ↦ by
      have hle : M ≤ LinearMap.ker (S_map p) :=
        fun q hq ↦ hpolarH_ker_zero z_max hz_max_ne p hp q hq
      have hfin_eq := le_antisymm (Submodule.finrank_mono hle)
        (hz_max_ge p (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p⟩))
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm
    have hmem_M : ∀ p ∈ M, p ≠ 0 → ∀ q : V, QuadraticMap.polar H p q = 0 → q ∈ M :=
      fun p hp hp_ne q hq ↦ by
        have hm : q ∈ LinearMap.ker (S_map p) := hq; rw [hM_eq p hp hp_ne] at hm; exact hm
    obtain ⟨b, hb_not_M⟩ : ∃ b : V, b ∉ M := by
      by_contra! hall; have htop : M = ⊤ := Submodule.eq_top_iff'.mpr hall
      rw [htop, finrank_top] at hM_le_n2; omega
    have hub_ne : QuadraticMap.polar H z_max b ≠ 0 := fun h0 ↦ hb_not_M h0
    let sb_M : M →ₗ[ZMod 2] V := (S_map b).comp M.subtype
    have hker_sbM : Module.finrank (ZMod 2) (LinearMap.ker sb_M) ≤ 1 :=
      (finrank_ker_comp_subtype_le M (S_map b)).trans (hker_inter_le_one z_max b hub_ne)
    let N : Submodule (ZMod 2) M := (LinearMap.range (S_map z_max)).comap sb_M
    let sb_N : N →ₗ[ZMod 2]
        (LinearMap.range sb_M ⊓ LinearMap.range (S_map z_max) : Submodule (ZMod 2) V) :=
      { toFun := fun x ↦ ⟨sb_M x.1, Submodule.mem_inf.mpr ⟨⟨x.1, rfl⟩, x.2⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add sb_M x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul sb_M c x.1) }
    have hrange_sbN : LinearMap.range sb_N = ⊤ := Submodule.eq_top_iff'.mpr fun ⟨_, hy⟩ ↦ by
      rcases Submodule.mem_inf.mp hy with ⟨⟨x, rfl⟩, hyz⟩; exact ⟨⟨x, hyz⟩, rfl⟩
    have hker_sbN_eq : Module.finrank (ZMod 2) (LinearMap.ker sb_N) =
        Module.finrank (ZMod 2) (LinearMap.ker sb_M) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
            simp only [LinearMap.mem_ker, sb_N, LinearMap.coe_mk, AddHom.coe_mk,
              Subtype.ext_iff] at hx; exact hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, by
            change sb_M x ∈ LinearMap.range (S_map z_max)
            rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _⟩, Subtype.ext hx⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hN_ge2 : 2 ≤ Module.finrank (ZMod 2) N := by
      have hrk_N := LinearMap.finrank_range_add_finrank_ker sb_N
      have hsup : Module.finrank (ZMod 2) (LinearMap.range sb_N) +
          Module.finrank (ZMod 2)
            ((LinearMap.range sb_M ⊔ LinearMap.range (S_map z_max) : Submodule (ZMod 2) V)) =
            Module.finrank (ZMod 2) (LinearMap.range sb_M) +
              Module.finrank (ZMod 2) (LinearMap.range (S_map z_max)) := by
        rw [hrange_sbN, finrank_top, add_comm]
        exact Submodule.finrank_sup_add_finrank_inf_eq _ _
      have hsup_le : LinearMap.range sb_M ⊔ LinearMap.range (S_map z_max) ≤ LinearMap.range L₂ :=
        sup_le
          (by rintro _ ⟨⟨p, _⟩, rfl⟩; exact ⟨QuadraticMap.polar F b p, by
            simp [sb_M, S_map, H, linearMap_compQuadraticMap_polar]⟩)
          (by rintro _ ⟨y, rfl⟩; exact ⟨QuadraticMap.polar F z_max y, by
            simp [S_map, H, linearMap_compQuadraticMap_polar]⟩)
      have hle_L₂ := Submodule.finrank_mono hsup_le
      have hrk_sbM := LinearMap.finrank_range_add_finrank_ker sb_M
      have hrk_Sz := LinearMap.finrank_range_add_finrank_ker (S_map z_max)
      have hrk_L₂ := LinearMap.finrank_range_add_finrank_ker L₂
      have hM_le_k1 : Module.finrank (ZMod 2) M ≤ k + 1 :=
        (ker_polarH_dim_bounds hF L₂ hz_max_ne).2
      have hM_fin : Module.finrank (ZMod 2) M =
          Module.finrank (ZMod 2) (LinearMap.ker (S_map z_max)) := rfl
      have hk_fin : k = Module.finrank (ZMod 2) (LinearMap.ker L₂) := rfl
      omega
    obtain ⟨⟨x₁_sub, ⟨y₁, hy₁_eq⟩⟩, hx₁_ne, hx₁_ne_z⟩ :
        ∃ x : N, (x.1.1 : V) ≠ 0 ∧ (x.1.1 : V) ≠ z_max := by
      by_contra! hall
      have hle1 : Module.finrank (ZMod 2) N ≤ 1 :=
        finrank_le_one_of_inj_pair (fun x : N ↦ (x.1.1 : V)) 0 z_max
          (fun x₁ x₂ heq ↦ Subtype.ext (Subtype.ext heq))
          (fun x ↦ if h0 : (x.1.1 : V) = 0 then Or.inl h0 else Or.inr (hall x h0))
      omega
    let x₁ : V := x₁_sub.1; have hx₁M : x₁ ∈ M := x₁_sub.2
    have hw₀_ne : QuadraticMap.polar H b x₁ ≠ 0 := fun h0 ↦ hb_not_M
      (hmem_M x₁ hx₁M hx₁_ne b (by rw [QuadraticMap.polar_comm]; exact h0))
    have hxz_in_M : x₁ + z_max ∈ M := M.add_mem hx₁M (by
      rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, quadraticMap_polar_self_zero])
    exact hcontra_pair z_max x₁ b y₁ hub_ne hx₁M hy₁_eq hw₀_ne (hmem_M x₁ hx₁M hx₁_ne)
      (hmem_M (x₁ + z_max) hxz_in_M fun h0 ↦ hx₁_ne_z ((eq_iff_add_eq_zero x₁ z_max).mpr h0))
  have hle1_all : ∀ z : V, z ≠ 0 → Module.finrank (ZMod 2) (LinearMap.ker (S_map z)) ≤ 1 := by
    intro z hz; by_contra hgt1
    let M : Submodule (ZMod 2) V := LinearMap.ker (S_map z)
    have hM2 : Module.finrank (ZMod 2) M = 2 := by have := hno_ge3 z hz; dsimp only [M] at *; omega
    have hzM : z ∈ M := by
      rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
      exact quadraticMap_polar_self_zero H z
    have hsp_le : Submodule.span (ZMod 2) {z} ≤ M :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzM)
    obtain ⟨p, hpM, hp_not_sp⟩ : ∃ p ∈ M, p ∉ Submodule.span (ZMod 2) {z} := by
      by_contra! hall
      have hfin := congrArg (fun W : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) W)
        (le_antisymm hsp_le hall)
      rw [finrank_span_singleton hz, hM2] at hfin; omega
    have hp_ne : p ≠ 0 := fun h0 ↦ hp_not_sp (h0 ▸ Submodule.zero_mem _)
    have hp_ne_z : p ≠ z := fun h0 ↦
      hp_not_sp (h0 ▸ (Submodule.mem_span_singleton_self z : z ∈ Submodule.span (ZMod 2) {z}))
    have hM_ker_eq : ∀ q ∈ M, q ≠ 0 → LinearMap.ker (S_map q) = M := fun q hq hq_ne ↦ by
      have hle : M ≤ LinearMap.ker (S_map q) := fun r hr ↦ hpolarH_ker_zero z hz q hq r hr
      have hq_le := hno_ge3 q hq_ne
      exact (Submodule.eq_of_le_of_finrank_eq hle
        (le_antisymm (Submodule.finrank_mono hle) (by dsimp only [M] at *; omega))).symm
    have hmem_M : ∀ q ∈ M, q ≠ 0 → ∀ r : V, QuadraticMap.polar H q r = 0 → r ∈ M :=
      fun q hq hq_ne r hr ↦ by
        have hm : r ∈ LinearMap.ker (S_map q) := hr; rw [hM_ker_eq q hq hq_ne] at hm; exact hm
    by_cases hcase : ∃ b : V, b ∉ M ∧ QuadraticMap.polar H b p ∈ LinearMap.range (S_map z)
    · rcases hcase with ⟨b, hb_not_M, y₁, hy₁_eq⟩
      have hub_ne : QuadraticMap.polar H z b ≠ 0 := fun h0 ↦ hb_not_M h0
      have hw₀_ne : QuadraticMap.polar H b p ≠ 0 := fun h0 ↦ hb_not_M
        (hmem_M p hpM hp_ne b (by rw [QuadraticMap.polar_comm]; exact h0))
      have hpz_in_M : p + z ∈ M := M.add_mem hpM hzM
      exact hcontra_pair z p b y₁ hub_ne hpM hy₁_eq hw₀_ne (hmem_M p hpM hp_ne)
        (hmem_M (p + z) hpz_in_M fun h0 ↦ hp_ne_z ((eq_iff_add_eq_zero p z).mpr h0))
    · push Not at hcase
      let R_z := LinearMap.range (S_map z); let R_L := LinearMap.range L₂
      have hRz_le : R_z ≤ R_L := by
        rintro _ ⟨y, rfl⟩
        exact ⟨QuadraticMap.polar F z y, by simp [S_map, H, linearMap_compQuadraticMap_polar]⟩
      have hfin_Rz : Module.finrank (ZMod 2) R_z = n - 2 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (S_map z)
        dsimp only [R_z, M] at *; omega
      obtain ⟨b₁, hb₁_not_M⟩ : ∃ b₁ : V, b₁ ∉ M := by
        by_contra! hall; have htop : M = ⊤ := Submodule.eq_top_iff'.mpr hall
        rw [htop, finrank_top] at hM2; omega
      have hb₁_not_Rz : QuadraticMap.polar H b₁ p ∉ R_z := hcase b₁ hb₁_not_M
      have hb₁_in_RL : QuadraticMap.polar H b₁ p ∈ R_L :=
        ⟨QuadraticMap.polar F b₁ p, by simp [H, linearMap_compQuadraticMap_polar]⟩
      have hfin_RL : Module.finrank (ZMod 2) R_L = n - 1 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hRz_le fun heq ↦ hb₁_not_Rz (heq ▸ hb₁_in_RL))
        have hb := ker_polarH_dim_bounds hF L₂ hz
        have hrk := LinearMap.finrank_range_add_finrank_ker L₂
        dsimp only [R_L, R_z, S_map, H] at *; omega
      obtain ⟨ψ, hψ_Rz, hψ_b₁⟩ := exists_dual_eq_one_of_not_mem R_z hb₁_not_Rz
      have hinf_eq : (R_L ⊓ LinearMap.ker ψ : Submodule (ZMod 2) V) = R_z := by
        have hlt : (R_L ⊓ LinearMap.ker ψ : Submodule (ZMod 2) V) < R_L :=
          lt_of_le_of_ne inf_le_left fun heq ↦ by
            have hm : QuadraticMap.polar H b₁ p ∈ LinearMap.ker ψ :=
              (Submodule.mem_inf.mp (heq ▸ hb₁_in_RL)).2
            rw [LinearMap.mem_ker, hψ_b₁] at hm; exact one_ne_zero hm
        have hgt := Submodule.finrank_lt_finrank_of_lt hlt
        have hle := Submodule.finrank_mono (le_inf hRz_le hψ_Rz)
        exact (Submodule.eq_of_le_of_finrank_eq (le_inf hRz_le hψ_Rz) (by omega)).symm
      have hψ_all : ∀ b : V, b ∉ M → ψ (QuadraticMap.polar H b p) = 1 := fun b hb ↦
        zmod2_eq_one_of_ne_zero fun h0 ↦ by
          have hm : QuadraticMap.polar H b p ∈ R_z := by
            rw [← hinf_eq]
            exact Submodule.mem_inf.mpr
              ⟨⟨QuadraticMap.polar F b p, by simp [H, linearMap_compQuadraticMap_polar]⟩, h0⟩
          exact hcase b hb hm
      let M₁ : Submodule (ZMod 2) V := M ⊔ Submodule.span (ZMod 2) {b₁}
      have hb₁_ne : b₁ ≠ 0 := fun h0 ↦ hb₁_not_M (h0 ▸ M.zero_mem)
      have hfin_M₁ : Module.finrank (ZMod 2) M₁ ≤ 3 := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span (ZMod 2) {b₁})
        change Module.finrank (ZMod 2) M₁ + _ = _ at hsup
        rw [finrank_span_singleton hb₁_ne, hM2] at hsup; omega
      obtain ⟨b₂, hb₂_not_M₁⟩ : ∃ b₂ : V, b₂ ∉ M₁ := by
        by_contra! hall; have htop : M₁ = ⊤ := Submodule.eq_top_iff'.mpr hall
        rw [htop, finrank_top] at hfin_M₁; omega
      have hb₂_not_M : b₂ ∉ M := fun hm ↦ hb₂_not_M₁ (Submodule.mem_sup_left hm)
      have hb₁₂_not_M : b₁ + b₂ ∉ M := fun hm ↦ by
        have hs := M₁.add_mem (Submodule.mem_sup_left hm)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b₁))
        rw [add_comm b₁ b₂, add_cancel_right] at hs; exact hb₂_not_M₁ hs
      have hlin := hψ_all (b₁ + b₂) hb₁₂_not_M
      rw [QuadraticMap.polar_add_left, map_add, hψ_all b₁ hb₁_not_M, hψ_all b₂ hb₂_not_M] at hlin
      exact absurd hlin (by decide)
  intro z hz
  change LinearMap.ker (S_map z) = Submodule.span (ZMod 2) {z}
  have hsp_le : Submodule.span (ZMod 2) {z} ≤ LinearMap.ker (S_map z) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      change z ∈ LinearMap.ker (S_map z)
      rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
      exact quadraticMap_polar_self_zero H z))
  exact (Submodule.eq_of_le_of_finrank_eq hsp_le (le_antisymm
    (Submodule.finrank_mono hsp_le) (by rw [finrank_span_singleton hz]; exact hle1_all z hz))).symm

private lemma walsh_polar_correspondence {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (_hn : 6 ≤ Module.finrank (ZMod 2) V)
    {PhiTilde : V → V} (hPhi_bij : Function.Bijective PhiTilde)
    {H : QuadraticMap (ZMod 2) V V}
    (hPhi_add : ∀ a x : V, PhiTilde (a + x) = PhiTilde a + PhiTilde x + QuadraticMap.polar H a x)
    (hker_H : ∀ z : V, z ≠ 0 →
      LinearMap.ker (QuadraticMap.polarBilin H z) = Submodule.span (ZMod 2) {z}) :
    ∃ aOf : Module.Dual (ZMod 2) V → V,
      aOf 0 = 0 ∧
      (∀ β : Module.Dual (ZMod 2) V, β ≠ 0 → aOf β ≠ 0) ∧
      (∀ β : Module.Dual (ZMod 2) V, ∀ x : V, β (QuadraticMap.polar H (aOf β) x) = 0) ∧
      (∀ β : Module.Dual (ZMod 2) V, β ≠ 0 → β (PhiTilde (aOf β)) = 1) ∧
      (∀ α β : Module.Dual (ZMod 2) V, β ≠ 0 →
        ((∑ x : V, zmod2Sign (α x + β (PhiTilde x))) ≠ 0 ↔ α (aOf β) = 1)) := by
  classical
  have : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  let n : ℕ := Module.finrank (ZMod 2) V
  have hcard_V : Fintype.card V = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hcard_D : Fintype.card (Module.Dual (ZMod 2) V) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  have hPhi_zero : PhiTilde 0 = 0 := by
    have h0 := hPhi_add 0 0; rw [add_zero, QuadraticMap.polar_zero_left, add_zero] at h0
    simpa [add_cancel_right, add_self_eq_zero] using (congrArg (· + PhiTilde 0) h0).symm
  let V_nz : Finset V := Finset.univ.erase 0
  let D_nz : Finset (Module.Dual (ZMod 2) V) := Finset.univ.erase 0
  have hex_beta : ∀ a ∈ V_nz, ∃ β ∈ D_nz, ∀ x : V, β (QuadraticMap.polar H a x) = 0 := by
    intro a ha; have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let S_a : V →ₗ[ZMod 2] V := QuadraticMap.polarBilin H a
    have hrange_lt : LinearMap.range S_a ≠ ⊤ := fun htop ↦ by
      have hrk := LinearMap.finrank_range_add_finrank_ker S_a
      rw [htop, finrank_top, hker_H a ha_ne, finrank_span_singleton ha_ne] at hrk; omega
    obtain ⟨v_a, hv_a⟩ : ∃ v_a : V, v_a ∉ LinearMap.range S_a := by
      by_contra! hall; exact hrange_lt (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨β, hβ_ker, hβ_va⟩ := exists_dual_eq_one_of_not_mem (LinearMap.range S_a) hv_a
    exact ⟨β, Finset.mem_erase.mpr ⟨fun h0 ↦ by simp [h0] at hβ_va, Finset.mem_univ β⟩,
      fun x ↦ hβ_ker ⟨x, rfl⟩⟩
  let βOf : V → Module.Dual (ZMod 2) V := fun a ↦
    if ha : a ∈ V_nz then Classical.choose (hex_beta a ha) else 0
  have hβOf_mem : ∀ a ∈ V_nz, βOf a ∈ D_nz := fun a ha ↦ by
    simp only [βOf, ha, ↓reduceDIte]; exact (Classical.choose_spec (hex_beta a ha)).1
  have hβOf_ann : ∀ a ∈ V_nz, ∀ x : V, βOf a (QuadraticMap.polar H a x) = 0 := fun a ha ↦ by
    simp only [βOf, ha, ↓reduceDIte]; exact (Classical.choose_spec (hex_beta a ha)).2
  have hunique_beta : ∀ a ∈ V_nz, ∀ β ∈ D_nz,
      (∀ x : V, β (QuadraticMap.polar H a x) = 0) → β = βOf a := by
    intro a ha β hβ_nz hβ_ann
    have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let S_a : V →ₗ[ZMod 2] V := QuadraticMap.polarBilin H a
    have hrk_range : Module.finrank (ZMod 2) (LinearMap.range S_a) + 1 = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker S_a
      rw [hker_H a ha_ne, finrank_span_singleton ha_ne] at hrk; exact hrk
    have hker_eq_range : ∀ γ : Module.Dual (ZMod 2) V, γ ≠ 0 →
        (∀ x : V, γ (QuadraticMap.polar H a x) = 0) → LinearMap.ker γ = LinearMap.range S_a := by
      intro γ hγ_ne hγ_ann
      refine (Submodule.eq_of_le_of_finrank_eq
        (fun y hy ↦ by rcases LinearMap.mem_range.mp hy with ⟨x, rfl⟩; exact hγ_ann x) ?_).symm
      obtain ⟨w, hw⟩ : ∃ w : V, γ w ≠ 0 := by by_contra! hall; exact hγ_ne (LinearMap.ext hall)
      have htop : LinearMap.range γ = ⊤ :=
        Submodule.eq_top_iff'.mpr fun c ↦ ⟨c • w, by simp [zmod2_eq_one_of_ne_zero hw]⟩
      have hrkγ := LinearMap.finrank_range_add_finrank_ker γ
      rw [htop, finrank_top, Module.finrank_self] at hrkγ; omega
    have hker_same : LinearMap.ker β = LinearMap.ker (βOf a) :=
      (hker_eq_range β (Finset.mem_erase.mp hβ_nz).1 hβ_ann).trans
        (hker_eq_range (βOf a) (Finset.mem_erase.mp (hβOf_mem a ha)).1 (hβOf_ann a ha)).symm
    obtain ⟨w, hw⟩ : ∃ w : V, βOf a w ≠ 0 := by
      by_contra! hall; exact (Finset.mem_erase.mp (hβOf_mem a ha)).1 (LinearMap.ext hall)
    have hβw : β w = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ hw (by
      have hm : w ∈ LinearMap.ker β := h0; rw [hker_same] at hm; exact hm)
    have hβaw : βOf a w = 1 := zmod2_eq_one_of_ne_zero hw
    ext z
    have hz_in : z + (β z) • w ∈ LinearMap.ker β := by
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, hβw, mul_one]; exact add_self_eq_zero _
    rw [hker_same, LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, hβaw, mul_one] at hz_in
    exact (eq_iff_add_eq_zero (β z) (βOf a z)).mpr (by rw [add_comm]; exact hz_in)
  have hwalsh_sq : ∀ α β : Module.Dual (ZMod 2) V,
      (∑ x : V, zmod2Sign (α x + β (PhiTilde x))) ^ 2 =
        (2 : ℤ) ^ n *
          ∑ a ∈ Finset.univ.filter (fun a : V ↦ ∀ x : V, β (QuadraticMap.polar H a x) = 0),
            zmod2Sign (α a + β (PhiTilde a)) := by
    intro α β
    rw [sq_sum_zmod2Sign (fun x ↦ α x + β (PhiTilde x))
      (fun a x ↦ β (QuadraticMap.polar H a x))
      (fun a x ↦ by rw [map_add, hPhi_add a x, map_add, map_add]; abel),
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : ∀ x : V, β (QuadraticMap.polar H a x) = 0
    · simp [ha, zmod2Sign_zero, hcard_V, mul_comm]
    · simp only [ha, ↓reduceIte, mul_zero]
      have hsum0 := sum_zmod2Sign_linear_eq_zero (β.comp (QuadraticMap.polarBilin H a))
        (fun h0 ↦ ha fun x ↦ LinearMap.congr_fun h0 x)
      change ∑ x : V, zmod2Sign (β (QuadraticMap.polar H a x)) = 0 at hsum0; rw [hsum0, mul_zero]
  have hsumR_zero : ∀ β : Module.Dual (ZMod 2) V, β ≠ 0 →
      ∑ a ∈ Finset.univ.filter (fun a : V ↦ ∀ x : V, β (QuadraticMap.polar H a x) = 0),
        zmod2Sign (β (PhiTilde a)) = 0 := by
    intro β hβ_ne
    have hW0 : ∑ x : V, zmod2Sign (β (PhiTilde x)) = 0 :=
      (Equiv.sum_comp (Equiv.ofBijective PhiTilde hPhi_bij) (fun y ↦ zmod2Sign (β y))).trans
        (sum_zmod2Sign_linear_eq_zero β hβ_ne)
    have hsq0 := hwalsh_sq 0 β
    simp only [LinearMap.zero_apply, zero_add, hW0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hsq0
    exact mul_left_cancel₀ (by positivity) hsq0.symm
  have hsurj_beta : Set.SurjOn βOf V_nz D_nz := by
    intro β hβ; have hβ_ne : β ≠ 0 := (Finset.mem_erase.mp hβ).1
    have hsumR := hsumR_zero β hβ_ne
    obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a ∈ Finset.univ.filter
        (fun a : V ↦ ∀ x : V, β (QuadraticMap.polar H a x) = 0), a ≠ 0 := by
      by_contra! hall
      have hsub_zero : Finset.univ.filter
          (fun a : V ↦ ∀ x : V, β (QuadraticMap.polar H a x) = 0) = {0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hu ↦ hall u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩),
          by rintro rfl x; rw [QuadraticMap.polar_zero_left, map_zero]⟩
      rw [hsub_zero, Finset.sum_singleton, hPhi_zero, map_zero, zmod2Sign_zero] at hsumR; omega
    have ha_Vnz : a ∈ V_nz := Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩
    exact ⟨a, ha_Vnz, (hunique_beta a ha_Vnz β hβ (Finset.mem_filter.mp ha_mem).2).symm⟩
  have hinj_beta : Set.InjOn βOf V_nz :=
    Finset.injOn_of_surjOn_of_card_le βOf hβOf_mem hsurj_beta
      (by simp [V_nz, D_nz, Finset.card_erase_of_mem, hcard_V, hcard_D])
  let aOf : Module.Dual (ZMod 2) V → V := fun β ↦
    if hβ : β ∈ D_nz then Classical.choose (hsurj_beta hβ) else 0
  have haOf_spec : ∀ β ∈ D_nz, aOf β ∈ V_nz ∧ βOf (aOf β) = β := fun β hβ ↦ by
    simp only [aOf, hβ, ↓reduceDIte]; exact Classical.choose_spec (hsurj_beta hβ)
  have hR_eq : ∀ β : Module.Dual (ZMod 2) V, β ≠ 0 →
      Finset.univ.filter (fun a : V ↦ ∀ x : V, β (QuadraticMap.polar H a x) = 0) = {0, aOf β} := by
    intro β hβ; have hmem : β ∈ D_nz := Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩
    obtain ⟨ha_Vnz, hβ_eq⟩ := haOf_spec β hmem
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hu ↦ if hu0 : u = 0 then Or.inl hu0 else Or.inr (by
        have hu_Vnz : u ∈ V_nz := Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩
        exact hinj_beta hu_Vnz ha_Vnz
          ((hunique_beta u hu_Vnz β hmem hu).symm.trans hβ_eq.symm)), ?_⟩
    rintro (rfl | rfl) x
    · rw [QuadraticMap.polar_zero_left, map_zero]
    · have h1 := hβOf_ann (aOf β) ha_Vnz x; rwa [hβ_eq] at h1
  have haOf_ne0 : ∀ β : Module.Dual (ZMod 2) V, β ≠ 0 → aOf β ≠ 0 := fun β hβ ↦
    (Finset.mem_erase.mp (haOf_spec β (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩)).1).1
  have hβ_phi : ∀ β : Module.Dual (ZMod 2) V, β ≠ 0 → β (PhiTilde (aOf β)) = 1 := by
    intro β hβ
    have hsumR := hsumR_zero β hβ
    rw [hR_eq β hβ, Finset.sum_pair (haOf_ne0 β hβ).symm, hPhi_zero, map_zero,
      zmod2Sign_zero] at hsumR
    rcases zmod2_cases (β (PhiTilde (aOf β))) with h0 | h1
    · simp [h0, zmod2Sign_zero] at hsumR
    · exact h1
  refine ⟨aOf, by simp [aOf, D_nz], haOf_ne0, fun β x ↦ ?_, hβ_phi, fun α β hβ ↦ ?_⟩
  · by_cases hβ : β = 0
    · subst hβ; simp
    · obtain ⟨ha_Vnz, hβ_eq⟩ := haOf_spec β (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩)
      have h1 := hβOf_ann (aOf β) ha_Vnz x; rwa [hβ_eq] at h1
  · have hsq := hwalsh_sq α β
    rw [hR_eq β hβ, Finset.sum_pair (haOf_ne0 β hβ).symm, map_zero, hPhi_zero, map_zero, add_zero,
      zmod2Sign_zero, hβ_phi β hβ] at hsq
    have hpos2 : (2 : ℤ) ^ n ≠ 0 := by positivity
    rcases zmod2_cases (α (aOf β)) with h0 | h1
    · rw [h0, zero_add, zmod2Sign_one] at hsq
      simp only [h0, zero_ne_one, iff_false, not_not]; exact sq_eq_zero_iff.mp (by omega)
    · rw [h1, add_self_eq_zero, zmod2Sign_zero] at hsq
      simp only [h1, iff_true]; intro h0; rw [h0, zero_pow (by decide)] at hsq; omega

private lemma polarH_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {F G : QuadraticMap (ZMod 2) V V} (hF : Function.IsAPN F) (hG : Function.IsAPN G)
    (ℒ : (V × V) ≃ᵃ[ZMod 2] (V × V))
    (hℒ : ℒ '' Set.range (fun x : V ↦ (x, F x)) = Set.range (fun y : V ↦ (y, G y)))
    (a₀ x₀ : V) :
    QuadraticMap.polar ((blockL₂ ℒ).compQuadraticMap F) a₀ x₀ = 0 := by
  classical
  have : Nontrivial V := hF.1
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hne
  let n : ℕ := Module.finrank (ZMod 2) V
  let L₁ := blockL₁ ℒ; let L₂ := blockL₂ ℒ; let L₃ := blockL₃ ℒ; let L₄ := blockL₄ ℒ
  let c₁ : V := (ℒ (0, 0)).1; let c₂ : V := (ℒ (0, 0)).2
  let H : QuadraticMap (ZMod 2) V V := L₂.compQuadraticMap F
  let PhiTilde : V → V := fun z ↦ L₁ z + H z
  let GTilde : QuadraticMap (ZMod 2) V V := shiftQuadraticMap G c₁
  obtain ⟨hPhiTilde_bij, hGTildePhiTilde, _⟩ := ccz_graph_props ℒ hℒ
  have hGTilde_polar : ∀ u v : V, QuadraticMap.polar GTilde u v = QuadraticMap.polar G u v :=
    shiftQuadraticMap_polar G c₁
  have hGTilde_APN : Function.IsAPN GTilde := (isAPN_iff_polar_eq_zero GTilde).mpr fun u v hu ↦ by
    rw [hGTilde_polar]; exact (isAPN_iff_polar_eq_zero G).mp hG u v hu
  have hPhi_zero : PhiTilde 0 = 0 := by simp [PhiTilde, H, L₁, L₂]
  have hPhi_add : ∀ a x : V,
      PhiTilde (a + x) = PhiTilde a + PhiTilde x + QuadraticMap.polar H a x := fun a x ↦ by
    simp only [PhiTilde, map_add, quadraticMap_add_eq H a x]; abel
  have hker_H : ∀ z : V, z ≠ 0 →
      LinearMap.ker (QuadraticMap.polarBilin H z) = Submodule.span (ZMod 2) {z} :=
    polarH_ker_span_of_polar_ne_zero hn hF hG ℒ hℒ hne
  let ℒ' : (V × V) ≃ᵃ[ZMod 2] (V × V) :=
    (AffineEquiv.vaddConst (ZMod 2) (c₁, G c₁)).trans ℒ.symm
  have hℒ'_graph : ℒ' '' Set.range (fun y : V ↦ (y, GTilde y)) =
      Set.range (fun x : V ↦ (x, F x)) := by
    ext ⟨u, w⟩; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      have hmem : (y + c₁, GTilde y + G c₁) ∈ Set.range (fun z : V ↦ (z, G z)) :=
        ⟨y + c₁, Prod.ext rfl (by simp [GTilde, shiftQuadraticMap_apply, add_cancel_right])⟩
      rw [← hℒ] at hmem; rcases hmem with ⟨_, ⟨x, rfl⟩, hx⟩
      have hsymm : ℒ' (y, GTilde y) = (x, F x) := by
        change ℒ.symm (y + c₁, GTilde y + G c₁) = (x, F x); rw [← hx, AffineEquiv.symm_apply_apply]
      rw [hy] at hsymm; exact ⟨x, hsymm.symm⟩
    · rintro ⟨x, hx⟩; rw [← hx]
      have hmem : ℒ (x, F x) ∈ Set.range (fun y : V ↦ (y, G y)) := by
        rw [← hℒ]; exact ⟨(x, F x), ⟨x, rfl⟩, rfl⟩
      rcases hmem with ⟨z, hz⟩; change (z, G z) = ℒ (x, F x) at hz
      refine ⟨(z + c₁, GTilde (z + c₁)), ⟨z + c₁, rfl⟩, ?_⟩
      change ℒ.symm (z + c₁ + c₁, GTilde (z + c₁) + G c₁) = (x, F x)
      simp only [GTilde, shiftQuadraticMap_apply, add_cancel_right, hz,
        AffineEquiv.symm_apply_apply]
  let M₁ := blockL₁ ℒ'; let M₂ := blockL₂ ℒ'
  let K : QuadraticMap (ZMod 2) V V := M₂.compQuadraticMap GTilde
  let PsiTilde : V → V := fun y ↦ M₁ y + K y
  let e₁ : V := (ℒ' (0, 0)).1
  have hPsiPhi : ∀ x : V, PsiTilde (PhiTilde x) = x + e₁ := by
    intro x
    have h1 : ℒ (x, F x) = (PhiTilde x + c₁, GTilde (PhiTilde x) + G c₁) := by
      have hcomp := hGTildePhiTilde x
      simp only [Function.comp_apply, shiftQuadraticMap_apply] at hcomp
      change G (PhiTilde x + c₁) + G c₁ = L₃ x + L₄ (F x) + (c₂ + G c₁) at hcomp
      have hfg : G (PhiTilde x + c₁) = L₃ x + L₄ (F x) + c₂ := by
        have hcomp' := congrArg (· + G c₁) hcomp
        simp only [add_assoc, add_self_eq_zero, add_zero] at hcomp'; rwa [← add_assoc] at hcomp'
      rw [blockL_apply]
      exact Prod.ext rfl (by simp [GTilde, shiftQuadraticMap_apply, add_cancel_right, hfg]; rfl)
    have h2 : ℒ' (PhiTilde x, GTilde (PhiTilde x)) = (x, F x) := by
      change ℒ.symm (PhiTilde x + c₁, GTilde (PhiTilde x) + G c₁) = (x, F x)
      rw [← h1, AffineEquiv.symm_apply_apply]
    have h3 := congrArg Prod.fst h2; rw [blockL_apply] at h3; dsimp only at h3
    have h4 : PsiTilde (PhiTilde x) + e₁ = x := h3
    simpa [add_cancel_right] using congrArg (· + e₁) h4
  have hPsi_bij : Function.Bijective PsiTilde :=
    ⟨fun y₁ y₂ heq ↦ by
      obtain ⟨x₁, rfl⟩ := hPhiTilde_bij.2 y₁; obtain ⟨x₂, rfl⟩ := hPhiTilde_bij.2 y₂
      have h1 := hPsiPhi x₁; have h2 := hPsiPhi x₂; rw [heq, h2] at h1
      exact congrArg PhiTilde (add_right_cancel h1.symm),
     fun z ↦ ⟨PhiTilde (z + e₁), by rw [hPsiPhi (z + e₁), add_cancel_right]⟩⟩
  have hPsi_add : ∀ u y : V,
      PsiTilde (u + y) = PsiTilde u + PsiTilde y + QuadraticMap.polar K u y := fun u y ↦ by
    simp only [PsiTilde, map_add, quadraticMap_add_eq K u y]; abel
  have hK_ne : ∃ u₁ v₁ : V, QuadraticMap.polar K u₁ v₁ ≠ 0 := by
    by_contra! hK0
    let E_psi : V ≃ₗ[ZMod 2] V :=
      LinearEquiv.ofBijective (M₁ + linearMapOfPolarZero K hK0) hPsi_bij
    have he₁_zero : e₁ = 0 := by
      have h0 := hPsiPhi 0; rw [hPhi_zero] at h0; simpa [PsiTilde, M₁, K] using h0.symm
    have hPhi_lin : ∀ z : V, PhiTilde z = E_psi.symm z := fun z ↦ E_psi.injective (by
      have hleft : E_psi (PhiTilde z) = z + e₁ := hPsiPhi z
      rw [hleft, he₁_zero, add_zero, E_psi.apply_symm_apply])
    have h1 := hPhi_add a₀ x₀
    rw [hPhi_lin (a₀ + x₀), hPhi_lin a₀, hPhi_lin x₀, map_add] at h1
    have h2 := congrArg ((E_psi.symm a₀ + E_psi.symm x₀) + ·) h1
    simp only [add_self_eq_zero, add_cancel_left] at h2; exact hne h2.symm
  rcases hK_ne with ⟨u₁, v₁, hK_ne1⟩
  have hker_K : ∀ u : V, u ≠ 0 →
      LinearMap.ker (QuadraticMap.polarBilin K u) = Submodule.span (ZMod 2) {u} :=
    polarH_ker_span_of_polar_ne_zero hn hGTilde_APN hF ℒ' hℒ'_graph hK_ne1
  obtain ⟨aOf, haOf0, haOf_ne, haOf_ann, haOf_one, haOf_walsh⟩ :=
    walsh_polar_correspondence hn hPhiTilde_bij hPhi_add hker_H
  obtain ⟨uOf, huOf0, _, _, _, huOf_walsh⟩ :=
    walsh_polar_correspondence hn hPsi_bij hPsi_add hker_K
  have hW_symm : ∀ α β : Module.Dual (ZMod 2) V,
      (∑ x : V, zmod2Sign (α x + β (PhiTilde x))) ^ 2 =
        (∑ y : V, zmod2Sign (β y + α (PsiTilde y))) ^ 2 := by
    intro α β
    let ePhi := Equiv.ofBijective PhiTilde hPhiTilde_bij
    have heq : ∑ x : V, zmod2Sign (α x + β (PhiTilde x)) =
        ∑ y : V, zmod2Sign (α (PsiTilde y + e₁) + β y) :=
      (Equiv.sum_comp ePhi.symm (fun x ↦ zmod2Sign (α x + β (PhiTilde x)))).symm.trans
        (Finset.sum_congr rfl fun y _ ↦ by
          have hy : PhiTilde (ePhi.symm y) = y := ePhi.apply_symm_apply y
          have hpsi := hPsiPhi (ePhi.symm y); rw [hy] at hpsi
          rw [hy, hpsi, add_cancel_right])
    have hfactor : ∑ y : V, zmod2Sign (α (PsiTilde y + e₁) + β y) =
        zmod2Sign (α e₁) * ∑ y : V, zmod2Sign (β y + α (PsiTilde y)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
        rw [map_add, add_comm (α (PsiTilde y)) (α e₁), add_assoc, zmod2Sign_add,
          add_comm (α (PsiTilde y)) (β y)]
    have hz2 : zmod2Sign (α e₁) ^ 2 = 1 := by
      rcases zmod2_cases (α e₁) with h | h <;> simp [h, zmod2Sign_zero, zmod2Sign_one]
    rw [heq, hfactor, mul_pow, hz2, one_mul]
  have hadj : ∀ α β : Module.Dual (ZMod 2) V, α (aOf β) = β (uOf α) := fun α β ↦ by
    rcases eq_or_ne α 0 with rfl | hα
    · simp [huOf0]
    · rcases eq_or_ne β 0 with rfl | hβ
      · simp [haOf0]
      · have hiff : α (aOf β) = 1 ↔ β (uOf α) = 1 := by
          rw [← haOf_walsh α β hβ, ← huOf_walsh β α hα]
          have hsq := hW_symm α β
          refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
          · rw [h2, zero_pow (by decide)] at hsq; exact h1 (sq_eq_zero_iff.mp hsq)
          · rw [h2, zero_pow (by decide)] at hsq; exact h1 (sq_eq_zero_iff.mp hsq.symm)
        rcases zmod2_cases (α (aOf β)) with h1 | h1 <;>
          rcases zmod2_cases (β (uOf α)) with h2 | h2 <;> simp_all
  have haOf_add : ∀ β₁ β₂ : Module.Dual (ZMod 2) V, aOf (β₁ + β₂) = aOf β₁ + aOf β₂ := by
    intro β₁ β₂; by_contra hne_add
    have hdiff : aOf (β₁ + β₂) + (aOf β₁ + aOf β₂) ≠ 0 := fun h0 ↦
      hne_add ((eq_iff_add_eq_zero _ _).mpr h0)
    obtain ⟨α, _, hα_one⟩ := exists_dual_eq_one_of_not_mem (⊥ : Submodule (ZMod 2) V)
      ((Submodule.mem_bot (ZMod 2)).not.mpr hdiff)
    rw [map_add, map_add, hadj α (β₁ + β₂), hadj α β₁, hadj α β₂, LinearMap.add_apply] at hα_one
    abel_nf at hα_one
    rcases zmod2_cases (β₁ (uOf α)) with h1 | h1 <;>
      rcases zmod2_cases (β₂ (uOf α)) with h2 | h2 <;>
      rw [h1, h2] at hα_one <;>
      exact absurd hα_one (by decide)
  let _ : Finite (Module.Dual (ZMod 2) V) := Finite.of_injective (⇑) DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  let φ_dual : Module.Dual (ZMod 2) V ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective
      { toFun := aOf, map_add' := haOf_add
        map_smul' := fun c β ↦ by rcases zmod2_cases c with rfl | rfl <;> simp [haOf0] }
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun β₁ β₂ heq ↦ by
        change aOf β₁ = aOf β₂ at heq; by_contra hne_β
        have hβ12 : β₁ + β₂ ≠ 0 := fun h ↦ hne_β ((eq_iff_add_eq_zero β₁ β₂).mpr h)
        exact haOf_ne (β₁ + β₂) hβ12 (by rw [haOf_add, heq, add_self_eq_zero]), by
        conv_lhs => rw [Module.card_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq]
        conv_rhs => rw [Module.card_eq_pow_finrank (K := ZMod 2)]⟩)
  let pair : V → V → ZMod 2 := fun u v ↦ (φ_dual.symm u) v
  have hpair_add_left : ∀ u₁ u₂ v : V, pair (u₁ + u₂) v = pair u₁ v + pair u₂ v :=
    fun _ _ _ ↦ by simp [pair, map_add]
  have hpair_add_right : ∀ u v₁ v₂ : V, pair u (v₁ + v₂) = pair u v₁ + pair u v₂ :=
    fun _ _ _ ↦ by simp [pair, map_add]
  have hpair_self : ∀ u : V, u ≠ 0 → pair u (PhiTilde u) = 1 := fun u hu ↦ by
    have hβ_ne : φ_dual.symm u ≠ 0 := fun h0 ↦ hu (φ_dual.symm.injective (by simp [h0]))
    have ha_eq : aOf (φ_dual.symm u) = u := φ_dual.apply_symm_apply u
    have h1 := haOf_one (φ_dual.symm u) hβ_ne; rwa [ha_eq] at h1
  have hpair_polar : ∀ u v : V, pair u (QuadraticMap.polar H u v) = 0 := fun u v ↦ by
    have ha_eq : aOf (φ_dual.symm u) = u := φ_dual.apply_symm_apply u
    have h1 := haOf_ann (φ_dual.symm u) v; rwa [ha_eq] at h1
  have hpair_symm_one : ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v →
      pair u (PhiTilde v) + pair v (PhiTilde u) = 1 := by
    intro u v hu hv huv
    have h1 := hpair_self (u + v) (fun h0 ↦ huv ((eq_iff_add_eq_zero u v).mpr h0))
    have hpu := hpair_self u hu; have hpv := hpair_self v hv
    have hpuv := hpair_polar u v; have hpvu := hpair_polar v u
    rw [QuadraticMap.polar_comm H v u] at hpvu; rw [hPhi_add u v] at h1
    generalize PhiTilde u = pu, PhiTilde v = pv at h1 hpu hpv ⊢
    rw [hpair_add_left, hpair_add_right, hpair_add_right,
      hpair_add_right, hpair_add_right, hpu, hpv, hpuv, hpvu] at h1
    abel_nf at h1
    rcases zmod2_cases (pair u pv) with ha | ha <;>
      rcases zmod2_cases (pair v pu) with hb | hb <;>
      rw [ha, hb] at h1 ⊢ <;>
      first | exact absurd h1 (by decide) | decide
  have hpair_indep : ∀ x y z : V,
      (∀ c₁ c₂ c₃ : ZMod 2, c₁ • x + c₂ • y + c₃ • z = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) →
      pair x (QuadraticMap.polar H y z) = 1 := by
    intro x y z hind
    have hx_ne : x ≠ 0 := fun h0 ↦ one_ne_zero (hind 1 0 0 (by simp [h0])).1
    have hy_ne : y ≠ 0 := fun h0 ↦ one_ne_zero (hind 0 1 0 (by simp [h0])).2.1
    have hz_ne : z ≠ 0 := fun h0 ↦ one_ne_zero (hind 0 0 1 (by simp [h0])).2.2
    have hyz_ne : y + z ≠ 0 := fun h0 ↦ one_ne_zero (hind 0 1 1 (by simpa using h0)).2.1
    have hxy_ne : x ≠ y := fun h0 ↦
      one_ne_zero (hind 1 1 0 (by simpa using (eq_iff_add_eq_zero x y).mp h0)).1
    have hxz_ne : x ≠ z := fun h0 ↦
      one_ne_zero (hind 1 0 1 (by simpa using (eq_iff_add_eq_zero x z).mp h0)).1
    have hxyz_ne : x ≠ y + z := fun h0 ↦ one_ne_zero
      (hind 1 1 1 (by simpa [add_assoc] using (eq_iff_add_eq_zero x (y + z)).mp h0)).1
    have hsum : (pair x (PhiTilde y) + pair y (PhiTilde x)) +
        (pair x (PhiTilde z) + pair z (PhiTilde x)) +
        (pair x (PhiTilde (y + z)) + pair (y + z) (PhiTilde x)) = 1 := by
      rw [hpair_symm_one x y hx_ne hy_ne hxy_ne, hpair_symm_one x z hx_ne hz_ne hxz_ne,
        hpair_symm_one x (y + z) hx_ne hyz_ne hxyz_ne]; decide
    rw [hPhi_add y z] at hsum
    generalize PhiTilde x = px, PhiTilde y = py, PhiTilde z = pz at hsum ⊢
    rw [hpair_add_right, hpair_add_right, hpair_add_left] at hsum; abel_nf at hsum
    simp only [two_zsmul_eq_zero, zero_add] at hsum; exact hsum
  let b : Module.Basis (Fin n) (ZMod 2) V := Module.finBasis (ZMod 2) V
  let e₁_b : V := b ⟨0, by omega⟩; let e₂_b : V := b ⟨1, by omega⟩
  let e₃_b : V := b ⟨2, by omega⟩; let e₄_b : V := b ⟨3, by omega⟩
  have hind4 : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      c₁ • e₁_b + c₂ • e₂_b + c₃ • e₃_b + c₄ • e₄_b = 0 →
        c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := fun c₁ c₂ c₃ c₄ h0 ↦ by
    have f0 := congrArg (b.coord ⟨0, by omega⟩) h0; have f1 := congrArg (b.coord ⟨1, by omega⟩) h0
    have f2 := congrArg (b.coord ⟨2, by omega⟩) h0; have f3 := congrArg (b.coord ⟨3, by omega⟩) h0
    simp only [e₁_b, e₂_b, e₃_b, e₄_b, map_add, map_smul, map_zero, b.coord_apply,
      b.repr_self] at f0 f1 f2 f3
    norm_num at f0 f1 f2 f3; exact ⟨f0, f1, f2, f3⟩
  have hp1 : pair e₁_b (QuadraticMap.polar H e₂_b e₃_b) = 1 :=
    hpair_indep e₁_b e₂_b e₃_b fun c₁ c₂ c₃ h ↦
      let h' := hind4 c₁ c₂ c₃ 0 (by simpa using h); ⟨h'.1, h'.2.1, h'.2.2.1⟩
  have hp4 : pair e₄_b (QuadraticMap.polar H e₂_b e₃_b) = 1 :=
    hpair_indep e₄_b e₂_b e₃_b fun c₁ c₂ c₃ h ↦
      let h' := hind4 0 c₂ c₃ c₁ (by rw [zero_smul, zero_add, ← h]; abel)
      ⟨h'.2.2.2, h'.2.1, h'.2.2.1⟩
  have hp14 : pair (e₁_b + e₄_b) (QuadraticMap.polar H e₂_b e₃_b) = 1 :=
    hpair_indep (e₁_b + e₄_b) e₂_b e₃_b fun c₁ c₂ c₃ h ↦
      let h' := hind4 c₁ c₂ c₃ c₁ (by rw [smul_add] at h; rw [← h]; abel); ⟨h'.1, h'.2.1, h'.2.2.1⟩
  rw [hpair_add_left, hp1, hp4] at hp14; exact absurd hp14 (by decide)

end PolarVanishing

/-! ### Yoshiara's Main Theorem and Examples -/

section MainTheorems

/-- **Yoshiara's theorem**: any two CCZ-equivalent quadratic APN maps on a finite-dimensional
vector space $V$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ of dimension $\dim_{\mathbb{F}_2} V \ge 6$
are extended affine (EA) equivalent. -/
theorem isEAEquiv_of_isCCZEquiv_of_quadraticMap {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {F G : QuadraticMap (ZMod 2) V V} (hF : Function.IsAPN F) (hG : Function.IsAPN G)
    (hCCZ : Function.IsCCZEquiv F G) : Function.IsEAEquiv F G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases hCCZ with ⟨ℒ, hℒ⟩
  let L₁ := blockL₁ ℒ; let L₂ := blockL₂ ℒ; let L₃ := blockL₃ ℒ; let L₄ := blockL₄ ℒ
  let c₁ : V := (ℒ (0, 0)).1; let c₂ : V := (ℒ (0, 0)).2
  let H : QuadraticMap (ZMod 2) V V := L₂.compQuadraticMap F
  obtain ⟨hΦ_bij, hgraph⟩ := ccz_graph_bij ℒ hℒ
  have hL₂_zero : L₂ = 0 := linearMap_eq_zero_of_comp_polar_eq_zero hn hF L₂ fun a x ↦ by
    have hp := polarH_eq_zero hn hF hG ℒ hℒ a x; rwa [linearMap_compQuadraticMap_polar] at hp
  have hΦ_eq : ∀ z : V, L₁ z + H z + c₁ = L₁ z + c₁ := fun z ↦ by simp [H, hL₂_zero]
  have hL₁_bij : Function.Bijective L₁ :=
    ⟨fun x₁ x₂ h ↦ hΦ_bij.1 (by dsimp only; rw [hΦ_eq, hΦ_eq, h]), fun y ↦ by
      obtain ⟨x, hx⟩ := hΦ_bij.2 (y + c₁); dsimp only at hx; rw [hΦ_eq] at hx
      exact ⟨x, add_right_cancel hx⟩⟩
  have hL₄_inj : Function.Injective L₄ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    exact (blockL_inj ℒ 0 v (by simp [L₂, hL₂_zero]) (by simp [L₄, hv])).2
  let E₁ : V ≃ₗ[ZMod 2] V := LinearEquiv.ofBijective L₁ hL₁_bij
  let E₄ : V ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective L₄ ((Fintype.bijective_iff_injective_and_card L₄).mpr ⟨hL₄_inj, rfl⟩)
  let A₁ : V ≃ᵃ[ZMod 2] V :=
    AffineEquiv.mk' (fun y ↦ E₁.symm (y + c₁)) E₁.symm 0 (fun y ↦ by simp [vadd_eq_add])
  let A₂ : V ≃ᵃ[ZMod 2] V :=
    AffineEquiv.mk' (fun z ↦ E₄ z + c₂) E₄ 0 (fun z ↦ by simp [vadd_eq_add])
  let A₃ : V →ᵃ[ZMod 2] V :=
    { toFun := fun y ↦ L₃ (E₁.symm (y + c₁)), linear := L₃.comp E₁.symm.toLinearMap
      map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_assoc] }
  rw [isEAEquiv_symm_iff]
  refine ⟨A₁, A₂, A₃, fun y ↦ ?_⟩
  let x : V := E₁.symm (y + c₁)
  have hΦx : L₁ x + H x + c₁ = y := by
    rw [hΦ_eq x]; change E₁ x + c₁ = y; rw [E₁.apply_symm_apply (y + c₁), add_cancel_right]
  have hGy : G y = L₃ x + L₄ (F x) + c₂ := by rw [← hΦx, hgraph x]
  change G y = (E₄ (F x) + c₂) + L₃ x
  rw [hGy]; dsimp only [E₄, LinearEquiv.ofBijective_apply]; abel

/-- On a finite-dimensional $\mathbb{F}_2$-vector space of dimension at least $6$, two quadratic
APN maps are CCZ-equivalent if and only if they are EA-equivalent. -/
theorem isCCZEquiv_iff_isEAEquiv_of_quadraticMap {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (hn : 6 ≤ Module.finrank (ZMod 2) V)
    {F G : QuadraticMap (ZMod 2) V V} (hF : Function.IsAPN F) (hG : Function.IsAPN G) :
    Function.IsCCZEquiv F G ↔ Function.IsEAEquiv F G :=
  ⟨fun hCCZ ↦ isEAEquiv_of_isCCZEquiv_of_quadraticMap hn hF hG hCCZ,
    fun hEA ↦ hEA.isCCZEquivOver⟩

end MainTheorems

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Examples
/-- Concrete non-vacuity witness: the Gold cube map $x \mapsto x^3$ on
$\mathbb{F}_{64} = \mathrm{GaloisField}\,2\,6$ is CCZ-equivalent to itself in dimension $6$. -/
theorem goldCube_isCCZEquiv_self_galoisField_two_six :
    let _ : Algebra (ZMod 2) (GaloisField 2 6) := ZMod.algebra (GaloisField 2 6) 2
    Function.IsCCZEquiv (goldCubeQuadraticMap (GaloisField 2 6))
      (goldCubeQuadraticMap (GaloisField 2 6)) := by
  let _ : Algebra (ZMod 2) (GaloisField 2 6) := ZMod.algebra (GaloisField 2 6) 2
  exact Function.IsCCZEquivOver.refl _
/-- Concrete non-vacuity witness: the Gold cube map $x \mapsto x^3$ on
$\mathbb{F}_{64} = \mathrm{GaloisField}\,2\,6$ is EA-equivalent to itself in dimension $6$,
verified via Yoshiara's theorem. -/
theorem goldCube_isEAEquiv_self_galoisField_two_six :
    let _ : Algebra (ZMod 2) (GaloisField 2 6) := ZMod.algebra (GaloisField 2 6) 2
    Function.IsEAEquiv (goldCubeQuadraticMap (GaloisField 2 6))
      (goldCubeQuadraticMap (GaloisField 2 6)) := by
  let _ : Algebra (ZMod 2) (GaloisField 2 6) := ZMod.algebra (GaloisField 2 6) 2
  have hfin : 6 ≤ Module.finrank (ZMod 2) (GaloisField 2 6) := by
    have halg : ZMod.algebra (GaloisField 2 6) 2 = instAlgebraZModGaloisField 2 6 :=
      Algebra.algebra_ext _ _ fun r ↦ by rcases zmod2_cases r with rfl | rfl <;> simp
    change 6 ≤ @Module.finrank (ZMod 2) (GaloisField 2 6) _ _
      (ZMod.algebra (GaloisField 2 6) 2).toModule
    rw [halg]; exact (GaloisField.finrank 2 (n := 6) (by decide)).ge
  have hcube :
      (goldCubeQuadraticMap (GaloisField 2 6) : GaloisField 2 6 → GaloisField 2 6) =
        fun x : GaloisField 2 6 ↦ x ^ 3 := rfl
  have hapn : Function.IsAPN (goldCubeQuadraticMap (GaloisField 2 6)) := by
    rw [hcube]
    exact FiniteField.isAPN_cube
  exact isEAEquiv_of_isCCZEquiv_of_quadraticMap
    (F := goldCubeQuadraticMap (GaloisField 2 6))
    (G := goldCubeQuadraticMap (GaloisField 2 6))
    hfin hapn hapn goldCube_isCCZEquiv_self_galoisField_two_six
/-- Concrete sharpness witness: dropping the quadratic hypothesis allows CCZ-equivalent maps in
dimension $6$ that are not EA-equivalent (the quadratic bijection
$F(x) = x + \varphi_0(x)\varphi_1(x)\,b_2 + \varphi_2(x)\varphi_3(x)\,b_4$ and its cubic
inverse $G(y) = y + \varphi_0(y)\varphi_1(y)\,b_2 +
(\varphi_2(y) + \varphi_0(y)\varphi_1(y))\varphi_3(y)\,b_4$ are CCZ-equivalent via coordinate
swap $(x, y) \mapsto (y, x)$, yet are not EA-equivalent since EA-equivalence preserves vanishing
of third-order differences). -/
theorem nonQuadratic_cczEquiv_not_eaEquiv_galoisField_two_six :
    ∃ (F : QuadraticMap (ZMod 2) (GaloisField 2 6) (GaloisField 2 6))
      (G : GaloisField 2 6 → GaloisField 2 6),
      Function.IsCCZEquiv (F : GaloisField 2 6 → GaloisField 2 6) G ∧
        ¬ Function.IsEAEquiv (F : GaloisField 2 6 → GaloisField 2 6) G := by
  let K := GaloisField 2 6
  let b : Module.Basis (Fin 6) (ZMod 2) K :=
    Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 (n := 6) (by decide))
  let φ₀ := b.coord 0; let φ₁ := b.coord 1; let φ₂ := b.coord 2; let φ₃ := b.coord 3
  let v₂ := b 2; let v₄ := b 4
  let F : QuadraticMap (ZMod 2) K K :=
    linearToQuadraticMap (LinearMap.id : K →ₗ[ZMod 2] K) +
      (LinearMap.toSpanSingleton (ZMod 2) K v₂).compQuadraticMap (QuadraticMap.linMulLin φ₀ φ₁) +
      (LinearMap.toSpanSingleton (ZMod 2) K v₄).compQuadraticMap (QuadraticMap.linMulLin φ₂ φ₃)
  let G : K → K := fun y ↦ y + (φ₀ y * φ₁ y) • v₂ + ((φ₂ y + φ₀ y * φ₁ y) * φ₃ y) • v₄
  have hF_apply : ∀ x : K, F x = x + (φ₀ x * φ₁ x) • v₂ + (φ₂ x * φ₃ x) • v₄ := fun _ ↦ rfl
  have hφ : ∀ (x : K) (c₁ c₂ : ZMod 2),
      let y := x + c₁ • v₂ + c₂ • v₄
      φ₀ y = φ₀ x ∧ φ₁ y = φ₁ x ∧ φ₂ y = φ₂ x + c₁ ∧ φ₃ y = φ₃ x := fun x c₁ c₂ ↦ by
    simp [φ₀, φ₁, φ₂, φ₃, v₂, v₄, map_add, map_smul, b.coord_apply, b.repr_self]
  have hGF : ∀ x : K, G (F x) = x := fun x ↦ by
    have ⟨h0, h1, h2, h3⟩ := hφ x (φ₀ x * φ₁ x) (φ₂ x * φ₃ x)
    rw [← hF_apply x] at h0 h1 h2 h3
    dsimp only [G]; rw [h0, h1, h2, h3, add_cancel_right (φ₂ x), hF_apply x]
    abel_nf; simp only [two_zsmul_eq_zero, add_zero]
  have hFG : ∀ y : K, F (G y) = y := fun y ↦ by
    have ⟨h0, h1, h2, h3⟩ := hφ y (φ₀ y * φ₁ y) ((φ₂ y + φ₀ y * φ₁ y) * φ₃ y)
    rw [hF_apply (G y)]; dsimp only [G]; rw [h0, h1, h2, h3]
    abel_nf; simp only [two_zsmul_eq_zero, add_zero]
  have hCCZ : Function.IsCCZEquiv (F : K → K) G := by
    refine ⟨(LinearEquiv.prodComm (ZMod 2) K K).toAffineEquiv, ?_⟩
    ext ⟨u, w⟩; constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      have h1 : F x = u := congrArg Prod.fst hx; have h2 : x = w := congrArg Prod.snd hx
      exact ⟨F x, Prod.ext h1 (by change G (F x) = w; rw [hGF x, h2])⟩
    · rintro ⟨y, hy⟩
      have h1 : y = u := congrArg Prod.fst hy; have h2 : G y = w := congrArg Prod.snd hy
      refine ⟨(G y, F (G y)), ⟨G y, rfl⟩, Prod.ext ?_ h2⟩
      change F (G y) = u; rw [hFG y, h1]
  have hnotEA : ¬ Function.IsEAEquiv (F : K → K) G := by
    intro hEA; rw [isEAEquiv_symm_iff] at hEA; rcases hEA with ⟨A₁, A₂, A₃, hrel⟩
    have hae : ∀ (A : K ≃ᵃ[ZMod 2] K) (z : K), A z = A.linear z + A 0 :=
      fun A z ↦ by simpa [vadd_eq_add] using A.map_vadd 0 z
    have ham : ∀ (A : K →ᵃ[ZMod 2] K) (z : K), A z = A.linear z + A 0 :=
      fun A z ↦ by simpa [vadd_eq_add] using A.map_vadd 0 z
    have hpol : ∀ a x : K, G (a + x) + G a + G x + G 0 =
        A₂.linear (QuadraticMap.polar F (A₁.linear a) (A₁.linear x)) := fun a x ↦ by
      have hA₃ : A₃ (a + x) + A₃ a + A₃ x + A₃ 0 = 0 := by
        rw [ham A₃ (a + x), ham A₃ a, ham A₃ x, map_add]; abel_nf
        simp only [two_zsmul_eq_zero, four_zsmul_eq_zero, add_zero]
      have hA₂ : A₂ (F (A₁ (a + x))) + A₂ (F (A₁ a)) + A₂ (F (A₁ x)) + A₂ (F (A₁ 0)) =
          A₂.linear (F (A₁ (a + x)) + F (A₁ a) + F (A₁ x) + F (A₁ 0)) := by
        rw [hae A₂ (F (A₁ (a + x))), hae A₂ (F (A₁ a)), hae A₂ (F (A₁ x)), hae A₂ (F (A₁ 0)),
          map_add A₂.linear, map_add A₂.linear, map_add A₂.linear]
        abel_nf; simp only [four_zsmul_eq_zero, zero_add]
      have hF_sh : F (A₁ (a + x)) + F (A₁ a) + F (A₁ x) + F (A₁ 0) =
          QuadraticMap.polar F (A₁.linear a) (A₁.linear x) := by
        rw [hae A₁ (a + x), hae A₁ a, hae A₁ x, map_add A₁.linear,
          quadraticMap_add3_eq F (A₁.linear a) (A₁.linear x) (A₁ 0),
          quadraticMap_add_eq F (A₁.linear a) (A₁ 0), quadraticMap_add_eq F (A₁.linear x) (A₁ 0)]
        abel_nf; simp only [two_zsmul_eq_zero, four_zsmul_eq_zero, zero_add, add_zero]
      rw [hrel (a + x), hrel a, hrel x, hrel 0]
      have hs : (A₂ (F (A₁ (a + x))) + A₃ (a + x)) + (A₂ (F (A₁ a)) + A₃ a) +
          (A₂ (F (A₁ x)) + A₃ x) + (A₂ (F (A₁ 0)) + A₃ 0) =
          (A₂ (F (A₁ (a + x))) + A₂ (F (A₁ a)) + A₂ (F (A₁ x)) + A₂ (F (A₁ 0))) +
          (A₃ (a + x) + A₃ a + A₃ x + A₃ 0) := by abel
      rw [hs, hA₃, add_zero, hA₂, hF_sh]
    have htri : ∀ a c d : K, (G (a + (c + d)) + G a + G (c + d) + G 0) +
        (G (a + c) + G a + G c + G 0) + (G (a + d) + G a + G d + G 0) = 0 := fun a c d ↦ by
      rw [hpol a (c + d), hpol a c, hpol a d, map_add A₁.linear, QuadraticMap.polar_add_right,
        map_add A₂.linear]; abel_nf; simp only [two_zsmul_eq_zero, add_zero]
    have hval := htri (b 0) (b 1) (b 3)
    simp only [G, φ₀, φ₁, φ₂, φ₃, map_add, map_zero, b.coord_apply, b.repr_self] at hval
    norm_num at hval; abel_nf at hval
    simp only [two_zsmul_eq_zero, four_zsmul_eq_zero, six_zsmul_eq_zero, zero_add] at hval
    exact b.ne_zero 4 hval
  exact ⟨F, G, hCCZ, hnotEA⟩
end Examples
end BooleanFunction

