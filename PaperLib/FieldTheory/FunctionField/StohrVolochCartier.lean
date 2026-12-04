module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.AdjoinRoot

/-!
# The Stöhr–Voloch Cartier Formula

Let $k$ be a perfect field of prime characteristic $p$ and $F / k$ an algebraic function field
of one variable with $k$ integrally closed in $F$. This module establishes:

1. **Bivariate differential operator $\nabla = \partial_X^{p-1} \partial_Y^{p-1}$ and its
   $p$-th root**: explicit coefficient formulas via Wilson's theorem and construction of
   $\nabla^{1/p}$ over any perfect field of characteristic $p$.
2. **The Stöhr–Voloch formula**: for a plane curve model $P(x, y) = 0$ with
   $\partial_Y P(x, y) \neq 0$ and separating $x$,
   $C((H / \partial_Y P)\, dx) = ((\nabla(P^{p-1} H))^{1/p} / \partial_Y P)\, dx$,
   together with its rational lift $H = A / B$ and non-degenerate witnesses over $\mathbb{F}_5$.

## Main declarations

* `MvPolynomial.cartierNabla`, `MvPolynomial.coeff_cartierNabla_eq`,
  `MvPolynomial.coeff_cartierNabla_mul_char`, `MvPolynomial.cartierNabla_eq_sum`,
  `MvPolynomial.cartierNablaRoot`, `MvPolynomial.cartierNablaRoot_pow_char`
* `FunctionField.Cartier.separatingPBasisCoeff_pred_mul_pderiv_pow_char`,
  `FunctionField.Cartier.kaehlerCartier_aeval_div_pderiv_eq`,
  `FunctionField.Cartier.kaehlerCartier_div_aeval_div_pderiv_eq`,
  `FunctionField.Cartier.weilCartier_aeval_div_pderiv_eq`

## Literature references

* K.-O. Stöhr and J. F. Voloch, *A formula for the Cartier operator on plane algebraic curves*,
  J. Reine Angew. Math. 377 (1987), 164–169, Theorem 1.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009.
-/

public section

noncomputable section

namespace MvPolynomial

open Finsupp

section CartierNabla

/-- The bivariate Cartier differential operator `∇ = ∂₀^{p-1} ∘ ∂₁^{p-1}` on polynomials in two
variables `X 0, X 1`. -/
def cartierNabla {R : Type*} [CommSemiring R] (p : ℕ) :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  ((pderiv 0).toLinearMap ^ (p - 1)).comp ((pderiv 1).toLinearMap ^ (p - 1))

/-- Definitional unfolding of `cartierNabla`. -/
theorem cartierNabla_def {R : Type*} [CommSemiring R] (p : ℕ) :
    cartierNabla (R := R) p =
      ((pderiv 0).toLinearMap ^ (p - 1)).comp ((pderiv 1).toLinearMap ^ (p - 1)) :=
  (rfl)

/-- Application formula for `cartierNabla` as iterated partial derivatives. -/
@[simp, grind =]
theorem cartierNabla_apply {R : Type*} [CommSemiring R] (p : ℕ) (G : MvPolynomial (Fin 2) R) :
    cartierNabla p G = (pderiv 0)^[p - 1] ((pderiv 1)^[p - 1] G) := by
  rw [cartierNabla_def, LinearMap.comp_apply, pow_apply_eq_iterate, pow_apply_eq_iterate]; rfl

/-- Additivity of `cartierNabla`. -/
theorem cartierNabla_add {R : Type*} [CommSemiring R] (p : ℕ)
    (G H : MvPolynomial (Fin 2) R) :
    cartierNabla p (G + H) = cartierNabla p G + cartierNabla p H :=
  map_add (cartierNabla p) G H

/-- Scalar compatibility of `cartierNabla`. -/
theorem cartierNabla_smul {R : Type*} [CommSemiring R] (p : ℕ) (r : R)
    (G : MvPolynomial (Fin 2) R) :
    cartierNabla p (r • G) = r • cartierNabla p G :=
  map_smul (cartierNabla p) r G

private lemma iterate_pderiv_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {σ : Type*} (i : σ) (n : ℕ) (G : MvPolynomial σ R) :
    map f ((pderiv i)^[n] G) = (pderiv i)^[n] (map f G) := by
  induction n generalizing G with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderiv_map, ih]

/-- `MvPolynomial.map` commutes with `cartierNabla`. -/
theorem map_cartierNabla {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : ℕ) (G : MvPolynomial (Fin 2) R) :
    map f (cartierNabla p G) = cartierNabla p (map f G) := by
  simp only [cartierNabla_apply, iterate_pderiv_map]

private lemma fin2_single_eq_iff (a b : ℕ) (α : Fin 2 →₀ ℕ) :
    single 0 a + single 1 b = α ↔ α 0 = a ∧ α 1 = b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ by ext t; fin_cases t <;> simp [h0, h1]⟩
  · simpa using congrFun (congrArg DFunLike.coe h.symm) 0
  · simpa using congrFun (congrArg DFunLike.coe h.symm) 1

private lemma coeff_iterate_pderiv {R : Type*} [CommSemiring R] {σ : Type*}
    (i : σ) (n : ℕ) (G : MvPolynomial σ R) (α : σ →₀ ℕ) :
    ((pderiv i)^[n] G).coeff α =
      G.coeff (α + single i n) * ∏ t ∈ Finset.range n, ((α i + t + 1 : ℕ) : R) := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih, add_assoc, ← single_add, add_comm 1 n]
    have hi : (α + single i 1 : σ →₀ ℕ) i = α i + 1 := by simp
    rw [hi, mul_assoc, Finset.prod_range_succ' (fun t ↦ ((α i + t + 1 : ℕ) : R)) n]
    simp only [Nat.cast_add, Nat.cast_one, add_zero]
    congr 2; refine Finset.prod_congr rfl fun t _ ↦ ?_; ring

private lemma prod_range_pred_eq_ite {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (a : ℕ) :
    (∏ t ∈ Finset.range (p - 1), ((a + t + 1 : ℕ) : R)) = if p ∣ a then -1 else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  split_ifs with ha
  · have hcast (t : ℕ) : ((a + t + 1 : ℕ) : R) = ((t + 1 : ℕ) : R) := by
      rw [add_assoc, Nat.cast_add a (t + 1), (CharP.cast_eq_zero_iff R p a).mpr ha, zero_add]
    rw [Finset.prod_congr rfl fun t _ ↦ hcast t, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
    simpa only [map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom (dvd_refl p) R) (ZMod.wilsons_lemma p)
  · have hmod_pos : 0 < a % p := Nat.pos_of_ne_zero fun h ↦ ha (Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : a % p < p := Nat.mod_lt a hp_pos
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : p - 1 - a % p < p - 1)) ?_
    rw [CharP.cast_eq_zero_iff R p]
    refine ⟨a / p + 1, ?_⟩
    have := Nat.div_add_mod a p; rw [mul_add, mul_one]; omega

/-- Coefficient formula for `cartierNabla` in prime characteristic `p`. -/
theorem coeff_cartierNabla_eq {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (G : MvPolynomial (Fin 2) R) (α : Fin 2 →₀ ℕ) :
    (cartierNabla p G).coeff α =
      if p ∣ α 0 ∧ p ∣ α 1 then
        G.coeff (α + single 0 (p - 1) + single 1 (p - 1))
      else 0 := by
  rw [cartierNabla_apply, coeff_iterate_pderiv, coeff_iterate_pderiv,
    prod_range_pred_eq_ite p (α 0)]
  have h1 : (α + single 0 (p - 1) : Fin 2 →₀ ℕ) 1 = α 1 := by simp
  rw [h1, prod_range_pred_eq_ite p (α 1)]
  by_cases hp0 : p ∣ α 0 <;> by_cases hp1 : p ∣ α 1 <;> simp [hp0, hp1]

/-- At `(i * p, j * p)`, `(cartierNabla p G).coeff` is `G.coeff` at `(ip + p - 1, jp + p - 1)`. -/
@[grind =]
theorem coeff_cartierNabla_mul_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (G : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (cartierNabla p G).coeff (single 0 (i * p) + single 1 (j * p)) =
      G.coeff (single 0 (i * p + (p - 1)) + single 1 (j * p + (p - 1))) := by
  rw [coeff_cartierNabla_eq, ite_eq_left_iff.mpr fun h ↦ (h ⟨by simp, by simp⟩).elim]
  congr 1; ext t; fin_cases t <;> simp

private lemma coeff_C_mul_X_pow_mul_X_pow {R : Type*} [CommSemiring R] (c : R) (a b : ℕ)
    (α : Fin 2 →₀ ℕ) :
    (C c * X (0 : Fin 2) ^ a * X (1 : Fin 2) ^ b).coeff α =
      if single 0 a + single 1 b = α then c else 0 := by
  rw [mul_assoc, coeff_C_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    one_mul, coeff_monomial]
  simp only [mul_ite, mul_one, mul_zero]

/-- Explicit finite-sum expansion of `cartierNabla p G`. -/
theorem cartierNabla_eq_sum {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (G : MvPolynomial (Fin 2) R) :
    cartierNabla p G =
      ∑ i ∈ Finset.range (G.degreeOf 0 / p + 1),
        ∑ j ∈ Finset.range (G.degreeOf 1 / p + 1),
          C (G.coeff (single 0 (i * p + (p - 1)) + single 1 (j * p + (p - 1)))) *
            X 0 ^ (i * p) * X 1 ^ (j * p) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  ext α
  rw [coeff_cartierNabla_eq, coeff_sum]
  simp_rw [coeff_sum, coeff_C_mul_X_pow_mul_X_pow, fin2_single_eq_iff]
  split_ifs with hdvd
  · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hdvd
    have hi₀' : α 0 = i₀ * p := hi₀.trans (mul_comm p i₀)
    have hj₀' : α 1 = j₀ * p := hj₀.trans (mul_comm p j₀)
    have hcoeff_eq : α + single 0 (p - 1) + single 1 (p - 1) =
        single 0 (i₀ * p + (p - 1)) + single 1 (j₀ * p + (p - 1)) := by
      ext t; fin_cases t <;> simp [hi₀', hj₀']
    rw [hcoeff_eq]
    by_cases hnz : G.coeff (single 0 (i₀ * p + (p - 1)) + single 1 (j₀ * p + (p - 1))) = 0
    · rw [hnz]; symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · obtain rfl : i₀ = i := Nat.eq_of_mul_eq_mul_right hp_pos (hi₀'.symm.trans hij.1)
        obtain rfl : j₀ = j := Nat.eq_of_mul_eq_mul_right hp_pos (hj₀'.symm.trans hij.2)
        exact hnz
      · rfl
    · have hmem : single 0 (i₀ * p + (p - 1)) + single 1 (j₀ * p + (p - 1)) ∈ G.support :=
        MvPolynomial.mem_support_iff.mpr hnz
      have hi_mem : i₀ ∈ Finset.range (G.degreeOf 0 / p + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff, ← Nat.mul_div_left i₀ hp_pos]
        have hle := monomial_le_degreeOf (0 : Fin 2) hmem; simp at hle
        exact Nat.div_le_div_right (by omega)
      have hj_mem : j₀ ∈ Finset.range (G.degreeOf 1 / p + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff, ← Nat.mul_div_left j₀ hp_pos]
        have hle := monomial_le_degreeOf (1 : Fin 2) hmem; simp at hle
        exact Nat.div_le_div_right (by omega)
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
      · simp [hi₀', hj₀']
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦
          (hne (Nat.eq_of_mul_eq_mul_right hp_pos (hj₀'.symm.trans h).symm)).elim
      · exact fun hj ↦ (hj hj_mem).elim
      · intro i _ hne
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦
          (hne (Nat.eq_of_mul_eq_mul_right hp_pos (hi₀'.symm.trans h).symm)).elim
      · exact fun hi ↦ (hi hi_mem).elim
  · symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦
        (hdvd ⟨⟨i, h0.trans (mul_comm i p)⟩, ⟨j, h1.trans (mul_comm j p)⟩⟩).elim

end CartierNabla

section CartierNablaRoot

/-- Explicit `p`-th root of `cartierNabla p G` over a perfect field `k` of characteristic `p`. -/
def cartierNablaRoot {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  ∑ β ∈ G.support.filter (fun β ↦ β 0 % p = p - 1 ∧ β 1 % p = p - 1),
    monomial (single 0 (β 0 / p) + single 1 (β 1 / p)) ((frobeniusEquiv k p).symm (G.coeff β))

/-- Definitional unfolding of `cartierNablaRoot`. -/
theorem cartierNablaRoot_def {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (G : MvPolynomial (Fin 2) k) :
    cartierNablaRoot p G =
      ∑ β ∈ G.support.filter (fun β ↦ β 0 % p = p - 1 ∧ β 1 % p = p - 1),
        monomial (single 0 (β 0 / p) + single 1 (β 1 / p))
          ((frobeniusEquiv k p).symm (G.coeff β)) :=
  (rfl)

/-- Coefficient formula for `cartierNablaRoot`. -/
@[simp, grind =]
theorem coeff_cartierNablaRoot {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (G : MvPolynomial (Fin 2) k) (α : Fin 2 →₀ ℕ) :
    (cartierNablaRoot p G).coeff α =
      (frobeniusEquiv k p).symm
        (G.coeff (single 0 (α 0 * p + (p - 1)) + single 1 (α 1 * p + (p - 1)))) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : p - 1 < p := Nat.sub_lt hp_pos one_pos
  rw [cartierNablaRoot_def, coeff_sum]
  simp_rw [coeff_monomial, fin2_single_eq_iff]
  let β₀ : Fin 2 →₀ ℕ := single 0 (α 0 * p + (p - 1)) + single 1 (α 1 * p + (p - 1))
  have hβ_eq {β : Fin 2 →₀ ℕ} (hm0 : β 0 % p = p - 1) (hm1 : β 1 % p = p - 1)
      (hd0 : α 0 = β 0 / p) (hd1 : α 1 = β 1 / p) : β = β₀ := by
    ext t; fin_cases t
    · change β 0 = β₀ 0; dsimp only [β₀]
      rw [Finsupp.add_apply, single_eq_same, single_eq_of_ne (by decide), add_zero, hd0, ← hm0,
        mul_comm, Nat.div_add_mod]
    · change β 1 = β₀ 1; dsimp only [β₀]
      rw [Finsupp.add_apply, single_eq_of_ne (by decide), zero_add, single_eq_same, hd1, ← hm1,
        mul_comm, Nat.div_add_mod]
  by_cases hsupp : β₀ ∈ G.support
  · have hmem : β₀ ∈ G.support.filter (fun β ↦ β 0 % p = p - 1 ∧ β 1 % p = p - 1) :=
      Finset.mem_filter.mpr ⟨hsupp, by simp [β₀, Nat.add_mod, Nat.mul_mod_left,
        Nat.mod_eq_of_lt hp_gt1]⟩
    rw [Finset.sum_eq_single β₀]
    · have h0 : α 0 = β₀ 0 / p := by
        dsimp only [β₀]; rw [Finsupp.add_apply, single_eq_same, single_eq_of_ne (by decide),
          add_zero, mul_comm (α 0) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hp_gt1, add_zero]
      have h1 : α 1 = β₀ 1 / p := by
        dsimp only [β₀]; rw [Finsupp.add_apply, single_eq_of_ne (by decide), zero_add,
          single_eq_same, mul_comm (α 1) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hp_gt1,
          add_zero]
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨h0, h1⟩).elim
    · intro β hβ hne
      obtain ⟨_, hm0, hm1⟩ := Finset.mem_filter.mp hβ
      exact ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ (hne (hβ_eq hm0 hm1 h0 h1)).elim
    · exact fun h ↦ (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hsupp, (frobeniusEquiv k p).symm.map_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    obtain ⟨hβs, hm0, hm1⟩ := Finset.mem_filter.mp hβ
    exact ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ (hsupp (hβ_eq hm0 hm1 h0 h1 ▸ hβs)).elim

/-- `cartierNablaRoot` vanishes on `0`. -/
@[simp]
theorem cartierNablaRoot_zero {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : cartierNablaRoot p (0 : MvPolynomial (Fin 2) k) = 0 := by
  ext α; simp

/-- Additivity of `cartierNablaRoot`. -/
theorem cartierNablaRoot_add {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (G H : MvPolynomial (Fin 2) k) :
    cartierNablaRoot p (G + H) = cartierNablaRoot p G + cartierNablaRoot p H := by
  ext α; simp

/-- Semilinear scalar compatibility of `cartierNablaRoot`. -/
theorem cartierNablaRoot_smul {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (c : k) (G : MvPolynomial (Fin 2) k) :
    cartierNablaRoot p (c • G) = (frobeniusEquiv k p).symm c • cartierNablaRoot p G := by
  ext α; simp

/-- Raising `cartierNablaRoot p G` to the `p`-th power recovers `cartierNabla p G`. -/
theorem cartierNablaRoot_pow_char {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (G : MvPolynomial (Fin 2) k) :
    (cartierNablaRoot p G) ^ p = cartierNabla p G := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : CharP (MvPolynomial (Fin 2) k) p := inferInstance
  ext α
  conv_lhs => rw [(cartierNablaRoot p G).as_sum, sum_pow_char p]
  simp_rw [monomial_pow, coeff_sum, coeff_monomial]
  rw [coeff_cartierNabla_eq]
  have hsmul_iff (γ : Fin 2 →₀ ℕ) : p • γ = α ↔ α 0 = p * γ 0 ∧ α 1 = p * γ 1 :=
    ⟨fun h ↦ ⟨by simpa using congrFun (congrArg DFunLike.coe h.symm) 0,
              by simpa using congrFun (congrArg DFunLike.coe h.symm) 1⟩,
     fun ⟨h0, h1⟩ ↦ by ext t; fin_cases t <;> simp [h0, h1]⟩
  split_ifs with hdvd
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdvd
    let γ₀ : Fin 2 →₀ ℕ := single 0 i + single 1 j
    have hγ₀ : p • γ₀ = α := (hsmul_iff γ₀).mpr ⟨by simp [γ₀, hi], by simp [γ₀, hj]⟩
    have hcoeff : ((cartierNablaRoot p G).coeff γ₀) ^ p =
        G.coeff (α + single 0 (p - 1) + single 1 (p - 1)) := by
      rw [coeff_cartierNablaRoot]
      change (frobeniusEquiv k p) ((frobeniusEquiv k p).symm _) = _
      rw [RingEquiv.apply_symm_apply]
      congr 1; ext t; fin_cases t <;> simp [γ₀, hi, hj, mul_comm]
    have huniq {γ : Fin 2 →₀ ℕ} (h : p • γ = α) : γ = γ₀ := by
      ext t; exact Nat.eq_of_mul_eq_mul_left hp_pos
        (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f t) (h.trans hγ₀.symm))
    by_cases hmem : γ₀ ∈ (cartierNablaRoot p G).support
    · rw [Finset.sum_eq_single γ₀]
      · exact (ite_eq_left_iff.mpr fun h ↦ (h hγ₀).elim).trans hcoeff
      · exact fun γ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (huniq h)).elim
      · exact fun h ↦ (h hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_pow (Fact.out : p.Prime).ne_zero] at hcoeff
      rw [← hcoeff]
      exact Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦ (hmem (huniq h ▸ hγ)).elim
  · refine Finset.sum_eq_zero fun γ _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    exact (hdvd ⟨⟨γ 0, ((hsmul_iff γ).mp h).1⟩, ⟨γ 1, ((hsmul_iff γ).mp h).2⟩⟩).elim

/-- `MvPolynomial.map` along a homomorphism of perfect fields of characteristic `p` commutes with
`cartierNablaRoot`. -/
theorem map_cartierNablaRoot {k k' : Type*} [Field k] [PerfectField k] [Field k']
    [PerfectField k'] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p]
    (f : k →+* k') (G : MvPolynomial (Fin 2) k) :
    map f (cartierNablaRoot p G) = cartierNablaRoot p (map f G) := by
  ext α
  rw [coeff_map, coeff_cartierNablaRoot, coeff_cartierNablaRoot, coeff_map]
  apply (frobeniusEquiv k' p).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ← map_pow, ← frobeniusEquiv_def,
    RingEquiv.apply_symm_apply]

end CartierNablaRoot

end MvPolynomial

namespace FunctionField.Cartier

open TauCeti Module KaehlerDifferential PaperLib.FunctionField
open scoped _root_.IntermediateField

section StohrVolochFormula

private lemma iterate_derivation_leibniz {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (δ : Derivation k F F) (n : ℕ) (a b : F) :
    δ^[n] (a * b) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : F) * δ^[i] a * δ^[n - i] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (i : ℕ) :
        δ ((n.choose i : F) * δ^[i] a * δ^[n - i] b) =
          (n.choose i : F) * δ^[i + 1] a * δ^[n - i] b +
            (n.choose i : F) * δ^[i] a * δ^[n - i + 1] b := by
      rw [mul_assoc, ← nsmul_eq_mul (n.choose i), map_nsmul, nsmul_eq_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        ← Function.iterate_succ_apply' δ i a, ← Function.iterate_succ_apply' δ (n - i) b]
      ring
    rw [Function.iterate_succ_apply', ih, map_sum, Finset.sum_congr rfl fun i _ ↦ hstep i,
      Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i ↦ (n.choose i : F) * δ^[i + 1] a * δ^[n - i] b) n,
      Finset.sum_range_succ' (fun i ↦ (n.choose i : F) * δ^[i] a * δ^[n - i + 1] b) n]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, Function.iterate_zero, id_eq]
    rw [show ∀ x y z w : F, (x + y) + (z + w) = ((x + z) + w) + y from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_add_distrib]
    refine congrArg (fun s ↦ (s + a * δ^[n + 1] b) + δ^[n + 1] a * b)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hi' : i < n := Finset.mem_range.mp hi
    rw [show n - (i + 1) + 1 = n - i by omega, show n + 1 - (i + 1) = n - i by omega,
      Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma adjoinRoot_X_pow_charP {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    CharP (AdjoinRoot (Polynomial.X ^ p : Polynomial F)) p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [charP_iff]; intro n
  have hcast : (n : AdjoinRoot (Polynomial.X ^ p : Polynomial F)) =
      AdjoinRoot.mk (Polynomial.X ^ p) (Polynomial.C (n : F)) := by
    rw [← map_natCast (AdjoinRoot.of (Polynomial.X ^ p : Polynomial F)) n]; rfl
  rw [hcast, AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff]
  exact ⟨fun h ↦ by simpa [CharP.cast_eq_zero_iff F p] using h 0 hp_pos,
    fun hn d _ ↦ by simp [(CharP.cast_eq_zero_iff F p n).mpr hn]⟩

private lemma adjoinRoot_root_X_pow_eq_zero {F : Type*} [CommRing F] (p : ℕ) :
    (AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)) ^ p = 0 := by
  simpa using AdjoinRoot.isRoot_root (Polynomial.X ^ p : Polynomial F)

private def truncatedTaylorHom {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] :
    F →ₐ[k] AdjoinRoot (Polynomial.X ^ p : Polynomial F) :=
  let E := AdjoinRoot (Polynomial.X ^ p : Polynomial F)
  let ε : E := AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)
  let δ := derivativeOfSeparating hx
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hε_pow (m : ℕ) (hm : p ≤ m) : ε ^ m = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, adjoinRoot_root_X_pow_eq_zero p, zero_mul]
  have hfac_ne : ∀ i < p, ((Nat.factorial i : ℕ) : F) ≠ 0 := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((i + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
      exact mul_ne_zero hne (ih (Nat.lt_of_succ_lt hi))
  { toFun z := ∑ i ∈ Finset.range p,
      algebraMap F E (((Nat.factorial i : ℕ) : F)⁻¹ * δ^[i] z) * ε ^ i
    map_one' := by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range
        (Nat.sub_add_cancel hp_pos).symm, Finset.sum_range_succ']
      simp [Function.iterate_succ_apply, δ.map_one_eq_zero]
    map_mul' a b := by
      classical
      let f : ℕ × ℕ → E := fun ij ↦
        algebraMap F E (((Nat.factorial ij.1 : ℕ) : F)⁻¹ * ((Nat.factorial ij.2 : ℕ) : F)⁻¹ *
          (δ^[ij.1] a * δ^[ij.2] b)) * ε ^ (ij.1 + ij.2)
      have hterm :
          (∑ i ∈ Finset.range p,
              algebraMap F E (((Nat.factorial i : ℕ) : F)⁻¹ * δ^[i] a) * ε ^ i) *
            (∑ j ∈ Finset.range p,
              algebraMap F E (((Nat.factorial j : ℕ) : F)⁻¹ * δ^[j] b) * ε ^ j) =
          ∑ ij ∈ Finset.range p ×ˢ Finset.range p, f ij := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        dsimp only [f]; simp only [pow_add, map_mul]; ring
      rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.range p ×ˢ Finset.range p)
        (fun ij ↦ ij.1 + ij.2 < p)]
      have hhi : ∑ ij ∈ (Finset.range p ×ˢ Finset.range p).filter
          (fun ij ↦ ¬ ij.1 + ij.2 < p), f ij = 0 :=
        Finset.sum_eq_zero fun ij hij ↦ by
          simp only [f, hε_pow _ (Nat.le_of_not_lt (Finset.mem_filter.mp hij).2), mul_zero]
      have hfilt : (Finset.range p ×ˢ Finset.range p).filter (fun ij ↦ ij.1 + ij.2 < p) =
          (Finset.range p).biUnion fun n ↦
            (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
          Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨fun ⟨_, hij⟩ ↦ ⟨i + j, hij, rfl⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨by omega, by omega⟩, h ▸ hn⟩⟩
      rw [hhi, add_zero, hfilt, Finset.sum_biUnion fun n _ m _ hnm ↦
        Finset.disjoint_left.mpr fun ⟨i, j⟩ hxn hxm ↦
          hnm ((Finset.HasAntidiagonal.mem_antidiagonal.mp hxn).symm.trans
            (Finset.HasAntidiagonal.mem_antidiagonal.mp hxm))]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_lt : n < p := Finset.mem_range.mp hn
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f (i, j)) n,
        iterate_derivation_leibniz δ n a b, Finset.mul_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : (n.choose i : F) * ((Nat.factorial i : ℕ) : F) *
          ((Nat.factorial (n - i) : ℕ) : F) = ((Nat.factorial n : ℕ) : F) := by
        simpa only [← Nat.cast_mul] using
          congrArg (Nat.cast : ℕ → F) (Nat.choose_mul_factorial_mul_factorial hi_le)
      have hinv : (((Nat.factorial i : ℕ) : F)⁻¹ * ((Nat.factorial (n - i) : ℕ) : F)⁻¹) =
          ((Nat.factorial n : ℕ) : F)⁻¹ * (n.choose i : F) := by
        have h1 := hfac_ne i (lt_of_le_of_lt hi_le hn_lt)
        have h2 := hfac_ne (n - i) (lt_of_le_of_lt (Nat.sub_le n i) hn_lt)
        have h3 := hfac_ne n hn_lt
        field_simp [h1, h2, h3]; rw [← hcast]; ring
      simp only [f, hinv, Nat.add_sub_of_le hi_le]
      congr 1; congr 1; ring
    map_zero' := Finset.sum_eq_zero fun i _ ↦ by
      have : ∀ m, δ^[m] 0 = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [this i, mul_zero, map_zero, zero_mul]
    map_add' a b := by
      have hadd : ∀ m, δ^[m] (a + b) = δ^[m] a + δ^[m] b := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => simp [Function.iterate_succ_apply', ih]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hadd i, mul_add, map_add, add_mul]
    commutes' c := by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range
        (Nat.sub_add_cancel hp_pos).symm, Finset.sum_range_succ']
      have hc0 : ∀ m, δ^[m + 1] (algebraMap k F c) = 0 := fun m ↦ by
        rw [Function.iterate_succ_apply, δ.map_algebraMap]
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
      simp only [hc0, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id_eq, pow_zero,
        mul_one, ← IsScalarTower.algebraMap_apply k F E]
      rfl }

private lemma truncatedTaylorHom_x {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] :
    truncatedTaylorHom p hx x =
      algebraMap F (AdjoinRoot (Polynomial.X ^ p : Polynomial F)) x +
        AdjoinRoot.root (Polynomial.X ^ p : Polynomial F) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hval : truncatedTaylorHom p hx x = ∑ i ∈ Finset.range p,
      algebraMap F (AdjoinRoot (Polynomial.X ^ p : Polynomial F))
        (((Nat.factorial i : ℕ) : F)⁻¹ * (derivativeOfSeparating hx)^[i] x) *
        (AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)) ^ i := rfl
  rw [hval, show Finset.range p = Finset.range ((p - 2) + 1 + 1) from congrArg Finset.range
    (by omega), Finset.sum_range_succ', Finset.sum_range_succ']
  have h2 : ∀ m, (derivativeOfSeparating hx)^[m + 2] x = 0 := fun m ↦ by
    rw [show m + 2 = (m + 1) + 1 from rfl, Function.iterate_succ_apply, derivativeOfSeparating_self]
    induction m with
    | zero => exact (derivativeOfSeparating hx).map_one_eq_zero
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  simp only [h2, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Function.iterate_zero, Function.iterate_one, id_eq, pow_zero, pow_one, mul_one,
    derivativeOfSeparating_self, map_one]
  rw [add_comm]

private lemma truncatedTaylorHom_pow_char {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (u : F) :
    truncatedTaylorHom p hx (u ^ p) =
      algebraMap F (AdjoinRoot (Polynomial.X ^ p : Polynomial F)) (u ^ p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hval : truncatedTaylorHom p hx (u ^ p) = ∑ i ∈ Finset.range p,
      algebraMap F (AdjoinRoot (Polynomial.X ^ p : Polynomial F))
        (((Nat.factorial i : ℕ) : F)⁻¹ * (derivativeOfSeparating hx)^[i] (u ^ p)) *
        (AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)) ^ i := rfl
  rw [hval, show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range
    (Nat.sub_add_cancel hp_pos).symm, Finset.sum_range_succ']
  have hdu : ∀ m, (derivativeOfSeparating hx)^[m + 1] (u ^ p) = 0 := fun m ↦ by
    rw [Function.iterate_succ_apply, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero, zero_smul]
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  simp only [hdu, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id_eq, pow_zero,
    mul_one]

private lemma truncatedTaylorHom_sub_algebraMap_pow_char {k F : Type*} [Field k] [Field F]
    [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP F p] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (y : F) :
    (truncatedTaylorHom p hx y -
      algebraMap F (AdjoinRoot (Polynomial.X ^ p : Polynomial F)) y) ^ p = 0 := by
  let E := AdjoinRoot (Polynomial.X ^ p : Polynomial F)
  let ε : E := AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hval : truncatedTaylorHom p hx y = ∑ i ∈ Finset.range p,
      algebraMap F E (((Nat.factorial i : ℕ) : F)⁻¹ * (derivativeOfSeparating hx)^[i] y) *
        ε ^ i := rfl
  have hdiff : truncatedTaylorHom p hx y - algebraMap F E y =
      ε * ∑ i ∈ Finset.range (p - 1),
        algebraMap F E (((Nat.factorial (i + 1) : ℕ) : F)⁻¹ *
          (derivativeOfSeparating hx)^[i + 1] y) * ε ^ i := by
    rw [hval, show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range
      (Nat.sub_add_cancel hp_pos).symm, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id_eq,
      pow_zero, mul_one, add_sub_cancel_right]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  rw [hdiff, mul_pow, adjoinRoot_root_X_pow_eq_zero p, zero_mul]

private lemma polynomial_derivative_aeval {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]
    (a b : E) (M : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (MvPolynomial.aeval
        ![Polynomial.C a, Polynomial.C b + Polynomial.X] M) =
      MvPolynomial.aeval ![Polynomial.C a, Polynomial.C b + Polynomial.X]
        (MvPolynomial.pderiv 1 M) := by
  induction M using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB => simp [hA, hB]
  | mul_X A i hA =>
    rw [map_mul, Polynomial.derivative_mul, hA, MvPolynomial.pderiv_mul]
    fin_cases i <;> simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

private lemma polynomial_eval_aeval_vecCons {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]
    (a b η : E) (M : MvPolynomial (Fin 2) k) :
    (MvPolynomial.aeval ![Polynomial.C a, Polynomial.C b + Polynomial.X] M).eval η =
      MvPolynomial.aeval ![a, b + η] M := by
  induction M using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB => simp [Polynomial.eval_add, hA, hB]
  | mul_X A i hA => fin_cases i <;> simp [Polynomial.eval_mul, hA]

private lemma aeval_vec_comp {k F E : Type*} [CommRing k] [CommRing F] [CommRing E] [Algebra k F]
    [Algebra k E] (τ : F →ₐ[k] E) (x y : F) (M : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval ![τ x, τ y] M = τ (MvPolynomial.aeval ![x, y] M) := by
  have hfun : ![τ x, τ y] = (fun i ↦ τ (![x, y] i)) := by ext i; fin_cases i <;> rfl
  rw [hfun, ← MvPolynomial.comp_aeval_apply]

private lemma coeff_shift_pred_eq_aeval_cartierNabla {k F : Type*} [Field k] [Field F]
    [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP F p] (x y : F) (G : MvPolynomial (Fin 2) k) :
    (MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)]
        (MvPolynomial.map (algebraMap k F) G) : MvPolynomial (Fin 2) F).coeff
        (Finsupp.single (0 : Fin 2) (p - 1) + Finsupp.single (1 : Fin 2) (p - 1)) =
      MvPolynomial.aeval ![x, y] (MvPolynomial.cartierNabla p G) := by
  have hstep (i : Fin 2) (N : MvPolynomial (Fin 2) F) :
      MvPolynomial.pderiv i (MvPolynomial.aeval
        ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)] N) =
        MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)] (MvPolynomial.pderiv i N) := by
    induction N using MvPolynomial.induction_on with
    | C c => simp
    | add A B hA hB => simp only [map_add, hA, hB]
    | mul_X A j hA =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hA, map_add, map_mul, map_mul]
      fin_cases i <;> fin_cases j <;> simp
  have hiter (i : Fin 2) (n : ℕ) (N : MvPolynomial (Fin 2) F) :
      (MvPolynomial.pderiv i)^[n] (MvPolynomial.aeval
        ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)] N) =
        MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)] ((MvPolynomial.pderiv i)^[n] N) := by
    induction n generalizing N with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hstep, ih, ← Function.iterate_succ_apply]
  have h0 := MvPolynomial.coeff_cartierNabla_eq p
    (MvPolynomial.aeval ![MvPolynomial.C x + MvPolynomial.X (0 : Fin 2),
      MvPolynomial.C y + MvPolynomial.X (1 : Fin 2)] (MvPolynomial.map (algebraMap k F) G)) 0
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨dvd_zero p, dvd_zero p⟩).elim, zero_add] at h0
  rw [← h0, MvPolynomial.cartierNabla_apply, hiter, hiter, ← MvPolynomial.cartierNabla_apply,
    ← MvPolynomial.map_cartierNabla, ← MvPolynomial.constantCoeff_eq]
  induction MvPolynomial.cartierNabla p G using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB =>
    rw [map_add, map_add, map_add, hA, hB, ← map_add]
  | mul_X A i hA =>
    rw [map_mul, map_mul, map_mul, hA, map_mul]
    fin_cases i <;>
      simp [MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X]

private lemma coeff_pLHS_eq {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] (x y : F)
    (c : Fin p → F) :
    (∑ s : Fin p, Polynomial.C (y ^ p * c s ^ p) * (Polynomial.C x + Polynomial.X) ^ (s : ℕ)).coeff
      (p - 1) = (c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ * y) ^ p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let sMax : Fin p := ⟨p - 1, Nat.sub_lt hp_pos one_pos⟩
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single sMax]
  · have hmon : (Polynomial.C x + Polynomial.X).Monic := by
      rw [add_comm]; exact Polynomial.monic_X_add_C x
    have hdeg : ((Polynomial.C x + Polynomial.X) ^ (sMax : ℕ)).natDegree = p - 1 := by
      rw [hmon.natDegree_pow (sMax : ℕ), add_comm, Polynomial.natDegree_X_add_C, mul_one]
    have hc1 : ((Polynomial.C x + Polynomial.X) ^ (sMax : ℕ)).coeff (p - 1) = 1 := by
      conv_lhs => arg 2; rw [← hdeg]
      rw [Polynomial.coeff_natDegree, (hmon.pow _).leadingCoeff]
    rw [hc1, mul_one, mul_pow, mul_comm]
  · intro s _ hs
    have hlt : (s : ℕ) < p - 1 :=
      lt_of_le_of_ne (Nat.le_sub_one_of_lt s.isLt) fun h ↦ hs (Fin.ext h)
    have hdeg_lt : ((Polynomial.C x + Polynomial.X) ^ (s : ℕ)).natDegree < p - 1 := calc
      _ ≤ (s : ℕ) * (Polynomial.C x + Polynomial.X).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (s : ℕ) * 1 := Nat.mul_le_mul_left _ (by rw [add_comm, Polynomial.natDegree_X_add_C])
      _ < p - 1 := by simpa using hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ sMax)).elim

private lemma coeff_psi_aeval_eq_mk {F : Type*} [Field F] (p : ℕ)
    (G_shift : MvPolynomial (Fin 2) F) :
    let E := AdjoinRoot (Polynomial.X ^ p : Polynomial F)
    let ε : E := AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)
    let ψ : MvPolynomial (Fin 2) F →ₐ[F] Polynomial E :=
      MvPolynomial.aeval ![Polynomial.C ε, Polynomial.X]
    (ψ G_shift).coeff (p - 1) = AdjoinRoot.mk (Polynomial.X ^ p)
      (∑ a ∈ Finset.range p,
        Polynomial.C (G_shift.coeff (Finsupp.single 0 a + Finsupp.single 1 (p - 1))) *
          Polynomial.X ^ a) := by
  classical
  intro E ε ψ
  have hε_pow (m : ℕ) (hm : p ≤ m) : ε ^ m = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, adjoinRoot_root_X_pow_eq_zero p, zero_mul]
  conv_lhs => rw [G_shift.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hterm (α : Fin 2 →₀ ℕ) :
      (Polynomial.lcoeff E (p - 1)) (ψ (MvPolynomial.monomial α (G_shift.coeff α))) =
        if α 1 = p - 1 ∧ α 0 < p then algebraMap F E (G_shift.coeff α) * ε ^ (α 0) else 0 := by
    rw [Polynomial.lcoeff_apply, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
      Finsupp.prod, map_prod]
    have hprod : ∏ i ∈ α.support, ψ (MvPolynomial.X i ^ α i) =
        Polynomial.C (ε ^ (α 0)) * Polynomial.X ^ (α 1) := by
      rw [Finset.prod_subset (Finset.subset_univ α.support)
          (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]),
        Fin.prod_univ_two]
      simp [ψ]
    rw [hprod, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : α 1 = p - 1
    · by_cases h0 : α 0 < p <;> simp [h1, h0, fun h : ¬ α 0 < p ↦ hε_pow _ (Nat.le_of_not_lt h)]
    · simp [h1, Ne.symm h1]
  simp_rw [hterm]
  have hpRHS_mk : AdjoinRoot.mk (Polynomial.X ^ p)
      (∑ a ∈ Finset.range p,
        Polynomial.C (G_shift.coeff (Finsupp.single 0 a + Finsupp.single 1 (p - 1))) *
          Polynomial.X ^ a) =
      ∑ a ∈ (Finset.range p).filter
          (fun a ↦ Finsupp.single 0 a + Finsupp.single 1 (p - 1) ∈ G_shift.support),
        algebraMap F E (G_shift.coeff (Finsupp.single 0 a + Finsupp.single 1 (p - 1))) *
          ε ^ a := by
    simp only [map_sum, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
    rw [Finset.sum_filter]
    exact (Finset.sum_congr rfl fun a _ ↦ by
      split_ifs with ha
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp ha, map_zero, zero_mul]).symm
  rw [hpRHS_mk, ← Finset.sum_filter]
  refine Finset.sum_bij (fun α _ ↦ α 0)
    (fun α hα ↦ by
      have hα' := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hα'.2.2, ?_⟩
      convert hα'.1 using 1; ext t; fin_cases t <;> simp [hα'.2.1])
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      ext t; fin_cases t
      · exact heq
      · exact (Finset.mem_filter.mp hα₁).2.1.trans (Finset.mem_filter.mp hα₂).2.1.symm)
    (fun a ha ↦ ⟨Finsupp.single 0 a + Finsupp.single 1 (p - 1),
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,
        by simp [Finset.mem_range.mp (Finset.mem_filter.mp ha).1]⟩, by simp⟩)
    (fun α hα ↦ by
      have h1 := (Finset.mem_filter.mp hα).2.1
      have hαeq : Finsupp.single 0 (α 0) + Finsupp.single 1 (p - 1) = α := by
        ext t; fin_cases t <;> simp [h1]
      rw [hαeq])

/-- **Companion `p`-th power identity for Stöhr–Voloch's formula**:
`(φ_{p-1} * ∂₁P(x, y))^p = (∇(P^{p-1} H))(x, y)` without needing `cartierNablaRoot`. -/
theorem separatingPBasisCoeff_pred_mul_pderiv_pow_char {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (y : F)
    (P H : MvPolynomial (Fin 2) k) (hP : MvPolynomial.aeval ![x, y] P = 0)
    (hPy : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ≠ 0) :
    (separatingPBasisCoeff hF p (x := x)
        (MvPolynomial.aeval ![x, y] H / MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P))
        ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ *
        MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) ^ p =
      MvPolynomial.aeval ![x, y] (MvPolynomial.cartierNabla p (P ^ (p - 1) * H)) := by
  classical
  have : CharP F p := charP_of_injective_algebraMap' k p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let E := AdjoinRoot (Polynomial.X ^ p : Polynomial F)
  let _ : CharP E p := adjoinRoot_X_pow_charP p
  let _ : Nontrivial E := AdjoinRoot.nontrivial _ (by simp [hp_pos.ne'])
  let ε : E := AdjoinRoot.root (Polynomial.X ^ p : Polynomial F)
  let τ := truncatedTaylorHom p hx
  let η : E := τ y - algebraMap F E y
  have hη : η ^ p = 0 := truncatedTaylorHom_sub_algebraMap_pow_char p hx y
  let g : Fin 2 → Polynomial E := ![Polynomial.C (algebraMap F E x + ε),
    Polynomial.C (algebraMap F E y) + Polynomial.X]
  let Q : Polynomial E := MvPolynomial.aeval g P
  let K : Polynomial E := MvPolynomial.aeval g H
  have hQη : Q.eval η = 0 := by
    rw [polynomial_eval_aeval_vecCons, show algebraMap F E y + η = τ y by dsimp [η]; ring,
      ← truncatedTaylorHom_x p hx, aeval_vec_comp, hP, map_zero]
  obtain ⟨S, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hQη
  have hSη : S.eval η = τ (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) := by
    have hd := congrArg Polynomial.derivative hQ_eq
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hde := congrArg (Polynomial.eval η) hd
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, polynomial_derivative_aeval,
      polynomial_eval_aeval_vecCons, show algebraMap F E y + η = τ y by dsimp [η]; ring,
      ← truncatedTaylorHom_x p hx, aeval_vec_comp] at hde
    exact hde.symm
  obtain ⟨W, hSK_eq⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show (S ^ (p - 1) * K - Polynomial.C ((S ^ (p - 1) * K).eval η)).IsRoot η by simp)
  have hSK_eq' : S ^ (p - 1) * K =
      Polynomial.C (S.eval η ^ (p - 1) * K.eval η) + (Polynomial.X - Polynomial.C η) * W := by
    rw [← hSK_eq, Polynomial.eval_mul, Polynomial.eval_pow]; ring
  have hpow : (Polynomial.X - Polynomial.C η) ^ (p - 1) * (Polynomial.X - Polynomial.C η) =
      (Polynomial.X - Polynomial.C η) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp_pos]
  have hQPK : Q ^ (p - 1) * K =
      Polynomial.C (S.eval η ^ (p - 1) * K.eval η) * (Polynomial.X - Polynomial.C η) ^ (p - 1) +
        Polynomial.X ^ p * W := by
    calc Q ^ (p - 1) * K
        = (Polynomial.X - Polynomial.C η) ^ (p - 1) * (S ^ (p - 1) * K) := by
          rw [hQ_eq, mul_pow, mul_assoc]
      _ = Polynomial.C (S.eval η ^ (p - 1) * K.eval η) *
            (Polynomial.X - Polynomial.C η) ^ (p - 1) +
          ((Polynomial.X - Polynomial.C η) ^ (p - 1) * (Polynomial.X - Polynomial.C η)) * W := by
          rw [hSK_eq']; ring
      _ = _ := by
          rw [hpow, sub_pow_char (Polynomial.X) (Polynomial.C η) (p := p), ← Polynomial.C_pow,
            hη, map_zero, sub_zero]
  have hcoeff_rhs : (Q ^ (p - 1) * K).coeff (p - 1) = S.eval η ^ (p - 1) * K.eval η := by
    rw [hQPK, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul' W p (p - 1),
      ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim, add_zero]
    have hmon : ((Polynomial.X - Polynomial.C η) ^ (p - 1)).Monic :=
      (Polynomial.monic_X_sub_C η).pow (p - 1)
    have hdeg : ((Polynomial.X - Polynomial.C η) ^ (p - 1)).natDegree = p - 1 := by
      rw [(Polynomial.monic_X_sub_C η).natDegree_pow (p - 1), Polynomial.natDegree_X_sub_C, mul_one]
    have hc1 : ((Polynomial.X - Polynomial.C η) ^ (p - 1)).coeff (p - 1) = 1 := by
      conv_lhs => arg 2; rw [← hdeg]
      rw [Polynomial.coeff_natDegree, hmon.leadingCoeff]
    rw [hc1, mul_one]
  let f : F := MvPolynomial.aeval ![x, y] H /
    MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)
  have hSE_val : S.eval η ^ (p - 1) * K.eval η =
      τ f * algebraMap F E (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ^ p) := by
    have hKη : K.eval η = τ f * τ (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) := by
      rw [polynomial_eval_aeval_vecCons, show algebraMap F E y + η = τ y by dsimp [η]; ring,
        ← truncatedTaylorHom_x p hx, aeval_vec_comp, ← map_mul, div_mul_cancel₀ _ hPy]
    rw [hSη, hKη, show τ (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) ^ (p - 1) *
        (τ f * τ (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P))) =
      τ f * τ (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) ^ ((p - 1) + 1) by
        rw [pow_succ]; ring, Nat.sub_add_cancel hp_pos, ← map_pow, truncatedTaylorHom_pow_char]
  let pLHS : Polynomial F := ∑ s : Fin p,
    Polynomial.C (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ^ p *
      (separatingPBasisCoeff hF p (x := x) f s) ^ p) * (Polynomial.C x + Polynomial.X) ^ (s : ℕ)
  have hLHS_mk : τ f * algebraMap F E (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ^ p) =
      AdjoinRoot.mk (Polynomial.X ^ p) pLHS := by
    have hφ_sum : τ f = ∑ s : Fin p,
        algebraMap F E ((separatingPBasisCoeff hF p (x := x) f s) ^ p) *
          (algebraMap F E x + ε) ^ (s : ℕ) := by
      conv_lhs => rw [← sum_separatingPBasisCoeff_pow_mul_eq hF p (x := x) f]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [map_mul, truncatedTaylorHom_pow_char, map_pow τ, truncatedTaylorHom_x, map_pow]
    rw [hφ_sum, Finset.sum_mul]
    simp only [pLHS, map_sum, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, map_pow,
      map_add, AdjoinRoot.mk_X]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [ε]; ring
  let G_shift : MvPolynomial (Fin 2) F := MvPolynomial.aeval
    ![MvPolynomial.C x + MvPolynomial.X 0, MvPolynomial.C y + MvPolynomial.X 1]
    (MvPolynomial.map (algebraMap k F) (P ^ (p - 1) * H))
  have hG_eq : Q ^ (p - 1) * K =
      (MvPolynomial.aeval ![Polynomial.C ε, Polynomial.X]) G_shift := by
    change (MvPolynomial.aeval g P) ^ (p - 1) * MvPolynomial.aeval g H = _
    rw [← map_pow, ← map_mul]
    dsimp only [G_shift]
    induction (P ^ (p - 1) * H) using MvPolynomial.induction_on with
    | C c => simp [← IsScalarTower.algebraMap_apply k F (Polynomial E)]
    | add A B hA hB => simp [hA, hB]
    | mul_X A i hA =>
      rw [map_mul, map_mul, map_mul, hA]
      fin_cases i
      · simp [g, Polynomial.C_add, add_comm]
      · simp [g, add_comm]
  let pRHS : Polynomial F := ∑ a ∈ Finset.range p,
    Polynomial.C (G_shift.coeff (Finsupp.single 0 a + Finsupp.single 1 (p - 1))) *
      Polynomial.X ^ a
  have hmk_eq : AdjoinRoot.mk (Polynomial.X ^ p) pLHS = AdjoinRoot.mk (Polynomial.X ^ p) pRHS := by
    rw [← hLHS_mk, ← coeff_psi_aeval_eq_mk p G_shift, ← hG_eq, ← hSE_val, hcoeff_rhs]
  have hcoeff_eq : pLHS.coeff (p - 1) = pRHS.coeff (p - 1) := by
    have h0 := Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp hmk_eq)
      (p - 1) (Nat.sub_lt hp_pos one_pos)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h0
  have hpRHS_coeff : pRHS.coeff (p - 1) =
      G_shift.coeff (Finsupp.single 0 (p - 1) + Finsupp.single 1 (p - 1)) := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (p - 1)]
    · simp
    · exact fun a _ ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h.symm).elim
    · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.sub_lt hp_pos one_pos))).elim
  rw [← coeff_pLHS_eq p x (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P))
      (separatingPBasisCoeff hF p (x := x) f), hcoeff_eq, hpRHS_coeff]
  dsimp only [G_shift]
  exact coeff_shift_pred_eq_aeval_cartierNabla p x y (P ^ (p - 1) * H)

/-- **Stöhr–Voloch formula (`Theorem 1.1`) on Kähler differentials**: for `P(x, y) = 0` with
`∂₁P(x, y) ≠ 0` and separating `x`,
`C((H(x, y) / ∂₁P(x, y)) • dx) = ((∇(P^{p-1} H))^{1/p}(x, y) / ∂₁P(x, y)) • dx`. -/
theorem kaehlerCartier_aeval_div_pderiv_eq {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (p : ℕ)
    [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (y : F) (P H : MvPolynomial (Fin 2) k) (hP : MvPolynomial.aeval ![x, y] P = 0)
    (hPy : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ≠ 0) :
    kaehlerCartier hF hex p
        ((MvPolynomial.aeval ![x, y] H /
            MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) • D k F x) =
      ((MvPolynomial.aeval ![x, y] (MvPolynomial.cartierNablaRoot p (P ^ (p - 1) * H)) /
          MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) • D k F x) := by
  have : CharP F p := charP_of_injective_algebraMap' k p
  rw [kaehlerCartier_smul_D_ofSeparating hF hex p hx]
  congr 1; rw [eq_div_iff hPy]; apply (frobenius F p).injective
  rw [frobenius_def, frobenius_def, separatingPBasisCoeff_pred_mul_pderiv_pow_char hF p hx y P H
    hP hPy, ← MvPolynomial.cartierNablaRoot_pow_char p (P ^ (p - 1) * H), map_pow]

/-- **Rational lift of the Stöhr–Voloch formula**: for `H = A / B` with `B(x, y) ≠ 0`,
`C(((A / B) / ∂₁P) • dx) = (((∇(P^{p-1} A B^{p-1}))^{1/p} / B) / ∂₁P) • dx`. -/
theorem kaehlerCartier_div_aeval_div_pderiv_eq {k F : Type*} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (p : ℕ)
    [Fact p.Prime] [CharP k p] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (y : F) (P A B : MvPolynomial (Fin 2) k) (hP : MvPolynomial.aeval ![x, y] P = 0)
    (hPy : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ≠ 0)
    (hB : MvPolynomial.aeval ![x, y] B ≠ 0) :
    kaehlerCartier hF hex p
        (((MvPolynomial.aeval ![x, y] A / MvPolynomial.aeval ![x, y] B) /
            MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) • D k F x) =
      (((MvPolynomial.aeval ![x, y]
              (MvPolynomial.cartierNablaRoot p (P ^ (p - 1) * A * B ^ (p - 1))) /
            MvPolynomial.aeval ![x, y] B) /
          MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) • D k F x) := by
  have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hrewrite :
      (MvPolynomial.aeval ![x, y] A / MvPolynomial.aeval ![x, y] B) /
          MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) =
        (MvPolynomial.aeval ![x, y] B)⁻¹ ^ p *
          (MvPolynomial.aeval ![x, y] (A * B ^ (p - 1)) /
            MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) := by
    rw [map_mul, map_pow, inv_pow]; field_simp [hB, hPy]
    rw [mul_assoc, ← pow_succ', hp_eq]
  rw [hrewrite, mul_smul, kaehlerCartier_pow_smul,
    kaehlerCartier_aeval_div_pderiv_eq hF hex p hx y P (A * B ^ (p - 1)) hP hPy,
    smul_smul, ← mul_assoc (P ^ (p - 1)) A (B ^ (p - 1))]
  congr 1; field_simp [hB, hPy]

/-- **Stöhr–Voloch formula on Weil differentials**:
`C((H(x, y) / ∂₁P(x, y)) · dx) = ((∇(P^{p-1} H))^{1/p}(x, y) / ∂₁P(x, y)) · dx`. -/
theorem weilCartier_aeval_div_pderiv_eq {k F : Type*} [Field k] [PerfectField k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (y : F)
    (P H : MvPolynomial (Fin 2) k) (hP : MvPolynomial.aeval ![x, y] P = 0)
    (hPy : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ≠ 0) :
    weilCartier p (weilDifferentialSpaceMul hF
        (MvPolynomial.aeval ![x, y] H / MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P))
        (weilDifferentialOfSeparating hF hx)) =
      weilDifferentialSpaceMul hF
        (MvPolynomial.aeval ![x, y] (MvPolynomial.cartierNablaRoot p (P ^ (p - 1) * H)) /
          MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P))
        (weilDifferentialOfSeparating hF hx) := by
  have : CharP F p := charP_of_injective_algebraMap' k p
  rw [weilCartier_weilDifferentialSpaceMul_weilDifferentialOfSeparating]
  refine congrArg (fun z ↦ weilDifferentialSpaceMul hF z (weilDifferentialOfSeparating hF hx)) ?_
  rw [eq_div_iff hPy]; apply (frobenius F p).injective
  rw [frobenius_def, frobenius_def, separatingPBasisCoeff_pred_mul_pderiv_pow_char hF p hx y P H
    hP hPy, ← MvPolynomial.cartierNablaRoot_pow_char p (P ^ (p - 1) * H), map_pow]

end StohrVolochFormula

end FunctionField.Cartier

section Witnesses

namespace MvPolynomial

open Finsupp

private lemma coeff_aeval_X0_mul_X1_pow {R : Type*} [CommSemiring R] (q : Polynomial R)
    (k a b : ℕ) :
    (Polynomial.aeval (X (0 : Fin 2)) q * X 1 ^ k).coeff (single 0 a + single 1 b) =
      if k = b then q.coeff a else 0 := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    rw [Polynomial.aeval_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq₁, hq₂,
      Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, mul_assoc, coeff_C_mul, X_pow_eq_monomial,
      X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    simp only [mul_ite, mul_one, mul_zero]
    by_cases hkb : k = b <;> by_cases hma : m = a
    · subst hkb hma; simp
    · simp only [hkb, ↓reduceIte, ite_eq_right_iff, hma]
      exact fun h ↦ (hma (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)).elim
    · simp only [hkb, ↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ (hkb (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)).elim
    · simp only [hkb, ↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ (hkb (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)).elim

private lemma zmod5_witness_coeff (i j : ℕ) :
    ((X (1 : Fin 2) ^ 3 - X 0 ^ 4 - (1 : MvPolynomial (Fin 2) (ZMod 5))) ^ 4).coeff
        (single 0 (i * 5 + 4) + single 1 (j * 5 + 4)) =
      if i = 0 ∧ j = 1 then 1 else 0 := by
  let A : Polynomial (ZMod 5) := Polynomial.X ^ 4 + 1
  have hA : (Polynomial.aeval (X (0 : Fin 2)) A : MvPolynomial (Fin 2) (ZMod 5)) =
      X 0 ^ 4 + 1 := by simp [A]
  have h4M : (4 : MvPolynomial (Fin 2) (ZMod 5)) = -1 := by
    rw [show (4 : MvPolynomial (Fin 2) (ZMod 5)) = C (4 : ZMod 5) from rfl,
      show (4 : ZMod 5) = -1 from by decide, map_neg, map_one]
  have h6M : (6 : MvPolynomial (Fin 2) (ZMod 5)) = 1 := by
    rw [show (6 : MvPolynomial (Fin 2) (ZMod 5)) = C (6 : ZMod 5) from rfl,
      show (6 : ZMod 5) = 1 from by decide, map_one]
  have hpow4 : ∀ u v : MvPolynomial (Fin 2) (ZMod 5),
      (u - v) ^ 4 = u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 := fun u v ↦ by
    calc (u - v) ^ 4 = u ^ 4 - 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4 := by
          ring
      _ = _ := by rw [h4M, h6M]; ring
  let X₀ : MvPolynomial (Fin 2) (ZMod 5) := X 0
  let X₁ : MvPolynomial (Fin 2) (ZMod 5) := X 1
  have hP4 : (X₁ ^ 3 - X₀ ^ 4 - 1) ^ 4 =
      Polynomial.aeval X₀ (1 : Polynomial (ZMod 5)) * X₁ ^ 12 +
        Polynomial.aeval X₀ A * X₁ ^ 9 + Polynomial.aeval X₀ (A ^ 2) * X₁ ^ 6 +
        Polynomial.aeval X₀ (A ^ 3) * X₁ ^ 3 +
        Polynomial.aeval X₀ (A ^ 4) * X₁ ^ 0 := by
    rw [sub_sub, hpow4 (X₁ ^ 3) (X₀ ^ 4 + 1)]
    simp only [X₀, X₁, map_pow, map_one, hA, one_mul, pow_zero, mul_one]; ring
  change ((X₁ ^ 3 - X₀ ^ 4 - 1) ^ 4).coeff (single 0 (i * 5 + 4) + single 1 (j * 5 + 4)) = _
  rw [hP4]
  dsimp only [X₀, X₁]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_aeval_X0_mul_X1_pow]
  simp only [show (12 : ℕ) ≠ j * 5 + 4 by omega, show (6 : ℕ) ≠ j * 5 + 4 by omega,
    show (3 : ℕ) ≠ j * 5 + 4 by omega, show (0 : ℕ) ≠ j * 5 + 4 by omega,
    ↓reduceIte, zero_add, add_zero]
  by_cases hj : j = 1
  · subst hj
    simp only [show (9 : ℕ) = 1 * 5 + 4 by decide, ↓reduceIte, A]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj (by omega)), eq_comm, ite_eq_right_iff]
    exact fun ⟨_, h1⟩ ↦ (hj h1).elim

/-- **Non-trivial `ZMod 5` witness for `cartierNabla`**: for `P = Y^3 - X^4 - 1` over `ZMod 5`,
`cartierNabla 5 (P ^ 4) = Y ^ 5`. -/
theorem cartierNabla_zmod5_witness :
    cartierNabla 5 ((X (1 : Fin 2) ^ 3 - X 0 ^ 4 - (1 : MvPolynomial (Fin 2) (ZMod 5))) ^ 4) =
      X 1 ^ 5 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext α
  rw [coeff_cartierNabla_eq]
  conv_rhs => rw [X_pow_eq_monomial, coeff_monomial]
  split_ifs with hdvd hα hα
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdvd
    subst hα
    have hα_eq : single (1 : Fin 2) 5 + single 0 (5 - 1) + single 1 (5 - 1) =
        single 0 (0 * 5 + 4) + single 1 (1 * 5 + 4) := by ext t; fin_cases t <;> simp
    rw [hα_eq, zmod5_witness_coeff 0 1]; simp
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdvd
    have hi' : α 0 = i * 5 := hi.trans (mul_comm 5 i)
    have hj' : α 1 = j * 5 := hj.trans (mul_comm 5 j)
    have hα_eq : α + single 0 (5 - 1) + single 1 (5 - 1) =
        single 0 (i * 5 + 4) + single 1 (j * 5 + 4) := by
      ext t; fin_cases t <;> simp [hi', hj']
    rw [hα_eq, zmod5_witness_coeff i j, ite_eq_right_iff]
    exact fun ⟨h0, h1⟩ ↦ False.elim (hα (by ext t; fin_cases t <;> simp [hi', hj', h0, h1]))
  · exact (hdvd (by subst hα; exact ⟨by simp, by simp⟩)).elim
  · rfl

/-- **Non-trivial `ZMod 5` witness for `cartierNablaRoot`**: for `P = Y^3 - X^4 - 1` over `ZMod 5`,
`cartierNablaRoot 5 (P ^ 4) = Y`. -/
theorem cartierNablaRoot_zmod5_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    cartierNablaRoot 5
        ((X (1 : Fin 2) ^ 3 - X 0 ^ 4 - (1 : MvPolynomial (Fin 2) (ZMod 5))) ^ 4) =
      X 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext α
  rw [coeff_cartierNablaRoot, show (5 - 1 : ℕ) = 4 from rfl, zmod5_witness_coeff (α 0) (α 1),
    X, coeff_monomial]
  have hfrob : ∀ c : ZMod 5, (frobeniusEquiv (ZMod 5) 5).symm c = c := fun c ↦
    (frobeniusEquiv (ZMod 5) 5).injective (by
      rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ZMod.pow_card])
  rw [hfrob]
  have hiff : (α 0 = 0 ∧ α 1 = 1) ↔ single 1 1 = α :=
    ⟨fun ⟨h0, h1⟩ ↦ by ext t; fin_cases t <;> simp [h0, h1], fun h ↦ by rw [← h]; simp⟩
  by_cases h1 : α 0 = 0 ∧ α 1 = 1 <;> simp [h1, hiff.mp, mt hiff.mpr]

end MvPolynomial

namespace FunctionField.Cartier

open TauCeti Module KaehlerDifferential PaperLib.FunctionField
open scoped _root_.IntermediateField

private lemma coeff_X_pow_mul_eq_zero_of_lt {k : Type*} [CommRing k] (i : Fin 2) (m : ℕ)
    (Q : MvPolynomial (Fin 2) k) {α : Fin 2 →₀ ℕ} (hα : α i < m) :
    (MvPolynomial.X i ^ m * Q).coeff α = 0 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hs
  · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) hsum
    rw [← hs, Finsupp.add_apply, Finsupp.single_eq_same] at h1; omega
  · simp

private lemma pow_four_sub_sub_char5 {R : Type*} [CommRing R] [CharP R 5] (a b c : R) :
    (a - b - c) ^ 4 =
      (a - c) ^ 4 + (a - c) ^ 3 * b + (a - c) ^ 2 * b ^ 2 + (a - c) * b ^ 3 + b ^ 4 := by
  have h5 : (5 : R) = 0 := CharP.cast_eq_zero R 5
  calc (a - b - c) ^ 4
      = ((a - c) - b) ^ 4 := by ring
    _ = (a - c) ^ 4 - 4 * (a - c) ^ 3 * b + 6 * (a - c) ^ 2 * b ^ 2 -
          4 * (a - c) * b ^ 3 + b ^ 4 := by ring
    _ = _ := by
        linear_combination h5 * (-(a - c) ^ 3 * b + (a - c) ^ 2 * b ^ 2 - (a - c) * b ^ 3)

/-- **Non-trivial function-field Stöhr–Voloch witness**: on `y^5 - y = x^4` in characteristic `5`,
the Stöhr–Voloch formula evaluates `kaehlerCartier` on `(-x^4) • dx` to `(-1) • dx`. -/
theorem kaehlerCartier_artinSchreier_five_four_witness (k : Type*) [Field k] [PerfectField k]
    [CharP k 5] :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (¬ 5 ∣ 4) := ⟨by decide⟩
    let F := ArtinSchreierMonomial.FunctionField k 5 4
    let hF := ArtinSchreierMonomial.isFunctionField k 5 4
    let hex := ArtinSchreierMonomial.isIntegrallyClosedIn k 5 4
    let x : F := ArtinSchreierMonomial.genX k 5 4
    let y : F := ArtinSchreierMonomial.genY k 5 4
    let P : MvPolynomial (Fin 2) k :=
      MvPolynomial.X 1 ^ 5 - MvPolynomial.X 1 - MvPolynomial.X 0 ^ 4
    let H : MvPolynomial (Fin 2) k := MvPolynomial.X 0 ^ 4
    MvPolynomial.aeval ![x, y] P = 0 ∧
      MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) = -1 ∧
      kaehlerCartier hF hex 5
          ((MvPolynomial.aeval ![x, y] H /
              MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P)) • D k F x) =
        (-1 : F) • D k F x := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (¬ 5 ∣ 4) := ⟨by decide⟩
  let F := ArtinSchreierMonomial.FunctionField k 5 4
  let hF := ArtinSchreierMonomial.isFunctionField k 5 4
  let hex := ArtinSchreierMonomial.isIntegrallyClosedIn k 5 4
  let x : F := ArtinSchreierMonomial.genX k 5 4
  let y : F := ArtinSchreierMonomial.genY k 5 4
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 1 ^ 5 - MvPolynomial.X 1 - MvPolynomial.X 0 ^ 4
  let H : MvPolynomial (Fin 2) k := MvPolynomial.X 0 ^ 4
  have hP : MvPolynomial.aeval ![x, y] P = 0 := by
    simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rw [ArtinSchreierMonomial.genY_pow_sub_genY_eq, sub_self]
  have hdP : MvPolynomial.pderiv 1 P = -1 := by
    simp only [P, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero, mul_one]
    rw [CharP.cast_eq_zero, zero_mul, zero_sub]
  have hPy_eq : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) = -1 := by
    rw [hdP, map_neg, map_one]
  have hPy : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 P) ≠ 0 := by
    rw [hPy_eq]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨Pinf, hPinf, -, -⟩ := ArtinSchreierMonomial.existsUnique_restrict_eq_infty k 5 4
  have hord_x : Pinf.ord x = -5 := by
    change Pinf.ord (ArtinSchreierMonomial.genX k 5 4) = -5
    rw [ArtinSchreierMonomial.genX_def, Place.ord_algebraMap_restrict k (RatFunc k) Pinf RatFunc.X,
      ArtinSchreierMonomial.ramificationIdx_eq_of_restrict_eq_infty hPinf, hPinf,
      Place.ord_infty, RatFunc.intDegree_X]
    norm_num
  have hord_y : Pinf.ord y = -4 := by
    have heq := ArtinSchreierMonomial.genY_pow_sub_genY_eq k 5 4
    have hneg : Pinf.ord y < 0 := by
      by_contra hle
      have hmem : y ∈ Pinf.integers :=
        (Place.mem_integers_iff_ord_nonneg Pinf).mpr (le_of_not_gt hle)
      have hmem' : y ^ 5 - y ∈ Pinf.integers :=
        Pinf.integers.sub_mem (Pinf.integers.pow_mem hmem 5) hmem
      change ArtinSchreierMonomial.genY k 5 4 ^ 5 - ArtinSchreierMonomial.genY k 5 4 ∈
        Pinf.integers at hmem'
      rw [heq] at hmem'
      have hord4 := (Place.mem_integers_iff_ord_nonneg Pinf).mp hmem'
      change 0 ≤ Pinf.ord (x ^ 4) at hord4
      rw [Place.ord_pow, hord_x] at hord4; omega
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hneg; omega
    have hlt : Pinf.ord (y ^ 5) < Pinf.ord y := by rw [Place.ord_pow]; omega
    have hord_sub : Pinf.ord (y ^ 5 - y) = Pinf.ord (y ^ 5) := by
      rw [sub_eq_add_neg]
      refine (Place.ord_add_eq_min_of_ord_ne Pinf (pow_ne_zero 5 hy0) (neg_ne_zero.mpr hy0)
        (by rw [Place.ord_neg, Place.ord_pow]; omega)).trans ?_
      rw [Place.ord_neg, min_eq_left hlt.le]
    change Pinf.ord (ArtinSchreierMonomial.genY k 5 4 ^ 5 - ArtinSchreierMonomial.genY k 5 4) =
      Pinf.ord (y ^ 5) at hord_sub
    rw [heq, Place.ord_pow, Place.ord_pow] at hord_sub
    change (4 : ℤ) * Pinf.ord x = (5 : ℤ) * Pinf.ord y at hord_sub
    rw [hord_x] at hord_sub; omega
  have : CharP F 5 := charP_of_injective_algebraMap' k 5
  obtain ⟨hytr, hysep⟩ := Pinf.transcendental_and_isSeparable_adjoin_of_not_dvd_ord hF
    (by rw [hord_y, ringChar.eq F 5]; decide)
  have hDy : D k F y ≠ 0 := by let _ := hysep; exact D_ne_zero_of_separating hytr
  have hDx : D k F x ≠ 0 := by
    intro h0
    have heq := congrArg (D k F) (ArtinSchreierMonomial.genY_pow_sub_genY_eq k 5 4)
    rw [map_sub, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero,
      zero_smul, zero_sub, Derivation.leibniz_pow] at heq
    change -(D k F y) = (4 : ℕ) • x ^ 3 • D k F x at heq
    rw [h0, smul_zero, smul_zero, neg_eq_zero] at heq
    exact hDy heq
  have hxsep : Algebra.IsSeparable k⟮x⟯ F := (hF.isSeparable_adjoin_iff_D_ne_zero).mpr hDx
  have hxtr : Transcendental k x := transcendental_of_D_ne_zero hDx
  have hsv := kaehlerCartier_aeval_div_pderiv_eq hF hex 5 hxtr y P H hP hPy
  have hroot1 : MvPolynomial.cartierNablaRoot 5 (P ^ 4 * H) = 1 := by
    let A : MvPolynomial (Fin 2) k := MvPolynomial.X 1 ^ 5 - MvPolynomial.X 0 ^ 4
    have hP4 : P ^ 4 * H =
        A ^ 4 * MvPolynomial.X 0 ^ 4 + A ^ 3 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
          A ^ 2 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
          A * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 := by
      dsimp only [P, H, A]
      rw [pow_four_sub_sub_char5]
      ring
    have hA_step (Q : MvPolynomial (Fin 2) k)
        (hQ : ∀ c b : ℕ, Q.coeff (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) = 0) :
        ∀ c b : ℕ, (A * Q).coeff (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) = 0 := by
      intro c b
      rw [show A * Q = MvPolynomial.X 1 ^ 5 * Q - MvPolynomial.X 0 ^ 4 * Q from sub_mul _ _ _,
        MvPolynomial.coeff_sub]
      have h1 : (MvPolynomial.X (1 : Fin 2) ^ 5 * Q).coeff
          (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) = 0 := by
        rcases b with _ | b
        · exact coeff_X_pow_mul_eq_zero_of_lt 1 5 Q (by simp)
        · have heq : Finsupp.single (0 : Fin 2) c + Finsupp.single 1 ((b + 1) * 5 + 4) =
              Finsupp.single 1 5 + (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) := by
            ext t; fin_cases t <;> simp; omega
          rw [heq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul,
            hQ c b]
      have h0 : (MvPolynomial.X (0 : Fin 2) ^ 4 * Q).coeff
          (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) = 0 := by
        by_cases hc : c < 4
        · exact coeff_X_pow_mul_eq_zero_of_lt 0 4 Q (by simp [hc])
        · have heq : Finsupp.single (0 : Fin 2) c + Finsupp.single 1 (b * 5 + 4) =
              Finsupp.single 0 4 + (Finsupp.single 0 (c - 4) + Finsupp.single 1 (b * 5 + 4)) := by
            ext t; fin_cases t <;> simp; omega
          rw [heq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul,
            hQ (c - 4) b]
      rw [h1, h0, sub_zero]
    have hA_pow (n r : ℕ) (hr : r < 4) :
        ∀ c b : ℕ, (A ^ n * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ r).coeff
          (Finsupp.single 0 c + Finsupp.single 1 (b * 5 + 4)) = 0 := by
      induction n with
      | zero =>
        intro c b
        rw [pow_zero, one_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
          ite_eq_right_iff]
        intro heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
        omega
      | succ n ih =>
        intro c b; rw [pow_succ', mul_assoc, mul_assoc]
        exact hA_step _ (fun c' b' ↦ by simpa only [mul_assoc] using ih c' b') c b
    ext α
    rw [MvPolynomial.coeff_cartierNablaRoot, show (5 - 1 : ℕ) = 4 from rfl,
      MvPolynomial.coeff_one, hP4]
    have h40 := hA_pow 4 0 (by decide) (α 0 * 5 + 4) (α 1)
    have h31 := hA_pow 3 1 (by decide) (α 0 * 5 + 4) (α 1)
    have h22 := hA_pow 2 2 (by decide) (α 0 * 5 + 4) (α 1)
    have h13 := hA_pow 1 3 (by decide) (α 0 * 5 + 4) (α 1)
    simp only [pow_zero, mul_one, pow_one] at h40 h31 h13
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h40, h31, h22, h13, zero_add]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) 4 + Finsupp.single 1 4 =
        Finsupp.single 0 (α 0 * 5 + 4) + Finsupp.single 1 (α 1 * 5 + 4) ↔ 0 = α := by
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
      have h0 := congrFun (congrArg DFunLike.coe h) 0
      have h1 := congrFun (congrArg DFunLike.coe h) 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      ext t; fin_cases t <;> simp <;> omega
    by_cases hα0 : 0 = α
    · subst hα0; simp
    · simp only [hα0, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ (hα0 (hiff.mp h)).elim, map_zero]
  refine ⟨hP, hPy_eq, ?_⟩
  rw [hsv, hroot1, map_one, hPy_eq, div_neg, div_one]

end FunctionField.Cartier

end Witnesses
