module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.Alignment

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Exact Spine-Tooth Intersections and Node Transversality

Establishes the local intersection and tangent-space transversality criteria for a shifted rational
normal tooth `G * T` meeting the Veronese spine `R₀` at `r + 2` finite nodes:

1. `tooth_exact_spine_intersection`: when two canonical Veronese quadrics
   `X₀ X₂ - X₁²` and `X₀ Xᵣ - X₁ X_{r-1}` restricted to `G` factor into the `r + 2` node linear
   forms times two residual factors with no common projective zero, `G * T` meets the spine
   precisely at the `r + 2` prescribed nodes.
2. `tooth_node_transverse`: under the same factorization with nonvanishing residual polynomials at
   a node `m₀`, the node point together with the spine and tooth tangent vectors are linearly
   independent in `k^{r+1}`.

## Main declarations

* `AlgebraicGeometry.tooth_exact_spine_intersection`: exact spine-tooth intersection
  characterization for a shifted rational normal tooth from non-concurrent residual quadric factors.
* `AlgebraicGeometry.tooth_node_transverse`: linear independence of the node point and the two
  component tangent vectors at every spine-tooth node.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section ToothIntersectionAndTransversality

/-- Projective uniqueness on the Veronese curve: `veroneseHom r u₀ v₀ = c • veroneseHom r 1 b`
with `c ≠ 0` forces `u₀ ≠ 0` and `v₀ / u₀ = b`. -/
private theorem veroneseHom_eq_smul_one_iff {k : Type*} [Field k] {r : ℕ} (hr : 1 ≤ r)
    {u₀ v₀ b c : k} (hc : c ≠ 0) (heq : veroneseHom r u₀ v₀ = c • veroneseHom r 1 b) :
    u₀ ≠ 0 ∧ v₀ / u₀ = b := by
  have h0 := congrFun heq ⟨0, by omega⟩
  have h1 := congrFun heq ⟨1, by omega⟩
  simp only [veroneseHom_apply, Pi.smul_apply, smul_eq_mul, Nat.sub_zero, pow_zero, mul_one,
    one_pow, one_mul, pow_one] at h0 h1
  have hu0 : u₀ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h0
    exact hc h0.symm
  refine ⟨hu0, ?_⟩
  have hrel : u₀ ^ (r - 1) * v₀ = u₀ ^ r * b := by rw [h0]; exact h1
  have hpow : u₀ ^ r = u₀ ^ (r - 1) * u₀ := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [hpow, mul_assoc] at hrel
  have hv : v₀ = u₀ * b := mul_left_cancel₀ (pow_ne_zero _ hu0) hrel
  rw [hv, mul_div_cancel_left₀ _ hu0]

/-- Product rule for a quadratic difference `v a * v b - v c * v d` on a polynomial curve `γ`. -/
private theorem poly_quadDiff_deriv_eval {k : Type*} [Field k] {r : ℕ}
    (γ : Fin (r + 1) → k[X]) (a b c d : Fin (r + 1)) (z : k) :
    (γ a * γ b - γ c * γ d).derivative.eval z =
      (γ a).derivative.eval z * (γ b).eval z + (γ a).eval z * (γ b).derivative.eval z -
      (γ c).derivative.eval z * (γ d).eval z - (γ c).eval z * (γ d).derivative.eval z := by
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul]
  ring

/-- Polynomial vector `veroneseHom r 1 X` has value `veroneseHom r 1 z` and derivative
`veroneseDeriv r z` at `z`. -/
private theorem veronese_poly_eval_and_deriv {k : Type*} [Field k] (r : ℕ)
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (z : k) :
    let γ : Fin (r + 1) → k[X] := (G.map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X)
    (fun d ↦ (γ d).eval z) = G.mulVec (veroneseHom r 1 z) ∧
    (fun d ↦ (γ d).derivative.eval z) = G.mulVec (veroneseDeriv r z) := by
  intro γ
  constructor
  · ext d
    simp only [γ, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, one_mul]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  · ext d
    simp only [γ, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, one_mul,
      veroneseDeriv_apply, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Derivative evaluation at a shifted node `toothPt m₀` of a polynomial `f` whose values factor
into the `r + 2` shifted node linear factors times `Rpoly.eval z`. -/
private theorem quadric_deriv_eval_at_node {k : Type*} [Field k] [Infinite k] {r : ℕ}
    (cShift : k) (a : Fin (r + 1) → k) (hcShift : ∀ l, a l - cShift ≠ 0)
    (m₀ : Fin (r + 2)) (Rpoly f : k[X])
    (hf_ev : ∀ z : k, f.eval z =
      z * (∏ l : Fin (r + 1), (1 + cShift * z - a l * z)) * Rpoly.eval z) :
    let toothPt : Fin (r + 2) → k := Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹)
    f.derivative.eval (toothPt m₀) =
      (∏ l : Fin (r + 1), (cShift - a l)) *
        (∏ m ∈ Finset.univ.erase m₀, (toothPt m₀ - toothPt m)) *
        Rpoly.eval (toothPt m₀) := by
  classical
  intro toothPt
  let Cprod : k := ∏ l : Fin (r + 1), (cShift - a l)
  let prodAll : k[X] := ∏ m : Fin (r + 2), (Polynomial.X - Polynomial.C (toothPt m))
  let g : k[X] := Polynomial.C Cprod * prodAll * Rpoly
  have hfg : f = g := by
    apply Polynomial.funext
    intro z
    rw [hf_ev z]
    simp only [g, prodAll, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hprod_eq : Cprod * ∏ m : Fin (r + 2), (z - toothPt m) =
        z * ∏ l : Fin (r + 1), (1 + cShift * z - a l * z) := by
      rw [Fin.prod_univ_castSucc]
      simp only [toothPt, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero, Cprod]
      have : (∏ l : Fin (r + 1), (cShift - a l)) *
          ((∏ l : Fin (r + 1), (z - (a l - cShift)⁻¹)) * z) =
          z * ∏ l : Fin (r + 1), ((cShift - a l) * (z - (a l - cShift)⁻¹)) := by
        rw [Finset.prod_mul_distrib]; ring
      rw [this]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      field_simp [hcShift l]; ring
    rw [hprod_eq]
  rw [hfg]
  let rest : k[X] := Polynomial.C Cprod *
    (∏ m ∈ Finset.univ.erase m₀, (Polynomial.X - Polynomial.C (toothPt m))) * Rpoly
  have hg_eq : g = (Polynomial.X - Polynomial.C (toothPt m₀)) * rest := by
    simp only [g, rest, prodAll]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    ring
  simp only [hg_eq, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, add_zero, rest, Polynomial.eval_prod, Cprod]

/-- Bilinear polarization identity along the Veronese spine `R₀`: any quadratic difference
`v_a v_b - v_c v_d` vanishing along `veroneseHom r 1 z` vanishes together with its derivative at
every spine point `b0`. -/
private theorem spine_quadDiff_polarize {k : Type*} [Field k] [Infinite k] {r : ℕ}
    (b0 : k) (a b c d : Fin (r + 1))
    (hvan : ∀ z : k, veroneseHom r 1 z a * veroneseHom r 1 z b -
      veroneseHom r 1 z c * veroneseHom r 1 z d = 0) :
    (veroneseHom r 1 b0 a * veroneseHom r 1 b0 b -
      veroneseHom r 1 b0 c * veroneseHom r 1 b0 d = 0) ∧
    (veroneseDeriv r b0 a * veroneseHom r 1 b0 b +
      veroneseHom r 1 b0 a * veroneseDeriv r b0 b -
      veroneseDeriv r b0 c * veroneseHom r 1 b0 d -
      veroneseHom r 1 b0 c * veroneseDeriv r b0 d = 0) := by
  let σ : Fin (r + 1) → k[X] :=
    ((1 : Matrix _ _ k).map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X)
  have hσ_ev : ∀ z : k, (fun l ↦ (σ l).eval z) = veroneseHom r 1 z := fun z ↦ by
    simpa [σ] using (veronese_poly_eval_and_deriv r (1 : Matrix _ _ k) z).1
  have hσ_der : (fun l ↦ (σ l).derivative.eval b0) = veroneseDeriv r b0 := by
    simpa [σ] using (veronese_poly_eval_and_deriv r (1 : Matrix _ _ k) b0).2
  have hpoly0 : σ a * σ b - σ c * σ d = 0 := by
    apply Polynomial.funext; intro z
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero]
    have ha := congrFun (hσ_ev z) a; have hb := congrFun (hσ_ev z) b
    have hc' := congrFun (hσ_ev z) c; have hd' := congrFun (hσ_ev z) d
    rw [ha, hb, hc', hd']; exact hvan z
  refine ⟨hvan b0, ?_⟩
  have hd0 := congrArg (fun P : k[X] ↦ P.derivative.eval b0) hpoly0
  rw [poly_quadDiff_deriv_eval, Polynomial.derivative_zero, Polynomial.eval_zero] at hd0
  have ha := congrFun (hσ_ev b0) a; have hb := congrFun (hσ_ev b0) b
  have hc' := congrFun (hσ_ev b0) c; have hd' := congrFun (hσ_ev b0) d
  have ha' := congrFun hσ_der a; have hb' := congrFun hσ_der b
  have hc'' := congrFun hσ_der c; have hd'' := congrFun hσ_der d
  rwa [ha, hb, hc', hd', ha', hb', hc'', hd''] at hd0

/-- **Exact spine-tooth intersection**: if the restrictions of `X₀ X₂ - X₁²` and
`X₀ Xᵣ - X₁ X_{r-1}` to a tooth `G` factor into the `r + 2` node linear forms times two residual
functions `R1, R2` with no common projective zero, then the shifted tooth `G * T` meets the
Veronese spine `R₀` precisely at the `r + 2` finite nodes. -/
theorem tooth_exact_spine_intersection {k : Type*} [Field k] {r : ℕ} (hr : 3 ≤ r)
    (G T : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (cShift : k) (a : Fin (r + 1) → k) (spinePt : Fin (r + 2) → k)
    (hcShift : ∀ l, a l - cShift ≠ 0)
    (hT_vec : ∀ u v : k, T.mulVec (veroneseHom r u v) = veroneseHom r (u + cShift * v) v)
    (hG_fin : ∀ l : Fin (r + 1), ∃ cl : k, cl ≠ 0 ∧
      G.mulVec (veroneseHom r (a l) 1) = cl • veroneseHom r 1 (spinePt l.castSucc))
    (hG_inf : ∃ cInf : k, cInf ≠ 0 ∧
      G.mulVec (veroneseHom r 1 0) = cInf • veroneseHom r 1 (spinePt (Fin.last (r + 1))))
    (R1 R2 : k → k → k)
    (hf1 : ∀ u v : k,
      let w := G.mulVec (veroneseHom r u v)
      w ⟨0, by omega⟩ * w ⟨2, by omega⟩ - w ⟨1, by omega⟩ ^ 2 =
        v * (∏ l : Fin (r + 1), (u - a l * v)) * R1 u v)
    (hf2 : ∀ u v : k,
      let w := G.mulVec (veroneseHom r u v)
      w ⟨0, by omega⟩ * w ⟨r, by omega⟩ - w ⟨1, by omega⟩ * w ⟨r - 1, by omega⟩ =
        v * (∏ l : Fin (r + 1), (u - a l * v)) * R2 u v)
    (hncz : ∀ u v : k, (u ≠ 0 ∨ v ≠ 0) → R1 u v ≠ 0 ∨ R2 u v ≠ 0)
    (u₀ v₀ u₁ v₁ : k) (huv₁ : u₁ ≠ 0 ∨ v₁ ≠ 0)
    (c : k) (hc : c ≠ 0)
    (heq : (G * T).mulVec (veroneseHom r u₁ v₁) = c • veroneseHom r u₀ v₀) :
    u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ ∃ m : Fin (r + 2),
      v₀ / u₀ = spinePt m ∧
      v₁ / u₁ = Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹) m := by
  rw [← Matrix.mulVec_mulVec, hT_vec] at heq
  let u' := u₁ + cShift * v₁
  have huv' : u' ≠ 0 ∨ v₁ ≠ 0 := by
    rcases huv₁ with hu₁ | hv₁
    · by_cases hv : v₁ = 0
      · exact Or.inl (by simp [u', hv, hu₁])
      · exact Or.inr hv
    · exact Or.inr hv₁
  have hq1_0 :
      let w := G.mulVec (veroneseHom r u' v₁)
      w ⟨0, by omega⟩ * w ⟨2, by omega⟩ - w ⟨1, by omega⟩ ^ 2 = 0 := by
    dsimp only
    rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, Nat.sub_zero, pow_zero, mul_one,
      pow_one]
    have hpow : u₀ ^ r * u₀ ^ (r - 2) = (u₀ ^ (r - 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul, show r + (r - 2) = (r - 1) * 2 by omega]
    linear_combination c ^ 2 * v₀ ^ 2 * hpow
  have hq2_0 :
      let w := G.mulVec (veroneseHom r u' v₁)
      w ⟨0, by omega⟩ * w ⟨r, by omega⟩ - w ⟨1, by omega⟩ * w ⟨r - 1, by omega⟩ = 0 := by
    dsimp only
    rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, Nat.sub_zero, Nat.sub_self,
      pow_zero, mul_one, one_mul, pow_one, show r - (r - 1) = 1 by omega]
    have hpow1 : u₀ ^ r = u₀ ^ (r - 1) * u₀ := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    have hpow2 : v₀ ^ r = v₀ * v₀ ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    rw [hpow1, hpow2]; ring
  have hq1_0' := (hf1 u' v₁).symm.trans hq1_0
  have hq2_0' := (hf2 u' v₁).symm.trans hq2_0
  have hfac0 : v₁ * (∏ l : Fin (r + 1), (u' - a l * v₁)) = 0 := by
    rcases hncz u' v₁ huv' with h1 | h2
    · exact (mul_eq_zero.mp hq1_0').resolve_right h1
    · exact (mul_eq_zero.mp hq2_0').resolve_right h2
  rcases mul_eq_zero.mp hfac0 with hv1 | hprod0
  · have hu1 : u₁ ≠ 0 := huv₁.resolve_right (not_not.mpr hv1)
    have hv_eq : veroneseHom r u' v₁ = u₁ ^ r • veroneseHom r 1 0 := by
      simp only [u', hv1, mul_zero, add_zero]
      ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [zero_pow hj]
    obtain ⟨cInf, hcInf, hGinf_eq⟩ := hG_inf
    rw [hv_eq, Matrix.mulVec_smul, hGinf_eq, smul_smul] at heq
    have hsc : veroneseHom r u₀ v₀ =
        (c⁻¹ * (u₁ ^ r * cInf)) • veroneseHom r 1 (spinePt (Fin.last (r + 1))) := by
      have h := congrArg (c⁻¹ • ·) heq.symm
      simpa [smul_smul, inv_mul_cancel₀ hc] using h
    obtain ⟨hu0, hv0u0⟩ := veroneseHom_eq_smul_one_iff (by omega : 1 ≤ r)
      (mul_ne_zero (inv_ne_zero hc) (mul_ne_zero (pow_ne_zero r hu1) hcInf)) hsc
    exact ⟨hu0, hu1, Fin.last (r + 1), hv0u0, by simp [hv1]⟩
  · obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hv1 : v₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at hl
      exact huv'.resolve_right (not_not.mpr h0) hl
    have hu1_eq : u₁ = (a l - cShift) * v₁ := by
      dsimp only [u'] at hl; linear_combination hl
    have hu1 : u₁ ≠ 0 := by rw [hu1_eq]; exact mul_ne_zero (hcShift l) hv1
    have hv_eq : veroneseHom r u' v₁ = v₁ ^ r • veroneseHom r (a l) 1 := by
      have hu'_eq : u' = a l * v₁ := sub_eq_zero.mp hl
      rw [hu'_eq]
      ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one, mul_pow]
      rw [mul_assoc, ← pow_add, show r - j.val + j.val = r by have := j.isLt; omega, mul_comm]
    obtain ⟨cl, hcl, hcle⟩ := hG_fin l
    rw [hv_eq, Matrix.mulVec_smul, hcle, smul_smul] at heq
    have hsc : veroneseHom r u₀ v₀ =
        (c⁻¹ * (v₁ ^ r * cl)) • veroneseHom r 1 (spinePt l.castSucc) := by
      have h := congrArg (c⁻¹ • ·) heq.symm
      simpa [smul_smul, inv_mul_cancel₀ hc] using h
    obtain ⟨hu0, hv0u0⟩ := veroneseHom_eq_smul_one_iff (by omega : 1 ≤ r)
      (mul_ne_zero (inv_ne_zero hc) (mul_ne_zero (pow_ne_zero r hv1) hcl)) hsc
    refine ⟨hu0, hu1, l.castSucc, hv0u0, ?_⟩
    simp only [Fin.lastCases_castSucc]
    rw [hu1_eq]; field_simp [hv1, hcShift l]

/-- **Node transversality**: at a node `m₀` where `G * T` meets the Veronese spine `R₀` and the
two canonical Veronese quadrics factor into the `r + 2` node linear forms times residual
polynomials `R1, R2` not both vanishing at `toothPt m₀`, the node point and the spine and tooth
tangent vectors are linearly independent in `k^{r+1}`. -/
theorem tooth_node_transverse {k : Type*} [Field k] [Infinite k] {r : ℕ} (hr : 3 ≤ r)
    (G T : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (cShift : k) (a : Fin (r + 1) → k) (spinePt : Fin (r + 2) → k)
    (hcShift : ∀ l, a l - cShift ≠ 0)
    (htoothPt_inj : Function.Injective (Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹)))
    (hT_vec : ∀ u v : k, T.mulVec (veroneseHom r u v) = veroneseHom r (u + cShift * v) v)
    (m₀ : Fin (r + 2))
    (hhits : ∃ c0 : k, c0 ≠ 0 ∧
      (G * T).mulVec (veroneseHom r 1 (Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹) m₀)) =
        c0 • veroneseHom r 1 (spinePt m₀))
    (R1 R2 : k[X])
    (hf1 : ∀ z : k,
      let w := G.mulVec (veroneseHom r (1 + cShift * z) z)
      w ⟨0, by omega⟩ * w ⟨2, by omega⟩ - w ⟨1, by omega⟩ ^ 2 =
        z * (∏ l : Fin (r + 1), (1 + cShift * z - a l * z)) * R1.eval z)
    (hf2 : ∀ z : k,
      let w := G.mulVec (veroneseHom r (1 + cShift * z) z)
      w ⟨0, by omega⟩ * w ⟨r, by omega⟩ - w ⟨1, by omega⟩ * w ⟨r - 1, by omega⟩ =
        z * (∏ l : Fin (r + 1), (1 + cShift * z - a l * z)) * R2.eval z)
    (hncz : R1.eval (Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹) m₀) ≠ 0 ∨
      R2.eval (Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹) m₀) ≠ 0) :
    LinearIndependent k
      ![veroneseHom r 1 (spinePt m₀),
        veroneseDeriv r (spinePt m₀),
        (G * T).mulVec
          (veroneseDeriv r (Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹) m₀))] := by
  classical
  let toothPt : Fin (r + 2) → k := Fin.lastCases (0 : k) (fun l ↦ (a l - cShift)⁻¹)
  let z0 := toothPt m₀
  let b0 := spinePt m₀
  let p := veroneseHom r 1 b0
  let v0 := veroneseDeriv r b0
  let v1 := (G * T).mulVec (veroneseDeriv r z0)
  let γ : Fin (r + 1) → k[X] :=
    ((G * T).map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X)
  have hγ_eval : (fun d ↦ (γ d).eval z0) = (G * T).mulVec (veroneseHom r 1 z0) :=
    (veronese_poly_eval_and_deriv r (G * T) z0).1
  have hγ_deriv : (fun d ↦ (γ d).derivative.eval z0) = v1 :=
    (veronese_poly_eval_and_deriv r (G * T) z0).2
  obtain ⟨c0, hc0, hc0_eq⟩ := hhits
  have hγ_ev_all : ∀ z : k, (fun d ↦ (γ d).eval z) =
      G.mulVec (veroneseHom r (1 + cShift * z) z) := fun z ↦ by
    rw [(veronese_poly_eval_and_deriv r (G * T) z).1, ← Matrix.mulVec_mulVec, hT_vec]
  let P1 : k[X] := γ ⟨0, by omega⟩ * γ ⟨2, by omega⟩ - γ ⟨1, by omega⟩ * γ ⟨1, by omega⟩
  let P2 : k[X] := γ ⟨0, by omega⟩ * γ ⟨r, by omega⟩ - γ ⟨1, by omega⟩ * γ ⟨r - 1, by omega⟩
  have hd1 : P1.derivative.eval z0 =
      (∏ l : Fin (r + 1), (cShift - a l)) *
        (∏ m ∈ Finset.univ.erase m₀, (z0 - toothPt m)) * R1.eval z0 := by
    refine quadric_deriv_eval_at_node cShift a hcShift m₀ R1 P1 fun z ↦ ?_
    have h0 := congrFun (hγ_ev_all z) ⟨0, by omega⟩
    have h1 := congrFun (hγ_ev_all z) ⟨1, by omega⟩
    have h2 := congrFun (hγ_ev_all z) ⟨2, by omega⟩
    simp only [P1, Polynomial.eval_sub, Polynomial.eval_mul, h0, h1, h2]
    simpa only [sq] using hf1 z
  have hd2 : P2.derivative.eval z0 =
      (∏ l : Fin (r + 1), (cShift - a l)) *
        (∏ m ∈ Finset.univ.erase m₀, (z0 - toothPt m)) * R2.eval z0 := by
    refine quadric_deriv_eval_at_node cShift a hcShift m₀ R2 P2 fun z ↦ ?_
    have h0 := congrFun (hγ_ev_all z) ⟨0, by omega⟩
    have h1 := congrFun (hγ_ev_all z) ⟨1, by omega⟩
    have hr' := congrFun (hγ_ev_all z) ⟨r, by omega⟩
    have hrm1 := congrFun (hγ_ev_all z) ⟨r - 1, by omega⟩
    simp only [P2, Polynomial.eval_sub, Polynomial.eval_mul, h0, h1, hr', hrm1]
    exact hf2 z
  have hCprod_ne : ∏ l : Fin (r + 1), (cShift - a l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦
      sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hcShift l)))
  have hprod_ne : ∏ m ∈ Finset.univ.erase m₀, (z0 - toothPt m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hm).1 (htoothPt_inj h.symm)
  have hderiv_ne : P1.derivative.eval z0 ≠ 0 ∨ P2.derivative.eval z0 ≠ 0 := by
    rw [hd1, hd2]
    rcases hncz with h1 | h2
    · exact Or.inl (mul_ne_zero (mul_ne_zero hCprod_ne hprod_ne) h1)
    · exact Or.inr (mul_ne_zero (mul_ne_zero hCprod_ne hprod_ne) h2)
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  have hlin : coeff 0 • p + coeff 1 • v0 + coeff 2 • v1 = 0 := by
    simpa [Fin.sum_univ_three, p, v0, v1, add_assoc] using hsum
  have hcoeff2 : coeff 2 = 0 := by
    by_contra hc2
    have hv1_eq : v1 = (-(coeff 2)⁻¹ * coeff 0) • p + (-(coeff 2)⁻¹ * coeff 1) • v0 := by
      ext l
      have hl := congrFun hlin l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl ⊢
      field_simp [hc2]; linear_combination hl
    have hvan_deriv : ∀ (ia ib ic id' : Fin (r + 1)),
        (∀ z : k, veroneseHom r 1 z ia * veroneseHom r 1 z ib -
          veroneseHom r 1 z ic * veroneseHom r 1 z id' = 0) →
        (γ ia * γ ib - γ ic * γ id').derivative.eval z0 = 0 := by
      intro ia ib ic id' hvan
      obtain ⟨hSp0, hSp1⟩ := spine_quadDiff_polarize b0 ia ib ic id' hvan
      rw [poly_quadDiff_deriv_eval]
      have hev_eq : ∀ l, (γ l).eval z0 = c0 * p l := fun l ↦ by
        have h1 := congrFun hγ_eval l
        have h2 := congrFun hc0_eq l
        simpa [p, Pi.smul_apply, smul_eq_mul] using h1.trans h2
      have hder_eq : ∀ l, (γ l).derivative.eval z0 =
          (-(coeff 2)⁻¹ * coeff 0) * p l + (-(coeff 2)⁻¹ * coeff 1) * v0 l := fun l ↦ by
        have h1 := congrFun hγ_deriv l
        have h2 := congrFun hv1_eq l
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1.trans h2
      rw [hev_eq ia, hev_eq ib, hev_eq ic, hev_eq id',
        hder_eq ia, hder_eq ib, hder_eq ic, hder_eq id']
      linear_combination 2 * c0 * (-(coeff 2)⁻¹ * coeff 0) * hSp0 +
        c0 * (-(coeff 2)⁻¹ * coeff 1) * hSp1
    rcases hderiv_ne with h1 | h2
    · exact h1 (hvan_deriv ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ fun z ↦ by
        simp only [veroneseHom_apply, one_pow, one_mul, pow_zero, pow_one]; ring)
    · exact h2 (hvan_deriv ⟨0, by omega⟩ ⟨r, by omega⟩ ⟨1, by omega⟩ ⟨r - 1, by omega⟩ fun z ↦ by
        simp only [veroneseHom_apply, one_pow, one_mul, pow_zero, pow_one]
        rw [← pow_succ', show r - 1 + 1 = r by omega]; ring)
  rw [hcoeff2, zero_smul, add_zero] at hlin
  have hcoeff0 : coeff 0 = 0 := by
    have h0 := congrFun hlin ⟨0, by omega⟩
    simpa [p, v0, veroneseHom_apply, veroneseDeriv_apply] using h0
  have hcoeff1 : coeff 1 = 0 := by
    have h1 := congrFun hlin ⟨1, by omega⟩
    simpa [p, v0, hcoeff0, veroneseHom_apply, veroneseDeriv_apply] using h1
  intro j; fin_cases j <;> assumption

end ToothIntersectionAndTransversality

end AlgebraicGeometry
