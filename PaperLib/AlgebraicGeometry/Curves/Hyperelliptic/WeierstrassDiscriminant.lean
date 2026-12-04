module

public import PaperLib.Algebra.Polynomial.FixedDegreeDiscriminant
import Mathlib.Algebra.Field.ZMod

/-!
# Generalized Hyperelliptic Weierstrass Equations and Universal Discriminants

This module develops the universal commutative-ring theory of generalized hyperelliptic Weierstrass
equations $y^2 + Q(x) y = P(x)$ ($\deg Q \le g + 1$, $\deg P \le 2g + 2$) of formal genus $g \ge 0$
in arbitrary characteristic (including residue and generic characteristic $2$):

1. **Lockhart--Liu universal hyperelliptic discriminant
   (`PaperLib.Polynomial.univHyperellipticDiscrPoly`, `PaperLib.Polynomial.hyperellipticDiscr`)**:
   over $\mathbb{Z}[v_0, \dots, v_{g+1}, u_0, \dots, u_{2g+2}]$, the homogeneous degree-$(2g + 2)$
   discriminant of $4\mathbf{P} + \mathbf{Q}^2$ is divisible by $2^{4(g+1)}$. Evaluating the unique
   integer-coefficient quotient polynomial defines
   `PaperLib.Polynomial.hyperellipticDiscr g Q P : R` functorially over *every* commutative ring
   `R`.
2. **Invariance and weighted scaling (`PaperLib.Polynomial.hyperellipticDiscr_changeY`,
   `PaperLib.Polynomial.hyperellipticDiscr_taylor`,
   `PaperLib.Polynomial.hyperellipticDiscr_reflect`,
   `PaperLib.Polynomial.hyperellipticDiscr_scaleXY`)**: `hyperellipticDiscr` is invariant under
   $y \mapsto y + H(x)$ ($\deg H \le g + 1$), $x \mapsto x + c$, and reciprocal inversion
   $(x, y) \mapsto (1/x, y / x^{g+1})$, and satisfies the exact weighted scaling law
   $\beta^{4(2g+1)} \Delta_g(Q_1, P_1) = \alpha^{2(g+1)(2g+1)} \Delta_g(Q, P)$ whenever
   $Q(\alpha x_1) = \beta Q_1(x_1)$ and $P(\alpha x_1) = \beta^2 P_1(x_1)$.
3. **Generalized Weierstrass carrier (`PaperLib.AlgebraicGeometry.HyperellipticWeierstrass`)**:
   bundles `Q, P : R[X]` with `Q.natDegree ≤ g + 1` and `P.natDegree ≤ 2 * g + 2`, together with
   functorial base change, completed-square polynomial, $y$-shifts, $x$-translations, and the chart
   at infinity.

## Main definitions

* `PaperLib.Polynomial.UnivWeierstrassVar`, `PaperLib.Polynomial.univWeierstrassQ`,
  `PaperLib.Polynomial.univWeierstrassP`, `PaperLib.Polynomial.univHyperellipticDiscrPoly`,
  `PaperLib.Polynomial.hyperellipticDiscr`.
* `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.map`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.discr`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.completedSquarePoly`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.changeY`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.translateX`,
  `PaperLib.AlgebraicGeometry.HyperellipticWeierstrass.atInfinity`.

## Main results

* `PaperLib.Polynomial.two_pow_dvd_discDeg_univWeierstrass`,
  `PaperLib.Polynomial.two_pow_mul_univHyperellipticDiscrPoly`,
  `PaperLib.Polynomial.hyperellipticDiscr_map`,
  `PaperLib.Polynomial.two_pow_mul_hyperellipticDiscr`,
  `PaperLib.Polynomial.hyperellipticDiscr_zero_left`.
* `PaperLib.Polynomial.hyperellipticDiscr_changeY`,
  `PaperLib.Polynomial.hyperellipticDiscr_taylor`,
  `PaperLib.Polynomial.hyperellipticDiscr_reflect`,
  `PaperLib.Polynomial.hyperellipticDiscr_scaleXY`,
  `PaperLib.Polynomial.ne_zero_or_ne_zero_of_hyperellipticDiscr_ne_zero`.

## References

* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994),
  729--752.
* Q. Liu, *Modèles entiers de courbes hyperelliptiques sur un anneau de valuation discrète*,
  Trans. Amer. Math. Soc. 348 (1996), 4577--4610, Section 2.
* Q. Liu, *Computing minimal Weierstrass equations of hyperelliptic curves*, Res. Number Theory 9
  (2023), Art. 76, Section 2.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Coefficient index type for the universal generalized Weierstrass equation of genus `g`:
`Sum.inl i` (`i : Fin (g + 2)`) indexes `v_i` (`Q(X) = ∑ v_i X^i`), and
`Sum.inr j` (`j : Fin (2 * g + 3)`) indexes `u_j` (`P(X) = ∑ u_j X^j`). -/
abbrev UnivWeierstrassVar (g : ℕ) : Type :=
  Fin (g + 2) ⊕ Fin (2 * g + 3)

/-- Universal polynomial `Q(X) = ∑_{i=0}^{g+1} v_i X^i` over
`MvPolynomial (UnivWeierstrassVar g) ℤ`. -/
noncomputable def univWeierstrassQ (g : ℕ) : (MvPolynomial (UnivWeierstrassVar g) ℤ)[X] :=
  ∑ i : Fin (g + 2), monomial (i : ℕ) (MvPolynomial.X (Sum.inl i))

/-- Universal polynomial `P(X) = ∑_{j=0}^{2g+2} u_j X^j` over
`MvPolynomial (UnivWeierstrassVar g) ℤ`. -/
noncomputable def univWeierstrassP (g : ℕ) : (MvPolynomial (UnivWeierstrassVar g) ℤ)[X] :=
  ∑ j : Fin (2 * g + 3), monomial (j : ℕ) (MvPolynomial.X (Sum.inr j))

@[simp]
theorem coeff_univWeierstrassQ (g k : ℕ) :
    (univWeierstrassQ g).coeff k =
      if hk : k < g + 2 then MvPolynomial.X (Sum.inl ⟨k, hk⟩) else 0 := by
  rw [univWeierstrassQ, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (Fin.val_ne_of_ne hb)
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
    omega

@[simp]
theorem coeff_univWeierstrassP (g k : ℕ) :
    (univWeierstrassP g).coeff k =
      if hk : k < 2 * g + 3 then MvPolynomial.X (Sum.inr ⟨k, hk⟩) else 0 := by
  rw [univWeierstrassP, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (Fin.val_ne_of_ne hb)
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
    omega

theorem natDegree_univWeierstrassQ (g : ℕ) :
    (univWeierstrassQ g).natDegree = g + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_univWeierstrassQ, dite_eq_right (by omega)]
  · rw [coeff_univWeierstrassQ, dite_eq_left (by omega)]
    exact MvPolynomial.X_ne_zero _

theorem natDegree_univWeierstrassP (g : ℕ) :
    (univWeierstrassP g).natDegree = 2 * g + 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_univWeierstrassP, dite_eq_right (by omega)]
  · rw [coeff_univWeierstrassP, dite_eq_left (by omega)]
    exact MvPolynomial.X_ne_zero _

private theorem mvPoly_two_pow_ne_zero {σ : Type*} (k : ℕ) :
    (2 : MvPolynomial σ ℤ) ^ k ≠ 0 := by
  intro h0
  have hc := congrArg MvPolynomial.constantCoeff h0
  rw [map_pow, map_ofNat, map_zero] at hc
  exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) hc

private theorem mvPoly_two_zmod2 {σ : Type*} :
    (2 : MvPolynomial σ (ZMod 2)) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private theorem mvPoly_two_dvd_iff_map_zmod2_eq_zero {σ : Type*} (M : MvPolynomial σ ℤ) :
    (2 : MvPolynomial σ ℤ) ∣ M ↔ MvPolynomial.map (Int.castRingHom (ZMod 2)) M = 0 := by
  classical
  constructor
  · rintro ⟨N, rfl⟩
    rw [map_mul, map_ofNat, mvPoly_two_zmod2, zero_mul]
  · intro h0
    have hcoeff : ∀ m, (2 : ℤ) ∣ M.coeff m := by
      intro m
      have hm : (Int.castRingHom (ZMod 2)) (M.coeff m) = 0 := by
        have hm' := congrArg (fun p : MvPolynomial σ (ZMod 2) ↦ p.coeff m) h0
        simpa [MvPolynomial.coeff_map] using hm'
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (M.coeff m) 2).mp hm
    refine ⟨∑ m ∈ M.support, MvPolynomial.monomial m (M.coeff m / 2), ?_⟩
    ext m
    have h2 : (2 : MvPolynomial σ ℤ) = MvPolynomial.C 2 := rfl
    rw [h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ M.support
    · rw [Finset.sum_eq_single m (fun b _ hb ↦ ite_eq_right hb)
        (fun habs ↦ False.elim (habs hm)), ite_eq_left rfl, Int.mul_ediv_cancel' (hcoeff m)]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbm : b = m ↦ hm (hbm ▸ hb), mul_zero,
        MvPolynomial.notMem_support_iff.mp hm]

private theorem mvPoly_two_pow_dvd_of_mul_not_dvd {σ : Type*} :
    ∀ (k : ℕ) {B X : MvPolynomial σ ℤ},
      MvPolynomial.map (Int.castRingHom (ZMod 2)) B ≠ 0 →
      (2 : MvPolynomial σ ℤ) ^ k ∣ B * X →
      (2 : MvPolynomial σ ℤ) ^ k ∣ X
  | 0, _, _, _, _ => by simp
  | k + 1, B, X, hB, ⟨Z, hZ⟩ => by
      have hprod0 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (B * X) = 0 := by
        rw [hZ, pow_succ', mul_assoc, map_mul, map_ofNat, mvPoly_two_zmod2, zero_mul]
      rw [map_mul, mul_eq_zero] at hprod0
      have hX0 := hprod0.resolve_left hB
      obtain ⟨X₁, rfl⟩ := (mvPoly_two_dvd_iff_map_zmod2_eq_zero X).mpr hX0
      have h2_ne : (2 : MvPolynomial σ ℤ) ≠ 0 :=
        pow_one (2 : MvPolynomial σ ℤ) ▸ mvPoly_two_pow_ne_zero (σ := σ) 1
      have hZ' : B * X₁ = (2 : MvPolynomial σ ℤ) ^ k * Z := by
        apply mul_left_cancel₀ h2_ne
        calc 2 * (B * X₁) = B * (2 * X₁) := by ring
          _ = (2 : MvPolynomial σ ℤ) ^ (k + 1) * Z := hZ
          _ = 2 * ((2 : MvPolynomial σ ℤ) ^ k * Z) := by rw [pow_succ', mul_assoc]
      obtain ⟨W, rfl⟩ := mvPoly_two_pow_dvd_of_mul_not_dvd k hB ⟨Z, hZ'⟩
      exact ⟨W, by rw [pow_succ']; ring⟩

private theorem mvPoly_two_pow_dvd_of_sq {σ : Type*} :
    ∀ (k : ℕ) {X : MvPolynomial σ ℤ},
      (2 : MvPolynomial σ ℤ) ^ (2 * k) ∣ X ^ 2 →
      (2 : MvPolynomial σ ℤ) ^ k ∣ X
  | 0, _, _ => by simp
  | k + 1, X, ⟨Z, hZ⟩ => by
      have hsq0 : (MvPolynomial.map (Int.castRingHom (ZMod 2)) X) ^ 2 = 0 := by
        rw [← map_pow, hZ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', mul_assoc,
          map_mul, map_ofNat, mvPoly_two_zmod2, zero_mul]
      have hX0 : MvPolynomial.map (Int.castRingHom (ZMod 2)) X = 0 := sq_eq_zero_iff.mp hsq0
      obtain ⟨X₁, rfl⟩ := (mvPoly_two_dvd_iff_map_zmod2_eq_zero X).mpr hX0
      have h4_ne : (4 : MvPolynomial σ ℤ) ≠ 0 := by
        rw [show (4 : MvPolynomial σ ℤ) = 2 ^ 2 by ring]
        exact mvPoly_two_pow_ne_zero (σ := σ) 2
      have hZ' : X₁ ^ 2 = (2 : MvPolynomial σ ℤ) ^ (2 * k) * Z := by
        apply mul_left_cancel₀ h4_ne
        calc 4 * X₁ ^ 2 = (2 * X₁) ^ 2 := by ring
          _ = (2 : MvPolynomial σ ℤ) ^ (2 * (k + 1)) * Z := hZ
          _ = 4 * ((2 : MvPolynomial σ ℤ) ^ (2 * k) * Z) := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
                ring
      obtain ⟨W, rfl⟩ := mvPoly_two_pow_dvd_of_sq k ⟨Z, hZ'⟩
      exact ⟨W, by rw [pow_succ']; ring⟩

/-- **Lockhart--Liu universal divisibility theorem**: in `MvPolynomial (UnivWeierstrassVar g) ℤ`,
`(2 : MvPolynomial _ ℤ) ^ (4 * (g + 1))` divides
`discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2)`. -/
theorem two_pow_dvd_discDeg_univWeierstrass (g : ℕ) :
    (2 : MvPolynomial (UnivWeierstrassVar g) ℤ) ^ (4 * (g + 1)) ∣
      discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2) := by
  set d := g + 1
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le g)
  have h2g2 : 2 * g + 2 = 2 * d := by omega
  rw [h2g2]
  let A := MvPolynomial (UnivWeierstrassVar g) ℤ
  set Q : A[X] := univWeierstrassQ g
  set P : A[X] := univWeierstrassP g
  set F : A[X] := 4 * P + Q ^ 2
  set H : A[X] := 2 * P.derivative + Q * Q.derivative
  set G : A[X] := Q * P.derivative - 2 * Q.derivative * P
  have hQ_deg : Q.natDegree = d := natDegree_univWeierstrassQ g
  have hP_deg : P.natDegree = 2 * d := by rw [← h2g2]; exact natDegree_univWeierstrassP g
  have hF_top : F.coeff (2 * d) =
      4 * MvPolynomial.X (Sum.inr ⟨2 * g + 2, by omega⟩) +
        MvPolynomial.X (Sum.inl ⟨g + 1, by omega⟩) ^ 2 := by
    have h4P : (4 * P).coeff (2 * d) = 4 * MvPolynomial.X (Sum.inr ⟨2 * g + 2, by omega⟩) := by
      change (C (4 : A) * P).coeff (2 * d) = _
      rw [coeff_C_mul, h2g2.symm, coeff_univWeierstrassP, dite_eq_left (by omega)]
    have hQ2 : (Q ^ 2).coeff (2 * d) = MvPolynomial.X (Sum.inl ⟨g + 1, by omega⟩) ^ 2 := by
      have hsq_deg : Q.natDegree + Q.natDegree = 2 * d := by omega
      rw [sq, ← hsq_deg, coeff_mul_degree_add_degree, ← coeff_natDegree, hQ_deg,
        show d = g + 1 from rfl, coeff_univWeierstrassQ, dite_eq_left (by omega), sq]
    dsimp [F]
    rw [h4P, hQ2]
  have hF_top_mod2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (F.coeff (2 * d)) ≠ 0 := by
    intro h0
    let pt : UnivWeierstrassVar g → ZMod 2 := fun v ↦
      match v with
      | Sum.inl i => if (i : ℕ) = g + 1 then 1 else 0
      | Sum.inr _ => 0
    have hev := congrArg (MvPolynomial.eval pt) h0
    rw [hF_top] at hev
    simp [map_add, map_mul, map_pow, pt] at hev
  have hF_deg : F.natDegree = 2 * d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ fun hc ↦ hF_top_mod2 (by simp [hc])
    dsimp [F]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · change (C (4 : A) * P).natDegree ≤ 2 * d
      exact (natDegree_C_mul_le _ _).trans hP_deg.le
    · rw [sq]
      exact natDegree_mul_le.trans (by omega)
  have hF_deriv : F.derivative = C (2 : A) * H := by
    dsimp [F, H]
    have h4 : (4 : A[X]) = C 4 := rfl
    rw [derivative_add, h4, derivative_C_mul, sq, derivative_mul, map_ofNat, map_ofNat]
    ring
  have hH_deg : H.natDegree ≤ 2 * d - 1 := by
    dsimp [H]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · change (C (2 : A) * P.derivative).natDegree ≤ 2 * d - 1
      exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le P).trans (by omega))
    · exact natDegree_mul_le.trans (by
        have := natDegree_derivative_le Q
        omega)
  have hG_deg : G.natDegree ≤ 3 * d - 1 := by
    dsimp [G]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by
        have := natDegree_derivative_le P
        omega)
    · change (C (2 : A) * Q.derivative * P).natDegree ≤ 3 * d - 1
      refine natDegree_mul_le.trans ?_
      have h1 : (C (2 : A) * Q.derivative).natDegree ≤ d - 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le Q).trans (by omega))
      omega
  have hResPQ_mod2 : MvPolynomial.map (Int.castRingHom (ZMod 2)) (P.resultant Q (2 * d) d) ≠ 0 := by
    intro h0
    let pt : UnivWeierstrassVar g → ZMod 2 := fun v ↦
      match v with
      | Sum.inl i => if (i : ℕ) = d then 1 else 0
      | Sum.inr j => if (j : ℕ) = 0 ∨ (j : ℕ) = 2 * d then 1 else 0
    let ψ : MvPolynomial (UnivWeierstrassVar g) ℤ →+* ZMod 2 :=
      (MvPolynomial.eval pt).comp (MvPolynomial.map (Int.castRingHom (ZMod 2)))
    have hres0 : ψ (P.resultant Q (2 * d) d) = 0 := by
      dsimp [ψ]
      rw [h0, map_zero]
    rw [← resultant_map_map] at hres0
    have hQ_pt : Q.map ψ = X ^ d := by
      ext k
      rw [coeff_map, coeff_univWeierstrassQ, coeff_X_pow]
      rcases eq_or_ne k d with rfl | hkd
      · rw [dite_eq_left (by omega), ite_eq_left rfl]
        simp [ψ, pt]
      · rw [ite_eq_right hkd]
        by_cases hk : k < g + 2
        · rw [dite_eq_left hk]
          simp [ψ, pt, hkd]
        · rw [dite_eq_right hk, map_zero]
    have hP_pt : P.map ψ = X ^ (2 * d) + 1 := by
      ext k
      rw [coeff_map, coeff_univWeierstrassP, coeff_add, coeff_X_pow, coeff_one]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, zero_add]
        simp [ψ, pt]
      · rcases eq_or_ne k (2 * d) with rfl | hk2d
        · rw [dite_eq_left (by omega), ite_eq_left rfl, ite_eq_right hk0, add_zero]
          simp [ψ, pt]
        · rw [ite_eq_right hk2d, ite_eq_right hk0, add_zero]
          by_cases hk : k < 2 * g + 3
          · rw [dite_eq_left hk]
            simp [ψ, pt, hk0, hk2d]
          · rw [dite_eq_right hk, map_zero]
    rw [hP_pt, hQ_pt, resultant_comm, resultant_X_pow_left _ d (2 * d) (by compute_degree!)]
      at hres0
    simp at hres0
  have hResFQ : F.resultant Q (2 * d) d = (2 : A) ^ (2 * d) * P.resultant Q (2 * d) d := by
    have hF_eq : F = C (4 : A) * P + Q * Q := by
      dsimp [F]
      rw [sq]
      rfl
    rw [hF_eq, resultant_add_mul_left (C (4 : A) * P) Q Q (2 * d) d (by omega) hQ_deg.le,
      resultant_C_mul_left, show (4 : A) ^ d = (2 : A) ^ (2 * d) by rw [pow_mul]; norm_num]
  set W : A[X] := P.derivative ^ 2 + Q * Q.derivative * P.derivative - Q.derivative ^ 2 * P
  have hid2 : G ^ 2 = C (-4 : A) * (P * W) + F * P.derivative ^ 2 := by
    dsimp [G, W, F]
    have hcm4 : (C (-4 : A) : A[X]) = -(2 * 2) := by
      rw [map_neg, show (4 : A) = 2 * 2 by ring, map_mul, map_ofNat]
    rw [hcm4]
    ring
  have hPd2_deg : (P.derivative ^ 2).natDegree ≤ 4 * d - 2 := by
    rw [sq]
    have := natDegree_derivative_le P
    exact natDegree_mul_le.trans (by omega)
  have hResFG_sq : (2 : A) ^ (4 * d) ∣
      F.coeff (2 * d) ^ (6 * d - 2 - 2 * G.natDegree) *
        (F.resultant G (2 * d) G.natDegree) ^ 2 := by
    have hmulG : F.resultant (G * G) (2 * d) (G.natDegree + G.natDegree) =
        (F.resultant G (2 * d) G.natDegree) ^ 2 := by
      rw [resultant_mul_right F G G (2 * d) hF_deg.le, sq]
    have hpad := resultant_add_right_deg F (G * G) (2 * d) (G.natDegree + G.natDegree)
      (6 * d - 2 - 2 * G.natDegree) (natDegree_mul_le.trans le_rfl)
    rw [show G.natDegree + G.natDegree + (6 * d - 2 - 2 * G.natDegree) = 6 * d - 2 by omega,
      hmulG, ← sq G, hid2] at hpad
    rw [resultant_add_mul_right F (C (-4 : A) * (P * W)) (P.derivative ^ 2) (2 * d) (6 * d - 2)
      (by omega) hF_deg.le, resultant_C_mul_right] at hpad
    refine ⟨(-1 : A) ^ (2 * d) * F.resultant (P * W) (2 * d) (6 * d - 2), ?_⟩
    rw [← hpad]
    have hneg4 : (-4 : A) ^ (2 * d) = (2 : A) ^ (4 * d) * (-1 : A) ^ (2 * d) := by
      rw [show (-4 : A) = (2 : A) ^ 2 * (-1) by ring, mul_pow, ← pow_mul]
      ring
    rw [hneg4]
    ring
  have hF_pow_mod2 : ∀ m : ℕ,
      MvPolynomial.map (Int.castRingHom (ZMod 2)) (F.coeff (2 * d) ^ m) ≠ 0 := by
    intro m
    rw [map_pow]
    exact pow_ne_zero m hF_top_mod2
  have h2d_dvd_ResFG : (2 : A) ^ (2 * d) ∣ F.resultant G (2 * d) G.natDegree := by
    have hsq_dvd := mvPoly_two_pow_dvd_of_mul_not_dvd (4 * d)
      (hF_pow_mod2 (6 * d - 2 - 2 * G.natDegree)) hResFG_sq
    rw [show 4 * d = 2 * (2 * d) by omega] at hsq_dvd
    exact mvPoly_two_pow_dvd_of_sq (2 * d) hsq_dvd
  have hid1 : Q * H = C (2 : A) * G + F * Q.derivative := by
    dsimp [Q, H, G, F]
    rw [map_ofNat]
    ring
  have h2d_dvd_ResFH : (2 : A) ^ (2 * d) ∣ F.resultant H (2 * d) (2 * d - 1) := by
    have hpad_QH :
        F.resultant (Q * H) (2 * d) (3 * d - 1) =
          F.coeff (2 * d) ^ (2 * d - 1 - H.natDegree) *
            (F.resultant Q (2 * d) d * F.resultant H (2 * d) H.natDegree) := by
      have hm := resultant_mul_right F Q H (2 * d) hF_deg.le
      have hp := resultant_add_right_deg F (Q * H) (2 * d) (Q.natDegree + H.natDegree)
        (2 * d - 1 - H.natDegree) (natDegree_mul_le.trans le_rfl)
      rw [hQ_deg] at hm hp
      rw [show d + H.natDegree + (2 * d - 1 - H.natDegree) = 3 * d - 1 by omega, hm] at hp
      exact hp
    have hpad_H :
        F.resultant H (2 * d) (2 * d - 1) =
          F.coeff (2 * d) ^ (2 * d - 1 - H.natDegree) * F.resultant H (2 * d) H.natDegree := by
      have hp := resultant_add_right_deg F H (2 * d) H.natDegree (2 * d - 1 - H.natDegree) le_rfl
      rwa [show H.natDegree + (2 * d - 1 - H.natDegree) = 2 * d - 1 by omega] at hp
    have hpad_G :
        F.resultant G (2 * d) (3 * d - 1) =
          F.coeff (2 * d) ^ (3 * d - 1 - G.natDegree) * F.resultant G (2 * d) G.natDegree := by
      have hp := resultant_add_right_deg F G (2 * d) G.natDegree (3 * d - 1 - G.natDegree) le_rfl
      rwa [show G.natDegree + (3 * d - 1 - G.natDegree) = 3 * d - 1 by omega] at hp
    have hQd_deg : Q.derivative.natDegree + 2 * d ≤ 3 * d - 1 := by
      have := natDegree_derivative_le Q
      omega
    have hQH_eq :
        F.resultant (Q * H) (2 * d) (3 * d - 1) =
          (2 : A) ^ (2 * d) * F.resultant G (2 * d) (3 * d - 1) := by
      rw [hid1, resultant_add_mul_right F (C (2 : A) * G) Q.derivative (2 * d) (3 * d - 1)
        hQd_deg hF_deg.le, resultant_C_mul_right]
    rw [hpad_QH, hResFQ] at hQH_eq
    have hcomb :
        (2 : A) ^ (2 * d) * (P.resultant Q (2 * d) d * F.resultant H (2 * d) (2 * d - 1)) =
          (2 : A) ^ (2 * d) * F.resultant G (2 * d) (3 * d - 1) := by
      rw [hpad_H]
      linear_combination hQH_eq
    have hcancel := mul_left_cancel₀ (mvPoly_two_pow_ne_zero (2 * d)) hcomb
    rw [hpad_G] at hcancel
    obtain ⟨U, hU⟩ := h2d_dvd_ResFG
    have hdvd_prod : (2 : A) ^ (2 * d) ∣
        P.resultant Q (2 * d) d * F.resultant H (2 * d) (2 * d - 1) :=
      ⟨F.coeff (2 * d) ^ (3 * d - 1 - G.natDegree) * U, by rw [hcancel, hU]; ring⟩
    exact mvPoly_two_pow_dvd_of_mul_not_dvd (2 * d) hResPQ_mod2 hdvd_prod
  have hrel := mul_coeff_discDeg_eq_resultant (by omega : 1 ≤ 2 * d) hF_deg.le
  rw [hF_deriv, resultant_C_mul_right] at hrel
  obtain ⟨V, hV⟩ := h2d_dvd_ResFH
  have hdvd_top :
      (2 : A) ^ (4 * d) ∣ F.coeff (2 * d) * discDeg (2 * d) F := by
    refine ⟨(-1 : A) ^ (2 * d * (2 * d - 1) / 2) * V, ?_⟩
    have h1 :
        (-1 : A) ^ (2 * d * (2 * d - 1) / 2) * (-1 : A) ^ (2 * d * (2 * d - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc F.coeff (2 * d) * discDeg (2 * d) F
        = (-1 : A) ^ (2 * d * (2 * d - 1) / 2) *
            ((-1 : A) ^ (2 * d * (2 * d - 1) / 2) * F.coeff (2 * d) * discDeg (2 * d) F) := by
              linear_combination -F.coeff (2 * d) * discDeg (2 * d) F * h1
      _ = (-1 : A) ^ (2 * d * (2 * d - 1) / 2) *
            ((2 : A) ^ (2 * d) * ((2 : A) ^ (2 * d) * V)) := by
            rw [hrel, hV]
      _ = (2 : A) ^ (4 * d) * ((-1 : A) ^ (2 * d * (2 * d - 1) / 2) * V) := by
            rw [show 4 * d = 2 * d + 2 * d by omega, pow_add]
            ring
  exact mvPoly_two_pow_dvd_of_mul_not_dvd (4 * d) hF_top_mod2 hdvd_top

/-- The universal hyperelliptic discriminant polynomial in
`MvPolynomial (UnivWeierstrassVar g) ℤ`, obtained by dividing each integer coefficient of
`discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2)` by `2 ^ (4 * (g + 1))`. -/
noncomputable def univHyperellipticDiscrPoly (g : ℕ) : MvPolynomial (UnivWeierstrassVar g) ℤ :=
  let D := discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2)
  ∑ m ∈ D.support, MvPolynomial.monomial m (D.coeff m / (2 : ℤ) ^ (4 * (g + 1)))

/-- Exact universal polynomial identity
`2 ^ (4 * (g + 1)) * univHyperellipticDiscrPoly g = discDeg (2 * g + 2) (4 * P + Q ^ 2)`. -/
theorem two_pow_mul_univHyperellipticDiscrPoly (g : ℕ) :
    (2 : MvPolynomial (UnivWeierstrassVar g) ℤ) ^ (4 * (g + 1)) * univHyperellipticDiscrPoly g =
      discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2) := by
  obtain ⟨W, hW⟩ := two_pow_dvd_discDeg_univWeierstrass g
  set D := discDeg (2 * g + 2) (4 * univWeierstrassP g + univWeierstrassQ g ^ 2)
  have hC : (2 : MvPolynomial (UnivWeierstrassVar g) ℤ) ^ (4 * (g + 1)) =
      MvPolynomial.C ((2 : ℤ) ^ (4 * (g + 1))) := by simp
  have hdvd_coeff : ∀ m, (2 : ℤ) ^ (4 * (g + 1)) ∣ D.coeff m := by
    intro m
    refine ⟨W.coeff m, ?_⟩
    have hm := congrArg (fun p : MvPolynomial (UnivWeierstrassVar g) ℤ ↦ p.coeff m) hW
    rwa [hC, MvPolynomial.coeff_C_mul] at hm
  ext m
  rw [hC, MvPolynomial.coeff_C_mul, univHyperellipticDiscrPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ D.support
  · rw [Finset.sum_eq_single m (fun b _ hb ↦ ite_eq_right hb)
      (fun habs ↦ False.elim (habs hm)), ite_eq_left rfl, Int.mul_ediv_cancel' (hdvd_coeff m)]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbm : b = m ↦ hm (hbm ▸ hb), mul_zero,
      MvPolynomial.notMem_support_iff.mp hm]

section OverCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **universal hyperelliptic discriminant** `Δ_g(Q, P) : R` of a generalized Weierstrass
equation $y^2 + Q(x) y = P(x)$ of formal genus `g` (`deg Q ≤ g + 1`, `deg P ≤ 2g + 2`), defined over
every commutative ring `R` (including characteristic `2`) by evaluating
`PaperLib.Polynomial.univHyperellipticDiscrPoly g`. -/
noncomputable def hyperellipticDiscr (g : ℕ) (Q P : R[X]) : R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j))
    (univHyperellipticDiscrPoly g)

/-- Definitional unfolding of `PaperLib.Polynomial.hyperellipticDiscr`. -/
theorem hyperellipticDiscr_def (g : ℕ) (Q P : R[X]) :
    hyperellipticDiscr g Q P =
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j))
        (univHyperellipticDiscrPoly g) := by
  rfl

/-- `PaperLib.Polynomial.hyperellipticDiscr` commutes with every ring homomorphism
`φ : R →+* S`. -/
@[simp]
theorem hyperellipticDiscr_map (g : ℕ) (Q P : R[X]) (φ : R →+* S) :
    hyperellipticDiscr g (Q.map φ) (P.map φ) = φ (hyperellipticDiscr g Q P) := by
  rw [hyperellipticDiscr_def, hyperellipticDiscr_def, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun v ↦ ?_
  cases v <;> simp

private theorem map_eval_univWeierstrassQ {g : ℕ} {Q : R[X]} (P : R[X])
    (hQ : Q.natDegree ≤ g + 1) :
    (univWeierstrassQ g).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i)
          (fun j : Fin (2 * g + 3) ↦ P.coeff j))) = Q := by
  ext k
  rw [coeff_map, coeff_univWeierstrassQ]
  split_ifs with hk
  · simp
  · rw [map_zero, eq_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem map_eval_univWeierstrassP {g : ℕ} (Q : R[X]) {P : R[X]}
    (hP : P.natDegree ≤ 2 * g + 2) :
    (univWeierstrassP g).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i)
          (fun j : Fin (2 * g + 3) ↦ P.coeff j))) = P := by
  ext k
  rw [coeff_map, coeff_univWeierstrassP]
  split_ifs with hk
  · simp
  · rw [map_zero, eq_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Over any commutative ring `R`, if `Q.natDegree ≤ g + 1` and `P.natDegree ≤ 2 * g + 2`, then
`2 ^ (4 * (g + 1)) * hyperellipticDiscr g Q P = discDeg (2 * g + 2) (4 * P + Q ^ 2)`. -/
theorem two_pow_mul_hyperellipticDiscr {g : ℕ} {Q P : R[X]}
    (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2) :
    (2 : R) ^ (4 * (g + 1)) * hyperellipticDiscr g Q P =
      discDeg (2 * g + 2) (4 * P + Q ^ 2) := by
  let φ : MvPolynomial (UnivWeierstrassVar g) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j))
  have h := congrArg φ (two_pow_mul_univHyperellipticDiscrPoly g)
  rw [map_mul, map_pow, map_ofNat, ← discDeg_map] at h
  have h4 : (4 * univWeierstrassP g + univWeierstrassQ g ^ 2).map φ = 4 * P + Q ^ 2 := by
    have hc4 : (4 : (MvPolynomial (UnivWeierstrassVar g) ℤ)[X]) = C 4 := rfl
    rw [_root_.Polynomial.map_add, hc4, _root_.Polynomial.map_mul, map_C, map_ofNat,
      _root_.Polynomial.map_pow, map_eval_univWeierstrassP Q hP, map_eval_univWeierstrassQ P hQ]
    rfl
  rw [h4] at h
  exact h

private theorem lift_two_pow_cancel_identity {σ : Type*} (M₁ M₂ : MvPolynomial σ ℤ) (k : ℕ)
    (h : (2 : MvPolynomial σ ℤ) ^ k * M₁ = (2 : MvPolynomial σ ℤ) ^ k * M₂) :
    M₁ = M₂ :=
  mul_left_cancel₀ (mvPoly_two_pow_ne_zero k) h

/-- When `Q = 0` and `P.natDegree ≤ 2 * g + 2`,
`hyperellipticDiscr g 0 P = 2 ^ (4 * g) * discDeg (2 * g + 2) P`. -/
theorem hyperellipticDiscr_zero_left {g : ℕ} {P : R[X]} (hP : P.natDegree ≤ 2 * g + 2) :
    hyperellipticDiscr g 0 P = (2 : R) ^ (4 * g) * discDeg (2 * g + 2) P := by
  let A := MvPolynomial (Fin (2 * g + 3)) ℤ
  let PU := univPolyDeg (2 * g + 2)
  have hPU : PU.natDegree ≤ 2 * g + 2 := (natDegree_univPolyDeg _).le
  have hkey : hyperellipticDiscr g (0 : A[X]) PU =
      (2 : A) ^ (4 * g) * discDeg (2 * g + 2) PU := by
    apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
    rw [two_pow_mul_hyperellipticDiscr (by simp) hPU, zero_pow two_ne_zero, add_zero]
    have h4 : (4 * PU : A[X]) = C 4 * PU := rfl
    rw [h4, discDeg_C_mul (by omega) 4 hPU]
    have hexp : (4 : A) ^ (2 * (2 * g + 2) - 2) = (2 : A) ^ (4 * (g + 1)) * (2 : A) ^ (4 * g) := by
      rw [show (4 : A) = (2 : A) ^ 2 by ring, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hexp, mul_assoc]
  let φ : MvPolynomial (Fin (2 * g + 3)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun j ↦ P.coeff j)
  have h := congrArg φ hkey
  rw [map_mul, map_pow, map_ofNat, ← hyperellipticDiscr_map, _root_.Polynomial.map_zero,
    ← discDeg_map, map_eval₂Hom_univPolyDeg hP] at h
  exact h

private theorem map_rename_eval₂Hom_univWeierstrassQ {σ : Type*} {g : ℕ}
    (ι : UnivWeierstrassVar g → σ) (v : σ → R) {Q : R[X]}
    (hQ : Q.natDegree ≤ g + 1)
    (hv : ∀ i : Fin (g + 2), v (ι (Sum.inl i)) = Q.coeff i) :
    ((univWeierstrassQ g).map (MvPolynomial.rename (R := ℤ) ι).toRingHom).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) v) = Q := by
  ext k
  rw [coeff_map, coeff_map, coeff_univWeierstrassQ]
  split_ifs with hk
  · simp [hv]
  · rw [map_zero, map_zero, eq_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem map_rename_eval₂Hom_univWeierstrassP {σ : Type*} {g : ℕ}
    (ι : UnivWeierstrassVar g → σ) (v : σ → R) {P : R[X]}
    (hP : P.natDegree ≤ 2 * g + 2)
    (hv : ∀ j : Fin (2 * g + 3), v (ι (Sum.inr j)) = P.coeff j) :
    ((univWeierstrassP g).map (MvPolynomial.rename (R := ℤ) ι).toRingHom).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) v) = P := by
  ext k
  rw [coeff_map, coeff_map, coeff_univWeierstrassP]
  split_ifs with hk
  · simp [hv]
  · rw [map_zero, map_zero, eq_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Invariance of `PaperLib.Polynomial.hyperellipticDiscr` under $y$-coordinate shifts
$z = y + H(x)$ ($R(x) = Q(x) - 2 H(x)$, $S(x) = P(x) + Q(x) H(x) - H(x)^2$) for
`H.natDegree ≤ g + 1`, valid in *every* characteristic (including characteristic `2`). -/
theorem hyperellipticDiscr_changeY {g : ℕ} {Q P H : R[X]}
    (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2) (hH : H.natDegree ≤ g + 1) :
    hyperellipticDiscr g (Q - 2 * H) (P + Q * H - H ^ 2) = hyperellipticDiscr g Q P := by
  let σ := UnivWeierstrassVar g ⊕ Fin (g + 2)
  let A := MvPolynomial σ ℤ
  let QU : A[X] := (univWeierstrassQ g).map (MvPolynomial.rename (R := ℤ) Sum.inl).toRingHom
  let PU : A[X] := (univWeierstrassP g).map (MvPolynomial.rename (R := ℤ) Sum.inl).toRingHom
  let HU : A[X] := (univPolyDeg (g + 1)).map (MvPolynomial.rename (R := ℤ) Sum.inr).toRingHom
  have hQU : QU.natDegree ≤ g + 1 :=
    natDegree_map_le.trans (natDegree_univWeierstrassQ g).le
  have hPU : PU.natDegree ≤ 2 * g + 2 :=
    natDegree_map_le.trans (natDegree_univWeierstrassP g).le
  have hHU : HU.natDegree ≤ g + 1 :=
    natDegree_map_le.trans (natDegree_univPolyDeg (g + 1)).le
  have hRU : (QU - 2 * HU).natDegree ≤ g + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le hQU ?_)
    change (C (2 : A) * HU).natDegree ≤ g + 1
    exact (natDegree_C_mul_le _ _).trans hHU
  have hSU : (PU + QU * HU - HU ^ 2).natDegree ≤ 2 * g + 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le hPU ?_)
      exact natDegree_mul_le.trans (by omega)
    · rw [sq]
      exact natDegree_mul_le.trans (by omega)
  have hkey : hyperellipticDiscr g (QU - 2 * HU) (PU + QU * HU - HU ^ 2) =
      hyperellipticDiscr g QU PU := by
    apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
    rw [two_pow_mul_hyperellipticDiscr hRU hSU, two_pow_mul_hyperellipticDiscr hQU hPU]
    congr 1
    ring
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim
      (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j))
      (fun k : Fin (g + 2) ↦ H.coeff k))
  have hmapQ : QU.map φ = Q := map_rename_eval₂Hom_univWeierstrassQ _ _ hQ (fun _ ↦ rfl)
  have hmapP : PU.map φ = P := map_rename_eval₂Hom_univWeierstrassP _ _ hP (fun _ ↦ rfl)
  have hmapH : HU.map φ = H := by
    ext k
    rw [coeff_map, coeff_map, coeff_univPolyDeg]
    split_ifs with hk
    · simp [φ]
    · rw [map_zero, map_zero, eq_comm]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h := congrArg φ hkey
  rw [← hyperellipticDiscr_map, ← hyperellipticDiscr_map] at h
  have h2 : (2 * HU).map φ = 2 * H := by
    change (C (2 : A) * HU).map φ = C (2 : R) * H
    rw [_root_.Polynomial.map_mul, map_C, map_ofNat, hmapH]
  simpa only [_root_.Polynomial.map_sub, _root_.Polynomial.map_add, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_pow, h2, hmapQ, hmapP, hmapH] using h

/-- Translation invariance of `PaperLib.Polynomial.hyperellipticDiscr` under `x ↦ x + c`
(`taylor c`). -/
theorem hyperellipticDiscr_taylor {g : ℕ} (c : R) {Q P : R[X]}
    (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2) :
    hyperellipticDiscr g (taylor c Q) (taylor c P) = hyperellipticDiscr g Q P := by
  let σ := Option (UnivWeierstrassVar g)
  let A := MvPolynomial σ ℤ
  let cU : A := MvPolynomial.X none
  let QU : A[X] := (univWeierstrassQ g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
  let PU : A[X] := (univWeierstrassP g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
  have hQU : QU.natDegree ≤ g + 1 :=
    natDegree_map_le.trans (natDegree_univWeierstrassQ g).le
  have hPU : PU.natDegree ≤ 2 * g + 2 :=
    natDegree_map_le.trans (natDegree_univWeierstrassP g).le
  have hkey :
      hyperellipticDiscr g (taylor cU QU) (taylor cU PU) = hyperellipticDiscr g QU PU := by
    apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
    rw [two_pow_mul_hyperellipticDiscr (natDegree_taylor QU cU ▸ hQU)
        (natDegree_taylor PU cU ▸ hPU),
      two_pow_mul_hyperellipticDiscr hQU hPU]
    have ht : 4 * taylor cU PU + (taylor cU QU) ^ 2 = taylor cU (4 * PU + QU ^ 2) := by
      have h4 : (4 : A[X]) = C 4 := rfl
      rw [(taylor cU).map_add, h4, taylor_mul, taylor_C, taylor_pow]
    have hF_deg : (4 * PU + QU ^ 2).natDegree ≤ 2 * g + 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · change (C (4 : A) * PU).natDegree ≤ 2 * g + 2
        exact (natDegree_C_mul_le _ _).trans hPU
      · rw [sq]
        exact natDegree_mul_le.trans (by omega)
    rw [ht, discDeg_taylor cU hF_deg]
  let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun o ↦ Option.elim o c
      (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j)))
  have hmapQ : QU.map φ = Q := map_rename_eval₂Hom_univWeierstrassQ _ _ hQ (fun _ ↦ rfl)
  have hmapP : PU.map φ = P := map_rename_eval₂Hom_univWeierstrassP _ _ hP (fun _ ↦ rfl)
  have h := congrArg φ hkey
  rw [← hyperellipticDiscr_map, ← hyperellipticDiscr_map, map_taylor, map_taylor, hmapQ,
    hmapP] at h
  simpa [φ, cU] using h

/-- Reciprocal-chart invariance of `PaperLib.Polynomial.hyperellipticDiscr` under
`(Q, P) ↦ (Q.reflect (g + 1), P.reflect (2 * g + 2))`. -/
theorem hyperellipticDiscr_reflect {g : ℕ} {Q P : R[X]}
    (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2) :
    hyperellipticDiscr g (Q.reflect (g + 1)) (P.reflect (2 * g + 2)) =
      hyperellipticDiscr g Q P := by
  let A := MvPolynomial (UnivWeierstrassVar g) ℤ
  let QU := univWeierstrassQ g
  let PU := univWeierstrassP g
  have hQU : QU.natDegree ≤ g + 1 := (natDegree_univWeierstrassQ g).le
  have hPU : PU.natDegree ≤ 2 * g + 2 := (natDegree_univWeierstrassP g).le
  have hQU_ref : (QU.reflect (g + 1)).natDegree ≤ g + 1 :=
    natDegree_reflect_le.trans (max_le le_rfl hQU)
  have hPU_ref : (PU.reflect (2 * g + 2)).natDegree ≤ 2 * g + 2 :=
    natDegree_reflect_le.trans (max_le le_rfl hPU)
  have hkey : hyperellipticDiscr g (QU.reflect (g + 1)) (PU.reflect (2 * g + 2)) =
      hyperellipticDiscr g QU PU := by
    apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
    rw [two_pow_mul_hyperellipticDiscr hQU_ref hPU_ref, two_pow_mul_hyperellipticDiscr hQU hPU]
    have href_eq :
        4 * PU.reflect (2 * g + 2) + (QU.reflect (g + 1)) ^ 2 =
          (4 * PU + QU ^ 2).reflect (2 * g + 2) := by
      have h4 : (4 : A[X]) = C 4 := rfl
      rw [reflect_add, h4, ← zero_add (2 * g + 2), reflect_mul (C 4) PU (natDegree_C 4).le hPU,
        reflect_C, pow_zero, mul_one, zero_add, sq, sq,
        show 2 * g + 2 = (g + 1) + (g + 1) by omega, reflect_mul QU QU hQU hQU]
    have hF_deg : (4 * PU + QU ^ 2).natDegree ≤ 2 * g + 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · change (C (4 : A) * PU).natDegree ≤ 2 * g + 2
        exact (natDegree_C_mul_le _ _).trans hPU
      · rw [sq]; exact natDegree_mul_le.trans (by omega)
    rw [href_eq, discDeg_reflect hF_deg]
  let φ : MvPolynomial (UnivWeierstrassVar g) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j))
  have h := congrArg φ hkey
  rw [← hyperellipticDiscr_map, ← hyperellipticDiscr_map, ← reflect_map, ← reflect_map,
    map_eval_univWeierstrassQ P hQ, map_eval_univWeierstrassP Q hP] at h
  exact h

/-- Weighted scaling law for `PaperLib.Polynomial.hyperellipticDiscr`: if
`Q.comp (C α * X) = C β * Q₁` and `P.comp (C α * X) = C (β ^ 2) * P₁` with `Q` and `Q₁` of degree
`≤ g + 1` and `P` and `P₁` of degree `≤ 2 * g + 2`, then
`β ^ (4 * (2 * g + 1)) * hyperellipticDiscr g Q₁ P₁ =`
`α ^ (2 * (g + 1) * (2 * g + 1)) * hyperellipticDiscr g Q P`. -/
theorem hyperellipticDiscr_scaleXY {g : ℕ} (α β : R) {Q P Q₁ P₁ : R[X]}
    (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2)
    (hQ₁ : Q₁.natDegree ≤ g + 1) (hP₁ : P₁.natDegree ≤ 2 * g + 2)
    (hQ_rel : Q.comp (C α * X) = C β * Q₁) (hP_rel : P.comp (C α * X) = C (β ^ 2) * P₁) :
    β ^ (4 * (2 * g + 1)) * hyperellipticDiscr g Q₁ P₁ =
      α ^ (2 * (g + 1) * (2 * g + 1)) * hyperellipticDiscr g Q P := by
  have hX_scale :
      hyperellipticDiscr g (Q.comp (C α * X)) (P.comp (C α * X)) =
        α ^ (2 * (g + 1) * (2 * g + 1)) * hyperellipticDiscr g Q P := by
    let σ := Option (UnivWeierstrassVar g)
    let A := MvPolynomial σ ℤ
    let αU : A := MvPolynomial.X none
    let QU : A[X] := (univWeierstrassQ g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
    let PU : A[X] := (univWeierstrassP g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
    have hQU : QU.natDegree ≤ g + 1 :=
      natDegree_map_le.trans (natDegree_univWeierstrassQ g).le
    have hPU : PU.natDegree ≤ 2 * g + 2 :=
      natDegree_map_le.trans (natDegree_univWeierstrassP g).le
    have hQU_sc : (QU.comp (C αU * X)).natDegree ≤ g + 1 := by
      have hd1 : (C αU * X : A[X]).natDegree ≤ 1 := by compute_degree!
      calc (QU.comp (C αU * X)).natDegree
          ≤ QU.natDegree * (C αU * X).natDegree := natDegree_comp_le
        _ ≤ (g + 1) * 1 := Nat.mul_le_mul hQU hd1
        _ = g + 1 := Nat.mul_one _
    have hPU_sc : (PU.comp (C αU * X)).natDegree ≤ 2 * g + 2 := by
      have hd1 : (C αU * X : A[X]).natDegree ≤ 1 := by compute_degree!
      calc (PU.comp (C αU * X)).natDegree
          ≤ PU.natDegree * (C αU * X).natDegree := natDegree_comp_le
        _ ≤ (2 * g + 2) * 1 := Nat.mul_le_mul hPU hd1
        _ = 2 * g + 2 := Nat.mul_one _
    have hkey : hyperellipticDiscr g (QU.comp (C αU * X)) (PU.comp (C αU * X)) =
        αU ^ (2 * (g + 1) * (2 * g + 1)) * hyperellipticDiscr g QU PU := by
      apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
      have hcomm :
          (2 : A) ^ (4 * (g + 1)) *
              (αU ^ (2 * (g + 1) * (2 * g + 1)) * hyperellipticDiscr g QU PU) =
            αU ^ (2 * (g + 1) * (2 * g + 1)) *
              ((2 : A) ^ (4 * (g + 1)) * hyperellipticDiscr g QU PU) := by ring
      rw [two_pow_mul_hyperellipticDiscr hQU_sc hPU_sc, hcomm,
        two_pow_mul_hyperellipticDiscr hQU hPU]
      have hsc_eq :
          4 * PU.comp (C αU * X) + (QU.comp (C αU * X)) ^ 2 =
            (4 * PU + QU ^ 2).comp (C αU * X) := by
        have h4 : (4 : A[X]) = C 4 := rfl
        rw [add_comp, h4, mul_comp, C_comp, sq, sq, mul_comp]
      have hF_deg : (4 * PU + QU ^ 2).natDegree ≤ 2 * g + 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · change (C (4 : A) * PU).natDegree ≤ 2 * g + 2
          exact (natDegree_C_mul_le _ _).trans hPU
        · rw [sq]; exact natDegree_mul_le.trans (by omega)
      have hexp : (2 * g + 2) * (2 * g + 2 - 1) = 2 * (g + 1) * (2 * g + 1) := by
        rw [show 2 * g + 2 - 1 = 2 * g + 1 by omega]
        ring
      rw [hsc_eq, discDeg_scale αU hF_deg, hexp]
    let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun o ↦ Option.elim o α
        (Sum.elim (fun i : Fin (g + 2) ↦ Q.coeff i) (fun j : Fin (2 * g + 3) ↦ P.coeff j)))
    have hmapQ : QU.map φ = Q := map_rename_eval₂Hom_univWeierstrassQ _ _ hQ (fun _ ↦ rfl)
    have hmapP : PU.map φ = P := map_rename_eval₂Hom_univWeierstrassP _ _ hP (fun _ ↦ rfl)
    have hmQ : (QU.comp (C αU * X)).map φ = Q.comp (C α * X) := by
      rw [_root_.Polynomial.map_comp, _root_.Polynomial.map_mul, map_C, map_X, hmapQ]
      simp [φ, αU]
    have hmP : (PU.comp (C αU * X)).map φ = P.comp (C α * X) := by
      rw [_root_.Polynomial.map_comp, _root_.Polynomial.map_mul, map_C, map_X, hmapP]
      simp [φ, αU]
    have h := congrArg φ hkey
    rw [← hyperellipticDiscr_map, hmQ, hmP, map_mul, map_pow, ← hyperellipticDiscr_map,
      hmapQ, hmapP] at h
    simpa [φ, αU] using h
  have hY_scale :
      hyperellipticDiscr g (C β * Q₁) (C (β ^ 2) * P₁) =
        β ^ (4 * (2 * g + 1)) * hyperellipticDiscr g Q₁ P₁ := by
    let σ := Option (UnivWeierstrassVar g)
    let A := MvPolynomial σ ℤ
    let βU : A := MvPolynomial.X none
    let Q1U : A[X] := (univWeierstrassQ g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
    let P1U : A[X] := (univWeierstrassP g).map (MvPolynomial.rename (R := ℤ) some).toRingHom
    have hQ1U : Q1U.natDegree ≤ g + 1 :=
      natDegree_map_le.trans (natDegree_univWeierstrassQ g).le
    have hP1U : P1U.natDegree ≤ 2 * g + 2 :=
      natDegree_map_le.trans (natDegree_univWeierstrassP g).le
    have hkey : hyperellipticDiscr g (C βU * Q1U) (C (βU ^ 2) * P1U) =
        βU ^ (4 * (2 * g + 1)) * hyperellipticDiscr g Q1U P1U := by
      apply lift_two_pow_cancel_identity _ _ (4 * (g + 1))
      have hcomm :
          (2 : A) ^ (4 * (g + 1)) *
              (βU ^ (4 * (2 * g + 1)) * hyperellipticDiscr g Q1U P1U) =
            βU ^ (4 * (2 * g + 1)) *
              ((2 : A) ^ (4 * (g + 1)) * hyperellipticDiscr g Q1U P1U) := by ring
      rw [two_pow_mul_hyperellipticDiscr ((natDegree_C_mul_le _ _).trans hQ1U)
          ((natDegree_C_mul_le _ _).trans hP1U),
        hcomm, two_pow_mul_hyperellipticDiscr hQ1U hP1U]
      have hy_eq :
          4 * (C (βU ^ 2) * P1U) + (C βU * Q1U) ^ 2 =
            C (βU ^ 2) * (4 * P1U + Q1U ^ 2) := by
        have h4 : (4 : A[X]) = C 4 := rfl
        rw [h4, map_pow]
        ring
      have hF_deg : (4 * P1U + Q1U ^ 2).natDegree ≤ 2 * g + 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · change (C (4 : A) * P1U).natDegree ≤ 2 * g + 2
          exact (natDegree_C_mul_le _ _).trans hP1U
        · rw [sq]; exact natDegree_mul_le.trans (by omega)
      rw [hy_eq, discDeg_C_mul (by omega) (βU ^ 2) hF_deg, ← pow_mul,
        show 2 * (2 * (2 * g + 2) - 2) = 4 * (2 * g + 1) by omega]
    let φ : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun o ↦ Option.elim o β
        (Sum.elim (fun i : Fin (g + 2) ↦ Q₁.coeff i) (fun j : Fin (2 * g + 3) ↦ P₁.coeff j)))
    have hmapQ : Q1U.map φ = Q₁ := map_rename_eval₂Hom_univWeierstrassQ _ _ hQ₁ (fun _ ↦ rfl)
    have hmapP : P1U.map φ = P₁ := map_rename_eval₂Hom_univWeierstrassP _ _ hP₁ (fun _ ↦ rfl)
    have hm1 : (C βU * Q1U).map φ = C β * Q₁ := by
      rw [_root_.Polynomial.map_mul, map_C, hmapQ]
      simp [φ, βU]
    have hm2 : (C (βU ^ 2) * P1U).map φ = C (β ^ 2) * P₁ := by
      rw [_root_.Polynomial.map_mul, map_C, map_pow, hmapP]
      simp [φ, βU]
    have h := congrArg φ hkey
    rw [← hyperellipticDiscr_map, hm1, hm2, φ.map_mul, φ.map_pow, ← hyperellipticDiscr_map,
      hmapQ, hmapP] at h
    simpa [φ, βU] using h
  rw [← hY_scale, ← hQ_rel, ← hP_rel, hX_scale]

/-- Over an integral domain `R` with `1 ≤ g`, nonvanishing of `hyperellipticDiscr g Q P` forces
`((2 : R) = 0 ∧ Q ≠ 0) ∨ ((2 : R) ≠ 0 ∧ 4 * P + Q ^ 2 ≠ 0)` (separability in every
characteristic). -/
theorem ne_zero_or_ne_zero_of_hyperellipticDiscr_ne_zero [IsDomain R] {g : ℕ} (hg : 1 ≤ g)
    {Q P : R[X]} (hQ : Q.natDegree ≤ g + 1) (hP : P.natDegree ≤ 2 * g + 2)
    (hΔ : hyperellipticDiscr g Q P ≠ 0) :
    ((2 : R) = 0 ∧ Q ≠ 0) ∨ ((2 : R) ≠ 0 ∧ 4 * P + Q ^ 2 ≠ 0) := by
  rcases eq_or_ne (2 : R) 0 with h2 | h2
  · refine Or.inl ⟨h2, fun hQ0 ↦ hΔ ?_⟩
    subst hQ0
    rw [hyperellipticDiscr_zero_left hP, h2, zero_pow (by omega), zero_mul]
  · refine Or.inr ⟨h2, fun hF0 ↦ hΔ ?_⟩
    have hid := two_pow_mul_hyperellipticDiscr hQ hP
    rw [hF0, discDeg_zero (by omega)] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ h2)

end OverCommRing

end PaperLib.Polynomial

namespace PaperLib.AlgebraicGeometry

open _root_.Polynomial PaperLib.Polynomial

universe u

/-- A **generalized hyperelliptic Weierstrass equation** $y^2 + Q(x) y = P(x)$ of formal genus `g`
over a commutative ring `R`, carrying polynomials `Q, P : R[X]` with `Q.natDegree ≤ g + 1` and
`P.natDegree ≤ 2 * g + 2`. -/
@[ext]
structure HyperellipticWeierstrass (R : Type u) [CommRing R] (g : ℕ) where
  /-- The linear $y$-coefficient polynomial $Q(x)$ of degree at most $g + 1$. -/
  Q : R[X]
  /-- The right-hand polynomial $P(x)$ of degree at most $2g + 2$. -/
  P : R[X]
  /-- Degree bound $\deg Q \le g + 1$. -/
  natDegree_Q_le : Q.natDegree ≤ g + 1
  /-- Degree bound $\deg P \le 2g + 2$. -/
  natDegree_P_le : P.natDegree ≤ 2 * g + 2

namespace HyperellipticWeierstrass

variable {R : Type u} [CommRing R] {g : ℕ}

/-- Pushforward of a generalized hyperelliptic Weierstrass equation along a ring homomorphism
`φ : R →+* S`. -/
noncomputable def map {S : Type*} [CommRing S] (φ : R →+* S)
    (E : HyperellipticWeierstrass R g) : HyperellipticWeierstrass S g where
  Q := E.Q.map φ
  P := E.P.map φ
  natDegree_Q_le := natDegree_map_le.trans E.natDegree_Q_le
  natDegree_P_le := natDegree_map_le.trans E.natDegree_P_le

@[simp]
theorem map_Q {S : Type*} [CommRing S] (φ : R →+* S) (E : HyperellipticWeierstrass R g) :
    (E.map φ).Q = E.Q.map φ := by
  rfl

@[simp]
theorem map_P {S : Type*} [CommRing S] (φ : R →+* S) (E : HyperellipticWeierstrass R g) :
    (E.map φ).P = E.P.map φ := by
  rfl

/-- The universal hyperelliptic discriminant `Δ_W` of `E : HyperellipticWeierstrass R g`. -/
@[expose] noncomputable def discr (E : HyperellipticWeierstrass R g) : R :=
  hyperellipticDiscr g E.Q E.P

theorem discr_def (E : HyperellipticWeierstrass R g) :
    E.discr = hyperellipticDiscr g E.Q E.P :=
  rfl

@[simp]
theorem discr_map {S : Type*} [CommRing S] (φ : R →+* S) (E : HyperellipticWeierstrass R g) :
    (E.map φ).discr = φ E.discr :=
  hyperellipticDiscr_map g E.Q E.P φ

/-- The completed-square polynomial $4 P(x) + Q(x)^2 \in R[X]$. -/
@[expose] noncomputable def completedSquarePoly (E : HyperellipticWeierstrass R g) : R[X] :=
  4 * E.P + E.Q ^ 2

theorem completedSquarePoly_def (E : HyperellipticWeierstrass R g) :
    E.completedSquarePoly = 4 * E.P + E.Q ^ 2 :=
  rfl

theorem two_pow_mul_discr (E : HyperellipticWeierstrass R g) :
    (2 : R) ^ (4 * (g + 1)) * E.discr = discDeg (2 * g + 2) E.completedSquarePoly :=
  two_pow_mul_hyperellipticDiscr E.natDegree_Q_le E.natDegree_P_le

/-- Coordinate change $z = y + H(x)$ (`H.natDegree ≤ g + 1`), sending $(Q, P)$ to
$(Q - 2H, P + Q H - H^2)$. -/
noncomputable def changeY (E : HyperellipticWeierstrass R g) (H : R[X])
    (hH : H.natDegree ≤ g + 1) : HyperellipticWeierstrass R g where
  Q := E.Q - 2 * H
  P := E.P + E.Q * H - H ^ 2
  natDegree_Q_le := (natDegree_sub_le _ _).trans (max_le E.natDegree_Q_le
    ((natDegree_C_mul_le (2 : R) H).trans hH))
  natDegree_P_le := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le E.natDegree_P_le (natDegree_mul_le.trans (by
      have := E.natDegree_Q_le
      omega))))
    (by rw [sq]; exact natDegree_mul_le.trans (by omega)))

@[simp]
theorem changeY_Q (E : HyperellipticWeierstrass R g) (H : R[X]) (hH : H.natDegree ≤ g + 1) :
    (E.changeY H hH).Q = E.Q - 2 * H := by
  rfl

@[simp]
theorem changeY_P (E : HyperellipticWeierstrass R g) (H : R[X]) (hH : H.natDegree ≤ g + 1) :
    (E.changeY H hH).P = E.P + E.Q * H - H ^ 2 := by
  rfl

@[simp]
theorem discr_changeY (E : HyperellipticWeierstrass R g) (H : R[X]) (hH : H.natDegree ≤ g + 1) :
    (E.changeY H hH).discr = E.discr :=
  hyperellipticDiscr_changeY E.natDegree_Q_le E.natDegree_P_le hH

/-- Affine $x$-translation $x \mapsto x + c$ (`taylor c`) on `HyperellipticWeierstrass R g`. -/
@[expose] noncomputable def translateX (E : HyperellipticWeierstrass R g) (c : R) :
    HyperellipticWeierstrass R g where
  Q := taylor c E.Q
  P := taylor c E.P
  natDegree_Q_le := (natDegree_taylor E.Q c).trans_le E.natDegree_Q_le
  natDegree_P_le := (natDegree_taylor E.P c).trans_le E.natDegree_P_le

@[simp]
theorem discr_translateX (E : HyperellipticWeierstrass R g) (c : R) :
    (E.translateX c).discr = E.discr :=
  hyperellipticDiscr_taylor c E.natDegree_Q_le E.natDegree_P_le

/-- Reciprocal chart at infinity $(v, y_\infty) = (1/x, y / x^{g+1})$ on
`HyperellipticWeierstrass R g`. -/
@[expose] noncomputable def atInfinity (E : HyperellipticWeierstrass R g) :
    HyperellipticWeierstrass R g where
  Q := E.Q.reflect (g + 1)
  P := E.P.reflect (2 * g + 2)
  natDegree_Q_le := natDegree_reflect_le.trans (max_le le_rfl E.natDegree_Q_le)
  natDegree_P_le := natDegree_reflect_le.trans (max_le le_rfl E.natDegree_P_le)

@[simp]
theorem discr_atInfinity (E : HyperellipticWeierstrass R g) :
    E.atInfinity.discr = E.discr :=
  hyperellipticDiscr_reflect E.natDegree_Q_le E.natDegree_P_le

end HyperellipticWeierstrass

end PaperLib.AlgebraicGeometry
