module

public import PaperLib.Algebra.ClusterAlgebra.GeometricSeed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Fomin--Zelevinsky Laurent Phenomenon for Geometric-Type Cluster Algebras

This module proves the unconditional Fomin--Zelevinsky Laurent phenomenon under standard Lean
axioms for geometric-type cluster seeds over wide extended exchange matrices
`B : Matrix K (K ⊕ M) ℤ` whose principal part `ClusterAlgebra.principalPart B` admits a
skew-symmetrizer:

1. **Caterpillar local coprimality and unframing**: framing `B` by an identity frozen block yields
   prime universal exchange binomials in `MvPolynomial (K ⊕ (M ⊕ K)) ℤ`; analyzing the rank-2
   caterpillar seed `((s₀.mutate k).mutate j).mutate k` across all coupling regimes, strong
   induction on word length, and unframing yield `universalGeometricSeed_eq_div_clusterMonomial`.
2. **Universal and algebraically independent Laurent phenomenon**: every reachable cluster
   variable lies in `laurentSubalgebra`, giving `s.clusterAlgebra R ≤ s.upperClusterAlgebra R` for
   every algebraically independent geometric seed over any commutative ring `R`.
3. **Concrete witnesses and hypothesis sharpness**: caterpillar cancellation on
   `a2GeometricMatrix` contrasted with failure after two mutations on `nonSkewGeometricMatrix`.

## Main declarations

- `ClusterAlgebra.universalGeometricSeed_eq_div_clusterMonomial`,
  `ClusterAlgebra.universalGeometricSeed_mem_laurentSubalgebra`,
  `ClusterAlgebra.universalGeometricSeed_clusterAlgebra_le_upperClusterAlgebra`
- `ClusterAlgebra.GeometricSeed.mutateWord_x_mem_laurentSubalgebra`,
  `ClusterAlgebra.laurent_phenomenon_of_algebraicIndependent`,
  `ClusterAlgebra.clusterAlgebra_le_upperClusterAlgebra_of_algebraicIndependent`
- `ClusterAlgebra.a2GeometricMatrix`, `ClusterAlgebra.isSkewSymmetrizer_a2GeometricMatrix`,
  `ClusterAlgebra.universalGeometricSeed_a2GeometricMatrix_mutateWord_three`,
  `ClusterAlgebra.a2GeometricMatrix_clusterAlgebra_le_upperClusterAlgebra`
- `ClusterAlgebra.nonSkewGeometricMatrix`,
  `ClusterAlgebra.not_isSkewSymmetrizer_nonSkewGeometricMatrix`,
  `ClusterAlgebra.nonSkewGeometricMatrix_not_mem_laurentSubalgebra`,
  `ClusterAlgebra.nonSkewGeometricMatrix_not_clusterAlgebra_le_upperClusterAlgebra`
-/

public section

open Matrix TauCeti

namespace ClusterAlgebra

/-! ### 1. Caterpillar Local Cancellation in Framed Universal Seeds -/

section CaterpillarProof

private lemma algebraicIndependent_int_congr {ι F : Type*} {z : ι → F}
    {r₁ r₂ : CommRing F} (hr : r₁ = r₂)
    {a₁ : @Algebra ℤ F _ r₁.toSemiring} {a₂ : @Algebra ℤ F _ r₂.toSemiring}
    (h : @AlgebraicIndependent ι ℤ F z _ r₁ a₁) :
    @AlgebraicIndependent ι ℤ F z _ r₂ a₂ := by
  subst hr; obtain rfl : a₁ = a₂ := by
    let _ := r₁
    exact Algebra.algebra_ext a₁ a₂ fun n ↦ by
      rw [RingHom.eq_intCast' (@algebraMap ℤ F _ r₁.toSemiring a₁),
        RingHom.eq_intCast' (@algebraMap ℤ F _ r₁.toSemiring a₂)]
  exact h

private lemma algebraicIndependent_universal_field {K M : Type*} (B : Matrix K (K ⊕ M) ℤ) :
    @AlgebraicIndependent (K ⊕ M) ℤ (FractionRing (MvPolynomial (K ⊕ M) ℤ))
      (Sum.elim (universalGeometricSeed B).x (universalGeometricSeed B).f)
      _ (FractionRing.field (MvPolynomial (K ⊕ M) ℤ)).toCommRing
      (Ring.toIntAlgebra (FractionRing (MvPolynomial (K ⊕ M) ℤ))) :=
  algebraicIndependent_int_congr rfl (algebraicIndependent_universalGeometricSeed B)

private lemma x_ne_zero_of_ind_field {K M : Type*}
    {s : GeometricSeed K M (FractionRing (MvPolynomial (K ⊕ M) ℤ))}
    (hs : @AlgebraicIndependent (K ⊕ M) ℤ (FractionRing (MvPolynomial (K ⊕ M) ℤ))
      (Sum.elim s.x s.f) _ (FractionRing.field (MvPolynomial (K ⊕ M) ℤ)).toCommRing
      (Ring.toIntAlgebra (FractionRing (MvPolynomial (K ⊕ M) ℤ)))) (k : K) : s.x k ≠ 0 :=
  @GeometricSeed.x_ne_zero_of_algebraicIndependent ℤ K M _ _ _ (Ring.toIntAlgebra _) _ s hs k

private lemma mutate_mutate_of_ind {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [Field F] {s : GeometricSeed K M F} {d : K → ℤ} (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (k : K) : (s.mutate k).mutate k = s := by
  simpa using s.mutateWord_reverse_of_algebraicIndependent hd hs [k]

private lemma universalGeometricSeed_exchangePoly {K M : Type*} [Fintype K] [Fintype M]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    (universalGeometricSeed B).exchangePoly k =
      algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (universalExchangeMvPoly B k) := by
  simp [GeometricSeed.exchangePoly_def, universalExchangeMvPoly_def,
    GeometricSeed.clusterPosMonomial_def, GeometricSeed.clusterNegMonomial_def,
    GeometricSeed.stablePosMonomial_def, GeometricSeed.stableNegMonomial_def]

private lemma posPart_natCast_natAbs (n : ℕ) : ((n : ℤ))⁺.natAbs = n := by
  rw [posPart_eq_self.mpr (Int.natCast_nonneg n), Int.natAbs_natCast]
private lemma negPart_natCast_natAbs (n : ℕ) : ((n : ℤ))⁻.natAbs = 0 := by
  rw [negPart_eq_zero.mpr (Int.natCast_nonneg n), Int.natAbs_zero]

section ClusterMono
variable {K M : Type*} [Fintype K]

private noncomputable def clusterMono (e : K → ℕ) : MvPolynomial (K ⊕ M) ℤ :=
  ∏ k : K, MvPolynomial.X (Sum.inl k) ^ e k
private lemma eval_one_clusterMono (e : K → ℕ) :
    MvPolynomial.eval (fun _ ↦ 1) (clusterMono (M := M) e) = 1 := by simp [clusterMono]
private lemma clusterMono_ne_zero (e : K → ℕ) : clusterMono (M := M) e ≠ 0 := by
  intro h; have := eval_one_clusterMono (M := M) e; rw [h, map_zero] at this; omega
private lemma clusterMono_zero : clusterMono (M := M) (0 : K → ℕ) = 1 := by simp [clusterMono]
private lemma clusterMono_single [DecidableEq K] (k : K) (a : ℕ) :
    clusterMono (M := M) (fun r ↦ if r = k then a else 0) = MvPolynomial.X (Sum.inl k) ^ a := by
  simp only [clusterMono]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_eq_one fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1], mul_one]; simp
private lemma clusterMono_pair [DecidableEq K] {j k : K} (hjk : j ≠ k) (a b : ℕ) :
    clusterMono (M := M) (fun r ↦ if r = j then a else if r = k then b else 0) =
      MvPolynomial.X (Sum.inl j) ^ a * MvPolynomial.X (Sum.inl k) ^ b := by
  simp only [clusterMono]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.prod_eq_one fun r hr ↦ by simp only [Finset.mem_erase] at hr; simp [hr.1, hr.2.1]]
  simp [hjk.symm]
private lemma clusterMono_mul (e₁ e₂ : K → ℕ) :
    clusterMono (M := M) e₁ * clusterMono e₂ = clusterMono (fun k ↦ e₁ k + e₂ k) := by
  simp only [clusterMono, ← Finset.prod_mul_distrib, pow_add]
private lemma clusterMono_pow (e : K → ℕ) (n : ℕ) :
    clusterMono (M := M) e ^ n = clusterMono (fun k ↦ n * e k) := by
  simp only [clusterMono, ← Finset.prod_pow, ← pow_mul, mul_comm]
private lemma prod_clusterMono_pow (d : K → K → ℕ) (w : K → ℕ) :
    (∏ r : K, clusterMono (M := M) (d r) ^ w r) = clusterMono (fun t ↦ ∑ r : K, w r * d r t) := by
  simp only [clusterMono_pow]; simp only [clusterMono]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
end ClusterMono

private def HasClusterMonoDenom {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    (B : Matrix K (K ⊕ M) ℤ) (w : List K) (i : K) : Prop :=
  ∃ (P : MvPolynomial (K ⊕ M) ℤ) (e : K → ℕ),
    ((universalGeometricSeed B).mutateWord w).x i =
      algebraMap _ _ P / algebraMap _ _ (clusterMono (M := M) e)

private def framedMatrix {K M : Type*} [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) :
    Matrix K (K ⊕ (M ⊕ K)) ℤ :=
  Matrix.of fun i x ↦ match x with
    | Sum.inl k => B i (Sum.inl k)
    | Sum.inr (Sum.inl m) => B i (Sum.inr m)
    | Sum.inr (Sum.inr r) => if i = r then 1 else 0

private lemma killVar_eq_self_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ] {v₀ : σ}
    {P : MvPolynomial σ ℤ} (hdeg : P.degreeOf v₀ = 0) :
    MvPolynomial.aeval (Function.update MvPolynomial.X v₀ (0 : MvPolynomial σ ℤ)) P = P := by
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m v₀ = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support v₀ hm).trans hdeg.le)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1; refine Finsupp.prod_congr fun v _ ↦ ?_
  by_cases hv : v = v₀ <;> simp [hv, hm0]

private lemma pow_add_mul_pow_sub_pow {R : Type*} [CommRing R] (x y P : R)
    {p q : ℕ} (hq : 1 ≤ q) :
    (x + y * P ^ q) ^ p - x ^ p =
      P * ∑ t ∈ Finset.Icc 1 p, (p.choose t : R) * x ^ (p - t) * y ^ t * P ^ (q * t - 1) := by
  rw [add_comm x (y * P ^ q), add_pow]
  have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp),
    show (y * P ^ q) ^ 0 * x ^ (p - 0) * (p.choose 0 : R) = x ^ p by simp,
    add_comm (x ^ p), add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hqt : 1 ≤ q * t := Nat.mul_le_mul hq (Finset.mem_Icc.mp ht).1
  rw [show (y * P ^ q) ^ t = y ^ t * (P * P ^ (q * t - 1)) by
    rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hqt]]; ring

private lemma dvd_binomTail_of_two_le {R : Type*} [CommRing R] (x y P : R) {p q : ℕ}
    (hq : 2 ≤ q) :
    P ∣ ∑ t ∈ Finset.Icc 1 p, (p.choose t : R) * x ^ (p - t) * y ^ t * P ^ (q * t - 1) :=
  Finset.dvd_sum fun t ht ↦ dvd_mul_of_dvd_right (dvd_pow_self P (by
    have := Nat.le_mul_of_pos_right q (Finset.mem_Icc.mp ht).1; omega)) _

private lemma dvd_binomTail_one_sub {R : Type*} [CommRing R] (x y P : R) {p : ℕ} (hp : 1 ≤ p) :
    P ∣ (∑ t ∈ Finset.Icc 1 p, (p.choose t : R) * x ^ (p - t) * y ^ t * P ^ (1 * t - 1)) -
      (p : R) * x ^ (p - 1) * y := by
  have hsplit : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp),
    show (p.choose 1 : R) * x ^ (p - 1) * y ^ 1 * P ^ (1 * 1 - 1) = (p : R) * x ^ (p - 1) * y by
      simp [Nat.choose_one_right], add_sub_cancel_left]
  exact Finset.dvd_sum fun t ht ↦ by
    have := (Finset.mem_Icc.mp ht).1; exact dvd_mul_of_dvd_right (dvd_pow_self P (by omega)) _

private lemma linear_monomial_sum_deg_and_prime {σ : Type*} {y₀ : σ}
    {m₁ m₂ : σ →₀ ℕ} (hy₁ : m₁ y₀ = 0) (hy₂ : m₂ y₀ = 0) (hdisj : ∀ v, m₁ v = 0 ∨ m₂ v = 0) :
    ((MvPolynomial.X y₀ : MvPolynomial σ ℤ) * MvPolynomial.monomial m₁ 1 +
      MvPolynomial.monomial m₂ 1).degreeOf y₀ = 1 ∧
    Prime ((MvPolynomial.X y₀ : MvPolynomial σ ℤ) * MvPolynomial.monomial m₁ 1 +
      MvPolynomial.monomial m₂ 1) := by
  classical
  set P : MvPolynomial σ ℤ :=
    MvPolynomial.X y₀ * MvPolynomial.monomial m₁ 1 + MvPolynomial.monomial m₂ 1
  have hP1 : MvPolynomial.X y₀ * MvPolynomial.monomial m₁ (1 : ℤ) =
      MvPolynomial.monomial (m₁ + Finsupp.single y₀ 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  have hdegP : P.degreeOf y₀ = 1 := by
    have hd1 : (MvPolynomial.monomial (m₁ + Finsupp.single y₀ 1) (1 : ℤ)).degreeOf y₀ = 1 := by
      rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]; simp [hy₁]
    have hd2 : (MvPolynomial.monomial m₂ (1 : ℤ)).degreeOf y₀ = 0 := by
      rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]; exact hy₂
    rw [show P = MvPolynomial.monomial (m₁ + Finsupp.single y₀ 1) 1 + MvPolynomial.monomial m₂ 1
      from by rw [← hP1], MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by omega), hd1]
  refine ⟨hdegP, ?_⟩; rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  have heval1 : MvPolynomial.eval (fun _ ↦ 1) P = 2 := by simp [P, MvPolynomial.eval_monomial]
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · have h2 : IsUnit (MvPolynomial.eval (fun _ ↦ 1) P) := hu.map (MvPolynomial.eval (fun _ ↦ 1))
    rw [heval1, Int.isUnit_iff] at h2; omega
  · have hPne : P ≠ 0 := MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [hdegP]; decide)
    have hg0 : g ≠ 0 := fun hg ↦ hPne (by rw [hgh, hg, zero_mul])
    have hh0 : h ≠ 0 := fun hh ↦ hPne (by rw [hgh, hh, mul_zero])
    have hdeg_sum : g.degreeOf y₀ + h.degreeOf y₀ = 1 := by
      rw [← MvPolynomial.degreeOf_mul_eq hg0 hh0, ← hgh, hdegP]
    suffices ∀ a b : MvPolynomial σ ℤ, a * b = P → a.degreeOf y₀ = 0 → IsUnit a by
      rcases (show g.degreeOf y₀ = 0 ∨ h.degreeOf y₀ = 0 by omega) with hdg | hdh
      · exact Or.inl (this g h hgh.symm hdg)
      · exact Or.inr (this h g (by rw [mul_comm, ← hgh]) hdh)
    intro a b hab hadeg
    let killY : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ :=
      MvPolynomial.aeval (Function.update MvPolynomial.X y₀ (0 : MvPolynomial σ ℤ))
    have hk {m : σ →₀ ℕ} (hm : m y₀ = 0) :
        killY (MvPolynomial.monomial m (1 : ℤ)) = MvPolynomial.monomial m 1 :=
      killVar_eq_self_of_degreeOf_eq_zero
        (by rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]; exact hm)
    have hkillP : killY P = MvPolynomial.monomial m₂ 1 := by
      simp only [P, map_add, map_mul, hk hy₁, hk hy₂]; simp [killY]
    have ha_dvd2 : a ∣ MvPolynomial.monomial m₂ 1 := ⟨killY b, by
      have := congrArg killY hab.symm
      rwa [hkillP, map_mul, killVar_eq_self_of_degreeOf_eq_zero hadeg] at this⟩
    obtain ⟨m, u, hm2, hu, rfl⟩ := MvPolynomial.dvd_monomial_one_iff_exists.mp ha_dvd2
    have ha_dvd1 :
        MvPolynomial.monomial m u ∣ MvPolynomial.monomial (m₁ + Finsupp.single y₀ 1) 1 := by
      have hdvdP : MvPolynomial.monomial m u ∣ P := ⟨b, hab.symm⟩
      rw [show P = MvPolynomial.monomial (m₁ + Finsupp.single y₀ 1) 1 + MvPolynomial.monomial m₂ 1
        from by rw [← hP1]] at hdvdP
      exact (dvd_add_left ha_dvd2).mp hdvdP
    obtain ⟨m', _, hm1', _, hm_eq⟩ := MvPolynomial.dvd_monomial_one_iff_exists.mp ha_dvd1
    have hmm' : m = m' := by
      have hc := congrArg (fun p : MvPolynomial σ ℤ ↦ p.coeff m) hm_eq
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
      by_cases he : m' = m
      · exact he.symm
      · simp only [he, ↓reduceIte] at hc; exact absurd hc hu.ne_zero
    subst hmm'
    have hm0 : m = 0 := by
      ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]
      have hle2 : m v ≤ m₂ v := hm2 v
      have hle1 : m v ≤ m₁ v + (Finsupp.single y₀ (1 : ℕ)) v := hm1' v
      by_cases hv : v = y₀
      · subst hv; omega
      · rw [Finsupp.single_eq_of_ne hv, add_zero] at hle1; rcases hdisj v with h0 | h0 <;> omega
    rw [hm0, MvPolynomial.monomial_zero']; exact hu.map MvPolynomial.C

private lemma prod_var_pow_eq_monomial {σ : Type*} (S : Finset σ) (e : σ → ℕ) :
    (∏ v ∈ S, (MvPolynomial.X v : MvPolynomial σ ℤ) ^ e v) =
      MvPolynomial.monomial (∑ v ∈ S, Finsupp.single v (e v)) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma framed_exchange_deg_and_prime {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    (universalExchangeMvPoly (framedMatrix B) k).degreeOf
      (Sum.inr (Sum.inr k) : K ⊕ (M ⊕ K)) = 1 ∧
    Prime (universalExchangeMvPoly (framedMatrix B) k) := by
  classical
  set σ := K ⊕ (M ⊕ K); set yk : σ := Sum.inr (Sum.inr k); let row := framedMatrix B k
  have hpos :
      (∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial σ ℤ) ^ (row (Sum.inl i))⁺.natAbs) *
      (∏ m' : M ⊕ K, MvPolynomial.X (Sum.inr m') ^ (row (Sum.inr m'))⁺.natAbs) =
      MvPolynomial.X yk * ∏ v ∈ Finset.univ.erase yk, MvPolynomial.X v ^ (row v)⁺.natAbs := by
    rw [← Fintype.prod_sum_type (fun v : σ ↦
        (MvPolynomial.X v : MvPolynomial σ ℤ) ^ (row v)⁺.natAbs),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ yk),
      show (row yk)⁺.natAbs = 1 by simp [row, yk, framedMatrix], pow_one]
  have hneg :
      (∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial σ ℤ) ^ (row (Sum.inl i))⁻.natAbs) *
      (∏ m' : M ⊕ K, MvPolynomial.X (Sum.inr m') ^ (row (Sum.inr m'))⁻.natAbs) =
      ∏ v ∈ Finset.univ.erase yk, MvPolynomial.X v ^ (row v)⁻.natAbs := by
    rw [← Fintype.prod_sum_type (fun v : σ ↦
        (MvPolynomial.X v : MvPolynomial σ ℤ) ^ (row v)⁻.natAbs),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ yk),
      show (row yk)⁻.natAbs = 0 by simp [row, yk, framedMatrix], pow_zero, one_mul]
  rw [universalExchangeMvPoly_def]
  change ((∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial σ ℤ) ^ (row (Sum.inl i))⁺.natAbs) *
      (∏ m' : M ⊕ K, MvPolynomial.X (Sum.inr m') ^ (row (Sum.inr m'))⁺.natAbs) +
    (∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial σ ℤ) ^ (row (Sum.inl i))⁻.natAbs) *
      (∏ m' : M ⊕ K, MvPolynomial.X (Sum.inr m') ^
        (row (Sum.inr m'))⁻.natAbs)).degreeOf yk = 1 ∧ _
  rw [hpos, hneg, prod_var_pow_eq_monomial, prod_var_pow_eq_monomial]
  refine linear_monomial_sum_deg_and_prime (by simp [Finset.sum_apply, Finsupp.single_apply])
    (by simp [Finset.sum_apply, Finsupp.single_apply]) fun v ↦ ?_
  by_cases hv : v = yk
  · subst hv; left; simp [Finset.sum_apply, Finsupp.single_apply]
  · rw [show (∑ w ∈ Finset.univ.erase yk, Finsupp.single w (row w)⁺.natAbs) v =
        (row v)⁺.natAbs by simp [Finset.sum_apply, Finsupp.single_apply, hv],
      show (∑ w ∈ Finset.univ.erase yk, Finsupp.single w (row w)⁻.natAbs) v =
        (row v)⁻.natAbs by simp [Finset.sum_apply, Finsupp.single_apply, hv]]
    rcases le_total 0 (row v) with h0 | h0
    · right; simp [negPart_eq_zero.mpr h0]
    · left; simp [posPart_eq_zero.mpr h0]

private lemma not_dvd_of_eval_one_eq_one {σ : Type*} {P Q : MvPolynomial σ ℤ}
    (hP : MvPolynomial.eval (fun _ ↦ 1) P = 2) (hQ : MvPolynomial.eval (fun _ ↦ 1) Q = 1) :
    ¬ (P ∣ Q) := by
  intro hdvd; have := map_dvd (MvPolynomial.eval (fun _ ↦ 1)) hdvd; rw [hP, hQ] at this; omega
private lemma not_dvd_of_degreeOf_eq_zero {σ : Type*} {y : σ} {P H : MvPolynomial σ ℤ}
    (hdegP : P.degreeOf y = 1) (hdegH : H.degreeOf y = 0) (hH : H ≠ 0) : ¬ (P ∣ H) := by
  rintro ⟨K, rfl⟩
  have hP0 : P ≠ 0 := MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [hdegP]; decide)
  rw [MvPolynomial.degreeOf_mul_eq hP0 (right_ne_zero_of_mul hH), hdegP] at hdegH; omega
private lemma not_dvd_var_pow_mul_of_deg0 {σ : Type*} {y : σ} {P H : MvPolynomial σ ℤ}
    (hPrime : Prime P) (hevalP : MvPolynomial.eval (fun _ ↦ 1) P = 2) (hdegP : P.degreeOf y = 1)
    (r : ℕ) (hdegH : H.degreeOf y = 0) (hevalH : 2 ≤ MvPolynomial.eval (fun _ ↦ 1) H) :
    ¬ (P ∣ MvPolynomial.X y ^ r * H) := fun hdvd ↦ by
  rcases hPrime.dvd_or_dvd hdvd with h1 | h2
  · exact not_dvd_of_eval_one_eq_one hevalP (by simp) (hPrime.dvd_of_dvd_pow h1)
  · exact not_dvd_of_degreeOf_eq_zero hdegP hdegH
      (fun h0 ↦ by rw [h0, map_zero] at hevalH; omega) h2

private lemma aeval_clear_denom_abstract {K M F : Type*} [Fintype K] [Finite M] [Field F]
    (ι : MvPolynomial (K ⊕ M) ℤ →+* F) (hι : Function.Injective ι)
    (s : GeometricSeed K M F) (hf : ∀ m, s.f m = ι (MvPolynomial.X (Sum.inr m)))
    (Q D_r : K → MvPolynomial (K ⊕ M) ℤ) (hD_ne : ∀ r, D_r r ≠ 0)
    (hx : ∀ r, s.x r = ι (Q r) / ι (D_r r)) (P : MvPolynomial (K ⊕ M) ℤ) (e : K → ℕ) :
    (∃ G₀ : MvPolynomial (K ⊕ M) ℤ,
      ι (∏ r : K, D_r r ^ P.degreeOf (Sum.inl r)) * MvPolynomial.aeval (Sum.elim s.x s.f) P =
        ι G₀) ∧
    MvPolynomial.aeval (Sum.elim s.x s.f) (clusterMono (M := M) e) =
      ι (∏ r : K, Q r ^ e r) / ι (∏ r : K, D_r r ^ e r) := by
  cases nonempty_fintype M
  refine ⟨⟨∑ m ∈ P.support, MvPolynomial.C (P.coeff m) *
      (∏ r : K, Q r ^ m (Sum.inl r) * D_r r ^ (P.degreeOf (Sum.inl r) - m (Sum.inl r))) *
      ∏ u : M, MvPolynomial.X (Sum.inr u) ^ m (Sum.inr u), ?_⟩, ?_⟩
  · conv_lhs => arg 2; rw [P.as_sum]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, eq_intCast]
    have hprod_split : (m.prod fun v n ↦ Sum.elim s.x s.f v ^ n) =
        (∏ r : K, s.x r ^ m (Sum.inl r)) * ∏ u : M, s.f u ^ m (Sum.inr u) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type]; rfl
    rw [hprod_split]
    have hK : (∏ r : K, ι (D_r r) ^ P.degreeOf (Sum.inl r)) * (∏ r : K, s.x r ^ m (Sum.inl r)) =
        ∏ r : K, ι (Q r) ^ m (Sum.inl r) *
          ι (D_r r) ^ (P.degreeOf (Sum.inl r) - m (Sum.inl r)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hle : m (Sum.inl r) ≤ P.degreeOf (Sum.inl r) :=
        MvPolynomial.le_degreeOf_of_mem_support (Sum.inl r) hm
      have hne : ι (D_r r) ^ m (Sum.inl r) ≠ 0 :=
        pow_ne_zero _ ((map_ne_zero_iff ι hι).mpr (hD_ne r))
      rw [hx r, div_pow, show ι (D_r r) ^ P.degreeOf (Sum.inl r) =
        ι (D_r r) ^ m (Sum.inl r) * ι (D_r r) ^ (P.degreeOf (Sum.inl r) - m (Sum.inl r)) by
          rw [← pow_add, Nat.add_sub_of_le hle]]; field_simp [hne]
    have hC : ι (MvPolynomial.C (P.coeff m)) = (P.coeff m : F) := by
      rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast]
    simp only [hf, map_mul, map_prod, map_pow, hC]
    rw [mul_left_comm _ (P.coeff m : F), ← mul_assoc _ (∏ r, s.x r ^ m (Sum.inl r)), hK,
      ← mul_assoc]
  · simp only [clusterMono, map_prod, map_pow, MvPolynomial.aeval_X, Sum.elim_inl, hx, div_pow,
      Finset.prod_div_distrib]

private lemma eval_div_clusterMono_of_rat_seed {K M : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] {s : GeometricSeed K M (FractionRing (MvPolynomial (K ⊕ M) ℤ))}
    (hs : @AlgebraicIndependent (K ⊕ M) ℤ (FractionRing (MvPolynomial (K ⊕ M) ℤ))
      (Sum.elim s.x s.f) _ (FractionRing.field (MvPolynomial (K ⊕ M) ℤ)).toCommRing
      (Ring.toIntAlgebra (FractionRing (MvPolynomial (K ⊕ M) ℤ))))
    (hf : ∀ m, s.f m = algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (MvPolynomial.X (Sum.inr m)))
    {Q : K → MvPolynomial (K ⊕ M) ℤ} {d : K → K → ℕ}
    (hx : ∀ r, s.x r = algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (Q r) /
      algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (clusterMono (M := M) (d r)))
    {w : List K} {i : K} (hw : HasClusterMonoDenom s.B w i) :
    ∃ (G : MvPolynomial (K ⊕ M) ℤ) (c : K → ℕ) (e : K → ℕ),
      (s.mutateWord w).x i =
        algebraMap (MvPolynomial (K ⊕ M) ℤ) _ G /
          algebraMap (MvPolynomial (K ⊕ M) ℤ) _
            (clusterMono (M := M) c * ∏ r : K, Q r ^ e r) := by
  obtain ⟨P, e, hP⟩ := hw
  have hmap := congrArg (fun t ↦ t.x i) (s.map_liftFromUniversal_mutateWord hs w)
  simp only [GeometricSeed.map_x, Function.comp_apply, hP, map_div₀,
    GeometricSeed.liftFromUniversal_algebraMap] at hmap
  let ι := algebraMap (MvPolynomial (K ⊕ M) ℤ) (FractionRing (MvPolynomial (K ⊕ M) ℤ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨⟨G₀, hG₀⟩, hden⟩ := aeval_clear_denom_abstract ι hι s hf Q
    (fun r ↦ clusterMono (M := M) (d r)) (fun r ↦ clusterMono_ne_zero (d r)) hx P e
  let c₁ : K → ℕ := fun t ↦ ∑ r : K, P.degreeOf (Sum.inl r) * d r t
  let c₂ : K → ℕ := fun t ↦ ∑ r : K, e r * d r t
  rw [prod_clusterMono_pow d _] at hG₀; rw [prod_clusterMono_pow d e] at hden
  refine ⟨G₀ * clusterMono (M := M) c₂, c₁, e, ?_⟩; rw [← hmap, hden]
  have hDne : ι (clusterMono (M := M) c₁) ≠ 0 :=
    (map_ne_zero_iff ι hι).mpr (clusterMono_ne_zero c₁)
  change _ = ι (G₀ * clusterMono (M := M) c₂) / ι (clusterMono (M := M) c₁ * ∏ r, Q r ^ e r)
  rw [map_mul, map_mul, div_div_eq_mul_div, ← mul_div_mul_left _ _ hDne, ← mul_assoc, hG₀]

private lemma deg0_add {σ : Type*} {y : σ} {a b : MvPolynomial σ ℤ}
    (ha : a.degreeOf y = 0) (hb : b.degreeOf y = 0) : (a + b).degreeOf y = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le y a b).trans (by omega))
private lemma deg0_mul {σ : Type*} {y : σ} {a b : MvPolynomial σ ℤ}
    (ha : a.degreeOf y = 0) (hb : b.degreeOf y = 0) : (a * b).degreeOf y = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le y a b).trans (by omega))
private lemma deg0_pow {σ : Type*} {y : σ} {a : MvPolynomial σ ℤ}
    (ha : a.degreeOf y = 0) (n : ℕ) : (a ^ n).degreeOf y = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pow_le y a n).trans (by rw [ha, mul_zero]))
private lemma deg0_prod_erase {σ : Type*} [DecidableEq σ] (S : Finset σ) (y : σ) (f : σ → ℕ) :
    (∏ v ∈ S.erase y, (MvPolynomial.X v : MvPolynomial σ ℤ) ^ f v).degreeOf y = 0 :=
  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le _ _ _).trans
    (Nat.le_zero.mpr (Finset.sum_eq_zero fun _ hv ↦
      MvPolynomial.degreeOf_X_pow_of_ne _ (fun h ↦ (Finset.mem_erase.mp hv).1 h.symm))))
private lemma deg0_prod_of_exp_zero {σ : Type*} {S : Finset σ} {y : σ} (hy : y ∈ S) (f : σ → ℕ)
    (h0 : f y = 0) : (∏ v ∈ S, (MvPolynomial.X v : MvPolynomial σ ℤ) ^ f v).degreeOf y = 0 := by
  classical
  rw [← Finset.mul_prod_erase S _ hy, h0, pow_zero, one_mul]; exact deg0_prod_erase S y f

private def GeometricSeed.negB {K M F : Type*} (s : GeometricSeed K M F) : GeometricSeed K M F :=
  ⟨s.x, s.f, -s.B⟩
private lemma GeometricSeed.negB_exchangePoly {K M F : Type*} [Fintype K] [Fintype M]
    [CommSemiring F] (s : GeometricSeed K M F) (k : K) :
    s.negB.exchangePoly k = s.exchangePoly k := by
  simp only [negB, exchangePoly_def, clusterPosMonomial_def, clusterNegMonomial_def,
    stablePosMonomial_def, stableNegMonomial_def, Matrix.neg_apply, posPart_neg, negPart_neg]
  exact add_comm _ _
private lemma GeometricSeed.negB_mutate {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [Field F] (s : GeometricSeed K M F) (k : K) : s.negB.mutate k = (s.mutate k).negB := by
  rw [GeometricSeed.mutate_def, negB_exchangePoly]; ext i <;> simp [negB]
private lemma universalExchangeMvPoly_neg {K M : Type*} [Fintype K] [Fintype M]
    (C : Matrix K (K ⊕ M) ℤ) (k : K) :
    universalExchangeMvPoly (-C) k = universalExchangeMvPoly C k := by
  simp only [universalExchangeMvPoly_def, Matrix.neg_apply, posPart_neg, negPart_neg]
  exact add_comm _ _

section RowMonomial
variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

private noncomputable def rowPos (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    MvPolynomial (K ⊕ M) ℤ :=
  ∏ v ∈ Finset.univ.filter (fun v : K ⊕ M ↦ v ≠ Sum.inl k ∧ v ≠ Sum.inl j),
    MvPolynomial.X v ^ (C dir v)⁺.natAbs
private noncomputable def rowNeg (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    MvPolynomial (K ⊕ M) ℤ :=
  ∏ v ∈ Finset.univ.filter (fun v : K ⊕ M ↦ v ≠ Sum.inl k ∧ v ≠ Sum.inl j),
    MvPolynomial.X v ^ (C dir v)⁻.natAbs
private lemma eval_one_rowPos (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    MvPolynomial.eval (fun _ ↦ 1) (rowPos k j C dir) = 1 := by simp [rowPos]
private lemma eval_one_rowNeg (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    MvPolynomial.eval (fun _ ↦ 1) (rowNeg k j C dir) = 1 := by simp [rowNeg]
private lemma rowPos_neg (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    rowPos k j (-C) dir = rowNeg k j C dir := by simp [rowPos, rowNeg]
private lemma rowNeg_neg (k j : K) (C : Matrix K (K ⊕ M) ℤ) (dir : K) :
    rowNeg k j (-C) dir = rowPos k j C dir := by simp [rowPos, rowNeg]

private lemma exchangePoly_split_pair {C : Matrix K (K ⊕ M) ℤ} {k j : K} (hjk : j ≠ k)
    (t : GeometricSeed K M (FractionRing (MvPolynomial (K ⊕ M) ℤ))) (dir : K)
    (htf : t.f = (universalGeometricSeed C).f)
    (htx : ∀ r, r ≠ k → r ≠ j → t.x r = (universalGeometricSeed C).x r) :
    t.exchangePoly dir =
      t.x k ^ (t.B dir (Sum.inl k))⁺.natAbs * t.x j ^ (t.B dir (Sum.inl j))⁺.natAbs *
        algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (rowPos k j t.B dir) +
      t.x k ^ (t.B dir (Sum.inl k))⁻.natAbs * t.x j ^ (t.B dir (Sum.inl j))⁻.natAbs *
        algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (rowNeg k j t.B dir) := by
  let S : Finset (K ⊕ M) := Finset.univ.filter fun v ↦ v ≠ Sum.inl k ∧ v ≠ Sum.inl j
  have hpart (ep : ℤ → ℕ) (piF : MvPolynomial (K ⊕ M) ℤ)
      (hpi : piF = ∏ v ∈ S, MvPolynomial.X v ^ ep (t.B dir v)) :
      (∏ i : K, t.x i ^ ep (t.B dir (Sum.inl i))) *
        (∏ m : M, t.f m ^ ep (t.B dir (Sum.inr m))) =
        t.x k ^ ep (t.B dir (Sum.inl k)) * t.x j ^ ep (t.B dir (Sum.inl j)) *
          algebraMap (MvPolynomial (K ⊕ M) ℤ) _ piF := by
    have huniv : (∏ v : K ⊕ M, Sum.elim t.x t.f v ^ ep (t.B dir v)) =
        (∏ i : K, t.x i ^ ep (t.B dir (Sum.inl i))) *
          ∏ m : M, t.f m ^ ep (t.B dir (Sum.inr m)) := Fintype.prod_sum_type _
    rw [← huniv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Sum.inl k)),
      ← Finset.mul_prod_erase (Finset.univ.erase (Sum.inl k)) _
        (Finset.mem_erase.mpr ⟨fun h ↦ hjk (Sum.inl.inj h), Finset.mem_univ _⟩)]
    have hS : (Finset.univ.erase (Sum.inl k)).erase (Sum.inl j) = S := by
      ext v; simp [S, and_comm]
    rw [hS, ← mul_assoc, hpi, map_prod]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases v with r | m
    · rw [Sum.elim_inl, htx r (fun h ↦ hv.1 (congrArg Sum.inl h))
        (fun h ↦ hv.2 (congrArg Sum.inl h)), universalGeometricSeed_x, ← map_pow]
    · rw [Sum.elim_inr, htf, universalGeometricSeed_f, ← map_pow]
  rw [GeometricSeed.exchangePoly_def, GeometricSeed.clusterPosMonomial_def,
    GeometricSeed.stablePosMonomial_def, GeometricSeed.clusterNegMonomial_def,
    GeometricSeed.stableNegMonomial_def, hpart (fun z ↦ z⁺.natAbs) _ rfl,
    hpart (fun z ↦ z⁻.natAbs) _ rfl]; rfl

private lemma universalExchangeMvPoly_split_pair {C : Matrix K (K ⊕ M) ℤ} {k j : K} (hjk : j ≠ k)
    (hCkk : C k (Sum.inl k) = 0) :
    universalExchangeMvPoly C k =
      MvPolynomial.X (Sum.inl j) ^ (C k (Sum.inl j))⁺.natAbs * rowPos k j C k +
        MvPolynomial.X (Sum.inl j) ^ (C k (Sum.inl j))⁻.natAbs * rowNeg k j C k := by
  apply IsFractionRing.injective _ (FractionRing (MvPolynomial (K ⊕ M) ℤ))
  have h0 := exchangePoly_split_pair (C := C) hjk (universalGeometricSeed C) k rfl
    (fun _ _ _ ↦ rfl)
  rw [universalGeometricSeed_exchangePoly, universalGeometricSeed_B, hCkk,
    show (0 : ℤ)⁺.natAbs = 0 by decide, show (0 : ℤ)⁻.natAbs = 0 by decide] at h0
  simpa [pow_zero, one_mul, map_add, map_mul, map_pow] using h0
end RowMonomial

private lemma caterpillar_cancel_step {σ : Type*} (P₁ Xj Xk A₀ B₀ U₁ V₁ U₂ V₂ : MvPolynomial σ ℤ)
    {p q : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hPrime : Prime P₁)
    (hevalP : MvPolynomial.eval (fun _ ↦ 1) P₁ = 2)
    (hevalXk : MvPolynomial.eval (fun _ ↦ 1) Xk = 1)
    (hevalA₀ : MvPolynomial.eval (fun _ ↦ 1) A₀ = 1)
    (hevalV₁ : MvPolynomial.eval (fun _ ↦ 1) V₁ = 1)
    (hevalV₂ : MvPolynomial.eval (fun _ ↦ 1) V₂ = 1)
    (hP₁_eq : P₁ = Xj ^ p * A₀ + B₀) (hmon : U₂ * V₁ ^ p * A₀ = V₂ * B₀)
    (hq1_guard : q = 1 → ¬ (P₁ ∣ Xk ^ p * V₂ + A₀ * U₂ * ((p : MvPolynomial σ ℤ) *
      (Xk * V₁) ^ (p - 1) * U₁))) :
    ¬ (P₁ ∣ Xk ^ q * V₁ + P₁ ^ q * U₁) ∧ ∃ Qk : MvPolynomial σ ℤ,
      (Xk ^ q * V₁ + P₁ ^ q * U₁) ^ p * U₂ + Xj ^ p * Xk ^ (p * q) * V₂ =
        P₁ * Qk ∧ ¬ (P₁ ∣ Qk) := by
  let Qj := Xk ^ q * V₁ + P₁ ^ q * U₁
  have hQj_ndvd : ¬ (P₁ ∣ Qj) := fun hdvd ↦
    not_dvd_of_eval_one_eq_one hevalP (by simp [hevalXk, hevalV₁])
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self P₁ (by omega)) _)).mp hdvd)
  let Nbig := Qj ^ p * U₂ + Xj ^ p * Xk ^ (p * q) * V₂
  let tail := ∑ t ∈ Finset.Icc 1 p,
    (p.choose t : MvPolynomial σ ℤ) * (Xk ^ q * V₁) ^ (p - t) * U₁ ^ t * P₁ ^ (q * t - 1)
  let R₃ := Xk ^ (p * q) * V₂ + A₀ * U₂ * tail
  have hmul_eq : A₀ * Nbig = P₁ * R₃ := by
    have hbin := pow_add_mul_pow_sub_pow (Xk ^ q * V₁) U₁ P₁ (p := p) hq1
    have hQj_pow : Qj ^ p = (Xk ^ q * V₁) ^ p + P₁ * tail := by
      change (Xk ^ q * V₁ + P₁ ^ q * U₁) ^ p = _
      rw [mul_comm (P₁ ^ q) U₁]; linear_combination hbin
    have hqp : (Xk ^ q * V₁) ^ p * U₂ * A₀ = Xk ^ (p * q) * (V₂ * B₀) := by
      rw [mul_pow, ← pow_mul, mul_comm q p, ← hmon]; ring
    calc A₀ * Nbig = (Xk ^ q * V₁) ^ p * U₂ * A₀ + A₀ * U₂ * (P₁ * tail) +
          Xk ^ (p * q) * V₂ * (Xj ^ p * A₀) := by simp only [Nbig]; rw [hQj_pow]; ring
      _ = P₁ * R₃ := by rw [hqp, hP₁_eq]; simp only [R₃]; ring
  have hR₃_ndvd : ¬ (P₁ ∣ R₃) := by
    by_cases hq2 : 2 ≤ q
    · intro hdvd
      have hdt : P₁ ∣ A₀ * U₂ * tail :=
        dvd_mul_of_dvd_right (dvd_binomTail_of_two_le _ _ P₁ hq2) _
      exact not_dvd_of_eval_one_eq_one hevalP (by simp [hevalXk, hevalV₂])
        ((dvd_add_left hdt).mp hdvd)
    · have hq_eq1 : q = 1 := by omega
      subst hq_eq1; intro hdvdR
      have htail1 : tail = ∑ t ∈ Finset.Icc 1 p,
          (p.choose t : MvPolynomial σ ℤ) * (Xk * V₁) ^ (p - t) * U₁ ^ t * P₁ ^ (1 * t - 1) := by
        simp only [tail, pow_one]
      let M := Xk ^ p * V₂ + A₀ * U₂ * ((p : MvPolynomial σ ℤ) * (Xk * V₁) ^ (p - 1) * U₁)
      have hmod : P₁ ∣ R₃ - M := by
        rw [show R₃ - M = A₀ * U₂ * (tail - (p : MvPolynomial σ ℤ) * (Xk * V₁) ^ (p - 1) * U₁) by
          simp only [R₃, M, Nat.mul_one]; ring, htail1]
        exact dvd_mul_of_dvd_right (dvd_binomTail_one_sub (Xk * V₁) U₁ P₁ hp1) _
      have hM : P₁ ∣ M := by rw [← sub_sub_cancel R₃ M]; exact dvd_sub hdvdR hmod
      exact hq1_guard rfl hM
  obtain ⟨Qk, hQk⟩ : P₁ ∣ Nbig :=
    (hPrime.dvd_or_dvd ⟨R₃, hmul_eq⟩).resolve_left (not_dvd_of_eval_one_eq_one hevalP hevalA₀)
  refine ⟨hQj_ndvd, Qk, hQk, ?_⟩; rintro ⟨L, rfl⟩
  exact hR₃_ndvd ⟨A₀ * L, mul_left_cancel₀ hPrime.ne_zero
    (by linear_combination -hmul_eq + A₀ * hQk)⟩

private lemma s3_neg_coupling {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [DecidableEq M] {C : Matrix K (K ⊕ M) ℤ} {d : K → ℤ}
    (hd : (principalPart C).IsSkewSymmetrizer d) {k j : K} (hjk : j ≠ k)
    (hc_neg : C j (Sum.inl k) < 0) (hP₁_prime : Prime (universalExchangeMvPoly C k))
    (hq1_guard : (-C j (Sum.inl k)).natAbs = 1 →
      ¬ (universalExchangeMvPoly C k ∣
        MvPolynomial.X (Sum.inl k) ^ (C k (Sum.inl j)).natAbs *
          rowNeg k j (wideMatrixMutation (wideMatrixMutation C k) j) k +
        rowPos k j C k * rowPos k j (wideMatrixMutation (wideMatrixMutation C k) j) k *
          (((C k (Sum.inl j)).natAbs : MvPolynomial (K ⊕ M) ℤ) *
            (MvPolynomial.X (Sum.inl k) * rowNeg k j (wideMatrixMutation C k) j) ^
              ((C k (Sum.inl j)).natAbs - 1) *
            rowPos k j (wideMatrixMutation C k) j))) :
    ∃ (Qj : MvPolynomial (K ⊕ M) ℤ) (ej : K → ℕ) (Qk : MvPolynomial (K ⊕ M) ℤ) (ek : K → ℕ),
      (((universalGeometricSeed C).mutate k).mutate j |>.mutate k).x j =
        algebraMap (MvPolynomial (K ⊕ M) ℤ) _ Qj /
          algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (clusterMono (M := M) ej) ∧
      ¬ (universalExchangeMvPoly C k ∣ Qj) ∧
      (((universalGeometricSeed C).mutate k).mutate j |>.mutate k).x k =
        algebraMap (MvPolynomial (K ⊕ M) ℤ) _ Qk /
          algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (clusterMono (M := M) ek) ∧
      ¬ (universalExchangeMvPoly C k ∣ Qk) := by
  set s₀ := universalGeometricSeed C; set s₁ := s₀.mutate k
  set s₂ := s₁.mutate j; set s₃ := s₂.mutate k; set P₁ := universalExchangeMvPoly C k
  let ι := algebraMap (MvPolynomial (K ⊕ M) ℤ) (FractionRing (MvPolynomial (K ⊕ M) ℤ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hb_pos : 0 < C k (Sum.inl j) := hd.apply_pos_iff.mpr hc_neg
  set p := (C k (Sum.inl j)).natAbs; set q := (-C j (Sum.inl k)).natAbs
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hb_eq : C k (Sum.inl j) = (p : ℤ) := by omega
  have hc_eq : C j (Sum.inl k) = -(q : ℤ) := by omega
  have hs₁_xk : s₁.x k = ι P₁ / ι (MvPolynomial.X (Sum.inl k)) := by
    rw [GeometricSeed.mutate_x_same, universalGeometricSeed_exchangePoly,
      universalGeometricSeed_x, div_eq_inv_mul]
  have hXne (v : K ⊕ M) : ι (MvPolynomial.X v) ≠ 0 :=
    (map_ne_zero_iff ι hι).mpr (MvPolynomial.X_ne_zero _)
  have hP₁_ne : ι P₁ ≠ 0 := (map_ne_zero_iff ι hι).mpr (universalExchangeMvPoly_ne_zero C k)
  let Qj := MvPolynomial.X (Sum.inl k) ^ q * rowNeg k j s₁.B j + P₁ ^ q * rowPos k j s₁.B j
  have hs₂_xj : s₂.x j = ι Qj / ι (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl k) ^ q) :=
    by
    rw [GeometricSeed.mutate_x_same, GeometricSeed.mutate_x_of_ne s₀ hjk,
      universalGeometricSeed_x, exchangePoly_split_pair (C := C) hjk s₁ j rfl
        (fun r hrk _ ↦ GeometricSeed.mutate_x_of_ne s₀ hrk),
      show s₁.B j (Sum.inl k) = (q : ℤ) by
        change wideMatrixMutation C k j (Sum.inl k) = _
        rw [wideMatrixMutation_apply_col, hc_eq, neg_neg],
      show s₁.B j (Sum.inl j) = 0 from (hd.wideMatrixMutation k).apply_self j,
      hs₁_xk, posPart_natCast_natAbs q, negPart_natCast_natAbs q,
      show (0 : ℤ)⁺.natAbs = 0 by decide, show (0 : ℤ)⁻.natAbs = 0 by decide]
    change (ι (MvPolynomial.X (Sum.inl j)))⁻¹ *
        ((ι P₁ / ι (MvPolynomial.X (Sum.inl k))) ^ q * s₁.x j ^ 0 * ι (rowPos k j s₁.B j) +
          (ι P₁ / ι (MvPolynomial.X (Sum.inl k))) ^ 0 * s₁.x j ^ 0 * ι (rowNeg k j s₁.B j)) =
      ι Qj / ι (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl k) ^ q)
    simp only [Qj, pow_zero, mul_one, one_mul, div_pow, map_add, map_mul, map_pow]
    field_simp [hXne (Sum.inl j), pow_ne_zero q (hXne (Sum.inl k))]; ring
  let Nbig := Qj ^ p * rowPos k j s₂.B k +
    MvPolynomial.X (Sum.inl j) ^ p * MvPolynomial.X (Sum.inl k) ^ (p * q) * rowNeg k j s₂.B k
  have hs₃_xk_raw : s₃.x k = ι Nbig /
      (ι (MvPolynomial.X (Sum.inl j) ^ p * MvPolynomial.X (Sum.inl k) ^ (p * q - 1)) * ι P₁) := by
    rw [GeometricSeed.mutate_x_same, GeometricSeed.mutate_x_of_ne s₁ hjk.symm, hs₁_xk,
      exchangePoly_split_pair (C := C) hjk s₂ k rfl (fun r hrk hrj ↦ by
        rw [GeometricSeed.mutate_x_of_ne s₁ hrj, GeometricSeed.mutate_x_of_ne s₀ hrk]),
      show s₂.B k (Sum.inl j) = (p : ℤ) by
        change wideMatrixMutation (wideMatrixMutation C k) j k (Sum.inl j) = _
        rw [wideMatrixMutation_apply_col, wideMatrixMutation_apply_row, neg_neg, hb_eq],
      show s₂.B k (Sum.inl k) = 0 from
        ((hd.wideMatrixMutation k).wideMatrixMutation j).apply_self k,
      hs₂_xj, posPart_natCast_natAbs p, negPart_natCast_natAbs p,
      show (0 : ℤ)⁺.natAbs = 0 by decide, show (0 : ℤ)⁻.natAbs = 0 by decide]
    have hpow_k : ι (MvPolynomial.X (Sum.inl k)) ^ (p * q) =
        ι (MvPolynomial.X (Sum.inl k)) * ι (MvPolynomial.X (Sum.inl k)) ^ (p * q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_le_mul hp1 hq1)]
    change (ι P₁ / ι (MvPolynomial.X (Sum.inl k)))⁻¹ *
        (s₂.x k ^ 0 *
          (ι Qj / ι (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl k) ^ q)) ^ p *
            ι (rowPos k j s₂.B k) + s₂.x k ^ 0 *
          (ι Qj / ι (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl k) ^ q)) ^ 0 *
            ι (rowNeg k j s₂.B k)) =
      ι Nbig /
        (ι (MvPolynomial.X (Sum.inl j) ^ p * MvPolynomial.X (Sum.inl k) ^ (p * q - 1)) * ι P₁)
    simp only [Nbig, pow_zero, one_mul, div_pow, map_add, map_mul, map_pow, mul_pow, ← pow_mul,
      mul_comm q p]
    rw [hpow_k]
    field_simp [hXne (Sum.inl k), pow_ne_zero p (hXne (Sum.inl j)),
      pow_ne_zero (p * q - 1) (hXne (Sum.inl k)), hP₁_ne]
  have hmon_id : rowPos k j s₂.B k * rowNeg k j s₁.B j ^ p * rowPos k j C k =
      rowNeg k j s₂.B k * rowNeg k j C k := by
    simp only [rowPos, rowNeg, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    have hr2 : s₂.B k v = - C k v - (p : ℤ) * (s₁.B j v)⁻ := by
      change wideMatrixMutation (wideMatrixMutation C k) j k v = _
      rw [wideMatrixMutation_apply_of_ne _ hjk.symm hv.2, wideMatrixMutation_apply_row,
        wideMatrixMutation_apply_row, hb_eq, posPart_eq_zero.mpr (by omega),
        show (-(p : ℤ))⁻ = (p : ℤ) by rw [negPart_eq_neg.mpr (by omega), neg_neg]]
      change -C k v + 0 * (s₁.B j v)⁺ - (p : ℤ) * (s₁.B j v)⁻ = _; ring
    have h2 := posPart_sub_negPart (s₂.B k v); have h0 := posPart_sub_negPart (C k v)
    exact congrArg (MvPolynomial.X v ^ ·) (Nat.cast_injective (R := ℤ) (by
      push_cast [Int.natAbs_of_nonneg (posPart_nonneg (s₂.B k v)),
        Int.natAbs_of_nonneg (negPart_nonneg (s₁.B j v)),
        Int.natAbs_of_nonneg (posPart_nonneg (C k v)),
        Int.natAbs_of_nonneg (negPart_nonneg (s₂.B k v)),
        Int.natAbs_of_nonneg (negPart_nonneg (C k v))]
      linear_combination h2 + h0 + hr2))
  have hP₁_split : P₁ = MvPolynomial.X (Sum.inl j) ^ p * rowPos k j C k + rowNeg k j C k := by
    rw [show P₁ = universalExchangeMvPoly C k from rfl,
      universalExchangeMvPoly_split_pair hjk (hd.apply_self k), hb_eq,
      posPart_natCast_natAbs p, negPart_natCast_natAbs p, pow_zero, one_mul]
  obtain ⟨hQj_ndvd, Qk, hQk, hQk_ndvd⟩ := caterpillar_cancel_step P₁
    (MvPolynomial.X (Sum.inl j)) (MvPolynomial.X (Sum.inl k))
    (rowPos k j C k) (rowNeg k j C k) (rowPos k j s₁.B j) (rowNeg k j s₁.B j)
    (rowPos k j s₂.B k) (rowNeg k j s₂.B k) hp1 hq1 hP₁_prime
    (eval_one_universalExchangeMvPoly C k) (by simp) (eval_one_rowPos _ _ _ _)
    (eval_one_rowNeg _ _ _ _) (eval_one_rowNeg _ _ _ _) hP₁_split hmon_id hq1_guard
  refine ⟨Qj, fun r ↦ if r = j then 1 else if r = k then q else 0,
    Qk, fun r ↦ if r = j then p else if r = k then p * q - 1 else 0, ?_, hQj_ndvd, ?_, hQk_ndvd⟩
  · rw [GeometricSeed.mutate_x_of_ne s₂ hjk, hs₂_xj, clusterMono_pair hjk 1 q, pow_one]
  · change s₃.x k = ι Qk / ι (clusterMono (fun r ↦ if r = j then p else if r = k then p * q - 1
      else 0))
    rw [hs₃_xk_raw, show Nbig = P₁ * Qk from hQk, map_mul,
      clusterMono_pair hjk p (p * q - 1), mul_comm (ι P₁), mul_div_mul_right _ _ hP₁_ne]

private lemma s3_coprime_denom_framed {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ} (hd : (principalPart B).IsSkewSymmetrizer d)
    {k j : K} (hjk : j ≠ k) :
    ∃ (Q : K → MvPolynomial (K ⊕ (M ⊕ K)) ℤ) (dm : K → K → ℕ),
      (∀ r, (((universalGeometricSeed (framedMatrix B)).mutate k).mutate j |>.mutate k).x r =
        algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ) _ (Q r) /
          algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ) _ (clusterMono (M := M ⊕ K) (dm r))) ∧
      (∀ r, ¬ (universalExchangeMvPoly (framedMatrix B) k ∣ Q r)) := by
  classical
  set B' := framedMatrix B; set P₁ := universalExchangeMvPoly B' k
  have hd' : (principalPart B').IsSkewSymmetrizer d := hd
  obtain ⟨hP₁_deg_yk, hP₁_prime⟩ := framed_exchange_deg_and_prime B k
  have hP₁_eval1 : MvPolynomial.eval (fun _ ↦ 1) P₁ = 2 := eval_one_universalExchangeMvPoly B' k
  let S : Finset (K ⊕ (M ⊕ K)) := Finset.univ.filter fun v ↦ v ≠ Sum.inl k ∧ v ≠ Sum.inl j
  let yk : K ⊕ (M ⊕ K) := Sum.inr (Sum.inr k)
  have hyk_mem : yk ∈ S := by simp [S, yk]
  have hB'_kyk : B' k yk = 1 := by simp [B', yk, framedMatrix]
  have hB'_jyk : B' j yk = 0 := by simp [B', yk, framedMatrix, hjk]
  have hd_X : (MvPolynomial.X (Sum.inl k) : MvPolynomial (K ⊕ (M ⊕ K)) ℤ).degreeOf yk = 0 :=
    MvPolynomial.degreeOf_X_of_ne Sum.inr_ne_inl
  have hd_nat (m : ℕ) : ((m : MvPolynomial (K ⊕ (M ⊕ K)) ℤ)).degreeOf yk = 0 := by
    rw [← map_natCast MvPolynomial.C, MvPolynomial.degreeOf_C]
  have hex_j_k : ∃ (Qj : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) (ej : K → ℕ)
      (Qk : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) (ek : K → ℕ),
      (((universalGeometricSeed B').mutate k).mutate j |>.mutate k).x j =
        algebraMap _ _ Qj / algebraMap _ _ (clusterMono (M := M ⊕ K) ej) ∧ ¬ (P₁ ∣ Qj) ∧
      (((universalGeometricSeed B').mutate k).mutate j |>.mutate k).x k =
        algebraMap _ _ Qk / algebraMap _ _ (clusterMono (M := M ⊕ K) ek) ∧ ¬ (P₁ ∣ Qk) := by
    rcases lt_trichotomy (B' j (Sum.inl k)) 0 with hc_neg | hc_zero | hc_pos
    · refine s3_neg_coupling hd' hjk hc_neg hP₁_prime fun _ ↦ ?_
      have hb_pos : 0 < B' k (Sum.inl j) := hd'.apply_pos_iff.mpr hc_neg
      set p := (B' k (Sum.inl j)).natAbs; have hp1 : 1 ≤ p := by omega
      have hB₁_jyk : wideMatrixMutation B' k j yk = 0 := by
        rw [wideMatrixMutation_apply_of_ne B' hjk Sum.inr_ne_inl, hB'_jyk, hB'_kyk,
          posPart_eq_zero.mpr hc_neg.le]; simp
      have hB₂_kyk : wideMatrixMutation (wideMatrixMutation B' k) j k yk = -1 := by
        rw [wideMatrixMutation_apply_of_ne _ hjk.symm Sum.inr_ne_inl,
          wideMatrixMutation_apply_row, hB'_kyk, hB₁_jyk]; simp
      let mA : MvPolynomial (K ⊕ (M ⊕ K)) ℤ :=
        ∏ v ∈ S.erase yk, MvPolynomial.X v ^ (B' k v)⁺.natAbs
      let mV : MvPolynomial (K ⊕ (M ⊕ K)) ℤ := ∏ v ∈ S.erase yk,
        MvPolynomial.X v ^ (wideMatrixMutation (wideMatrixMutation B' k) j k v)⁻.natAbs
      have hpiA : rowPos k j B' k = MvPolynomial.X yk * mA := by
        change (∏ v ∈ S, MvPolynomial.X v ^ (B' k v)⁺.natAbs) = _
        rw [← Finset.mul_prod_erase S _ hyk_mem, hB'_kyk]; simp [mA]
      have hpiV : rowNeg k j (wideMatrixMutation (wideMatrixMutation B' k) j) k =
          MvPolynomial.X yk * mV := by
        change (∏ v ∈ S, MvPolynomial.X v ^ _) = _
        rw [← Finset.mul_prod_erase S _ hyk_mem, hB₂_kyk]; simp [mV]
      let H' := MvPolynomial.X (Sum.inl k) ^ p * mV +
        mA * rowPos k j (wideMatrixMutation (wideMatrixMutation B' k) j) k *
          ((p : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) *
            (MvPolynomial.X (Sum.inl k) * rowNeg k j (wideMatrixMutation B' k) j) ^ (p - 1) *
            rowPos k j (wideMatrixMutation B' k) j)
      have hdegH' : H'.degreeOf yk = 0 :=
        deg0_add (deg0_mul (deg0_pow hd_X p) (deg0_prod_erase S yk _))
          (deg0_mul (deg0_mul (deg0_prod_erase S yk _)
            (deg0_prod_of_exp_zero hyk_mem _ (by simp [hB₂_kyk])))
            (deg0_mul (deg0_mul (hd_nat p) (deg0_pow (deg0_mul hd_X
              (deg0_prod_of_exp_zero hyk_mem _ (by simp [hB₁_jyk]))) _))
              (deg0_prod_of_exp_zero hyk_mem _ (by simp [hB₁_jyk]))))
      have hevH' : 2 ≤ MvPolynomial.eval (fun _ ↦ 1) H' := by
        simp [H', mA, mV, eval_one_rowPos, eval_one_rowNeg]; omega
      rw [show MvPolynomial.X (Sum.inl k) ^ p *
            rowNeg k j (wideMatrixMutation (wideMatrixMutation B' k) j) k +
          rowPos k j B' k * rowPos k j (wideMatrixMutation (wideMatrixMutation B' k) j) k *
            ((p : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) *
              (MvPolynomial.X (Sum.inl k) * rowNeg k j (wideMatrixMutation B' k) j) ^ (p - 1) *
              rowPos k j (wideMatrixMutation B' k) j) =
          MvPolynomial.X yk ^ 1 * H' by simp only [H', hpiA, hpiV]; ring]
      exact not_dvd_var_pow_mul_of_deg0 hP₁_prime hP₁_eval1 hP₁_deg_yk 1 hdegH' hevH'
    · have hb_zero : B' k (Sum.inl j) = 0 := hd'.apply_eq_zero_iff.mpr hc_zero
      let s₀ := universalGeometricSeed B'; let P₂ := universalExchangeMvPoly B' j
      have hs₃_eq : ((s₀.mutate k).mutate j).mutate k = s₀.mutate j := by
        rw [s₀.mutate_comm hb_zero hc_zero]
        exact mutate_mutate_of_ind (hd'.wideMatrixMutation j)
          (s₀.algebraicIndependent_mutate (hd'.apply_self j)
            (algebraicIndependent_universal_field B')) k
      have hdegP₂ : P₂.degreeOf yk = 0 := by
        have hterm (ep : ℤ → ℕ) (hep0 : ep 0 = 0) :
            ((∏ i : K, (MvPolynomial.X (Sum.inl i) : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) ^
                ep (B' j (Sum.inl i))) *
              ∏ m' : M ⊕ K, MvPolynomial.X (Sum.inr m') ^ ep (B' j (Sum.inr m'))).degreeOf yk =
              0 := by
          refine deg0_mul (Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le _ _ _).trans
            (Nat.le_zero.mpr (Finset.sum_eq_zero fun _ _ ↦
              MvPolynomial.degreeOf_X_pow_of_ne _ Sum.inr_ne_inl))))
            (Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le _ _ _).trans
              (Nat.le_zero.mpr (Finset.sum_eq_zero fun m' _ ↦ ?_))))
          by_cases hm' : m' = Sum.inr k
          · subst hm'; change ((MvPolynomial.X yk : _) ^ ep (B' j yk)).degreeOf yk = 0
            rw [hB'_jyk, hep0, pow_zero, MvPolynomial.degreeOf_one]
          · exact MvPolynomial.degreeOf_X_pow_of_ne _ (fun h ↦ hm' (Sum.inr.inj h).symm)
        rw [show P₂ = universalExchangeMvPoly B' j from rfl, universalExchangeMvPoly_def]
        exact deg0_add (hterm (fun z ↦ z⁺.natAbs) (posPart_natCast_natAbs 0))
          (hterm (fun z ↦ z⁻.natAbs) (negPart_natCast_natAbs 0))
      refine ⟨P₂, fun r ↦ if r = j then 1 else 0, MvPolynomial.X (Sum.inl k), 0, ?_,
        not_dvd_of_degreeOf_eq_zero hP₁_deg_yk hdegP₂ (universalExchangeMvPoly_ne_zero B' j),
        ?_, not_dvd_of_eval_one_eq_one hP₁_eval1 (by simp)⟩
      · rw [hs₃_eq, GeometricSeed.mutate_x_same, universalGeometricSeed_exchangePoly,
          universalGeometricSeed_x, clusterMono_single j 1, pow_one, div_eq_inv_mul]
      · rw [hs₃_eq, GeometricSeed.mutate_x_of_ne s₀ hjk.symm, universalGeometricSeed_x,
          clusterMono_zero, map_one, div_one]
    · have hd_neg : (principalPart (-B')).IsSkewSymmetrizer d := by
        rw [principalPart_neg]; exact hd'.neg
      have hb_neg : B' k (Sum.inl j) < 0 := hd'.apply_pos_iff.mp hc_pos
      obtain ⟨Qj, ej, Qk, ek, hQj, hQj_nd, hQk, hQk_nd⟩ :=
        s3_neg_coupling hd_neg hjk (by simp [hc_pos])
          (by rw [universalExchangeMvPoly_neg]; exact hP₁_prime) fun hq1 ↦ by
          rw [universalExchangeMvPoly_neg, wideMatrixMutation_neg, wideMatrixMutation_neg,
            rowNeg_neg, rowPos_neg, rowPos_neg, rowNeg_neg, rowPos_neg]
          have hc_eq1 : B' j (Sum.inl k) = 1 := by
            simp only [Matrix.neg_apply, neg_neg] at hq1; omega
          have hb_pos' : 0 < (-B') k (Sum.inl j) := by simp [hb_neg]
          set p := ((-B') k (Sum.inl j)).natAbs; have hp1 : 1 ≤ p := by omega
          have hb_eq : -B' k (Sum.inl j) = (p : ℤ) := by
            change (-B') k (Sum.inl j) = (p : ℤ); omega
          have hB₁_jyk : wideMatrixMutation B' k j yk = 1 := by
            rw [wideMatrixMutation_apply_of_ne B' hjk Sum.inr_ne_inl, hB'_jyk, hB'_kyk, hc_eq1]
            decide
          have hB₂_kyk : wideMatrixMutation (wideMatrixMutation B' k) j k yk = (p : ℤ) - 1 := by
            rw [wideMatrixMutation_apply_of_ne _ hjk.symm Sum.inr_ne_inl,
              wideMatrixMutation_apply_row, wideMatrixMutation_apply_row, hB'_kyk, hB₁_jyk, hb_eq,
              posPart_eq_self.mpr (Int.natCast_nonneg p),
              negPart_eq_zero.mpr (Int.natCast_nonneg p),
              show (1 : ℤ)⁺ = 1 by decide, show (1 : ℤ)⁻ = 0 by decide]; ring
          let mPos1 : MvPolynomial (K ⊕ (M ⊕ K)) ℤ :=
            ∏ v ∈ S.erase yk, MvPolynomial.X v ^ (wideMatrixMutation B' k j v)⁺.natAbs
          let mPos2 : MvPolynomial (K ⊕ (M ⊕ K)) ℤ := ∏ v ∈ S.erase yk,
            MvPolynomial.X v ^ (wideMatrixMutation (wideMatrixMutation B' k) j k v)⁺.natAbs
          have hpi1 : rowPos k j (wideMatrixMutation B' k) j = MvPolynomial.X yk * mPos1 := by
            change (∏ v ∈ S, MvPolynomial.X v ^ _) = _
            rw [← Finset.mul_prod_erase S _ hyk_mem, hB₁_jyk]; simp [mPos1]
          have hpi2 : rowPos k j (wideMatrixMutation (wideMatrixMutation B' k) j) k =
              MvPolynomial.X yk ^ (p - 1) * mPos2 := by
            change (∏ v ∈ S, MvPolynomial.X v ^ _) = _
            rw [← Finset.mul_prod_erase S _ hyk_mem, hB₂_kyk,
              show (((p : ℤ) - 1))⁺.natAbs = p - 1 by
                rw [posPart_eq_self.mpr (by omega)]; omega]
          let H'' := MvPolynomial.X (Sum.inl k) ^ p * mPos2 +
            rowNeg k j B' k * rowNeg k j (wideMatrixMutation (wideMatrixMutation B' k) j) k *
              ((p : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) *
                (MvPolynomial.X (Sum.inl k) * mPos1) ^ (p - 1) *
                rowNeg k j (wideMatrixMutation B' k) j)
          have hdegH'' : H''.degreeOf yk = 0 :=
            deg0_add (deg0_mul (deg0_pow hd_X p) (deg0_prod_erase S yk _))
              (deg0_mul (deg0_mul (deg0_prod_of_exp_zero hyk_mem _ (by simp [hB'_kyk]))
                (deg0_prod_of_exp_zero hyk_mem _
                  (by rw [hB₂_kyk, negPart_eq_zero.mpr (by omega)]; rfl)))
                (deg0_mul (deg0_mul (hd_nat p) (deg0_pow (deg0_mul hd_X
                  (deg0_prod_erase S yk _)) _))
                  (deg0_prod_of_exp_zero hyk_mem _ (by simp [hB₁_jyk]))))
          have hevH'' : 2 ≤ MvPolynomial.eval (fun _ ↦ 1) H'' := by
            simp [H'', mPos1, mPos2, eval_one_rowNeg]; omega
          rw [show MvPolynomial.X (Sum.inl k) ^ p *
                rowPos k j (wideMatrixMutation (wideMatrixMutation B' k) j) k +
              rowNeg k j B' k * rowNeg k j (wideMatrixMutation (wideMatrixMutation B' k) j) k *
                ((p : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) *
                  (MvPolynomial.X (Sum.inl k) * rowPos k j (wideMatrixMutation B' k) j) ^ (p - 1)
                    * rowNeg k j (wideMatrixMutation B' k) j) =
              MvPolynomial.X yk ^ (p - 1) * H'' by simp only [H'', hpi1, hpi2]; ring]
          exact not_dvd_var_pow_mul_of_deg0 hP₁_prime hP₁_eval1 hP₁_deg_yk (p - 1) hdegH'' hevH''
      have hneg_x (r : K) :
          (((universalGeometricSeed (-B')).mutate k).mutate j |>.mutate k).x r =
            (((universalGeometricSeed B').mutate k).mutate j |>.mutate k).x r := by
        change ((((universalGeometricSeed B').negB.mutate k).mutate j).mutate k).x r = _
        simp only [GeometricSeed.negB_mutate]; rfl
      rw [hneg_x] at hQj hQk; rw [universalExchangeMvPoly_neg] at hQj_nd hQk_nd
      exact ⟨Qj, ej, Qk, ek, hQj, hQj_nd, hQk, hQk_nd⟩
  obtain ⟨Qj, ej, Qk, ek, hQj, hQj_nd, hQk, hQk_nd⟩ := hex_j_k
  refine ⟨fun r ↦ if r = j then Qj else if r = k then Qk else MvPolynomial.X (Sum.inl r),
    fun r ↦ if r = j then ej else if r = k then ek else 0, fun r ↦ ?_, fun r ↦ ?_⟩
  · by_cases hrj : r = j
    · subst hrj; simpa using hQj
    by_cases hrk : r = k
    · subst hrk; simpa [hjk.symm] using hQk
    simp only [hrj, hrk, ↓reduceIte, clusterMono_zero, map_one, div_one]
    rw [GeometricSeed.mutate_x_of_ne _ hrk, GeometricSeed.mutate_x_of_ne _ hrj,
      GeometricSeed.mutate_x_of_ne _ hrk, universalGeometricSeed_x]
  · by_cases hrj : r = j
    · subst hrj; simpa using hQj_nd
    by_cases hrk : r = k
    · subst hrk; simpa [hjk.symm] using hQk_nd
    simp only [hrj, hrk, ↓reduceIte]; exact not_dvd_of_eval_one_eq_one hP₁_eval1 (by simp)

end CaterpillarProof

/-! ### 2. Unframing Relation and Caterpillar Word Induction -/

section UnframingAndInduction

private noncomputable def unframeAlgHom (K M : Type*) :
    MvPolynomial (K ⊕ (M ⊕ K)) ℤ →ₐ[ℤ] MvPolynomial (K ⊕ M) ℤ :=
  MvPolynomial.aeval fun
    | Sum.inl k => MvPolynomial.X (Sum.inl k)
    | Sum.inr (Sum.inl m) => MvPolynomial.X (Sum.inr m)
    | Sum.inr (Sum.inr _) => 1
private lemma unframeAlgHom_clusterMono {K M : Type*} [Fintype K] (e : K → ℕ) :
    unframeAlgHom K M (clusterMono (M := M ⊕ K) e) = clusterMono (M := M) e := by
  simp [unframeAlgHom, clusterMono, map_prod]

private def UnframesTo {K M : Type*} (z' : FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ))
    (z : FractionRing (MvPolynomial (K ⊕ M) ℤ)) : Prop :=
  ∃ (P D : MvPolynomial (K ⊕ (M ⊕ K)) ℤ), unframeAlgHom K M D ≠ 0 ∧
    z' = algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ) _ P /
      algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ) _ D ∧
    z = algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (unframeAlgHom K M P) /
      algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (unframeAlgHom K M D)

section UnframesToAPI
variable {K M : Type*} {a' b' z' : FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ)}
  {a b z₁ z₂ : FractionRing (MvPolynomial (K ⊕ M) ℤ)}

private lemma map_ne_zero_framed {D : MvPolynomial (K ⊕ (M ⊕ K)) ℤ}
    (hD : unframeAlgHom K M D ≠ 0) :
    algebraMap _ (FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ)) D ≠ 0 ∧
    algebraMap _ (FractionRing (MvPolynomial (K ⊕ M) ℤ)) (unframeAlgHom K M D) ≠ 0 :=
  ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h ↦ hD (by simp [h]),
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD⟩
private lemma unframesTo_algebraMap (P : MvPolynomial (K ⊕ (M ⊕ K)) ℤ) :
    UnframesTo (K := K) (M := M) (algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ) _ P)
      (algebraMap (MvPolynomial (K ⊕ M) ℤ) _ (unframeAlgHom K M P)) :=
  ⟨P, 1, by simp, by simp, by simp⟩
private lemma unframesTo_one : UnframesTo (K := K) (M := M) 1 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩
private lemma unframesTo_add (ha : UnframesTo a' a) (hb : UnframesTo b' b) :
    UnframesTo (a' + b') (a + b) := by
  obtain ⟨Pa, Da, hDa, rfl, rfl⟩ := ha; obtain ⟨Pb, Db, hDb, rfl, rfl⟩ := hb
  obtain ⟨hDaF', hDaF⟩ := map_ne_zero_framed hDa; obtain ⟨hDbF', hDbF⟩ := map_ne_zero_framed hDb
  exact ⟨Pa * Db + Da * Pb, Da * Db, by rw [map_mul]; exact mul_ne_zero hDa hDb,
    by rw [div_add_div _ _ hDaF' hDbF', map_add, map_mul, map_mul, map_mul],
    by rw [div_add_div _ _ hDaF hDbF]; simp [map_add, map_mul]⟩
private lemma unframesTo_mul (ha : UnframesTo a' a) (hb : UnframesTo b' b) :
    UnframesTo (a' * b') (a * b) := by
  obtain ⟨Pa, Da, hDa, rfl, rfl⟩ := ha; obtain ⟨Pb, Db, hDb, rfl, rfl⟩ := hb
  exact ⟨Pa * Pb, Da * Db, by rw [map_mul]; exact mul_ne_zero hDa hDb,
    by rw [div_mul_div_comm, map_mul, map_mul], by rw [div_mul_div_comm]; simp [map_mul]⟩
private lemma unframesTo_pow (ha : UnframesTo a' a) (n : ℕ) : UnframesTo (a' ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using unframesTo_one
  | succ n ih => rw [pow_succ, pow_succ]; exact unframesTo_mul ih ha
private lemma unframesTo_prod {ι : Type*} (s : Finset ι)
    {f' : ι → FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ)}
    {f : ι → FractionRing (MvPolynomial (K ⊕ M) ℤ)} (hf : ∀ i ∈ s, UnframesTo (f' i) (f i)) :
    UnframesTo (∏ i ∈ s, f' i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unframesTo_one
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact unframesTo_mul (hf x (Finset.mem_insert_self x t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma unframesTo_inv (ha : UnframesTo a' a) (ha0 : a ≠ 0) : UnframesTo (a')⁻¹ a⁻¹ := by
  obtain ⟨P, D, _, rfl, hza⟩ := ha
  exact ⟨D, P, fun h0 ↦ ha0 (by rw [hza, h0, map_zero, zero_div]),
    inv_div _ _, by rw [hza, inv_div]⟩
private lemma unframesTo_unique (h₁ : UnframesTo z' z₁) (h₂ : UnframesTo z' z₂) : z₁ = z₂ := by
  obtain ⟨P₁, D₁, hD₁, hz'₁, rfl⟩ := h₁; obtain ⟨P₂, D₂, hD₂, hz'₂, rfl⟩ := h₂
  obtain ⟨hD₁F', hD₁F⟩ := map_ne_zero_framed hD₁; obtain ⟨hD₂F', hD₂F⟩ := map_ne_zero_framed hD₂
  have heq' : P₁ * D₂ = P₂ * D₁ := IsFractionRing.injective _
    (FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ))
    (by simpa [map_mul] using (div_eq_div_iff hD₁F' hD₂F').mp (hz'₁.symm.trans hz'₂))
  have heq := congrArg (unframeAlgHom K M) heq'; simp only [map_mul] at heq
  exact (div_eq_div_iff hD₁F hD₂F).mpr (by
    simpa [map_mul] using congrArg
      (algebraMap (MvPolynomial (K ⊕ M) ℤ) (FractionRing (MvPolynomial (K ⊕ M) ℤ))) heq)
end UnframesToAPI

private def embedCol (K M : Type*) : K ⊕ M → K ⊕ (M ⊕ K)
  | Sum.inl k => Sum.inl k
  | Sum.inr m => Sum.inr (Sum.inl m)

private lemma submatrix_wideMatrixMutationWord_framed {K M : Type*} [DecidableEq K]
    (B : Matrix K (K ⊕ M) ℤ) (w : List K) :
    (wideMatrixMutationWord (framedMatrix B) w).submatrix id (embedCol K M) =
      wideMatrixMutationWord B w := by
  have hstep (C : Matrix K (K ⊕ (M ⊕ K)) ℤ) (k : K) :
      (wideMatrixMutation C k).submatrix id (embedCol K M) =
        wideMatrixMutation (C.submatrix id (embedCol K M)) k := by
    ext i (j | m) <;> simp [embedCol, wideMatrixMutation_apply]
  have hgen : ∀ C : Matrix K (K ⊕ (M ⊕ K)) ℤ,
      (wideMatrixMutationWord C w).submatrix id (embedCol K M) =
        wideMatrixMutationWord (C.submatrix id (embedCol K M)) w := by
    induction w with
    | nil => intro C; rfl
    | cons k u ih => intro C; simp only [wideMatrixMutationWord_cons, ih, hstep]
  rw [hgen]; congr 1; ext i (j | m) <;> simp [framedMatrix, embedCol]

private lemma unframesTo_mutateWord {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ} (hd : (principalPart B).IsSkewSymmetrizer d)
    (w : List K) (i : K) :
    UnframesTo (((universalGeometricSeed (framedMatrix B)).mutateWord w).x i)
      (((universalGeometricSeed B).mutateWord w).x i) := by
  classical
  set s₀' := universalGeometricSeed (framedMatrix B); set s₀ := universalGeometricSeed B
  revert i; induction w using List.reverseRecOn with
  | nil => intro i; simpa [s₀', s₀, unframeAlgHom] using
      unframesTo_algebraMap (K := K) (M := M) (MvPolynomial.X (Sum.inl i))
  | append_singleton v k ih =>
    intro i; simp only [GeometricSeed.mutateWord_append, GeometricSeed.mutateWord_singleton]
    by_cases hik : i = k
    · subst hik; set t' := s₀'.mutateWord v; set t := s₀.mutateWord v
      have hB_eq := submatrix_wideMatrixMutationWord_framed B v
      have hBinl (r j : K) : t'.B r (Sum.inl j) = t.B r (Sum.inl j) := by
        simpa [t', t, s₀', s₀, embedCol] using congr_fun (congr_fun hB_eq r) (Sum.inl j)
      have hBinr (r : K) (m : M) : t'.B r (Sum.inr (Sum.inl m)) = t.B r (Sum.inr m) := by
        simpa [t', t, s₀', s₀, embedCol] using congr_fun (congr_fun hB_eq r) (Sum.inr m)
      have hcm (ep : ℤ → ℕ) : UnframesTo (∏ r : K, t'.x r ^ ep (t'.B i (Sum.inl r)))
          (∏ r : K, t.x r ^ ep (t.B i (Sum.inl r))) :=
        unframesTo_prod Finset.univ fun r _ ↦ hBinl i r ▸ unframesTo_pow (ih r) _
      have htf' : t'.f = s₀'.f := GeometricSeed.mutateWord_f s₀' v
      have htf : t.f = s₀.f := GeometricSeed.mutateWord_f s₀ v
      have hstable (ep : ℤ → ℕ) :
          UnframesTo (∏ m' : M ⊕ K, t'.f m' ^ ep (t'.B i (Sum.inr m')))
            (∏ m : M, t.f m ^ ep (t.B i (Sum.inr m))) := by
        rw [Fintype.prod_sum_type, ← mul_one (∏ m : M, t.f m ^ ep (t.B i (Sum.inr m)))]
        refine unframesTo_mul (unframesTo_prod Finset.univ fun m _ ↦ ?_) ?_
        · simpa [s₀', s₀, unframeAlgHom, hBinr i m, htf', htf] using unframesTo_pow
            (unframesTo_algebraMap (K := K) (M := M) (MvPolynomial.X (Sum.inr (Sum.inl m))))
              (ep (t.B i (Sum.inr m)))
        · rw [← Finset.prod_const_one (s := (Finset.univ : Finset K))]
          refine unframesTo_prod Finset.univ fun r _ ↦ ?_
          simpa [s₀', unframeAlgHom, htf'] using unframesTo_pow
            (unframesTo_algebraMap (K := K) (M := M) (MvPolynomial.X (Sum.inr (Sum.inr r))))
              (ep (t'.B i (Sum.inr (Sum.inr r))))
      have hex : UnframesTo (t'.exchangePoly i) (t.exchangePoly i) := by
        rw [GeometricSeed.exchangePoly_def, GeometricSeed.exchangePoly_def,
          GeometricSeed.clusterPosMonomial_def, GeometricSeed.clusterPosMonomial_def,
          GeometricSeed.clusterNegMonomial_def, GeometricSeed.clusterNegMonomial_def,
          GeometricSeed.stablePosMonomial_def, GeometricSeed.stablePosMonomial_def,
          GeometricSeed.stableNegMonomial_def, GeometricSeed.stableNegMonomial_def]
        exact unframesTo_add
          (unframesTo_mul (hcm fun z ↦ z⁺.natAbs) (hstable fun z ↦ z⁺.natAbs))
          (unframesTo_mul (hcm fun z ↦ z⁻.natAbs) (hstable fun z ↦ z⁻.natAbs))
      have htx_ne : t.x i ≠ 0 := x_ne_zero_of_ind_field
        (s₀.algebraicIndependent_mutateWord hd (algebraicIndependent_universal_field B) v) i
      rw [GeometricSeed.mutate_x_same, GeometricSeed.mutate_x_same]
      exact unframesTo_mul (unframesTo_inv (ih i) htx_ne) hex
    · rw [GeometricSeed.mutate_x_of_ne _ hik, GeometricSeed.mutate_x_of_ne _ hik]; exact ih i

private lemma hasClusterMonoDenom_of_framed {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ} (hd : (principalPart B).IsSkewSymmetrizer d)
    {w : List K} {i : K} (h : HasClusterMonoDenom (framedMatrix B) w i) :
    HasClusterMonoDenom B w i := by
  obtain ⟨P, e, hP⟩ := h
  exact ⟨unframeAlgHom K M P, e, unframesTo_unique (unframesTo_mutateWord hd w i)
    ⟨P, clusterMono (M := M ⊕ K) e,
      by rw [unframeAlgHom_clusterMono]; exact clusterMono_ne_zero e,
      hP, by rw [unframeAlgHom_clusterMono]⟩⟩

private lemma exists_dvd_of_prime_dvd_prod {R ι : Type*} [CommRing R] {P : R}
    (hP : Prime P) {s : Finset ι} {f : ι → R} (hdvd : P ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, P ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd; rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma pow_dvd_of_dvd_mul_right_of_prime {R : Type*} [CommRing R] [IsDomain R] {P U G : R}
    (hP : Prime P) (hU : ¬ (P ∣ U)) : ∀ {m : ℕ}, P ^ m ∣ G * U → P ^ m ∣ G
  | 0, _ => by simp
  | m + 1, hdvd => by
    rw [pow_succ'] at hdvd ⊢
    obtain ⟨G', rfl⟩ := (hP.dvd_or_dvd (dvd_of_mul_right_dvd hdvd)).resolve_right hU
    obtain ⟨L, hL⟩ := hdvd
    exact mul_dvd_mul_left P (pow_dvd_of_dvd_mul_right_of_prime hP hU
      ⟨L, mul_left_cancel₀ hP.ne_zero (by linear_combination hL)⟩)

private lemma hasClusterMonoDenom_aux.{u, v} {K : Type u} [Fintype K] [DecidableEq K] (n : ℕ) :
    ∀ {M : Type (max u v)} [Fintype M] {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ},
      (principalPart B).IsSkewSymmetrizer d →
      ∀ (w : List K), w.length = n → ∀ (i : K), HasClusterMonoDenom B w i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ B d hd w hw i; apply hasClusterMonoDenom_of_framed hd
    set B' := framedMatrix B; set s₀ := universalGeometricSeed B'
    let ι := algebraMap (MvPolynomial (K ⊕ (M ⊕ K)) ℤ)
      (FractionRing (MvPolynomial (K ⊕ (M ⊕ K)) ℤ))
    have hι : Function.Injective ι := IsFractionRing.injective _ _
    have hd' : (principalPart B').IsSkewSymmetrizer d := hd
    have hs₀_ind := algebraicIndependent_universal_field B'
    rcases w with _ | ⟨k, _ | ⟨j, tail⟩⟩
    · exact ⟨MvPolynomial.X (Sum.inl i), 0, by
        rw [GeometricSeed.mutateWord_nil, universalGeometricSeed_x, clusterMono_zero, map_one,
          div_one]⟩
    · by_cases hik : i = k
      · subst hik; refine ⟨universalExchangeMvPoly B' i, fun r ↦ if r = i then 1 else 0, ?_⟩
        rw [GeometricSeed.mutateWord_singleton, GeometricSeed.mutate_x_same,
          universalGeometricSeed_exchangePoly, universalGeometricSeed_x,
          clusterMono_single i 1, pow_one, div_eq_inv_mul]
      · exact ⟨MvPolynomial.X (Sum.inl i), 0, by
          rw [GeometricSeed.mutateWord_singleton, GeometricSeed.mutate_x_of_ne s₀ hik,
            universalGeometricSeed_x, clusterMono_zero, map_one, div_one]⟩
    · by_cases hjk : j = k
      · subst hjk
        obtain ⟨P, e, hP⟩ := ih tail.length (by simp [← hw]) hd' tail rfl i
        exact ⟨P, e, by rw [GeometricSeed.mutateWord_cons, GeometricSeed.mutateWord_cons,
          mutate_mutate_of_ind hd' hs₀_ind j, hP]⟩
      · set P₁ := universalExchangeMvPoly B' k; set s₁ := s₀.mutate k
        have hs₁_ind := s₀.algebraicIndependent_mutate (hd'.apply_self k) hs₀_ind
        have hs₁_B : (principalPart s₁.B).IsSkewSymmetrizer d := hd'.wideMatrixMutation k
        let Q₁ : K → MvPolynomial (K ⊕ (M ⊕ K)) ℤ :=
          fun r ↦ if r = k then P₁ else MvPolynomial.X (Sum.inl r)
        let d₁ : K → K → ℕ := fun r t ↦ if r = k ∧ t = k then 1 else 0
        have hs₁_x (r : K) : s₁.x r = ι (Q₁ r) / ι (clusterMono (M := M ⊕ K) (d₁ r)) := by
          by_cases hrk : r = k
          · subst hrk; simp only [Q₁, ↓reduceIte]
            rw [show d₁ r = fun t ↦ if t = r then 1 else 0 by ext t; simp [d₁],
              clusterMono_single r 1, pow_one, GeometricSeed.mutate_x_same,
              universalGeometricSeed_exchangePoly, universalGeometricSeed_x, div_eq_inv_mul]
          · simp only [Q₁, hrk, ↓reduceIte]
            rw [show d₁ r = 0 by ext t; simp [d₁, hrk], clusterMono_zero, map_one, div_one,
              GeometricSeed.mutate_x_of_ne s₀ hrk, universalGeometricSeed_x]
        obtain ⟨G₁, c₁, e₁, hG₁⟩ := eval_div_clusterMono_of_rat_seed hs₁_ind (fun _ ↦ rfl) hs₁_x
          (ih (j :: tail).length (by simp [← hw]) hs₁_B (j :: tail) rfl i)
        let c₁' : K → ℕ := fun r ↦ c₁ r + if r = k then 0 else e₁ r
        have hc₁' : clusterMono (M := M ⊕ K) c₁ * ∏ r : K, Q₁ r ^ e₁ r =
            clusterMono (M := M ⊕ K) c₁' * P₁ ^ e₁ k := by
          have hprod₁ : ∏ r : K, Q₁ r ^ e₁ r =
              clusterMono (M := M ⊕ K) (fun r ↦ if r = k then 0 else e₁ r) * P₁ ^ e₁ k := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]; congr 1
            · rw [clusterMono, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
              simp only [↓reduceIte, pow_zero, one_mul]
              exact Finset.prod_congr rfl fun r hr ↦ by simp [Q₁, (Finset.mem_erase.mp hr).1]
            · simp [Q₁]
          rw [hprod₁, ← mul_assoc, clusterMono_mul]
        change (s₁.mutateWord (j :: tail)).x i = ι G₁ / ι _ at hG₁; rw [hc₁'] at hG₁
        set s₂ := s₁.mutate j; set s₃ := s₂.mutate k
        have hs₂_ind := s₁.algebraicIndependent_mutate (hs₁_B.apply_self j) hs₁_ind
        have hs₂_B : (principalPart s₂.B).IsSkewSymmetrizer d := hs₁_B.wideMatrixMutation j
        have hs₃_ind := s₂.algebraicIndependent_mutate (hs₂_B.apply_self k) hs₂_ind
        obtain ⟨Q₃, dm₃, hs₃_x, hQ₃_ndvd⟩ := s3_coprime_denom_framed hd hjk
        obtain ⟨G₃, c₃, e₃, hG₃⟩ := eval_div_clusterMono_of_rat_seed hs₃_ind (fun _ ↦ rfl) hs₃_x
          (ih (k :: tail).length (by simp [← hw]) (hs₂_B.wideMatrixMutation k) (k :: tail) rfl i)
        change (s₃.mutateWord (k :: tail)).x i = ι G₃ / ι _ at hG₃
        rw [GeometricSeed.mutateWord_cons, mutate_mutate_of_ind hs₂_B hs₂_ind k,
          ← GeometricSeed.mutateWord_cons, hG₁] at hG₃
        let U₃ := clusterMono (M := M ⊕ K) c₃ * ∏ r : K, Q₃ r ^ e₃ r
        have hP₁_ne : P₁ ≠ 0 := universalExchangeMvPoly_ne_zero B' k
        have hU₃F : ι U₃ ≠ 0 := (map_ne_zero_iff ι hι).mpr (mul_ne_zero (clusterMono_ne_zero c₃)
          (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ fun h0 ↦
            x_ne_zero_of_ind_field hs₃_ind r (by change s₃.x r = 0; rw [hs₃_x r, h0, map_zero,
              zero_div])))
        have hD₁F : ι (clusterMono (M := M ⊕ K) c₁' * P₁ ^ e₁ k) ≠ 0 := (map_ne_zero_iff ι hι).mpr
          (mul_ne_zero (clusterMono_ne_zero c₁') (pow_ne_zero _ hP₁_ne))
        have hcross : G₁ * U₃ = G₃ * (clusterMono (M := M ⊕ K) c₁' * P₁ ^ e₁ k) :=
          hι (by simpa [map_mul, U₃] using (div_eq_div_iff hD₁F hU₃F).mp hG₃)
        have hP₁_prime : Prime P₁ := (framed_exchange_deg_and_prime B k).2
        have hP₁_ndvd_U₃ : ¬ (P₁ ∣ U₃) := fun hdvd ↦ by
          rcases hP₁_prime.dvd_or_dvd hdvd with h1 | h2
          · exact not_dvd_of_eval_one_eq_one (eval_one_universalExchangeMvPoly B' k)
              (eval_one_clusterMono c₃) h1
          · obtain ⟨r, _, hr⟩ := exists_dvd_of_prime_dvd_prod hP₁_prime h2
            exact hQ₃_ndvd r (hP₁_prime.dvd_of_dvd_pow hr)
        obtain ⟨P_fin, hP_fin⟩ : P₁ ^ e₁ k ∣ G₁ :=
          pow_dvd_of_dvd_mul_right_of_prime hP₁_prime hP₁_ndvd_U₃
            ⟨G₃ * clusterMono (M := M ⊕ K) c₁', by linear_combination hcross⟩
        refine ⟨P_fin, c₁', ?_⟩
        change (s₁.mutateWord (j :: tail)).x i = ι P_fin / ι (clusterMono (M := M ⊕ K) c₁')
        rw [hG₁, hP_fin, map_mul, map_mul, mul_comm (ι (clusterMono (M := M ⊕ K) c₁')),
          mul_div_mul_left _ _ ((map_ne_zero_iff ι hι).mpr (pow_ne_zero _ hP₁_ne))]

private lemma hasClusterMonoDenom {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ} (hd : (principalPart B).IsSkewSymmetrizer d)
    (w : List K) (i : K) : HasClusterMonoDenom B w i :=
  hasClusterMonoDenom_of_framed hd
    (hasClusterMonoDenom_aux w.length (B := framedMatrix B) hd w rfl i)

end UnframingAndInduction

/-! ### 3. Universal and Algebraically Independent Laurent Phenomenon -/

section LaurentPhenomenon

/-- Every reachable cluster variable of `universalGeometricSeed B` for a wide extended exchange
matrix `B` whose principal part admits a skew-symmetrizer is a polynomial in all extended
variables divided by a monomial in the initial mutable variables. -/
theorem universalGeometricSeed_eq_div_clusterMonomial {K M : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ}
    (hd : (principalPart B).IsSkewSymmetrizer d) (w : List K) (i : K) :
    ∃ (P : MvPolynomial (K ⊕ M) ℤ) (e : K → ℕ),
      ((universalGeometricSeed B).mutateWord w).x i =
        algebraMap _ _ P / ∏ k : K, (universalGeometricSeed B).x k ^ e k := by
  obtain ⟨P, e, hP⟩ := hasClusterMonoDenom hd w i; exact ⟨P, e, by rw [hP]; simp [clusterMono]⟩

/-- Fomin--Zelevinsky Laurent phenomenon for the universal geometric seed: when `principalPart B`
admits a skew-symmetrizer, every reachable cluster variable of `universalGeometricSeed B` lies in
its integer seed Laurent subalgebra `(universalGeometricSeed B).laurentSubalgebra ℤ`. -/
theorem universalGeometricSeed_mem_laurentSubalgebra {K M : Type*} [Fintype K] [Fintype M]
    [DecidableEq K] {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ}
    (hd : (principalPart B).IsSkewSymmetrizer d) :
    ∀ y ∈ (universalGeometricSeed B).clusterVariables,
      y ∈ (universalGeometricSeed B).laurentSubalgebra ℤ := by
  classical
  rintro y ⟨w, i, rfl⟩; set s₀ := universalGeometricSeed B
  obtain ⟨P, e, hP⟩ := universalGeometricSeed_eq_div_clusterMonomial hd w i
  rw [hP, div_eq_mul_inv]; clear hP; refine mul_mem ?_ ?_
  · induction P using MvPolynomial.induction_on with
    | C n =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℤ _ _ n]
      exact Subalgebra.algebraMap_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp => rw [map_mul]; rcases v with k | m <;>
        [exact mul_mem hp (s₀.mem_laurentSubalgebra_x k);
         exact mul_mem hp (s₀.mem_laurentSubalgebra_f m)]
  · rw [← Finset.prod_inv_distrib]
    exact prod_mem fun k _ ↦ by
      rw [← inv_pow]; exact pow_mem (s₀.inv_mem_laurentSubalgebra_x k) (e k)

/-- Coordinate form of the Fomin--Zelevinsky Laurent phenomenon for any algebraically independent
geometric seed `s` over a commutative ring `R` when `principalPart s.B` admits a
skew-symmetrizer. -/
theorem GeometricSeed.mutateWord_x_mem_laurentSubalgebra (R : Type*) [CommRing R] {K M F : Type*}
    [Fintype K] [Fintype M] [DecidableEq K] [Field F] [Algebra R F]
    {s : GeometricSeed K M F} {d : K → ℤ} (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) (w : List K) (i : K) :
    (s.mutateWord w).x i ∈ s.laurentSubalgebra R := by
  have hmem_univ : ((universalGeometricSeed s.B).mutateWord w).x i ∈
      (universalGeometricSeed s.B).laurentSubalgebra ℤ :=
    universalGeometricSeed_mem_laurentSubalgebra hd _ ⟨w, i, rfl⟩
  have hmap := congrArg (fun t ↦ t.x i) (s.map_liftFromUniversal_mutateWord hs w)
  simp only [GeometricSeed.map_x, Function.comp_apply] at hmap; rw [← hmap]
  rw [GeometricSeed.laurentSubalgebra_def, seedLaurentSubalgebra_def] at hmem_univ
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem_univ
  · rintro _ (⟨k | m, rfl⟩ | ⟨k | m, rfl⟩) <;> simp [map_inv₀]
  · intro n; rw [eq_intCast, map_intCast, ← map_intCast (algebraMap R F) n]
    exact Subalgebra.algebraMap_mem _ (n : R)
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb

/-- Unconditional Fomin--Zelevinsky Laurent phenomenon for any algebraically independent geometric
seed `s` over a commutative ring `R` when `principalPart s.B` admits a skew-symmetrizer: every
reachable cluster variable lies in `s.laurentSubalgebra R`. -/
theorem laurent_phenomenon_of_algebraicIndependent (R : Type*) [CommRing R] {K M F : Type*}
    [Fintype K] [Fintype M] [DecidableEq K] [Field F] [Algebra R F]
    {s : GeometricSeed K M F} {d : K → ℤ} (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) :
    ∀ y ∈ s.clusterVariables, y ∈ s.laurentSubalgebra R := by
  rintro y ⟨w, i, rfl⟩; exact s.mutateWord_x_mem_laurentSubalgebra R hd hs w i

/-- Inclusion of the geometric cluster algebra into the upper cluster algebra over any commutative
ring `R` for any algebraically independent seed `s` whose principal part admits a
skew-symmetrizer. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_algebraicIndependent (R : Type*) [CommRing R]
    {K M F : Type*} [Fintype K] [Fintype M] [DecidableEq K] [Field F] [Algebra R F]
    {s : GeometricSeed K M F} {d : K → ℤ} (hd : (principalPart s.B).IsSkewSymmetrizer d)
    (hs : AlgebraicIndependent ℤ (Sum.elim s.x s.f)) :
    s.clusterAlgebra R ≤ s.upperClusterAlgebra R := by
  rw [GeometricSeed.upperClusterAlgebra_def]; refine le_iInf fun u ↦ ?_
  rw [GeometricSeed.clusterAlgebra_def, Algebra.adjoin_le_iff]
  rintro z ((⟨w, i, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩)
  · set s' := s.mutateWord u
    have hd' : (principalPart s'.B).IsSkewSymmetrizer d := by
      rw [GeometricSeed.mutateWord_B]; exact hd.wideMatrixMutationWord u
    rw [show s.mutateWord w = s'.mutateWord (u.reverse ++ w) by
      rw [GeometricSeed.mutateWord_append, s.mutateWord_reverse_of_algebraicIndependent hd hs u]]
    exact s'.mutateWord_x_mem_laurentSubalgebra R hd' (s.algebraicIndependent_mutateWord hd hs u)
      (u.reverse ++ w) i
  · rw [← GeometricSeed.mutateWord_f s u]; exact (s.mutateWord u).mem_laurentSubalgebra_f m
  · dsimp only; rw [← GeometricSeed.mutateWord_f s u]
    exact (s.mutateWord u).inv_mem_laurentSubalgebra_f m

/-- Inclusion of the universal geometric cluster algebra into the universal upper cluster algebra
over any commutative ring `R` when `principalPart B` admits a skew-symmetrizer. -/
theorem universalGeometricSeed_clusterAlgebra_le_upperClusterAlgebra (R : Type*) [CommRing R]
    {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K]
    [Algebra R (FractionRing (MvPolynomial (K ⊕ M) ℤ))]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ} (hd : (principalPart B).IsSkewSymmetrizer d) :
    (universalGeometricSeed B).clusterAlgebra R ≤
      (universalGeometricSeed B).upperClusterAlgebra R :=
  clusterAlgebra_le_upperClusterAlgebra_of_algebraicIndependent R hd
    (algebraicIndependent_universal_field B)

end LaurentPhenomenon

/-! ### 4. Concrete Geometric $A_2$ Witness and Non-Skew-Symmetrizable Sharpness -/

section Witnesses

private lemma zp0 : (0 : ℤ)⁺.natAbs = 0 := by decide
private lemma zn0 : (0 : ℤ)⁻.natAbs = 0 := by decide
private lemma zp1 : (1 : ℤ)⁺.natAbs = 1 := by decide
private lemma zn1 : (1 : ℤ)⁻.natAbs = 0 := by decide
private lemma zpm1 : (-1 : ℤ)⁺.natAbs = 0 := by decide
private lemma znm1 : (-1 : ℤ)⁻.natAbs = 1 := by decide

/-- Extended type-$A_2$ exchange matrix `Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℤ` with skew-symmetric
principal block `![![0, 1], ![-1, 0]]` and non-trivial frozen column `![1, 0]`. -/
def a2GeometricMatrix : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℤ :=
  Matrix.of fun | 0, Sum.inl 1 => 1 | 1, Sum.inl 0 => -1 | 0, Sum.inr 0 => 1 | _, _ => 0

theorem a2GeometricMatrix_def :
    a2GeometricMatrix = Matrix.of fun
      | 0, Sum.inl 1 => 1 | 1, Sum.inl 0 => -1 | 0, Sum.inr 0 => 1 | _, _ => 0 := by rfl

/-- The unit weight tuple `fun _ ↦ 1` skew-symmetrizes `principalPart a2GeometricMatrix`. -/
theorem isSkewSymmetrizer_a2GeometricMatrix :
    (principalPart a2GeometricMatrix).IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_lt_one, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [a2GeometricMatrix_def]⟩

private lemma exchangePoly_finTwoOne {F : Type*} [CommSemiring F]
    (s : GeometricSeed (Fin 2) (Fin 1) F) (k : Fin 2) :
    s.exchangePoly k =
      s.x 0 ^ (s.B k (Sum.inl 0))⁺.natAbs * s.x 1 ^ (s.B k (Sum.inl 1))⁺.natAbs *
        s.f 0 ^ (s.B k (Sum.inr 0))⁺.natAbs +
      s.x 0 ^ (s.B k (Sum.inl 0))⁻.natAbs * s.x 1 ^ (s.B k (Sum.inl 1))⁻.natAbs *
        s.f 0 ^ (s.B k (Sum.inr 0))⁻.natAbs := by
  simp [GeometricSeed.exchangePoly_def, GeometricSeed.clusterPosMonomial_def,
    GeometricSeed.clusterNegMonomial_def, GeometricSeed.stablePosMonomial_def,
    GeometricSeed.stableNegMonomial_def, Fin.prod_univ_two, mul_assoc]

/-- Explicit caterpillar cancellation on `a2GeometricMatrix`: after mutating along `[0, 1, 0]`,
the intermediate prime exchange binomial `X₁ Y₀ + 1` cancels out of `x 0`, leaving
`(X₀ + 1) / X₁`. -/
theorem universalGeometricSeed_a2GeometricMatrix_mutateWord_three :
    ((universalGeometricSeed a2GeometricMatrix).mutateWord [0, 1, 0]).x 0 =
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 1) ℤ) _ (MvPolynomial.X (Sum.inl 0) + 1) /
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 1) ℤ) _ (MvPolynomial.X (Sum.inl 1)) := by
  let A := MvPolynomial (Fin 2 ⊕ Fin 1) ℤ; let F₀ := FractionRing A
  let X₀ : F₀ := algebraMap A F₀ (MvPolynomial.X (Sum.inl 0))
  let X₁ : F₀ := algebraMap A F₀ (MvPolynomial.X (Sum.inl 1))
  let Y₀ : F₀ := algebraMap A F₀ (MvPolynomial.X (Sum.inr 0))
  have hinj := IsFractionRing.injective A F₀
  have hX₀ : X₀ ≠ 0 := (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
  have hX₁ : X₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
  have hP₁ : X₁ * Y₀ + 1 ≠ 0 := by
    have hpoly : (MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) + 1 : A) ≠ 0 :=
      fun h0 ↦ by have hev := congrArg (MvPolynomial.eval (fun _ ↦ 1)) h0; simp at hev
    simpa [X₁, Y₀, map_add, map_mul] using (map_ne_zero_iff _ hinj).mpr hpoly
  let s₀ := universalGeometricSeed a2GeometricMatrix
  have hs₁_x0 : (s₀.mutate 0).x 0 = (X₁ * Y₀ + 1) / X₀ := by
    have hB0 : s₀.B 0 (Sum.inl 0) = 0 ∧ s₀.B 0 (Sum.inl 1) = 1 ∧ s₀.B 0 (Sum.inr 0) = 1 := by
      simp [s₀, a2GeometricMatrix_def]
    rw [GeometricSeed.mutate_x_same, exchangePoly_finTwoOne, hB0.1, hB0.2.1, hB0.2.2]
    simp only [s₀, universalGeometricSeed_x, universalGeometricSeed_f,
      zp0, zp1, zn0, zn1, pow_zero, pow_one, one_mul]
    change X₀⁻¹ * (X₁ * Y₀ + 1) = (X₁ * Y₀ + 1) / X₀; field_simp [hX₀]
  have hs₂_x1 : ((s₀.mutate 0).mutate 1).x 1 = (X₀ + X₁ * Y₀ + 1) / (X₀ * X₁) := by
    have hB1 : (s₀.mutate 0).B 1 (Sum.inl 0) = 1 ∧ (s₀.mutate 0).B 1 (Sum.inl 1) = 0 ∧
        (s₀.mutate 0).B 1 (Sum.inr 0) = 0 := by simp [s₀, a2GeometricMatrix_def,
      wideMatrixMutation_apply]
    rw [GeometricSeed.mutate_x_same, exchangePoly_finTwoOne, hs₁_x0,
      GeometricSeed.mutate_x_of_ne s₀ (by decide : (1 : Fin 2) ≠ 0), hB1.1, hB1.2.1, hB1.2.2]
    simp only [s₀, universalGeometricSeed_x, universalGeometricSeed_f, GeometricSeed.mutate_f,
      zp0, zp1, zn0, zn1, pow_zero, pow_one, mul_one]
    change X₁⁻¹ * ((X₁ * Y₀ + 1) / X₀ + 1) = (X₀ + X₁ * Y₀ + 1) / (X₀ * X₁)
    field_simp [hX₀, hX₁]; ring
  simp only [GeometricSeed.mutateWord_cons, GeometricSeed.mutateWord_nil, map_add, map_one]
  change (((s₀.mutate 0).mutate 1).mutate 0).x 0 = (X₀ + 1) / X₁
  have hB2 : ((s₀.mutate 0).mutate 1).B 0 (Sum.inl 0) = 0 ∧
      ((s₀.mutate 0).mutate 1).B 0 (Sum.inl 1) = 1 ∧
      ((s₀.mutate 0).mutate 1).B 0 (Sum.inr 0) = -1 := by simp [s₀, a2GeometricMatrix_def,
    wideMatrixMutation_apply]
  rw [GeometricSeed.mutate_x_same, exchangePoly_finTwoOne, hs₂_x1,
    GeometricSeed.mutate_x_of_ne (s₀.mutate 0) (by decide : (0 : Fin 2) ≠ 1), hs₁_x0,
    hB2.1, hB2.2.1, hB2.2.2]
  simp only [s₀, universalGeometricSeed_f, GeometricSeed.mutate_f,
    zp0, zp1, zpm1, zn0, zn1, znm1, pow_zero, pow_one, one_mul, mul_one]
  change ((X₁ * Y₀ + 1) / X₀)⁻¹ * ((X₀ + X₁ * Y₀ + 1) / (X₀ * X₁) + Y₀) = (X₀ + 1) / X₁
  field_simp [hX₀, hX₁, hP₁]; ring

/-- Non-vacuous witness of `universalGeometricSeed_clusterAlgebra_le_upperClusterAlgebra` on
`a2GeometricMatrix`. -/
theorem a2GeometricMatrix_clusterAlgebra_le_upperClusterAlgebra :
    (universalGeometricSeed a2GeometricMatrix).clusterAlgebra ℤ ≤
      (universalGeometricSeed a2GeometricMatrix).upperClusterAlgebra ℤ :=
  universalGeometricSeed_clusterAlgebra_le_upperClusterAlgebra ℤ
    isSkewSymmetrizer_a2GeometricMatrix

/-- Non-skew-symmetrizable perturbation of `a2GeometricMatrix` obtained by setting the diagonal
entry `(0, Sum.inl 0)` to `1`. -/
def nonSkewGeometricMatrix : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℤ :=
  Matrix.of fun
    | 0, Sum.inl 0 => 1 | 0, Sum.inl 1 => 1 | 1, Sum.inl 0 => -1 | 0, Sum.inr 0 => 1 | _, _ => 0

theorem nonSkewGeometricMatrix_def :
    nonSkewGeometricMatrix = Matrix.of fun
      | 0, Sum.inl 0 => 1 | 0, Sum.inl 1 => 1 | 1, Sum.inl 0 => -1
      | 0, Sum.inr 0 => 1 | _, _ => 0 := by rfl

/-- `principalPart nonSkewGeometricMatrix` admits no skew-symmetrizer because its `(0, 0)`
diagonal entry is `1 ≠ 0`. -/
theorem not_isSkewSymmetrizer_nonSkewGeometricMatrix :
    ¬ ∃ d : Fin 2 → ℤ, (principalPart nonSkewGeometricMatrix).IsSkewSymmetrizer d := by
  rintro ⟨d, hd⟩; have h0 := hd.apply_self 0; simp [nonSkewGeometricMatrix_def] at h0

private noncomputable def evalOneUnitDenomSubalgebra (σ : Type*) :
    Subalgebra ℤ (FractionRing (MvPolynomial σ ℤ)) where
  carrier := { z | ∃ (P M : MvPolynomial σ ℤ), MvPolynomial.eval (fun _ ↦ 1) M = 1 ∧
    z * algebraMap (MvPolynomial σ ℤ) _ M = algebraMap (MvPolynomial σ ℤ) _ P }
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨Pa, Ma, hMa, ha⟩ ⟨Pb, Mb, hMb, hb⟩
    exact ⟨Pa * Mb + Pb * Ma, Ma * Mb, by simp [hMa, hMb],
      by rw [map_add, map_mul, map_mul, map_mul, ← ha, ← hb]; ring⟩
  mul_mem' := by
    rintro a b ⟨Pa, Ma, hMa, ha⟩ ⟨Pb, Mb, hMb, hb⟩
    exact ⟨Pa * Pb, Ma * Mb, by simp [hMa, hMb], by rw [map_mul, map_mul, ← ha, ← hb]; ring⟩
  algebraMap_mem' n := ⟨MvPolynomial.C n, 1, by simp, by
    rw [map_one, mul_one, ← MvPolynomial.algebraMap_eq, eq_intCast, eq_intCast, map_intCast]⟩

/-- Sharpness of the skew-symmetrizability hypothesis: mutating `universalGeometricSeed
nonSkewGeometricMatrix` twice in direction `0` produces a rational function outside
`(universalGeometricSeed nonSkewGeometricMatrix).laurentSubalgebra ℤ`. -/
theorem nonSkewGeometricMatrix_not_mem_laurentSubalgebra :
    ((universalGeometricSeed nonSkewGeometricMatrix).mutateWord [0, 0]).x 0 ∉
      (universalGeometricSeed nonSkewGeometricMatrix).laurentSubalgebra ℤ := by
  let A := MvPolynomial (Fin 2 ⊕ Fin 1) ℤ; let F₀ := FractionRing A
  let s₀ := universalGeometricSeed nonSkewGeometricMatrix
  have hle : s₀.laurentSubalgebra ℤ ≤ evalOneUnitDenomSubalgebra (Fin 2 ⊕ Fin 1) := by
    rw [GeometricSeed.laurentSubalgebra_def]
    refine seedLaurentSubalgebra_le_iff.mpr ⟨fun v ↦ ⟨MvPolynomial.X v, 1, by simp,
        by cases v <;> simp [s₀]⟩, fun v ↦ ⟨1, MvPolynomial.X v, by simp,
      by cases v <;> simp [s₀, MvPolynomial.X_ne_zero]⟩⟩
  let X₀p : A := MvPolynomial.X (Sum.inl 0); let X₁p : A := MvPolynomial.X (Sum.inl 1)
  let Y₀p : A := MvPolynomial.X (Sum.inr 0)
  let X₀ : F₀ := algebraMap A F₀ X₀p; let X₁ : F₀ := algebraMap A F₀ X₁p
  let Y₀ : F₀ := algebraMap A F₀ Y₀p; have hinj := IsFractionRing.injective A F₀
  have hX₀ : X₀ ≠ 0 := (map_ne_zero_iff _ hinj).mpr (MvPolynomial.X_ne_zero _)
  have hden : algebraMap A F₀ (X₀p * X₁p * Y₀p + 1) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ 1)) h0; simp [X₀p, X₁p, Y₀p] at hev
  have hs₁_x0 : (s₀.mutate 0).x 0 = (X₀ * X₁ * Y₀ + 1) / X₀ := by
    have hB0 : s₀.B 0 (Sum.inl 0) = 1 ∧ s₀.B 0 (Sum.inl 1) = 1 ∧ s₀.B 0 (Sum.inr 0) = 1 := by
      simp [s₀, nonSkewGeometricMatrix_def]
    rw [GeometricSeed.mutate_x_same, exchangePoly_finTwoOne, hB0.1, hB0.2.1, hB0.2.2]
    simp only [s₀, universalGeometricSeed_x, universalGeometricSeed_f, zp1, zn1, pow_zero,
      pow_one, one_mul]
    change X₀⁻¹ * (X₀ * X₁ * Y₀ + 1) = (X₀ * X₁ * Y₀ + 1) / X₀; field_simp [hX₀]
  have hs₂_x0 : (s₀.mutateWord [0, 0]).x 0 =
      algebraMap A F₀ (X₀p + X₀p * X₁p ^ 2 * Y₀p ^ 2 + X₁p * Y₀p) /
        algebraMap A F₀ (X₀p * X₁p * Y₀p + 1) := by
    have hB1 : (s₀.mutate 0).B 0 (Sum.inl 0) = -1 ∧ (s₀.mutate 0).B 0 (Sum.inl 1) = -1 ∧
        (s₀.mutate 0).B 0 (Sum.inr 0) = -1 := by simp [s₀, nonSkewGeometricMatrix_def]
    rw [GeometricSeed.mutateWord_cons, GeometricSeed.mutateWord_singleton,
      GeometricSeed.mutate_x_same, exchangePoly_finTwoOne, hs₁_x0,
      GeometricSeed.mutate_x_of_ne s₀ (by decide : (1 : Fin 2) ≠ 0), hB1.1, hB1.2.1, hB1.2.2]
    simp only [s₀, universalGeometricSeed_x, universalGeometricSeed_f, GeometricSeed.mutate_f,
      zpm1, znm1, pow_zero, pow_one, one_mul, map_add, map_mul, map_pow, map_one]
    have hden' : X₀ * X₁ * Y₀ + 1 ≠ 0 := by simpa [X₀, X₁, Y₀, map_add, map_mul] using hden
    change ((X₀ * X₁ * Y₀ + 1) / X₀)⁻¹ * (1 + ((X₀ * X₁ * Y₀ + 1) / X₀) * X₁ * Y₀) =
      (X₀ + X₀ * X₁ ^ 2 * Y₀ ^ 2 + X₁ * Y₀) / (X₀ * X₁ * Y₀ + 1)
    field_simp [hX₀, hden']; ring
  intro hmem; obtain ⟨P, M, hM1, hPM⟩ := hle hmem
  rw [hs₂_x0, div_mul_eq_mul_div, div_eq_iff hden, ← map_mul, ← map_mul] at hPM
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ 1)) (hinj hPM)
  simp only [map_mul, map_add, map_pow, map_one, hM1, X₀p, X₁p, Y₀p, MvPolynomial.eval_X] at hev
  omega

/-- Consequently, `clusterAlgebra ℤ ≤ upperClusterAlgebra ℤ` fails for
`universalGeometricSeed nonSkewGeometricMatrix`. -/
theorem nonSkewGeometricMatrix_not_clusterAlgebra_le_upperClusterAlgebra :
    ¬ ((universalGeometricSeed nonSkewGeometricMatrix).clusterAlgebra ℤ ≤
      (universalGeometricSeed nonSkewGeometricMatrix).upperClusterAlgebra ℤ) := by
  intro hle; let s₀ := universalGeometricSeed nonSkewGeometricMatrix
  have hca : (s₀.mutateWord [0, 0]).x 0 ∈ s₀.clusterAlgebra ℤ :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨[0, 0], 0, rfl⟩))
  exact nonSkewGeometricMatrix_not_mem_laurentSubalgebra
    ((GeometricSeed.mem_upperClusterAlgebra.mp (hle hca)) [])

end Witnesses

end ClusterAlgebra
