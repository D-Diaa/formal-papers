module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DiagonalIntegral

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-Degree Theta-Point Integrals on `C^n`

This module evaluates the top-degree Macdonald integrals on the cohomology algebra `EvenCohom g n`
of the `n`-fold product `C^n` of a smooth projective curve of genus `g`:

`integral (((j.factorial : ℚ)⁻¹) • (eTheta g n ^ j * eSumPt g n ^ (n - j))) = n! * C(g, j)`

for every `j ≤ n`.

The proof combines two elementary ingredients:
1. For square-zero commuting generators (`eThetaComp_sq`, `ePt_sq`), expanding `(∑ f)^k` yields
   `k! • ∑_{|T| = k} ∏_{i ∈ T} f i`.
2. An index-avoidance invariance property of `CurveCohomAlg.thetaComp`: whenever an element `x`
   avoids the `i`-th symplectic pair `(α_i, β_i)`, all off-diagonal terms
   `single a (.alpha i) * single b (.beta i) * x` (`a ≠ b`) have vanishing top-degree integral,
   so `integral (eThetaComp i * x) = ∑ a, integral (ePt a * x)`.

## Main declarations

* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.integral_prod_eThetaComp_mul_prod_ePt`:
  `integral ((∏ i ∈ I, eThetaComp i) * (∏ a ∈ A, ePt a)) = I.card!` when `I.card + A.card = n`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.integral_theta_pow_sumPt_pow`:
  `integral (((j.factorial : ℚ)⁻¹) • (eTheta g n ^ j * eSumPt g n ^ (n - j))) = n! * C(g, j)`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

namespace EvenCohom

variable {g n : ℕ}

/-! ### 1. Powers of Sums of Square-Zero Commuting Elements -/

private lemma add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {x y : R} (hx : x * x = 0) :
    ∀ k : ℕ, (x + y) ^ (k + 1) = y ^ (k + 1) + (k + 1) • (x * y ^ k)
  | 0 => by simp [add_comm]
  | k + 1 => by
    rw [pow_succ, add_pow_of_sq_eq_zero hx k]
    have hmul : (y ^ (k + 1) + (k + 1) • (x * y ^ k)) * (x + y) =
        y ^ (k + 2) + (k + 1) • (x * x * y ^ k) + (k + 2) • (x * y ^ (k + 1)) := by
      simp only [add_mul, mul_add, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hmul, hx, zero_mul, smul_zero, add_zero]

private lemma pow_sum_of_sq_eq_zero {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) (hsq : ∀ i ∈ s, f i * f i = 0) :
    ∀ k : ℕ, (∑ i ∈ s, f i) ^ k =
      k.factorial • ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ := by
        ext t; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; simp
      simp [hempty]
  | insert a s ha ih =>
    intro k
    have hsq_a : f a * f a = 0 := hsq a (Finset.mem_insert_self a s)
    have hsq_s : ∀ i ∈ s, f i * f i = 0 := fun i hi => hsq i (Finset.mem_insert_of_mem hi)
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_insert ha, add_pow_of_sq_eq_zero hsq_a k, ih hsq_s (k + 1), ih hsq_s k,
        Finset.powersetCard_succ_insert ha, Finset.sum_union, smul_add]
      · congr 1
        rw [mul_smul_comm, smul_smul, Nat.factorial_succ, Finset.mul_sum, Finset.sum_image]
        · congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
          rw [Finset.prod_insert hat]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
          have ha₂ : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
          have := congrArg (fun u => Finset.erase u a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2
        have hau : a ∈ s := (Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u)
        exact ha hau

/-! ### 2. Index-Avoidance Invariance for `eThetaComp` -/

private def AvoidsAt (a : Fin n) (i : Fin g) (x : CurveCohomAlg g n) : Prop :=
  ∀ u : BasisTuple g n, x.coeff u ≠ 0 → u a ≠ .alpha i ∧ u a ≠ .beta i

private def AvoidsIndex (i : Fin g) (x : CurveCohomAlg g n) : Prop :=
  ∀ a : Fin n, AvoidsAt a i x

private lemma avoidsAt_of_avoidsIndex {i : Fin g} {x : CurveCohomAlg g n}
    (hx : AvoidsIndex i x) (a : Fin n) : AvoidsAt a i x := hx a

private lemma avoidsIndex_one (i : Fin g) : AvoidsIndex i (1 : CurveCohomAlg g n) := by
  intro a u hu
  have h1 : u = oneTuple g n := by
    by_contra hne
    exact hu (by rw [CurveCohomAlg.one_coeff]; simp [hne])
  subst h1
  simp

private lemma avoidsIndex_single_of_ne (a : Fin n) {i : Fin g} {b : CurveBasis g}
    (hb1 : b ≠ .alpha i) (hb2 : b ≠ .beta i) :
    AvoidsIndex i (CurveCohomAlg.single a b) := by
  intro c u hu
  have h1 : u = CurveCohomAlg.insTuple a b := by
    by_contra hne
    apply hu
    rw [CurveCohomAlg.single_eq, CurveCohomAlg.basis_coeff]; simp [hne]
  subst h1
  rw [CurveCohomAlg.insTuple_eq]
  by_cases hca : c = a
  · subst hca; simp [hb1, hb2]
  · simp [Function.update_of_ne hca]

private lemma avoidsIndex_pt (a : Fin n) (i : Fin g) :
    AvoidsIndex i (CurveCohomAlg.pt a) := by
  rw [CurveCohomAlg.pt_eq]
  exact avoidsIndex_single_of_ne a (by simp) (by simp)

private lemma avoidsIndex_sum {ι : Type*} {s : Finset ι} {i : Fin g}
    {f : ι → CurveCohomAlg g n} (hf : ∀ t ∈ s, AvoidsIndex i (f t)) :
    AvoidsIndex i (∑ t ∈ s, f t) := by
  intro a u hu
  rw [CurveCohomAlg.sum_coeff] at hu
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact hf t ht a u hne

private lemma avoidsIndex_mul {i : Fin g} {x y : CurveCohomAlg g n}
    (hx : AvoidsIndex i x) (hy : AvoidsIndex i y) : AvoidsIndex i (x * y) := by
  intro a w hw
  rw [CurveCohomAlg.mul_coeff] at hw
  obtain ⟨u, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  split_ifs at h2 with htarget
  · have hxu : x.coeff u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hyv : y.coeff v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hwa : w a = (CurveBasis.mulOne (u a) (v a)).2 := by
      rw [← htarget, mulTupleTarget_apply]
    rw [hwa]
    have hua := hx a u hxu
    have hva := hy a v hyv
    cases hu_eq : u a <;> cases hv_eq : v a <;> simp_all <;> split_ifs <;> simp
  · exact (h2 rfl).elim

private lemma avoidsIndex_thetaComp_of_ne {i j : Fin g} (hij : j ≠ i) :
    AvoidsIndex i (CurveCohomAlg.thetaComp (n := n) j) := by
  rw [CurveCohomAlg.thetaComp_eq]
  refine avoidsIndex_mul (avoidsIndex_sum fun a _ => ?_) (avoidsIndex_sum fun b _ => ?_)
  · exact avoidsIndex_single_of_ne a (by simp [hij]) (by simp)
  · exact avoidsIndex_single_of_ne b (by simp) (by simp [hij])

private lemma avoidsAt_single_mul_of_ne {a b : Fin n} (hab : a ≠ b) (i : Fin g)
    (c : CurveBasis g) {x : CurveCohomAlg g n} (hx : AvoidsAt a i x) :
    AvoidsAt a i (CurveCohomAlg.single b c * x) := by
  intro w hw
  rw [CurveCohomAlg.mul_coeff] at hw
  obtain ⟨u, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  split_ifs at h2 with htarget
  · have hsu : (CurveCohomAlg.single b c).coeff u ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hxv : x.coeff v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hu : u = CurveCohomAlg.insTuple b c := by
      by_contra hne
      apply hsu
      rw [CurveCohomAlg.single_eq, CurveCohomAlg.basis_coeff]; simp [hne]
    subst hu
    have hwa : w a = v a := by
      rw [← htarget, mulTupleTarget_apply, CurveCohomAlg.insTuple_eq,
        Function.update_of_ne hab, oneTuple_apply, CurveBasis.mulOne_one_left_simp]
    rw [hwa]
    exact hx v hxv
  · exact (h2 rfl).elim

private lemma integral_single_alpha_mul_eq_zero {a : Fin n} {i : Fin g} {y : CurveCohomAlg g n}
    (hy : AvoidsAt a i y) :
    (CurveCohomAlg.single a (.alpha i) * y).integral = 0 := by
  rw [CurveCohomAlg.integral_eq, CurveCohomAlg.mul_coeff]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with htarget
  · by_cases hsu : (CurveCohomAlg.single a (.alpha i)).coeff u = 0
    · rw [hsu, zero_mul, zero_mul]
    · by_cases hyv : y.coeff v = 0
      · rw [hyv, mul_zero, zero_mul]
      · have hu : u = CurveCohomAlg.insTuple a (.alpha i) := by
          by_contra hne
          apply hsu
          rw [CurveCohomAlg.single_eq, CurveCohomAlg.basis_coeff]; simp [hne]
        subst hu
        have hmc : mulTupleCoeff (CurveCohomAlg.insTuple a (.alpha i)) v = 0 := by
          by_contra hnz
          have ha_nz : (CurveBasis.mulOne (.alpha i) (v a)).1 ≠ 0 := by
            have h := (mulTupleCoeff_ne_zero_iff (CurveCohomAlg.insTuple a (.alpha i)) v).mp hnz a
            simpa [CurveCohomAlg.insTuple_eq] using h
          have ha_pt : (CurveBasis.mulOne (.alpha i) (v a)).2 = .pt := by
            have h := congrFun htarget a
            simpa [mulTupleTarget_apply, CurveCohomAlg.insTuple_eq, ptTuple_apply] using h
          have hva := hy v hyv
          cases hv_eq : v a with
          | one => simp [hv_eq] at ha_pt
          | pt => simp [hv_eq] at ha_nz
          | alpha j => simp [hv_eq] at ha_nz
          | beta j =>
            by_cases hij : i = j
            · subst hij; exact hva.2 hv_eq
            · simp [hv_eq, hij] at ha_nz
        rw [hmc, mul_zero]
  · rfl

private lemma integral_eThetaComp_mul_of_avoids {i : Fin g} {x : EvenCohom g n}
    (hx : AvoidsIndex i x.val) :
    integral (eThetaComp i * x) = ∑ a : Fin n, integral (ePt a * x) := by
  have hval : (eThetaComp i * x).val =
      ∑ a : Fin n, ∑ b : Fin n,
        CurveCohomAlg.single a (.alpha i) * (CurveCohomAlg.single b (.beta i) * x.val) := by
    rw [mul_val, eThetaComp_val, CurveCohomAlg.thetaComp_eq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc]
  rw [integral_eq, hval, CurveCohomAlg.integral_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [CurveCohomAlg.integral_sum, Finset.sum_eq_single a]
  · rw [← mul_assoc, CurveCohomAlg.single_mul_single_same]
    simp only [CurveBasis.mulOne_alpha_beta, ↓reduceIte, one_smul, integral_eq, mul_val, ePt_val,
      CurveCohomAlg.pt_eq]
  · intro b _ hba
    exact integral_single_alpha_mul_eq_zero
      (avoidsAt_single_mul_of_ne hba.symm i (.beta i) (avoidsAt_of_avoidsIndex hx a))
  · intro h; exact (h (Finset.mem_univ a)).elim

/-! ### 3. Evaluation of Top-Degree Products and Macdonald Integrals -/

private lemma integral_prod_ePt_univ :
    integral (∏ a : Fin n, ePt (g := g) a) = 1 := by
  rw [integral_eq, CurveCohomAlg.integral_eq, prod_ePt_val, CurveCohomAlg.basis_coeff]
  have hpt : (fun a : Fin n => if a ∈ (Finset.univ : Finset (Fin n)) then
      (CurveBasis.pt (g := g)) else .one) = ptTuple g n := by
    funext a; simp
  rw [hpt]; simp

private lemma ePt_mul_prod_ePt_of_mem {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    ePt (g := g) a * ∏ b ∈ A, ePt b = 0 := by
  rw [← Finset.mul_prod_erase A (fun b => ePt (g := g) b) ha, ← mul_assoc, ePt_sq, zero_mul]

private lemma avoidsIndex_prod_eThetaComp_mul_prod_ePt {i : Fin g} {I : Finset (Fin g)}
    (hi : i ∉ I) (A : Finset (Fin n)) :
    AvoidsIndex i ((∏ j ∈ I, eThetaComp (n := n) j) * ∏ a ∈ A, ePt a).val := by
  rw [mul_val]
  refine avoidsIndex_mul ?_ ?_
  · induction I using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, one_val]
      exact avoidsIndex_one i
    | insert j I hj ih =>
      have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j I)
      have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, mul_val, eThetaComp_val]
      exact avoidsIndex_mul (avoidsIndex_thetaComp_of_ne hji) (ih hiI)
  · induction A using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, one_val]
      exact avoidsIndex_one i
    | insert a A ha ih =>
      rw [Finset.prod_insert ha, mul_val, ePt_val]
      exact avoidsIndex_mul (avoidsIndex_pt a i) ih

/-- Top-degree integral of a product of distinct theta components and point classes. -/
theorem integral_prod_eThetaComp_mul_prod_ePt (I : Finset (Fin g)) :
    ∀ A : Finset (Fin n), I.card + A.card = n →
      integral ((∏ i ∈ I, eThetaComp (n := n) i) * ∏ a ∈ A, ePt a) = (I.card.factorial : ℚ) := by
  induction I using Finset.induction with
  | empty =>
    intro A hcard
    simp only [Finset.card_empty, zero_add, Finset.prod_empty, one_mul, Nat.factorial_zero,
      Nat.cast_one] at hcard ⊢
    have hA : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hcard)
    rw [hA]
    exact integral_prod_ePt_univ
  | insert i I hi ih =>
    intro A hcard
    rw [Finset.prod_insert hi, mul_assoc,
      integral_eThetaComp_mul_of_avoids (avoidsIndex_prod_eThetaComp_mul_prod_ePt hi A)]
    have hcard_ins : I.card + 1 + A.card = n := by
      rwa [Finset.card_insert_of_notMem hi] at hcard
    have hterm : ∀ a : Fin n,
        integral (ePt a * ((∏ j ∈ I, eThetaComp j) * ∏ b ∈ A, ePt b)) =
          if a ∈ A then 0 else (I.card.factorial : ℚ) := by
      intro a
      split_ifs with ha
      · have hzero : ePt a * ((∏ j ∈ I, eThetaComp j) * ∏ b ∈ A, ePt b) = 0 := by
          calc
            ePt a * ((∏ j ∈ I, eThetaComp j) * ∏ b ∈ A, ePt b)
                = (∏ j ∈ I, eThetaComp j) * (ePt a * ∏ b ∈ A, ePt b) := by ring
            _ = 0 := by rw [ePt_mul_prod_ePt_of_mem ha, mul_zero]
        rw [hzero, integral_zero]
      · have hmul : ePt a * ((∏ j ∈ I, eThetaComp j) * ∏ b ∈ A, ePt b) =
            (∏ j ∈ I, eThetaComp j) * ∏ b ∈ insert a A, ePt b := by
          rw [Finset.prod_insert ha]; ring
        rw [hmul]
        exact ih (insert a A) (by rw [Finset.card_insert_of_notMem ha]; omega)
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcompl : (Finset.univ.filter fun a : Fin n => a ∉ A).card = I.card + 1 := by
      have hset : (Finset.univ.filter fun a : Fin n => a ∉ A) = Finset.univ \ A := by
        ext a; simp
      rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcompl, Finset.card_insert_of_notMem hi, Nat.factorial_succ, Nat.cast_mul]

/-- Top-degree Macdonald integral on `C^n`:
`∫ (j!⁻¹ • (θ^j * X^(n - j))) = n! * C(g, j)` for every `j ≤ n`. -/
theorem integral_theta_pow_sumPt_pow (g n j : ℕ) (hj : j ≤ n) :
    integral (((j.factorial : ℚ)⁻¹) • (eTheta g n ^ j * eSumPt g n ^ (n - j))) =
      (n.factorial : ℚ) * (g.choose j : ℚ) := by
  have htheta : eTheta g n ^ j =
      (j.factorial : ℚ) • ∑ I ∈ (Finset.univ : Finset (Fin g)).powersetCard j,
        ∏ i ∈ I, eThetaComp (n := n) i := by
    rw [eTheta_eq, pow_sum_of_sq_eq_zero Finset.univ _ (fun i _ => eThetaComp_sq i) j,
      ← Nat.cast_smul_eq_nsmul ℚ]
  have hsumPt : eSumPt g n ^ (n - j) =
      ((n - j).factorial : ℚ) • ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - j),
        ∏ a ∈ A, ePt (g := g) a := by
    rw [eSumPt_eq, pow_sum_of_sq_eq_zero Finset.univ _ (fun a _ => ePt_sq a) (n - j),
      ← Nat.cast_smul_eq_nsmul ℚ]
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [htheta, hsumPt, smul_mul_smul_comm, smul_smul,
    show (j.factorial : ℚ)⁻¹ * ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) =
      ((n - j).factorial : ℚ) by field_simp,
    integral_smul, Finset.sum_mul, integral_sum]
  have hinner : ∀ I ∈ (Finset.univ : Finset (Fin g)).powersetCard j,
      integral ((∏ i ∈ I, eThetaComp (n := n) i) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - j), ∏ a ∈ A, ePt (g := g) a) =
      (n.choose (n - j) : ℚ) * (j.factorial : ℚ) := by
    intro I hI
    have hIc : I.card = j := (Finset.mem_powersetCard.mp hI).2
    rw [Finset.mul_sum, integral_sum]
    have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - j),
        integral ((∏ i ∈ I, eThetaComp (n := n) i) * ∏ a ∈ A, ePt (g := g) a) =
          (j.factorial : ℚ) := by
      intro A hA
      have hAc : A.card = n - j := (Finset.mem_powersetCard.mp hA).2
      rw [integral_prod_eThetaComp_mul_prod_ePt I A (by omega), hIc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.choose_symm hj]
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  calc
    ((n - j).factorial : ℚ) * ((g.choose j : ℚ) * ((n.choose j : ℚ) * (j.factorial : ℚ)))
        = ((n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) *
            (g.choose j : ℚ) := by ring
    _ = (n.factorial : ℚ) * (g.choose j : ℚ) := by rw [hch]

end EvenCohom

end AlgebraicGeometry.BrillNoetherFormula

end
