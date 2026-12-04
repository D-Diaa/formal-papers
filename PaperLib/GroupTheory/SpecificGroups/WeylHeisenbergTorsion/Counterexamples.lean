module

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Retraction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Counterexamples and Literature Errata for Higher Torsion Weyl--Heisenberg Groups

Establishes sharp finite counterexamples separating $E_1(5)$ from $E_1^+$ ($3125 \neq 125$),
refuting multiplicativity of the literal literature $\nu_{2,0}$ formula and of the factorwise
product $\varphi_1 \otimes \varphi_1$ on $E_2(9)_{(3)}$, and proving the unconditional
impossibility of any tensor-factorwise retraction $f^{\otimes 3} : E_3(9)_{(3)} \to E_3^+$ sending
$1 \mapsto 1$ and $J \mapsto J$.

## Main declarations

- `WeylHeisenberg.natCard_weylHeisenbergMod_five_one_one`,
  `WeylHeisenberg.natCard_weylHeisenbergPlus_five_one_one`,
  `WeylHeisenberg.not_mulEquiv_mod_plus_five_one_one`.
- `WeylHeisenberg.witnessM1Phase`, `WeylHeisenberg.literalFormulaB0`,
  `WeylHeisenberg.literalFormula_not_mul_on_commuting`.
- `WeylHeisenberg.tensorOfFactors`, `WeylHeisenberg.tensorPlusOfFactors`,
  `WeylHeisenberg.phi1_tensor_not_mul_on_commuting`,
  `WeylHeisenberg.no_power_preserving_factorwise_retraction_two_three_two`,
  `WeylHeisenberg.no_factorwise_retraction_three_three_two`.
-/

public section

namespace WeylHeisenberg

/-! ### Section 7: Sharp Counterexamples and Errata Witnesses -/

/-- At `p = 5, m = 1, n = 1`, `|E₁(5)| = 5^5 = 3125`. -/
theorem natCard_weylHeisenbergMod_five_one_one :
    Nat.card (WeylHeisenbergMod 5 1 1 (⟨2, rfl⟩ : Odd 5)) = 3125 := by
  have h5 : Odd 5 := ⟨2, rfl⟩
  let e : {A : ZMod 5 → ZMod 5 // ∑ q : ZMod 5, A q = 0} × ZMod 5 ≃
      WeylHeisenbergMod 5 1 1 h5 :=
    { toFun := fun p ↦ mkMod (p := 5) (m := 1) (n := 1) h5 (fun _ ↦ p.1.1) (fun _ ↦ p.1.2)
        (fun _ ↦ p.2)
      invFun := fun M ↦
        (⟨Classical.choose (exists_mkMod M) 0,
          Classical.choose (Classical.choose_spec (exists_mkMod M)) 0⟩,
         Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkMod M))) 0)
      left_inv := fun ⟨⟨A, hA⟩, b⟩ ↦ by
        let M := mkMod (p := 5) (m := 1) (n := 1) h5 (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)
        have hM := exists_mkMod M
        have hA' := Classical.choose_spec hM
        have heq : M = mkMod h5 (Classical.choose hM) (Classical.choose hA')
            (Classical.choose (Classical.choose_spec hA')) :=
          Classical.choose_spec (Classical.choose_spec hA')
        rw [mkMod_eq_iff] at heq
        exact Prod.ext (Subtype.ext <| funext fun q ↦ by
          simpa [Finset.univ_unique, Fin.default_eq_zero] using (heq.2 (fun _ ↦ q)).symm)
          (congr_fun heq.1 0).symm
      right_inv := fun M ↦ by
        have hM := exists_mkMod M
        have hA' := Classical.choose_spec hM
        have hM' : M = mkMod h5 (Classical.choose hM) (Classical.choose hA')
            (Classical.choose (Classical.choose_spec hA')) :=
          Classical.choose_spec (Classical.choose_spec hA')
        conv_rhs => rw [hM']
        rw [mkMod_eq_iff]
        exact ⟨funext fun i ↦ by fin_cases i; rfl, fun q ↦ by
          simp [Finset.univ_unique, Fin.default_eq_zero]⟩ }
  let e0 : {A : ZMod 5 → ZMod 5 // ∑ q : ZMod 5, A q = 0} ≃ (Fin 4 → ZMod 5) :=
    { toFun := fun A i ↦ A.1 (i.1 : ZMod 5)
      invFun := fun f ↦ ⟨fun q ↦ if h : q.val < 4 then f ⟨q.val, h⟩ else -(∑ i : Fin 4, f i), by
        change ∑ q : Fin 5, (if h : q.1 < 4 then f ⟨q.1, h⟩ else -(∑ i : Fin 4, f i)) = 0
        rw [Fin.sum_univ_five, Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Fin.isValue, Nat.reduceLT, ↓reduceDIte,
          lt_self_iff_false]
        change f 0 + f 1 + f 2 + f 3 + -(f 0 + f 1 + f 2 + f 3) = 0; ring⟩
      left_inv := fun ⟨A, hA⟩ ↦ Subtype.ext <| funext fun q ↦ by
        have hsum : A 0 + A 1 + A 2 + A 3 + A 4 = 0 := by
          have h5' : ∑ r : Fin 5, A (r.1 : ZMod 5) = 0 := hA
          rw [Fin.sum_univ_five] at h5'; exact h5'
        fin_cases q
        · rfl
        · rfl
        · rfl
        · rfl
        · change -(∑ i : Fin 4, A (i.1 : ZMod 5)) = A 4
          rw [Fin.sum_univ_four]; change -(A 0 + A 1 + A 2 + A 3) = A 4; linear_combination -hsum
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_congr e0]; simp [Nat.card_eq_fintype_card]

/-- At `p = 5, n = 1`, `|E₁⁺| = 5^3 = 125`. -/
theorem natCard_weylHeisenbergPlus_five_one_one :
    Nat.card (WeylHeisenbergPlus 5 1 (⟨2, rfl⟩ : Odd 5) (by omega)) = 125 := by
  have h5 : Odd 5 := ⟨2, rfl⟩
  let e : (ZMod 5 × ZMod 5 × ZMod 5) ≃ WeylHeisenbergPlus 5 1 h5 (by omega) :=
    { toFun := fun t ↦ mkPlus (n := 1) h5 (by omega) t.1 (fun _ ↦ t.2.1) (fun _ ↦ t.2.2)
      invFun := fun M ↦
        (Classical.choose (exists_mkPlus M),
         Classical.choose (Classical.choose_spec (exists_mkPlus M)) 0,
         Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkPlus M))) 0)
      left_inv := fun ⟨c, d, b⟩ ↦ by
        let M := mkPlus (n := 1) h5 (by omega) c (fun _ ↦ d) (fun _ ↦ b)
        have hM := exists_mkPlus M
        have heq : M = mkPlus (n := 1) h5 (by omega) (Classical.choose hM)
            (Classical.choose (Classical.choose_spec hM))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hM))) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
        rw [mkPlus_eq_iff] at heq
        exact Prod.ext heq.1.symm (Prod.ext (congr_fun heq.2.1 0).symm (congr_fun heq.2.2 0).symm)
      right_inv := fun M ↦ by
        have hM := exists_mkPlus M
        have hM' : M = mkPlus (n := 1) h5 (by omega) (Classical.choose hM)
            (Classical.choose (Classical.choose_spec hM))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hM))) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
        conv_rhs => rw [hM']
        rw [mkPlus_eq_iff]
        exact ⟨rfl, funext fun i ↦ by fin_cases i; rfl, funext fun i ↦ by fin_cases i; rfl⟩ }
  rw [← Nat.card_congr e]; simp [Nat.card_eq_fintype_card]

/-- **Erratum 1 Counterexample**: At `p = 5, m = 1, n = 1`, `E₁(5)` is NOT isomorphic to `E₁⁺`
(`3125 ≠ 125`), refuting the literature remark "for `m = 1` we obtain `E_n^+`". -/
theorem not_mulEquiv_mod_plus_five_one_one :
    ¬ Nonempty (WeylHeisenbergMod 5 1 1 (⟨2, rfl⟩ : Odd 5) ≃*
      WeylHeisenbergPlus 5 1 (⟨2, rfl⟩ : Odd 5) (by omega)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [natCard_weylHeisenbergMod_five_one_one, natCard_weylHeisenbergPlus_five_one_one] at h; omega

/-- The single-factor phase vector `M₁ = diag(ω₉, ω₉, ω₉⁷)` in `E₁(9)`. -/
def witnessM1Phase : ZMod 3 → ZMod (3 ^ 2) := fun q ↦ if q = 2 then 7 else 1

@[simp, grind =]
theorem witnessM1Phase_apply (q : ZMod 3) :
    witnessM1Phase q = if q = 2 then 7 else 1 := by rfl

theorem sum_witnessM1Phase : ∑ q : ZMod 3, witnessM1Phase q = 0 := by decide

/-- The literature's literal `b = 0` formula with the `ν_{2,0}` term included. -/
def literalFormulaB0 {p m : ℕ} (A : ZMod p → ZMod (p ^ m)) : ZMod p :=
  topDigit (A 0) + ((A 0).val % p : ℕ)

@[simp, grind =]
theorem literalFormulaB0_zero (p m : ℕ) :
    literalFormulaB0 (p := p) (m := m) 0 = 0 := by simp [literalFormulaB0]

/-- **Erratum 2(a) Counterexample**: At `p = 3, m = 2, n = 2`, the literature's literal formula
with `ν_{2,0}` fails multiplicativity on `A = M₁ ⊗ M₁⁻¹`, `B = M₁⁻¹ ⊗ M₁` (`A * B = 1`). -/
theorem literalFormula_not_mul_on_commuting :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let A1 : Fin 2 → ZMod 3 → ZMod (3 ^ 2) :=
      fun i q ↦ if i = 0 then witnessM1Phase q else -witnessM1Phase q
    let B1 : Fin 2 → ZMod 3 → ZMod (3 ^ 2) :=
      fun i q ↦ if i = 0 then -witnessM1Phase q else witnessM1Phase q
    have hA1 : ∀ i, ∑ q : ZMod 3, A1 i q = 0 := fun i ↦ by fin_cases i <;> decide
    have hB1 : ∀ i, ∑ q : ZMod 3, B1 i q = 0 := fun i ↦ by fin_cases i <;> decide
    let M : WeylHeisenbergMod 3 2 2 h3 := mkMod h3 A1 hA1 0
    let N : WeylHeisenbergMod 3 2 2 h3 := mkMod h3 B1 hB1 0
    M ^ 3 = 1 ∧ N ^ 3 = 1 ∧ M * N = 1 ∧
      (∑ i : Fin 2, literalFormulaB0 (A1 i)) + (∑ i : Fin 2, literalFormulaB0 (B1 i)) ≠
        ∑ i : Fin 2, literalFormulaB0 (fun q ↦ A1 i q + B1 i q) := by
  intro h3 A1 B1 hA1 hB1 M N
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_prime_eq_one_of_shift_zero_iff]; intro q; rw [Fin.sum_univ_two]
    generalize q 0 = r0; generalize q 1 = r1; revert r0 r1; decide
  · rw [pow_prime_eq_one_of_shift_zero_iff]; intro q; rw [Fin.sum_univ_two]
    generalize q 0 = r0; generalize q 1 = r1; revert r0 r1; decide
  · rw [mkMod_mul, ← mkMod_one h3, mkMod_eq_iff]
    refine ⟨by simp, fun q ↦ ?_⟩; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    generalize q 0 = r0; generalize q 1 = r1; revert r0 r1; decide
  · simp only [Fin.sum_univ_two, Fin.isValue, literalFormulaB0, topDigit_def]
    decide

private theorem sum_subRight_eq {p m : ℕ} [NeZero p] (f : ZMod p → ZMod (p ^ m)) (s : ZMod p) :
    ∑ q : ZMod p, f (q - s) = ∑ q : ZMod p, f q :=
  Fintype.sum_equiv (Equiv.subRight s) _ f (fun _ ↦ rfl)

/-- Tensor product of `n` single-factor elements in `E_1(p^m)` into `E_n(p^m)`. -/
noncomputable def tensorOfFactors {p m n : ℕ} [NeZero p] (hp : Odd p)
    (g : Fin n → WeylHeisenbergMod p m 1 hp) : WeylHeisenbergMod p m n hp :=
  mkMod hp (fun i ↦ Classical.choose (exists_mkMod (g i)) 0)
    (fun i ↦ Classical.choose (Classical.choose_spec (exists_mkMod (g i))) 0)
    (fun i ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkMod (g i)))) 0)

@[simp]
theorem tensorOfFactors_mkMod {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) :
    tensorOfFactors hp (fun i ↦ mkMod (n := 1) hp (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i)) =
      mkMod hp A hA b := by
  rw [tensorOfFactors, mkMod_eq_iff]
  have hcoord : ∀ i : Fin n,
      let gi := mkMod (n := 1) hp (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i)
      let hgi := exists_mkMod gi
      Classical.choose (Classical.choose_spec (Classical.choose_spec hgi)) 0 = b i ∧
      ∀ r, Classical.choose hgi 0 r = A i r := by
    intro i gi hgi
    have hA' := Classical.choose_spec hgi
    have heq : gi = mkMod hp (Classical.choose hgi) (Classical.choose hA')
        (Classical.choose (Classical.choose_spec hA')) :=
      Classical.choose_spec (Classical.choose_spec hA')
    rw [mkMod_eq_iff] at heq
    exact ⟨(congr_fun heq.1 0).symm, fun r ↦ by
      simpa [Finset.univ_unique, Fin.default_eq_zero] using (heq.2 (fun _ ↦ r)).symm⟩
  exact ⟨funext fun i ↦ (hcoord i).1, fun q ↦ Finset.sum_congr rfl fun i _ ↦ (hcoord i).2 (q i)⟩

/-- Tensor product of `n` elements in `E_1^+` into `E_n^+`. -/
noncomputable def tensorPlusOfFactors {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (g : Fin n → WeylHeisenbergPlus p 1 hp (by omega)) : WeylHeisenbergPlus p n hp hn :=
  mkPlus hp hn (∑ i : Fin n, Classical.choose (exists_mkPlus (g i)))
    (fun i ↦ Classical.choose (Classical.choose_spec (exists_mkPlus (g i))) 0)
    (fun i ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkPlus (g i)))) 0)

@[simp]
theorem tensorPlusOfFactors_mkPlus {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c d b : Fin n → ZMod p) :
    tensorPlusOfFactors hp hn (fun i ↦ mkPlus (n := 1) hp (by omega) (c i) (fun _ ↦ d i)
      (fun _ ↦ b i)) = mkPlus hp hn (∑ i, c i) d b := by
  rw [tensorPlusOfFactors, mkPlus_eq_iff]
  have hcoord : ∀ i : Fin n,
      let gi := mkPlus (n := 1) hp (by omega) (c i) (fun _ ↦ d i) (fun _ ↦ b i)
      let hgi := exists_mkPlus gi
      Classical.choose hgi = c i ∧ Classical.choose (Classical.choose_spec hgi) 0 = d i ∧
      Classical.choose (Classical.choose_spec (Classical.choose_spec hgi)) 0 = b i := by
    intro i gi hgi
    have heq : gi = mkPlus (n := 1) hp (by omega) (Classical.choose hgi)
        (Classical.choose (Classical.choose_spec hgi))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hgi))) :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hgi))
    rw [mkPlus_eq_iff] at heq
    exact ⟨heq.1.symm, (congr_fun heq.2.1 0).symm, (congr_fun heq.2.2 0).symm⟩
  exact ⟨Finset.sum_congr rfl fun i _ ↦ (hcoord i).1,
    funext fun i ↦ (hcoord i).2.1, funext fun i ↦ (hcoord i).2.2⟩

private theorem tensorOfFactors_mul {p m n : ℕ} [NeZero p] (hp : Odd p)
    (g h : Fin n → WeylHeisenbergMod p m 1 hp) :
    tensorOfFactors hp (fun i ↦ g i * h i) = tensorOfFactors hp g * tensorOfFactors hp h := by
  have hrep : ∀ u : WeylHeisenbergMod p m 1 hp,
      u = mkMod (n := 1) hp (fun _ ↦ Classical.choose (exists_mkMod u) 0)
        (fun _ ↦ Classical.choose (Classical.choose_spec (exists_mkMod u)) 0)
        (fun _ ↦
          Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkMod u))) 0) :=
    fun u ↦ by
      have hA' := Classical.choose_spec (exists_mkMod u)
      have hu : u = mkMod hp (Classical.choose (exists_mkMod u)) (Classical.choose hA')
          (Classical.choose (Classical.choose_spec hA')) :=
        Classical.choose_spec (Classical.choose_spec hA')
      conv_lhs => rw [hu]
      rw [mkMod_eq_iff]
      exact ⟨funext fun j ↦ by fin_cases j; rfl, fun q ↦ by
        simp [Finset.univ_unique, Fin.default_eq_zero]⟩
  have hgh : (fun i ↦ g i * h i) = fun i ↦
      mkMod (n := 1) hp
        (fun _ q ↦ Classical.choose (exists_mkMod (g i)) 0 q +
          Classical.choose (exists_mkMod (h i)) 0
            (q - Classical.choose (Classical.choose_spec
              (Classical.choose_spec (exists_mkMod (g i)))) 0))
        (fun _ ↦ by
          rw [Finset.sum_add_distrib,
            Classical.choose (Classical.choose_spec (exists_mkMod (g i))) 0, zero_add,
            sum_subRight_eq, Classical.choose (Classical.choose_spec (exists_mkMod (h i))) 0])
        (fun _ ↦
          Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkMod (g i)))) 0 +
          Classical.choose (Classical.choose_spec
            (Classical.choose_spec (exists_mkMod (h i)))) 0) :=
    funext fun i ↦ by
      calc g i * h i
          = mkMod (n := 1) hp (fun _ ↦ Classical.choose (exists_mkMod (g i)) 0) _ _ *
              mkMod (n := 1) hp (fun _ ↦ Classical.choose (exists_mkMod (h i)) 0) _ _ := by
                rw [← hrep (g i), ← hrep (h i)]
        _ = _ := by rw [mkMod_mul, mkMod_eq_iff]; exact ⟨rfl, fun _ ↦ rfl⟩
  rw [hgh, tensorOfFactors_mkMod]
  conv_rhs => rw [show g = fun i ↦ mkMod (n := 1) hp _ _ _ from funext fun i ↦ hrep (g i),
    show h = fun i ↦ mkMod (n := 1) hp _ _ _ from funext fun i ↦ hrep (h i),
    tensorOfFactors_mkMod, tensorOfFactors_mkMod, mkMod_mul]
  rw [mkMod_eq_iff]; exact ⟨rfl, fun _ ↦ rfl⟩

private noncomputable def plusCoords {p : ℕ} [NeZero p] (hp : Odd p)
    (u : WeylHeisenbergPlus p 1 hp (by omega)) : ZMod p × ZMod p × ZMod p :=
  let hu := exists_mkPlus u
  (Classical.choose hu, Classical.choose (Classical.choose_spec hu) 0,
   Classical.choose (Classical.choose_spec (Classical.choose_spec hu)) 0)

private theorem mkPlus_plusCoords {p : ℕ} [NeZero p] (hp : Odd p)
    (u : WeylHeisenbergPlus p 1 hp (by omega)) :
    mkPlus hp (by omega) (plusCoords hp u).1 (fun _ ↦ (plusCoords hp u).2.1)
      (fun _ ↦ (plusCoords hp u).2.2) = u := by
  have hu : u = mkPlus hp (by omega) (Classical.choose (exists_mkPlus u))
      (Classical.choose (Classical.choose_spec (exists_mkPlus u)))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_mkPlus u)))) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_mkPlus u)))
  conv_rhs => rw [hu]
  rw [mkPlus_eq_iff]
  exact ⟨rfl, funext fun i ↦ by fin_cases i; rfl, funext fun i ↦ by fin_cases i; rfl⟩

private theorem plusCoords_mkPlus {p : ℕ} [NeZero p] (hp : Odd p) (c d b : ZMod p) :
    plusCoords hp (mkPlus hp (by omega) c (fun _ ↦ d) (fun _ ↦ b)) = (c, d, b) := by
  have h := mkPlus_plusCoords hp (mkPlus hp (by omega) c (fun _ ↦ d) (fun _ ↦ b))
  rw [mkPlus_eq_iff] at h
  exact Prod.ext h.1 (Prod.ext (congr_fun h.2.1 0) (congr_fun h.2.2 0))

private theorem tensorPlus_eq_mul_coords {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (u v w : Fin n → WeylHeisenbergPlus p 1 hp (by omega))
    (heq : tensorPlusOfFactors hp hn w =
      tensorPlusOfFactors hp hn u * tensorPlusOfFactors hp hn v) :
    (∑ i : Fin n, (plusCoords hp (w i)).1 =
      ∑ i : Fin n, ((plusCoords hp (u i)).1 + (plusCoords hp (v i)).1 -
        (plusCoords hp (v i)).2.1 * (plusCoords hp (u i)).2.2)) ∧
    (∀ i, (plusCoords hp (w i)).2.1 = (plusCoords hp (u i)).2.1 + (plusCoords hp (v i)).2.1) ∧
    (∀ i, (plusCoords hp (w i)).2.2 = (plusCoords hp (u i)).2.2 + (plusCoords hp (v i)).2.2) := by
  have hrep : ∀ z : Fin n → WeylHeisenbergPlus p 1 hp (by omega),
      z = fun i ↦ mkPlus hp (by omega) (plusCoords hp (z i)).1
        (fun _ ↦ (plusCoords hp (z i)).2.1) (fun _ ↦ (plusCoords hp (z i)).2.2) :=
    fun z ↦ funext fun i ↦ (mkPlus_plusCoords hp (z i)).symm
  rw [hrep u, hrep v, hrep w, tensorPlusOfFactors_mkPlus, tensorPlusOfFactors_mkPlus,
    tensorPlusOfFactors_mkPlus, mkPlus_mul, mkPlus_eq_iff] at heq
  refine ⟨?_, fun i ↦ congr_fun heq.2.1 i, fun i ↦ congr_fun heq.2.2 i⟩
  rw [heq.1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Erratum 2(b-i)**: At `p = 3, m = 2, n = 2`, the repaired single-factor map `φ₁ ⊗ φ₁`
fails multiplicativity on the commuting `3`-torsion pair `A₂ = M₁² ⊗ M₁` and `B₂ = M₁ ⊗ M₁⁻¹`. -/
theorem phi1_tensor_not_mul_on_commuting :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A2 : Fin 2 → ZMod 3 → ZMod (3 ^ 2) :=
      fun i q ↦ if i = 0 then (2 : ℕ) • witnessM1Phase q else witnessM1Phase q
    let B2 : Fin 2 → ZMod 3 → ZMod (3 ^ 2) :=
      fun i q ↦ if i = 0 then witnessM1Phase q else -witnessM1Phase q
    have hA2 : ∀ i, ∑ q : ZMod 3, A2 i q = 0 := fun i ↦ by fin_cases i <;> decide
    have hB2 : ∀ i, ∑ q : ZMod 3, B2 i q = 0 := fun i ↦ by fin_cases i <;> decide
    let M : WeylHeisenbergMod 3 2 2 h3 := mkMod h3 A2 hA2 0
    let N : WeylHeisenbergMod 3 2 2 h3 := mkMod h3 B2 hB2 0
    M ^ 3 = 1 ∧ N ^ 3 = 1 ∧ Commute M N ∧
      (∑ i : Fin 2, (@phi1Coords 3 2 h3p (A2 i) 0).1) +
        (∑ i : Fin 2, (@phi1Coords 3 2 h3p (B2 i) 0).1) ≠
        ∑ i : Fin 2, (@phi1Coords 3 2 h3p (fun q ↦ A2 i q + B2 i q) 0).1 := by
  intro h3 h3p A2 B2 hA2 hB2 M N
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_prime_eq_one_of_shift_zero_iff]; intro q; rw [Fin.sum_univ_two]
    generalize q 0 = r0; generalize q 1 = r1; revert r0 r1; decide
  · rw [pow_prime_eq_one_of_shift_zero_iff]; intro q; rw [Fin.sum_univ_two]
    generalize q 0 = r0; generalize q 1 = r1; revert r0 r1; decide
  · rw [commute_mkMod_iff]; intro q; simp only [Pi.zero_apply, sub_zero, add_comm]
  · simp only [phi1Coords_zero_shift, Fin.sum_univ_two, Fin.isValue, topDigit_def]
    decide

private theorem witnessM1_pow_helpers {n : ℕ} :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let M1 : WeylHeisenbergMod 3 2 1 h3 :=
      mkMod (n := 1) h3 (fun _ ↦ witnessM1Phase) (fun _ ↦ sum_witnessM1Phase) 0
    M1 ^ 3 = centralJ (p := 3) (m := 2) (n := 1) h3 (by omega) (by omega) ∧
    M1 ^ 9 = 1 ∧
    (∀ a b : Fin n → ℕ, Commute (tensorOfFactors h3 (fun i ↦ M1 ^ a i))
      (tensorOfFactors h3 (fun i ↦ M1 ^ b i))) ∧
    (∀ a : Fin n → ℕ, 3 ∣ ∑ i, a i →
      (tensorOfFactors h3 (fun i ↦ M1 ^ a i)) ^ 3 = 1) := by
  intro h3 M1
  have hM1_cube : M1 ^ 3 = centralJ (p := 3) (m := 2) (n := 1) h3 (by omega) (by omega) := by
    rw [mkMod_pow, centralJ_def, mkMod_eq_iff]
    refine ⟨by funext i; fin_cases i; simp, fun q ↦ ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
      mul_zero, sub_zero, affineFactorPhase_apply, zero_mul, add_zero, embedPhase_def]
    generalize q 0 = r; revert r; decide
  have hM1_9 : M1 ^ 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hM1_cube, centralJ_pow_prime]
  refine ⟨hM1_cube, hM1_9, fun a b ↦ ?_, fun a hdvd ↦ ?_⟩
  · rw [Commute, SemiconjBy, ← tensorOfFactors_mul, ← tensorOfFactors_mul]
    congr 1; funext i; rw [← pow_add, ← pow_add, add_comm]
  · rw [pow_three, ← tensorOfFactors_mul, ← tensorOfFactors_mul]
    have hpowJ : ∀ k : ℕ, M1 ^ k * (M1 ^ k * M1 ^ k) = mkMod (n := 1) h3
        (fun _ _ ↦ embedPhase (p := 3) (m := 2) (k : ZMod 3))
        (fun _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card 3]
          exact p_nsmul_embedPhase (p := 3) (m := 2) (by omega) (k : ZMod 3))
        (fun _ ↦ 0) := fun k ↦ by
      rw [← pow_three, ← pow_mul, mul_comm, pow_mul, hM1_cube, centralJ_def, mkMod_pow,
        mkMod_eq_iff]
      refine ⟨by funext i; simp, fun q ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
        mul_zero, sub_zero, Finset.sum_const, Finset.card_range, affineFactorPhase_apply,
        zero_mul, add_zero, Fin.isValue, nsmul_embedPhase (by omega : 1 ≤ 2)]
      simp
    have hfun : (fun i : Fin n ↦ M1 ^ a i * (M1 ^ a i * M1 ^ a i)) = fun i ↦ mkMod (n := 1) h3
        (fun _ _ ↦ embedPhase (p := 3) (m := 2) (a i : ZMod 3))
        (fun _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card 3]
          exact p_nsmul_embedPhase (p := 3) (m := 2) (by omega) (a i : ZMod 3))
        (fun _ ↦ 0) := funext fun i ↦ hpowJ (a i)
    rw [hfun, tensorOfFactors_mkMod, ← mkMod_one h3, mkMod_eq_iff]
    refine ⟨rfl, fun _ ↦ ?_⟩
    rw [← embedPhase_sum (by omega : 1 ≤ 2), ← Nat.cast_sum,
      (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd, embedPhase_zero]; simp

/-- **Erratum 2(b-ii)**: At `p = 3, m = 2, n = 2`, no single-factor map `f : E₁(9) → E₁⁺`
with `f(1) = 1`, `f(J) = J`, and `f(M₁²) = f(M₁)²` can induce a tensor-factorwise map
`f ⊗ f : E₂(9)_(3) → E₂⁺` preserving commuting `3`-torsion pairs. -/
theorem no_power_preserving_factorwise_retraction_two_three_two :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let M1 : WeylHeisenbergMod 3 2 1 h3 :=
      mkMod (n := 1) h3 (fun _ ↦ witnessM1Phase) (fun _ ↦ sum_witnessM1Phase) 0
    ∀ (f : WeylHeisenbergMod 3 2 1 h3 → WeylHeisenbergPlus 3 1 h3 (by omega)),
      f (centralJ (p := 3) (m := 2) (n := 1) h3 (by omega) (by omega)) =
        centralJPlus h3 (by omega) →
      f 1 = 1 →
      f (M1 ^ 2) = f M1 ^ 2 →
      ¬ (∀ (g h : Fin 2 → WeylHeisenbergMod 3 2 1 h3),
          (tensorOfFactors h3 g) ^ 3 = 1 →
          (tensorOfFactors h3 h) ^ 3 = 1 →
          Commute (tensorOfFactors h3 g) (tensorOfFactors h3 h) →
          tensorPlusOfFactors h3 (by omega) (fun i ↦ f (g i * h i)) =
            tensorPlusOfFactors h3 (by omega) (fun i ↦ f (g i)) *
            tensorPlusOfFactors h3 (by omega) (fun i ↦ f (h i))) := by
  intro h3 M1 f hfJ hf1 hsq hmult
  obtain ⟨hM1_cube, hM1_9, hpow_comm, hpow_tor⟩ := witnessM1_pow_helpers (n := 2)
  let pc : ℕ → ZMod 3 × ZMod 3 × ZMod 3 := fun k ↦ plusCoords h3 (f (M1 ^ k))
  have hpc0 : pc 0 = (0, 0, 0) := by
    change plusCoords h3 (f (M1 ^ 0)) = (0, 0, 0)
    rw [pow_zero, hf1, ← mkPlus_one h3 (by omega : 1 ≤ 1)]
    exact plusCoords_mkPlus h3 0 0 0
  have hpc3 : pc 3 = (1, 0, 0) := by
    change plusCoords h3 (f (M1 ^ 3)) = (1, 0, 0)
    rw [hM1_cube, hfJ, centralJPlus_def]; exact plusCoords_mkPlus h3 1 0 0
  have hpc2 : pc 2 = (2 * (pc 1).1 - (pc 1).2.1 * (pc 1).2.2, 2 * (pc 1).2.1, 2 * (pc 1).2.2) := by
    change plusCoords h3 (f (M1 ^ 2)) = _
    rw [hsq]
    have h1 := mkPlus_plusCoords h3 (f M1)
    conv_lhs => rw [← h1, sq, mkPlus_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [show (fun _ : Fin 1 ↦ (plusCoords h3 (f M1)).2.1) + _ =
        fun _ ↦ 2 * (plusCoords h3 (f M1)).2.1 by funext; simp [two_mul],
      show (fun _ : Fin 1 ↦ (plusCoords h3 (f M1)).2.2) + _ =
        fun _ ↦ 2 * (plusCoords h3 (f M1)).2.2 by funext; simp [two_mul],
      plusCoords_mkPlus]; simp only [pc, pow_one]; ring_nf
  have heq1 := hmult (fun i ↦ M1 ^ (![1, 8] i)) (fun i ↦ M1 ^ (![8, 1] i))
    (hpow_tor _ ⟨3, by decide⟩) (hpow_tor _ ⟨3, by decide⟩) (hpow_comm _ _)
  have heq2 := hmult (fun i ↦ M1 ^ (![2, 1] i)) (fun i ↦ M1 ^ (![1, 8] i))
    (hpow_tor _ ⟨1, by decide⟩) (hpow_tor _ ⟨3, by decide⟩) (hpow_comm _ _)
  have hprod1 : ∀ i : Fin 2, M1 ^ (![1, 8] i) * M1 ^ (![8, 1] i) = M1 ^ 0 := fun i ↦ by
    fin_cases i
    · rw [← pow_add]; exact hM1_9
    · rw [← pow_add]; exact hM1_9
  have hprod2 : ∀ i : Fin 2, M1 ^ (![2, 1] i) * M1 ^ (![1, 8] i) = M1 ^ (![3, 0] i) := fun i ↦ by
    fin_cases i
    · rw [← pow_add]; rfl
    · rw [← pow_add]; exact hM1_9
  simp_rw [hprod1] at heq1; simp_rw [hprod2] at heq2
  obtain ⟨hc1, hd1, hb1⟩ := tensorPlus_eq_mul_coords h3 (by omega) _ _ _ heq1
  obtain ⟨hc2, _, _⟩ := tensorPlus_eq_mul_coords h3 (by omega) _ _ _ heq2
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc1 hc2
  have hd8 : (pc 8).2.1 = -(pc 1).2.1 := by
    have h := hd1 0; simp only [Matrix.cons_val_zero] at h
    change (pc 0).2.1 = (pc 1).2.1 + (pc 8).2.1 at h; rw [hpc0] at h; linear_combination -h
  have hb8 : (pc 8).2.2 = -(pc 1).2.2 := by
    have h := hb1 0; simp only [Matrix.cons_val_zero] at h
    change (pc 0).2.2 = (pc 1).2.2 + (pc 8).2.2 at h; rw [hpc0] at h; linear_combination -h
  change (pc 0).1 + (pc 0).1 = ((pc 1).1 + (pc 8).1 - (pc 8).2.1 * (pc 1).2.2) +
    ((pc 8).1 + (pc 1).1 - (pc 1).2.1 * (pc 8).2.2) at hc1
  change (pc 3).1 + (pc 0).1 = ((pc 2).1 + (pc 1).1 - (pc 1).2.1 * (pc 2).2.2) +
    ((pc 1).1 + (pc 8).1 - (pc 8).2.1 * (pc 1).2.2) at hc2
  rw [hpc0, hd8, hb8] at hc1
  rw [hpc0, hpc3, hpc2, hd8] at hc2
  have hchar : (3 : ZMod 3) = 0 := rfl
  exact (by decide : (1 : ZMod 3) ≠ 0) <| by
    have hsum : (1 : ZMod 3) = 6 * (pc 1).1 + 3 * (pc 8).1 := by linear_combination hc2 + hc1
    rw [hsum, show (6 : ZMod 3) = 2 * 3 by ring, hchar]; ring

/-- **Erratum 2(b-iii) (Unconditional Impossibility at `n = 3, p = 3, m = 2`)**:
No single-factor map `f : E₁(9) → E₁⁺` whatsoever sending `1 ↦ 1` and `J ↦ J` can induce a
tensor-factorwise map `f ⊗ f ⊗ f : E₃(9)_(3) → E₃⁺` preserving commuting `3`-torsion pairs. -/
theorem no_factorwise_retraction_three_three_two :
    let h3 : Odd 3 := ⟨1, rfl⟩
    ∀ (f : WeylHeisenbergMod 3 2 1 h3 → WeylHeisenbergPlus 3 1 h3 (by omega)),
      f (centralJ (p := 3) (m := 2) (n := 1) h3 (by omega) (by omega)) =
        centralJPlus h3 (by omega) →
      f 1 = 1 →
      ¬ (∀ (g h : Fin 3 → WeylHeisenbergMod 3 2 1 h3),
          (tensorOfFactors h3 g) ^ 3 = 1 →
          (tensorOfFactors h3 h) ^ 3 = 1 →
          Commute (tensorOfFactors h3 g) (tensorOfFactors h3 h) →
          tensorPlusOfFactors h3 (by omega) (fun i ↦ f (g i * h i)) =
            tensorPlusOfFactors h3 (by omega) (fun i ↦ f (g i)) *
            tensorPlusOfFactors h3 (by omega) (fun i ↦ f (h i))) := by
  intro h3 f hfJ hf1 hmult
  let M1 : WeylHeisenbergMod 3 2 1 h3 :=
    mkMod (n := 1) h3 (fun _ ↦ witnessM1Phase) (fun _ ↦ sum_witnessM1Phase) 0
  obtain ⟨hM1_cube, hM1_9, hpow_comm, hpow_tor⟩ := witnessM1_pow_helpers (n := 3)
  let pc : ℕ → ZMod 3 × ZMod 3 × ZMod 3 := fun k ↦ plusCoords h3 (f (M1 ^ k))
  have hpc0 : pc 0 = (0, 0, 0) := by
    change plusCoords h3 (f (M1 ^ 0)) = (0, 0, 0)
    rw [pow_zero, hf1, ← mkPlus_one h3 (by omega : 1 ≤ 1)]; exact plusCoords_mkPlus h3 0 0 0
  have hpc3 : pc 3 = (1, 0, 0) := by
    change plusCoords h3 (f (M1 ^ 3)) = (1, 0, 0)
    rw [hM1_cube, hfJ, centralJPlus_def]; exact plusCoords_mkPlus h3 1 0 0
  let g1 : Fin 3 → ℕ := ![1, 8, 0]; let h1 : Fin 3 → ℕ := ![8, 1, 0]
  let g2 : Fin 3 → ℕ := ![1, 1, 1]; let g3 : Fin 3 → ℕ := ![2, 1, 0]
  have heq1 := hmult (fun i ↦ M1 ^ g1 i) (fun i ↦ M1 ^ h1 i)
    (hpow_tor g1 ⟨3, by decide⟩) (hpow_tor h1 ⟨3, by decide⟩) (hpow_comm g1 h1)
  have heq2 := hmult (fun i ↦ M1 ^ g2 i) (fun i ↦ M1 ^ g1 i)
    (hpow_tor g2 ⟨1, by decide⟩) (hpow_tor g1 ⟨3, by decide⟩) (hpow_comm g2 g1)
  have heq3 := hmult (fun i ↦ M1 ^ g3 i) (fun i ↦ M1 ^ g1 i)
    (hpow_tor g3 ⟨1, by decide⟩) (hpow_tor g1 ⟨3, by decide⟩) (hpow_comm g3 g1)
  have hp1 : ∀ i : Fin 3, M1 ^ g1 i * M1 ^ h1 i = M1 ^ 0 := fun i ↦ by
    fin_cases i <;> rw [← pow_add] <;> first | rfl | exact hM1_9
  have hp2 : ∀ i : Fin 3, M1 ^ g2 i * M1 ^ g1 i = M1 ^ (![2, 0, 1] i) := fun i ↦ by
    fin_cases i <;> rw [← pow_add] <;> first | rfl | exact hM1_9
  have hp3 : ∀ i : Fin 3, M1 ^ g3 i * M1 ^ g1 i = M1 ^ (![3, 0, 0] i) := fun i ↦ by
    fin_cases i <;> rw [← pow_add] <;> first | rfl | exact hM1_9
  simp_rw [hp1] at heq1; simp_rw [hp2] at heq2; simp_rw [hp3] at heq3
  obtain ⟨hc1, hd1, hb1⟩ := tensorPlus_eq_mul_coords h3 (by omega) _ _ _ heq1
  obtain ⟨hc2, hd2, hb2⟩ := tensorPlus_eq_mul_coords h3 (by omega) _ _ _ heq2
  obtain ⟨hc3, _, _⟩ := tensorPlus_eq_mul_coords h3 (by omega) _ _ _ heq3
  simp only [Fin.sum_univ_three, Fin.isValue, g1, h1, g2, g3] at hc1 hc2 hc3
  have hd8 : (pc 8).2.1 = -(pc 1).2.1 := by
    have h := hd1 0; change (pc 0).2.1 = (pc 1).2.1 + (pc 8).2.1 at h
    rw [hpc0] at h; linear_combination -h
  have hb8 : (pc 8).2.2 = -(pc 1).2.2 := by
    have h := hb1 0; change (pc 0).2.2 = (pc 1).2.2 + (pc 8).2.2 at h
    rw [hpc0] at h; linear_combination -h
  have hd2' : (pc 2).2.1 = 2 * (pc 1).2.1 := by
    have h := hd2 0; change (pc 2).2.1 = (pc 1).2.1 + (pc 1).2.1 at h; linear_combination h
  have hb2' : (pc 2).2.2 = 2 * (pc 1).2.2 := by
    have h := hb2 0; change (pc 2).2.2 = (pc 1).2.2 + (pc 1).2.2 at h; linear_combination h
  change (pc 0).1 + (pc 0).1 + (pc 0).1 =
    ((pc 1).1 + (pc 8).1 - (pc 8).2.1 * (pc 1).2.2) +
    ((pc 8).1 + (pc 1).1 - (pc 1).2.1 * (pc 8).2.2) +
    ((pc 0).1 + (pc 0).1 - (pc 0).2.1 * (pc 0).2.2) at hc1
  change (pc 2).1 + (pc 0).1 + (pc 1).1 =
    ((pc 1).1 + (pc 1).1 - (pc 1).2.1 * (pc 1).2.2) +
    ((pc 1).1 + (pc 8).1 - (pc 8).2.1 * (pc 1).2.2) +
    ((pc 1).1 + (pc 0).1 - (pc 0).2.1 * (pc 1).2.2) at hc2
  change (pc 3).1 + (pc 0).1 + (pc 0).1 =
    ((pc 2).1 + (pc 1).1 - (pc 1).2.1 * (pc 2).2.2) +
    ((pc 1).1 + (pc 8).1 - (pc 8).2.1 * (pc 1).2.2) +
    ((pc 0).1 + (pc 0).1 - (pc 0).2.1 * (pc 0).2.2) at hc3
  rw [hpc0, hd8, hb8] at hc1
  rw [hpc0, hd8] at hc2
  rw [hpc0, hpc3, hd8, hb2'] at hc3
  have hchar : (3 : ZMod 3) = 0 := rfl
  exact (by decide : (1 : ZMod 3) ≠ 0) <| by
    have hfinal : (1 : ZMod 3) = 3 * (pc 1).1 - 3 * ((pc 1).2.1 * (pc 1).2.2) := by
      linear_combination hc3 + hc2 - hc1
    rw [hfinal, hchar]; ring

end WeylHeisenberg
