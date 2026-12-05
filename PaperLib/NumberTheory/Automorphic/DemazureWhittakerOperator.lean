module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Rat.Defs
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Demazure Divided-Difference, Isobaric, and Whittaker Iwahori-Hecke Operators

Division-free polynomial theory of Demazure divided-difference operators $\partial_i$, isobaric
Demazure operators $\pi_i$, and Demazure-Whittaker (Demazure-Lusztig) Iwahori-Hecke operators
$\mathcal{T}_i^{(v)}$ on `MvPolynomial (Fin n) R` over any commutative ring `R`, together with
Casselman-Shalika deformed bialternant and Schur polynomial identities:
* Simple reflections `simpleSwap`, `swapPoly`, and root-difference regularity
  `mul_X_sub_X_eq_zero_iff` and `mul_X_sub_X_inj` over arbitrary `CommRing R`.
* Division-free operators `monomialDivDiff`, `demazureDivDiff`, and `isobaricDemazure` with
  kernel, twisted Leibniz, nilpotency, idempotence, and Coxeter braid theorems.
* Demazure-Whittaker operators `demazureWhittaker` satisfying the Iwahori-Hecke quadratic
  relation `demazureWhittaker_sq`, distant commutation, and Yang-Baxter braid relation
  `demazureWhittaker_braid`.
* Deformed Gindikin-Karpelevich / Casselman-Shalika polynomials `gindikinPoly` and
  `casselmanShalikaPoly`, deformed bialternant theorem `casselmanShalikaPoly_mul_vandermondePoly`,
  rank-$2$ telescoping Jacquet expansion, rank-$3$ $\mathrm{GL}_3$ Demazure character theorem,
  and $v \ne 0$ non-idempotence / non-symmetry sharpness witnesses.
-/

@[expose] public section

open MvPolynomial Finset

namespace Automorphic.DemazureWhittaker

variable {R : Type*} [CommRing R]

/-! ### Adjacent Indices, Simple Reflections, and Root-Difference Regularity -/
/-- Left index `i` in `Fin n` associated to a simple root position `i : Fin (n - 1)`. -/
def leftIdx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩

/-- Right index `i + 1` in `Fin n` associated to a simple root position `i : Fin (n - 1)`. -/
def rightIdx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩

/-- Underlying natural number of `leftIdx i`. -/
@[scoped simp] theorem val_leftIdx {n : ℕ} (i : Fin (n - 1)) : (leftIdx i : ℕ) = i.1 := rfl

/-- Underlying natural number of `rightIdx i`. -/
@[scoped simp] theorem val_rightIdx {n : ℕ} (i : Fin (n - 1)) : (rightIdx i : ℕ) = i.1 + 1 := rfl

private theorem fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : (a : ℕ) ≠ (b : ℕ)) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

/-- Adjacent indices `leftIdx i` and `rightIdx i` are distinct. -/
theorem leftIdx_ne_rightIdx {n : ℕ} (i : Fin (n - 1)) : leftIdx i ≠ rightIdx i :=
  fin_ne_of_val_ne (by simp)

private theorem distant_idx_ne {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ (j : ℕ)) :
    leftIdx j ≠ leftIdx i ∧ leftIdx j ≠ rightIdx i ∧
      rightIdx j ≠ leftIdx i ∧ rightIdx j ≠ rightIdx i :=
  ⟨fin_ne_of_val_ne (by rw [val_leftIdx, val_leftIdx]
                        omega),
   fin_ne_of_val_ne (by rw [val_leftIdx, val_rightIdx]
                        omega),
   fin_ne_of_val_ne (by rw [val_rightIdx, val_leftIdx]
                        omega),
   fin_ne_of_val_ne (by rw [val_rightIdx, val_rightIdx]
                        omega)⟩

/-- Simple adjacent transposition $s_i = (i, i + 1)$ in `Equiv.Perm (Fin n)`. -/
def simpleSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (leftIdx i) (rightIdx i)

/-- On `Fin (m + 1)`, `simpleSwap i` is `Equiv.swap i.castSucc i.succ`. -/
theorem simpleSwap_succ {m : ℕ} (i : Fin m) :
    simpleSwap (n := m + 1) i = Equiv.swap i.castSucc i.succ := rfl

/-- `simpleSwap i` sends `leftIdx i` to `rightIdx i`. -/
@[scoped simp] theorem simpleSwap_leftIdx {n : ℕ} (i : Fin (n - 1)) :
    simpleSwap i (leftIdx i) = rightIdx i := Equiv.swap_apply_left (leftIdx i) (rightIdx i)

/-- `simpleSwap i` sends `rightIdx i` to `leftIdx i`. -/
@[scoped simp] theorem simpleSwap_rightIdx {n : ℕ} (i : Fin (n - 1)) :
    simpleSwap i (rightIdx i) = leftIdx i := Equiv.swap_apply_right (leftIdx i) (rightIdx i)

/-- `simpleSwap i` fixes every index distinct from `leftIdx i` and `rightIdx i`. -/
theorem simpleSwap_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (h₁ : k ≠ leftIdx i) (h₂ : k ≠ rightIdx i) : simpleSwap i k = k :=
  Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- `simpleSwap i` is an involution on `Fin n`. -/
@[scoped simp] theorem simpleSwap_involutive_apply {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    simpleSwap i (simpleSwap i k) = k := Equiv.swap_apply_self (leftIdx i) (rightIdx i) k

/-- Every simple transposition has sign `-1`. -/
@[scoped simp] theorem sign_simpleSwap {n : ℕ} (i : Fin (n - 1)) :
    Equiv.Perm.sign (simpleSwap i) = -1 := Equiv.Perm.sign_swap (leftIdx_ne_rightIdx i)

/-- Distant simple reflections commute in `Equiv.Perm (Fin n)` when `i + 2 ≤ j`. -/
theorem simpleSwap_comm {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ (j : ℕ)) :
    simpleSwap i * simpleSwap j = simpleSwap j * simpleSwap i := by
  obtain ⟨hca, hcb, hda, hdb⟩ := distant_idx_ne hij
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleSwap]
  rcases eq_or_ne k (leftIdx i) with rfl | hki
  · rw [Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm]
  rcases eq_or_ne k (rightIdx i) with rfl | hkr
  · rw [Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm]
  rcases eq_or_ne k (leftIdx j) with rfl | hkj
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hda hdb,
      Equiv.swap_apply_of_ne_of_ne hki hkr, Equiv.swap_apply_left]
  rcases eq_or_ne k (rightIdx j) with rfl | hkjr
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb,
      Equiv.swap_apply_of_ne_of_ne hki hkr, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hkj hkjr, Equiv.swap_apply_of_ne_of_ne hki hkr,
    Equiv.swap_apply_of_ne_of_ne hkj hkjr]

/-- Adjacent simple reflections satisfy $s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$. -/
theorem simpleSwap_braid {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = (i : ℕ) + 1) :
    simpleSwap i * simpleSwap j * simpleSwap i = simpleSwap j * simpleSwap i * simpleSwap j := by
  have hbc : rightIdx i = leftIdx j := Fin.ext (by simp [hij])
  have hab : leftIdx i ≠ leftIdx j := fin_ne_of_val_ne (by simp [hij])
  have hac : leftIdx i ≠ rightIdx j := fin_ne_of_val_ne (by
    rw [val_leftIdx, val_rightIdx, hij]
    omega)
  have hbc' : leftIdx j ≠ rightIdx j := leftIdx_ne_rightIdx j
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleSwap, hbc]
  rcases eq_or_ne k (leftIdx i) with rfl | hka
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc'.symm,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, Equiv.swap_apply_left]
  rcases eq_or_ne k (leftIdx j) with rfl | hkb
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc'.symm,
      Equiv.swap_apply_right]
  rcases eq_or_ne k (rightIdx j) with rfl | hkc
  · conv_lhs =>
      rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc'.symm, Equiv.swap_apply_right,
        Equiv.swap_apply_right]
    conv_rhs =>
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
  rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hkb hkc,
    Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hkb hkc]

/-- `R`-algebra automorphism on `MvPolynomial (Fin n) R` induced by `simpleSwap i`. -/
noncomputable def swapPoly {n : ℕ} (i : Fin (n - 1)) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.renameEquiv R (simpleSwap i)

/-- Action of `swapPoly i` via `MvPolynomial.rename`. -/
theorem swapPoly_apply {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    swapPoly i f = MvPolynomial.rename (simpleSwap i) f := rfl

/-- `swapPoly i` is involutive on `MvPolynomial (Fin n) R`. -/
@[scoped simp] theorem swapPoly_swapPoly {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    swapPoly i (swapPoly i f) = f := by
  rw [swapPoly_apply, swapPoly_apply, MvPolynomial.rename_rename]
  have hcomp : (simpleSwap i ∘ simpleSwap i) = id := funext (simpleSwap_involutive_apply i)
  rw [hcomp, MvPolynomial.rename_id_apply]

/-- `swapPoly i` maps $X_i$ to $X_{i+1}$. -/
@[scoped simp] theorem swapPoly_X_leftIdx {n : ℕ} (i : Fin (n - 1)) :
    swapPoly (R := R) i (X (leftIdx i)) = X (rightIdx i) := by
  rw [swapPoly_apply, MvPolynomial.rename_X, simpleSwap_leftIdx]

/-- `swapPoly i` maps $X_{i+1}$ to $X_i$. -/
@[scoped simp] theorem swapPoly_X_rightIdx {n : ℕ} (i : Fin (n - 1)) :
    swapPoly (R := R) i (X (rightIdx i)) = X (leftIdx i) := by
  rw [swapPoly_apply, MvPolynomial.rename_X, simpleSwap_rightIdx]

/-- `swapPoly i` fixes $X_k$ whenever $k \notin \{i, i + 1\}$. -/
theorem swapPoly_X_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (h₁ : k ≠ leftIdx i) (h₂ : k ≠ rightIdx i) : swapPoly (R := R) i (X k) = X k := by
  rw [swapPoly_apply, MvPolynomial.rename_X, simpleSwap_of_ne i h₁ h₂]

/-- Distant polynomial swap automorphisms commute when `i + 2 ≤ j`. -/
theorem swapPoly_comm {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ (j : ℕ))
    (f : MvPolynomial (Fin n) R) :
    swapPoly i (swapPoly j f) = swapPoly j (swapPoly i f) := by
  simp only [swapPoly_apply, MvPolynomial.rename_rename, ← Equiv.Perm.coe_mul]
  rw [simpleSwap_comm hij]

/-- Adjacent polynomial swap automorphisms satisfy the braid relation $s_i s_{i+1} s_i = s_{i+1} s_i
s_{i+1}$. -/
theorem swapPoly_braid {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = (i : ℕ) + 1)
    (f : MvPolynomial (Fin n) R) :
    swapPoly i (swapPoly j (swapPoly i f)) = swapPoly j (swapPoly i (swapPoly j f)) := by
  have hb : (simpleSwap i ∘ simpleSwap j ∘ simpleSwap i : Fin n → Fin n) =
      simpleSwap j ∘ simpleSwap i ∘ simpleSwap j := by
    simpa only [Equiv.Perm.coe_mul, Function.comp_assoc] using
      congrArg DFunLike.coe (simpleSwap_braid hij)
  simp only [swapPoly_apply, MvPolynomial.rename_rename]
  rw [hb]

/-- For distinct variables $a \ne b$, the root difference $X_a - X_b$ is a non-zero-divisor in
`MvPolynomial σ R` over any commutative ring `R`. -/
theorem mul_X_sub_X_eq_zero_iff {σ : Type*} {a b : σ} (hab : a ≠ b) (g : MvPolynomial σ R) :
    (X a - X b) * g = 0 ↔ g = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  by_contra hg
  obtain ⟨m, hm, hmax⟩ :=
    g.support.exists_max_image (fun d => d a) (MvPolynomial.support_nonempty.mpr hg)
  have hcm : g.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  let m₁ : σ →₀ ℕ := m + Finsupp.single a 1
  have h0 : ((X a - X b) * g).coeff m₁ = 0 := by
    rw [h]
    rfl
  have hexp : (X a - X b) * g = g * X a - g * X b := by ring
  rw [hexp, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X] at h0
  have hcb : (g * X b).coeff m₁ = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    by_cases hp2 : p.2 = Finsupp.single b 1
    · have hp1 : g.coeff p.1 = 0 := by
        by_contra hp1_ne
        have hle : p.1 a ≤ m a := hmax p.1 (MvPolynomial.mem_support_iff.mpr hp1_ne)
        have heq : (p.1 + p.2) a = m₁ a := congrArg (fun d : σ →₀ ℕ => d a) hp
        have hba : (Finsupp.single b 1 : σ →₀ ℕ) a = 0 := by
          rw [Finsupp.single_apply]
          exact ite_eq_right_iff.mpr fun h' => absurd h'.symm hab
        simp only [hp2, m₁, Finsupp.add_apply, Finsupp.single_eq_same, hba] at heq
        omega
      rw [hp1, zero_mul]
    · have hxb : (X b : MvPolynomial σ R).coeff p.2 = 0 := by
        rw [MvPolynomial.coeff_X]
        exact ite_eq_right_iff.mpr fun h' => absurd h'.symm hp2
      rw [hxb, mul_zero]
  rw [hcb, sub_zero] at h0
  exact hcm h0

/-- Multiplication on the left by $X_a - X_b$ ($a \ne b$) is injective on `MvPolynomial σ R` over
every commutative ring `R`. -/
theorem mul_X_sub_X_inj {σ : Type*} {a b : σ} (hab : a ≠ b) {g₁ g₂ : MvPolynomial σ R} :
    (X a - X b) * g₁ = (X a - X b) * g₂ ↔ g₁ = g₂ := by
  rw [← sub_eq_zero, ← mul_sub, mul_X_sub_X_eq_zero_iff hab, sub_eq_zero]

/-! ### Demazure Divided-Difference Operator $\partial_i$ -/
private theorem mul_geom_divDiff {A : Type*} [CommRing A] (x y : A) (a b : ℕ) :
    (x - y) * ((∑ k ∈ range (a - b), x ^ (a - 1 - k) * y ^ (b + k)) -
      ∑ k ∈ range (b - a), x ^ (a + k) * y ^ (b - 1 - k)) = x ^ a * y ^ b - x ^ b * y ^ a := by
  have hbase : ∀ u v : A, ∀ p q : ℕ, q ≤ p →
      (u - v) * (∑ k ∈ range (p - q), u ^ (p - 1 - k) * v ^ (q + k)) =
        u ^ p * v ^ q - u ^ q * v ^ p := fun u v p q hpq => by
    have hrew : ∑ k ∈ range (p - q), u ^ (p - 1 - k) * v ^ (q + k) =
        u ^ q * v ^ q * ∑ k ∈ range (p - q), v ^ k * u ^ (p - q - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show p - 1 - k = q + (p - q - 1 - k) by
        have := mem_range.mp hk
        omega, pow_add, pow_add]
      ring
    calc (u - v) * ∑ k ∈ range (p - q), u ^ (p - 1 - k) * v ^ (q + k)
        = -(u ^ q * v ^ q * ((∑ k ∈ range (p - q), v ^ k * u ^ (p - q - 1 - k)) * (v - u))) := by
          rw [hrew]
          ring
      _ = -(u ^ q * v ^ q * (v ^ (p - q) - u ^ (p - q))) := by
          rw [(Commute.all v u).geom_sum₂_mul (p - q)]
      _ = u ^ (q + (p - q)) * v ^ q - u ^ q * v ^ (q + (p - q)) := by
          simp only [pow_add]
          ring
      _ = u ^ p * v ^ q - u ^ q * v ^ p := by rw [show q + (p - q) = p by omega]
  rcases le_or_gt b a with hab | hba
  · rw [Nat.sub_eq_zero_of_le hab, range_zero, sum_empty, sub_zero]
    exact hbase x y a b hab
  · rw [Nat.sub_eq_zero_of_le hba.le, range_zero, sum_empty, zero_sub, mul_neg,
      show (∑ k ∈ range (b - a), x ^ (a + k) * y ^ (b - 1 - k)) =
        ∑ k ∈ range (b - a), y ^ (b - 1 - k) * x ^ (a + k) from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    linear_combination hbase y x b a hba.le

/-- Division-free Demazure divided difference of the unit monomial $X^m$ along $(i, i + 1)$. -/
noncomputable def monomialDivDiff {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) R :=
  monomial ((m.update (leftIdx i) 0).update (rightIdx i) 0) (1 : R) *
    ((∑ k ∈ range (m (leftIdx i) - m (rightIdx i)),
        X (leftIdx i) ^ (m (leftIdx i) - 1 - k) * X (rightIdx i) ^ (m (rightIdx i) + k)) -
      ∑ k ∈ range (m (rightIdx i) - m (leftIdx i)),
        X (leftIdx i) ^ (m (leftIdx i) + k) * X (rightIdx i) ^ (m (rightIdx i) - 1 - k))

/-- Explicit positive-gap formula for `monomialDivDiff` when $m_{i+1} \le m_i$. -/
theorem monomialDivDiff_of_le {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ)
    (h : m (rightIdx i) ≤ m (leftIdx i)) :
    monomialDivDiff (R := R) i m =
      monomial ((m.update (leftIdx i) 0).update (rightIdx i) 0) (1 : R) *
        ∑ k ∈ range (m (leftIdx i) - m (rightIdx i)),
          X (leftIdx i) ^ (m (leftIdx i) - 1 - k) * X (rightIdx i) ^ (m (rightIdx i) + k) := by
  unfold monomialDivDiff
  rw [Nat.sub_eq_zero_of_le h, range_zero, sum_empty, sub_zero]

/-- Vanishing of `monomialDivDiff` when $m_i = m_{i+1}$. -/
@[simp] theorem monomialDivDiff_of_eq {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ)
    (h : m (leftIdx i) = m (rightIdx i)) :
    monomialDivDiff (R := R) i m = 0 := by
  rw [monomialDivDiff_of_le i m h.ge, h, Nat.sub_self, range_zero, sum_empty, mul_zero]

/-- Explicit negative-gap formula for `monomialDivDiff` when $m_i \le m_{i+1}$. -/
theorem monomialDivDiff_of_ge {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ)
    (h : m (leftIdx i) ≤ m (rightIdx i)) :
    monomialDivDiff (R := R) i m =
      -(monomial ((m.update (leftIdx i) 0).update (rightIdx i) 0) (1 : R) *
        ∑ k ∈ range (m (rightIdx i) - m (leftIdx i)),
          X (leftIdx i) ^ (m (leftIdx i) + k) *
            X (rightIdx i) ^ (m (rightIdx i) - 1 - k)) := by
  unfold monomialDivDiff
  rw [Nat.sub_eq_zero_of_le h, range_zero, sum_empty, zero_sub, mul_neg]

private theorem sum_support_subset {n : ℕ} (i : Fin (n - 1)) (p : MvPolynomial (Fin n) R)
    {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, p.coeff m • monomialDivDiff (R := R) i m =
      ∑ m ∈ s, p.coeff m • monomialDivDiff (R := R) i m :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

/-- The **Demazure divided-difference operator** $\partial_i : R[X_0, \dots, X_{n-1}] \to R[X_0,
\dots, X_{n-1}]$ defined $R$-linearly on monomials without division over any `CommRing R`. -/
noncomputable def demazureDivDiff {n : ℕ} (i : Fin (n - 1)) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ m ∈ p.support, p.coeff m • monomialDivDiff i m
  map_add' p q := by
    classical
    rw [sum_support_subset i p Finset.subset_union_left,
      sum_support_subset i q Finset.subset_union_right,
      sum_support_subset i (p + q) MvPolynomial.support_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hadd : p + q = p - -q := by abel
    rw [hadd, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, sub_neg_eq_add, add_smul]
  map_smul' r p := by
    classical
    rw [RingHom.id_apply, sum_support_subset i (r • p) MvPolynomial.support_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- Action of `demazureDivDiff` on a single monomial `monomial m c`. -/
@[scoped simp] theorem demazureDivDiff_monomial {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ) (c : R) :
    demazureDivDiff i (monomial m c) = c • monomialDivDiff i m := by
  classical
  change ∑ d ∈ (monomial m c).support, (monomial m c).coeff d • monomialDivDiff i d = _
  rw [sum_support_subset i (monomial m c) MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial]
  simp only [↓reduceIte]

private theorem mul_monomialDivDiff {n : ℕ} (i : Fin (n - 1)) (m : Fin n →₀ ℕ) :
    (X (leftIdx i) - X (rightIdx i)) * monomialDivDiff (R := R) i m =
      monomial m 1 - swapPoly i (monomial m 1) := by
  set a := m (leftIdx i)
  set b := m (rightIdx i)
  set m₀ := (m.update (leftIdx i) 0).update (rightIdx i) 0
  have hne : leftIdx i ≠ rightIdx i := leftIdx_ne_rightIdx i
  have hs0 : ∀ {j k : Fin n} (v : ℕ), k ≠ j → (Finsupp.single j v : Fin n →₀ ℕ) k = 0 := by
    intro j k v hkj
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h => absurd h.symm hkj
  have hm_decomp : m = m₀ + Finsupp.single (leftIdx i) a + Finsupp.single (rightIdx i) b := by
    ext k
    simp only [m₀, Finsupp.add_apply, Finsupp.coe_update]
    by_cases hk1 : k = leftIdx i
    · subst hk1
      simp [Function.update_of_ne hne, hs0 b hne, a]
    · by_cases hk2 : k = rightIdx i
      · subst hk2
        simp [hs0 a hne.symm, b]
      · simp [Function.update_of_ne hk2, Function.update_of_ne hk1, hs0 a hk1, hs0 b hk2]
  have hmon : (monomial m 1 : MvPolynomial (Fin n) R) =
      monomial m₀ 1 * X (leftIdx i) ^ a * X (rightIdx i) ^ b := by
    conv_lhs => rw [hm_decomp]
    rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  have hm₀_fix : swapPoly i (monomial m₀ (1 : R)) = monomial m₀ 1 := by
    rw [swapPoly_apply, MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
    refine congrArg (fun d => monomial d (1 : R)) ?_
    ext k
    rw [Finsupp.equivMapDomain_apply]
    have hsymm : (simpleSwap i).symm k = simpleSwap i k := by simp [simpleSwap, Equiv.symm_swap]
    rw [hsymm]
    simp only [m₀, Finsupp.coe_update]
    by_cases hk1 : k = leftIdx i
    · subst hk1
      simp [simpleSwap_leftIdx, Function.update_of_ne hne]
    · by_cases hk2 : k = rightIdx i
      · subst hk2
        simp [simpleSwap_rightIdx, Function.update_of_ne hne]
      · rw [simpleSwap_of_ne i hk1 hk2]
  have hswap_mon : swapPoly i (monomial m (1 : R)) =
      monomial m₀ 1 * X (leftIdx i) ^ b * X (rightIdx i) ^ a := by
    rw [hmon, map_mul, map_mul, hm₀_fix, map_pow, map_pow, swapPoly_X_leftIdx, swapPoly_X_rightIdx]
    ring
  rw [hswap_mon, hmon]
  unfold monomialDivDiff
  linear_combination (monomial m₀ (1 : R)) *
    mul_geom_divDiff (X (leftIdx i) : MvPolynomial (Fin n) R) (X (rightIdx i)) a b

/-- **Characterizing polynomial identity**: $(X_i - X_{i+1})\,\partial_i(f) = f - s_i(f)$. -/
theorem mul_demazureDivDiff {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (rightIdx i)) * demazureDivDiff i f = f - swapPoly i f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hc : monomial m c = c • monomial m (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, demazureDivDiff_monomial, one_smul,
      mul_smul_comm, mul_monomialDivDiff, smul_sub]
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, hp, hq]
    ring

/-- Uniqueness of the divided-difference polynomial from $(X_i - X_{i+1}) g = f - s_i(f)$. -/
theorem eq_demazureDivDiff_of_mul_eq {n : ℕ} (i : Fin (n - 1)) {f g : MvPolynomial (Fin n) R}
    (h : (X (leftIdx i) - X (rightIdx i)) * g = f - swapPoly i f) :
    g = demazureDivDiff i f := by
  rw [← mul_X_sub_X_inj (leftIdx_ne_rightIdx i), h, mul_demazureDivDiff]

/-- **Kernel characterization of $\partial_i$ over any commutative ring**: $\partial_i(f) = 0
\leftrightarrow s_i(f) = f$. -/
theorem demazureDivDiff_eq_zero_iff {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazureDivDiff i f = 0 ↔ swapPoly i f = f := by
  rw [← mul_X_sub_X_eq_zero_iff (leftIdx_ne_rightIdx i), mul_demazureDivDiff, sub_eq_zero, eq_comm]

/-- Constants lie in the kernel of `demazureDivDiff i`. -/
@[scoped simp] theorem demazureDivDiff_C {n : ℕ} (i : Fin (n - 1)) (c : R) :
    demazureDivDiff i (C c) = 0 := by
  rw [demazureDivDiff_eq_zero_iff, swapPoly_apply, MvPolynomial.rename_C]

/-- $\partial_i(1) = 0$. -/
@[scoped simp] theorem demazureDivDiff_one {n : ℕ} (i : Fin (n - 1)) :
    demazureDivDiff (R := R) i 1 = 0 := demazureDivDiff_C i 1

/-- $\partial_i(X_i) = 1$. -/
@[scoped simp] theorem demazureDivDiff_X_leftIdx {n : ℕ} (i : Fin (n - 1)) :
    demazureDivDiff (R := R) i (X (leftIdx i)) = 1 := by
  symm
  refine eq_demazureDivDiff_of_mul_eq i ?_
  rw [swapPoly_X_leftIdx, mul_one]

/-- $\partial_i(X_{i+1}) = -1$. -/
@[scoped simp] theorem demazureDivDiff_X_rightIdx {n : ℕ} (i : Fin (n - 1)) :
    demazureDivDiff (R := R) i (X (rightIdx i)) = -1 := by
  symm
  refine eq_demazureDivDiff_of_mul_eq i ?_
  rw [swapPoly_X_rightIdx]
  ring

/-- $\partial_i(X_k) = 0$ whenever $k \notin \{i, i + 1\}$. -/
theorem demazureDivDiff_X_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (h₁ : k ≠ leftIdx i) (h₂ : k ≠ rightIdx i) : demazureDivDiff (R := R) i (X k) = 0 :=
  (demazureDivDiff_eq_zero_iff i (X k)).mpr (swapPoly_X_of_ne i h₁ h₂)

/-- Image of $\partial_i$ is symmetric under $s_i$. -/
@[scoped simp]
theorem swapPoly_demazureDivDiff {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    swapPoly i (demazureDivDiff i f) = demazureDivDiff i f := by
  refine eq_demazureDivDiff_of_mul_eq i ?_
  have h := congrArg (swapPoly i) (mul_demazureDivDiff i f)
  rw [map_mul, map_sub, map_sub, swapPoly_X_leftIdx, swapPoly_X_rightIdx, swapPoly_swapPoly] at h
  linear_combination -h

/-- Precomposing $\partial_i$ with $s_i$ negates it: $\partial_i(s_i f) = -\partial_i(f)$. -/
@[scoped simp]
theorem demazureDivDiff_swapPoly {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazureDivDiff i (swapPoly i f) = -demazureDivDiff i f := by
  symm
  refine eq_demazureDivDiff_of_mul_eq i ?_
  rw [swapPoly_swapPoly, mul_neg, mul_demazureDivDiff]
  ring

/-- **Nilpotency of $\partial_i$**: $\partial_i(\partial_i(f)) = 0$. -/
@[scoped simp] theorem demazureDivDiff_demazureDivDiff {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) : demazureDivDiff i (demazureDivDiff i f) = 0 :=
  (demazureDivDiff_eq_zero_iff i _).mpr (swapPoly_demazureDivDiff i f)

/-- **Twisted Leibniz rule for $\partial_i$**: $\partial_i(f g) = \partial_i(f)\,g +
s_i(f)\,\partial_i(g)$. -/
theorem demazureDivDiff_mul {n : ℕ} (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) R) :
    demazureDivDiff i (f * g) =
      demazureDivDiff i f * g + swapPoly i f * demazureDivDiff i g := by
  symm
  refine eq_demazureDivDiff_of_mul_eq i ?_
  rw [map_mul]
  linear_combination g * mul_demazureDivDiff i f + swapPoly i f * mul_demazureDivDiff i g

/-- $s_i$-invariant polynomials commute past $\partial_i$: if $s_i(f) = f$, then $\partial_i(f g) =
f\,\partial_i(g)$. -/
theorem demazureDivDiff_mul_of_swapPoly_eq {n : ℕ} (i : Fin (n - 1)) {f : MvPolynomial (Fin n) R}
    (hf : swapPoly i f = f) (g : MvPolynomial (Fin n) R) :
    demazureDivDiff i (f * g) = f * demazureDivDiff i g := by
  rw [demazureDivDiff_mul, (demazureDivDiff_eq_zero_iff i f).mpr hf, zero_mul, zero_add, hf]

/-! ### Isobaric Demazure Operator $\pi_i$ -/

/-- The **isobaric Demazure operator** $\pi_i(f) := \partial_i(X_i f)$ as an $R$-linear operator on
`MvPolynomial (Fin n) R`. -/
noncomputable def isobaricDemazure {n : ℕ} (i : Fin (n - 1)) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  (demazureDivDiff i).comp (LinearMap.mulLeft R (X (leftIdx i)))

/-- Defining evaluation formula $\pi_i(f) = \partial_i(X_i f)$. -/
theorem isobaricDemazure_apply {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i f = demazureDivDiff i (X (leftIdx i) * f) := rfl

/-- Characterizing polynomial equation $(X_i - X_{i+1})\,\pi_i(f) = X_i f - X_{i+1} s_i(f)$. -/
theorem mul_isobaricDemazure {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (rightIdx i)) * isobaricDemazure i f =
      X (leftIdx i) * f - X (rightIdx i) * swapPoly i f := by
  rw [isobaricDemazure_apply, mul_demazureDivDiff, map_mul, swapPoly_X_leftIdx]

/-- Expansion $\pi_i(f) = f + X_{i+1}\,\partial_i(f)$. -/
theorem isobaricDemazure_eq_add_mul_demazureDivDiff {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i f = f + X (rightIdx i) * demazureDivDiff i f := by
  rw [isobaricDemazure_apply, demazureDivDiff_mul, demazureDivDiff_X_leftIdx, swapPoly_X_leftIdx,
    one_mul]

/-- Expansion $\pi_i(f) = s_i(f) + X_i\,\partial_i(f)$. -/
theorem isobaricDemazure_eq_swapPoly_add_mul_demazureDivDiff {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i f = swapPoly i f + X (leftIdx i) * demazureDivDiff i f := by
  rw [isobaricDemazure_apply, mul_comm, demazureDivDiff_mul, demazureDivDiff_X_leftIdx, mul_one,
    add_comm, mul_comm (demazureDivDiff i f)]

/-- $\pi_i(1) = 1$. -/
@[scoped simp] theorem isobaricDemazure_one {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure (R := R) i 1 = 1 := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff, demazureDivDiff_one, mul_zero, add_zero]

/-- $\pi_i(C c) = C c$. -/
@[scoped simp] theorem isobaricDemazure_C {n : ℕ} (i : Fin (n - 1)) (c : R) :
    isobaricDemazure i (C c) = C c := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff, demazureDivDiff_C, mul_zero, add_zero]

/-- $\pi_i(X_i) = X_i + X_{i+1}$. -/
@[scoped simp] theorem isobaricDemazure_X_leftIdx {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure (R := R) i (X (leftIdx i)) = X (leftIdx i) + X (rightIdx i) := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff, demazureDivDiff_X_leftIdx, mul_one]

/-- $\pi_i(X_{i+1}) = 0$. -/
@[scoped simp] theorem isobaricDemazure_X_rightIdx {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure (R := R) i (X (rightIdx i)) = 0 := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff, demazureDivDiff_X_rightIdx]
  ring

/-- Every image $\pi_i(f)$ is $s_i$-invariant. -/
@[scoped simp]
theorem swapPoly_isobaricDemazure {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    swapPoly i (isobaricDemazure i f) = isobaricDemazure i f := by
  rw [isobaricDemazure_apply, swapPoly_demazureDivDiff]

/-- Isobaric Demazure operator fixes $s_i$-invariant polynomials. -/
theorem isobaricDemazure_of_swapPoly_eq {n : ℕ} (i : Fin (n - 1)) {f : MvPolynomial (Fin n) R}
    (hf : swapPoly i f = f) : isobaricDemazure i f = f := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff, (demazureDivDiff_eq_zero_iff i f).mpr hf,
    mul_zero, add_zero]

/-- **Idempotence of the isobaric Demazure operator**: $\pi_i(\pi_i(f)) = \pi_i(f)$. -/
@[scoped simp] theorem isobaricDemazure_isobaricDemazure {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i (isobaricDemazure i f) = isobaricDemazure i f :=
  isobaricDemazure_of_swapPoly_eq i (swapPoly_isobaricDemazure i f)

/-- Symmetrization sum rule $\pi_i(s_i f) + \pi_i(f) = f + s_i(f)$. -/
theorem isobaricDemazure_swapPoly_add {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i (swapPoly i f) + isobaricDemazure i f = f + swapPoly i f := by
  rw [isobaricDemazure_eq_add_mul_demazureDivDiff i (swapPoly i f),
    isobaricDemazure_eq_add_mul_demazureDivDiff i f, demazureDivDiff_swapPoly]
  ring

/-- $s_i$-invariant polynomials factor out of $\pi_i$. -/
theorem isobaricDemazure_mul_of_swapPoly_eq {n : ℕ} (i : Fin (n - 1)) {f : MvPolynomial (Fin n) R}
    (hf : swapPoly i f = f) (g : MvPolynomial (Fin n) R) :
    isobaricDemazure i (f * g) = f * isobaricDemazure i g := by
  rw [isobaricDemazure_apply, ← mul_assoc, mul_comm (X (leftIdx i)) f, mul_assoc,
    demazureDivDiff_mul_of_swapPoly_eq i hf, ← isobaricDemazure_apply]

/-! ### Demazure-Whittaker Operator $\mathcal{T}_i^{(v)}$ and Iwahori-Hecke Relations -/

/-- The **Demazure-Whittaker (Demazure-Lusztig) Iwahori-Hecke operator** $\mathcal{T}_i^{(v)} := (1
- v)\,\pi_i + v\,s_i$ with deformation parameter $v \in R$. -/
noncomputable def demazureWhittaker (v : R) {n : ℕ} (i : Fin (n - 1)) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  (1 - v) • isobaricDemazure i + v • (swapPoly i).toLinearMap

/-- Evaluation formula $\mathcal{T}_i^{(v)}(f) = (1 - v)\,\pi_i(f) + v\,s_i(f)$. -/
theorem demazureWhittaker_apply (v : R) {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i f = (1 - v) • isobaricDemazure i f + v • swapPoly i f := rfl

/-- Divided-difference expansion $\mathcal{T}_i^{(v)}(f) = s_i(f) + (1 - v) X_i \partial_i(f)$. -/
theorem demazureWhittaker_eq_swapPoly_add (v : R) {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i f =
      swapPoly i f + C (1 - v) * X (leftIdx i) * demazureDivDiff i f := by
  rw [demazureWhittaker_apply, isobaricDemazure_eq_swapPoly_add_mul_demazureDivDiff,
    Algebra.smul_def, Algebra.smul_def, algebraMap_eq]
  simp only [map_sub, map_one]
  ring

/-- Characterizing polynomial equation: $(X_i - X_{i+1})\,\mathcal{T}_i^{(v)}(f) = (1 - v) X_i f +
(v X_i - X_{i+1}) s_i(f)$. -/
theorem mul_demazureWhittaker (v : R) {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (rightIdx i)) * demazureWhittaker v i f =
      C (1 - v) * X (leftIdx i) * f + (C v * X (leftIdx i) - X (rightIdx i)) * swapPoly i f := by
  rw [demazureWhittaker_eq_swapPoly_add]
  simp only [map_sub, map_one]
  linear_combination (1 - C v) * X (leftIdx i) * mul_demazureDivDiff i f

/-- At $v = 0$, `demazureWhittaker 0 i` equals `isobaricDemazure i`. -/
@[simp] theorem demazureWhittaker_zero {n : ℕ} (i : Fin (n - 1)) :
    demazureWhittaker (0 : R) i = isobaricDemazure i := by
  ext f
  simp [demazureWhittaker_apply]

/-- At $v = 1$, `demazureWhittaker 1 i` equals `(swapPoly i).toLinearMap`. -/
@[simp] theorem demazureWhittaker_one_param {n : ℕ} (i : Fin (n - 1)) :
    demazureWhittaker (1 : R) i = (swapPoly i).toLinearMap := by
  ext f
  simp [demazureWhittaker_apply]

/-- $\mathcal{T}_i^{(v)}(1) = 1$ for every parameter $v$. -/
@[scoped simp] theorem demazureWhittaker_apply_one (v : R) {n : ℕ} (i : Fin (n - 1)) :
    demazureWhittaker v i 1 = 1 := by
  rw [demazureWhittaker_eq_swapPoly_add, map_one, demazureDivDiff_one, mul_zero, add_zero]

/-- $\mathcal{T}_i^{(v)}$ fixes every $s_i$-invariant polynomial. -/
theorem demazureWhittaker_of_swapPoly_eq (v : R) {n : ℕ} (i : Fin (n - 1))
    {f : MvPolynomial (Fin n) R} (hf : swapPoly i f = f) : demazureWhittaker v i f = f := by
  rw [demazureWhittaker_eq_swapPoly_add, hf, (demazureDivDiff_eq_zero_iff i f).mpr hf, mul_zero,
    add_zero]

/-- $\mathcal{T}_i^{(v)}(\pi_i(f)) = \pi_i(f)$ for all $f$ and $v$. -/
@[scoped simp] theorem demazureWhittaker_isobaricDemazure (v : R) {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i (isobaricDemazure i f) = isobaricDemazure i f :=
  demazureWhittaker_of_swapPoly_eq v i (swapPoly_isobaricDemazure i f)

/-- $\mathcal{T}_i^{(v)}(X_i) = (1 - v) X_i + X_{i+1}$. -/
@[scoped simp] theorem demazureWhittaker_X_leftIdx (v : R) {n : ℕ} (i : Fin (n - 1)) :
    demazureWhittaker v i (X (leftIdx i)) = C (1 - v) * X (leftIdx i) + X (rightIdx i) := by
  rw [demazureWhittaker_eq_swapPoly_add, swapPoly_X_leftIdx, demazureDivDiff_X_leftIdx, mul_one,
    add_comm]

/-- $\mathcal{T}_i^{(v)}(X_{i+1}) = v X_i$. -/
@[scoped simp] theorem demazureWhittaker_X_rightIdx (v : R) {n : ℕ} (i : Fin (n - 1)) :
    demazureWhittaker v i (X (rightIdx i)) = C v * X (leftIdx i) := by
  rw [demazureWhittaker_eq_swapPoly_add, swapPoly_X_rightIdx, demazureDivDiff_X_rightIdx]
  simp only [map_sub, map_one]
  ring

/-- **Iwahori-Hecke quadratic relation**: $\mathcal{T}_i^{(v)}(\mathcal{T}_i^{(v)}(f)) = (1 -
v)\,\mathcal{T}_i^{(v)}(f) + v\,f$. -/
theorem demazureWhittaker_sq (v : R) {n : ℕ} (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i (demazureWhittaker v i f) =
      (1 - v) • demazureWhittaker v i f + v • f := by
  have hsum : isobaricDemazure i (swapPoly i f) =
      f + swapPoly i f - isobaricDemazure i f := by
    linear_combination isobaricDemazure_swapPoly_add i f
  calc demazureWhittaker v i (demazureWhittaker v i f)
      = (1 - v) • demazureWhittaker v i (isobaricDemazure i f) +
          v • demazureWhittaker v i (swapPoly i f) := by
        rw [demazureWhittaker_apply v i f, map_add, map_smul, map_smul]
    _ = (1 - v) • isobaricDemazure i f +
          v • ((1 - v) • (f + swapPoly i f - isobaricDemazure i f) + v • f) := by
        rw [demazureWhittaker_isobaricDemazure, demazureWhittaker_apply v i (swapPoly i f),
          hsum, swapPoly_swapPoly]
    _ = (1 - v) • ((1 - v) • isobaricDemazure i f + v • swapPoly i f) + v • f := by
        simp only [Algebra.smul_def, algebraMap_eq, map_sub, map_one]
        ring
    _ = (1 - v) • demazureWhittaker v i f + v • f := rfl

/-- Factored operator form $(\mathcal{T}_i^{(v)} - \mathrm{id}) \circ (\mathcal{T}_i^{(v)} + v \cdot
\mathrm{id}) = 0$. -/
theorem demazureWhittaker_quadratic_factor (v : R) {n : ℕ} (i : Fin (n - 1)) :
    (demazureWhittaker v i - LinearMap.id) ∘ₗ (demazureWhittaker v i + v • LinearMap.id) =
      (0 : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_smul, demazureWhittaker_sq]
  simp only [Algebra.smul_def, algebraMap_eq, map_sub, map_one]
  ring

private theorem distant_operator_comm {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ (j : ℕ))
    {A B : MvPolynomial (Fin n) R → MvPolynomial (Fin n) R}
    {pi qi pj qj : MvPolynomial (Fin n) R}
    (hsi_pj : swapPoly i pj = pj) (hsi_qj : swapPoly i qj = qj)
    (hsj_pi : swapPoly j pi = pi) (hsj_qi : swapPoly j qi = qi)
    (hA : ∀ g, (X (leftIdx i) - X (rightIdx i)) * A g = pi * g + qi * swapPoly i g)
    (hB : ∀ g, (X (leftIdx j) - X (rightIdx j)) * B g = pj * g + qj * swapPoly j g)
    (f : MvPolynomial (Fin n) R) :
    A (B f) = B (A f) := by
  obtain ⟨hca, hcb, hda, hdb⟩ := distant_idx_ne hij
  have hsi_cd : swapPoly (R := R) i (X (leftIdx j) - X (rightIdx j)) =
      X (leftIdx j) - X (rightIdx j) := by
    rw [map_sub, swapPoly_X_of_ne i hca hcb, swapPoly_X_of_ne i hda hdb]
  have hsj_ab : swapPoly (R := R) j (X (leftIdx i) - X (rightIdx i)) =
      X (leftIdx i) - X (rightIdx i) := by
    rw [map_sub, swapPoly_X_of_ne j hca.symm hda.symm, swapPoly_X_of_ne j hcb.symm hdb.symm]
  rw [← mul_X_sub_X_inj (leftIdx_ne_rightIdx i), ← mul_X_sub_X_inj (leftIdx_ne_rightIdx j)]
  have hL : (X (leftIdx j) - X (rightIdx j)) * ((X (leftIdx i) - X (rightIdx i)) * A (B f)) =
      pi * ((X (leftIdx j) - X (rightIdx j)) * B f) +
        qi * swapPoly i ((X (leftIdx j) - X (rightIdx j)) * B f) := by
    rw [hA (B f), map_mul, hsi_cd]
    ring
  have hR : (X (leftIdx j) - X (rightIdx j)) * ((X (leftIdx i) - X (rightIdx i)) * B (A f)) =
      pj * ((X (leftIdx i) - X (rightIdx i)) * A f) +
        qj * swapPoly j ((X (leftIdx i) - X (rightIdx i)) * A f) := by
    calc (X (leftIdx j) - X (rightIdx j)) * ((X (leftIdx i) - X (rightIdx i)) * B (A f))
        = (X (leftIdx i) - X (rightIdx i)) * ((X (leftIdx j) - X (rightIdx j)) * B (A f)) := by
          ring
      _ = pj * ((X (leftIdx i) - X (rightIdx i)) * A f) +
            qj * swapPoly j ((X (leftIdx i) - X (rightIdx i)) * A f) := by
          rw [hB (A f), map_mul, hsj_ab]
          ring
  rw [hL, hR, hB f, hA f, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    hsi_pj, hsi_qj, hsj_pi, hsj_qi, swapPoly_comm hij f]
  ring

/-- **Distant Iwahori-Hecke commutation relation**: for $i + 2 \le j$,
$\mathcal{T}_i^{(v)}(\mathcal{T}_j^{(v)}(f)) = \mathcal{T}_j^{(v)}(\mathcal{T}_i^{(v)}(f))$. -/
theorem demazureWhittaker_comm (v : R) {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ (j : ℕ)) (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i (demazureWhittaker v j f) =
      demazureWhittaker v j (demazureWhittaker v i f) := by
  obtain ⟨hca, hcb, hda, hdb⟩ := distant_idx_ne hij
  refine distant_operator_comm hij ?_ ?_ ?_ ?_
    (fun g => mul_demazureWhittaker v i g) (fun g => mul_demazureWhittaker v j g) f
  · rw [map_mul, swapPoly_apply (f := C (1 - v)), MvPolynomial.rename_C, swapPoly_X_of_ne i hca hcb]
  · rw [map_sub, map_mul, swapPoly_apply (f := C v), MvPolynomial.rename_C,
      swapPoly_X_of_ne i hca hcb, swapPoly_X_of_ne i hda hdb]
  · rw [map_mul, swapPoly_apply (f := C (1 - v)), MvPolynomial.rename_C,
      swapPoly_X_of_ne j hca.symm hda.symm]
  · rw [map_sub, map_mul, swapPoly_apply (f := C v), MvPolynomial.rename_C,
      swapPoly_X_of_ne j hca.symm hda.symm, swapPoly_X_of_ne j hcb.symm hdb.symm]

/-- Distant isobaric Demazure operators commute when $i + 2 \le j$. -/
theorem isobaricDemazure_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ (j : ℕ)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i (isobaricDemazure j f) =
      isobaricDemazure j (isobaricDemazure i f) := by
  simpa only [demazureWhittaker_zero] using demazureWhittaker_comm (0 : R) hij f

/-- Distant divided-difference operators commute when $i + 2 \le j$. -/
theorem demazureDivDiff_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ (j : ℕ)) (f : MvPolynomial (Fin n) R) :
    demazureDivDiff i (demazureDivDiff j f) =
      demazureDivDiff j (demazureDivDiff i f) := by
  refine distant_operator_comm (pi := 1) (qi := -1) (pj := 1) (qj := -1) hij
    (map_one _) (by simp) (map_one _) (by simp) (fun g => ?_) (fun g => ?_) f
  · rw [mul_demazureDivDiff]
    ring
  · rw [mul_demazureDivDiff]
    ring

private theorem braid_delta_sq_expand {P : Type*} [CommRing P] [Algebra R P]
    (si sj : P ≃ₐ[R] P) (A B : P → P)
    (s1 mid s2 pa qa pb qb pb' qb' f : P)
    (hA : ∀ g, s1 * A g = pa * g + qa * si g)
    (hB : ∀ g, s2 * B g = pb * g + qb * sj g)
    (hsi_s1 : si s1 = -s1) (hsi_s2 : si s2 = mid) (hsi_mid : si mid = s2)
    (hsj_s1 : sj s1 = mid)
    (hsi_pb : si pb = pb') (hsi_qb : si qb = qb') :
    (s1 * mid * s2) * ((s1 * mid * s2) * A (B (A f))) =
      pa * mid *
        (pb * (mid * s2 * (pa * f + qa * si f)) +
          qb * (s1 * s2 * sj (pa * f + qa * si f))) +
      qa * s2 *
        (pb' * (-mid * s2 * si (pa * f + qa * si f)) +
          qb' * (s1 * mid * si (sj (pa * f + qa * si f)))) := by
  set delta := s1 * mid * s2
  set H := A f
  have h1 : delta * A (B H) = pa * mid * (s2 * B H) + qa * s2 * si (s2 * B H) := by
    calc delta * A (B H) = mid * s2 * (s1 * A (B H)) := by ring
      _ = pa * mid * (s2 * B H) + qa * s2 * (mid * si (B H)) := by
          rw [hA (B H)]
          ring
      _ = pa * mid * (s2 * B H) + qa * s2 * si (s2 * B H) := by rw [← hsi_s2, ← map_mul]
  have e1 : delta * H = mid * s2 * (s1 * H) := by ring
  have e2 : delta * sj H = s1 * s2 * sj (s1 * H) := by
    rw [map_mul, hsj_s1]
    ring
  have e3 : delta * si H = -mid * s2 * si (s1 * H) := by
    rw [map_mul, hsi_s1]
    ring
  have e4 : delta * si (sj H) = s1 * mid * si (sj (s1 * H)) := by
    rw [map_mul, map_mul, hsj_s1, hsi_mid]
    ring
  rw [h1, hB H, map_add, map_mul, map_mul, hsi_pb, hsi_qb]
  have hAH : s1 * H = pa * f + qa * si f := hA f
  rw [← hAH]
  linear_combination
    pa * mid * pb * e1 + pa * mid * qb * e2 + qa * s2 * pb' * e3 + qa * s2 * qb' * e4

private theorem mul_rootCube_inj {σ : Type*} {a b c : σ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {g₁ g₂ : MvPolynomial σ R}
    (h : ((X a - X b) * (X a - X c) * (X b - X c)) * g₁ =
      ((X a - X b) * (X a - X c) * (X b - X c)) * g₂) : g₁ = g₂ := by
  have h1 : (X a - X c) * ((X b - X c) * g₁) = (X a - X c) * ((X b - X c) * g₂) :=
    (mul_X_sub_X_inj hab).mp (by linear_combination h)
  exact (mul_X_sub_X_inj hbc).mp ((mul_X_sub_X_inj hac).mp h1)

private theorem adjacent_swapPoly_X {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = (i : ℕ) + 1) :
    rightIdx i = leftIdx j ∧
      (leftIdx i ≠ leftIdx j ∧ leftIdx i ≠ rightIdx j ∧ leftIdx j ≠ rightIdx j) ∧
      swapPoly (R := R) i (X (leftIdx i)) = X (leftIdx j) ∧
      swapPoly (R := R) i (X (leftIdx j)) = X (leftIdx i) ∧
      swapPoly (R := R) i (X (rightIdx j)) = X (rightIdx j) ∧
      swapPoly (R := R) j (X (leftIdx i)) = X (leftIdx i) ∧
      swapPoly (R := R) j (X (leftIdx j)) = X (rightIdx j) ∧
      swapPoly (R := R) j (X (rightIdx j)) = X (leftIdx j) := by
  have hbc_idx : rightIdx i = leftIdx j := Fin.ext (by simp [hij])
  have hab : leftIdx i ≠ leftIdx j := fin_ne_of_val_ne (by simp [hij])
  have hbc : leftIdx j ≠ rightIdx j := leftIdx_ne_rightIdx j
  have hac : leftIdx i ≠ rightIdx j := fin_ne_of_val_ne (by
    rw [val_leftIdx, val_rightIdx, hij]
    omega)
  have hc_ni2 : rightIdx j ≠ rightIdx i := by
    rw [hbc_idx]
    exact hbc.symm
  refine ⟨hbc_idx, ⟨hab, hac, hbc⟩, ?_, ?_, swapPoly_X_of_ne i hac.symm hc_ni2,
    swapPoly_X_of_ne j hab hac, swapPoly_X_leftIdx j, swapPoly_X_rightIdx j⟩
  · rw [swapPoly_X_leftIdx, hbc_idx]
  · rw [← hbc_idx, swapPoly_X_rightIdx]

/-- **Yang-Baxter / Iwahori-Hecke braid relation**: for adjacent simple reflections ($j = i + 1$),
$\mathcal{T}_i^{(v)}(\mathcal{T}_j^{(v)}(\mathcal{T}_i^{(v)}(f))) =
\mathcal{T}_j^{(v)}(\mathcal{T}_i^{(v)}(\mathcal{T}_j^{(v)}(f)))$ for all $f$ and $v$. -/
theorem demazureWhittaker_braid (v : R) {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = (i : ℕ) + 1) (f : MvPolynomial (Fin n) R) :
    demazureWhittaker v i (demazureWhittaker v j (demazureWhittaker v i f)) =
      demazureWhittaker v j (demazureWhittaker v i (demazureWhittaker v j f)) := by
  obtain ⟨hbc_idx, ⟨hab, hac, hbc⟩, hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, hsj_c⟩ :=
    adjacent_swapPoly_X (R := R) hij
  set a := leftIdx i
  set b := leftIdx j
  set c := rightIdx j
  have hTi : ∀ g : MvPolynomial (Fin n) R,
      (X a - X b) * demazureWhittaker v i g =
        (1 - C v) * X a * g + (C v * X a - X b) * swapPoly i g := fun g => by
    have h := mul_demazureWhittaker v i g
    rw [hbc_idx] at h
    simpa only [map_sub, map_one] using h
  have hTj : ∀ g : MvPolynomial (Fin n) R,
      (X b - X c) * demazureWhittaker v j g =
        (1 - C v) * X b * g + (C v * X b - X c) * swapPoly j g := fun g => by
    simpa only [map_sub, map_one] using mul_demazureWhittaker v j g
  set dab : MvPolynomial (Fin n) R := X a - X b
  set dac : MvPolynomial (Fin n) R := X a - X c
  set dbc : MvPolynomial (Fin n) R := X b - X c
  set delta : MvPolynomial (Fin n) R := dab * dac * dbc
  refine mul_rootCube_inj hab hac hbc (mul_rootCube_inj hab hac hbc ?_)
  set u : MvPolynomial (Fin n) R := 1 - C v
  set cv : MvPolynomial (Fin n) R := C v
  have hsi_u : swapPoly i u = u := by simp [u, map_sub, map_one, swapPoly_apply]
  have hsi_cv : swapPoly i cv = cv := by simp [cv, swapPoly_apply]
  have hsj_u : swapPoly j u = u := by simp [u, map_sub, map_one, swapPoly_apply]
  have hsj_cv : swapPoly j cv = cv := by simp [cv, swapPoly_apply]
  have hsi_dab : swapPoly i dab = -dab := by
    simp only [dab, map_sub, hsi_a, hsi_b]
    ring
  have hsj_dbc : swapPoly j dbc = -dbc := by
    simp only [dbc, map_sub, hsj_b, hsj_c]
    ring
  have hL := braid_delta_sq_expand (swapPoly i) (swapPoly j)
    (demazureWhittaker v i) (demazureWhittaker v j) dab dac dbc
    (u * X a) (cv * X a - X b) (u * X b) (cv * X b - X c)
    (u * X a) (cv * X a - X c) f hTi hTj hsi_dab
    (by simp [dbc, dac, map_sub, hsi_b, hsi_c])
    (by simp [dac, dbc, map_sub, hsi_a, hsi_c])
    (by simp [dab, dac, map_sub, hsj_a, hsj_b])
    (by simp [map_mul, hsi_u, hsi_b])
    (by simp [map_sub, map_mul, hsi_cv, hsi_b, hsi_c])
  have hR := braid_delta_sq_expand (swapPoly j) (swapPoly i)
    (demazureWhittaker v j) (demazureWhittaker v i) dbc dac dab
    (u * X b) (cv * X b - X c) (u * X a) (cv * X a - X b)
    (u * X a) (cv * X a - X c) f hTj hTi hsj_dbc
    (by simp [dab, dac, map_sub, hsj_a, hsj_b])
    (by simp [dac, dab, map_sub, hsj_a, hsj_c])
    (by simp [dbc, dac, map_sub, hsi_b, hsi_c])
    (by simp [map_mul, hsj_u, hsj_a])
    (by simp [map_sub, map_mul, hsj_cv, hsj_a, hsj_b])
  have hcomm_d : dbc * dac * dab = delta := by
    simp only [delta]
    ring
  rw [hcomm_d] at hR
  change delta * (delta * demazureWhittaker v i (demazureWhittaker v j (demazureWhittaker v i f))) =
    delta * (delta * demazureWhittaker v j (demazureWhittaker v i (demazureWhittaker v j f)))
  rw [hL, hR]
  simp only [map_add, map_mul, map_sub, hsi_u, hsi_cv, hsj_u, hsj_cv,
    hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, hsj_c, swapPoly_swapPoly, dab, dac, dbc]
  rw [swapPoly_braid hij f]
  ring

/-- **Braid relation for isobaric Demazure operators**: for $j = i + 1$, $\pi_i(\pi_j(\pi_i(f))) =
\pi_j(\pi_i(\pi_j(f)))$. -/
theorem isobaricDemazure_braid {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = (i : ℕ) + 1) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure i (isobaricDemazure j (isobaricDemazure i f)) =
      isobaricDemazure j (isobaricDemazure i (isobaricDemazure j f)) := by
  simpa only [demazureWhittaker_zero] using demazureWhittaker_braid (0 : R) hij f

private theorem rootCube_mul_demazureDivDiff_iji {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = (i : ℕ) + 1) (g : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (leftIdx j)) * (X (leftIdx i) - X (rightIdx j)) *
        (X (leftIdx j) - X (rightIdx j)) *
        demazureDivDiff i (demazureDivDiff j (demazureDivDiff i g)) =
      g - swapPoly i g - swapPoly j g + swapPoly j (swapPoly i g) +
        swapPoly i (swapPoly j g) - swapPoly i (swapPoly j (swapPoly i g)) := by
  obtain ⟨hbc_idx, _, hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, _⟩ := adjacent_swapPoly_X (R := R) hij
  set a := leftIdx i
  set b := leftIdx j
  set c := rightIdx j
  have hDi : ∀ p : MvPolynomial (Fin n) R,
      (X a - X b) * demazureDivDiff i p = p - swapPoly i p := by
    intro p
    have h := mul_demazureDivDiff i p
    rw [hbc_idx] at h
    exact h
  have hsi_bc : swapPoly (R := R) i (X b - X c) = X a - X c := by rw [map_sub, hsi_b, hsi_c]
  have hsi_ac : swapPoly (R := R) i (X a - X c) = X b - X c := by rw [map_sub, hsi_a, hsi_c]
  have hsj_ab : swapPoly (R := R) j (X a - X b) = X a - X c := by rw [map_sub, hsj_a, hsj_b]
  set h₁ := demazureDivDiff i g
  set h₂ := demazureDivDiff j h₁
  have p1 : (X a - X b) * (X a - X c) * (X b - X c) * demazureDivDiff i h₂ =
      (X a - X c) * ((X b - X c) * h₂) - (X b - X c) * swapPoly i ((X b - X c) * h₂) := by
    calc (X a - X b) * (X a - X c) * (X b - X c) * demazureDivDiff i h₂
        = (X a - X c) * (X b - X c) * ((X a - X b) * demazureDivDiff i h₂) := by ring
      _ = (X a - X c) * ((X b - X c) * h₂) - (X b - X c) * ((X a - X c) * swapPoly i h₂) := by
          rw [hDi h₂]
          ring
      _ = (X a - X c) * ((X b - X c) * h₂) - (X b - X c) * swapPoly i ((X b - X c) * h₂) := by
          rw [← hsi_bc, ← map_mul]
  rw [p1, mul_demazureDivDiff j h₁, map_sub, swapPoly_demazureDivDiff i g]
  have p2 : (X a - X c) * (h₁ - swapPoly j h₁) - (X b - X c) * (h₁ - swapPoly i (swapPoly j h₁)) =
      (X a - X b) * h₁ - swapPoly j ((X a - X b) * h₁) +
        swapPoly i (swapPoly j ((X a - X b) * h₁)) := by
    rw [map_mul (swapPoly j), hsj_ab, map_mul (swapPoly i), hsi_ac]
    ring
  rw [p2, hDi g]
  simp only [map_sub]
  ring

/-- **Braid relation for Demazure divided-difference operators**: for $j = i + 1$,
$\partial_i(\partial_j(\partial_i(f))) = \partial_j(\partial_i(\partial_j(f)))$. -/
theorem demazureDivDiff_braid {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = (i : ℕ) + 1) (f : MvPolynomial (Fin n) R) :
    demazureDivDiff i (demazureDivDiff j (demazureDivDiff i f)) =
      demazureDivDiff j (demazureDivDiff i (demazureDivDiff j f)) := by
  obtain ⟨hbc_idx, ⟨hab, hac, hbc⟩, hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, hsj_c⟩ :=
    adjacent_swapPoly_X (R := R) hij
  set dab : MvPolynomial (Fin n) R := X (leftIdx i) - X (leftIdx j)
  set dac : MvPolynomial (Fin n) R := X (leftIdx i) - X (rightIdx j)
  set dbc : MvPolynomial (Fin n) R := X (leftIdx j) - X (rightIdx j)
  set delta : MvPolynomial (Fin n) R := dab * dac * dbc
  have hDi : ∀ g : MvPolynomial (Fin n) R,
      dab * demazureDivDiff i g = 1 * g + (-1) * swapPoly i g := fun g => by
    have h := mul_demazureDivDiff i g
    rw [hbc_idx] at h
    simp only [dab, h]
    ring
  have hDj : ∀ g : MvPolynomial (Fin n) R,
      dbc * demazureDivDiff j g = 1 * g + (-1) * swapPoly j g := fun g => by
    simp only [dbc, mul_demazureDivDiff j g]
    ring
  refine mul_rootCube_inj hab hac hbc (mul_rootCube_inj hab hac hbc ?_)
  have hsi_dab : swapPoly i dab = -dab := by
    simp only [dab, map_sub, hsi_a, hsi_b]
    ring
  have hsj_dbc : swapPoly j dbc = -dbc := by
    simp only [dbc, map_sub, hsj_b, hsj_c]
    ring
  have hL := braid_delta_sq_expand (swapPoly i) (swapPoly j)
    (demazureDivDiff i) (demazureDivDiff j) dab dac dbc 1 (-1) 1 (-1) 1 (-1) f hDi hDj hsi_dab
    (by simp [dbc, dac, map_sub, hsi_b, hsi_c])
    (by simp [dac, dbc, map_sub, hsi_a, hsi_c])
    (by simp [dab, dac, map_sub, hsj_a, hsj_b]) (map_one _) (by simp)
  have hR := braid_delta_sq_expand (swapPoly j) (swapPoly i)
    (demazureDivDiff j) (demazureDivDiff i) dbc dac dab 1 (-1) 1 (-1) 1 (-1) f hDj hDi hsj_dbc
    (by simp [dab, dac, map_sub, hsj_a, hsj_b])
    (by simp [dac, dab, map_sub, hsj_a, hsj_c])
    (by simp [dbc, dac, map_sub, hsi_b, hsi_c]) (map_one _) (by simp)
  have hcomm_d : dbc * dac * dab = delta := by
    simp only [delta]
    ring
  rw [hcomm_d] at hR
  change delta * (delta * demazureDivDiff i (demazureDivDiff j (demazureDivDiff i f))) =
    delta * (delta * demazureDivDiff j (demazureDivDiff i (demazureDivDiff j f)))
  rw [hL, hR]
  simp only [map_add, map_mul, map_neg, map_one, swapPoly_swapPoly, dab, dac, dbc]
  rw [swapPoly_braid hij f]
  ring

/-! ### Gindikin-Karpelevich Polynomials, Casselman-Shalika Deformed Alternants, and Schur Theory -/

/-- Positive-root Vandermonde polynomial $\Delta_n(X) := \prod_{0 \le i < j < n} (X_i - X_j)$. -/
noncomputable def vandermondePoly (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - X j)

/-- Gindikin-Karpelevich factor $G_n^{(v)}(X) := \prod_{0 \le i < j < n} (X_i - v X_j)$. -/
noncomputable def gindikinPoly (v : R) (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - C v * X j)

/-- Staircase monomial $X^\rho := \prod_{i=0}^{n-1} X_i^{n - 1 - i}$. -/
noncomputable def staircaseMonomial (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ))

/-- Cleared unnormalized Casselman-Shalika Whittaker polynomial $\mathcal{W}_\mu^{(v)}(X) :=
G_n^{(v)}(X) \cdot s_\mu(X_0, \dots, X_{n-1})$. -/
noncomputable def casselmanShalikaPoly (v : R) {n : ℕ} (μ : YoungDiagram) :
    MvPolynomial (Fin n) R :=
  gindikinPoly v n * TauCeti.diagramSchurPoly n R μ

/-- Rank-$2$ Vandermonde polynomial $\Delta_2(X) = X_0 - X_1$. -/
theorem vandermondePoly_two : vandermondePoly (R := R) 2 = X 0 - X 1 := by
  unfold vandermondePoly
  rw [Fin.prod_univ_two, show (Ioi (0 : Fin 2)) = {1} by decide,
    show (Ioi (1 : Fin 2)) = ∅ by decide, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Rank-$2$ Gindikin-Karpelevich polynomial $G_2^{(v)}(X) = X_0 - v X_1$. -/
theorem gindikinPoly_two (v : R) : gindikinPoly v 2 = X 0 - C v * X 1 := by
  unfold gindikinPoly
  rw [Fin.prod_univ_two, show (Ioi (0 : Fin 2)) = {1} by decide,
    show (Ioi (1 : Fin 2)) = ∅ by decide, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Rank-$3$ Vandermonde polynomial $\Delta_3(X) = (X_0 - X_1)(X_0 - X_2)(X_1 - X_2)$. -/
theorem vandermondePoly_three :
    vandermondePoly (R := R) 3 = (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
  unfold vandermondePoly
  rw [Fin.prod_univ_three, show (Ioi (0 : Fin 3)) = {1, 2} by decide,
    show (Ioi (1 : Fin 3)) = {2} by decide, show (Ioi (2 : Fin 3)) = ∅ by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton, Finset.prod_empty,
    mul_one]

/-- At $v = 1$, `gindikinPoly 1 n` equals `vandermondePoly n`. -/
@[simp] theorem gindikinPoly_one (n : ℕ) :
    gindikinPoly (1 : R) n = vandermondePoly (R := R) n := by
  unfold gindikinPoly vandermondePoly
  simp

/-- At $v = 0$, `gindikinPoly 0 n` equals `staircaseMonomial n`. -/
@[simp] theorem gindikinPoly_zero (n : ℕ) :
    gindikinPoly (0 : R) n = staircaseMonomial (R := R) n := by
  unfold gindikinPoly staircaseMonomial
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_zero, zero_mul, sub_zero, Finset.prod_const, Fin.card_Ioi]

/-- At $v = 0$, `casselmanShalikaPoly` equals $X^\rho \cdot s_\mu(X)$. -/
@[simp] theorem casselmanShalikaPoly_zero {n : ℕ} (μ : YoungDiagram) :
    casselmanShalikaPoly (0 : R) (n := n) μ =
      staircaseMonomial n * TauCeti.diagramSchurPoly n R μ := by
  rw [casselmanShalikaPoly, gindikinPoly_zero]

private theorem vandermondePoly_succ (n : ℕ) :
    vandermondePoly (R := R) (n + 1) =
      (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
        MvPolynomial.rename Fin.castSucc (vandermondePoly (R := R) n) := by
  unfold vandermondePoly
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j ∈ Ioi (Fin.last n),
      ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) - X j) = 1 :=
    Finset.prod_eq_one fun j hj => absurd (mem_Ioi.mp hj) (not_lt_of_ge (Fin.le_last j))
  rw [hlast, mul_one, map_prod]
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Ioi i.castSucc, ((X i.castSucc : MvPolynomial (Fin (n + 1)) R) - X j)) =
        (X i.castSucc - X (Fin.last n)) *
          MvPolynomial.rename Fin.castSucc
            (∏ j ∈ Ioi i, ((X i : MvPolynomial (Fin n) R) - X j)) := by
    intro i
    have hset : (Ioi i.castSucc : Finset (Fin (n + 1))) =
        insert (Fin.last n) ((Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext k
      simp only [mem_Ioi, mem_insert, mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · cases k using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast j => exact Or.inr ⟨j, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩
      · rcases hk with rfl | ⟨j, hj, rfl⟩
        · exact Fin.castSucc_lt_last i
        · exact Fin.castSucc_lt_castSucc_iff.mpr hj
    have hnotmem : Fin.last n ∉ (Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
      simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun j _ h => Fin.castSucc_ne_last j h
    rw [hset, Finset.prod_insert hnotmem, Finset.prod_map, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by simp
  simp_rw [hinner, Finset.prod_mul_distrib]

/-- The staircase alternant `TauCeti.alternant (Fin n) R (fun j => n - 1 - j)` equals
`vandermondePoly n`. -/
theorem alternant_staircase_eq_vandermondePoly (n : ℕ) :
    TauCeti.alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) = vandermondePoly (R := R) n := by
  have hbot : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hbotc : (⊥ : YoungDiagram).colLen 0 = 0 :=
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
  induction n with
  | zero =>
    unfold vandermondePoly
    simp [TauCeti.alternant_def]
  | succ m ih =>
    have hshapes : YoungDiagram.interlacingShapes m ⊥ = {⊥} := by
      ext ν
      simp only [YoungDiagram.mem_interlacingShapes, mem_singleton]
      refine ⟨fun h => le_bot_iff.mp h.1.le, ?_⟩
      rintro rfl
      exact ⟨YoungDiagram.interlacedBy_iff.mpr fun i => by simp [hbot], by simp [hbotc]⟩
    have hvan : TauCeti.alternant (Fin (m + 1)) R (fun j => m - (j : ℕ)) =
        (∏ i : Fin m, (X i.castSucc - X (Fin.last m))) *
          MvPolynomial.rename Fin.castSucc
            (TauCeti.alternant (Fin m) R fun j => m - 1 - (j : ℕ)) := by
      simpa [hshapes, hbot, YoungDiagram.betaNumber_def] using
        TauCeti.alternant_eq_prod_mul_sum_interlacingShapes (R := R) m ⊥ (by simp [hbotc])
    simp only [Nat.add_sub_cancel]
    rw [hvan, ih, vandermondePoly_succ]

/-- At $v = 1$, `casselmanShalikaPoly 1` coincides with the Weyl numerator alternant $a_{\mathrm{wt}
+ \rho}$ for every dominant weight `wt`. -/
theorem casselmanShalikaPoly_one_eq_alternant {n : ℕ} (wt : Fin n → ℕ) (hwt : Antitone wt) :
    casselmanShalikaPoly (1 : R) (YoungDiagram.ofRowLensFin wt hwt) =
      TauCeti.alternant (Fin n) R (fun j => wt j + (n - 1 - (j : ℕ))) := by
  set μ := YoungDiagram.ofRowLensFin wt hwt
  have hcol : μ.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le wt hwt
  have hbeta : (fun j : Fin n => μ.betaNumber n j) = fun j : Fin n => wt j + (n - 1 - (j : ℕ)) :=
    funext fun j => by rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin]
  rw [casselmanShalikaPoly, gindikinPoly_one, mul_comm, ← alternant_staircase_eq_vandermondePoly,
    TauCeti.diagramSchurPoly_mul_alternant n μ hcol, hbeta]

/-- **General-$n$ Casselman-Shalika deformed bialternant identity**: for dominant `wt : Fin n → ℕ`
(`Antitone wt`), multiplying `casselmanShalikaPoly v` by `vandermondePoly n` yields
`gindikinPoly v n` times $\sum_{w \in S_n} \mathrm{sgn}(w)\,w(X^{\mathrm{wt} + \rho})$. -/
theorem casselmanShalikaPoly_mul_vandermondePoly (v : R) {n : ℕ}
    (wt : Fin n → ℕ) (hwt : Antitone wt) :
    casselmanShalikaPoly v (YoungDiagram.ofRowLensFin wt hwt) * vandermondePoly n =
      gindikinPoly v n *
        ∑ w : Equiv.Perm (Fin n),
          Equiv.Perm.sign w • ∏ i : Fin n, X (w i) ^ (wt i + (n - 1 - (i : ℕ))) := by
  rw [casselmanShalikaPoly, mul_assoc, ← gindikinPoly_one,
    mul_comm (TauCeti.diagramSchurPoly _ _ _), ← casselmanShalikaPoly,
    casselmanShalikaPoly_one_eq_alternant wt hwt, TauCeti.alternant_eq_sum]

private theorem mul_isobaricDemazure_rankTwo_monomial (m₁ m₂ : ℕ) :
    ((X 0 : MvPolynomial (Fin 2) R) - X 1) *
        isobaricDemazure (0 : Fin (2 - 1)) (X 0 ^ m₁ * X 1 ^ m₂) =
      X 0 ^ (m₁ + 1) * X 1 ^ m₂ - X 0 ^ m₂ * X 1 ^ (m₁ + 1) := by
  have hl : leftIdx (0 : Fin (2 - 1)) = (0 : Fin 2) := rfl
  have hr : rightIdx (0 : Fin (2 - 1)) = (1 : Fin 2) := rfl
  have hm := mul_isobaricDemazure (R := R) (0 : Fin (2 - 1)) (X 0 ^ m₁ * X 1 ^ m₂)
  rw [hl, hr] at hm
  rw [hm, map_mul, map_pow, map_pow, ← hl, ← hr, swapPoly_X_leftIdx, swapPoly_X_rightIdx, hl, hr]
  ring

/-- **Rank-$2$ Demazure character formula**: for dominant $m_2 \le m_1$, $\pi_0(X_0^{m_1} X_1^{m_2})
= s_{(m_1, m_2)}(X_0, X_1)$. -/
theorem isobaricDemazure_rankTwo_eq_schur {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    isobaricDemazure (0 : Fin (2 - 1)) ((X 0 : MvPolynomial (Fin 2) R) ^ m₁ * X 1 ^ m₂) =
      TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) := by
  rw [← mul_X_sub_X_inj (by decide : (0 : Fin 2) ≠ 1), mul_isobaricDemazure_rankTwo_monomial]
  set μ := YoungDiagram.ofRowLensFin ![m₁, m₂] hwt
  have hcol : μ.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le ![m₁, m₂] hwt
  have hb0 : μ.betaNumber 2 0 = m₁ + 1 := by
    rw [YoungDiagram.betaNumber_def]
    exact congrArg (· + 1) (YoungDiagram.rowLen_ofRowLensFin ![m₁, m₂] hwt 0)
  have hb1 : μ.betaNumber 2 1 = m₂ := by
    rw [YoungDiagram.betaNumber_def]
    simpa using YoungDiagram.rowLen_ofRowLensFin ![m₁, m₂] hwt 1
  rw [← vandermondePoly_two, mul_comm (vandermondePoly 2), ← alternant_staircase_eq_vandermondePoly,
    TauCeti.diagramSchurPoly_mul_alternant 2 μ hcol, TauCeti.alternant_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hb0, hb1]

/-- Explicit monomial expansion of the two-variable Schur polynomial $s_{(m_1, m_2)}(X_0, X_1)$. -/
theorem diagramSchurPoly_rankTwo_eq_sum {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) =
      ∑ k ∈ range (m₁ + 1 - m₂),
        (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ - k) * X 1 ^ (m₂ + k) := by
  have hm : m₂ ≤ m₁ := by simpa using hwt (show (0 : Fin 2) ≤ 1 by decide)
  rw [← isobaricDemazure_rankTwo_eq_schur hwt, ← mul_X_sub_X_inj (by decide : (0 : Fin 2) ≠ 1),
    mul_isobaricDemazure_rankTwo_monomial]
  have hR := mul_geom_divDiff (X 0 : MvPolynomial (Fin 2) R) (X 1) (m₁ + 1) m₂
  have hzero : m₂ - (m₁ + 1) = 0 := by omega
  rw [hzero, range_zero, sum_empty, sub_zero] at hR
  simp only [Nat.add_sub_cancel] at hR
  exact hR.symm

/-- Explicit action of $\mathcal{T}_0^{(v)}$ on a dominant monomial $X_0^{m_1} X_1^{m_2}$:
$\mathcal{T}_0^{(v)}(X_0^{m_1} X_1^{m_2}) = (1 - v)\,s_{(m_1, m_2)}(X_0, X_1) + v\,X_0^{m_2}
X_1^{m_1}$. -/
theorem demazureWhittaker_rankTwo_dominant (v : R) {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    demazureWhittaker v (0 : Fin (2 - 1)) ((X 0 : MvPolynomial (Fin 2) R) ^ m₁ * X 1 ^ m₂) =
      C (1 - v) * TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) +
        C v * (X 0 ^ m₂ * X 1 ^ m₁) := by
  have hl : leftIdx (0 : Fin (2 - 1)) = (0 : Fin 2) := rfl
  have hr : rightIdx (0 : Fin (2 - 1)) = (1 : Fin 2) := rfl
  rw [demazureWhittaker_apply, isobaricDemazure_rankTwo_eq_schur hwt, map_mul, map_pow, map_pow,
    ← hl, ← hr, swapPoly_X_leftIdx, swapPoly_X_rightIdx, hl, hr, Algebra.smul_def,
    Algebra.smul_def, algebraMap_eq]
  ring

/-- Explicit evaluation of $(1 + \mathcal{T}_0^{(v)})(X_0^{m_1} X_1^{m_2})$ in rank $2$. -/
theorem one_add_demazureWhittaker_rankTwo (v : R) {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    ((X 0 : MvPolynomial (Fin 2) R) ^ m₁ * X 1 ^ m₂) +
        demazureWhittaker v (0 : Fin (2 - 1)) (X 0 ^ m₁ * X 1 ^ m₂) =
      X 0 ^ m₁ * X 1 ^ m₂ +
        C (1 - v) * TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) +
        C v * (X 0 ^ m₂ * X 1 ^ m₁) := by
  rw [demazureWhittaker_rankTwo_dominant v hwt]
  ring

/-- Direct expression of $(X_0 - v X_1) s_{(m_1, m_2)}(X_0, X_1)$ via $\mathcal{T}_0^{(v)}$. -/
theorem casselmanShalikaPoly_rankTwo_via_demazureWhittaker (v : R)
    {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    casselmanShalikaPoly v (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) =
      X 0 * swapPoly (0 : Fin (2 - 1))
          (demazureWhittaker v (0 : Fin (2 - 1)) (X 0 ^ m₁ * X 1 ^ m₂)) -
        C v * (X 0 ^ m₂ * X 1 ^ (m₁ + 1)) := by
  set μ := YoungDiagram.ofRowLensFin ![m₁, m₂] hwt
  have hsym : swapPoly (0 : Fin (2 - 1)) (TauCeti.diagramSchurPoly 2 R μ) =
      TauCeti.diagramSchurPoly 2 R μ :=
    TauCeti.isSymmetric_diagramSchurPoly 2 R μ (simpleSwap 0)
  have hl : leftIdx (0 : Fin (2 - 1)) = (0 : Fin 2) := rfl
  have hr : rightIdx (0 : Fin (2 - 1)) = (1 : Fin 2) := rfl
  have hmul_s : ((X 0 : MvPolynomial (Fin 2) R) - X 1) * TauCeti.diagramSchurPoly 2 R μ =
      X 0 ^ (m₁ + 1) * X 1 ^ m₂ - X 0 ^ m₂ * X 1 ^ (m₁ + 1) := by
    rw [← isobaricDemazure_rankTwo_eq_schur hwt, mul_isobaricDemazure_rankTwo_monomial]
  rw [casselmanShalikaPoly, gindikinPoly_two, demazureWhittaker_rankTwo_dominant v hwt,
    map_add, map_mul, map_mul, swapPoly_apply (f := C (1 - v)), swapPoly_apply (f := C v),
    MvPolynomial.rename_C, MvPolynomial.rename_C, hsym, map_mul, map_pow, map_pow,
    ← hl, ← hr, swapPoly_X_leftIdx, swapPoly_X_rightIdx, hl, hr]
  simp only [map_sub, map_one]
  linear_combination (C v) * hmul_s

/-- **Rank-$2$ Casselman-Shalika interior-$(1 - v)$ telescoping expansion**. -/
theorem casselmanShalikaPoly_rankTwo_eq_telescoping (v : R)
    {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    casselmanShalikaPoly v (YoungDiagram.ofRowLensFin ![m₁, m₂] hwt) =
      (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ + 1) * X 1 ^ m₂ +
        C (1 - v) *
          (∑ k ∈ Icc 1 (m₁ - m₂), (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ + 1 - k) * X 1 ^ (m₂ + k)) -
        C v * (X 0 ^ m₂ * X 1 ^ (m₁ + 1)) := by
  have hm : m₂ ≤ m₁ := by simpa using hwt (show (0 : Fin 2) ≤ 1 by decide)
  set d := m₁ - m₂
  have hd_def : d = m₁ - m₂ := rfl
  rw [casselmanShalikaPoly, gindikinPoly_two, diagramSchurPoly_rankTwo_eq_sum hwt,
    show m₁ + 1 - m₂ = d + 1 by omega]
  have hsplit_left : X 0 * ∑ k ∈ range (d + 1),
      (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ - k) * X 1 ^ (m₂ + k) =
      X 0 ^ (m₁ + 1) * X 1 ^ m₂ + ∑ j ∈ range d, X 0 ^ (m₁ - j) * X 1 ^ (m₂ + (j + 1)) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
    congr 1
    · simp only [Nat.sub_zero, Nat.add_zero]
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, ← pow_succ', show m₁ - (j + 1) + 1 = m₁ - j by
        have := mem_range.mp hj
        omega]
  have hsplit_right : X 1 * ∑ k ∈ range (d + 1),
      (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ - k) * X 1 ^ (m₂ + k) =
      (∑ j ∈ range d, X 0 ^ (m₁ - j) * X 1 ^ (m₂ + (j + 1))) + X 0 ^ m₂ * X 1 ^ (m₁ + 1) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_assoc, pow_succ]
      ring
    · rw [show m₁ - d = m₂ by omega, show m₂ + d = m₁ by omega]
      ring
  have hmid : ∑ k ∈ Icc 1 d, (X 0 : MvPolynomial (Fin 2) R) ^ (m₁ + 1 - k) * X 1 ^ (m₂ + k) =
      ∑ j ∈ range d, X 0 ^ (m₁ - j) * X 1 ^ (m₂ + (j + 1)) := by
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => mem_range.mpr (by
        have := mem_Icc.mp hk
        omega))
      (fun a ha b hb h => by
        have := mem_Icc.mp ha
        have := mem_Icc.mp hb
        omega)
      (fun j hj => ⟨j + 1, mem_Icc.mpr ⟨by omega, by
        have := mem_range.mp hj
        omega⟩, by omega⟩)
      (fun k hk => by
        have := mem_Icc.mp hk
        rw [show k - 1 + 1 = k by omega, show m₁ + 1 - k = m₁ - (k - 1) by omega])
  rw [sub_mul, mul_assoc (C v), hsplit_left, hsplit_right, hmid]
  simp only [map_sub, map_one]
  ring

/-- **Longest-word Demazure antisymmetrizer identity in rank $3$**:
$\Delta_3(X)\,\partial_0(\partial_1(\partial_0(g))) = \sum_{w \in S_3} \mathrm{sgn}(w)\,w(g)$
for every $g \in R[X_0, X_1, X_2]$. -/
theorem vandermondePoly_mul_longestDemazureDivDiff_finThree (g : MvPolynomial (Fin 3) R) :
    vandermondePoly 3 *
        demazureDivDiff (0 : Fin (3 - 1))
          (demazureDivDiff (1 : Fin (3 - 1)) (demazureDivDiff (0 : Fin (3 - 1)) g)) =
      ∑ w : Equiv.Perm (Fin 3), Equiv.Perm.sign w • MvPolynomial.rename w g := by
  set i₀ : Fin (3 - 1) := 0
  set i₁ : Fin (3 - 1) := 1
  have hLHS : vandermondePoly 3 * demazureDivDiff i₀ (demazureDivDiff i₁ (demazureDivDiff i₀ g)) =
      g - swapPoly i₀ g - swapPoly i₁ g + swapPoly i₁ (swapPoly i₀ g) +
        swapPoly i₀ (swapPoly i₁ g) - swapPoly i₀ (swapPoly i₁ (swapPoly i₀ g)) := by
    rw [vandermondePoly_three]
    exact rootCube_mul_demazureDivDiff_iji (i := i₀) (j := i₁) rfl g
  rw [hLHS]
  let s0 : Equiv.Perm (Fin 3) := simpleSwap i₀
  let s1 : Equiv.Perm (Fin 3) := simpleSwap i₁
  rw [show (univ : Finset (Equiv.Perm (Fin 3))) = {1, s0, s1, s1 * s0, s0 * s1, s0 * s1 * s0} by
      decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 by decide,
    show Equiv.Perm.sign s0 = -1 by decide, show Equiv.Perm.sign s1 = -1 by decide,
    show Equiv.Perm.sign (s1 * s0) = 1 by decide, show Equiv.Perm.sign (s0 * s1) = 1 by decide,
    show Equiv.Perm.sign (s0 * s1 * s0) = -1 by decide]
  have hren1 : MvPolynomial.rename (⇑(1 : Equiv.Perm (Fin 3))) g = g :=
    MvPolynomial.rename_id_apply g
  rw [hren1]
  simp only [one_smul, Units.neg_smul, Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename,
    swapPoly_apply, s0, s1]
  ring

/-- **Rank-$3$ $\mathrm{GL}_3$ Demazure character theorem**: for any dominant weight `wt : Fin 3 →
ℕ` (`Antitone wt`), applying $\pi_0 \circ \pi_1 \circ \pi_0$ to $X^{\mathrm{wt}}$ yields
`TauCeti.diagramSchurPoly 3 R (YoungDiagram.ofRowLensFin wt hwt)`. -/
theorem isobaricDemazure_longest_finThree_eq_schur (wt : Fin 3 → ℕ) (hwt : Antitone wt) :
    isobaricDemazure (0 : Fin (3 - 1))
        (isobaricDemazure (1 : Fin (3 - 1))
          (isobaricDemazure (0 : Fin (3 - 1)) (∏ k : Fin 3, X k ^ wt k))) =
      TauCeti.diagramSchurPoly 3 R (YoungDiagram.ofRowLensFin wt hwt) := by
  set i₀ : Fin (3 - 1) := 0
  set i₁ : Fin (3 - 1) := 1
  set f : MvPolynomial (Fin 3) R := ∏ k : Fin 3, X k ^ wt k
  have hl0 : leftIdx i₀ = (0 : Fin 3) := rfl
  have hr0 : rightIdx i₀ = (1 : Fin 3) := rfl
  have hs0_x01 : swapPoly (R := R) i₀ (X 0 * X 1) = X 0 * X 1 := by
    rw [map_mul, ← hl0, ← hr0, swapPoly_X_leftIdx, swapPoly_X_rightIdx, hl0, hr0, mul_comm]
  have hs1_x0 : swapPoly (R := R) i₁ (X 0) = X 0 :=
    swapPoly_X_of_ne i₁ (by decide) (by decide)
  have hiso_to_div :
      isobaricDemazure i₀ (isobaricDemazure i₁ (isobaricDemazure i₀ f)) =
        demazureDivDiff i₀ (demazureDivDiff i₁ (demazureDivDiff i₀ (X 0 ^ 2 * X 1 * f))) := by
    have step1 : demazureDivDiff i₀ (X 0 ^ 2 * X 1 * f) = X 0 * X 1 * isobaricDemazure i₀ f := by
      have hrw : (X 0 : MvPolynomial (Fin 3) R) ^ 2 * X 1 * f = (X 0 * X 1) * (X 0 * f) := by ring
      rw [hrw, demazureDivDiff_mul_of_swapPoly_eq i₀ hs0_x01]
      rfl
    have step2 : demazureDivDiff i₁ (X 0 * X 1 * isobaricDemazure i₀ f) =
        X 0 * isobaricDemazure i₁ (isobaricDemazure i₀ f) := by
      rw [mul_assoc, demazureDivDiff_mul_of_swapPoly_eq i₁ hs1_x0]
      rfl
    rw [step1, step2]
    rfl
  refine mul_rootCube_inj (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2) ?_
  rw [← vandermondePoly_three, hiso_to_div, vandermondePoly_mul_longestDemazureDivDiff_finThree]
  set μ := YoungDiagram.ofRowLensFin wt hwt
  have hcol : μ.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le wt hwt
  rw [mul_comm (vandermondePoly 3), ← alternant_staircase_eq_vandermondePoly,
    TauCeti.diagramSchurPoly_mul_alternant 3 μ hcol, TauCeti.alternant_eq_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hr0' : μ.rowLen 0 = wt 0 := YoungDiagram.rowLen_ofRowLensFin wt hwt 0
  have hr1' : μ.rowLen 1 = wt 1 := YoungDiagram.rowLen_ofRowLensFin wt hwt 1
  have hr2' : μ.rowLen 2 = wt 2 := YoungDiagram.rowLen_ofRowLensFin wt hwt 2
  simp only [f, Fin.prod_univ_three, YoungDiagram.betaNumber_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, hr0', hr1', hr2']
  simp only [map_mul, map_pow, MvPolynomial.rename_X, pow_add]
  ring

/-! ### Sharpness Counterexamples and Concrete Rational Evaluations -/

/-- **Non-symmetry sharpness of $\mathcal{T}_0^{(v)}$**: $\mathcal{T}_0^{(v)}(X_0)$ is symmetric
under $s_0$ if and only if $v = 0$. -/
theorem swapPoly_demazureWhittaker_X_eq_iff (v : R) :
    swapPoly (0 : Fin (2 - 1))
        (demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R)) =
      demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R) ↔ v = 0 := by
  have hl : leftIdx (0 : Fin (2 - 1)) = (0 : Fin 2) := rfl
  have hr : rightIdx (0 : Fin (2 - 1)) = (1 : Fin 2) := rfl
  refine ⟨fun h => ?_, fun hv => ?_⟩
  · rw [← hl, demazureWhittaker_X_leftIdx, map_add, map_mul, swapPoly_apply (f := C (1 - v)),
      MvPolynomial.rename_C, swapPoly_X_leftIdx, swapPoly_X_rightIdx, hl, hr] at h
    have hdiff : C v * ((X 0 : MvPolynomial (Fin 2) R) - X 1) = 0 := by
      simp only [map_sub, map_one] at h
      linear_combination h
    have hc : (C v * ((X 0 : MvPolynomial (Fin 2) R) - X 1)).coeff (Finsupp.single 0 1) = 0 := by
      rw [hdiff]
      rfl
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0)] at hc
    simpa using hc
  · subst hv
    rw [demazureWhittaker_zero]
    exact swapPoly_isobaricDemazure 0 (X 0)

/-- For every $v \ne 0$, $\mathcal{T}_0^{(v)}(X_0)$ is not $s_0$-invariant. -/
theorem swapPoly_demazureWhittaker_X_ne {v : R} (hv : v ≠ 0) :
    swapPoly (0 : Fin (2 - 1))
        (demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R)) ≠
      demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R) :=
  mt (swapPoly_demazureWhittaker_X_eq_iff v).mp hv

/-- **Non-idempotence sharpness of $\mathcal{T}_0^{(v)}$**:
$\mathcal{T}_0^{(v)}(\mathcal{T}_0^{(v)}(X_0)) = \mathcal{T}_0^{(v)}(X_0) \leftrightarrow v =
0$. -/
theorem demazureWhittaker_sq_X_eq_iff (v : R) :
    demazureWhittaker v (0 : Fin (2 - 1))
        (demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R)) =
      demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R) ↔ v = 0 := by
  have hl : leftIdx (0 : Fin (2 - 1)) = (0 : Fin 2) := rfl
  have hr : rightIdx (0 : Fin (2 - 1)) = (1 : Fin 2) := rfl
  refine ⟨fun h => ?_, fun hv => ?_⟩
  · rw [demazureWhittaker_sq, ← hl, demazureWhittaker_X_leftIdx, hl, hr,
      Algebra.smul_def, Algebra.smul_def, algebraMap_eq] at h
    have hdiff : C v ^ 2 * (X 0 : MvPolynomial (Fin 2) R) - C v * X 1 = 0 := by
      simp only [map_sub, map_one] at h
      linear_combination h
    have hc : (C v ^ 2 * (X 0 : MvPolynomial (Fin 2) R) - C v * X 1).coeff
        (Finsupp.single 1 1) = 0 := by
      rw [hdiff]
      rfl
    rw [sq, mul_assoc] at hc
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_one, zero_sub] at hc
    exact neg_eq_zero.mp hc
  · subst hv
    rw [demazureWhittaker_zero]
    exact isobaricDemazure_isobaricDemazure 0 (X 0)

/-- For every $v \ne 0$, $\mathcal{T}_0^{(v)}$ is not idempotent on $X_0$. -/
theorem demazureWhittaker_sq_X_ne {v : R} (hv : v ≠ 0) :
    demazureWhittaker v (0 : Fin (2 - 1))
        (demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R)) ≠
      demazureWhittaker v (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) R) :=
  mt (demazureWhittaker_sq_X_eq_iff v).mp hv

/-- Concrete sharpness witness over $\mathbb{Q}$ at $v = 1 / 2 \notin \{0, 1\}$. -/
theorem demazureWhittaker_half_sharpness_rat :
    demazureWhittaker (1 / 2 : ℚ) (0 : Fin (2 - 1))
        (demazureWhittaker (1 / 2 : ℚ) (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℚ)) ≠
      demazureWhittaker (1 / 2 : ℚ) (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℚ) ∧
    swapPoly (0 : Fin (2 - 1))
        (demazureWhittaker (1 / 2 : ℚ) (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℚ)) ≠
      demazureWhittaker (1 / 2 : ℚ) (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℚ) :=
  ⟨demazureWhittaker_sq_X_ne (by norm_num), swapPoly_demazureWhittaker_X_ne (by norm_num)⟩

/-- Concrete rational evaluation of the rank-$2$ Casselman-Shalika polynomial for $\mathrm{wt} = (2,
0)$ at $v = 1 / 2$ and $x = (3, 2)$. -/
theorem eval_casselmanShalikaPoly_rankTwo_rat :
    ∃ hwt : Antitone (![2, 0] : Fin 2 → ℕ),
      MvPolynomial.eval (![(3 : ℚ), 2] : Fin 2 → ℚ)
        (casselmanShalikaPoly (1 / 2 : ℚ) (YoungDiagram.ofRowLensFin ![2, 0] hwt)) = 38 := by
  refine ⟨by decide, ?_⟩
  rw [casselmanShalikaPoly_rankTwo_eq_telescoping (1 / 2 : ℚ) _,
    show Icc 1 (2 - 0) = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete rational evaluation of the rank-$3$ Casselman-Shalika polynomial at $v = 1$ and
Gindikin-Karpelevich specialization at $v = 0$ on $\mathrm{wt} = (2, 1, 0)$ at $x = (3, 2, 1)$. -/
theorem eval_casselmanShalikaPoly_rankThree_rat :
    ∃ hwt : Antitone (![2, 1, 0] : Fin 3 → ℕ),
      MvPolynomial.eval (![(3 : ℚ), 2, 1] : Fin 3 → ℚ)
          (casselmanShalikaPoly (1 : ℚ) (YoungDiagram.ofRowLensFin ![2, 1, 0] hwt)) = 120 ∧
        MvPolynomial.eval (![(3 : ℚ), 2, 1] : Fin 3 → ℚ) (gindikinPoly (0 : ℚ) 3) = 18 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [casselmanShalikaPoly_one_eq_alternant ![2, 1, 0] _, TauCeti.alternant_def,
      RingHom.map_det, Matrix.det_fin_three]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
      MvPolynomial.eval_X, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  · rw [gindikinPoly_zero]
    unfold staircaseMonomial
    rw [Fin.prod_univ_three]
    simp only [map_mul, map_pow, MvPolynomial.eval_X, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num

end Automorphic.DemazureWhittaker
