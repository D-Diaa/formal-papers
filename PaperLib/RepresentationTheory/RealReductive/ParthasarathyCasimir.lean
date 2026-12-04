module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # Parthasarathy's Dirac-Casimir Square Identity and Unitary Dirac Inequality on `U(p, q)`
Algebraic Dirac theory of Parthasarathy (1972) and Huang-Pandzic (2006) for `u(p, q)`. -/
@[expose] public section
open scoped TensorProduct
namespace RepresentationTheory.RealReductive.ParthasarathyCasimir
/-! ### Section 1: Equal-Rank Cartan Weights, Weyl Permutations, and Positive Root Split -/
private theorem sum_univ_single {ι M : Type*} [Fintype ι] [AddCommMonoid M] (i : ι) (f : ι → M) (h :
  ∀ j, j ≠ i → f j = 0) : (∑ j : ι, f j) = f i := Finset.sum_eq_single i (fun j _ hj => h j hj) fun
  hi => False.elim (hi (Finset.mem_univ i))
/-- Coordinate basis weight `e_i : Fin m → K`. -/
def basisWeight {m : ℕ} (K : Type*) [CommRing K] (i : Fin m) : Fin m → K := fun k => if k = i then 1
  else 0
/-- Root vector `e_i - e_j : Fin m → K` associated with `(i, j)`. -/
def rootVec {m : ℕ} (K : Type*) [CommRing K] (i j : Fin m) : Fin m → K := basisWeight K i -
  basisWeight K j
section Weights
variable {m : ℕ} {K : Type*} [CommRing K]
/-- Standard Euclidean dot product `⟨λ, μ⟩ = ∑ i, λ_i μ_i` on `Fin m → K`. -/
def weightDot (lam mu : Fin m → K) : K := ∑ i : Fin m, lam i * mu i
/-- Squared Euclidean norm `‖λ‖^2 = ⟨λ, λ⟩` on `Fin m → K`. -/
def weightNormSq (lam : Fin m → K) : K := weightDot lam lam
theorem weightDot_comm (lam mu : Fin m → K) : weightDot lam mu = weightDot mu lam :=
  Finset.sum_congr rfl fun i _ => mul_comm (lam i) (mu i)
theorem weightNormSq_add (lam mu : Fin m → K) : weightNormSq (lam + mu) = weightNormSq lam + 2 *
  weightDot lam mu + weightNormSq mu := by
  simp only [weightNormSq, weightDot, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
@[scoped simp] theorem weightNormSq_neg (lam : Fin m → K) : weightNormSq (-lam) = weightNormSq lam
  := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => neg_mul_neg (lam i) (lam i)
@[scoped simp] theorem weightDot_basisWeight (i : Fin m) (lam : Fin m → K) : weightDot (basisWeight
  K i) lam = lam i := by simp [weightDot, basisWeight]
@[scoped simp] theorem weightDot_rootVec (i j : Fin m) (lam : Fin m → K) : weightDot (rootVec K i j)
  lam = lam i - lam j := by
  rw [show weightDot (rootVec K i j) lam = weightDot (basisWeight K i) lam - weightDot (basisWeight
    K j) lam by simp [weightDot, rootVec, sub_mul, Finset.sum_sub_distrib], weightDot_basisWeight,
    weightDot_basisWeight]
end Weights
@[scoped simp] theorem weightNormSq_zero (K : Type*) [CommRing K] {m : ℕ} : weightNormSq (0 : Fin m
  → K) = 0 := by simp [weightNormSq, weightDot]
theorem weightNormSq_nonneg {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (lam : Fin m → K) : 0 ≤ weightNormSq lam := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
  mul_self_nonneg (lam i)
/-- Symmetric Weyl group `Equiv.Perm (Fin m)` action on Cartan weights `Fin m → K`. -/
def weylAct {m : ℕ} {K : Type*} (w : Equiv.Perm (Fin m)) (lam : Fin m → K) : Fin m → K := fun i =>
  lam (w.symm i)
@[scoped simp] theorem weylAct_one {m : ℕ} {K : Type*} (lam : Fin m → K) : weylAct (1 : Equiv.Perm
  (Fin m)) lam = lam := rfl
@[scoped simp] theorem weightNormSq_weylAct {m : ℕ} {K : Type*} [CommRing K] (w : Equiv.Perm (Fin
  m)) (lam : Fin m → K) : weightNormSq (weylAct w lam) = weightNormSq lam := Equiv.sum_comp w.symm
  (fun i => lam i * lam i)
/-- Embedding of the first compact block `Fin p` into `Fin (p + q)`. -/
def leftBlock {p q : ℕ} (i : Fin p) : Fin (p + q) := Fin.castAdd q i
/-- Embedding of the second compact block `Fin q` into `Fin (p + q)` shifted by `p`. -/
def rightBlock {p q : ℕ} (r : Fin q) : Fin (p + q) := Fin.natAdd p r
theorem leftBlock_injective {p q : ℕ} : Function.Injective (@leftBlock p q) := Fin.castAdd_injective
  p q
theorem rightBlock_injective {p q : ℕ} : Function.Injective (@rightBlock p q) :=
  Fin.natAdd_injective q p
theorem leftBlock_ne_rightBlock {p q : ℕ} (i : Fin p) (r : Fin q) : leftBlock (q := q) i ≠
  rightBlock (p := p) r := fun h => by
  have hv : i.1 = p + r.1 := congrArg Fin.val h
  have hi : i.1 < p := i.2
  omega
/-- Full positive root index set `{(a, b) | a < b}` of `gl_{p+q}`. -/
def posRootsG (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter fun ij => ij.1 <
  ij.2
/-- Compact positive root index set `Δ⁺_K` of `gl_p ⊕ gl_q` inside `gl_{p+q}`. -/
def posRootsK (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter fun ij => (ij.1.1
  < ij.2.1 ∧ ij.2.1 < p) ∨ (p ≤ ij.1.1 ∧ ij.1.1 < ij.2.1)
/-- Noncompact positive root index set `Δ⁺_n = {(a, b) | a < p ≤ b}` inside `gl_{p+q}`. -/
def posRootsN (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter fun ij => ij.1.1
  < p ∧ p ≤ ij.2.1
/-- Noncompact positive root vector `e_i - e_{p+r}` indexed by `(i, r) ∈ Fin p × Fin q`. -/
def noncompactRoot (K : Type*) [CommRing K] {p q : ℕ} (ir : Fin p × Fin q) : Fin (p + q) → K :=
  rootVec K (leftBlock ir.1) (rightBlock ir.2)
theorem noncompactRoot_leftBlock (K : Type*) [CommRing K] {p q : ℕ} (ir : Fin p × Fin q) :
    noncompactRoot K ir (leftBlock ir.1) = 1 := by
  simp only [noncompactRoot, rootVec, basisWeight, leftBlock, rightBlock, Pi.sub_apply, Fin.ext_iff]
  have hne : ir.1.1 ≠ p + ir.2.1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le ir.1.2 (Nat.le_add_right _ _))
  simp [hne]
theorem disjoint_posRootsK_posRootsN (p q : ℕ) : Disjoint (posRootsK p q) (posRootsN p q) :=
  Finset.disjoint_left.mpr fun ij hK hN => by
    simp only [posRootsK, posRootsN, Finset.mem_filter, Finset.mem_univ, true_and] at hK hN
    omega
theorem posRootsK_union_posRootsN (p q : ℕ) : posRootsK p q ∪ posRootsN p q = posRootsG p q :=
  Finset.ext fun ij => by
    simp only [Finset.mem_union, posRootsK, posRootsN, posRootsG, Finset.mem_filter,
      Finset.mem_univ, true_and, ← Fin.val_fin_lt]
    omega
private theorem card_strictPairs (m : ℕ) : (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 <
  ij.2).card = m.choose 2 := by
  have hch : 2 * m.choose 2 + m = m * m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      linarith
  let L := Finset.univ.filter fun ij : Fin m × Fin m => ij.1 < ij.2
  let U := Finset.univ.filter fun ij : Fin m × Fin m => ij.2 < ij.1
  let D := Finset.univ.filter fun ij : Fin m × Fin m => ij.1 = ij.2
  have hUL : U.card = L.card := Finset.card_bij (fun ij _ => (ij.2, ij.1)) (fun ij h => by simpa [U,
    L] using h) (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun ij h =>
    ⟨(ij.2, ij.1), by simpa [U, L] using h, rfl⟩)
  have hD : D.card = (Finset.univ : Finset (Fin m)).card := (Finset.card_bij (fun i _ => (i, i))
    (fun _ _ => by simp) (fun _ _ _ _ h => congrArg Prod.fst h) (fun ij h => ⟨ij.1, Finset.mem_univ
    _, Prod.ext rfl (Finset.mem_filter.mp h).2⟩)).symm
  have htot : L.card + U.card + D.card = m * m := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ij h1 h2 => by
        simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_lt] at h1 h2
        omega), ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ij h1 h2 => by
        simp only [L, U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ←
          Fin.val_fin_lt, Fin.ext_iff] at h1 h2
        omega), show (L ∪ U) ∪ D = Finset.univ from Finset.ext fun ij => by
        simp only [L, U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, ← Fin.val_fin_lt, Fin.ext_iff]
        omega, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_univ, Fintype.card_fin] at hD
  change L.card = m.choose 2
  omega
theorem card_posRootsG (p q : ℕ) : (posRootsG p q).card = (p + q).choose 2 := card_strictPairs _
private theorem sum_over_posRootsN {M : Type*} [AddCommMonoid M] (p q : ℕ) (f : Fin (p + q) × Fin (p
  + q) → M) : (∑ ij ∈ posRootsN p q, f ij) = ∑ ir : Fin p × Fin q, f (leftBlock ir.1, rightBlock
  ir.2) := (Finset.sum_bij (fun ir _ => (leftBlock ir.1, rightBlock ir.2)) (fun ir _ => by
  simp [posRootsN, leftBlock, rightBlock, ir.1.2]) (fun _ _ _ _ hEq => Prod.ext (leftBlock_injective
  (congrArg Prod.fst hEq)) (rightBlock_injective (congrArg Prod.snd hEq))) (fun ij hij => by
      simp only [posRootsN, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij.2
      have hlt : ij.2.1 < p + q := ij.2.2
      exact ⟨(⟨ij.1.1, hij.1⟩, ⟨d, by omega⟩), Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext
        hd.symm)⟩) fun _ _ => rfl).symm
theorem card_posRootsN (p q : ℕ) : (posRootsN p q).card = p * q := by
  rw [show (posRootsN p q).card = ∑ _ ∈ posRootsN p q, 1 by simp, sum_over_posRootsN]
  simp [Fintype.card_prod]
theorem choose_two_split (p q : ℕ) : p.choose 2 + q.choose 2 + p * q = (p + q).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.choose_succ_succ q 1, Nat.choose_one_right, ← Nat.add_assoc p q 1, Nat.choose_succ_succ
      (p + q) 1, Nat.choose_one_right, Nat.mul_succ]
    change p.choose 2 + (q + q.choose 2) + (p * q + p) = p + q + (p + q).choose 2
    omega
theorem card_posRootsK (p q : ℕ) : (posRootsK p q).card = p.choose 2 + q.choose 2 := by
  have h : (posRootsK p q).card + (posRootsN p q).card = (posRootsG p q).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_posRootsK_posRootsN p q),
      posRootsK_union_posRootsN]
  rw [card_posRootsN, card_posRootsG, ← choose_two_split p q] at h
  omega
/-! ### Section 2: Half-Sums of Positive Roots and Harish-Chandra Casimir Eigenvalues -/
section HalfSums
variable (K : Type*) [Field K] (p q : ℕ)
/-- Half-sum `ρ_G` of full positive roots of `gl_{p+q}`. -/
def rhoG [CharZero K] : Fin (p + q) → K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ).val • ∑ ij ∈ posRootsG p q, rootVec K ij.1 ij.2
/-- Half-sum `ρ_K` of compact positive roots of `gl_p ⊕ gl_q`. -/
def rhoK [CharZero K] : Fin (p + q) → K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ).val • ∑ ij ∈ posRootsK p q, rootVec K ij.1 ij.2
/-- Half-sum `ρ_n` of noncompact positive roots of `u(p, q)`. -/
def rhoN [CharZero K] : Fin (p + q) → K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ).val • ∑ ir : Fin p × Fin q, noncompactRoot K ir
theorem rhoG_eq_rhoK_add_rhoN [CharZero K] : rhoG K p q = rhoK K p q + rhoN K p q := by
  simp only [rhoG, rhoK, rhoN, noncompactRoot, ← smul_add, ← posRootsK_union_posRootsN p q,
    Finset.sum_union (disjoint_posRootsK_posRootsN p q), sum_over_posRootsN]
theorem rhoN_apply [CharZero K] (k : Fin (p + q)) :
    rhoN K p q k = if k.1 < p then (q : K) / 2 else -(p : K) / 2 := by
  simp only [rhoN, noncompactRoot, rootVec, basisWeight, Pi.smul_apply, Finset.sum_apply,
    Pi.sub_apply, smul_eq_mul, Fintype.sum_prod_type, Units.val_inv_eq_inv_val, Units.val_mk0]
  split_ifs with hk
  · let i₀ : Fin p := ⟨k.1, hk⟩
    simp_rw [show ∀ y : Fin q, k ≠ rightBlock y from fun y hy => by
        have hv : k.1 = p + y.1 := congrArg Fin.val hy
        omega,
      ite_false, sub_zero, show ∀ x : Fin p, (k = leftBlock x) ↔ (x = i₀) from fun x => by simp [i₀,
        leftBlock, Fin.ext_iff, eq_comm]]
    rw [sum_univ_single i₀ _ fun x hx => by simp [hx]]
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    have hlt : k.1 < p + q := k.2
    let r₀ : Fin q := ⟨d, by omega⟩
    simp_rw [show ∀ x : Fin p, k ≠ leftBlock x from fun x hx => by
        have hv : k.1 = x.1 := congrArg Fin.val hx
        have hxlt : x.1 < p := x.2
        omega,
      ite_false, zero_sub, show ∀ y : Fin q, (k = rightBlock y) ↔ (y = r₀) from fun y => by
        simp only [r₀, rightBlock, Fin.val_natAdd, Fin.ext_iff, hd]
        omega, show (∑ y : Fin q, -(if y = r₀ then (1 : K) else 0)) = -1 by
        rw [sum_univ_single r₀ _ fun y hy => by simp [hy]]
        simp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
theorem weightDot_rhoK_rhoN [CharZero K] : weightDot (rhoK K p q) (rhoN K p q) = 0 := by
  simp only [rhoK, weightDot, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_assoc, ←
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun ij hij => ?_, mul_zero]
  change weightDot (rootVec K ij.1 ij.2) (rhoN K p q) = 0
  rw [weightDot_rootVec, rhoN_apply, rhoN_apply]
  simp only [posRootsK, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show ij.1.1 < p by omega, h2]
  · simp [show ¬ij.1.1 < p by omega, show ¬ij.2.1 < p by omega]
theorem weightNormSq_rhoG_eq_add [CharZero K] :
    weightNormSq (rhoG K p q) = weightNormSq (rhoK K p q) + weightNormSq (rhoN K p q) := by
  rw [rhoG_eq_rhoK_add_rhoN, weightNormSq_add, weightDot_rhoK_rhoN, mul_zero, add_zero]
/-- Harish-Chandra Casimir scalar `Ω_G(λ) = ‖λ‖^2 - ‖ρ_G‖^2`. -/
def casimirScalarG [CharZero K] (lam : Fin (p + q) → K) : K :=
  weightNormSq lam - weightNormSq (rhoG K p q)
/-- Compact Casimir scalar `Ω_K(μ) = ‖μ + ρ_K‖^2 - ‖ρ_K‖^2`. -/
def casimirScalarK [CharZero K] (mu : Fin (p + q) → K) : K :=
  weightNormSq (mu + rhoK K p q) - weightNormSq (rhoK
  K p q)
theorem diracScalar_combine [CharZero K] (lam mu : Fin (p + q) → K) :
    -casimirScalarG K p q lam + casimirScalarK
  K p q mu + (weightNormSq (rhoK K p q) - weightNormSq (rhoG K p q)) = weightNormSq (mu + rhoK K p
  q) - weightNormSq lam := by
  simp only [casimirScalarG, casimirScalarK]
  ring
end HalfSums
private theorem sum_fin_split {M : Type*} [AddCommMonoid M] (p q : ℕ) (f : Fin (p + q) → M) : (∑ k,
  f k) = (∑ i, f (leftBlock i)) + ∑ r, f (rightBlock r) := Fin.sum_univ_add f
theorem weightNormSq_rhoN (K : Type*) [Field K] [CharZero K] (p q : ℕ) : weightNormSq (rhoN K p q) =
  (p : K) * (q : K) * ((p : K) + (q : K)) / 4 := by
  rw [weightNormSq, weightDot, sum_fin_split p q]
  simp_rw [show ∀ i : Fin p, rhoN K p q (leftBlock i) = (q : K) / 2 from fun i => by
      simp [rhoN_apply, show (leftBlock (q := q) i).1 < p from i.2],
    show ∀ r : Fin q, rhoN K p q (rightBlock r) = -(p : K) / 2 from fun r => by
      simp [rhoN_apply, rightBlock, Fin.val_natAdd],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [two_ne_zero]
  ring
theorem weightNormSq_rhoG_sub_rhoK (K : Type*) [Field K] [CharZero K] (p q : ℕ) : weightNormSq (rhoG
  K p q) - weightNormSq (rhoK K p q) = (p : K) * (q : K) * ((p : K) + (q : K)) / 4 := by
  rw [weightNormSq_rhoG_eq_add, add_sub_cancel_left, weightNormSq_rhoN]
/-! ### Section 3: Clifford Algebra `Cl(p_C)` and Concrete Exterior Spin Module `S_{p,q}` -/
private theorem piEnd_ext {R ι : Type*} [CommSemiring R] {f g : Module.End R (ι → R)} (h : ∀ (ψ : ι
  → R) (i : ι), f ψ i = g ψ i) : f = g := LinearMap.ext fun ψ => funext (h ψ)
/-- Negative-definite quadratic form `Q(z) = -∑ α, z_α^2` on `Fin p × Fin q → K`. -/
def noncompactQuadForm (K : Type*) [CommRing K] (p q : ℕ) : QuadraticForm K (Fin p × Fin q → K) :=
  QuadraticMap.weightedSumSquares K (fun _ : Fin p × Fin q => (-1 : K))
theorem clifford_anticomm_noncompact {K : Type*} [CommRing K] {p q : ℕ} (z w : Fin p × Fin q → K) :
  CliffordAlgebra.ι (noncompactQuadForm K p q) z * CliffordAlgebra.ι (noncompactQuadForm K p q) w +
  CliffordAlgebra.ι (noncompactQuadForm K p q) w * CliffordAlgebra.ι (noncompactQuadForm K p q) z =
  algebraMap K (CliffordAlgebra (noncompactQuadForm K p q)) (-2 * ∑ α, z α * w α) := by
  refine (CliffordAlgebra.ι_mul_ι_add_swap z w).trans (congrArg _ ?_)
  simp only [noncompactQuadForm, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply,
    Pi.add_apply, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- Lexicographic rank `i * q + r` injecting `Fin p × Fin q` into `ℕ`. -/
def noncompactRank {p q : ℕ} (α : Fin p × Fin q) : ℕ := α.1.1 * q + α.2.1
theorem noncompactRank_injective {p q : ℕ} : Function.Injective (@noncompactRank p q) := fun α β h
  => by
    have no_lt : ∀ {x y u v : ℕ}, u < q → x * q + u = y * q + v → ¬x < y := fun hu he hlt => by
      have hle := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hle
      omega
    have hi : α.1.1 = β.1.1 := le_antisymm (Nat.not_lt.mp (no_lt β.2.2 h.symm)) (Nat.not_lt.mp
      (no_lt α.2.2 h))
    rw [noncompactRank, noncompactRank, hi] at h
    exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel h))
/-- Count of elements of `I` strictly preceding `α` in lexicographic rank. -/
def koszulCount {p q : ℕ} (I : Finset (Fin p × Fin q)) (α : Fin p × Fin q) : ℕ := (I.filter fun β =>
  noncompactRank β < noncompactRank α).card
@[scoped simp] theorem koszulCount_empty {p q : ℕ} (α : Fin p × Fin q) : koszulCount (∅ : Finset
  (Fin p × Fin q)) α = 0 := by simp [koszulCount]
private theorem koszulCount_erase_of_lt {p q : ℕ} {I : Finset (Fin p × Fin q)} {α β : Fin p × Fin q}
  (hα : α ∈ I) (hlt : noncompactRank α < noncompactRank β) : koszulCount I β = koszulCount (I.erase
  α) β + 1 := by
  rw [koszulCount, koszulCount, show (I.erase α).filter (fun γ => noncompactRank γ < noncompactRank
    β) = (I.filter fun γ => noncompactRank γ < noncompactRank β).erase α from Finset.ext fun _ => by
    simp [and_assoc], Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hα, hlt⟩)]
private theorem koszulCount_erase_of_gt {p q : ℕ} (I : Finset (Fin p × Fin q)) {α β : Fin p × Fin q}
  (hgt : noncompactRank β < noncompactRank α) : koszulCount (I.erase α) β = koszulCount I β :=
  congrArg Finset.card (Finset.ext fun _ => by
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun hEq => absurd (hEq ▸ h2)
      (Nat.not_lt_of_gt hgt), h1⟩, h2⟩⟩)
section SpinRing
variable (K : Type*) [CommRing K] {p q : ℕ}
/-- Koszul sign `(-1)^(koszulCount I α)` for exterior/interior Clifford action on `I`. -/
def koszulSign (I : Finset (Fin p × Fin q)) (α : Fin p × Fin q) : K := (-1 : K) ^ koszulCount I α
theorem koszulSign_sq (I : Finset (Fin p × Fin q)) (α : Fin p × Fin q) : koszulSign K I α *
  koszulSign K I α = 1 := by
  norm_num [koszulSign, ← pow_add, ← two_mul, pow_mul]
private theorem koszulSign_erase_self (I : Finset (Fin p × Fin q)) (α : Fin p × Fin q) : koszulSign
  K (I.erase α) α = koszulSign K I α := congrArg ((-1 : K) ^ ·) (congrArg Finset.card (Finset.ext
  fun _ => by
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hm⟩, hl⟩ => ⟨hm, hl⟩, fun ⟨hm, hl⟩ => ⟨⟨fun hEq => Nat.lt_irrefl _ (hEq ▸ hl),
      hm⟩, hl⟩⟩))
private theorem koszulSign_insert_self (I : Finset (Fin p × Fin q)) (α : Fin p × Fin q) : koszulSign
  K (insert α I) α = koszulSign K I α := congrArg ((-1 : K) ^ ·) (congrArg Finset.card (Finset.ext
  fun _ => by
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hl⟩ => ⟨h.resolve_left (fun hEq => Nat.lt_irrefl _ (hEq ▸ hl)), hl⟩, fun ⟨hm, hl⟩
      => ⟨Or.inr hm, hl⟩⟩))
private theorem koszulSign_erase_swap {J : Finset (Fin p × Fin q)} {α β : Fin p × Fin q} (hEq : α ≠
  β) (hα : α ∈ J) (hβ : β ∈ J) : koszulSign K J α * koszulSign K (J.erase α) β + koszulSign K J β *
  koszulSign K (J.erase β) α = 0 := by
  rcases Nat.lt_or_gt_of_ne (fun hr => hEq (noncompactRank_injective hr)) with hlt | hgt
  · rw [koszulSign, koszulSign, koszulSign, koszulSign, koszulCount_erase_of_lt hα hlt,
      koszulCount_erase_of_gt J hlt, pow_succ]
    ring
  · rw [koszulSign, koszulSign, koszulSign, koszulSign, koszulCount_erase_of_lt hβ hgt,
      koszulCount_erase_of_gt J hgt, pow_succ]
    ring
/-- Positive noncompact Clifford operator `γ⁺(α)` on `Finset (Fin p × Fin q) → K`. -/
def gammaPlus (α : Fin p × Fin q) : Module.End K (Finset (Fin p × Fin q) → K) := ⟨⟨fun ψ J => if α ∈
  J then 0 else -2 * koszulSign K J α * ψ (insert α J), fun _ _ => funext fun J => if h : α ∈ J then
  (by simp [h]) else (by simp [h, mul_add])⟩, fun _ _ => funext fun J => if h : α ∈ J then (by
  simp [h]) else (by simp [h, mul_left_comm, mul_assoc])⟩
/-- Negative noncompact Clifford operator `γ⁻(α)` on `Finset (Fin p × Fin q) → K`. -/
def gammaMinus (α : Fin p × Fin q) : Module.End K (Finset (Fin p × Fin q) → K) := ⟨⟨fun ψ J => if α
  ∈ J then koszulSign K J α * ψ (J.erase α) else 0, fun _ _ => funext fun J => if h : α ∈ J then (by
  simp [h, mul_add]) else (by simp [h])⟩, fun _ _ => funext fun J => if h : α ∈ J then (by simp [h,
  mul_left_comm]) else (by simp [h])⟩
/-- Basis spinor `e_I : Finset (Fin p × Fin q) → K` supported on subset `I`. -/
def spinBasis (I : Finset (Fin p × Fin q)) : Finset (Fin p × Fin q) → K := fun J => if J = I then 1
  else 0
theorem gammaPlus_sq (α : Fin p × Fin q) : gammaPlus K α * gammaPlus K α = 0 := piEnd_ext fun ψ J =>
    show gammaPlus K α (gammaPlus K α ψ) J = 0 from if hJ : α ∈ J then (by simp [gammaPlus, hJ])
      else (by simp [gammaPlus, hJ])
theorem gammaMinus_sq (α : Fin p × Fin q) : gammaMinus K α * gammaMinus K α = 0 := piEnd_ext fun ψ J
  =>
    show gammaMinus K α (gammaMinus K α ψ) J = 0 from if hJ : α ∈ J then (by simp [gammaMinus, hJ])
      else (by simp [gammaMinus, hJ])
theorem gammaMinus_anticomm (α β : Fin p × Fin q) : gammaMinus K α * gammaMinus K β + gammaMinus K β
  * gammaMinus K α = 0 := by
  by_cases hEq : α = β
  · rw [hEq, gammaMinus_sq, add_zero]
  · refine piEnd_ext fun ψ J => ?_
    change gammaMinus K α (gammaMinus K β ψ) J + gammaMinus K β (gammaMinus K α ψ) J = 0
    dsimp [gammaMinus]
    by_cases hα : α ∈ J
    · by_cases hβ : β ∈ J
      · simp only [hα, hβ, Finset.mem_erase.mpr ⟨hEq, hα⟩, Finset.mem_erase.mpr ⟨Ne.symm hEq, hβ⟩,
          ite_true]
        rw [Finset.erase_right_comm]
        linear_combination ψ ((J.erase β).erase α) * koszulSign_erase_swap K hEq hα hβ
      · simp [hα, hβ, show β ∉ J.erase α from fun hm => hβ (Finset.mem_of_mem_erase hm)]
    · simp [hα, show α ∉ J.erase β from fun hm => hα (Finset.mem_of_mem_erase hm)]
theorem gammaPlus_anticomm (α β : Fin p × Fin q) : gammaPlus K α * gammaPlus K β + gammaPlus K β *
  gammaPlus K α = 0 := by
  by_cases hEq : α = β
  · rw [hEq, gammaPlus_sq, add_zero]
  · refine piEnd_ext fun ψ J => ?_
    change gammaPlus K α (gammaPlus K β ψ) J + gammaPlus K β (gammaPlus K α ψ) J = 0
    dsimp [gammaPlus]
    by_cases hα : α ∈ J
    · simp [hα, Finset.mem_insert_of_mem hα]
    · by_cases hβ : β ∈ J
      · simp [hα, hβ, Finset.mem_insert_of_mem hβ]
      · have hβ' : β ∉ insert α J := by simp [Finset.mem_insert, Ne.symm hEq, hβ]
        have hα' : α ∉ insert β J := by simp [Finset.mem_insert, hEq, hα]
        simp only [hα, hβ, hβ', hα', ite_false, Finset.insert_comm α β J]
        let U := insert β (insert α J)
        have herα : U.erase α = insert β J := by
          simpa [U, Finset.insert_comm β α J] using Finset.erase_insert hα'
        have hks := koszulSign_erase_swap K hEq (Finset.mem_insert_of_mem (Finset.mem_insert_self α
          J)) (Finset.mem_insert_self β _)
        have hksα : koszulSign K U α = koszulSign K (insert β J) α := by
          rw [← herα, koszulSign_erase_self]
        rw [herα, Finset.erase_insert hβ', hksα, koszulSign_insert_self, koszulSign_insert_self,
          koszulSign_insert_self] at hks
        linear_combination 4 * ψ (insert β (insert α J)) * hks
theorem gammaPlus_gammaMinus_anticomm (α β : Fin p × Fin q) : gammaPlus K α * gammaMinus K β +
  gammaMinus K β * gammaPlus K α = algebraMap K (Module.End K (Finset (Fin p × Fin q) → K)) (if α =
  β then (-2 : K) else 0) := by
  refine piEnd_ext fun ψ J => ?_
  change gammaPlus K α (gammaMinus K β ψ) J + gammaMinus K β (gammaPlus K α ψ) J = (if α = β then
    (-2 : K) else 0) * ψ J
  dsimp [gammaPlus, gammaMinus]
  rcases eq_or_ne α β with rfl | hEq
  · simp only [ite_true]
    by_cases hα : α ∈ J
    · simp only [hα, ite_true, Finset.notMem_erase α J, ite_false, Finset.insert_erase hα,
        koszulSign_erase_self]
      linear_combination -2 * ψ J * koszulSign_sq K J α
    · simp only [hα, ite_false, Finset.mem_insert_self α J, ite_true, Finset.erase_insert hα,
        koszulSign_insert_self]
      linear_combination -2 * ψ J * koszulSign_sq K J α
  · simp only [hEq, ite_false, zero_mul]
    by_cases hα : α ∈ J
    · exact if hβ : β ∈ J then (by simp [hα, hβ, Finset.mem_erase.mpr ⟨hEq, hα⟩])
        else (by simp [hα, hβ])
    · by_cases hβ : β ∈ J
      · have hβ_in : β ∈ insert α J := Finset.mem_insert_of_mem hβ
        have hset : (insert α J).erase β = insert α (J.erase β) := Finset.ext fun _ => by
          simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hne, h⟩ => h.elim Or.inl (fun hγ => Or.inr ⟨hne, hγ⟩), fun h => h.elim (fun r
            => ⟨r ▸ hEq, Or.inl r⟩) (fun ⟨hne, hγ⟩ => ⟨hne, Or.inr hγ⟩)⟩
        simp only [hα, ite_false, hβ, ite_true, hβ_in, show α ∉ J.erase β from fun hm => hα
          (Finset.mem_of_mem_erase hm), hset]
        have hks := koszulSign_erase_swap K hEq (Finset.mem_insert_self α J) hβ_in
        rw [Finset.erase_insert hα, hset, koszulSign_insert_self, koszulSign_insert_self] at hks
        linear_combination -2 * ψ (insert α (J.erase β)) * koszulSign K J β * koszulSign K (insert α
          J) β * hks + 2 * ψ (insert α (J.erase β)) * koszulSign K J α * koszulSign K (insert α J) β
          * koszulSign_sq K J β + 2 * ψ (insert α (J.erase β)) * koszulSign K J β * koszulSign K
          (J.erase β) α * koszulSign_sq K (insert α J) β
      · simp [hα, hβ, show β ∉ insert α J by simp [Finset.mem_insert, Ne.symm hEq, hβ]]
end SpinRing
/-- Orthonormal Clifford generator `γ(α) = (1/2) γ⁺(α) + γ⁻(α)` satisfying `γ(α)^2 = -1`. -/
def gammaCliff (K : Type*) [Field K] [CharZero K] {p q : ℕ} (α : Fin p × Fin q) :
    Module.End K (Finset (Fin p × Fin q) → K) :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ).val • gammaPlus K α + gammaMinus K α
theorem gammaCliff_anticomm_all (K : Type*) [Field K] [CharZero K] {p q : ℕ} (α β : Fin p ×
  Fin q) : gammaCliff K α * gammaCliff K β + gammaCliff K β * gammaCliff K α = algebraMap K
  (Module.End K (Finset (Fin p × Fin q) → K)) (if α = β then (-2 : K) else 0) := by
  have h1 : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by norm_num
  simp only [gammaCliff, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [show ((2 : K)⁻¹ • gammaPlus K α + gammaMinus K α) * ((2 : K)⁻¹ • gammaPlus K β + gammaMinus K
    β) + ((2 : K)⁻¹ • gammaPlus K β + gammaMinus K β) * ((2 : K)⁻¹ • gammaPlus K α + gammaMinus K α)
    = ((2 : K)⁻¹ * (2 : K)⁻¹) • (gammaPlus K α * gammaPlus K β + gammaPlus K β * gammaPlus K α) + (2
    : K)⁻¹ • (gammaPlus K α * gammaMinus K β + gammaMinus K β * gammaPlus K α) + (2 : K)⁻¹ •
    (gammaPlus K β * gammaMinus K α + gammaMinus K α * gammaPlus K β) + (gammaMinus K α * gammaMinus
    K β + gammaMinus K β * gammaMinus K α) by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
        abel, gammaPlus_anticomm, gammaMinus_anticomm, smul_zero, zero_add, add_zero,
    gammaPlus_gammaMinus_anticomm, gammaPlus_gammaMinus_anticomm,
    show (if β = α then (-2 : K) else 0) = if α = β then (-2 : K) else 0 by simp [eq_comm],
    ← add_smul, h1, one_smul]
/-- Linear Clifford generator map `z ↦ ∑ α, z_α γ(α)` on `Fin p × Fin q → K`. -/
def spinGenLinear (K : Type*) [Field K] [CharZero K] (p q : ℕ) : (Fin p × Fin q → K) →ₗ[K]
    Module.End K (Finset (Fin p × Fin q) → K) := ⟨⟨fun z => ∑ α, z α • gammaCliff K α, fun _ _ => by
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Pi.smul_apply,
  smul_eq_mul, mul_smul, ← Finset.smul_sum]⟩
/-- Universal lift of `spinGenLinear` to `CliffordAlgebra (noncompactQuadForm K p q)`. -/
def spinCliffordHom (K : Type*) [Field K] [CharZero K] (p q : ℕ) : CliffordAlgebra
  (noncompactQuadForm K p q) →ₐ[K] Module.End K (Finset (Fin p × Fin q) → K) := CliffordAlgebra.lift
  (noncompactQuadForm K p q) ⟨spinGenLinear K p q, fun z => by
    simp only [spinGenLinear, noncompactQuadForm, LinearMap.coe_mk, AddHom.coe_mk,
      QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    suffices h2 : (2 : K) • ((∑ α, z α • gammaCliff K α) * (∑ α, z α • gammaCliff K α) - algebraMap
      K _ (∑ α, -1 * (z α * z α))) = 0 from sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left
      two_ne_zero)
    rw [smul_sub, sub_eq_zero, two_smul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ α : Fin p × Fin q, (∑ β, z α • gammaCliff K α * (z β • gammaCliff K β) + ∑ β, z
      β • gammaCliff K β * (z α • gammaCliff K α)) = algebraMap K (Module.End K (Finset (Fin p × Fin
      q) → K)) (-2 * (z α * z α)) from fun α => by
      rw [← Finset.sum_add_distrib, sum_univ_single α _ fun β hβα => by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (z β) (z α), ← smul_add, gammaCliff_anticomm_all]
          simp [Ne.symm hβα], smul_mul_assoc, mul_smul_comm,
        smul_smul, ← smul_add, gammaCliff_anticomm_all]
      simp only [ite_true, Algebra.algebraMap_eq_smul_one, smul_smul]
      exact congrArg (· • 1) (by ring),
      ← map_sum, Algebra.algebraMap_eq_smul_one, smul_smul, Finset.mul_sum]
    exact congrArg (· • 1) (Finset.sum_congr rfl fun _ _ => by ring)⟩
@[scoped simp] theorem spinCliffordHom_iota (K : Type*) [Field K] [CharZero K] (p q : ℕ) (z : Fin p
  × Fin q → K) : spinCliffordHom K p q (CliffordAlgebra.ι (noncompactQuadForm K p q) z) =
  spinGenLinear K p q z := CliffordAlgebra.lift_ι_apply _ _ z
/-- Compact Cartan weight `ρ_n - ∑_{α ∈ I} (e_i - e_{p+r})` of the basis spinor `e_I`. -/
def spinWeight (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (I : Finset (Fin p × Fin q)) : Fin (p + q) → K := rhoN K p q - ∑ α ∈ I, noncompactRoot K α
@[scoped simp] theorem spinWeight_empty (K : Type*) [Field K] [CharZero K] {p q : ℕ} :
    spinWeight K (∅ : Finset (Fin p × Fin q)) = rhoN K p q := by simp [spinWeight]
theorem spinWeight_univ (K : Type*) [Field K] [CharZero K] {p q : ℕ} : spinWeight K (Finset.univ :
  Finset (Fin p × Fin q)) = -rhoN K p q := by
  ext k
  simp only [spinWeight, rhoN, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp [two_ne_zero]
  ring
/-- First-block compact Clifford Lie operator `σ_L(i, j)` for `gl_p` on the spin module. -/
def spinLeft (K : Type*) [Field K] [CharZero K] {p q : ℕ} (i j : Fin p) :
    Module.End K (Finset (Fin p × Fin q) → K) :=
  -((Units.mk0 (4 : K) (by norm_num))⁻¹ : Kˣ).val • ∑ r : Fin q,
  (gammaPlus K (i, r) * gammaMinus K (j, r) - gammaMinus K (j, r) * gammaPlus K (i, r))
/-- Second-block compact Clifford Lie operator `σ_R(r, s)` for `gl_q` on the spin module. -/
def spinRight (K : Type*) [Field K] [CharZero K] {p q : ℕ} (r s : Fin q) :
    Module.End K (Finset (Fin p × Fin q) → K) :=
  ((Units.mk0 (4 : K) (by norm_num))⁻¹ : Kˣ).val • ∑ i : Fin p,
  (gammaPlus K (i, s) * gammaMinus K (i, r) - gammaMinus K (i, r) * gammaPlus K (i, s))
/-- Compact Casimir operator `Ω_K(σ)` of the spin representation on `Finset (Fin p × Fin q) → K`. -/
def spinCasimirK (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    Module.End K (Finset (Fin p × Fin q) → K) :=
  (∑ i, ∑ j, spinLeft K i j * spinLeft K j i) + ∑ r, ∑ s, spinRight K r s * spinRight K s r
private theorem gamma_diag_comm_apply (K : Type*) [CommRing K] {p q : ℕ} (α : Fin p × Fin q) (ψ :
  Finset (Fin p × Fin q) → K) (I : Finset (Fin p × Fin q)) : ((gammaPlus K α * gammaMinus K α -
  gammaMinus K α * gammaPlus K α) ψ) I = (-2 + 4 * (if α ∈ I then (1 : K) else 0)) * ψ I := by
  change gammaPlus K α (gammaMinus K α ψ) I - gammaMinus K α (gammaPlus K α ψ) I = _
  dsimp [gammaPlus, gammaMinus]
  by_cases hα : α ∈ I
  · simp only [hα, ite_true, Finset.notMem_erase α I, ite_false, Finset.insert_erase hα,
      koszulSign_erase_self]
    linear_combination 2 * ψ I * koszulSign_sq K I α
  · simp only [hα, ite_false, Finset.mem_insert_self α I, ite_true, Finset.erase_insert hα,
      koszulSign_insert_self]
    linear_combination -2 * ψ I * koszulSign_sq K I α
private theorem sum_mem_eq_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (I :
  Finset ι) (f : ι → M) : (∑ α ∈ I, f α) = ∑ α : ι, if α ∈ I then f α else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem spinLeft_diag_spinBasis (K : Type*) [Field K] [CharZero K] {p q : ℕ} (i : Fin p) (I : Finset
  (Fin p × Fin q)) : spinLeft K i i (spinBasis K I) = spinWeight K I (leftBlock i) • spinBasis K I
  := funext fun J => by
  simp only [spinLeft, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, gamma_diag_comm_apply, spinBasis, Units.val_inv_eq_inv_val, Units.val_mk0]
  by_cases hJI : J = I
  · rw [hJI]
    simp only [ite_true, mul_one, spinWeight, Pi.sub_apply, rhoN_apply, show (leftBlock (q := q)
      i).1 < p from i.2, Finset.sum_apply]
    rw [sum_mem_eq_ite I, Fintype.sum_prod_type]
    simp_rw [show ∀ (j : Fin p) (r : Fin q), noncompactRoot K (j, r) (leftBlock i) = if j = i then 1
      else 0 from fun j r => by
      simp [noncompactRoot, rootVec, basisWeight, leftBlock_ne_rightBlock i r,
        leftBlock_injective.eq_iff, eq_comm]]
    rw [sum_univ_single i _ fun j hji => Finset.sum_eq_zero fun r _ => by simp [hji]]
    simp only [ite_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [show (4 : K) ≠ 0 by norm_num]
    ring
  · simp [hJI]
theorem spinRight_diag_spinBasis (K : Type*) [Field K] [CharZero K] {p q : ℕ} (r : Fin q) (I :
  Finset (Fin p × Fin q)) : spinRight K r r (spinBasis K I) = spinWeight K I (rightBlock r) •
  spinBasis K I := funext fun J => by
  simp only [spinRight, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, gamma_diag_comm_apply, spinBasis, Units.val_inv_eq_inv_val, Units.val_mk0]
  by_cases hJI : J = I
  · rw [hJI]
    simp only [ite_true, mul_one, spinWeight, Pi.sub_apply, rhoN_apply, show ¬(rightBlock (p := p)
      r).1 < p by simp [rightBlock, Fin.val_natAdd], ite_false, Finset.sum_apply]
    rw [sum_mem_eq_ite I, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ (i : Fin p) (s : Fin q), noncompactRoot K (i, s) (rightBlock r) = -(if s = r
      then 1 else 0) from fun i s => by
      simp [noncompactRoot, rootVec, basisWeight, (leftBlock_ne_rightBlock i r).symm,
        rightBlock_injective.eq_iff, eq_comm]]
    rw [sum_univ_single r _ fun s hsr => Finset.sum_eq_zero fun i _ => by simp [hsr]]
    simp only [ite_true]
    simp_rw [show ∀ x : Fin p, (if (x, r) ∈ I then -(1 : K) else 0) = -(if (x, r) ∈ I then 1 else 0)
      from fun x => if hx : (x, r) ∈ I then (by simp [hx]) else (by simp [hx])]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [show (4 : K) ≠ 0 by norm_num]
    ring
  · simp [hJI]
private theorem ring_four_cancel {R : Type*} [Ring R] (A B C D : R) (hBC : B * C = -(C * B)) (hBD :
  B * D = -(D * B)) (hCD : C * D = -(D * C)) : A * B * (C * D) + A * D * (C * B) = 0 := by
  rw [mul_assoc A B, show B * (C * D) = -(D * (C * B)) by
    rw [hCD, mul_neg, ← mul_assoc, hBD, neg_mul, neg_neg, mul_assoc, hBC, mul_neg],
    mul_neg, ← mul_assoc A D, neg_add_cancel]
private theorem ring_swap_mid {R : Type*} [Ring R] (A B C D : R) (hCD : C * D = -(D * C)) (hBD : B *
  D = -(D * B)) : A * B * (C * D) = (A * D) * (B * C) := by
  rw [hCD, mul_neg, ← mul_assoc (A * B), mul_assoc A B, hBD, mul_neg, neg_mul, neg_neg]
  simp only [mul_assoc]
private theorem gp_gm_neg (K : Type*) [CommRing K] {p q : ℕ} {α β : Fin p × Fin q} (hne : α ≠ β) :
  gammaPlus K α * gammaMinus K β = -(gammaMinus K β * gammaPlus K α) := eq_neg_of_add_eq_zero_left
  (by simpa [hne] using gammaPlus_gammaMinus_anticomm K α β)
private theorem gamma_comm_of_ne (K : Type*) [CommRing K] {p q : ℕ} {α β : Fin p × Fin q} (hne : α ≠
  β) : gammaPlus K α * gammaMinus K β - gammaMinus K β * gammaPlus K α = (2 : K) • (gammaPlus K α *
  gammaMinus K β) := by
  rw [neg_eq_iff_eq_neg.mp (gp_gm_neg K hne).symm, sub_neg_eq_add, two_smul]
private theorem gamma_four_cancel (K : Type*) [CommRing K] {p q : ℕ} {i j : Fin p} {r s : Fin q}
  (hij : i ≠ j) (hrs : r ≠ s) : (gammaPlus K (i, r) * gammaMinus K (j, r) - gammaMinus K (j, r) *
  gammaPlus K (i, r)) * (gammaPlus K (j, s) * gammaMinus K (i, s) - gammaMinus K (i, s) * gammaPlus
  K (j, s)) + (gammaPlus K (i, r) * gammaMinus K (i, s) - gammaMinus K (i, s) * gammaPlus K (i, r))
  * (gammaPlus K (j, s) * gammaMinus K (j, r) - gammaMinus K (j, r) * gammaPlus K (j, s)) = 0 := by
  have h2 : (j, s) ≠ (i, s) := fun h => hij.symm (congrArg Prod.fst h)
  have h4 : (j, s) ≠ (j, r) := fun h => hrs.symm (congrArg Prod.snd h)
  rw [gamma_comm_of_ne K (fun h => hij (congrArg Prod.fst h)), gamma_comm_of_ne K h2,
    gamma_comm_of_ne K (fun h => hrs (congrArg Prod.snd h)), gamma_comm_of_ne K h4]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
  rw [ring_four_cancel _ _ _ _ (neg_eq_iff_eq_neg.mp (gp_gm_neg K h4).symm)
    (eq_neg_of_add_eq_zero_left (gammaMinus_anticomm K _ _)) (gp_gm_neg K h2), smul_zero]
private theorem gamma_pair_sq_apply (K : Type*) [CommRing K] {p q : ℕ} {α β : Fin p × Fin q} (hne :
  α ≠ β) (ψ : Finset (Fin p × Fin q) → K) (I : Finset (Fin p × Fin q)) : (((gammaPlus K α *
  gammaMinus K β - gammaMinus K β * gammaPlus K α) * (gammaPlus K β * gammaMinus K α - gammaMinus K
  α * gammaPlus K β)) ψ) I = 16 * (1 - if α ∈ I then (1 : K) else 0) * (if β ∈ I then (1 : K) else
  0) * ψ I := by
  rw [gamma_comm_of_ne K hne, gamma_comm_of_ne K hne.symm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [ring_swap_mid _ _ _ _ (gp_gm_neg K hne.symm) (eq_neg_of_add_eq_zero_left (gammaMinus_anticomm
    K β α))]
  let φ := (gammaMinus K β * gammaPlus K β) ψ
  have hsumα := congrFun (LinearMap.congr_fun (gammaPlus_gammaMinus_anticomm K α α) φ) I
  have hsumβ := congrFun (LinearMap.congr_fun (gammaPlus_gammaMinus_anticomm K β β) ψ) I
  simp only [ite_true, LinearMap.add_apply, Pi.add_apply, Module.algebraMap_end_apply,
    Pi.smul_apply, smul_eq_mul] at hsumα hsumβ
  have hdiffα := gamma_diag_comm_apply K α φ I
  have hdiffβ := gamma_diag_comm_apply K β ψ I
  simp only [LinearMap.sub_apply, Pi.sub_apply] at hdiffα hdiffβ
  change (2 : K) * 2 * ((gammaPlus K α * gammaMinus K α) φ I) = _
  dsimp [φ] at hsumα hdiffα ⊢
  linear_combination 2 * (hsumα + hdiffα) + (-4 + 4 * if α ∈ I then (1 : K) else 0) * (hsumβ -
    hdiffβ)
private theorem sum4_comm {M : Type*} [AddCommMonoid M] {p q : ℕ} (f : Fin p → Fin p → Fin q → Fin q
  → M) : (∑ r : Fin q, ∑ s : Fin q, ∑ i : Fin p, ∑ j : Fin p, f i j r s) = ∑ i : Fin p, ∑ j : Fin p,
  ∑ r : Fin q, ∑ s : Fin q, f i j r s := by
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm, Finset.sum_congr rfl fun _ _
    => Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_congr rfl fun _ _ =>
    Finset.sum_comm]
private theorem quad_spin_sum {K : Type*} [CommRing K] {m : ℕ} (f : Fin m → K) : (∑ a : Fin m, ∑ b :
  Fin m, ((-2 + 4 * f a) * (-2 + 4 * f b) + 16 * (1 - f a) * f b)) = 4 * (m : K) * (m : K) := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring
private theorem quad_spin_block {K : Type*} [CommRing K] {m n : ℕ} (f : Fin m → Fin n → K) : (∑ x :
  Fin m, ∑ y : Fin m, ∑ z : Fin n, ∑ w : Fin n, if x = y then (-2 + 4 * f x z) * (-2 + 4 * f x w) +
  16 * (1 - f x z) * f x w else 0) = 4 * (m : K) * (n : K) * (n : K) := by
  simp_rw [show ∀ x : Fin m, (∑ y : Fin m, ∑ z : Fin n, ∑ w : Fin n, if x = y then (-2 + 4 * f x z)
    * (-2 + 4 * f x w) + 16 * (1 - f x z) * f x w else 0) = 4 * (n : K) * (n : K) from fun x => by
    rw [sum_univ_single x _ fun y hyx => by simp [Ne.symm hyx]]
    simp [quad_spin_sum (fun z => f x z)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
theorem spinCasimirK_eq_scalar (K : Type*) [Field K] [CharZero K] (p q : ℕ) : spinCasimirK K p q =
  algebraMap K (Module.End K (Finset (Fin p × Fin q) → K)) (weightNormSq (rhoG K p q) - weightNormSq
  (rhoK K p q)) := by
  have hfour : (4 : K) ≠ 0 := by norm_num
  rw [weightNormSq_rhoG_sub_rhoK]
  unfold spinCasimirK spinLeft spinRight
  let gL (i j : Fin p) (r : Fin q) := gammaPlus K (i, r) * gammaMinus K (j, r) - gammaMinus K (j, r)
    * gammaPlus K (i, r)
  let gR (i : Fin p) (r s : Fin q) := gammaPlus K (i, r) * gammaMinus K (i, s) - gammaMinus K (i, s)
    * gammaPlus K (i, r)
  have hsmul_sq : ∀ (α γ : Type) [Fintype α] [Fintype γ] (c : K) (A : α → α → γ → Module.End K
    (Finset (Fin p × Fin q) → K)), (∑ x, ∑ y, (c • ∑ z, A x y z) * (c • ∑ w, A y x w)) = (c * c) • ∑
    x, ∑ y, ∑ z, ∑ w, A x y z * A y x w := fun α γ _ _ c A => by
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul, Finset.mul_sum, ←
      Finset.smul_sum]
  change (∑ i, ∑ j, (-(4 : K)⁻¹ • ∑ r, gL i j r) * (-(4 : K)⁻¹ • ∑ s, gL j i s)) + (∑ r, ∑ s, ((4 :
    K)⁻¹ • ∑ i, gR i s r) * ((4 : K)⁻¹ • ∑ j, gR j r s)) = _
  rw [show (∑ r : Fin q, ∑ s : Fin q, ((4 : K)⁻¹ • ∑ i, gR i s r) * ((4 : K)⁻¹ • ∑ j, gR j r s)) = ∑
    r, ∑ s, ((4 : K)⁻¹ • ∑ i, gR i r s) * ((4 : K)⁻¹ • ∑ j, gR j s r) from Finset.sum_comm, hsmul_sq
    (Fin p) (Fin q) (-(4 : K)⁻¹) gL, hsmul_sq (Fin q) (Fin p) ((4 : K)⁻¹) (fun r s i => gR i r s),
    sum4_comm (p := p) (q := q), neg_mul_neg, ← smul_add]
  simp_rw [← Finset.sum_add_distrib]
  refine piEnd_ext fun ψ I => ?_
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.add_apply, smul_eq_mul, Module.algebraMap_end_apply]
  let χ (i : Fin p) (r : Fin q) : K := if (i, r) ∈ I then 1 else 0
  let qterm (a b : K) : K := (-2 + 4 * a) * (-2 + 4 * b) + 16 * (1 - a) * b
  have hcell : ∀ (i j : Fin p) (r s : Fin q), ((gL i j r * gL j i s) ψ) I + ((gR i r s * gR j s r)
    ψ) I = ((if i = j then qterm (χ i r) (χ i s) else 0) + (if r = s then qterm (χ i r) (χ j r) else
    0)) * ψ I := fun i j r s => by
    by_cases hij : i = j
    · subst hij
      by_cases hrs : r = s
      · subst hrs
        simp only [ite_true]
        have h1 := gamma_diag_comm_apply K (i, r) (gL i i r ψ) I
        have h2 := gamma_diag_comm_apply K (i, r) ψ I
        change gL i i r (gL i i r ψ) I + gR i r r (gR i r r ψ) I = _
        dsimp [gL, gR, χ, qterm] at h1 h2 ⊢
        rw [h1, h2]
        split_ifs
        · ring
        · ring
      · simp only [ite_true, hrs, ite_false, add_zero]
        have h1 := gamma_diag_comm_apply K (i, r) (gL i i s ψ) I
        have h2 := gamma_diag_comm_apply K (i, s) ψ I
        have hR1 := gamma_pair_sq_apply K (fun h : (i, r) = (i, s) => hrs (congrArg Prod.snd h)) ψ I
        change gL i i r (gL i i s ψ) I + ((gR i r s * gR i s r) ψ) I = _
        dsimp [gL, gR, χ, qterm] at h1 h2 hR1 ⊢
        rw [h1, h2, hR1]
        ring
    · by_cases hrs : r = s
      · subst hrs
        simp only [hij, ite_false, ite_true, zero_add]
        have hL1 := gamma_pair_sq_apply K (fun h : (i, r) = (j, r) => hij (congrArg Prod.fst h)) ψ I
        have h1 := gamma_diag_comm_apply K (i, r) (gR j r r ψ) I
        have h2 := gamma_diag_comm_apply K (j, r) ψ I
        change ((gL i j r * gL j i r) ψ) I + gR i r r (gR j r r ψ) I = _
        dsimp [gL, gR, χ, qterm] at hL1 h1 h2 ⊢
        rw [hL1, h1, h2]
        ring
      · simp only [hij, hrs, ite_false, add_zero, zero_mul]
        simpa [gL, gR] using congrFun (LinearMap.congr_fun (gamma_four_cancel K hij hrs) ψ) I
  simp_rw [hcell, ← Finset.sum_mul, Finset.sum_add_distrib]
  dsimp [qterm]
  rw [quad_spin_block χ, ← sum4_comm, quad_spin_block (fun r i => χ i r)]
  field_simp [hfour, show (16 : K) ≠ 0 by norm_num]
  ring
/-! ### Section 4: Algebraic Dirac Operator `D` and Parthasarathy's Casimir Square Formula -/
/-- Action `π` of `gl_{p+q}` on `V` paired with its infinitesimal character `infChar`. -/
structure GlAction (K : Type*) [CommRing K] (p q : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
  where
  /-- Elementary matrix operators `π(E_{a, b}) ∈ End_K(V)`. -/
  act : Fin (p + q) → Fin (p + q) → Module.End K V
  /-- Harish-Chandra infinitesimal character parameter `λ ∈ K^{p + q}`. -/
  infChar : Fin (p + q) → K
section GlRing
variable {K : Type*} [CommRing K] {p q : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
/-- Commutator predicate `[E_{a, b}, E_{c, d}] = δ_{b, c} E_{a, d} - δ_{d, a} E_{c, b}`. -/
def IsGlLieRep (π : GlAction K p q V) : Prop := ∀ a b c d, π.act a b * π.act c d - π.act c d * π.act
  a b = (if b = c then π.act a d else 0) - if d = a then π.act c b else 0
/-- Full quadratic Casimir operator `Ω_G(π) = ∑_{a, b} π(a, b) π(b, a)` on `V`. -/
def casimirG (π : GlAction K p q V) : Module.End K V := ∑ a, ∑ b, π.act a b * π.act b a
/-- First compact block operator `π_L(i, j) = π(leftBlock i, leftBlock j)` on `V`. -/
def compactLeft (π : GlAction K p q V) (i j : Fin p) : Module.End K V := π.act (leftBlock i)
  (leftBlock j)
/-- Second compact block operator `π_R(r, s) = π(rightBlock r, rightBlock s)` on `V`. -/
def compactRight (π : GlAction K p q V) (r s : Fin q) : Module.End K V := π.act (rightBlock r)
  (rightBlock s)
/-- Positive noncompact root operator `E⁺_{i, r} = π(leftBlock i, rightBlock r)` on `V`. -/
def noncompactPlus (π : GlAction K p q V) (α : Fin p × Fin q) : Module.End K V := π.act (leftBlock
  α.1) (rightBlock α.2)
/-- Negative noncompact root operator `E⁻_{i, r} = π(rightBlock r, leftBlock i)` on `V`. -/
def noncompactMinus (π : GlAction K p q V) (α : Fin p × Fin q) : Module.End K V := π.act (rightBlock
  α.2) (leftBlock α.1)
/-- Compact Casimir operator `Ω_K(π)` on `V`. -/
def casimirK (π : GlAction K p q V) : Module.End K V := (∑ i, ∑ j, compactLeft π i j * compactLeft π
  j i) + ∑ r, ∑ s, compactRight π r s * compactRight π s r
theorem casimirG_split (π : GlAction K p q V) : casimirG π = casimirK π + ∑ α, (noncompactPlus π α *
  noncompactMinus π α + noncompactMinus π α * noncompactPlus π α) := by
  unfold casimirG casimirK compactLeft compactRight noncompactPlus noncompactMinus
  rw [sum_fin_split p q]
  simp_rw [sum_fin_split p q, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [show (∑ r : Fin q, ∑ i : Fin p, π.act (rightBlock r) (leftBlock i) * π.act (leftBlock i)
    (rightBlock r)) = ∑ i, ∑ r, π.act (rightBlock r) (leftBlock i) * π.act (leftBlock i) (rightBlock
    r) from Finset.sum_comm]
  abel
variable {S : Type*} [AddCommGroup S] [Module K S]
private theorem tp_map_zero_right (f : Module.End K V) : TensorProduct.map f (0 : Module.End K S) =
  0 := TensorProduct.ext' fun _ _ => by simp
private theorem tp_map_sum_left {ι : Type*} (s : Finset ι) (f : ι → Module.End K V) (g : Module.End
  K S) : TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.map_add_left,
    ih]
private theorem tp_map_sum_right {ι : Type*} (s : Finset ι) (f : Module.End K V) (g : ι → Module.End
  K S) : TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.map_add_right,
    ih]
private theorem tp_map_sub_left (f₁ f₂ : Module.End K V) (g : Module.End K S) : TensorProduct.map
  (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := eq_sub_of_add_eq (by rw [←
  TensorProduct.map_add_left, sub_add_cancel])
private theorem tp_diag_mul (A₁ A₂ : Module.End K V) (B₁ B₂ : Module.End K S) : (TensorProduct.map
  A₁ 1 + TensorProduct.map 1 B₁) * (TensorProduct.map A₂ 1 + TensorProduct.map 1 B₂) =
  TensorProduct.map (A₁ * A₂) 1 + (TensorProduct.map A₁ B₂ + TensorProduct.map A₂ B₁) +
  TensorProduct.map 1 (B₁ * B₂) := by
  rw [add_mul, mul_add, mul_add, ← TensorProduct.map_mul, ← TensorProduct.map_mul, ←
    TensorProduct.map_mul, ← TensorProduct.map_mul]
  simp only [one_mul, mul_one]
  abel
end GlRing
private theorem tp_symm_skew {K V S : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] (A B : Module.End K V) (X Y : Module.End K S) : TensorProduct.map A
  Y + TensorProduct.map B X = (2 : K)⁻¹ • TensorProduct.map (A + B) (X + Y) - (2 : K)⁻¹ •
  TensorProduct.map (A - B) (X - Y) := by
  refine TensorProduct.ext' fun v ψ => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
  rw [show A v ⊗ₜ[K] Y ψ + B v ⊗ₜ[K] X ψ = ((2 : K)⁻¹ + (2 : K)⁻¹) • (A v ⊗ₜ[K] Y ψ) + ((2 : K)⁻¹ +
    (2 : K)⁻¹) • (B v ⊗ₜ[K] X ψ) by
    simp [show (2 : K)⁻¹ + (2 : K)⁻¹ = 1 by norm_num]]
  module
private theorem sum_tp_sq_zero {K ι V S : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K
  V] [AddCommGroup S] [Module K S] [Fintype ι] (E : ι → Module.End K V) (G : ι → Module.End K S)
  (hcomm : ∀ α β, E α * E β = E β * E α) (hanti : ∀ α β, G α * G β + G β * G α = 0) : (∑ α,
  TensorProduct.map (E α) (G α)) * (∑ α, TensorProduct.map (E α) (G α)) = 0 := by
  suffices h2X : (2 : K) • ((∑ α, TensorProduct.map (E α) (G α)) * ∑ α, TensorProduct.map (E α) (G
    α)) = 0 from (smul_eq_zero.mp h2X).resolve_left two_ne_zero
  rw [two_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← TensorProduct.map_mul]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hcomm β α, ← TensorProduct.map_add_right, hanti α β, tp_map_zero_right]
section GlField
variable {K : Type*} [Field K] [CharZero K] {p q : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
/-- Infinitesimal-character Casimir eigenvalue predicate `Ω_G(π) = Ω_G(λ) • 1_V`. -/
def IsCasimirEigen (π : GlAction K p q V) : Prop := casimirG π = algebraMap K (Module.End K V)
  (casimirScalarG K p q π.infChar)
/-- Diagonal `gl_p` action `π_L(i, j) ⊗ 1 + 1 ⊗ σ_L(i, j)` on `V ⊗_K S_{p, q}`. -/
def diagLeft (π : GlAction K p q V) (i j : Fin p) : Module.End K (V ⊗[K] (Finset (Fin p × Fin q) →
  K)) := TensorProduct.map (compactLeft π i j) 1 + TensorProduct.map 1 (spinLeft K i j)
/-- Diagonal `gl_q` action `π_R(r, s) ⊗ 1 + 1 ⊗ σ_R(r, s)` on `V ⊗_K S_{p, q}`. -/
def diagRight (π : GlAction K p q V) (r s : Fin q) : Module.End K (V ⊗[K] (Finset (Fin p × Fin q) →
  K)) := TensorProduct.map (compactRight π r s) 1 + TensorProduct.map 1 (spinRight K r s)
@[scoped simp] theorem diagLeft_tmul (π : GlAction K p q V) (i j : Fin p) (v : V) (ψ : Finset (Fin p
  × Fin q) → K) : diagLeft π i j (v ⊗ₜ[K] ψ) = compactLeft π i j v ⊗ₜ[K] ψ + v ⊗ₜ[K] spinLeft K i j
  ψ := rfl
@[scoped simp] theorem diagRight_tmul (π : GlAction K p q V) (r s : Fin q) (v : V) (ψ : Finset (Fin
  p × Fin q) → K) : diagRight π r s (v ⊗ₜ[K] ψ) = compactRight π r s v ⊗ₜ[K] ψ + v ⊗ₜ[K] spinRight K
  r s ψ := rfl
/-- Diagonal compact Casimir operator `Ω_{k_Δ}` on `V ⊗_K S_{p, q}`. -/
def diagCasimirK (π : GlAction K p q V) : Module.End K (V ⊗[K] (Finset (Fin p × Fin q) → K)) := (∑
  i, ∑ j, diagLeft π i j * diagLeft π j i) + ∑ r, ∑ s, diagRight π r s * diagRight π s r
/-- Parthasarathy's algebraic Dirac operator `D = ∑_α (E⁺_α ⊗ γ⁻(α) + E⁻_α ⊗ γ⁺(α))`. -/
def diracOp (π : GlAction K p q V) : Module.End K (V ⊗[K] (Finset (Fin p × Fin q) → K)) := ∑ α,
  (TensorProduct.map (noncompactPlus π α) (gammaMinus K α) + TensorProduct.map (noncompactMinus π α)
  (gammaPlus K α))
private theorem diagCasimirK_expand (π : GlAction K p q V) : diagCasimirK π = TensorProduct.map
  (casimirK π) 1 + ((2 : K) • ∑ i, ∑ j, TensorProduct.map (compactLeft π i j) (spinLeft K j i) + (2
  : K) • ∑ r, ∑ s, TensorProduct.map (compactRight π r s) (spinRight K s r)) + TensorProduct.map 1
  (spinCasimirK K p q) := by
  unfold diagCasimirK diagLeft diagRight casimirK spinCasimirK
  simp_rw [tp_diag_mul, Finset.sum_add_distrib]
  rw [show (∑ i : Fin p, ∑ j : Fin p, TensorProduct.map (compactLeft π j i) (spinLeft K (q := q) i
    j)) = ∑ i, ∑ j, TensorProduct.map (compactLeft π i j) (spinLeft K (q := q) j i) from
    Finset.sum_comm, show (∑ r, ∑ s, TensorProduct.map (compactRight π s r) (spinRight K (p := p) r
    s)) = ∑ r, ∑ s, TensorProduct.map (compactRight π r s) (spinRight K (p := p) s r) from
    Finset.sum_comm, ← two_smul K (∑ i : Fin p, _), ← two_smul K (∑ r : Fin q, _),
    TensorProduct.map_add_left, TensorProduct.map_add_right]
  simp_rw [tp_map_sum_left, tp_map_sum_right]
  abel
theorem diracOp_sq (π : GlAction K p q V) (hπ : IsGlLieRep π) : diracOp π * diracOp π =
  -TensorProduct.map (casimirG π) 1 + diagCasimirK π + algebraMap K (Module.End K (V ⊗[K] (Finset
  (Fin p × Fin q) → K))) (weightNormSq (rhoK K p q) - weightNormSq (rhoG K p q)) := by
  rw [diracOp, Finset.sum_add_distrib]
  let DP := ∑ α, TensorProduct.map (noncompactPlus π α) (gammaMinus K α)
  let DM := ∑ α, TensorProduct.map (noncompactMinus π α) (gammaPlus K α)
  change (DP + DM) * (DP + DM) = _
  have hcommP (α β) : noncompactPlus π α * noncompactPlus π β = noncompactPlus π β * noncompactPlus
    π α := sub_eq_zero.mp (by
    simpa [noncompactPlus, (leftBlock_ne_rightBlock β.1 α.2).symm, (leftBlock_ne_rightBlock α.1
      β.2).symm] using hπ (leftBlock α.1) (rightBlock α.2) (leftBlock β.1) (rightBlock β.2))
  have hcommM (α β) : noncompactMinus π α * noncompactMinus π β = noncompactMinus π β *
    noncompactMinus π α := sub_eq_zero.mp (by
    simpa [noncompactMinus, leftBlock_ne_rightBlock α.1 β.2, leftBlock_ne_rightBlock β.1 α.2] using
      hπ (rightBlock α.2) (leftBlock α.1) (rightBlock β.2) (leftBlock β.1))
  rw [show (DP + DM) * (DP + DM) = DP * DP + (DP * DM + DM * DP) + DM * DM by
      rw [add_mul, mul_add, mul_add]
      abel, sum_tp_sq_zero _ _ hcommP (gammaMinus_anticomm K),
    sum_tp_sq_zero _ _ hcommM (gammaPlus_anticomm K), zero_add, add_zero]
  dsimp [DP, DM]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← TensorProduct.map_mul]
  nth_rw 2 [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib, tp_symm_skew, Finset.sum_sub_distrib]
  let ep (α β : Fin p × Fin q) := noncompactPlus π α * noncompactMinus π β + noncompactMinus π β *
    noncompactPlus π α
  let gp (α β : Fin p × Fin q) := gammaPlus K β * gammaMinus K α + gammaMinus K α * gammaPlus K β
  let gm (α β : Fin p × Fin q) := gammaPlus K β * gammaMinus K α - gammaMinus K α * gammaPlus K β
  have hsymm : (∑ α, ∑ β, (2 : K)⁻¹ • TensorProduct.map (ep α β) (gp α β)) = -TensorProduct.map
    (casimirG π) 1 + TensorProduct.map (casimirK π) 1 := by
    simp_rw [show ∀ α, (∑ β, (2 : K)⁻¹ • TensorProduct.map (ep α β) (gp α β)) = -TensorProduct.map
      (ep α α) 1 from fun α => by
      have hoff : ∀ β, β ≠ α → (2 : K)⁻¹ • TensorProduct.map (ep α β) (gp α β) = 0 := fun β hβα =>
        by
        dsimp [gp]
        rw [gammaPlus_gammaMinus_anticomm]
        simp [hβα]
      rw [sum_univ_single α _ hoff]
      dsimp [gp]
      rw [gammaPlus_gammaMinus_anticomm]
      simp only [ite_true, Algebra.algebraMap_eq_smul_one, TensorProduct.map_smul_right, smul_smul]
      rw [show (2 : K)⁻¹ * (-2 : K) = -1 by field_simp [two_ne_zero], neg_one_smul],
      Finset.sum_neg_distrib, ← tp_map_sum_left]
    dsimp [ep]
    rw [casimirG_split, TensorProduct.map_add_left]
    abel
  have hskew : -(∑ α, ∑ β, (2 : K)⁻¹ • TensorProduct.map (noncompactPlus π α * noncompactMinus π β -
    noncompactMinus π β * noncompactPlus π α) (gm α β)) = (2 : K) • ∑ i, ∑ j, TensorProduct.map
    (compactLeft π i j) (spinLeft K j i) + (2 : K) • ∑ r, ∑ s, TensorProduct.map (compactRight π r
    s) (spinRight K s r) := by
    simp_rw [show ∀ α β : Fin p × Fin q, noncompactPlus π α * noncompactMinus π β - noncompactMinus
      π β * noncompactPlus π α = (if α.2 = β.2 then compactLeft π α.1 β.1 else 0) - if α.1 = β.1
      then compactRight π β.2 α.2 else 0 from fun α β => by
      simpa [noncompactPlus, noncompactMinus, compactLeft, compactRight,
        rightBlock_injective.eq_iff, leftBlock_injective.eq_iff, eq_comm] using hπ (leftBlock α.1)
        (rightBlock α.2) (rightBlock β.2) (leftBlock β.1),
      tp_map_sub_left, smul_sub, Finset.sum_sub_distrib]
    rw [neg_sub, sub_eq_add_neg, add_comm]
    congr 1
    · rw [← Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp_rw [← Finset.sum_neg_distrib, Fintype.sum_prod_type, show ∀ (i : Fin p) (r : Fin q) (j :
        Fin p), (∑ s : Fin q, -((2 : K)⁻¹ • TensorProduct.map (if r = s then compactLeft π i j else
        0) (gm (i, r) (j, s)))) = -(2 : K)⁻¹ • TensorProduct.map (compactLeft π i j) (gm (i, r) (j,
        r)) from fun i r j => by
          rw [sum_univ_single r _ fun s hsr => by simp [Ne.symm hsr]]
          simp only [ite_true]
          module]
      rw [Finset.smul_sum, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [spinLeft, ← Finset.smul_sum, ← tp_map_sum_right, TensorProduct.map_smul_right, smul_smul]
      exact congrArg (· • _) (by norm_num)
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, show ∀ (i : Fin p) (r : Fin q), (∑ j : Fin p, ∑ s : Fin q, (2
        : K)⁻¹ • TensorProduct.map (if i = j then compactRight π s r else 0) (gm (i, r) (j, s))) = ∑
        s : Fin q, (2 : K)⁻¹ • TensorProduct.map (compactRight π s r) (gm (i, r) (i, s)) from fun i
        r => by
            rw [sum_univ_single i _ fun j hji => by simp [Ne.symm hji]]
            simp]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [spinRight, ← Finset.smul_sum, ← tp_map_sum_right, TensorProduct.map_smul_right, smul_smul]
      exact congrArg (· • _) (by norm_num)
  change (∑ α, ∑ β, (2 : K)⁻¹ • TensorProduct.map (ep α β) (gp α β)) - _ = _
  rw [sub_eq_add_neg, hsymm, hskew, diagCasimirK_expand, spinCasimirK_eq_scalar, show ∀ c : K,
    TensorProduct.map (1 : Module.End K V) (algebraMap K (Module.End K (Finset (Fin p × Fin q) → K))
    c) = algebraMap K (Module.End K (V ⊗[K] (Finset (Fin p × Fin q) → K))) c from fun c => by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.map_smul_right, TensorProduct.map_one,
        Algebra.algebraMap_eq_smul_one],
    show algebraMap K (Module.End K (V ⊗[K] (Finset (Fin p × Fin q) → K))) (weightNormSq (rhoK K p
      q) - weightNormSq (rhoG K p q)) = -algebraMap K _ (weightNormSq (rhoG K p q) - weightNormSq
      (rhoK K p q)) by rw [← map_neg, neg_sub]]
  abel
/-- Diagonal compact Casimir eigenspace `(V ⊗_K S)_μ` for `k_Δ`-highest weight `μ`. -/
def isotypicSubspace (π : GlAction K p q V) (mu : Fin (p + q) → K) : Submodule K (V ⊗[K] (Finset
  (Fin p × Fin q) → K)) := LinearMap.ker (diagCasimirK π - algebraMap K _ (casimirScalarK K p q mu))
theorem mem_isotypicSubspace_iff (π : GlAction K p q V) (mu : Fin (p + q) → K) (ψ : V ⊗[K] (Finset
  (Fin p × Fin q) → K)) : ψ ∈ isotypicSubspace π mu ↔ diagCasimirK π ψ = casimirScalarK K p q mu • ψ
  := by
  simp [isotypicSubspace, LinearMap.mem_ker, sub_eq_zero, Module.algebraMap_end_apply]
theorem diracOp_sq_on_isotypic (π : GlAction K p q V) (hπ : IsGlLieRep π) (hc :
  IsCasimirEigen π) {mu : Fin (p + q) → K} {ψ : V ⊗[K] (Finset (Fin p × Fin q) → K)} (hψ : ψ ∈
  isotypicSubspace π mu) : (diracOp π * diracOp π) ψ = (weightNormSq (mu + rhoK K p q) -
  weightNormSq π.infChar) • ψ := by
  rw [diracOp_sq π hπ]
  have hG : TensorProduct.map (casimirG π) (1 : Module.End K (Finset (Fin p × Fin q) → K)) ψ =
    casimirScalarG K p q π.infChar • ψ := by
    rw [hc, Algebra.algebraMap_eq_smul_one, TensorProduct.map_smul_left, TensorProduct.map_one]
    rfl
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Module.algebraMap_end_apply, hG,
    (mem_isotypicSubspace_iff π mu ψ).mp hψ]
  rw [← neg_smul, ← add_smul, ← add_smul, diracScalar_combine]
end GlField
/-! ### Section 5: Unitary Forms, Parthasarathy's Dirac Inequality, Kernel, and Blattner Bound -/
/-- Symmetry, nonnegativity, and positive-definiteness of a real bilinear form `B` on `W`. -/
def IsPosDefForm {W : Type*} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop := (∀ x y,
  B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧ ∀ x, B x x = 0 → x = 0
/-- Formal self-adjointness `B (T x) y = B x (T y)` of `T` with respect to `B`. -/
def IsSelfAdjointEnd {W : Type*} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (T :
  Module.End ℝ W) : Prop := ∀ x y, B (T x) y = B x (T y)
/-- Real `u(p, q)` noncompact skew-adjointness `(E⁺_α)* = -E⁻_α` and `(E⁻_α)* = -E⁺_α`. -/
def IsSkewNoncompact {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (π
  : GlAction ℝ p q V) : Prop := ∀ α v w, B (noncompactPlus π α v) w = -B v (noncompactMinus π α w) ∧
  B (noncompactMinus π α v) w = -B v (noncompactPlus π α w)
/-- Weighted positive-definite spinor inner product `⟨ψ, φ⟩_S = ∑_I 2^{|I|} ψ(I) φ(I)`. -/
def spinInner (p q : ℕ) : (Finset (Fin p × Fin q) → ℝ) →ₗ[ℝ] (Finset (Fin p × Fin q) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ψ φ => ∑ I : Finset (Fin p × Fin q), (2 : ℝ) ^ I.card * ψ I * φ I) (fun _ _ _
  => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]) (fun _ _ _ => by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, ← Finset.mul_sum]) (fun _ _ _ =>
  by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]) (fun _ _ _ => by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, ← Finset.mul_sum])
theorem isPosDefForm_spinInner (p q : ℕ) : IsPosDefForm (spinInner p q) := by
  refine ⟨fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, fun ψ => Finset.sum_nonneg fun I _ =>
    by
      nlinarith [pow_pos (zero_lt_two' ℝ) I.card, mul_self_nonneg (ψ I)],
    fun ψ h0 => funext fun I => ?_⟩
  simp only [spinInner, LinearMap.mk₂_apply] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun J _ => by
    nlinarith [pow_pos (zero_lt_two' ℝ) J.card, mul_self_nonneg (ψ J)]).mp h0 I (Finset.mem_univ I)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℝ) ^ I.card * (ψ I * ψ I) = 0 by
    linarith)).resolve_left (ne_of_gt (pow_pos zero_lt_two I.card)))
theorem spinInner_gammaMinus_adj {p q : ℕ} (α : Fin p × Fin q) (ψ φ : Finset (Fin p × Fin q) → ℝ) :
  spinInner p q (gammaMinus ℝ α ψ) φ = -spinInner p q ψ (gammaPlus ℝ α φ) := by
  simp only [spinInner, gammaMinus, gammaPlus, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J => α ∈ J)]
  have hL2 : (∑ J ∈ Finset.univ.filter (fun J => ¬α ∈ J), (2 : ℝ) ^ J.card * (if α ∈ J then
    koszulSign ℝ J α * ψ (J.erase α) else 0) * φ J) = 0 := Finset.sum_eq_zero fun J hJ => by
    simp [(Finset.mem_filter.mp hJ).2]
  rw [hL2, add_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I => α ∈ I)]
  have hR1 : (∑ I ∈ Finset.univ.filter (fun I => α ∈ I), (2 : ℝ) ^ I.card * ψ I * (if α ∈ I then 0
    else -2 * koszulSign ℝ I α * φ (insert α I))) = 0 := Finset.sum_eq_zero fun I hI => by
    simp [(Finset.mem_filter.mp hI).2]
  rw [hR1, zero_add, ← Finset.sum_neg_distrib]
  refine (Finset.sum_bij (fun I _ => insert α I) (fun _ _ => by simp) (fun I₁ h1 I₂ h2 hEq => ?_)
    (fun J hJ => ⟨J.erase α, by simp, Finset.insert_erase (Finset.mem_filter.mp hJ).2⟩) fun I hI =>
    ?_).symm
  · simpa [Finset.erase_insert (Finset.mem_filter.mp h1).2, Finset.erase_insert
      (Finset.mem_filter.mp h2).2] using congrArg (·.erase α) hEq
  · have hnot := (Finset.mem_filter.mp hI).2
    simp only [hnot, ite_false, Finset.mem_insert_self α I, ite_true, Finset.erase_insert hnot,
      Finset.card_insert_of_notMem hnot, pow_succ, koszulSign_insert_self]
    ring
theorem spinInner_gammaPlus_adj {p q : ℕ} (α : Fin p × Fin q) (ψ φ : Finset (Fin p × Fin q) → ℝ) :
  spinInner p q (gammaPlus ℝ α ψ) φ = -spinInner p q ψ (gammaMinus ℝ α φ) := by
  have hsymm := (isPosDefForm_spinInner p q).1
  linarith [hsymm (gammaPlus ℝ α ψ) φ, spinInner_gammaMinus_adj α φ ψ, hsymm (gammaMinus ℝ α φ) ψ]
/-- Induced bilinear form `B ⊗ spinInner` on `V ⊗_ℝ S_{p, q}`. -/
def tensorInner {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (V
  ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ)) →ₗ[ℝ] (V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ)) →ₗ[ℝ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun v ψ => TensorProduct.lift (LinearMap.mk₂ ℝ (fun w φ => B
  v w * spinInner p q ψ φ) (fun _ _ _ => by simp [map_add, add_mul]) (fun _ _ _ => by
  simp only [map_smul, smul_eq_mul, mul_assoc]) (fun _ _ _ => by simp [map_add, mul_add]) (fun _ _ _
  => by simp only [map_smul, smul_eq_mul, mul_left_comm]))) (fun _ _ _ => TensorProduct.ext' fun _ _
  => by simp [map_add, add_mul]) (fun _ _ _ => TensorProduct.ext' fun _ _ => by
  simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul,
  smul_eq_mul, mul_assoc]) (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [map_add, mul_add])
  (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp only [LinearMap.smul_apply,
  TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul, smul_eq_mul, mul_left_comm]))
@[scoped simp] theorem tensorInner_tmul {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V
  →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) (ψ φ : Finset (Fin p × Fin q) → ℝ) : tensorInner B (v ⊗ₜ[ℝ] ψ) (w ⊗ₜ[ℝ]
  φ) = B v w * spinInner p q ψ φ := rfl
theorem isSelfAdjointEnd_diracOp {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V
  →ₗ[ℝ] ℝ) (π : GlAction ℝ p q V) (hskew : IsSkewNoncompact B π) : IsSelfAdjointEnd (tensorInner B)
  (diracOp π) := by
  suffices hmap : (tensorInner B).comp (diracOp π) = LinearMap.compl₂ (tensorInner B) (diracOp π)
    from fun x y => LinearMap.congr_fun (LinearMap.congr_fun hmap x) y
  refine TensorProduct.ext' fun v ψ => TensorProduct.ext' fun w φ => ?_
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, diracOp, LinearMap.sum_apply,
    LinearMap.add_apply, TensorProduct.map_tmul, map_sum, map_add, tensorInner_tmul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [(hskew α v w).1, (hskew α v w).2, spinInner_gammaMinus_adj, spinInner_gammaPlus_adj]
  ring
theorem selfAdjoint_sq_inner_eq {W : Type*} [AddCommGroup W] [Module ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {T
  : Module.End ℝ W} (hsa : IsSelfAdjointEnd B T) (x : W) : B ((T * T) x) x = B (T x) (T x) := hsa (T
  x) x
theorem selfAdjoint_ker_sq_eq_ker {W : Type*} [AddCommGroup W] [Module ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
  {T : Module.End ℝ W} (hpos : IsPosDefForm B) (hsa : IsSelfAdjointEnd B T) : LinearMap.ker (T * T)
  = LinearMap.ker T := Submodule.ext fun x => ⟨fun hTT => hpos.2.2 (T x) (by
      rw [← hsa (T x) x, show T (T x) = (T * T) x from rfl, LinearMap.mem_ker.mp hTT, map_zero,
        LinearMap.zero_apply]),
     fun hT => show T (T x) = 0 by rw [LinearMap.mem_ker.mp hT, map_zero]⟩
section UnitaryBounds
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (π : GlAction ℝ p q V) (hπ : IsGlLieRep
  π) (hc : IsCasimirEigen π) (B : (V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ)) →ₗ[ℝ] (V ⊗[ℝ] (Finset (Fin p
  × Fin q) → ℝ)) →ₗ[ℝ] ℝ) (hpos : IsPosDefForm B) (hsa : IsSelfAdjointEnd B (diracOp π))
include π hπ hc B hpos hsa
theorem dirac_inequality_sq {mu : Fin (p + q) → ℝ} {ψ : V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ)} (hψ : ψ
  ∈ isotypicSubspace π mu) (hne : ψ ≠ 0) : weightNormSq π.infChar ≤ weightNormSq (mu + rhoK ℝ p q)
  := by
  have hnn : 0 ≤ B ((diracOp π * diracOp π) ψ) ψ := by
    rw [selfAdjoint_sq_inner_eq hsa]
    exact hpos.2.1 (diracOp π ψ)
  rw [diracOp_sq_on_isotypic π hπ hc hψ, map_smul, LinearMap.smul_apply, smul_eq_mul] at hnn
  linarith [nonneg_of_mul_nonneg_left hnn (lt_of_le_of_ne (hpos.2.1 ψ) (fun hEq => hne (hpos.2.2 ψ
    hEq.symm)))]
theorem dirac_inequality_sqrt {mu : Fin (p + q) → ℝ} {ψ : V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ)} (hψ :
  ψ ∈ isotypicSubspace π mu) (hne : ψ ≠ 0) : Real.sqrt (weightNormSq π.infChar) ≤ Real.sqrt
  (weightNormSq (mu + rhoK ℝ p q)) := Real.sqrt_le_sqrt (dirac_inequality_sq π hπ hc B hpos hsa hψ
  hne)
theorem mem_ker_diracOp_isotypic_iff {mu : Fin (p + q) → ℝ} {ψ : V ⊗[ℝ] (Finset (Fin p × Fin q) →
  ℝ)} (hψ : ψ ∈ isotypicSubspace π mu) (hne : ψ ≠ 0) : diracOp π ψ = 0 ↔ weightNormSq (mu + rhoK ℝ p
  q) = weightNormSq π.infChar := by
  rw [← LinearMap.mem_ker, ← selfAdjoint_ker_sq_eq_ker hpos hsa, LinearMap.mem_ker,
    diracOp_sq_on_isotypic π hπ hc hψ, smul_eq_zero]
  exact ⟨fun h => sub_eq_zero.mp (h.resolve_right hne), fun h => Or.inl (sub_eq_zero.mpr h)⟩
theorem ker_diracOp_eq_sSup {ι : Type*} (hsaK : IsSelfAdjointEnd B (diagCasimirK π)) (M : Finset ι)
  (wt : ι → Fin (p + q) → ℝ) (hinj : Set.InjOn (fun i => casimirScalarK ℝ p q (wt i)) ↑M) (hspan : ∀
  ψ, ∃ f : ι → V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ), ψ = ∑ i ∈ M, f i ∧ ∀ i ∈ M, f i ∈
  isotypicSubspace π (wt i)) : LinearMap.ker (diracOp π) = sSup {P | ∃ i ∈ M, weightNormSq (wt i +
  rhoK ℝ p q) = weightNormSq π.infChar ∧ P = isotypicSubspace π (wt i)} := by
  classical
  let S : Set (Submodule ℝ (V ⊗[ℝ] (Finset (Fin p × Fin q) → ℝ))) := {P | ∃ i ∈ M, weightNormSq (wt
    i + rhoK ℝ p q) = weightNormSq π.infChar ∧ P = isotypicSubspace π (wt i)}
  change LinearMap.ker (diracOp π) = sSup S
  refine le_antisymm (fun ψ hker => ?_) (sSup_le ?_)
  · obtain ⟨f, rfl, hf⟩ := hspan ψ
    have horth : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → B (f i) (f j) = 0 := fun i hi j hj hij => by
      have h1 := hsaK (f i) (f j)
      rw [(mem_isotypicSubspace_iff π (wt i) (f i)).mp (hf i hi), (mem_isotypicSubspace_iff π (wt j)
        (f j)).mp (hf j hj), map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        at h1
      exact (mul_eq_zero.mp (show (casimirScalarK ℝ p q (wt i) - casimirScalarK ℝ p q (wt j)) * B (f
        i) (f j) = 0 by linarith)).resolve_left (sub_ne_zero.mpr fun hEq => hij (hinj hi hj hEq))
    have hD2 : ∑ i ∈ M, (diracOp π * diracOp π) (f i) = 0 := by
      rw [← map_sum]
      change diracOp π (diracOp π (∑ i ∈ M, f i)) = 0
      rw [LinearMap.mem_ker.mp hker, map_zero]
    refine Submodule.sum_mem _ fun j hj => ?_
    by_cases hEq : weightNormSq (wt j + rhoK ℝ p q) = weightNormSq π.infChar
    · exact le_sSup (show isotypicSubspace π (wt j) ∈ S from ⟨j, hj, hEq, rfl⟩) (hf j hj)
    · have hpair : B (∑ i ∈ M, (diracOp π * diracOp π) (f i)) (f j) = 0 := by
        rw [hD2, map_zero, LinearMap.zero_apply]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j (fun i hi hij => by
          rw [diracOp_sq_on_isotypic π hπ hc (hf i hi), map_smul, LinearMap.smul_apply, smul_eq_mul,
            horth i hi j hj hij, mul_zero])
        (fun hj' => False.elim (hj' hj)),
        diracOp_sq_on_isotypic π hπ hc (hf j hj), map_smul, LinearMap.smul_apply,
        smul_eq_mul] at hpair
      rw [hpos.2.2 (f j) ((mul_eq_zero.mp hpair).resolve_left (sub_ne_zero.mpr hEq))]
      exact Submodule.zero_mem _
  · rintro P ⟨_, _, hEq, rfl⟩ ψ hψ
    rw [← selfAdjoint_ker_sq_eq_ker hpos hsa, LinearMap.mem_ker, diracOp_sq_on_isotypic π hπ hc hψ,
      hEq, sub_self, zero_smul]
theorem blattner_bound_sq {nu : Fin (p + q) → ℝ} {I : Finset (Fin p × Fin q)} {w : Equiv.Perm (Fin
  (p + q))} (hw : spinWeight ℝ I = -weylAct w (rhoN ℝ p q)) {ψ : V ⊗[ℝ] (Finset (Fin p × Fin q) →
  ℝ)} (hψ : ψ ∈ isotypicSubspace π (nu + spinWeight ℝ I)) (hne : ψ ≠ 0) : weightNormSq π.infChar ≤
  weightNormSq (nu + rhoK ℝ p q - weylAct w (rhoN ℝ p q)) := by
  have hineq := dirac_inequality_sq π hπ hc B hpos hsa hψ hne
  rwa [show nu + spinWeight ℝ I + rhoK ℝ p q = nu + rhoK ℝ p q - weylAct w (rhoN ℝ p q) by
    rw [hw]
    abel] at hineq
theorem blattner_bound_sqrt {nu : Fin (p + q) → ℝ} {I : Finset (Fin p × Fin q)} {w : Equiv.Perm (Fin
  (p + q))} (hw : spinWeight ℝ I = -weylAct w (rhoN ℝ p q)) {ψ : V ⊗[ℝ] (Finset (Fin p × Fin q) →
  ℝ)} (hψ : ψ ∈ isotypicSubspace π (nu + spinWeight ℝ I)) (hne : ψ ≠ 0) : Real.sqrt (weightNormSq
  π.infChar) ≤ Real.sqrt (weightNormSq (nu + rhoK ℝ p q - weylAct w (rhoN ℝ p q))) :=
  Real.sqrt_le_sqrt (blattner_bound_sq π hπ hc B hpos hsa hw hψ hne)
end UnitaryBounds
/-! ### Section 6: Ground Producers, Holomorphic Discrete Series, and `U(1, 1)` Sharpness -/
/-- Elementary matrix operator `E_{a, b} ∈ End_K(Fin m → K)` mapping `v` to `v_b e_a`. -/
def elemEnd (K : Type*) [CommRing K] {m : ℕ} (a b : Fin m) : Module.End K (Fin m → K) := ⟨⟨fun v x
  => if x = a then v b else 0, fun _ _ => funext fun x => if h : x = a then (by simp [h]) else (by
  simp [h])⟩, fun _ _ => funext fun x => if h : x = a then (by simp [h]) else (by simp [h])⟩
theorem elemEnd_mul (K : Type*) [CommRing K] {m : ℕ} (a b c d : Fin m) : elemEnd K a b *
  elemEnd K c d = if b = c then elemEnd K a d else 0 := piEnd_ext fun v x =>
    show (if x = a then if b = c then v d else 0 else 0) = ((if b = c then elemEnd K a d else 0) v)
      x from
    if hbc : b = c then (by simp [hbc, elemEnd]) else (by simp [hbc])
private theorem elemEnd_lie (K : Type*) [CommRing K] {m : ℕ} (a b c d : Fin m) : elemEnd K a b *
  elemEnd K c d - elemEnd K c d * elemEnd K a b = (if b = c then elemEnd K a d else 0) - if d = a
  then elemEnd K c b else 0 := by
  rw [elemEnd_mul, elemEnd_mul]
private theorem sum_elemEnd_mul (K : Type*) [CommRing K] (m : ℕ) : (∑ a : Fin m, ∑ b : Fin m,
  elemEnd K a b * elemEnd K b a) = algebraMap K (Module.End K (Fin m → K)) (m : K) := by
  simp_rw [elemEnd_mul, ite_true]
  refine piEnd_ext fun v x => ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.algebraMap_end_apply, Pi.smul_apply,
    smul_eq_mul, elemEnd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_univ_single x _ fun a hax => by simp [Ne.symm hax]]
  simp
/-- Ground producer 1: standard `2`-dimensional representation of `u(1, 1)` on `Fin 2 → ℝ`. -/
noncomputable def stdActU11 : GlAction ℝ 1 1 (Fin 2 → ℝ) := ⟨elemEnd ℝ, fun i => if i.1 = 0 then (3
  / 2 : ℝ) else (-1 / 2 : ℝ)⟩
/-- Ground producer 2: standard `3`-dimensional representation of `u(2, 1)` on `Fin 3 → ℝ`. -/
noncomputable def stdActU21 : GlAction ℝ 2 1 (Fin 3 → ℝ) := ⟨elemEnd ℝ, fun i => if i.1 = 0 then 2
  else if i.1 = 1 then 0 else -1⟩
theorem isGlLieRep_stdActU11 : IsGlLieRep stdActU11 := fun a b c d => elemEnd_lie ℝ a b c d
theorem isGlLieRep_stdActU21 : IsGlLieRep stdActU21 := fun a b c d => elemEnd_lie ℝ a b c d
private theorem rhoK_one_one : rhoK ℝ 1 1 = 0 := by
  simp [rhoK, show posRootsK 1 1 = ∅ from Finset.ext fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => by
    simp only [posRootsK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    omega]
private theorem leftBlock_u11 (i) : leftBlock (p := 1) (q := 1) i = 0 := Fin.ext (Nat.lt_one_iff.mp
  i.2)
private theorem rightBlock_u11 (r) : rightBlock (p := 1) (q := 1) r = 1 := Fin.ext (congrArg (1 + ·)
  (Nat.lt_one_iff.mp r.2))
theorem isCasimirEigen_stdActU11 : IsCasimirEigen stdActU11 := by
  rw [IsCasimirEigen, casimirG, stdActU11, sum_elemEnd_mul ℝ 2]
  refine congrArg _ ?_
  rw [casimirScalarG, weightNormSq_rhoG_eq_add, rhoK_one_one, weightNormSq_zero, zero_add,
    weightNormSq_rhoN, weightNormSq, weightDot, Fin.sum_univ_two]
  norm_num
theorem isCasimirEigen_stdActU21 : IsCasimirEigen stdActU21 := by
  rw [IsCasimirEigen, casimirG, stdActU21, sum_elemEnd_mul ℝ 3]
  refine congrArg _ ?_
  have hK : posRootsK 2 1 = {(⟨0, by decide⟩, ⟨1, by decide⟩)} := Finset.ext fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    => by
      simp only [posRootsK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.ext_iff, Fin.ext_iff]
      omega
  rw [casimirScalarG, weightNormSq_rhoG_eq_add, show weightNormSq (rhoK ℝ 2 1) = 1 / 2 by
      rw [rhoK, hK, Finset.sum_singleton, weightNormSq, weightDot, Fin.sum_univ_three]
      norm_num [rootVec, basisWeight],
    weightNormSq_rhoN, weightNormSq, weightDot, Fin.sum_univ_three]
  norm_num
/-- Operators on `ℕ →₀ ℝ` realizing the lowest holomorphic discrete series of `u(1, 1)`. -/
noncomputable def discOpU11 (a b : Fin 2) : Module.End ℝ (ℕ →₀ ℝ) := Finsupp.lsum ℝ fun n : ℕ =>
  LinearMap.toSpanSingleton ℝ (ℕ →₀ ℝ) (if a.1 = 0 ∧ b.1 = 0 then Finsupp.single n (-((n : ℝ) + 1))
     else if a.1 = 1 ∧ b.1 = 1 then Finsupp.single n ((n : ℝ) + 1)
     else if a.1 = 0 ∧ b.1 = 1 then Nat.casesOn n 0 fun k => Finsupp.single k (-((k : ℝ) + 2))
     else Finsupp.single (n + 1) ((n : ℝ) + 1))
/-- Ground producer 3: infinite-dimensional holomorphic discrete series `(g, K)`-module of `u(1, 1)`
on `ℕ →₀ ℝ` with Harish-Chandra parameter `λ = (-1/2, 1/2)`. -/
noncomputable def discSeriesU11 : GlAction ℝ 1 1 (ℕ →₀ ℝ) := ⟨discOpU11, fun i => if i.1 = 0 then
  (-1 / 2 : ℝ) else (1 / 2 : ℝ)⟩
theorem discOpU11_zero_zero (n : ℕ) (c : ℝ) : discOpU11 0 0 (Finsupp.single n c) = Finsupp.single n
  (-((n : ℝ) + 1) * c) := by
  simp only [discOpU11, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.val_zero,
    and_self, ite_true, Finsupp.smul_single, smul_eq_mul]
  exact congrArg (Finsupp.single n) (by ring)
private theorem discOp_11 (n : ℕ) (c : ℝ) : discOpU11 1 1 (Finsupp.single n c) = Finsupp.single n
  (((n : ℝ) + 1) * c) := by
  simp only [discOpU11, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.val_one,
    one_ne_zero, ite_false, and_self, ite_true, Finsupp.smul_single, smul_eq_mul]
  exact congrArg (Finsupp.single n) (by ring)
private theorem discOp_10 (n : ℕ) (c : ℝ) : discOpU11 1 0 (Finsupp.single n c) = Finsupp.single (n +
  1) (((n : ℝ) + 1) * c) := by
  simp only [discOpU11, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.val_one,
    Fin.val_zero, one_ne_zero, zero_ne_one, false_and, true_and, ite_false, Finsupp.smul_single,
    smul_eq_mul]
  exact congrArg (Finsupp.single (n + 1)) (by ring)
private theorem discOp_01_zero (c : ℝ) : discOpU11 0 1 (Finsupp.single 0 c) = 0 := by
  simp [discOpU11]
private theorem discOp_01_succ (k : ℕ) (c : ℝ) : discOpU11 0 1 (Finsupp.single (k + 1) c) =
  Finsupp.single k (-((k : ℝ) + 2) * c) := by
  simp only [discOpU11, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Fin.val_zero,
    Fin.val_one, zero_ne_one, one_ne_zero, false_and, true_and, ite_false, ite_true,
    Finsupp.smul_single, smul_eq_mul]
  exact congrArg (Finsupp.single k) (by ring)
private theorem lie_rel_swap {a b c d : Fin 2} (h : discOpU11 a b * discOpU11 c d - discOpU11 c d *
  discOpU11 a b = (if b = c then discOpU11 a d else 0) - if d = a then discOpU11 c b else 0) :
  discOpU11 c d * discOpU11 a b - discOpU11 a b * discOpU11 c d = (if d = a then discOpU11 c b else
  0) - if b = c then discOpU11 a d else 0 := by
  rw [show discOpU11 c d * discOpU11 a b - discOpU11 a b * discOpU11 c d = -(discOpU11 a b *
    discOpU11 c d - discOpU11 c d * discOpU11 a b) by abel, h]
  simp only [eq_comm]
  abel
private theorem finsupp_end_ext {f g : Module.End ℝ (ℕ →₀ ℝ)} (h : ∀ n, f (Finsupp.single n 1) = g
  (Finsupp.single n 1)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)
private theorem finsupp_bilin_ext {B C : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ} (h : ∀ n m, B
  (Finsupp.single n 1) (Finsupp.single m 1) = C (Finsupp.single n 1) (Finsupp.single m 1)) : B = C
  := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (Finsupp.lhom_ext' fun m => LinearMap.ext_ring (h
  n m))
theorem isGlLieRep_discSeriesU11 : IsGlLieRep discSeriesU11 := by
  have mk_ext {a b c d : Fin 2} (h : ∀ n, discOpU11 a b (discOpU11 c d (Finsupp.single n 1)) -
    discOpU11 c d (discOpU11 a b (Finsupp.single n 1)) = ((if b = c then discOpU11 a d else 0) - if
    d = a then discOpU11 c b else 0) (Finsupp.single n 1)) : discOpU11 a b * discOpU11 c d -
    discOpU11 c d * discOpU11 a b = (if b = c then discOpU11 a d else 0) - if d = a then discOpU11 c
    b else 0 := finsupp_end_ext h
  have h00_01 := mk_ext (a := 0) (b := 0) (c := 0) (d := 1) fun n => by
    change discOpU11 0 0 (discOpU11 0 1 _) - discOpU11 0 1 (discOpU11 0 0 _) = discOpU11 0 1 _ - 0
    rw [sub_zero]
    refine Nat.casesOn n (by simp [discOp_01_zero, discOpU11_zero_zero]) fun k => ?_
    simp only [discOp_01_succ, discOpU11_zero_zero, ← Finsupp.single_sub, Nat.cast_succ]
    exact congrArg (Finsupp.single k) (by ring)
  have h00_10 := mk_ext (a := 0) (b := 0) (c := 1) (d := 0) fun n => by
    change discOpU11 0 0 (discOpU11 1 0 _) - discOpU11 1 0 (discOpU11 0 0 _) = 0 - discOpU11 1 0 _
    rw [zero_sub]
    simp only [discOp_10, discOpU11_zero_zero, ← Finsupp.single_sub, ← Finsupp.single_neg,
      Nat.cast_add, Nat.cast_one]
    exact congrArg (Finsupp.single (n + 1)) (by ring)
  have h00_11 := mk_ext (a := 0) (b := 0) (c := 1) (d := 1) fun n => by
    change discOpU11 0 0 (discOpU11 1 1 _) - discOpU11 1 1 (discOpU11 0 0 _) = 0 - 0
    rw [sub_self, discOp_11, discOpU11_zero_zero, discOpU11_zero_zero, discOp_11, ←
      Finsupp.single_sub]
    convert Finsupp.single_zero n
    ring
  have h01_10 := mk_ext (a := 0) (b := 1) (c := 1) (d := 0) fun n => by
    change discOpU11 0 1 (discOpU11 1 0 _) - discOpU11 1 0 (discOpU11 0 1 _) = discOpU11 0 0 _ -
      discOpU11 1 1 _
    refine Nat.casesOn n (by
      simp only [discOp_10, discOp_01_zero, map_zero, sub_zero, discOp_01_succ, discOpU11_zero_zero,
        discOp_11, ← Finsupp.single_sub, Nat.cast_zero]
      exact congrArg (Finsupp.single 0) (by norm_num)) fun k => ?_
    simp only [discOp_10, discOp_01_succ, discOpU11_zero_zero, discOp_11, ← Finsupp.single_sub,
      Nat.cast_succ]
    exact congrArg (Finsupp.single (k + 1)) (by ring)
  have h01_11 := mk_ext (a := 0) (b := 1) (c := 1) (d := 1) fun n => by
    change discOpU11 0 1 (discOpU11 1 1 _) - discOpU11 1 1 (discOpU11 0 1 _) = discOpU11 0 1 _ - 0
    rw [sub_zero]
    refine Nat.casesOn n (by simp [discOp_01_zero, discOp_11]) fun k => ?_
    simp only [discOp_01_succ, discOp_11, ← Finsupp.single_sub, Nat.cast_succ]
    exact congrArg (Finsupp.single k) (by ring)
  have h10_11 := mk_ext (a := 1) (b := 0) (c := 1) (d := 1) fun n => by
    change discOpU11 1 0 (discOpU11 1 1 _) - discOpU11 1 1 (discOpU11 1 0 _) = 0 - discOpU11 1 0 _
    rw [zero_sub]
    simp only [discOp_10, discOp_11, ← Finsupp.single_sub, ← Finsupp.single_neg, Nat.cast_add,
      Nat.cast_one]
    exact congrArg (Finsupp.single (n + 1)) (by ring)
  have hdiag (x y : Fin 2) : discOpU11 x y * discOpU11 x y - discOpU11 x y * discOpU11 x y = (if y =
    x then discOpU11 x y else 0) - if y = x then discOpU11 x y else 0 := by abel
  have hfin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (x : Fin 2) : P x := by
    fin_cases x
    · exact h0
    · exact h1
  refine hfin2 _ (hfin2 _ (hfin2 _ (hfin2 _ (hdiag 0 0) h00_01) (hfin2 _ h00_10 h00_11)) (hfin2 _
    (hfin2 _ (lie_rel_swap h00_01) (hdiag 0 1)) (hfin2 _ h01_10 h01_11))) (hfin2 _ (hfin2 _ (hfin2 _
    (lie_rel_swap h00_10) (lie_rel_swap h01_10)) (hfin2 _ (hdiag 1 0) h10_11)) (hfin2 _ (hfin2 _
    (lie_rel_swap h00_11) (lie_rel_swap h01_11)) (hfin2 _ (lie_rel_swap h10_11) (hdiag 1 1))))
theorem isCasimirEigen_discSeriesU11 : IsCasimirEigen discSeriesU11 := by
  rw [IsCasimirEigen, show casimirScalarG ℝ 1 1 discSeriesU11.infChar = 0 by
    rw [casimirScalarG, weightNormSq_rhoG_eq_add, rhoK_one_one, weightNormSq_zero, zero_add,
      weightNormSq_rhoN, weightNormSq, weightDot, discSeriesU11, Fin.sum_univ_two]
    norm_num, map_zero]
  refine finsupp_end_ext fun n => ?_
  rw [casimirG, discSeriesU11, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [LinearMap.add_apply, LinearMap.zero_apply]
  change discOpU11 0 0 (discOpU11 0 0 _) + discOpU11 0 1 (discOpU11 1 0 _) + (discOpU11 1 0
    (discOpU11 0 1 _) + discOpU11 1 1 (discOpU11 1 1 _)) = 0
  refine Nat.casesOn n (by
    rw [discOpU11_zero_zero, discOpU11_zero_zero, discOp_10, discOp_01_succ, discOp_01_zero,
      map_zero, zero_add, discOp_11, discOp_11, ← Finsupp.single_add, ← Finsupp.single_add]
    convert Finsupp.single_zero 0
    norm_num) fun k => by
    rw [discOpU11_zero_zero, discOpU11_zero_zero, discOp_10, discOp_01_succ, discOp_01_succ,
      discOp_10, discOp_11, discOp_11, ← Finsupp.single_add, ← Finsupp.single_add, ←
      Finsupp.single_add]
    convert Finsupp.single_zero (k + 1)
    simp only [Nat.cast_succ]
    ring
/-- Unitary discrete-series inner product `⟨f, g⟩ = ∑_n (n + 1) f(n) g(n)` on `ℕ →₀ ℝ`. -/
noncomputable def discInnerU11 : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ fun n : ℕ =>
    LinearMap.toSpanSingleton ℝ ((ℕ →₀ ℝ) →ₗ[ℝ] ℝ) (((n : ℝ) + 1) • Finsupp.lapply n)
theorem isPosDefForm_discInnerU11 : IsPosDefForm discInnerU11 := by
  have hev (f g : ℕ →₀ ℝ) : discInnerU11 f g = f.sum fun n x => ((n : ℝ) + 1) * x * g n := by
    simp only [discInnerU11, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨?_, fun f => ?_, fun f h0 => ?_⟩
  · suffices h : discInnerU11 = discInnerU11.flip from fun f g => LinearMap.congr_fun
      (LinearMap.congr_fun h f) g
    refine finsupp_bilin_ext fun n m => ?_
    simp only [LinearMap.flip_apply, discInnerU11, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, LinearMap.smul_apply, Finsupp.lapply_apply,
      smul_eq_mul, Finsupp.single_apply]
    exact if hmn : n = m then (hmn ▸ by ring) else (by simp [hmn, Ne.symm hmn])
  · rw [hev]
    exact Finset.sum_nonneg fun n _ => by
      nlinarith [Nat.cast_add_one_pos (α := ℝ) n, mul_self_nonneg (f n)]
  · rw [hev] at h0
    ext n
    by_cases hmem : n ∈ f.support
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        nlinarith [Nat.cast_add_one_pos (α := ℝ) k, mul_self_nonneg (f k)]).mp h0 n hmem
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp (show ((n : ℝ) + 1) * (f n * f n) = 0 by
        linarith)).resolve_left (ne_of_gt (Nat.cast_add_one_pos (α := ℝ) n)))
    · rwa [Finsupp.mem_support_iff, not_not] at hmem
theorem isSkewNoncompact_discSeriesU11 : IsSkewNoncompact discInnerU11 discSeriesU11 := by
  have h1 : discInnerU11.comp (noncompactPlus discSeriesU11 (0, 0)) = -LinearMap.compl₂ discInnerU11
    (noncompactMinus discSeriesU11 (0, 0)) := finsupp_bilin_ext fun n m => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.compl₂_apply, noncompactPlus,
        noncompactMinus, discSeriesU11, leftBlock_u11, rightBlock_u11]
      refine Nat.casesOn n (by simp [discOp_01_zero, discOp_10, discInnerU11]) fun k => ?_
      rw [discOp_01_succ, discOp_10]
      simp only [discInnerU11, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply,
        Nat.cast_succ]
      by_cases hkm : k = m
      · simp only [hkm, ite_true]
        ring
      · simp [Ne.symm hkm]
  intro α f g
  rw [show α = (0, 0) from Prod.ext (Fin.ext (Nat.lt_one_iff.mp α.1.2)) (Fin.ext (Nat.lt_one_iff.mp
    α.2.2))]
  have hf1 (u v) : discInnerU11 (noncompactPlus discSeriesU11 (0, 0) u) v = -discInnerU11 u
    (noncompactMinus discSeriesU11 (0, 0) v) := LinearMap.congr_fun (LinearMap.congr_fun h1 u) v
  have hsymm := isPosDefForm_discInnerU11.1
  refine ⟨hf1 f g, ?_⟩
  linarith [hsymm (noncompactMinus discSeriesU11 (0, 0) f) g, hsymm f (noncompactPlus discSeriesU11
    (0, 0) g), hf1 g f]
theorem isSelfAdjointEnd_dirac_discU11 : IsSelfAdjointEnd (tensorInner discInnerU11) (diracOp
  discSeriesU11) := isSelfAdjointEnd_diracOp discInnerU11 discSeriesU11
  isSkewNoncompact_discSeriesU11
theorem diracOp_discU11_lowest : diracOp discSeriesU11 ((Finsupp.single 0 (1 : ℝ)) ⊗ₜ[ℝ] spinBasis ℝ
  ∅) = 0 := by
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun α _ => ?_)
  simp only [LinearMap.add_apply, TensorProduct.map_tmul]
  rw [show noncompactPlus discSeriesU11 α (Finsupp.single 0 (1 : ℝ)) = 0 by
      rw [noncompactPlus, discSeriesU11, leftBlock_u11, rightBlock_u11, discOp_01_zero],
    show gammaPlus ℝ α (spinBasis ℝ ∅) = 0 from funext fun J =>
      if hJ : α ∈ J then (by simp [gammaPlus, hJ]) else (by simp [gammaPlus, spinBasis, hJ]),
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
/-- Standard Euclidean bilinear form `v_0 w_0 + v_1 w_1` on `Fin 2 → ℝ`. -/
noncomputable def euclidFormU11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w
  => v 0 * w 0 + v 1 * w 1) (fun u v w => show (u 0 + v 0) * w 0 + (u 1 + v 1) * w 1 = _ by ring)
  (fun c u w => show c * u 0 * w 0 + c * u 1 * w 1 = c * _ by ring) (fun v w u => show v 0 * (w 0 +
  u 0) + v 1 * (w 1 + u 1) = _ by ring) (fun c v w => show v 0 * (c * w 0) + v 1 * (c * w 1) = c * _
  by ring)
/-- Indefinite signature-`(1, 1)` invariant bilinear form `v_0 w_0 - v_1 w_1` on `Fin 2 → ℝ`. -/
noncomputable def indefFormU11 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w
  => v 0 * w 0 - v 1 * w 1) (fun u v w => show (u 0 + v 0) * w 0 - (u 1 + v 1) * w 1 = _ by ring)
  (fun c u w => show c * u 0 * w 0 - c * u 1 * w 1 = c * _ by ring) (fun v w u => show v 0 * (w 0 +
  u 0) - v 1 * (w 1 + u 1) = _ by ring) (fun c v w => show v 0 * (c * w 0) - v 1 * (c * w 1) = c * _
  by ring)
theorem isPosDefForm_euclidU11 : IsPosDefForm euclidFormU11 := by
  refine ⟨fun v w => show v 0 * w 0 + v 1 * w 1 = w 0 * v 0 + w 1 * v 1 by ring, fun v => add_nonneg
    (mul_self_nonneg (v 0)) (mul_self_nonneg (v 1)), fun v h0 => funext fun i => ?_⟩
  change v 0 * v 0 + v 1 * v 1 = 0 at h0
  have h00 := mul_self_nonneg (v 0)
  have h11 := mul_self_nonneg (v 1)
  fin_cases i
  · exact mul_self_eq_zero.mp (show v 0 * v 0 = 0 by linarith)
  · exact mul_self_eq_zero.mp (show v 1 * v 1 = 0 by linarith)
theorem not_isPosDefForm_indefU11 : ¬IsPosDefForm indefFormU11 := fun hpos => by
  have hnn := hpos.2.1 (basisWeight ℝ 1)
  simp only [indefFormU11, basisWeight, LinearMap.mk₂_apply, zero_ne_one, ite_false, ite_true]
    at hnn
  linarith
theorem isSkewNoncompact_indefU11 : IsSkewNoncompact indefFormU11 stdActU11 := fun α v w => by
  simp only [noncompactPlus, noncompactMinus, stdActU11, indefFormU11, elemEnd, leftBlock_u11,
    rightBlock_u11, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ite_true, one_ne_zero,
    zero_ne_one, ite_false]
  exact ⟨by ring, by ring⟩
theorem not_isSkewNoncompact_euclidU11 : ¬IsSkewNoncompact euclidFormU11 stdActU11 := fun hskew =>
  by
  have h := (hskew (0, 0) (basisWeight ℝ 1) (basisWeight ℝ 0)).1
  simp only [noncompactPlus, noncompactMinus, stdActU11, euclidFormU11, elemEnd, basisWeight,
    leftBlock_u11, rightBlock_u11, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ite_true,
    one_ne_zero, zero_ne_one, ite_false] at h
  linarith
theorem not_isGlLieRep_scaledU11 : ¬IsGlLieRep (⟨fun a b => (2 : ℝ) • elemEnd ℝ a b, 0⟩ : GlAction ℝ
  1 1 (Fin 2 → ℝ)) := fun hlie => by
    have h := congrFun (LinearMap.congr_fun (hlie 0 1 1 0) (basisWeight ℝ 0)) 0
    simp [elemEnd, basisWeight] at h
theorem not_isCasimirEigen_zeroCharU11 : ¬IsCasimirEigen (⟨elemEnd ℝ, 0⟩ : GlAction ℝ 1 1 (Fin 2 →
  ℝ)) := fun hc => by
  rw [IsCasimirEigen, casimirG, sum_elemEnd_mul ℝ 2] at hc
  have hv := congrFun (LinearMap.congr_fun hc (basisWeight ℝ 0)) 0
  simp only [Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, basisWeight, ite_true,
    mul_one] at hv
  rw [casimirScalarG, weightNormSq_zero, weightNormSq_rhoG_eq_add, rhoK_one_one, weightNormSq_zero,
    zero_add, weightNormSq_rhoN] at hv
  norm_num at hv
private theorem psiU11_mem_isotypic : ((basisWeight ℝ (0 : Fin 2)) ⊗ₜ[ℝ] spinBasis ℝ Finset.univ) ∈
  isotypicSubspace stdActU11 (fun _ => (1 / 2 : ℝ)) := by
  rw [mem_isotypicSubspace_iff, show casimirScalarK ℝ 1 1 (fun _ => (1 / 2 : ℝ)) = 1 / 2 by
    rw [casimirScalarK, rhoK_one_one, add_zero, weightNormSq_zero, sub_zero, weightNormSq,
      weightDot, Fin.sum_univ_two]
    norm_num]
  let ψ₀ := (basisWeight ℝ (0 : Fin 2)) ⊗ₜ[ℝ] spinBasis ℝ (p := 1) (q := 1) Finset.univ
  have hsL : spinLeft ℝ (p := 1) (q := 1) 0 0 (spinBasis ℝ Finset.univ) = (-1 / 2 : ℝ) • spinBasis ℝ
    Finset.univ := by
    rw [spinLeft_diag_spinBasis, spinWeight_univ, Pi.neg_apply, leftBlock_u11, rhoN_apply]
    norm_num
  have hsR : spinRight ℝ (p := 1) (q := 1) 0 0 (spinBasis ℝ Finset.univ) = (1 / 2 : ℝ) • spinBasis ℝ
    Finset.univ := by
    rw [spinRight_diag_spinBasis, spinWeight_univ, Pi.neg_apply, rightBlock_u11, rhoN_apply]
    norm_num
  have hDL : diagLeft stdActU11 0 0 ψ₀ = (1 / 2 : ℝ) • ψ₀ := by
    rw [show ψ₀ = _ from rfl, diagLeft_tmul, show compactLeft stdActU11 0 0 (basisWeight ℝ 0) =
      basisWeight ℝ 0 from funext fun _ => by simp [compactLeft, stdActU11, elemEnd, basisWeight,
      leftBlock_u11], hsL, TensorProduct.tmul_smul]
    module
  have hDR : diagRight stdActU11 0 0 ψ₀ = (1 / 2 : ℝ) • ψ₀ := by
    rw [show ψ₀ = _ from rfl, diagRight_tmul, show compactRight stdActU11 0 0 (basisWeight ℝ 0) = 0
      from funext fun _ => by simp [compactRight, stdActU11, elemEnd, basisWeight, rightBlock_u11],
      hsR, TensorProduct.zero_tmul, TensorProduct.tmul_smul, zero_add]
  rw [diagCasimirK, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    LinearMap.add_apply]
  change diagLeft stdActU11 0 0 (diagLeft stdActU11 0 0 ψ₀) + diagRight stdActU11 0 0 (diagRight
    stdActU11 0 0 ψ₀) = (1 / 2 : ℝ) • ψ₀
  rw [hDL, map_smul, hDL, hDR, map_smul, hDR, smul_smul]
  module
theorem no_posDef_selfAdjoint_U11 {B} (hpos : IsPosDefForm B) : ¬IsSelfAdjointEnd B (diracOp
  stdActU11) := fun hsa => by
  let ψ := (basisWeight ℝ (0 : Fin 2)) ⊗ₜ[ℝ] spinBasis ℝ (p := 1) (q := 1) Finset.univ
  have hne : ψ ≠ 0 := fun h0 => by
    have hval : tensorInner euclidFormU11 ψ ψ = 0 := by simp [h0]
    rw [tensorInner_tmul, spinInner, LinearMap.mk₂_apply, sum_univ_single Finset.univ _ fun I hI =>
      by simp [spinBasis, hI]] at hval
    norm_num [euclidFormU11, basisWeight, spinBasis] at hval
  have hineq := dirac_inequality_sq stdActU11 isGlLieRep_stdActU11 isCasimirEigen_stdActU11 B hpos
    hsa psiU11_mem_isotypic hne
  rw [rhoK_one_one, add_zero, weightNormSq, weightDot, weightNormSq, weightDot, stdActU11,
    Fin.sum_univ_two, Fin.sum_univ_two] at hineq
  norm_num at hineq
theorem not_isSelfAdjointEnd_euclidU11 : ¬IsSelfAdjointEnd euclidFormU11 (elemEnd ℝ 0 1) := fun hsa
  => by
    have h := hsa (basisWeight ℝ 1) (basisWeight ℝ 0)
    simp [euclidFormU11, elemEnd, basisWeight] at h
end RepresentationTheory.RealReductive.ParthasarathyCasimir
