module

public import PaperLib.Algebra.ClusterAlgebra.Generalized
public import PaperLib.Algebra.ClusterAlgebra.IceCluster
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Ice Cluster Seeds, Regular Pullbacks, Almost-Cluster 2-Cycles, and Log-Canonicality

Generalized cluster seeds along `row : K ↪ I` (without assuming palindromic strings), generalized
ice matrix and seed mutation, regular pullbacks and $y$-variable invariance, almost-cluster 2-cycle
mutation, upper cluster algebras, log-canonical brackets, and concrete 0-axiom witnesses.
-/

public section
open Matrix
namespace ClusterAlgebra

private lemma pi_fin_heq {K F : Type*} {d₁ d₂ : K → ℕ} (hd : d₁ = d₂)
    {f : (k : K) → Fin (d₁ k + 1) → F} {g : (k : K) → Fin (d₂ k + 1) → F}
    (h : ∀ k (r₁ : Fin (d₁ k + 1)) (r₂ : Fin (d₂ k + 1)), r₁.1 = r₂.1 → f k r₁ = g k r₂) :
    f ≍ g := by subst hd; exact heq_of_eq (funext₂ fun k r ↦ h k r r rfl)

/-! ### 1. Generalized Ice Seeds and String Reversal -/

/-- A labeled *generalized ice cluster seed* along `row : K ↪ I` (not assumed palindromic). -/
@[ext] structure GeneralizedIceSeed (I K F : Type*) (row : K ↪ I) where
  /-- Tuple of mutable and frozen variables indexed by `I`. -/ x : I → F
  /-- Extended integer exchange matrix with rows `I` and mutable columns `K`. -/ B : Matrix I K ℤ
  /-- Multiplicity degree $d_k \in \mathbb{N}$ at each mutable index `k`. -/ d : K → ℕ
  /-- Generalized exchange coefficient strings $p_{k, r} \in F$. -/ p : (k : K) → Fin (d k + 1) → F

namespace GeneralizedIceSeed
variable {I K F F' : Type*} {row : K ↪ I} (s : GeneralizedIceSeed I K F row)
/-- Forget multiplicity degrees and exchange strings to obtain an `IceSeed`. -/
def toIceSeed : IceSeed I K F row := ⟨s.x, s.B⟩
theorem toIceSeed_def : s.toIceSeed = ⟨s.x, s.B⟩ := by rfl
@[simp, grind =] theorem toIceSeed_x : s.toIceSeed.x = s.x := by rfl
@[simp, grind =] theorem toIceSeed_B : s.toIceSeed.B = s.B := by rfl
/-- Push a `GeneralizedIceSeed` forward along a ring homomorphism `φ : F →+* F'`. -/
def map [CommSemiring F] [CommSemiring F'] (φ : F →+* F') : GeneralizedIceSeed I K F' row :=
  ⟨φ ∘ s.x, s.B, s.d, fun k ↦ φ ∘ s.p k⟩
variable [CommSemiring F] [CommSemiring F'] (φ : F →+* F')
theorem map_def : s.map φ = ⟨φ ∘ s.x, s.B, s.d, fun k ↦ φ ∘ s.p k⟩ := by rfl
@[simp, grind =] theorem map_x : (s.map φ).x = φ ∘ s.x := by rfl
@[simp, grind =] theorem map_B : (s.map φ).B = s.B := by rfl
@[simp, grind =] theorem map_d : (s.map φ).d = s.d := by rfl
theorem map_p (k : K) : (s.map φ).p k ≍ φ ∘ s.p k := by exact HEq.rfl
@[simp, grind =] theorem map_p_apply (k : K) (r : Fin ((s.map φ).d k + 1)) :
    (s.map φ).p k r = φ (s.p k (r.cast (by rw [map_d]))) := by rfl
end GeneralizedIceSeed

/-- Positive multiplicity condition `0 < d k` for every mutable index `k`. -/
def IsPositiveMult {K : Type*} (d : K → ℕ) : Prop := ∀ k : K, 0 < d k
theorem isPositiveMult_def {K : Type*} (d : K → ℕ) : IsPositiveMult d = ∀ k, 0 < d k := by rfl
@[simp, grind =] theorem isPositiveMult_iff {K : Type*} {d : K → ℕ} :
    IsPositiveMult d ↔ ∀ k, 0 < d k := Iff.rfl

section EndpointAndString
variable {K F : Type*}
section
variable [One F] (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → F)
/-- Endpoint normalization `p k 0 = 1` and `p k d_k = 1` (without assuming palindromy). -/
def IsEndpointNormalized : Prop := ∀ k : K, p k 0 = 1 ∧ p k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1
theorem isEndpointNormalized_def : IsEndpointNormalized d p =
    ∀ k : K, p k 0 = 1 ∧ p k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1 := by rfl
@[simp, grind =] theorem isEndpointNormalized_iff : IsEndpointNormalized d p ↔
    ∀ k : K, p k 0 = 1 ∧ p k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1 := Iff.rfl
end
variable {d₀ : ℕ} (s : Fin (d₀ + 1) → F)
/-- Reverse a generalized exchange coefficient string `s : Fin (d₀ + 1) → F` via `Fin.rev`. -/
def reverseString : Fin (d₀ + 1) → F := fun r ↦ s r.rev
theorem reverseString_def : reverseString s = fun r ↦ s r.rev := by rfl
@[simp, grind =] theorem reverseString_apply (r : Fin (d₀ + 1)) :
    reverseString s r = s r.rev := by rfl
@[simp, grind =] theorem reverseString_reverseString : reverseString (reverseString s) = s := by
  ext r; simp
theorem reverseString_endpointNormalized [One F] {s : Fin (d₀ + 1) → F} (h0 : s 0 = 1)
    (hd : s ⟨d₀, Nat.lt_succ_self d₀⟩ = 1) :
    reverseString s 0 = 1 ∧ reverseString s ⟨d₀, Nat.lt_succ_self d₀⟩ = 1 :=
  ⟨by rwa [reverseString_apply, show (0 : Fin (d₀ + 1)).rev = ⟨d₀, _⟩ from Fin.ext (by simp)],
   by rwa [reverseString_apply, show (⟨d₀, _⟩ : Fin (d₀ + 1)).rev = 0 from Fin.ext (by simp)]⟩
variable [DecidableEq K] (d : K → ℕ) (p : (j : K) → Fin (d j + 1) → F) (k : K)
/-- Reverse only the string at index `k` in `p : (j : K) → Fin (d j + 1) → F`. -/
def updateReverseString : (j : K) → Fin (d j + 1) → F := Function.update p k (reverseString (p k))
theorem updateReverseString_def :
    updateReverseString d p k = Function.update p k (reverseString (p k)) := by rfl
@[simp, grind =] theorem updateReverseString_self :
    updateReverseString d p k k = reverseString (p k) :=
  updateReverseString_def d p k ▸ Function.update_self k (reverseString (p k)) p
@[simp, grind =] theorem updateReverseString_of_ne {j : K} (hj : j ≠ k) :
    updateReverseString d p k j = p j :=
  updateReverseString_def d p k ▸ Function.update_of_ne hj (reverseString (p k)) p
@[simp, grind =] theorem updateReverseString_updateReverseString :
    updateReverseString d (updateReverseString d p k) k = p := by
  ext j r; by_cases hj : j = k
  · subst hj; simp
  · simp [hj]
theorem IsEndpointNormalized.updateReverseString [One F] {d : K → ℕ}
    {p : (j : K) → Fin (d j + 1) → F} (hp : IsEndpointNormalized d p) (k : K) :
    IsEndpointNormalized d (updateReverseString d p k) := fun j ↦ by
  by_cases hj : j = k
  · subst hj; simpa only [updateReverseString_self] using
      reverseString_endpointNormalized (hp j).1 (hp j).2
  · simp [hj, (hp j).1, (hp j).2]
end EndpointAndString

/-! ### 2. Mutable and Stable Monomials and Generalized Exchange Polynomials -/

section Monomials
variable {I K F F' : Type*} [Fintype K] [CommSemiring F]
section
variable (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (k : K)
/-- Mutable outgoing monomial $\prod_{j \in K} x_{\mathrm{row}(j)}^{[-B_{\mathrm{row}(j), k}]_+}$.
-/
def mutableOutMonomial : F := ∏ j : K, x (row j) ^ (B (row j) k)⁻.toNat
/-- Mutable incoming monomial $\prod_{j \in K} x_{\mathrm{row}(j)}^{[B_{\mathrm{row}(j), k}]_+}$.
-/
def mutableInMonomial : F := ∏ j : K, x (row j) ^ (B (row j) k)⁺.toNat
theorem mutableOutMonomial_def :
    mutableOutMonomial row x B k = ∏ j : K, x (row j) ^ (B (row j) k)⁻.toNat := by rfl
theorem mutableInMonomial_def :
    mutableInMonomial row x B k = ∏ j : K, x (row j) ^ (B (row j) k)⁺.toNat := by rfl
@[simp, grind =] theorem mutableOutMonomial_neg : mutableOutMonomial row x (-B) k =
    mutableInMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
@[simp, grind =] theorem mutableInMonomial_neg : mutableInMonomial row x (-B) k =
    mutableOutMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
end
private lemma mutableMonomial_congr {row : K ↪ I} {x y : I → F} {k : K} {e : K → ℕ}
    (he : e k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    (∏ j : K, x (row j) ^ e j) = ∏ j : K, y (row j) ^ e j :=
  Finset.prod_congr rfl fun j _ ↦
    (em (j = k)).elim (fun h ↦ by subst h; simp [he]) fun h ↦ by
      rw [hxy _ (mt (fun h' ↦ row.injective h') h)]
theorem mutableOutMonomial_congr_of_diag_eq_zero {row : K ↪ I} {x y : I → F} {B : Matrix I K ℤ}
    {k : K} (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    mutableOutMonomial row x B k = mutableOutMonomial row y B k :=
  mutableMonomial_congr (by simp [hB]) hxy
theorem mutableInMonomial_congr_of_diag_eq_zero {row : K ↪ I} {x y : I → F} {B : Matrix I K ℤ}
    {k : K} (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    mutableInMonomial row x B k = mutableInMonomial row y B k :=
  mutableMonomial_congr (by simp [hB]) hxy
variable [Fintype I] [DecidableEq I]
section
variable (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (d : K → ℕ) (k : K)
/-- Stable (frozen) outgoing monomial $v_{k;>}^{[s]}$ dividing by $d_k$. -/
def stableOutMonomial (s : ℕ) : F :=
  ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ (s * (B i k)⁻.toNat / d k)
/-- Stable (frozen) incoming monomial $v_{k;<}^{[s]}$ dividing by $d_k$. -/
def stableInMonomial (s : ℕ) : F :=
  ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ (s * (B i k)⁺.toNat / d k)
theorem stableOutMonomial_def (s : ℕ) : stableOutMonomial row x B d k s =
    ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
      x i ^ (s * (B i k)⁻.toNat / d k) := by rfl
theorem stableInMonomial_def (s : ℕ) : stableInMonomial row x B d k s =
    ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
      x i ^ (s * (B i k)⁺.toNat / d k) := by rfl
@[simp, grind =] theorem stableOutMonomial_zero : stableOutMonomial row x B d k 0 = 1 := by
  simp [stableOutMonomial_def]
@[simp, grind =] theorem stableInMonomial_zero : stableInMonomial row x B d k 0 = 1 := by
  simp [stableInMonomial_def]
@[simp, grind =] theorem stableOutMonomial_neg (s : ℕ) : stableOutMonomial row x (-B) d k s =
    stableInMonomial row x B d k s := by simp [stableOutMonomial_def, stableInMonomial_def]
@[simp, grind =] theorem stableInMonomial_neg (s : ℕ) : stableInMonomial row x (-B) d k s =
    stableOutMonomial row x B d k s := by simp [stableOutMonomial_def, stableInMonomial_def]
end
private lemma prod_split_row (row : K ↪ I) (f : I → F) :
    (∏ j : K, f (row j)) * ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), f i =
      ∏ i : I, f i := by
  rw [← Finset.prod_map Finset.univ row f,
    show Finset.univ.map row = Finset.univ.filter (fun i : I ↦ ∃ j : K, row j = i) by
      ext i; simp [eq_comm],
    show Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i) =
      Finset.univ.filter (fun i : I ↦ ¬ ∃ j : K, row j = i) by ext i; simp]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ _ f
section
variable (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) {d : K → ℕ} {k : K}
theorem mutableOutMonomial_mul_stableOutMonomial (hd : d k = 1) :
    mutableOutMonomial row x B k * stableOutMonomial row x B d k 1 = negMonomial x B k := by
  simp only [mutableOutMonomial_def, stableOutMonomial_def, negMonomial_def, hd, one_mul,
    Nat.div_one]; exact prod_split_row row fun i ↦ x i ^ (B i k)⁻.toNat
theorem mutableInMonomial_mul_stableInMonomial (hd : d k = 1) :
    mutableInMonomial row x B k * stableInMonomial row x B d k 1 = posMonomial x B k := by
  simp only [mutableInMonomial_def, stableInMonomial_def, posMonomial_def, hd, one_mul,
    Nat.div_one]; exact prod_split_row row fun i ↦ x i ^ (B i k)⁺.toNat
theorem stableOutMonomial_self_degree (hd : 0 < d k) : stableOutMonomial row x B d k (d k) =
    ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ (B i k)⁻.toNat :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.mul_div_right _ hd]
theorem stableInMonomial_self_degree (hd : 0 < d k) : stableInMonomial row x B d k (d k) =
    ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ (B i k)⁺.toNat :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.mul_div_right _ hd]
end
section
variable (row : K ↪ I) (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → F)
/-- Generalized ice exchange polynomial
$\sum_{r=0}^{d_k} p_{k,r} u_{k;>}^r v_{k;>}^{[r]} u_{k;<}^{d_k - r} v_{k;<}^{[d_k - r]}$. -/
def generalizedIceExchangePoly (x : I → F) (B : Matrix I K ℤ) (k : K) : F := ∑ r : Fin (d k + 1),
  p k r * mutableOutMonomial row x B k ^ r.1 * stableOutMonomial row x B d k r.1 *
    mutableInMonomial row x B k ^ (d k - r.1) * stableInMonomial row x B d k (d k - r.1)
theorem generalizedIceExchangePoly_def (x : I → F) (B : Matrix I K ℤ) (k : K) :
    generalizedIceExchangePoly row d p x B k = ∑ r : Fin (d k + 1),
      p k r * mutableOutMonomial row x B k ^ r.1 * stableOutMonomial row x B d k r.1 *
        mutableInMonomial row x B k ^ (d k - r.1) *
        stableInMonomial row x B d k (d k - r.1) := by rfl
@[simp, grind =] theorem map_generalizedIceExchangePoly [CommSemiring F'] {H : Type*}
    [FunLike H F F'] [RingHomClass H F F'] (φ : H) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    φ (generalizedIceExchangePoly row d p x B k) =
      generalizedIceExchangePoly row d (fun j ↦ φ ∘ p j) (φ ∘ x) B k := by
  simp [generalizedIceExchangePoly_def, mutableOutMonomial_def, mutableInMonomial_def,
    stableOutMonomial_def, stableInMonomial_def, map_sum, map_mul, map_pow, map_prod]
theorem generalizedIceExchangePoly_congr_of_diag_eq_zero {x y : I → F} {B : Matrix I K ℤ} {k : K}
    (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    generalizedIceExchangePoly row d p x B k = generalizedIceExchangePoly row d p y B k := by
  have hs (e : I → ℕ) : (∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ e i) =
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), y i ^ e i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hxy i ((Finset.mem_filter.mp hi).2 k).symm]
  simp only [generalizedIceExchangePoly_def, mutableOutMonomial_congr_of_diag_eq_zero hB hxy,
    mutableInMonomial_congr_of_diag_eq_zero hB hxy, stableOutMonomial_def, stableInMonomial_def, hs]
end
/-- Specialization of `generalizedIceExchangePoly` to `exchangeBinomial` at `d k = 1`. -/
theorem generalizedIceExchangePoly_eq_exchangeBinomial (row : K ↪ I) {d : K → ℕ}
    {p : (k : K) → Fin (d k + 1) → F} (x : I → F) (B : Matrix I K ℤ) {k : K} (hd : d k = 1)
    (hp0 : p k 0 = 1) (hp1 : p k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1) :
    generalizedIceExchangePoly row d p x B k = exchangeBinomial x B k := by
  let e : Fin 2 ≃ Fin (d k + 1) := finCongr (by omega)
  rw [generalizedIceExchangePoly_def, exchangeBinomial_def, ← Equiv.sum_comp e, Fin.sum_univ_two,
    show e 0 = 0 from Fin.ext rfl,
    show e 1 = ⟨d k, Nat.lt_succ_self (d k)⟩ from Fin.ext (by simp [e, hd]), hp0, hp1]
  simp only [Fin.val_zero, pow_zero, mul_one, stableOutMonomial_zero, hd, tsub_zero, pow_one,
    one_mul, tsub_self, stableInMonomial_zero, mutableInMonomial_mul_stableInMonomial row x B hd,
    mutableOutMonomial_mul_stableOutMonomial row x B hd]
/-- Bridge to `TauCeti.generalizedExchangePoly` when `I = K` and `row = .refl K`. -/
theorem generalizedIceExchangePoly_refl_eq [DecidableEq K] (d : K → ℕ)
    (p : (k : K) → Fin (d k + 1) → F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    generalizedIceExchangePoly (Function.Embedding.refl K) d p x B k =
      TauCeti.generalizedExchangePoly d (fun j ↦ reverseString (p j)) x B k := by
  rw [generalizedIceExchangePoly_def, TauCeti.generalizedExchangePoly_def,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.univ.filter (fun i : K ↦ ∀ j : K, j ≠ i)) = ∅ := by ext i; simp
  have hrev : r.rev.1 = d k - r.1 := by simp only [Fin.val_rev]; omega
  simp only [stableOutMonomial_def, stableInMonomial_def, mutableOutMonomial_def,
    mutableInMonomial_def, TauCeti.clusterNegMonomial_def, TauCeti.clusterPosMonomial_def,
    Function.Embedding.refl_apply, hfilt, Finset.prod_empty, mul_one, Fin.revPerm_apply,
    reverseString_apply, hrev, Nat.sub_sub_self (Nat.le_of_lt_succ r.2)]
end Monomials

/-! ### 3. Generalized Ice Matrix and Seed Mutation -/

section MatrixMutation
variable {I K : Type*} [Fintype K] [DecidableEq I] [DecidableEq K] (row : K ↪ I) (d : K → ℕ)
private def mutWeight (k j : K) (i : I) : ℤ := if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)
/-- Generalized ice matrix mutation of `B : Matrix I K ℤ` in direction `k : K` along `row`. -/
def generalizedIceMatrixMutation (B : Matrix I K ℤ) (k : K) : Matrix I K ℤ := Matrix.of fun i j ↦
  if i = row k ∨ j = k then -B i j else B i j + mutWeight row d k j i *
    ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻)
section
variable (B : Matrix I K ℤ) (k : K)
theorem generalizedIceMatrixMutation_def : generalizedIceMatrixMutation row d B k =
    Matrix.of fun i j ↦ if i = row k ∨ j = k then -B i j
      else B i j + (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) := by rfl
theorem generalizedIceMatrixMutation_apply (i : I) (j : K) :
    generalizedIceMatrixMutation row d B k i j = if i = row k ∨ j = k then -B i j else B i j +
      (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) := by rfl
@[simp, grind =] theorem generalizedIceMatrixMutation_apply_row (j : K) :
    generalizedIceMatrixMutation row d B k (row k) j = -B (row k) j := by
  simp [generalizedIceMatrixMutation_apply]
@[simp, grind =] theorem generalizedIceMatrixMutation_apply_col (i : I) :
    generalizedIceMatrixMutation row d B k i k = -B i k := by
  simp [generalizedIceMatrixMutation_apply]
theorem generalizedIceMatrixMutation_apply_of_ne {k : K} {i : I} {j : K} (hi : i ≠ row k)
    (hj : j ≠ k) : generalizedIceMatrixMutation row d B k i j = B i j +
      (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) := by
  simp [generalizedIceMatrixMutation_apply, hi, hj]
@[simp, grind =] theorem generalizedIceMatrixMutation_generalizedIceMatrixMutation :
    generalizedIceMatrixMutation row d (generalizedIceMatrixMutation row d B k) k = B := by
  ext i j; by_cases hi : i = row k; · subst hi; simp
  by_cases hj : j = k; · subst hj; simp
  simp only [generalizedIceMatrixMutation_apply_of_ne row d _ hi hj,
    generalizedIceMatrixMutation_apply_row, generalizedIceMatrixMutation_apply_col,
    posPart_neg, negPart_neg]; ring
end
/-- Generalized ice matrix mutation in a fixed direction `k` is an involution. -/
theorem generalizedIceMatrixMutation_involutive (k : K) :
    Function.Involutive fun B : Matrix I K ℤ ↦ generalizedIceMatrixMutation row d B k :=
  fun B ↦ generalizedIceMatrixMutation_generalizedIceMatrixMutation row d B k
theorem generalizedIceMatrixMutation_one (B : Matrix I K ℤ) (k : K) :
    generalizedIceMatrixMutation row (fun _ ↦ 1) B k = TauCeti.matrixMutation row B k := by
  ext i j; by_cases hi : i = row k; · subst hi; simp
  by_cases hj : j = k; · subst hj; simp
  rw [generalizedIceMatrixMutation_apply_of_ne row _ B hi hj,
    TauCeti.matrixMutation_apply_of_ne hi hj]; simp; ring
theorem generalizedIceMatrixMutation_refl_eq (d : K → ℕ) (B : Matrix K K ℤ) (k : K) :
    generalizedIceMatrixMutation (Function.Embedding.refl K) d B k =
      TauCeti.generalizedMatrixMutation d B k := by
  ext i j; by_cases hi : i = k; · subst hi; simp [generalizedIceMatrixMutation_apply]
  by_cases hj : j = k; · subst hj; simp
  rw [generalizedIceMatrixMutation_apply_of_ne _ d B hi hj,
    TauCeti.generalizedMatrixMutation_apply_of_ne d B hi hj]; simp
theorem generalizedIceMatrixMutation_submatrix_row (B : Matrix I K ℤ) (k : K) :
    (generalizedIceMatrixMutation row d B k).submatrix row id =
      TauCeti.generalizedMatrixMutation d (B.submatrix row id) k := by
  ext i j; simp only [Matrix.submatrix_apply, id_eq]; by_cases hi : i = k; · subst hi; simp
  by_cases hj : j = k; · subst hj; simp
  rw [generalizedIceMatrixMutation_apply_of_ne row d B (mt (fun h' ↦ row.injective h') hi) hj,
    TauCeti.generalizedMatrixMutation_apply_of_ne d _ hi hj]; simp
theorem isSkewSymmetrizer_submatrix_generalizedIceMatrixMutation {row : K ↪ I} {B : Matrix I K ℤ}
    {s : K → ℤ} (h : (B.submatrix row id).IsSkewSymmetrizer s) (d : K → ℕ) (k : K) :
    ((generalizedIceMatrixMutation row d B k).submatrix row id).IsSkewSymmetrizer s := by
  rw [generalizedIceMatrixMutation_submatrix_row]; exact h.generalizedMatrixMutation d k
end MatrixMutation

section SeedMutation
section MutationCongr
variable {I K F : Type*} [Fintype K] [CommSemiring F] [DecidableEq I] [DecidableEq K]
  (row : K ↪ I) (d : K → ℕ) (x : I → F) (B : Matrix I K ℤ) (k : K)
@[simp, grind =] theorem mutableOutMonomial_generalizedIceMatrixMutation_same :
    mutableOutMonomial row x (generalizedIceMatrixMutation row d B k) k =
      mutableInMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
@[simp, grind =] theorem mutableInMonomial_generalizedIceMatrixMutation_same :
    mutableInMonomial row x (generalizedIceMatrixMutation row d B k) k =
      mutableOutMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
variable [Fintype I]
@[simp, grind =] theorem stableOutMonomial_generalizedIceMatrixMutation_same (s : ℕ) :
    stableOutMonomial row x (generalizedIceMatrixMutation row d B k) d k s =
      stableInMonomial row x B d k s := by simp [stableOutMonomial_def, stableInMonomial_def]
@[simp, grind =] theorem stableInMonomial_generalizedIceMatrixMutation_same (s : ℕ) :
    stableInMonomial row x (generalizedIceMatrixMutation row d B k) d k s =
      stableOutMonomial row x B d k s := by simp [stableOutMonomial_def, stableInMonomial_def]
/-- Reversing `p k` and mutating `B` at `k` preserves `generalizedIceExchangePoly`. -/
theorem generalizedIceExchangePoly_mutate_same (p : (k : K) → Fin (d k + 1) → F) :
    generalizedIceExchangePoly row d (updateReverseString d p k) x
      (generalizedIceMatrixMutation row d B k) k = generalizedIceExchangePoly row d p x B k := by
  rw [generalizedIceExchangePoly_def, generalizedIceExchangePoly_def, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrev : r.rev.1 = d k - r.1 := by simp only [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, updateReverseString_self, reverseString_apply, Fin.rev_rev,
    mutableOutMonomial_generalizedIceMatrixMutation_same,
    mutableInMonomial_generalizedIceMatrixMutation_same,
    stableOutMonomial_generalizedIceMatrixMutation_same,
    stableInMonomial_generalizedIceMatrixMutation_same, hrev,
    Nat.sub_sub_self (Nat.le_of_lt_succ r.2)]; ring
end MutationCongr

section TupleMutation
variable {I K F F' : Type*} [Fintype I] [Fintype K] [DecidableEq I] [Field F]
  (row : K ↪ I) (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → F)
/-- Mutate a variable tuple `x : I → F` in direction `k : K` along `row : K ↪ I`. -/
def generalizedIceTupleMutation (x : I → F) (B : Matrix I K ℤ) (k : K) : I → F :=
  fun i ↦ if i = row k then (x (row k))⁻¹ * generalizedIceExchangePoly row d p x B k else x i
theorem generalizedIceTupleMutation_def (x : I → F) (B : Matrix I K ℤ) (k : K) :
    generalizedIceTupleMutation row d p x B k = fun i ↦ if i = row k then
      (x (row k))⁻¹ * generalizedIceExchangePoly row d p x B k else x i := by rfl
@[simp, grind =] theorem generalizedIceTupleMutation_apply (x : I → F) (B : Matrix I K ℤ) (k : K)
    (i : I) : generalizedIceTupleMutation row d p x B k i = if i = row k then
      (x (row k))⁻¹ * generalizedIceExchangePoly row d p x B k else x i := by rfl
theorem map_generalizedIceTupleMutation [Field F'] (φ : F →+* F') (x : I → F) (B : Matrix I K ℤ)
    (k : K) : φ ∘ generalizedIceTupleMutation row d p x B k =
      generalizedIceTupleMutation row d (fun j ↦ φ ∘ p j) (φ ∘ x) B k := by
  ext i; by_cases hi : i = row k <;> simp [hi]
theorem mul_generalizedIceTupleMutation_same {x : I → F} (B : Matrix I K ℤ) {k : K}
    (hx : x (row k) ≠ 0) : x (row k) * generalizedIceTupleMutation row d p x B k (row k) =
      generalizedIceExchangePoly row d p x B k := by simp [mul_inv_cancel_left₀ hx]
variable [DecidableEq K]
theorem generalizedIceExchangePoly_generalizedIceTupleMutation_same (x : I → F)
    {B : Matrix I K ℤ} {k : K} (hB : B (row k) k = 0) :
    generalizedIceExchangePoly row d (updateReverseString d p k)
      (generalizedIceTupleMutation row d p x B k) (generalizedIceMatrixMutation row d B k) k =
      generalizedIceExchangePoly row d p x B k := by
  rw [generalizedIceExchangePoly_mutate_same]
  exact generalizedIceExchangePoly_congr_of_diag_eq_zero row d p hB fun _ hi ↦ by simp [hi]
/-- Involutivity of `generalizedIceTupleMutation` without assuming palindromy. -/
theorem generalizedIceTupleMutation_generalizedIceTupleMutation {x : I → F} {B : Matrix I K ℤ}
    {k : K} (hB : B (row k) k = 0) (hx : x (row k) ≠ 0)
    (hE : generalizedIceExchangePoly row d p x B k ≠ 0) :
    generalizedIceTupleMutation row d (updateReverseString d p k)
      (generalizedIceTupleMutation row d p x B k) (generalizedIceMatrixMutation row d B k) k =
      x := by
  ext i; by_cases hi : i = row k
  · subst hi; simp only [generalizedIceTupleMutation_apply, ↓reduceIte,
      generalizedIceExchangePoly_generalizedIceTupleMutation_same row d p x hB]
    rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (inv_ne_zero hx) hE), mul_right_comm,
      inv_mul_cancel₀ hx, one_mul]
  · simp [hi]
end TupleMutation

namespace GeneralizedIceSeed
variable {I K F F' : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [Field F]
  {row : K ↪ I} (s : GeneralizedIceSeed I K F row)
/-- Single-step mutation of a `GeneralizedIceSeed` in direction `k : K`, reversing `p k`. -/
def mutate (k : K) : GeneralizedIceSeed I K F row :=
  ⟨generalizedIceTupleMutation row s.d s.p s.x s.B k,
    generalizedIceMatrixMutation row s.d s.B k, s.d, updateReverseString s.d s.p k⟩
/-- Iterated left-to-right generalized ice seed mutation along a word `w : List K`. -/
def mutateWord (w : List K) : GeneralizedIceSeed I K F row := w.foldl GeneralizedIceSeed.mutate s
theorem mutate_def (k : K) : s.mutate k = ⟨generalizedIceTupleMutation row s.d s.p s.x s.B k,
    generalizedIceMatrixMutation row s.d s.B k, s.d, updateReverseString s.d s.p k⟩ := by rfl
@[simp, grind =] theorem mutate_x (k : K) :
    (s.mutate k).x = generalizedIceTupleMutation row s.d s.p s.x s.B k := by rfl
@[simp, grind =] theorem mutate_B (k : K) :
    (s.mutate k).B = generalizedIceMatrixMutation row s.d s.B k := by rfl
@[simp, grind =] theorem mutate_d (k : K) : (s.mutate k).d = s.d := by rfl
theorem mutate_p (k : K) : (s.mutate k).p ≍ updateReverseString s.d s.p k := by exact HEq.rfl
@[simp, grind =] theorem mutate_p_apply (k j : K) (r : Fin ((s.mutate k).d j + 1)) :
    (s.mutate k).p j r = updateReverseString s.d s.p k j (r.cast (by rw [mutate_d])) := by rfl
theorem mutateWord_def (w : List K) : s.mutateWord w = w.foldl GeneralizedIceSeed.mutate s := by rfl
@[simp, grind =] theorem mutateWord_nil : s.mutateWord [] = s := by rfl
@[simp, grind =] theorem mutateWord_cons (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := by rfl
theorem mutateWord_singleton (k : K) : s.mutateWord [k] = s.mutate k := by rfl
@[simp, grind =] theorem mutateWord_append (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := List.foldl_append
theorem mutateWord_x_frozen (w : List K) {i : I} (hi : i ∉ Set.range row) :
    (s.mutateWord w).x i = s.x i := by
  induction w generalizing s with
  | nil => rfl
  | cons k _ ih => rw [mutateWord_cons, ih]; simp [show i ≠ row k from fun h ↦ hi ⟨k, h.symm⟩]
/-- Involutivity of `GeneralizedIceSeed.mutate` without assuming palindromy. -/
theorem mutate_mutate {s : GeneralizedIceSeed I K F row} {k : K} (hB : s.B (row k) k = 0)
    (hx : s.x (row k) ≠ 0) (hE : generalizedIceExchangePoly row s.d s.p s.x s.B k ≠ 0) :
    (s.mutate k).mutate k = s :=
  GeneralizedIceSeed.ext
    (generalizedIceTupleMutation_generalizedIceTupleMutation row s.d s.p hB hx hE)
    (generalizedIceMatrixMutation_generalizedIceMatrixMutation row s.d s.B k)
    rfl (heq_of_eq (updateReverseString_updateReverseString s.d s.p k))
/-- Compatibility of `toIceSeed` with mutation when `s.d = fun _ ↦ 1` and endpoints equal `1`. -/
theorem toIceSeed_mutate {k : K} (hd : s.d = fun _ ↦ 1) (hp0 : s.p k 0 = 1)
    (hp1 : s.p k ⟨s.d k, Nat.lt_succ_self (s.d k)⟩ = 1) :
    (s.mutate k).toIceSeed = s.toIceSeed.mutate k := by
  refine IceSeed.ext ?_ (by simp [hd, generalizedIceMatrixMutation_one])
  ext i; by_cases hi : i = row k
  · subst hi; simp [generalizedIceExchangePoly_eq_exchangeBinomial row s.x s.B (by simp [hd])
      hp0 hp1]
  · simp [hi]
theorem map_mutate [Field F'] (φ : F →+* F') (k : K) : (s.mutate k).map φ = (s.map φ).mutate k := by
  refine GeneralizedIceSeed.ext (map_generalizedIceTupleMutation row s.d s.p φ s.x s.B k)
    rfl (by ext j; rfl) (pi_fin_heq (by ext j; rfl) fun j r₁ r₂ h12 ↦ ?_)
  have hr : r₁ = r₂.cast (by simp) := Fin.ext h12; subst hr
  simp only [map_p_apply, mutate_p_apply]; by_cases hj : j = k
  · subst hj; simp [reverseString_apply]; rfl
  · simp [hj]
end GeneralizedIceSeed
end SeedMutation

/-! ### 4. $y$-Variables, Regular Pullback, and Sign-Orientation Refutation -/

section YVariablesAndPullback
variable {I K P F : Type*}
section YVar
variable [Fintype I]
/-- Cluster $y$-variable
$\bigl(\prod_{i \in I} x_i^{[-B_{i,k}]_+}\bigr) / \bigl(\prod_{i \in I} x_i^{[B_{i,k}]_+}\bigr)$. -/
def yVar [Semifield F] (x : I → F) (B : Matrix I K ℤ) (k : K) : F :=
  (∏ i : I, x i ^ (B i k)⁻.toNat) / (∏ i : I, x i ^ (B i k)⁺.toNat)
theorem yVar_def [Semifield F] (x : I → F) (B : Matrix I K ℤ) (k : K) :
    yVar x B k = (∏ i : I, x i ^ (B i k)⁻.toNat) / (∏ i : I, x i ^ (B i k)⁺.toNat) := by rfl
theorem yVar_eq_prod_zpow [Field F] {x : I → F} (hx : ∀ i, x i ≠ 0) (B : Matrix I K ℤ) (k : K) :
    yVar x B k = ∏ i : I, x i ^ (-B i k) := by
  rw [yVar_def, ← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i),
    Int.toNat_of_nonneg (negPart_nonneg _), Int.toNat_of_nonneg (posPart_nonneg _)]
  congr 1; have h := posPart_sub_negPart (B i k); omega
@[simp, grind =] theorem yVar_neg [Semifield F] (x : I → F) (B : Matrix I K ℤ) (k : K) :
    yVar x (-B) k = (yVar x B k)⁻¹ := by simp [yVar_def, inv_div]
end YVar

section YGenAndHat
variable [Fintype I] [Fintype K] [DecidableEq I] [Field F] (row : K ↪ I)
/-- Generalized $y$-variable
$\hat y_k = (u_{k;>}^{d_k} v_{k;>}^{[d_k]}) / (u_{k;<}^{d_k} v_{k;<}^{[d_k]})$. -/
def yGenVar (d : K → ℕ) (x : I → F) (B : Matrix I K ℤ) (k : K) : F :=
  (mutableOutMonomial row x B k ^ d k * stableOutMonomial row x B d k (d k)) /
    (mutableInMonomial row x B k ^ d k * stableInMonomial row x B d k (d k))
theorem yGenVar_def (d : K → ℕ) (x : I → F) (B : Matrix I K ℤ) (k : K) : yGenVar row d x B k =
    (mutableOutMonomial row x B k ^ d k * stableOutMonomial row x B d k (d k)) /
      (mutableInMonomial row x B k ^ d k * stableInMonomial row x B d k (d k)) := by rfl
@[simp, grind =] theorem yGenVar_neg (d : K → ℕ) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    yGenVar row d x (-B) k = (yGenVar row d x B k)⁻¹ := by simp [yGenVar_def, inv_div]
theorem yGenVar_one {d : K → ℕ} (x : I → F) (B : Matrix I K ℤ) {k : K} (hd : d k = 1) :
    yGenVar row d x B k = yVar x B k := by
  rw [yGenVar_def, hd, pow_one, pow_one, mutableOutMonomial_mul_stableOutMonomial row x B hd,
    mutableInMonomial_mul_stableInMonomial row x B hd, yVar_def, negMonomial_def, posMonomial_def]
private lemma prod_split_degree (x : I → F) (m : ℕ) (e : I → ℕ) :
    (∏ j : K, x (row j) ^ e (row j)) ^ m *
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ e i =
    ∏ i : I, x i ^ ((if ∃ a : K, row a = i then m else 1) * e i) := by
  classical
  rw [← Finset.prod_pow, ← prod_split_row row fun i ↦
    x i ^ ((if ∃ a : K, row a = i then m else 1) * e i)]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ by
      rw [← pow_mul, mul_comm, ite_eq_left_iff.mpr fun h ↦ (h ⟨j, rfl⟩).elim])
    (Finset.prod_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun ⟨a, ha⟩ ↦ ((Finset.mem_filter.mp hi).2 a ha).elim, one_mul])
theorem yGenVar_eq_prod_zpow {d : K → ℕ} {x : I → F} (hx : ∀ i, x i ≠ 0) (B : Matrix I K ℤ)
    {k : K} (hd : 0 < d k) : yGenVar row d x B k =
    ∏ i : I, x i ^ (-((if ∃ m : K, row m = i then (d k : ℤ) else 1) * B i k)) := by
  rw [yGenVar_def, mutableOutMonomial_def, mutableInMonomial_def,
    stableOutMonomial_self_degree row x B hd, stableInMonomial_self_degree row x B hd,
    prod_split_degree row x (d k) (fun i ↦ (B i k)⁻.toNat),
    prod_split_degree row x (d k) (fun i ↦ (B i k)⁺.toNat), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i)]; congr 1
  have hb := posPart_sub_negPart (B i k)
  by_cases h : ∃ m : K, row m = i
  · simp only [h, ↓reduceIte, Nat.cast_mul, Int.toNat_of_nonneg (negPart_nonneg _),
      Int.toNat_of_nonneg (posPart_nonneg _)]; linear_combination -(d k : ℤ) * hb
  · simp only [h, ↓reduceIte, one_mul, Int.toNat_of_nonneg (negPart_nonneg _),
      Int.toNat_of_nonneg (posPart_nonneg _)]; omega
section
variable (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → F) (x : I → F) (B : Matrix I K ℤ)
/-- Normalized generalized exchange coefficient $\hat p_{k,r}$. -/
def hatExchangeCoeff (k : K) (r : Fin (d k + 1)) : F :=
  (p k r * stableOutMonomial row x B d k r.1 * stableInMonomial row x B d k (d k - r.1)) ^ d k /
    (stableOutMonomial row x B d k (d k) ^ r.1 * stableInMonomial row x B d k (d k) ^ (d k - r.1))
theorem hatExchangeCoeff_def (k : K) (r : Fin (d k + 1)) : hatExchangeCoeff row d p x B k r =
    (p k r * stableOutMonomial row x B d k r.1 * stableInMonomial row x B d k (d k - r.1)) ^ d k /
      (stableOutMonomial row x B d k (d k) ^ r.1 *
        stableInMonomial row x B d k (d k) ^ (d k - r.1)) := by rfl
theorem hatExchangeCoeff_zero {k : K} (hp0 : p k 0 = 1)
    (hv : stableInMonomial row x B d k (d k) ≠ 0) : hatExchangeCoeff row d p x B k 0 = 1 := by
  simp only [hatExchangeCoeff_def, Fin.val_zero, hp0, one_mul, stableOutMonomial_zero, mul_one,
    tsub_zero, pow_zero]; exact div_self (pow_ne_zero (d k) hv)
theorem hatExchangeCoeff_last {k : K} (hp1 : p k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1)
    (hv : stableOutMonomial row x B d k (d k) ≠ 0) :
    hatExchangeCoeff row d p x B k ⟨d k, Nat.lt_succ_self (d k)⟩ = 1 := by
  simp only [hatExchangeCoeff_def, hp1, one_mul, tsub_self, stableInMonomial_zero, mul_one,
    pow_zero]; exact div_self (pow_ne_zero (d k) hv)
theorem hatExchangeCoeff_mutate_same [DecidableEq K] (k : K) (r : Fin (d k + 1)) :
    hatExchangeCoeff row d (updateReverseString d p k) x
      (generalizedIceMatrixMutation row d B k) k r = hatExchangeCoeff row d p x B k r.rev := by
  have hrev : r.rev.1 = d k - r.1 := by simp only [Fin.val_rev]; omega
  simp only [hatExchangeCoeff_def, updateReverseString_self, reverseString_apply,
    stableOutMonomial_generalizedIceMatrixMutation_same,
    stableInMonomial_generalizedIceMatrixMutation_same, hrev,
    Nat.sub_sub_self (Nat.le_of_lt_succ r.2)]; ring
end
end YGenAndHat

section PullbackDefs
variable [Fintype I] (B : Matrix I K ℤ) (lam : P → I → ℕ)
/-- The pullback discrepancy $\delta_{p,k} = \sum_{i \in I} B_{i,k} \lambda_{p,i}$. -/
def discrepancy (p : P) (k : K) : ℤ := ∑ i : I, B i k * (lam p i : ℤ)
theorem discrepancy_def (p : P) (k : K) :
    discrepancy B lam p k = ∑ i : I, B i k * (lam p i : ℤ) := by rfl
/-- The regular pullback matrix on `I ⊕ P` adjoining frozen rows `-discrepancy B lam p k`. -/
def regularPullbackMatrix : Matrix (I ⊕ P) K ℤ :=
  Matrix.of fun r k ↦ match r with | Sum.inl i => B i k | Sum.inr p => -discrepancy B lam p k
theorem regularPullbackMatrix_def : regularPullbackMatrix B lam = Matrix.of fun r k ↦
    match r with | Sum.inl i => B i k | Sum.inr p => -discrepancy B lam p k := by rfl
@[simp, grind =] theorem regularPullbackMatrix_inl (i : I) (k : K) :
    regularPullbackMatrix B lam (Sum.inl i) k = B i k := by rfl
@[simp, grind =] theorem regularPullbackMatrix_inr (p : P) (k : K) :
    regularPullbackMatrix B lam (Sum.inr p) k = -discrepancy B lam p k := by rfl
section
variable (row : K ↪ I) (u : I → F) (w : P → F)
/-- Attach `u : I → F` on `Sum.inl` and `w : P → F` on `Sum.inr` to form the pullback seed. -/
def regularPullbackSeed : IceSeed (I ⊕ P) K F (row.trans Function.Embedding.inl) :=
  ⟨Sum.elim u w, regularPullbackMatrix B lam⟩
theorem regularPullbackSeed_def :
    regularPullbackSeed B lam row u w = ⟨Sum.elim u w, regularPullbackMatrix B lam⟩ := by rfl
@[simp, grind =] theorem regularPullbackSeed_x :
    (regularPullbackSeed B lam row u w).x = Sum.elim u w := by rfl
@[simp, grind =] theorem regularPullbackSeed_B :
    (regularPullbackSeed B lam row u w).B = regularPullbackMatrix B lam := by rfl
end
variable [Fintype K] [DecidableEq I] (row : K ↪ I) (d : K → ℕ)
/-- The generalized pullback discrepancy multiplying mutable rows by `d k`. -/
def discrepancyGen (p : P) (k : K) : ℤ :=
  ∑ i : I, (if ∃ m : K, row m = i then (d k : ℤ) else 1) * B i k * (lam p i : ℤ)
theorem discrepancyGen_def (p : P) (k : K) : discrepancyGen B lam row d p k =
    ∑ i : I, (if ∃ m : K, row m = i then (d k : ℤ) else 1) * B i k * (lam p i : ℤ) := by rfl
theorem discrepancyGen_one {d : K → ℕ} (p : P) {k : K} (hd : d k = 1) :
    discrepancyGen B lam row d p k = discrepancy B lam p k := by
  rw [discrepancyGen_def, discrepancy_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hd]
/-- The generalized regular pullback matrix on `I ⊕ P` adjoining `-discrepancyGen`. -/
def regularPullbackGenMatrix : Matrix (I ⊕ P) K ℤ := Matrix.of fun r k ↦
  match r with | Sum.inl i => B i k | Sum.inr p => -discrepancyGen B lam row d p k
theorem regularPullbackGenMatrix_def : regularPullbackGenMatrix B lam row d = Matrix.of fun r k ↦
    match r with | Sum.inl i => B i k | Sum.inr p => -discrepancyGen B lam row d p k := by rfl
@[simp, grind =] theorem regularPullbackGenMatrix_inl (i : I) (k : K) :
    regularPullbackGenMatrix B lam row d (Sum.inl i) k = B i k := by rfl
@[simp, grind =] theorem regularPullbackGenMatrix_inr (p : P) (k : K) :
    regularPullbackGenMatrix B lam row d (Sum.inr p) k = -discrepancyGen B lam row d p k := by rfl
end PullbackDefs

private lemma prod_pullback_zpow [Fintype I] [Fintype P] [Field F] (lam : P → I → ℕ)
    {u x : I → F} {w : P → F} (hw : ∀ p, w p ≠ 0)
    (hx : ∀ i, x i = u i / ∏ p : P, w p ^ lam p i) (m : I → ℤ) :
    (∏ i : I, u i ^ (-m i)) * (∏ p : P, w p ^ (∑ i : I, m i * (lam p i : ℤ))) =
      ∏ i : I, x i ^ (-m i) := by
  have hsum (p : P) : (∏ i : I, w p ^ (m i * (lam p i : ℤ))) =
      w p ^ (∑ i : I, m i * (lam p i : ℤ)) := by
    classical
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (hw p)]
  have hxi (i : I) : x i ^ (-m i) = u i ^ (-m i) * ∏ p : P, w p ^ (m i * (lam p i : ℤ)) := by
    rw [hx i, div_zpow, div_eq_mul_inv, ← _root_.zpow_neg, neg_neg, ← Finset.prod_zpow]
    exact congrArg _ (Finset.prod_congr rfl fun p _ ↦ by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm])
  simp_rw [hxi, Finset.prod_mul_distrib]; rw [Finset.prod_comm]
  exact congrArg _ (Finset.prod_congr rfl fun p _ ↦ (hsum p).symm)

/-- **Regular Pullback $y$-Variable Theorem**: under $x_i = u_i / \prod_p w_p^{\lambda_{p,i}}$
with nonzero `u` and `w`, `regularPullbackMatrix` preserves every `yVar`. -/
theorem regularPullback_yVar_eq [Fintype I] [Fintype P] [Field F] (B : Matrix I K ℤ)
    (lam : P → I → ℕ) {u : I → F} {w : P → F} {x : I → F} (hu : ∀ i, u i ≠ 0)
    (hw : ∀ p, w p ≠ 0) (hx : ∀ i, x i = u i / ∏ p : P, w p ^ lam p i) (k : K) :
    yVar (Sum.elim u w) (regularPullbackMatrix B lam) k = yVar x B k := by
  have hx0 i : x i ≠ 0 := hx i ▸
    div_ne_zero (hu i) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hw p))
  rw [yVar_eq_prod_zpow (Sum.casesOn · hu hw), Fintype.prod_sum_type, yVar_eq_prod_zpow hx0]
  simpa [discrepancy_def] using prod_pullback_zpow lam hw hx (fun i ↦ B i k)

/-- **Generalized Regular Pullback $y$-Variable Theorem**: when `0 < d k`,
`regularPullbackGenMatrix` preserves `yGenVar` under $x_i = u_i / \prod_p w_p^{\lambda_{p,i}}$. -/
theorem regularPullbackGen_yGenVar_eq [Fintype I] [Fintype K] [Fintype P] [DecidableEq I]
    [DecidableEq P] [Field F] (row : K ↪ I) {d : K → ℕ} (B : Matrix I K ℤ)
    (lam : P → I → ℕ) {u : I → F} {w : P → F} {x : I → F} (hu : ∀ i, u i ≠ 0)
    (hw : ∀ p, w p ≠ 0) (hx : ∀ i, x i = u i / ∏ p : P, w p ^ lam p i) {k : K} (hd : 0 < d k) :
    yGenVar (row.trans Function.Embedding.inl) d (Sum.elim u w)
      (regularPullbackGenMatrix B lam row d) k = yGenVar row d x B k := by
  have hx0 i : x i ≠ 0 := hx i ▸
    div_ne_zero (hu i) (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hw p))
  have hinr (p : P) : ¬ ∃ m : K, (row.trans (@Function.Embedding.inl I P)) m = Sum.inr p := by
    rintro ⟨m, hm⟩; cases hm
  rw [yGenVar_eq_prod_zpow (row.trans Function.Embedding.inl) (Sum.casesOn · hu hw) _ hd,
    Fintype.prod_sum_type, yGenVar_eq_prod_zpow row hx0 B hd]
  simpa [hinr, discrepancyGen_def] using
    prod_pullback_zpow lam hw hx fun i ↦ (if ∃ m : K, row m = i then (d k : ℤ) else 1) * B i k

/-- **Sign-Orientation Refutation**: attaching frozen arrows with sign `+discrepancy B lam p k`
instead of `-discrepancy B lam p k` fails the regular pullback $y$-variable identity. -/
theorem pullbackArrow_literal_sign_refutes_regpullback :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℤ) (lam : Fin 1 → Fin 2 → ℕ) (u : Fin 2 → ℚ) (w : Fin 1 → ℚ)
      (k : Fin 2), (∀ i, u i ≠ 0) ∧ (∀ p, w p ≠ 0) ∧
      yVar (Sum.elim u w) (Matrix.of fun r j ↦ match r with
        | Sum.inl i => B i j | Sum.inr p => discrepancy B lam p j) k ≠
        yVar (fun i ↦ u i / ∏ p : Fin 1, w p ^ lam p i) B k := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun _ ↦ ![1, 0], ![1, 1], ![2], 1,
    fun i ↦ by fin_cases i <;> norm_num, fun p ↦ by fin_cases p; norm_num, ?_⟩
  simp [yVar_def, discrepancy_def, Fintype.prod_sum_type, Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num
end YVariablesAndPullback

/-! ### 5. Almost-Cluster Ice Seeds and 2-Cycle Mutation Rule -/

section AlmostIce
/-- An *almost-cluster ice seed* extending `GeneralizedIceSeed` with a 2-cycle multiplicity
`twoCycle : I → K → ℕ` (active between frozen `i` and mutable `k` when `B i k = 0`). -/
@[ext] structure AlmostIceSeed (I K F : Type*) (row : K ↪ I) where
  /-- Tuple of mutable and frozen variables indexed by `I`. -/ x : I → F
  /-- Extended integer exchange matrix with rows `I` and mutable columns `K`. -/ B : Matrix I K ℤ
  /-- Multiplicity degree $d_k \in \mathbb{N}$ at each mutable index `k`. -/ d : K → ℕ
  /-- Generalized exchange coefficient strings $p_{k, r} \in F$. -/ p : (k : K) → Fin (d k + 1) → F
  /-- Two-cycle multiplicity between `i` and `k` (active when `B i k = 0`). -/ twoCycle : I → K → ℕ

section AlmostDefs
variable {I K F : Type*} {row : K ↪ I} (s : AlmostIceSeed I K F row)
/-- Forget `twoCycle` to obtain a `GeneralizedIceSeed`. -/
def AlmostIceSeed.toGeneralizedIceSeed : GeneralizedIceSeed I K F row := ⟨s.x, s.B, s.d, s.p⟩
theorem AlmostIceSeed.toGeneralizedIceSeed_def :
    s.toGeneralizedIceSeed = ⟨s.x, s.B, s.d, s.p⟩ := by rfl
@[simp, grind =] theorem AlmostIceSeed.toGeneralizedIceSeed_x :
    s.toGeneralizedIceSeed.x = s.x := by rfl
@[simp, grind =] theorem AlmostIceSeed.toGeneralizedIceSeed_B :
    s.toGeneralizedIceSeed.B = s.B := by rfl
@[simp, grind =] theorem AlmostIceSeed.toGeneralizedIceSeed_d :
    s.toGeneralizedIceSeed.d = s.d := by rfl
theorem AlmostIceSeed.toGeneralizedIceSeed_p : s.toGeneralizedIceSeed.p ≍ s.p := by exact HEq.rfl
@[simp, grind =] theorem AlmostIceSeed.toGeneralizedIceSeed_p_apply (k : K)
    (r : Fin (s.toGeneralizedIceSeed.d k + 1)) :
    s.toGeneralizedIceSeed.p k r = s.p k (r.cast (by rw [toGeneralizedIceSeed_d])) := by rfl
/-- Effective incoming edge count from `i` to `k` using active 2-cycles when `s.B i k = 0`. -/
def effectiveInEdges (i : I) (k : K) : ℕ :=
  (s.B i k)⁺.toNat + if s.B i k = 0 then s.twoCycle i k else 0
/-- Effective outgoing edge count from `k` to `i` using active 2-cycles when `s.B i k = 0`. -/
def effectiveOutEdges (k : K) (i : I) : ℕ :=
  (s.B i k)⁻.toNat + if s.B i k = 0 then s.twoCycle i k else 0
theorem effectiveInEdges_def (i : I) (k : K) :
    effectiveInEdges s i k = (s.B i k)⁺.toNat + if s.B i k = 0 then s.twoCycle i k else 0 := by rfl
theorem effectiveOutEdges_def (k : K) (i : I) :
    effectiveOutEdges s k i = (s.B i k)⁻.toNat + if s.B i k = 0 then s.twoCycle i k else 0 := by rfl
end AlmostDefs

section AlmostMatrix
variable {I K : Type*} [Fintype K] [DecidableEq I] [DecidableEq K] (row : K ↪ I) (d : K → ℕ)
section
variable (twoCycle : I → K → ℕ) (B : Matrix I K ℤ) (k : K)
/-- Almost-cluster matrix mutation of `B` in direction `k : K` using effective edge counts. -/
def almostMatrixMutation : Matrix I K ℤ :=
  Matrix.of fun i j ↦ if i = row k ∨ j = k then -B i j
    else B i j + (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
      (((B i k)⁺ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
        ((B (row k) j)⁺ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0) -
        ((B i k)⁻ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
          ((B (row k) j)⁻ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0))
theorem almostMatrixMutation_def : almostMatrixMutation row d twoCycle B k = Matrix.of fun i j ↦
    if i = row k ∨ j = k then -B i j
    else B i j + (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
      (((B i k)⁺ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
        ((B (row k) j)⁺ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0) -
        ((B i k)⁻ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
          ((B (row k) j)⁻ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0)) := by rfl
theorem almostMatrixMutation_apply (i : I) (j : K) :
    almostMatrixMutation row d twoCycle B k i j = if i = row k ∨ j = k then -B i j
      else B i j + (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        (((B i k)⁺ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
          ((B (row k) j)⁺ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0) -
          ((B i k)⁻ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
            ((B (row k) j)⁻ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0)) := by
  rfl
@[simp, grind =] theorem almostMatrixMutation_apply_row (j : K) :
    almostMatrixMutation row d twoCycle B k (row k) j = -B (row k) j := by
  simp [almostMatrixMutation_def]
@[simp, grind =] theorem almostMatrixMutation_apply_col (i : I) :
    almostMatrixMutation row d twoCycle B k i k = -B i k := by simp [almostMatrixMutation_def]
theorem almostMatrixMutation_apply_of_ne {k : K} {i : I} {j : K} (hi : i ≠ row k) (hj : j ≠ k) :
    almostMatrixMutation row d twoCycle B k i j = B i j +
      (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        (((B i k)⁺ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
          ((B (row k) j)⁺ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0) -
          ((B i k)⁻ + if B i k = 0 then (twoCycle i k : ℤ) else 0) *
            ((B (row k) j)⁻ + if B (row k) j = 0 then (twoCycle (row k) j : ℤ) else 0)) := by
  simp [almostMatrixMutation_def, hi, hj]
/-- Almost-cluster matrix mutation is unconditionally involutive. -/
@[simp, grind =] theorem almostMatrixMutation_almostMatrixMutation :
    almostMatrixMutation row d twoCycle (almostMatrixMutation row d twoCycle B k) k = B := by
  ext i j; by_cases hi : i = row k; · subst hi; simp
  by_cases hj : j = k; · subst hj; simp
  simp only [almostMatrixMutation_apply_of_ne row d twoCycle _ hi hj,
    almostMatrixMutation_apply_row, almostMatrixMutation_apply_col, posPart_neg, negPart_neg,
    neg_eq_zero]; ring
end
theorem almostMatrixMutation_zero (B : Matrix I K ℤ) (k : K) :
    almostMatrixMutation row d 0 B k = generalizedIceMatrixMutation row d B k := by
  ext i j; by_cases hi : i = row k; · subst hi; simp
  by_cases hj : j = k; · subst hj; simp
  simp [almostMatrixMutation_apply_of_ne row d 0 B hi hj,
    generalizedIceMatrixMutation_apply_of_ne row d B hi hj]
theorem almostMatrixMutation_apply_of_twoCycle (twoCycle : I → K → ℕ) (B : Matrix I K ℤ)
    {k : K} {i : I} {j : K} (hi : i ≠ row k) (hj : j ≠ k) (hBik : B i k = 0)
    (htc : twoCycle (row k) j = 0) : almostMatrixMutation row d twoCycle B k i j =
      B i j + (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
        (twoCycle i k : ℤ) * B (row k) j := by
  simp only [almostMatrixMutation_apply_of_ne row d twoCycle B hi hj, hBik, posPart_zero, zero_add,
    ↓reduceIte, negPart_zero, htc, Nat.cast_zero, ite_self, add_zero]
  linear_combination (if ∃ m : K, row m = i then (d k : ℤ) else (d j : ℤ)) *
    (twoCycle i k : ℤ) * posPart_sub_negPart (B (row k) j)
end AlmostMatrix

section AlmostMonomials
variable {I K F F' : Type*} [Fintype I] [Fintype K] [DecidableEq I] [CommSemiring F]
  (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (twoCycle : I → K → ℕ) (d : K → ℕ) (k : K)

/-- Almost-cluster stable outgoing monomial incorporating active 2-cycles when `B i k = 0`. -/
def almostStableOutMonomial (s : ℕ) : F :=
  ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
    x i ^ (s * ((B i k)⁻.toNat + if B i k = 0 then twoCycle i k else 0) / d k)

/-- Almost-cluster stable incoming monomial incorporating active 2-cycles when `B i k = 0`. -/
def almostStableInMonomial (s : ℕ) : F :=
  ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
    x i ^ (s * ((B i k)⁺.toNat + if B i k = 0 then twoCycle i k else 0) / d k)

theorem almostStableOutMonomial_def (s : ℕ) :
    almostStableOutMonomial row x B twoCycle d k s =
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
        x i ^ (s * ((B i k)⁻.toNat + if B i k = 0 then twoCycle i k else 0) / d k) := by rfl

theorem almostStableInMonomial_def (s : ℕ) :
    almostStableInMonomial row x B twoCycle d k s =
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i),
        x i ^ (s * ((B i k)⁺.toNat + if B i k = 0 then twoCycle i k else 0) / d k) := by rfl

@[simp, grind =] theorem almostStableOutMonomial_zero_twoCycle (s : ℕ) :
    almostStableOutMonomial row x B 0 d k s = stableOutMonomial row x B d k s := by
  simp [almostStableOutMonomial_def, stableOutMonomial_def]

@[simp, grind =] theorem almostStableInMonomial_zero_twoCycle (s : ℕ) :
    almostStableInMonomial row x B 0 d k s = stableInMonomial row x B d k s := by
  simp [almostStableInMonomial_def, stableInMonomial_def]

@[simp, grind =] theorem almostStableOutMonomial_neg (s : ℕ) :
    almostStableOutMonomial row x (-B) twoCycle d k s =
      almostStableInMonomial row x B twoCycle d k s := by
  simp [almostStableOutMonomial_def, almostStableInMonomial_def]

@[simp, grind =] theorem almostStableInMonomial_neg (s : ℕ) :
    almostStableInMonomial row x (-B) twoCycle d k s =
      almostStableOutMonomial row x B twoCycle d k s := by
  simp [almostStableOutMonomial_def, almostStableInMonomial_def]

/-- Almost-cluster exchange polynomial
$\sum_{r=0}^{d_k} p_{k,r} u_{k;>}^r \hat v_{k;>}^{[r]} u_{k;<}^{d_k - r} \hat v_{k;<}^{[d_k - r]}$
including active 2-cycle contributions between frozen `i` and mutable `k` (`B i k = 0`). -/
def almostExchangePoly (p : (k : K) → Fin (d k + 1) → F) : F :=
  ∑ r : Fin (d k + 1),
    p k r * mutableOutMonomial row x B k ^ r.1 *
      almostStableOutMonomial row x B twoCycle d k r.1 *
      mutableInMonomial row x B k ^ (d k - r.1) *
      almostStableInMonomial row x B twoCycle d k (d k - r.1)

theorem almostExchangePoly_def (p : (k : K) → Fin (d k + 1) → F) :
    almostExchangePoly row x B twoCycle d k p =
      ∑ r : Fin (d k + 1),
        p k r * mutableOutMonomial row x B k ^ r.1 *
          almostStableOutMonomial row x B twoCycle d k r.1 *
          mutableInMonomial row x B k ^ (d k - r.1) *
          almostStableInMonomial row x B twoCycle d k (d k - r.1) := by rfl

@[simp, grind =] theorem almostExchangePoly_zero_twoCycle (p : (k : K) → Fin (d k + 1) → F) :
    almostExchangePoly row x B 0 d k p = generalizedIceExchangePoly row d p x B k := by
  simp [almostExchangePoly_def, generalizedIceExchangePoly_def]

theorem almostExchangePoly_congr_of_diag_eq_zero {x y : I → F} {B : Matrix I K ℤ}
    (twoCycle : I → K → ℕ) (d : K → ℕ) {k : K} (p : (k : K) → Fin (d k + 1) → F)
    (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    almostExchangePoly row x B twoCycle d k p = almostExchangePoly row y B twoCycle d k p := by
  have hs (e : I → ℕ) : (∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ e i) =
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), y i ^ e i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hxy i ((Finset.mem_filter.mp hi).2 k).symm]
  simp only [almostExchangePoly_def, mutableOutMonomial_congr_of_diag_eq_zero hB hxy,
    mutableInMonomial_congr_of_diag_eq_zero hB hxy, almostStableOutMonomial_def,
    almostStableInMonomial_def, hs]

theorem almostExchangePoly_mutate_same [DecidableEq K] (p : (k : K) → Fin (d k + 1) → F) :
    almostExchangePoly row x (almostMatrixMutation row d twoCycle B k) twoCycle d k
        (updateReverseString d p k) =
      almostExchangePoly row x B twoCycle d k p := by
  rw [almostExchangePoly_def, almostExchangePoly_def, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrev : r.rev.1 = d k - r.1 := by simp only [Fin.val_rev]; omega
  have hmOut : mutableOutMonomial row x (almostMatrixMutation row d twoCycle B k) k =
      mutableInMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
  have hmIn : mutableInMonomial row x (almostMatrixMutation row d twoCycle B k) k =
      mutableOutMonomial row x B k := by simp [mutableOutMonomial_def, mutableInMonomial_def]
  have hsOut (s : ℕ) : almostStableOutMonomial row x (almostMatrixMutation row d twoCycle B k)
      twoCycle d k s = almostStableInMonomial row x B twoCycle d k s := by
    simp [almostStableOutMonomial_def, almostStableInMonomial_def]
  have hsIn (s : ℕ) : almostStableInMonomial row x (almostMatrixMutation row d twoCycle B k)
      twoCycle d k s = almostStableOutMonomial row x B twoCycle d k s := by
    simp [almostStableOutMonomial_def, almostStableInMonomial_def]
  simp only [Fin.revPerm_apply, updateReverseString_self, reverseString_apply, Fin.rev_rev,
    hmOut, hmIn, hsOut, hsIn, hrev, Nat.sub_sub_self (Nat.le_of_lt_succ r.2)]
  ring
end AlmostMonomials

section AlmostTuple
variable {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I] [Field F]
  (row : K ↪ I) (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → F)
  (x : I → F) (B : Matrix I K ℤ) (twoCycle : I → K → ℕ) (k : K)

/-- Almost-cluster tuple mutation of `x : I → F` in direction `k : K`, using
`almostExchangePoly`. -/
def almostTupleMutation : I → F :=
  fun i ↦ if i = row k then
    (x (row k))⁻¹ * almostExchangePoly row x B twoCycle d k p
  else x i

theorem almostTupleMutation_def :
    almostTupleMutation row d p x B twoCycle k = fun i ↦
      if i = row k then (x (row k))⁻¹ * almostExchangePoly row x B twoCycle d k p else x i := by
  rfl

@[simp, grind =] theorem almostTupleMutation_apply (i : I) :
    almostTupleMutation row d p x B twoCycle k i =
      if i = row k then (x (row k))⁻¹ * almostExchangePoly row x B twoCycle d k p else x i := by
  rfl

@[simp, grind =] theorem almostTupleMutation_zero_twoCycle :
    almostTupleMutation row d p x B 0 k = generalizedIceTupleMutation row d p x B k := by
  ext i; simp

theorem mul_almostTupleMutation_same {x : I → F} (hx : x (row k) ≠ 0) :
    x (row k) * almostTupleMutation row d p x B twoCycle k (row k) =
      almostExchangePoly row x B twoCycle d k p := by
  simp [mul_inv_cancel_left₀ hx]
end AlmostTuple

namespace AlmostIceSeed
variable {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [Field F]
  {row : K ↪ I} (s : AlmostIceSeed I K F row)
/-- Single-step mutation of an `AlmostIceSeed` in direction `k : K`. -/
def mutate (k : K) : AlmostIceSeed I K F row :=
  ⟨almostTupleMutation row s.d s.p s.x s.B s.twoCycle k,
    almostMatrixMutation row s.d s.twoCycle s.B k, s.d, updateReverseString s.d s.p k, s.twoCycle⟩
/-- Iterated left-to-right mutation of an `AlmostIceSeed` along `w : List K`. -/
def mutateWord (w : List K) : AlmostIceSeed I K F row := w.foldl AlmostIceSeed.mutate s
theorem mutate_def (k : K) : s.mutate k = ⟨almostTupleMutation row s.d s.p s.x s.B s.twoCycle k,
    almostMatrixMutation row s.d s.twoCycle s.B k, s.d, updateReverseString s.d s.p k,
    s.twoCycle⟩ := by rfl
@[simp, grind =] theorem mutate_x (k : K) :
    (s.mutate k).x = almostTupleMutation row s.d s.p s.x s.B s.twoCycle k := by rfl
@[simp, grind =] theorem mutate_B (k : K) :
    (s.mutate k).B = almostMatrixMutation row s.d s.twoCycle s.B k := by rfl
@[simp, grind =] theorem mutate_d (k : K) : (s.mutate k).d = s.d := by rfl
theorem mutate_p (k : K) : (s.mutate k).p ≍ updateReverseString s.d s.p k := by exact HEq.rfl
@[simp, grind =] theorem mutate_p_apply (k j : K) (r : Fin ((s.mutate k).d j + 1)) :
    (s.mutate k).p j r = updateReverseString s.d s.p k j (r.cast (by rw [mutate_d])) := by rfl
@[simp, grind =] theorem mutate_twoCycle (k : K) : (s.mutate k).twoCycle = s.twoCycle := by rfl
theorem mutateWord_def (w : List K) : s.mutateWord w = w.foldl AlmostIceSeed.mutate s := by rfl
@[simp, grind =] theorem mutateWord_nil : s.mutateWord [] = s := by rfl
@[simp, grind =] theorem mutateWord_cons (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := by rfl
theorem mutateWord_singleton (k : K) : s.mutateWord [k] = s.mutate k := by rfl
@[simp, grind =] theorem mutateWord_append (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := List.foldl_append
theorem effectiveInEdges_mutate_same (i : I) (k : K) : effectiveInEdges (s.mutate k) i k =
    effectiveOutEdges s k i := by simp [effectiveInEdges_def, effectiveOutEdges_def]
theorem effectiveOutEdges_mutate_same (k : K) (i : I) : effectiveOutEdges (s.mutate k) k i =
    effectiveInEdges s i k := by simp [effectiveInEdges_def, effectiveOutEdges_def]

end AlmostIceSeed

section AlmostUpperDefs
section
variable {I K F : Type*} {row : K ↪ I} (s₀ : AlmostIceSeed I K F row)
/-- All cluster and frozen variables `(s₀.mutateWord w).x i` reachable from `s₀`. -/
def AlmostIceSeed.clusterVariables [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Field F] : Set F :=
  { z | ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z }
theorem AlmostIceSeed.clusterVariables_def [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Field F] :
    s₀.clusterVariables = { z | ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z } := by rfl
@[simp, grind =] theorem AlmostIceSeed.mem_clusterVariables [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] [Field F] {s₀ : AlmostIceSeed I K F row} {z : F} :
    z ∈ s₀.clusterVariables ↔ ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z := Iff.rfl
end

/-- `R`-subalgebra of `F` generated by all variables `x i` (`i : I`) and inverses `(x (row k))⁻¹`
of mutable variables only (leaving frozen variables `i ∉ Set.range row` uninverted unless already
invertible in `R`). -/
def seedMutableLaurentSubalgebra {I K F : Type*} [Field F] (R : Type*) [CommSemiring R]
    [Algebra R F] (row : K ↪ I) (x : I → F) : Subalgebra R F :=
  Algebra.adjoin R (Set.range x ∪ Set.range (fun k : K ↦ (x (row k))⁻¹))

theorem seedMutableLaurentSubalgebra_def {I K F : Type*} [Field F] (R : Type*) [CommSemiring R]
    [Algebra R F] (row : K ↪ I) (x : I → F) :
    seedMutableLaurentSubalgebra R row x =
      Algebra.adjoin R (Set.range x ∪ Set.range (fun k : K ↦ (x (row k))⁻¹)) := by rfl

theorem mem_seedMutableLaurentSubalgebra_self {I K F : Type*} [Field F] (R : Type*) [CommSemiring R]
    [Algebra R F] (row : K ↪ I) (x : I → F) (i : I) :
    x i ∈ seedMutableLaurentSubalgebra R row x :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

theorem inv_mutable_mem_seedMutableLaurentSubalgebra {I K F : Type*} [Field F] (R : Type*)
    [CommSemiring R] [Algebra R F] (row : K ↪ I) (x : I → F) (k : K) :
    (x (row k))⁻¹ ∈ seedMutableLaurentSubalgebra R row x :=
  Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)

theorem seedMutableLaurentSubalgebra_le_seedLaurentSubalgebra {I K F : Type*} [Field F]
    (R : Type*) [CommSemiring R] [Algebra R F] (row : K ↪ I) (x : I → F) :
    seedMutableLaurentSubalgebra R row x ≤ TauCeti.seedLaurentSubalgebra R x := by
  refine Algebra.adjoin_le ?_
  rintro z (⟨i, rfl⟩ | ⟨k, rfl⟩)
  · exact TauCeti.mem_seedLaurentSubalgebra_self x i
  · exact TauCeti.inv_mem_seedLaurentSubalgebra x (row k)

namespace AlmostIceSeed
section
variable {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [Field F]
  {row : K ↪ I} (s₀ : AlmostIceSeed I K F row) (R : Type*) [CommSemiring R] [Algebra R F]
/-- The extended almost-cluster `R`-algebra of `s₀`. -/
def clusterAlgebra : Subalgebra R F :=
  Algebra.adjoin R (s₀.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s₀.x i)⁻¹ = z })
theorem clusterAlgebra_def : s₀.clusterAlgebra R = Algebra.adjoin R
    (s₀.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s₀.x i)⁻¹ = z }) := by rfl
/-- The one-step adjacent upper bound (inverting all variables). -/
def oneStepUpperBound : Subalgebra R F :=
  TauCeti.seedLaurentSubalgebra R s₀.x ⊓ ⨅ k : K, TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x
theorem oneStepUpperBound_def : s₀.oneStepUpperBound R =
    TauCeti.seedLaurentSubalgebra R s₀.x ⊓
      ⨅ k : K, TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x := by rfl
/-- The upper cluster `R`-algebra $\bigcap_w \mathcal{L}_R(\mu_w(s_0)_x)$ inverting all
variables. -/
def upperClusterAlgebra : Subalgebra R F :=
  ⨅ w : List K, TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x
theorem upperClusterAlgebra_def : s₀.upperClusterAlgebra R =
    ⨅ w : List K, TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x := by rfl
/-- The one-step adjacent upper bound over ground ring `R` (inverting mutable variables only). -/
def oneStepUpperBoundOver : Subalgebra R F :=
  seedMutableLaurentSubalgebra R row s₀.x ⊓
    ⨅ k : K, seedMutableLaurentSubalgebra R row (s₀.mutate k).x
theorem oneStepUpperBoundOver_def : s₀.oneStepUpperBoundOver R =
    seedMutableLaurentSubalgebra R row s₀.x ⊓
      ⨅ k : K, seedMutableLaurentSubalgebra R row (s₀.mutate k).x := by rfl
/-- The upper cluster `R`-algebra $\bigcap_w R[(\mu_w(s_0)_x)^{\pm 1}_{\mathrm{mut}}]$ over ground
ring `R` (inverting only mutable variables, matching `\S\ref{sec:genclust}` and
`\S\ref{outline}.6`). -/
def upperClusterAlgebraOver : Subalgebra R F :=
  ⨅ w : List K, seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x
theorem upperClusterAlgebraOver_def : s₀.upperClusterAlgebraOver R =
    ⨅ w : List K, seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x := by rfl
end
section
variable {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [Field F]
  {row : K ↪ I} {s₀ : AlmostIceSeed I K F row} {R : Type*} [CommSemiring R] [Algebra R F]
@[simp, grind =] theorem mem_oneStepUpperBound {z : F} :
    z ∈ s₀.oneStepUpperBound R ↔ z ∈ TauCeti.seedLaurentSubalgebra R s₀.x ∧
      ∀ k : K, z ∈ TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x := by
  simp [oneStepUpperBound_def]
@[simp, grind =] theorem mem_upperClusterAlgebra {z : F} :
    z ∈ s₀.upperClusterAlgebra R ↔
      ∀ w : List K, z ∈ TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x := by
  simp [upperClusterAlgebra_def]
@[simp, grind =] theorem mem_oneStepUpperBoundOver {z : F} :
    z ∈ s₀.oneStepUpperBoundOver R ↔ z ∈ seedMutableLaurentSubalgebra R row s₀.x ∧
      ∀ k : K, z ∈ seedMutableLaurentSubalgebra R row (s₀.mutate k).x := by
  simp [oneStepUpperBoundOver_def]
@[simp, grind =] theorem mem_upperClusterAlgebraOver {z : F} :
    z ∈ s₀.upperClusterAlgebraOver R ↔
      ∀ w : List K, z ∈ seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x := by
  simp [upperClusterAlgebraOver_def]
theorem upperClusterAlgebra_le_oneStepUpperBound :
    s₀.upperClusterAlgebra R ≤ s₀.oneStepUpperBound R :=
  le_inf (iInf_le_of_le [] (by rw [mutateWord_nil]))
    (le_iInf fun k ↦ iInf_le_of_le [k] (by rw [mutateWord_singleton]))
theorem oneStepUpperBound_le_seedLaurentSubalgebra :
    s₀.oneStepUpperBound R ≤ TauCeti.seedLaurentSubalgebra R s₀.x := inf_le_left
theorem upperClusterAlgebraOver_le_oneStepUpperBoundOver :
    s₀.upperClusterAlgebraOver R ≤ s₀.oneStepUpperBoundOver R :=
  le_inf (iInf_le_of_le [] (by rw [mutateWord_nil]))
    (le_iInf fun k ↦ iInf_le_of_le [k] (by rw [mutateWord_singleton]))
theorem upperClusterAlgebraOver_le_upperClusterAlgebra :
    s₀.upperClusterAlgebraOver R ≤ s₀.upperClusterAlgebra R :=
  iInf_mono fun w ↦ seedMutableLaurentSubalgebra_le_seedLaurentSubalgebra R row (s₀.mutateWord w).x
end
end AlmostIceSeed
end AlmostUpperDefs

/-- Involutivity of `AlmostIceSeed.mutate` under `s.B (row k) k = 0`, `s.x (row k) ≠ 0`, and
`almostExchangePoly row s.x s.B s.twoCycle s.d k s.p ≠ 0`. -/
theorem almostSeed_mutate_mutate {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] [Field F] {row : K ↪ I} (s : AlmostIceSeed I K F row) {k : K}
    (hB : s.B (row k) k = 0) (hx : s.x (row k) ≠ 0)
    (hE : almostExchangePoly row s.x s.B s.twoCycle s.d k s.p ≠ 0) :
    (s.mutate k).mutate k = s := by
  have hex : almostExchangePoly row (s.mutate k).x (s.mutate k).B (s.mutate k).twoCycle
      (s.mutate k).d k (s.mutate k).p = almostExchangePoly row s.x s.B s.twoCycle s.d k s.p := by
    have hcongr := almostExchangePoly_congr_of_diag_eq_zero row (x := (s.mutate k).x) (y := s.x)
      (B := (s.mutate k).B) s.twoCycle s.d (k := k) (updateReverseString s.d s.p k) (by simp [hB])
      (fun _ hi ↦ by simp [hi])
    change almostExchangePoly row (s.mutate k).x (s.mutate k).B s.twoCycle s.d k
        (updateReverseString s.d s.p k) =
      almostExchangePoly row s.x s.B s.twoCycle s.d k s.p
    rw [hcongr]
    exact almostExchangePoly_mutate_same row s.x s.B s.twoCycle s.d k s.p
  refine AlmostIceSeed.ext ?_ (by simp) rfl
    (heq_of_eq (updateReverseString_updateReverseString s.d s.p k)) rfl
  ext i; by_cases hi : i = row k
  · subst hi; simp only [AlmostIceSeed.mutate_x, almostTupleMutation_apply, ↓reduceIte]
    rw [← AlmostIceSeed.mutate_x, hex, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (inv_ne_zero hx) hE),
      mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  · simp [hi]
end AlmostIce

/-! ### 6. Upper Cluster Algebra, Log-Canonicality, and Concrete Witnesses -/

namespace GeneralizedIceSeed
variable {I K F : Type*} [Fintype I] [Fintype K] [DecidableEq I] [Field F] {row : K ↪ I}
theorem generalizedIceExchangePoly_mem_seedLaurentSubalgebra {R : Type*} [CommSemiring R]
    [Algebra R F] (s : GeneralizedIceSeed I K F row) {k : K}
    (hp : ∀ r, s.p k r ∈ TauCeti.seedLaurentSubalgebra R s.x) :
    generalizedIceExchangePoly row s.d s.p s.x s.B k ∈ TauCeti.seedLaurentSubalgebra R s.x := by
  have hx i := TauCeti.mem_seedLaurentSubalgebra_self (R := R) s.x i
  rw [generalizedIceExchangePoly_def]
  exact Subalgebra.sum_mem _ fun r _ ↦ Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hp r)
      (Subalgebra.pow_mem _ (Subalgebra.prod_mem _ fun _ _ ↦ Subalgebra.pow_mem _ (hx _) _) _))
      (Subalgebra.prod_mem _ fun _ _ ↦ Subalgebra.pow_mem _ (hx _) _))
    (Subalgebra.pow_mem _ (Subalgebra.prod_mem _ fun _ _ ↦ Subalgebra.pow_mem _ (hx _) _) _))
    (Subalgebra.prod_mem _ fun _ _ ↦ Subalgebra.pow_mem _ (hx _) _)

section UpperDefs
variable [DecidableEq K] (s₀ : GeneralizedIceSeed I K F row)
/-- All cluster and frozen variables `(s₀.mutateWord w).x i` reachable from `s₀`. -/
def clusterVariables : Set F := { z | ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z }
theorem clusterVariables_def :
    s₀.clusterVariables = { z | ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z } := by rfl
@[simp, grind =] theorem mem_clusterVariables {s₀ : GeneralizedIceSeed I K F row} {z : F} :
    z ∈ s₀.clusterVariables ↔ ∃ (w : List K) (i : I), (s₀.mutateWord w).x i = z := Iff.rfl
section
variable (R : Type*) [CommSemiring R] [Algebra R F]
/-- The extended generalized cluster `R`-algebra of `s₀`. -/
def clusterAlgebra : Subalgebra R F :=
  Algebra.adjoin R (s₀.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s₀.x i)⁻¹ = z })
theorem clusterAlgebra_def : s₀.clusterAlgebra R = Algebra.adjoin R
    (s₀.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s₀.x i)⁻¹ = z }) := by rfl
/-- The one-step adjacent upper bound (inverting all variables). -/
def oneStepUpperBound : Subalgebra R F :=
  TauCeti.seedLaurentSubalgebra R s₀.x ⊓ ⨅ k : K, TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x
theorem oneStepUpperBound_def : s₀.oneStepUpperBound R =
    TauCeti.seedLaurentSubalgebra R s₀.x ⊓
      ⨅ k : K, TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x := by rfl
/-- The upper cluster `R`-algebra $\bigcap_w \mathcal{L}_R(\mu_w(s_0)_x)$ inverting all
variables. -/
def upperClusterAlgebra : Subalgebra R F :=
  ⨅ w : List K, TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x
theorem upperClusterAlgebra_def : s₀.upperClusterAlgebra R =
    ⨅ w : List K, TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x := by rfl
/-- The one-step adjacent upper bound over ground ring `R` (inverting mutable variables only). -/
def oneStepUpperBoundOver : Subalgebra R F :=
  seedMutableLaurentSubalgebra R row s₀.x ⊓
    ⨅ k : K, seedMutableLaurentSubalgebra R row (s₀.mutate k).x
theorem oneStepUpperBoundOver_def : s₀.oneStepUpperBoundOver R =
    seedMutableLaurentSubalgebra R row s₀.x ⊓
      ⨅ k : K, seedMutableLaurentSubalgebra R row (s₀.mutate k).x := by rfl
/-- The upper cluster `R`-algebra $\bigcap_w R[(\mu_w(s_0)_x)^{\pm 1}_{\mathrm{mut}}]$ over ground
ring `R` (inverting only mutable variables while leaving uninverted frozen variables in `R`,
matching `\S\ref{sec:genclust}`). -/
def upperClusterAlgebraOver : Subalgebra R F :=
  ⨅ w : List K, seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x
theorem upperClusterAlgebraOver_def : s₀.upperClusterAlgebraOver R =
    ⨅ w : List K, seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x := by rfl
end
variable {R : Type*} [CommSemiring R] [Algebra R F]
@[simp, grind =] theorem mem_oneStepUpperBound {s₀ : GeneralizedIceSeed I K F row} {z : F} :
    z ∈ s₀.oneStepUpperBound R ↔ z ∈ TauCeti.seedLaurentSubalgebra R s₀.x ∧
      ∀ k : K, z ∈ TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x := by
  simp [oneStepUpperBound_def]
@[simp, grind =] theorem mem_upperClusterAlgebra {s₀ : GeneralizedIceSeed I K F row} {z : F} :
    z ∈ s₀.upperClusterAlgebra R ↔
      ∀ w : List K, z ∈ TauCeti.seedLaurentSubalgebra R (s₀.mutateWord w).x := by
  simp [upperClusterAlgebra_def]
@[simp, grind =] theorem mem_oneStepUpperBoundOver {s₀ : GeneralizedIceSeed I K F row} {z : F} :
    z ∈ s₀.oneStepUpperBoundOver R ↔ z ∈ seedMutableLaurentSubalgebra R row s₀.x ∧
      ∀ k : K, z ∈ seedMutableLaurentSubalgebra R row (s₀.mutate k).x := by
  simp [oneStepUpperBoundOver_def]
@[simp, grind =] theorem mem_upperClusterAlgebraOver {s₀ : GeneralizedIceSeed I K F row} {z : F} :
    z ∈ s₀.upperClusterAlgebraOver R ↔
      ∀ w : List K, z ∈ seedMutableLaurentSubalgebra R row (s₀.mutateWord w).x := by
  simp [upperClusterAlgebraOver_def]
theorem upperClusterAlgebra_le_oneStepUpperBound :
    s₀.upperClusterAlgebra R ≤ s₀.oneStepUpperBound R :=
  le_inf (iInf_le_of_le [] (by rw [mutateWord_nil]))
    (le_iInf fun k ↦ iInf_le_of_le [k] (by rw [mutateWord_singleton]))
theorem oneStepUpperBound_le_seedLaurentSubalgebra :
    s₀.oneStepUpperBound R ≤ TauCeti.seedLaurentSubalgebra R s₀.x := inf_le_left
theorem upperClusterAlgebraOver_le_oneStepUpperBoundOver :
    s₀.upperClusterAlgebraOver R ≤ s₀.oneStepUpperBoundOver R :=
  le_inf (iInf_le_of_le [] (by rw [mutateWord_nil]))
    (le_iInf fun k ↦ iInf_le_of_le [k] (by rw [mutateWord_singleton]))
theorem upperClusterAlgebraOver_le_upperClusterAlgebra :
    s₀.upperClusterAlgebraOver R ≤ s₀.upperClusterAlgebra R :=
  iInf_mono fun w ↦ seedMutableLaurentSubalgebra_le_seedLaurentSubalgebra R row (s₀.mutateWord w).x
theorem frozen_mem_upperClusterAlgebraOver {i : I} (hi : i ∉ Set.range row) :
    s₀.x i ∈ s₀.upperClusterAlgebraOver R := mem_upperClusterAlgebraOver.mpr fun w ↦
  s₀.mutateWord_x_frozen w hi ▸ mem_seedMutableLaurentSubalgebra_self R row _ i
theorem frozen_mem_upperClusterAlgebra {i : I} (hi : i ∉ Set.range row) :
    s₀.x i ∈ s₀.upperClusterAlgebra R := mem_upperClusterAlgebra.mpr fun w ↦
  s₀.mutateWord_x_frozen w hi ▸ TauCeti.mem_seedLaurentSubalgebra_self _ i
theorem inv_frozen_mem_upperClusterAlgebra {i : I} (hi : i ∉ Set.range row) :
    (s₀.x i)⁻¹ ∈ s₀.upperClusterAlgebra R := mem_upperClusterAlgebra.mpr fun w ↦
  s₀.mutateWord_x_frozen w hi ▸ TauCeti.inv_mem_seedLaurentSubalgebra _ i
theorem mutate_vars_mem_seedLaurentSubalgebra {k : K}
    (hp : ∀ r, s₀.p k r ∈ TauCeti.seedLaurentSubalgebra R s₀.x) (i : I) :
    (s₀.mutate k).x i ∈ TauCeti.seedLaurentSubalgebra R s₀.x := by
  by_cases hi : i = row k
  · subst hi; simp only [mutate_x, generalizedIceTupleMutation_apply, ↓reduceIte]
    exact Subalgebra.mul_mem _ (TauCeti.inv_mem_seedLaurentSubalgebra _ _)
      (s₀.generalizedIceExchangePoly_mem_seedLaurentSubalgebra hp)
  · simp [hi, TauCeti.mem_seedLaurentSubalgebra_self]
theorem vars_mem_oneStepUpperBound (hB : ∀ k, s₀.B (row k) k = 0) (hx : ∀ k, s₀.x (row k) ≠ 0)
    (hE : ∀ k, generalizedIceExchangePoly row s₀.d s₀.p s₀.x s₀.B k ≠ 0)
    (hp : ∀ k r, s₀.p k r ∈ TauCeti.seedLaurentSubalgebra R (s₀.mutate k).x) (i : I) :
    s₀.x i ∈ s₀.oneStepUpperBound R := by
  refine mem_oneStepUpperBound.mpr ⟨TauCeti.mem_seedLaurentSubalgebra_self _ i, fun k ↦ ?_⟩
  rw [← show ((s₀.mutate k).mutate k).x i = s₀.x i by rw [s₀.mutate_mutate (hB k) (hx k) (hE k)]]
  exact (s₀.mutate k).mutate_vars_mem_seedLaurentSubalgebra (k := k) (fun r ↦ by
    rw [mutate_p_apply, updateReverseString_self, reverseString_apply]; exact hp k _) i
end UpperDefs
end GeneralizedIceSeed

section LogCanonical
section
variable {I A : Type*} [Mul A] [SMul ℤ A] (br : A → A → A) (x : I → A) (ω : Matrix I I ℤ)
/-- A bracket `br` is *log-canonical* wrt `x` and `ω` if `br (x i) (x j) = ω i j • (x i * x j)`. -/
def IsLogCanonical : Prop := ∀ i j : I, br (x i) (x j) = ω i j • (x i * x j)
theorem isLogCanonical_def :
    IsLogCanonical br x ω = ∀ i j : I, br (x i) (x j) = ω i j • (x i * x j) := by rfl
@[simp, grind =] theorem isLogCanonical_iff :
    IsLogCanonical br x ω ↔ ∀ i j : I, br (x i) (x j) = ω i j • (x i * x j) := Iff.rfl
end
/-- Skew-symmetry of `br` forces skew-symmetry `ωᵀ = -ω` when all `x i ≠ 0`. -/
theorem IsLogCanonical.skew_matrix {I A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {br : A → A → A} {x : I → A} {ω : Matrix I I ℤ} (h : IsLogCanonical br x ω)
    (hskew : ∀ a b, br a b = -br b a) (hx : ∀ i, x i ≠ 0) : ωᵀ = -ω := by
  ext i j; have h1 : ω j i • (x j * x i) = -(ω i j • (x i * x j)) := by rw [← h j i, ← h i j, hskew]
  rw [mul_comm (x j) (x i), ← neg_smul, zsmul_eq_mul, zsmul_eq_mul] at h1
  exact Int.cast_injective (by
    simpa [Int.cast_neg] using mul_right_cancel₀ (mul_ne_zero (hx i) (hx j)) h1)

variable {I R : Type*} [Fintype I] [CommRing R] (ω : Matrix I I ℤ)
/-- Canonical log-canonical Poisson bracket on `MvPolynomial I R` associated to `ω`. -/
noncomputable def logCanonicalMvBracket (f g : MvPolynomial I R) : MvPolynomial I R :=
  ∑ i : I, ∑ j : I, ω i j •
    (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.pderiv i f * MvPolynomial.pderiv j g)
theorem logCanonicalMvBracket_def (f g : MvPolynomial I R) : logCanonicalMvBracket ω f g =
    ∑ i : I, ∑ j : I, ω i j • (MvPolynomial.X i * MvPolynomial.X j *
      MvPolynomial.pderiv i f * MvPolynomial.pderiv j g) := by rfl
@[simp, grind =] theorem logCanonicalMvBracket_X_X (a b : I) :
    logCanonicalMvBracket ω (MvPolynomial.X a : MvPolynomial I R) (MvPolynomial.X b) =
      ω a b • (MvPolynomial.X a * MvPolynomial.X b) := by
  classical
  rw [logCanonicalMvBracket_def, Finset.sum_eq_single a _ (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
  · rw [Finset.sum_eq_single b _ (fun hb ↦ (hb (Finset.mem_univ b)).elim)]; · simp
    · intro j _ hjb; simp [MvPolynomial.pderiv_X_of_ne hjb.symm]
  · intro i _ hia; simp [MvPolynomial.pderiv_X_of_ne hia.symm]
theorem isLogCanonical_logCanonicalMvBracket :
    IsLogCanonical (logCanonicalMvBracket ω) (MvPolynomial.X : I → MvPolynomial I R) ω :=
  fun a b ↦ logCanonicalMvBracket_X_X ω a b
theorem logCanonicalMvBracket_skew {ω : Matrix I I ℤ} (hω : ωᵀ = -ω) (f g : MvPolynomial I R) :
    logCanonicalMvBracket ω f g = -logCanonicalMvBracket ω g f := by
  rw [logCanonicalMvBracket_def, logCanonicalMvBracket_def, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ω j i = -ω i j from congr_fun (congr_fun hω i) j, neg_smul]; congr 2; ring
theorem logCanonicalMvBracket_mul_left (f₁ f₂ g : MvPolynomial I R) :
    logCanonicalMvBracket ω (f₁ * f₂) g =
      f₁ * logCanonicalMvBracket ω f₂ g + f₂ * logCanonicalMvBracket ω f₁ g := by
  simp only [logCanonicalMvBracket_def, Derivation.leibniz, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zsmul_eq_mul]; ring
end LogCanonical

section Witnesses
private lemma generalizedIceExchangePoly_pos {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (row : K ↪ I) (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → ℚ) {x : I → ℚ}
    (hx : ∀ i, 0 < x i) (B : Matrix I K ℤ) {k : K} (hp0 : p k 0 = 1) (hp : ∀ r, 0 ≤ p k r) :
    0 < generalizedIceExchangePoly row d p x B k := by
  have hm (e : K → ℕ) : (0 : ℚ) < ∏ j : K, x (row j) ^ e j :=
    Finset.prod_pos fun _ _ ↦ pow_pos (hx _) _
  have hs (e : I → ℕ) : (0 : ℚ) <
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ e i :=
    Finset.prod_pos fun _ _ ↦ pow_pos (hx _) _
  rw [generalizedIceExchangePoly_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r _ ↦ ?_) (Finset.mem_univ (0 : Fin _)))
  · simp only [Fin.val_zero, hp0, pow_zero, mul_one, one_mul, stableOutMonomial_zero, tsub_zero]
    exact mul_pos (pow_pos (hm _) _) (hs _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp r) (pow_nonneg (hm _).le _))
      (hs _).le) (pow_nonneg (hm _).le _)) (hs _).le

private lemma almostExchangePoly_pos {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (row : K ↪ I) (d : K → ℕ) (p : (k : K) → Fin (d k + 1) → ℚ) {x : I → ℚ}
    (hx : ∀ i, 0 < x i) (B : Matrix I K ℤ) (twoCycle : I → K → ℕ) {k : K} (hp0 : p k 0 = 1)
    (hp : ∀ r, 0 ≤ p k r) :
    0 < almostExchangePoly row x B twoCycle d k p := by
  have hm (e : K → ℕ) : (0 : ℚ) < ∏ j : K, x (row j) ^ e j :=
    Finset.prod_pos fun _ _ ↦ pow_pos (hx _) _
  have hs (e : I → ℕ) : (0 : ℚ) <
      ∏ i ∈ Finset.univ.filter (fun i : I ↦ ∀ j : K, row j ≠ i), x i ^ e i :=
    Finset.prod_pos fun _ _ ↦ pow_pos (hx _) _
  rw [almostExchangePoly_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r _ ↦ ?_) (Finset.mem_univ (0 : Fin _)))
  · simp only [Fin.val_zero, hp0, pow_zero, mul_one, one_mul, tsub_zero,
      almostStableOutMonomial_def, almostStableInMonomial_def]
    exact mul_pos (mul_pos (hs _) (pow_pos (hm _) _)) (hs _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp r) (pow_nonneg (hm _).le _))
      (hs _).le) (pow_nonneg (hm _).le _)) (hs _).le

/-- Non-palindromic degree-`3` generalized ice seed over `ℚ` with mutable `0` and frozen `1`. -/
def nonPalindromicDegreeThreeIceSeed :
    GeneralizedIceSeed (Fin 2) (Fin 1) ℚ (Fin.castSuccEmb (n := 1)) where
  x := ![2, 3]; B := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  d := fun _ ↦ 3; p := fun _ ↦ ![1, 2, 5, 1]
theorem nonPalindromicDegreeThreeIceSeed_def : nonPalindromicDegreeThreeIceSeed =
    ⟨![2, 3], Matrix.of fun i _ ↦ if i = 0 then 0 else 1, fun _ ↦ 3,
      fun _ ↦ ![1, 2, 5, 1]⟩ := by rfl
private lemma nonPalindromicDegreeThreeIceSeed_poly_pos :
    0 < generalizedIceExchangePoly (Fin.castSuccEmb (n := 1)) nonPalindromicDegreeThreeIceSeed.d
      nonPalindromicDegreeThreeIceSeed.p nonPalindromicDegreeThreeIceSeed.x
      nonPalindromicDegreeThreeIceSeed.B 0 :=
  generalizedIceExchangePoly_pos _ _ _
    (fun i ↦ by fin_cases i <;> [exact zero_lt_two; (change (0 : ℚ) < 3; norm_num)]) _ rfl
    fun r ↦ by fin_cases r <;> [exact zero_le_one; exact zero_le_two;
      (change (0 : ℚ) ≤ 5; norm_num); exact zero_le_one]
/-- Positive witness: non-palindromic `d = 3` seed with involutive mutation. -/
theorem nonPalindromicDegreeThreeIceSeed_witness :
    IsPositiveMult nonPalindromicDegreeThreeIceSeed.d ∧
    IsEndpointNormalized nonPalindromicDegreeThreeIceSeed.d nonPalindromicDegreeThreeIceSeed.p ∧
    ¬ TauCeti.IsReciprocalCoeffs (nonPalindromicDegreeThreeIceSeed.p 0) ∧
    (nonPalindromicDegreeThreeIceSeed.mutate 0).mutate 0 = nonPalindromicDegreeThreeIceSeed := by
  refine ⟨fun _ ↦ by simp [nonPalindromicDegreeThreeIceSeed_def], fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ?_,
    nonPalindromicDegreeThreeIceSeed.mutate_mutate (k := 0) rfl (by change (2 : ℚ) ≠ 0; norm_num)
      nonPalindromicDegreeThreeIceSeed_poly_pos.ne'⟩
  have h1 := h.2.2 1; change (5 : ℚ) = 2 at h1; norm_num at h1
theorem nonPalindromicDegreeThreeIceSeed_mem_oneStepUpperBound (i : Fin 2) :
    nonPalindromicDegreeThreeIceSeed.x i ∈
      nonPalindromicDegreeThreeIceSeed.oneStepUpperBound ℤ :=
  nonPalindromicDegreeThreeIceSeed.vars_mem_oneStepUpperBound (fun k ↦ by fin_cases k; rfl)
    (fun k ↦ by fin_cases k; change (2 : ℚ) ≠ 0; norm_num)
    (fun k ↦ by fin_cases k; exact nonPalindromicDegreeThreeIceSeed_poly_pos.ne')
    (fun k r ↦ by fin_cases k; fin_cases r <;> exact Subalgebra.natCast_mem _ _) i

/-- Positive regular pullback witness on `Fin 2, Fin 2, Fin 1` over `ℚ`. -/
theorem regularPullback_yVar_witness :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let lam : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![1, 0]
    let u : Fin 2 → ℚ := ![1, 1]; let w : Fin 1 → ℚ := ![2]
    yVar (Sum.elim u w) (regularPullbackMatrix B lam) 1 =
      yVar (fun i ↦ u i / ∏ p : Fin 1, w p ^ lam p i) B 1 :=
  regularPullback_yVar_eq _ _ (fun i ↦ by fin_cases i <;> norm_num)
    (fun p ↦ by fin_cases p; norm_num) (fun _ ↦ rfl) 1

/-- Three-vertex almost-cluster seed (`(1,1)`, `(2,1)`, frozen `B`) with `n = 4, d = 3`. -/
def almostThreeVertexSeed :
    AlmostIceSeed (Fin 3) (Fin 2) ℚ (Fin.castSuccEmb (n := 2)) where
  x := ![2, 3, 5]
  B := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  d := ![3, 1]
  p := fun k ↦ match k with | ⟨0, _⟩ => ![1, 2, 5, 1] | ⟨1, _⟩ => ![1, 1]
  twoCycle := fun i k ↦ if i = 2 ∧ k = 0 then 1 else 0
theorem almostThreeVertexSeed_def : almostThreeVertexSeed = ⟨![2, 3, 5],
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0,
    ![3, 1], fun k ↦ match k with | ⟨0, _⟩ => ![1, 2, 5, 1] | ⟨1, _⟩ => ![1, 1],
    fun i k ↦ if i = 2 ∧ k = 0 then 1 else 0⟩ := by rfl
/-- Mutating `almostThreeVertexSeed` at `0` preserves `(1,1) ↔ B`, adds `B → (2,1)`, and
multiplies both endpoint terms of the exchange polynomial by `x_2 = 5`. -/
theorem almostThreeVertexSeed_mutate_zero_twoCycle :
    (almostThreeVertexSeed.mutate 0).B 2 0 = 0 ∧
    effectiveInEdges (almostThreeVertexSeed.mutate 0) 2 0 = 1 ∧
    effectiveOutEdges (almostThreeVertexSeed.mutate 0) 0 2 = 1 ∧
    (almostThreeVertexSeed.mutate 0).B 2 1 = 1 ∧
    almostExchangePoly Fin.castSuccEmb almostThreeVertexSeed.x almostThreeVertexSeed.B
      almostThreeVertexSeed.twoCycle almostThreeVertexSeed.d 0 almostThreeVertexSeed.p =
      (5 : ℚ) * 1 + 2 * 3 + 5 * 9 + 5 * 27 := by
  have hb20 : (almostThreeVertexSeed.mutate 0).B 2 0 = 0 := by
    rw [AlmostIceSeed.mutate_B, almostMatrixMutation_apply_col]; simp [almostThreeVertexSeed_def]
  have hb21 : (almostThreeVertexSeed.mutate 0).B 2 1 = 1 := by
    rw [AlmostIceSeed.mutate_B, almostMatrixMutation_apply_of_twoCycle _ _ _ _ (by decide)
      (by decide) rfl rfl]; simp [almostThreeVertexSeed_def]
  refine ⟨hb20, by simp [effectiveInEdges_def, almostThreeVertexSeed_def],
    by simp [effectiveOutEdges_def, almostThreeVertexSeed_def], hb21, ?_⟩
  rw [almostExchangePoly_def, Finset.sum_fin_eq_sum_range]
  simp only [almostThreeVertexSeed_def, mutableOutMonomial_def, mutableInMonomial_def,
    almostStableOutMonomial_def, almostStableInMonomial_def, Matrix.cons_val_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.prod_filter]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp [almostThreeVertexSeed]
  norm_num
/-- Mutating `(almostThreeVertexSeed.mutate 0)` at `1` cancels the 2-cycle to `3`. -/
theorem almostThreeVertexSeed_mutate_zero_one_cancels :
    ((almostThreeVertexSeed.mutate 0).mutate 1).B 2 0 = 3 ∧
    effectiveInEdges ((almostThreeVertexSeed.mutate 0).mutate 1) 2 0 = 3 ∧
    effectiveOutEdges ((almostThreeVertexSeed.mutate 0).mutate 1) 0 2 = 0 := by
  have hb10 : (almostThreeVertexSeed.mutate 0).B 1 0 = 1 := by
    rw [AlmostIceSeed.mutate_B, almostMatrixMutation_apply_col]; simp [almostThreeVertexSeed_def]
  have h20 : ((almostThreeVertexSeed.mutate 0).mutate 1).B 2 0 = 3 := by
    rw [AlmostIceSeed.mutate_B, almostMatrixMutation_apply_of_ne _ _ _ _ (by decide) (by decide),
      show (Fin.castSuccEmb (n := 2) 1 : Fin 3) = 1 from rfl,
      almostThreeVertexSeed_mutate_zero_twoCycle.1,
      almostThreeVertexSeed_mutate_zero_twoCycle.2.2.2.1, hb10]
    simp [almostThreeVertexSeed_def]
  exact ⟨h20, by simp [effectiveInEdges_def, h20], by simp [effectiveOutEdges_def, h20]⟩
/-- Involutivity witness on `almostThreeVertexSeed` at `0` and after mutating `0`, at `1`. -/
theorem almostThreeVertexSeed_mutate_mutate :
    (almostThreeVertexSeed.mutate 0).mutate 0 = almostThreeVertexSeed ∧
    ((almostThreeVertexSeed.mutate 0).mutate 1).mutate 1 = almostThreeVertexSeed.mutate 0 := by
  have hx0 i : 0 < almostThreeVertexSeed.x i := by
    fin_cases i <;> [exact zero_lt_two; (change (0 : ℚ) < 3; norm_num);
      (change (0 : ℚ) < 5; norm_num)]
  have hpoly0 : 0 < almostExchangePoly Fin.castSuccEmb almostThreeVertexSeed.x
      almostThreeVertexSeed.B almostThreeVertexSeed.twoCycle almostThreeVertexSeed.d 0
      almostThreeVertexSeed.p :=
    almostExchangePoly_pos _ _ _ hx0 _ _ rfl fun r ↦ by
      fin_cases r <;> [exact zero_le_one; exact zero_le_two;
        (change (0 : ℚ) ≤ 5; norm_num); exact zero_le_one]
  have hx1 i : 0 < (almostThreeVertexSeed.mutate 0).x i := by
    rw [AlmostIceSeed.mutate_x, almostTupleMutation_apply]; split_ifs
    · exact mul_pos (inv_pos.mpr (hx0 _)) hpoly0
    · exact hx0 i
  have hb11 : (almostThreeVertexSeed.mutate 0).B (Fin.castSuccEmb 1) 1 = 0 := by
    rw [AlmostIceSeed.mutate_B, almostMatrixMutation_apply_of_ne _ _ _ _ (by decide) (by decide)]
    simp [almostThreeVertexSeed_def]
  have hpoly1 : 0 < almostExchangePoly Fin.castSuccEmb (almostThreeVertexSeed.mutate 0).x
      (almostThreeVertexSeed.mutate 0).B (almostThreeVertexSeed.mutate 0).twoCycle
      (almostThreeVertexSeed.mutate 0).d 1 (almostThreeVertexSeed.mutate 0).p :=
    almostExchangePoly_pos _ _ _ hx1 _ _ rfl fun r ↦ by fin_cases r <;> exact zero_le_one
  exact ⟨almostSeed_mutate_mutate almostThreeVertexSeed (k := 0) rfl (hx0 _).ne' hpoly0.ne',
    almostSeed_mutate_mutate (almostThreeVertexSeed.mutate 0) (k := 1) hb11 (hx1 _).ne' hpoly1.ne'⟩

/-- Positive and negative witnesses for `IsLogCanonical` on `Fin 2`. -/
theorem exists_isLogCanonical_and_not :
    (∃ ω : Matrix (Fin 2) (Fin 2) ℤ,
      IsLogCanonical (logCanonicalMvBracket ω) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ)
        ω ∧ ωᵀ = -ω) ∧
    ∃ (br : ℚ → ℚ → ℚ) (x : Fin 2 → ℚ) (ω : Matrix (Fin 2) (Fin 2) ℤ),
      ¬ IsLogCanonical br x ω := by
  refine ⟨⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0,
    isLogCanonical_logCanonicalMvBracket _, ?_⟩,
    fun a b ↦ a + b, ![1, 1], 0, fun h ↦ by have h0 := h 0 0; norm_num at h0⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide
end Witnesses

end ClusterAlgebra
