module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Explicit Holomorphic Discrete-Series Branching for Unitary Symmetric Pairs
Jakobsen–Vergne, Gross–Wallach, and Kobayashi holomorphic discrete-series branching law for
`(U(p, q + 1), U(p, q))`, Bargmann–Fock Parseval identity, and Gan–Gross–Prasad sign equivalence. -/

@[expose] public section
namespace RepresentationTheory.RealReductive.HolomorphicChamberBranch
/-! ### 1. Half-Integer Cosets, `ρ`-Shifts, and Holomorphic Chambers -/
section HalfIntegerCosets
/-- Membership of `x : ℚ` in the ambient `U(p, q + 1)` coset `ℤ + (p + q) / 2`. -/
def InAmbientCoset (p q : ℕ) (x : ℚ) : Prop :=
  ∃ k : ℤ, 2 * x = 2 * (k : ℚ) + (((p + q) % 2 : ℕ) : ℚ)
/-- Membership of `y : ℚ` in the subgroup `U(p, q)` coset `ℤ + (p + q - 1) / 2`. -/
def InSubgroupCoset (p q : ℕ) (y : ℚ) : Prop :=
  ∃ k : ℤ, 2 * y = 2 * (k : ℚ) + (((p + q + 1) % 2 : ℕ) : ℚ)
/-- Computable denominator-and-parity criterion for half-integer coset equations `2x = 2k + r`. -/
theorem coset_double_iff_den_dvd (r : ℕ) (x : ℚ) : (∃ k : ℤ, 2 * x = 2 * (k : ℚ) + (r : ℚ)) ↔
    (2 * x - (r : ℚ)).den = 1 ∧ 2 ∣ (2 * x - (r : ℚ)).num := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨hden, m, hm⟩ => ⟨m, ?_⟩⟩
  · have hsub : 2 * x - (r : ℚ) = ((2 * k : ℤ) : ℚ) := by
      push_cast
      linarith
    rw [hsub, Rat.den_intCast, Rat.num_intCast]
    exact ⟨rfl, dvd_mul_right 2 k⟩
  · have hrat := Rat.intCast_num_of_den_eq_one hden
    rw [hm] at hrat
    push_cast at hrat
    linarith
/-- Decidability of `InAmbientCoset p q x`. -/
scoped instance instDecidableAmbientCoset (p q : ℕ) (x : ℚ) : Decidable (InAmbientCoset p q x) :=
  decidable_of_iff _ (coset_double_iff_den_dvd ((p + q) % 2) x).symm
/-- Decidability of `InSubgroupCoset p q y`. -/
scoped instance instDecidableSubgroupCoset (p q : ℕ) (y : ℚ) : Decidable (InSubgroupCoset p q y) :=
  decidable_of_iff _ (coset_double_iff_den_dvd ((p + q + 1) % 2) y).symm
/-- Ambient `U(p, q + 1)` and subgroup `U(p, q)` Harish-Chandra cosets are strictly disjoint. -/
theorem ambient_ne_subgroup_of_coset {p q : ℕ} {x y : ℚ} (hx : InAmbientCoset p q x)
    (hy : InSubgroupCoset p q y) : x ≠ y := by
  rintro rfl
  rcases hx with ⟨k, hk⟩
  rcases hy with ⟨m, hm⟩
  set r : ℕ := (p + q) % 2
  set s : ℕ := (p + q + 1) % 2
  have hrs : (r : ℚ) + (s : ℚ) = 1 := by exact_mod_cast (show r + s = 1 by omega)
  have hq : ((2 * (k - m) + (r : ℤ) - (s : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    linarith
  have hz : 2 * (k - m) + (r : ℤ) - (s : ℤ) = 0 := by exact_mod_cast hq
  omega
/-- Any two rational numbers in `InAmbientCoset p q` differ by an integer. -/
theorem sub_int_of_inAmbientCoset {p q : ℕ} {x y : ℚ} (hx : InAmbientCoset p q x)
    (hy : InAmbientCoset p q y) : ∃ d : ℤ, x - y = (d : ℚ) := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨kx - ky, ?_⟩
  push_cast
  linarith
/-- Shifting an ambient coset element upward by `1 / 2` lands in the subgroup coset. -/
@[scoped simp] theorem inSubgroupCoset_add_half_iff {p q : ℕ} {x : ℚ} :
    InSubgroupCoset p q (x + 1 / 2) ↔ InAmbientCoset p q x := by
  by_cases hpar : (p + q) % 2 = 0
  · simp only [InSubgroupCoset, InAmbientCoset, hpar, (show (p + q + 1) % 2 = 1 by omega),
      Nat.cast_zero, Nat.cast_one]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩
  · simp only [InSubgroupCoset, InAmbientCoset, (show (p + q) % 2 = 1 by omega),
      (show (p + q + 1) % 2 = 0 by omega), Nat.cast_zero, Nat.cast_one]
    refine ⟨fun ⟨m, hm⟩ => ⟨m - 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩⟩
    · push_cast
      linarith
    · push_cast
      linarith
end HalfIntegerCosets
section RhoShiftsAndParameters
/-- Holomorphic `U(p)` coordinates `((p + q) - 2i) / 2` of `ρ_G` for `G = U(p, q + 1)`. -/
def rhoAmbientHolo (K : Type*) [Field K] (p q : ℕ) (i : Fin p) : K :=
  ((p : K) + (q : K) - 2 * (i : K)) / 2
/-- Antiholomorphic `U(q + 1)` coordinates `((q - p) - 2j) / 2` of `ρ_G` for `G = U(p, q + 1)`. -/
def rhoAmbientAnti (K : Type*) [Field K] (p q : ℕ) (j : Fin (q + 1)) : K :=
  ((q : K) - (p : K) - 2 * (j : K)) / 2
/-- Holomorphic `U(p)` coordinates `((p + q - 1) - 2i) / 2` of `ρ_H` for `H = U(p, q)`. -/
def rhoSubHolo (K : Type*) [Field K] (p q : ℕ) (i : Fin p) : K :=
  ((p : K) + (q : K) - 1 - 2 * (i : K)) / 2
/-- Antiholomorphic `U(q)` coordinates `((q - p - 1) - 2k) / 2` of `ρ_H` for `H = U(p, q)`. -/
def rhoSubAnti (K : Type*) [Field K] (p q : ℕ) (k : Fin q) : K :=
  ((q : K) - (p : K) - 1 - 2 * (k : K)) / 2
/-- Exact `1 / 2` shift between the holomorphic `U(p)` components of `ρ_G` and `ρ_H`. -/
@[scoped simp] theorem rhoAmbientHolo_sub_sub (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    (i : Fin p) : rhoAmbientHolo K p q i - rhoSubHolo K p q i = (2 : K)⁻¹ := by
  unfold rhoAmbientHolo rhoSubHolo
  ring
/-- Exact `1 / 2` shift between the antiholomorphic components of `ρ_G` and `ρ_H`. -/
@[scoped simp] theorem rhoAmbientAnti_sub_sub (K : Type*) [Field K] [CharZero K] (p q : ℕ)
    (k : Fin q) : rhoAmbientAnti K p q k.castSucc - rhoSubAnti K p q k = (2 : K)⁻¹ := by
  simp only [rhoAmbientAnti, rhoSubAnti, Fin.val_castSucc]
  ring
/-- Harish-Chandra parameter pair `(λ, μ')` for `G = U(p, q + 1)` over `ℚ`. -/
@[scoped ext] structure AmbientParameter (p q : ℕ) where
  /-- Holomorphic `U(p)` Harish-Chandra parameter coordinates `λ_0, ..., λ_{p-1}`. -/
  holoParam : Fin p → ℚ
  /-- Antiholomorphic `U(q + 1)` Harish-Chandra parameter coordinates `μ'_0, ..., μ'_q`. -/
  antiParam : Fin (q + 1) → ℚ
/-- Harish-Chandra parameter pair `(λ̃, ν)` for `H = U(p, q)` over `ℚ`. -/
@[scoped ext] structure SubgroupParameter (p q : ℕ) where
  /-- Holomorphic `U(p)` Harish-Chandra parameter coordinates `λ̃_0, ..., λ̃_{p-1}` of `H`. -/
  holoSub : Fin p → ℚ
  /-- Antiholomorphic `U(q)` Harish-Chandra parameter coordinates `ν_0, ..., ν_{q-1}` of `H`. -/
  antiSub : Fin q → ℚ
/-- Membership of all coordinates of `lam : AmbientParameter p q` in `InAmbientCoset p q`. -/
def HasAmbientParity {p q : ℕ} (lam : AmbientParameter p q) : Prop :=
  (∀ i : Fin p, InAmbientCoset p q (lam.holoParam i)) ∧
    ∀ j : Fin (q + 1), InAmbientCoset p q (lam.antiParam j)
/-- Membership of all coordinates of `mu : SubgroupParameter p q` in `InSubgroupCoset p q`. -/
def HasSubgroupParity {p q : ℕ} (mu : SubgroupParameter p q) : Prop :=
  (∀ i : Fin p, InSubgroupCoset p q (mu.holoSub i)) ∧
    ∀ k : Fin q, InSubgroupCoset p q (mu.antiSub k)
/-- Decidability of `HasSubgroupParity mu`. -/
scoped instance instDecidableSubgroupParity {p q : ℕ} (mu : SubgroupParameter p q) :
    Decidable (HasSubgroupParity mu) := by
  unfold HasSubgroupParity
  infer_instance
/-- Ambient holomorphic discrete-series chamber `λ_0 > ... > λ_{p-1} > μ'_0 > ... > μ'_q`. -/
def IsHoloChamberG {p q : ℕ} (lam : AmbientParameter p q) : Prop :=
  HasAmbientParity lam ∧ StrictAnti lam.holoParam ∧ StrictAnti lam.antiParam ∧
    ∀ i : Fin p, ∀ j : Fin (q + 1), lam.antiParam j < lam.holoParam i
/-- Subgroup holomorphic discrete-series chamber `λ̃_0 > ... > λ̃_{p-1} > ν_0 > ... > ν_{q-1}`. -/
def IsHoloChamberH {p q : ℕ} (mu : SubgroupParameter p q) : Prop :=
  HasSubgroupParity mu ∧ StrictAnti mu.holoSub ∧ StrictAnti mu.antiSub ∧
    ∀ i : Fin p, ∀ k : Fin q, mu.antiSub k < mu.holoSub i
/-- Decidability of `IsHoloChamberG`. -/
scoped instance instDecidableHoloChamberG {p q : ℕ} (lam : AmbientParameter p q) :
    Decidable (IsHoloChamberG lam) := by
  unfold IsHoloChamberG HasAmbientParity StrictAnti
  infer_instance
/-- Decidability of `IsHoloChamberH`. -/
scoped instance instDecidableHoloChamberH {p q : ℕ} (mu : SubgroupParameter p q) :
    Decidable (IsHoloChamberH mu) := by
  unfold IsHoloChamberH StrictAnti
  infer_instance
/-- Ambient Harish-Chandra parameter attached to minimal `U(p) × U(q + 1)`-type `(τ^+, τ^-)`. -/
def harishChandraG (p q : ℕ) (tH : Fin p → ℤ) (tA : Fin (q + 1) → ℤ) : AmbientParameter p q :=
  ⟨fun i => (tH i : ℚ) + ((p : ℚ) - (q : ℚ) - 2 - 2 * (i : ℚ)) / 2,
    fun j => (tA j : ℚ) + ((p : ℚ) + (q : ℚ) - 2 * (j : ℚ)) / 2⟩
/-- Subgroup Harish-Chandra parameter attached to minimal `U(p) × U(q)`-type `(σ^+, σ^-)`. -/
def harishChandraH (p q : ℕ) (sH : Fin p → ℤ) (sA : Fin q → ℤ) : SubgroupParameter p q :=
  ⟨fun i => (sH i : ℚ) + ((p : ℚ) - (q : ℚ) - 1 - 2 * (i : ℚ)) / 2,
    fun k => (sA k : ℚ) + ((p : ℚ) + (q : ℚ) - 1 - 2 * (k : ℚ)) / 2⟩
/-- Every `harishChandraG` parameter satisfies `HasAmbientParity`. -/
theorem hasAmbientParity_hcG (p q : ℕ) (tauHolo : Fin p → ℤ) (tauAnti : Fin (q + 1) → ℤ) :
    HasAmbientParity (harishChandraG p q tauHolo tauAnti) := by
  set m : ℕ := (p + q) / 2
  set r : ℕ := (p + q) % 2
  have hdiv_q : (p : ℚ) + (q : ℚ) = 2 * (m : ℚ) + (r : ℚ) := by
    exact_mod_cast (show p + q = 2 * m + r by omega)
  refine ⟨fun i => ⟨tauHolo i + (m : ℤ) - (q : ℤ) - 1 - (i : ℤ), ?_⟩,
    fun j => ⟨tauAnti j + (m : ℤ) - (j : ℤ), ?_⟩⟩
  · change 2 * ((tauHolo i : ℚ) + _) = 2 * (_ : ℚ) + (r : ℚ)
    push_cast
    linarith
  · change 2 * ((tauAnti j : ℚ) + _) = 2 * (_ : ℚ) + (r : ℚ)
    push_cast
    linarith
/-- Every `harishChandraH` parameter satisfies `HasSubgroupParity`. -/
theorem hasSubgroupParity_hcH (p q : ℕ) (sigHolo : Fin p → ℤ) (sigAnti : Fin q → ℤ) :
    HasSubgroupParity (harishChandraH p q sigHolo sigAnti) := by
  set m : ℕ := (p + q + 1) / 2
  set r : ℕ := (p + q + 1) % 2
  have hdiv_q : (p : ℚ) + (q : ℚ) + 1 = 2 * (m : ℚ) + (r : ℚ) := by
    exact_mod_cast (show p + q + 1 = 2 * m + r by omega)
  refine ⟨fun i => ⟨sigHolo i + (m : ℤ) - (q : ℤ) - 1 - (i : ℤ), ?_⟩,
    fun k => ⟨sigAnti k + (m : ℤ) - 1 - (k : ℤ), ?_⟩⟩
  · change 2 * ((sigHolo i : ℚ) + _) = 2 * (_ : ℚ) + (r : ℚ)
    push_cast
    linarith
  · change 2 * ((sigAnti k : ℚ) + _) = 2 * (_ : ℚ) + (r : ℚ)
    push_cast
    linarith
/-- Reconstructed minimal `U(p)` weight `τ^+` from `lam : AmbientParameter p q`. -/
def invHoloKTypeG {p q : ℕ} (lam : AmbientParameter p q) (i : Fin p) : ℤ :=
  (lam.holoParam i - ((p : ℚ) - (q : ℚ) - 2 - 2 * (i : ℚ)) / 2).num
/-- Reconstructed minimal `U(q + 1)` weight `τ^-` from `lam : AmbientParameter p q`. -/
def invAntiKTypeG {p q : ℕ} (lam : AmbientParameter p q) (j : Fin (q + 1)) : ℤ :=
  (lam.antiParam j - ((p : ℚ) + (q : ℚ) - 2 * (j : ℚ)) / 2).num
/-- Reconstructed minimal `U(p)` weight `σ^+` from `mu : SubgroupParameter p q`. -/
def invHoloKTypeH {p q : ℕ} (mu : SubgroupParameter p q) (i : Fin p) : ℤ :=
  (mu.holoSub i - ((p : ℚ) - (q : ℚ) - 1 - 2 * (i : ℚ)) / 2).num
/-- Reconstructed minimal `U(q)` weight `σ^-` from `mu : SubgroupParameter p q`. -/
def invAntiKTypeH {p q : ℕ} (mu : SubgroupParameter p q) (k : Fin q) : ℤ :=
  (mu.antiSub k - ((p : ℚ) + (q : ℚ) - 1 - 2 * (k : ℚ)) / 2).num
private theorem num_add_cancel_of_same_coset {r : ℕ} {x s : ℚ}
    (hx : ∃ k : ℤ, 2 * x = 2 * (k : ℚ) + (r : ℚ)) (hs : ∃ k : ℤ, 2 * s = 2 * (k : ℚ) + (r : ℚ)) :
    ((x - s).num : ℚ) + s = x := by
  rcases hx with ⟨kx, hkx⟩
  rcases hs with ⟨ks, hks⟩
  have hd : x - s = ((kx - ks : ℤ) : ℚ) := by
    push_cast
    linarith
  rw [hd, Rat.num_intCast]
  linarith
/-- Right-inverse reconstruction of `lam` from `invHoloKTypeG` and `invAntiKTypeG`. -/
theorem harishChandraG_inv {p q : ℕ} {lam : AmbientParameter p q} (hpar : HasAmbientParity lam) :
    harishChandraG p q (invHoloKTypeG lam) (invAntiKTypeG lam) = lam := by
  have href := hasAmbientParity_hcG p q (fun _ => 0) (fun _ => 0)
  ext i
  · simpa only [harishChandraG, invHoloKTypeG, Int.cast_zero, zero_add] using
      num_add_cancel_of_same_coset (hpar.1 i) (href.1 i)
  · simpa only [harishChandraG, invAntiKTypeG, Int.cast_zero, zero_add] using
      num_add_cancel_of_same_coset (hpar.2 i) (href.2 i)
/-- Right-inverse reconstruction of `mu` from `invHoloKTypeH` and `invAntiKTypeH`. -/
theorem harishChandraH_inv {p q : ℕ} {mu : SubgroupParameter p q} (hpar : HasSubgroupParity mu) :
    harishChandraH p q (invHoloKTypeH mu) (invAntiKTypeH mu) = mu := by
  have href := hasSubgroupParity_hcH p q (fun _ => 0) (fun _ => 0)
  ext i
  · simpa only [harishChandraH, invHoloKTypeH, Int.cast_zero, zero_add] using
      num_add_cancel_of_same_coset (hpar.1 i) (href.1 i)
  · simpa only [harishChandraH, invAntiKTypeH, Int.cast_zero, zero_add] using
      num_add_cancel_of_same_coset (hpar.2 i) (href.2 i)
/-- Left-inverse rule recovering `tauHolo` from `harishChandraG`. -/
@[scoped simp] theorem invHoloKTypeG_hcG (p q : ℕ) (tH : Fin p → ℤ) (tA : Fin (q + 1) → ℤ) :
    invHoloKTypeG (harishChandraG p q tH tA) = tH := funext fun i => by
  simp only [invHoloKTypeG, harishChandraG, add_sub_cancel_right, Rat.num_intCast]
/-- Left-inverse rule recovering `tauAnti` from `harishChandraG`. -/
@[scoped simp] theorem invAntiKTypeG_hcG (p q : ℕ) (tH : Fin p → ℤ) (tA : Fin (q + 1) → ℤ) :
    invAntiKTypeG (harishChandraG p q tH tA) = tA := funext fun j => by
  simp only [invAntiKTypeG, harishChandraG, add_sub_cancel_right, Rat.num_intCast]
/-- Left-inverse rule recovering `sigHolo` from `harishChandraH`. -/
@[scoped simp] theorem invHoloKTypeH_hcH (p q : ℕ) (sH : Fin p → ℤ) (sA : Fin q → ℤ) :
    invHoloKTypeH (harishChandraH p q sH sA) = sH := funext fun i => by
  simp only [invHoloKTypeH, harishChandraH, add_sub_cancel_right, Rat.num_intCast]
/-- Left-inverse rule recovering `sigAnti` from `harishChandraH`. -/
@[scoped simp] theorem invAntiKTypeH_hcH (p q : ℕ) (sH : Fin p → ℤ) (sA : Fin q → ℤ) :
    invAntiKTypeH (harishChandraH p q sH sA) = sA := funext fun k => by
  simp only [invAntiKTypeH, harishChandraH, add_sub_cancel_right, Rat.num_intCast]
private theorem strictAnti_hc_iff {n : ℕ} (f : Fin n → ℤ) (s : ℚ) :
    StrictAnti (fun i : Fin n => (f i : ℚ) + (s - 2 * (i : ℚ)) / 2) ↔ Antitone f := by
  cases n with
  | zero =>
    exact ⟨fun _ a => absurd a.2 (Nat.not_lt_zero a.1), fun _ a => absurd a.2 (Nat.not_lt_zero a.1)⟩
  | succ m =>
    rw [Fin.strictAnti_iff_succ_lt, Fin.antitone_iff_succ_le]
    refine forall_congr' fun i => ⟨fun hlt => ?_, fun hle => ?_⟩
    · simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hlt
      have hq : ((f i.succ - 1 : ℤ) : ℚ) < ((f i.castSucc : ℤ) : ℚ) := by
        push_cast
        linarith
      have hz : f i.succ - 1 < f i.castSucc := by exact_mod_cast hq
      omega
    · simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hq : (f i.succ : ℚ) ≤ (f i.castSucc : ℚ) := by exact_mod_cast hle
      linarith
private theorem int_lt_iff_rat {a b : ℤ} {x y : ℚ} (hxy : x - y = (a : ℚ) - (b : ℚ)) :
    y < x ↔ b < a := by
  rw [(⟨fun h => by linarith, fun h => by linarith⟩ : y < x ↔ (0 : ℚ) < (a : ℚ) - (b : ℚ)), sub_pos]
  exact Int.cast_lt
/-- Minimal `K_G`-type characterization of `IsHoloChamberG (harishChandraG p q tauHolo tauAnti)`. -/
theorem isHoloChamberG_hcG_iff (p q : ℕ) (tauHolo : Fin p → ℤ) (tauAnti : Fin (q + 1) → ℤ) :
    IsHoloChamberG (harishChandraG p q tauHolo tauAnti) ↔ Antitone tauHolo ∧ Antitone tauAnti ∧
      ∀ i : Fin p, ∀ j : Fin (q + 1), (q : ℤ) + 1 + (i : ℤ) - (j : ℤ) < tauHolo i - tauAnti j := by
  have hw_iff : ∀ (i : Fin p) (j : Fin (q + 1)),
      (harishChandraG p q tauHolo tauAnti).antiParam j <
        (harishChandraG p q tauHolo tauAnti).holoParam i ↔
      (q : ℤ) + 1 + (i : ℤ) - (j : ℤ) < tauHolo i - tauAnti j := fun i j =>
    int_lt_iff_rat (by
      dsimp only [harishChandraG]
      push_cast
      ring)
  simp only [IsHoloChamberG, hw_iff]
  change (HasAmbientParity _ ∧ StrictAnti (fun i => (tauHolo i : ℚ) + _ / 2) ∧
    StrictAnti (fun j => (tauAnti j : ℚ) + _ / 2) ∧ _) ↔ _
  rw [strictAnti_hc_iff, strictAnti_hc_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hasAmbientParity_hcG p q tauHolo tauAnti, h⟩⟩
/-- Minimal `K_H`-type characterization of `IsHoloChamberH (harishChandraH p q sigHolo sigAnti)`. -/
theorem isHoloChamberH_hcH_iff (p q : ℕ) (sigHolo : Fin p → ℤ) (sigAnti : Fin q → ℤ) :
    IsHoloChamberH (harishChandraH p q sigHolo sigAnti) ↔ Antitone sigHolo ∧ Antitone sigAnti ∧
      ∀ i : Fin p, ∀ k : Fin q, (q : ℤ) + (i : ℤ) - (k : ℤ) < sigHolo i - sigAnti k := by
  have hw_iff : ∀ (i : Fin p) (k : Fin q),
      (harishChandraH p q sigHolo sigAnti).antiSub k <
        (harishChandraH p q sigHolo sigAnti).holoSub i ↔
      (q : ℤ) + (i : ℤ) - (k : ℤ) < sigHolo i - sigAnti k := fun i k =>
    int_lt_iff_rat (by
      dsimp only [harishChandraH]
      push_cast
      ring)
  simp only [IsHoloChamberH, hw_iff]
  change (HasSubgroupParity _ ∧ StrictAnti (fun i => (sigHolo i : ℚ) + _ / 2) ∧
    StrictAnti (fun k => (sigAnti k : ℚ) + _ / 2) ∧ _) ↔ _
  rw [strictAnti_hc_iff, strictAnti_hc_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hasSubgroupParity_hcH p q sigHolo sigAnti, h⟩⟩
end RhoShiftsAndParameters
/-! ### 2. Symmetric-Algebra Splitting, Normal-Fiber Highest Weights, and Fock Parseval Identity -/
section SymmetricAlgebraSplitting
private theorem mapDomain_apply_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (s : α →₀ ℕ) (a : α) : (s.mapDomain f) (f a) = s a := by
  classical
  rw [Finsupp.mapDomain_apply]
  by_cases ha : a ∈ s.support
  · rw [Finsupp.sum, Finset.sum_eq_single a]
    · exact Finsupp.single_eq_same
    · exact fun b _ hba => Finsupp.single_eq_of_ne (fun heq => hba (hf heq).symm)
    · exact fun hnot => absurd ha hnot
  · rw [Finsupp.notMem_support_iff.mp ha, Finsupp.sum, Finset.sum_eq_zero]
    exact fun b hb => Finsupp.single_eq_of_ne (fun heq => ha ((hf heq) ▸ hb))
/-- Coordinate splitting `Fin p × Fin (q + 1) ≃ (Fin p × Fin q) ⊕ Fin p` into tangent and normal. -/
def coordSplitEquiv (p q : ℕ) : Fin p × Fin (q + 1) ≃ (Fin p × Fin q) ⊕ Fin p where
  toFun ij := Fin.lastCases (Sum.inr ij.1) (fun k => Sum.inl (ij.1, k)) ij.2
  invFun s := Sum.elim (fun ik => (ik.1, ik.2.castSucc)) (fun i => (i, Fin.last q)) s
  left_inv := fun ⟨_, j⟩ => Fin.lastCases (by simp) (fun _ => by simp) j
  right_inv := fun s => by
    rcases s with ⟨_, _⟩ | _
    · simp only [Sum.elim_inl, Fin.lastCases_castSucc]
    · simp only [Sum.elim_inr, Fin.lastCases_last]
/-- Action of `coordSplitEquiv` on `(i, k.castSucc)` and `(i, Fin.last q)`. -/
theorem coordSplitEquiv_apply (p q : ℕ) (i : Fin p) (k : Fin q) :
    coordSplitEquiv p q (i, k.castSucc) = Sum.inl (i, k) ∧
      coordSplitEquiv p q (i, Fin.last q) = Sum.inr i := by
  simp only [coordSplitEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last, and_self]
/-- Explicit `K`-algebra splitting `Sym^•(p_G^+) ≃ₐ[K] K[p_H^+ ⊕ ℂ^p]` on `MvPolynomial`. -/
noncomputable def symSplitAlgEquiv (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin p × Fin (q + 1)) K ≃ₐ[K] MvPolynomial ((Fin p × Fin q) ⊕ Fin p) K :=
  MvPolynomial.renameEquiv K (coordSplitEquiv p q)
/-- Iterated `K`-algebra decomposition `Sym^•(p_G^+) ≃ₐ[K] Sym^•(p_H^+)[Sym^•(ℂ^p)]`. -/
noncomputable def symTensorAlgEquiv (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin p × Fin (q + 1)) K ≃ₐ[K]
      MvPolynomial (Fin p × Fin q) (MvPolynomial (Fin p) K) :=
  (symSplitAlgEquiv K p q).trans (MvPolynomial.sumAlgEquiv K (Fin p × Fin q) (Fin p))
/-- Canonical `K`-algebra embedding of subgroup tangent polynomials along `Fin.castSucc`. -/
noncomputable def tangentPolyHom (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin p × Fin q) K →ₐ[K] MvPolynomial (Fin p × Fin (q + 1)) K :=
  MvPolynomial.rename (fun ik : Fin p × Fin q => (ik.1, ik.2.castSucc))
/-- Canonical `K`-algebra embedding of normal-fiber polynomials along `Fin.last q`. -/
noncomputable def normalPolyHom (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin p) K →ₐ[K] MvPolynomial (Fin p × Fin (q + 1)) K :=
  MvPolynomial.rename (fun i : Fin p => (i, Fin.last q))
/-- Normal-fiber retraction evaluating tangent coordinates at `0` and `(i, Fin.last q)` at `X i`. -/
noncomputable def retractNormalHom (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin p × Fin (q + 1)) K →ₐ[K] MvPolynomial (Fin p) K :=
  MvPolynomial.aeval (fun ij => Fin.lastCases (MvPolynomial.X ij.1) (fun _ => 0) ij.2)
/-- Left-inverse retraction identity `retractNormalHom ∘ normalPolyHom = id`. -/
@[scoped simp] theorem retractNormal_normalPoly (K : Type*) [CommRing K] (p q : ℕ)
    (Q : MvPolynomial (Fin p) K) : retractNormalHom K p q (normalPolyHom K p q Q) = Q := by
  suffices hcomp : (retractNormalHom K p q).comp (normalPolyHom K p q) = AlgHom.id K _ from
    AlgHom.congr_fun hcomp Q
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [retractNormalHom, normalPolyHom, AlgHom.coe_comp, Function.comp_apply,
    MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.lastCases_last, AlgHom.id_apply]
/-- Holomorphic `U(p)` Cartan multi-weight of an ambient monomial multi-index `s`. -/
def holoMultiWeight {p q : ℕ} (s : (Fin p × Fin (q + 1)) →₀ ℕ) (i : Fin p) : ℕ :=
  ∑ j : Fin (q + 1), s (i, j)
/-- Additivity of `holoMultiWeight` on multi-index sums. -/
@[scoped simp] theorem holoMultiWeight_add {p q : ℕ} (s₁ s₂ : (Fin p × Fin (q + 1)) →₀ ℕ)
    (i : Fin p) : holoMultiWeight (s₁ + s₂) i = holoMultiWeight s₁ i + holoMultiWeight s₂ i := by
  simp only [holoMultiWeight, Finsupp.add_apply, Finset.sum_add_distrib]
/-- Tangent-plus-normal decomposition of `holoMultiWeight s i`. -/
theorem holoMultiWeight_split_last {p q : ℕ} (s : (Fin p × Fin (q + 1)) →₀ ℕ) (i : Fin p) :
    holoMultiWeight s i = (∑ k : Fin q, s (i, k.castSucc)) + s (i, Fin.last q) :=
  Fin.sum_univ_castSucc fun j => s (i, j)
/-- Total degree of a monic ambient monomial equals `∑ i : Fin p, holoMultiWeight s i`. -/
theorem totalDeg_monomial_eq_sum (K : Type*) [CommRing K] [Nontrivial K] {p q : ℕ}
    (s : (Fin p × Fin (q + 1)) →₀ ℕ) :
    (MvPolynomial.monomial s (1 : K)).totalDegree = ∑ i : Fin p, holoMultiWeight s i := by
  rw [MvPolynomial.totalDegree_monomial s one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  rfl
/-- Total-degree additivity on products of monic ambient monomials. -/
theorem totalDeg_monomial_add (K : Type*) [CommRing K] [Nontrivial K] {p q : ℕ}
    (s₁ s₂ : (Fin p × Fin (q + 1)) →₀ ℕ) : (MvPolynomial.monomial (s₁ + s₂) (1 : K)).totalDegree =
      (MvPolynomial.monomial s₁ (1 : K)).totalDegree +
        (MvPolynomial.monomial s₂ (1 : K)).totalDegree := by
  rw [totalDeg_monomial_eq_sum, totalDeg_monomial_eq_sum, totalDeg_monomial_eq_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => holoMultiWeight_add s₁ s₂ i
/-- Subalgebra annihilated by subgroup tangent derivatives `MvPolynomial.pderiv (i, k.castSucc)`. -/
def tangentInvSubalgebra (K : Type*) [CommRing K] (p q : ℕ) :
    Subalgebra K (MvPolynomial (Fin p × Fin (q + 1)) K) where
  carrier := {P | ∀ (i : Fin p) (k : Fin q), MvPolynomial.pderiv (i, k.castSucc) P = 0}
  mul_mem' {P₁ P₂} h₁ h₂ i k := by
    rw [Derivation.leibniz, h₁ i k, h₂ i k, smul_zero, smul_zero, add_zero]
  one_mem' i k := Derivation.map_one_eq_zero (MvPolynomial.pderiv (i, k.castSucc))
  add_mem' {P₁ P₂} h₁ h₂ i k := by rw [map_add, h₁ i k, h₂ i k, add_zero]
  zero_mem' i k := map_zero (MvPolynomial.pderiv (i, k.castSucc))
  algebraMap_mem' r i k := Derivation.map_algebraMap (MvPolynomial.pderiv (i, k.castSucc)) r
/-- Membership criterion for `tangentInvSubalgebra K p q`. -/
@[scoped simp] theorem mem_tangentInvSubalg_iff (K : Type*) [CommRing K] {p q : ℕ}
    {P : MvPolynomial (Fin p × Fin (q + 1)) K} : P ∈ tangentInvSubalgebra K p q ↔
      ∀ (i : Fin p) (k : Fin q), MvPolynomial.pderiv (i, k.castSucc) P = 0 := Iff.rfl
/-- Every normal-fiber polynomial `normalPolyHom K p q Q` lies in `tangentInvSubalgebra K p q`. -/
theorem normalPoly_mem_tangentInv (K : Type*) [CommRing K] (p q : ℕ) (Q : MvPolynomial (Fin p) K) :
    normalPolyHom K p q Q ∈ tangentInvSubalgebra K p q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    exact fun i k => by
      rw [normalPolyHom, MvPolynomial.rename_C]
      exact Derivation.map_algebraMap (MvPolynomial.pderiv (i, k.castSucc)) a
  | add f g hf hg =>
    exact map_add (normalPolyHom K p q) f g ▸ (tangentInvSubalgebra K p q).add_mem hf hg
  | mul_X f idx hf =>
    rw [map_mul]
    refine (tangentInvSubalgebra K p q).mul_mem hf fun i k => ?_
    rw [normalPolyHom, MvPolynomial.rename_X, MvPolynomial.pderiv_X]
    exact Pi.single_eq_of_ne' (fun heq => Fin.castSucc_ne_last k (Prod.mk.inj heq).2) 1
private theorem sub_single_add_single_eq {σ : Type*} (s : σ →₀ ℕ) (x₀ : σ)
    (hx₀ : s x₀ ≠ 0) : (s - Finsupp.single x₀ 1) + Finsupp.single x₀ 1 = s := by
  classical
  ext x
  rw [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hx : x = x₀
  · subst hx
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hx, add_zero, Nat.sub_zero]
private theorem coeff_eq_zero_of_pderiv_zero (K : Type*) [Field K] [CharZero K] {σ : Type*}
    {P : MvPolynomial σ K} {x : σ} (hp : MvPolynomial.pderiv x P = 0)
    {s : σ →₀ ℕ} (hs : s x ≠ 0) : P.coeff s = 0 := by
  classical
  set m := s - Finsupp.single x 1
  have hc := congr_arg (fun f : MvPolynomial σ K => f.coeff m) hp
  have hz : (0 : MvPolynomial σ K).coeff m = 0 := by simp
  rw [MvPolynomial.coeff_pderiv, sub_single_add_single_eq s x hs, hz] at hc
  have hne : ((m x : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m x)
  exact (mul_eq_zero.mp hc).resolve_right hne
/-- Right-inverse identity `normalPolyHom ∘ retractNormalHom = id` on `tangentInvSubalgebra`. -/
theorem normalPoly_retract_of_mem (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    {P : MvPolynomial (Fin p × Fin (q + 1)) K} (hP : P ∈ tangentInvSubalgebra K p q) :
    normalPolyHom K p q (retractNormalHom K p q P) = P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  set t : Fin p →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s (i, Fin.last q))
  have hs_eq : Finsupp.mapDomain (fun idx : Fin p => (idx, Fin.last q)) t = s := by
    ext ⟨i, j⟩
    refine Fin.lastCases (mapDomain_apply_of_inj (fun a b h => (Prod.mk.inj h).1) t i)
      (fun k => ?_) j
    have hpure : s (i, k.castSucc) = 0 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hs) (coeff_eq_zero_of_pderiv_zero K (hP i k) hne)
    rw [hpure]
    exact Finsupp.mapDomain_of_notMem_range _ _
      (fun ⟨idx, hidx⟩ => Fin.castSucc_ne_last k (Prod.mk.inj hidx).2.symm)
  have hmon : MvPolynomial.monomial s (P.coeff s) =
      normalPolyHom K p q (MvPolynomial.monomial t (P.coeff s)) := by
    rw [normalPolyHom, MvPolynomial.rename_monomial, hs_eq]
  rw [hmon, retractNormal_normalPoly]
/-- `K`-algebra isomorphism between `MvPolynomial (Fin p) K` and `tangentInvSubalgebra K p q`. -/
noncomputable def normalFiberAlgEquiv (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    MvPolynomial (Fin p) K ≃ₐ[K] tangentInvSubalgebra K p q :=
  AlgEquiv.ofAlgHom ((normalPolyHom K p q).codRestrict _ (normalPoly_mem_tangentInv K p q))
    ((retractNormalHom K p q).comp (Subalgebra.val (tangentInvSubalgebra K p q)))
    (AlgHom.ext fun P => Subtype.ext (normalPoly_retract_of_mem K P.2))
    (AlgHom.ext fun Q => retractNormal_normalPoly K p q Q)
/-- `K`-linear isomorphism between `MvPolynomial (Fin p) K` and `tangentInvSubalgebra K p q`. -/
noncomputable def normalFiberLinEquiv (K : Type*) [Field K] [CharZero K] (p q : ℕ) :
    MvPolynomial (Fin p) K ≃ₗ[K] tangentInvSubalgebra K p q :=
  (normalFiberAlgEquiv K p q).toLinearEquiv
/-- Differential operator `w_a * ∂/∂w_b` for the `gl_p` root vector `E_{a, b}` on `Fin p`. -/
noncomputable def glRootDeriv (K : Type*) [CommRing K] {p : ℕ} (a b : Fin p)
    (Q : MvPolynomial (Fin p) K) : MvPolynomial (Fin p) K :=
  MvPolynomial.X a * MvPolynomial.pderiv b Q
/-- Ground generator evaluations for `symSplitAlgEquiv`, `normalFiberAlgEquiv`,
`normalFiberLinEquiv`, and `glRootDeriv`. -/
theorem normalFiber_and_glRoot_eval (K : Type*) [Field K] [CharZero K] (p q : ℕ) (a b : Fin p) :
    (symSplitAlgEquiv K p q) 1 = 1 ∧ (normalFiberAlgEquiv K p q) 1 = 1 ∧
      (normalFiberLinEquiv K p q) 0 = 0 ∧ glRootDeriv K a b 1 = 0 :=
  ⟨map_one _, map_one _, map_zero _, by simp [glRootDeriv]⟩
/-- Annihilation of `Q : MvPolynomial (Fin p) K` by all upper-triangular `glRootDeriv K a b`. -/
def IsNormalHighestWeight (K : Type*) [CommRing K] {p : ℕ} (Q : MvPolynomial (Fin p) K) : Prop :=
  ∀ a b : Fin p, a < b → glRootDeriv K a b Q = 0
/-- Every top-variable power `X ⟨0, hp⟩ ^ d` satisfies `IsNormalHighestWeight`. -/
theorem isNormalHw_X_zero_pow (K : Type*) [CommRing K] {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    IsNormalHighestWeight K ((MvPolynomial.X ⟨0, hp⟩ : MvPolynomial (Fin p) K) ^ d) := by
  intro a b hab
  unfold glRootDeriv
  have hb_ne : b ≠ ⟨0, hp⟩ := fun h0 => by
    rw [h0] at hab
    exact Nat.not_lt_zero a.1 hab
  induction d with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero, mul_zero]
  | succ n ih =>
    have hpx : MvPolynomial.pderiv b (MvPolynomial.X (⟨0, hp⟩ : Fin p) : MvPolynomial (Fin p) K) =
        0 := by
      rw [MvPolynomial.pderiv_X]
      exact Pi.single_eq_of_ne' hb_ne 1
    rw [pow_succ, Derivation.leibniz, hpx, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
      mul_comm (MvPolynomial.X a), mul_assoc, ih, mul_zero]
/-- Uniqueness of normal-fiber `U(p)` highest-weight vectors of homogeneous degree `d`. -/
theorem eq_C_mul_X_pow_of_normalHw (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : 1 ≤ p)
    {Q : MvPolynomial (Fin p) K} (hhw : IsNormalHighestWeight K Q) (d : ℕ)
    (hdeg : ∀ s ∈ Q.support, (∑ i : Fin p, s i) = d) :
    Q = MvPolynomial.C (Q.coeff (Finsupp.single ⟨0, hp⟩ d)) *
      (MvPolynomial.X ⟨0, hp⟩ : MvPolynomial (Fin p) K) ^ d := by
  set z₀ : Fin p := ⟨0, hp⟩
  have hpz : ∀ b : Fin p, z₀ < b → MvPolynomial.pderiv b Q = 0 := fun b hb =>
    (mul_eq_zero.mp (hhw z₀ b hb)).resolve_left (MvPolynomial.X_ne_zero z₀)
  have hsupp_eq : ∀ s : Fin p →₀ ℕ, Q.coeff s ≠ 0 → s = Finsupp.single z₀ d := fun s hs_ne => by
    have hother : ∀ b : Fin p, b ≠ z₀ → s b = 0 := fun b hb_ne => by
      by_contra hsb
      exact hs_ne (coeff_eq_zero_of_pderiv_zero K
        (hpz b (Nat.pos_of_ne_zero fun hv => hb_ne (Fin.ext hv))) hsb)
    have hs0_val : s z₀ = d := by
      rw [← hdeg s (MvPolynomial.mem_support_iff.mpr hs_ne), Finset.sum_eq_single z₀]
      · exact fun b _ hb => hother b hb
      · exact fun hmem => absurd (Finset.mem_univ _) hmem
    ext b
    by_cases hb : b = z₀
    · subst hb
      simp only [hs0_val, Finsupp.single_eq_same]
    · simp only [hother b hb, Finsupp.single_eq_of_ne hb]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  ext s
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hs
  · exact hs ▸ rfl
  · by_contra hne
    exact hs (hsupp_eq s hne).symm
/-- Multi-index factorial `∏ x, (s x)!` for Bargmann–Fock inner products. -/
def multiFactorial {σ : Type*} (s : σ →₀ ℕ) : ℕ := s.prod fun _ e => e.factorial
/-- Strict positivity of `multiFactorial s`. -/
theorem multiFactorial_pos {σ : Type*} (s : σ →₀ ℕ) : 0 < multiFactorial s :=
  Finset.prod_pos fun x _ => Nat.factorial_pos (s x)
private theorem multiFactorial_eq_univ_prod {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) :
    multiFactorial s = ∏ x : σ, (s x).factorial := Finsupp.prod_fintype s _ (fun _ => rfl)
/-- Bargmann–Fock squared Hilbert norm `∑ s ∈ P.support, (s!) * (P.coeff s)^2`. -/
noncomputable def fockNormSq {σ K : Type*} [CommRing K] (P : MvPolynomial σ K) : K :=
  ∑ s ∈ P.support, (multiFactorial s : K) * (P.coeff s) ^ 2
/-- Bargmann–Fock squared norm of `monomial s c` equals `(s!) * c^2`. -/
theorem fockNormSq_monomial {σ K : Type*} [CommRing K] (s : σ →₀ ℕ) (c : K) :
    fockNormSq (MvPolynomial.monomial s c) = (multiFactorial s : K) * c ^ 2 := by
  classical
  unfold fockNormSq
  by_cases hc : c = 0
  · subst hc
    simp only [MvPolynomial.monomial_zero, MvPolynomial.support_zero, Finset.sum_empty, sq,
      mul_zero]
  · simp only [MvPolynomial.support_monomial, hc, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial]
/-- Nonnegativity and strict-positivity criterion for `fockNormSq` over `ℚ`. -/
theorem fockNormSq_pos_iff {σ : Type*} (P : MvPolynomial σ ℚ) :
    0 ≤ fockNormSq P ∧ (0 < fockNormSq P ↔ P ≠ 0) := by
  have hterm : ∀ s ∈ P.support, (0 : ℚ) ≤ (multiFactorial s : ℚ) * (P.coeff s) ^ 2 :=
    fun _ _ => by positivity
  refine ⟨Finset.sum_nonneg hterm, ⟨fun hpos h0 => ?_, fun hne => ?_⟩⟩
  · rw [h0, fockNormSq, MvPolynomial.support_zero, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
    have hfac : (0 : ℚ) < (multiFactorial s : ℚ) := by exact_mod_cast multiFactorial_pos s
    exact lt_of_lt_of_le (mul_pos hfac (sq_pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hs)))
      (Finset.single_le_sum hterm hs)
/-- Invariance of `fockNormSq` under coordinate equivalence `renameEquiv K e`. -/
theorem fockNormSq_renameEquiv {σ τ : Type*} (K : Type*) [CommRing K]
    (e : σ ≃ τ) (P : MvPolynomial σ K) :
    fockNormSq (MvPolynomial.renameEquiv K e P) = fockNormSq P := by
  classical
  have hce : ∀ t : τ →₀ ℕ,
      (MvPolynomial.renameEquiv K e P).coeff t = P.coeff (t.equivMapDomain e.symm) := fun t => by
    have hmap : Finsupp.mapDomain e (t.equivMapDomain e.symm) = t := Finsupp.ext fun y => by
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    conv_lhs => rw [← hmap, MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.coeff_rename_mapDomain e e.injective P (t.equivMapDomain e.symm)
  have hid : ∀ s : σ →₀ ℕ, (s.equivMapDomain e).equivMapDomain e.symm = s := fun s =>
    Finsupp.ext fun x => by
      simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  unfold fockNormSq
  refine Finset.sum_bij (fun t _ => t.equivMapDomain e.symm)
    (fun t ht => MvPolynomial.mem_support_iff.mpr (hce t ▸ MvPolynomial.mem_support_iff.mp ht))
    (fun t₁ _ t₂ _ heq => Finsupp.ext fun y => by
      simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using
        congr_arg (fun f => f (e.symm y)) heq)
    (fun s hs => ⟨s.equivMapDomain e, MvPolynomial.mem_support_iff.mpr (by
      rw [hce, hid]
      exact MvPolynomial.mem_support_iff.mp hs), hid s⟩)
    fun t _ => by
      have hfac : multiFactorial (t.equivMapDomain e.symm) = multiFactorial t :=
        Finsupp.prod_equivMapDomain e.symm t (fun _ k => k.factorial)
      rw [hce t, hfac]
private theorem coeff_sumAlgEquiv {R S₁ S₂ : Type*} [CommSemiring R]
    (P : MvPolynomial (S₁ ⊕ S₂) R) (m₁ : S₁ →₀ ℕ) (m₂ : S₂ →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv R S₁ S₂ P).coeff m₁).coeff m₂ =
      P.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂)) := by
  simp [MvPolynomial.sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv, AddMonoidAlgebra.domCongr]
/-- Orthogonal Parseval norm decomposition of `Sym^•(p_G^+)` across subgroup tangent monomials. -/
theorem fockNormSq_parseval_sum (K : Type*) [CommRing K] {p q : ℕ}
    (P : MvPolynomial (Fin p × Fin (q + 1)) K) :
    fockNormSq P = ∑ m ∈ (symTensorAlgEquiv K p q P).support,
      (multiFactorial m : K) * fockNormSq ((symTensorAlgEquiv K p q P).coeff m) := by
  classical
  set Q : MvPolynomial ((Fin p × Fin q) ⊕ Fin p) K := symSplitAlgEquiv K p q P
  rw [← fockNormSq_renameEquiv K (coordSplitEquiv p q) P]
  change fockNormSq Q = _
  set Φ := MvPolynomial.sumAlgEquiv K (Fin p × Fin q) (Fin p) Q
  change fockNormSq Q = ∑ m ∈ Φ.support, (multiFactorial m : K) * fockNormSq (Φ.coeff m)
  have hcs : ∀ s, ((Φ.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp s).1).coeff
      (Finsupp.sumFinsuppAddEquivProdFinsupp s).2) = Q.coeff s := fun s => by
    rw [coeff_sumAlgEquiv, Prod.mk.eta, AddEquiv.symm_apply_apply]
  unfold fockNormSq
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ => ⟨(Finsupp.sumFinsuppAddEquivProdFinsupp s).1,
    (Finsupp.sumFinsuppAddEquivProdFinsupp s).2⟩) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_sigma, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    have hne : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    refine ⟨fun hzero => ?_, (hcs s).symm ▸ hne⟩
    have hz : (0 : MvPolynomial (Fin p) K).coeff
        (Finsupp.sumFinsuppAddEquivProdFinsupp s).2 = 0 := by simp
    exact hne ((hcs s).symm.trans (hzero ▸ hz))
  · intro s₁ _ s₂ _ heq
    exact Finsupp.sumFinsuppAddEquivProdFinsupp.injective
      (Prod.ext (congr_arg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2))
  · rintro ⟨m₁, m₂⟩ hmem
    rw [Finset.mem_sigma, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hmem
    have hsymm := Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (m₁, m₂)
    refine ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂), ?_, by rw [hsymm]⟩
    rw [MvPolynomial.mem_support_iff, ← coeff_sumAlgEquiv]
    exact hmem.2
  · intro s _
    have hfac : multiFactorial s =
        multiFactorial (Finsupp.sumFinsuppAddEquivProdFinsupp s).1 *
          multiFactorial (Finsupp.sumFinsuppAddEquivProdFinsupp s).2 := by
      conv_lhs => rw [← Finsupp.sumFinsuppAddEquivProdFinsupp.symm_apply_apply s]
      rw [multiFactorial_eq_univ_prod, multiFactorial_eq_univ_prod, multiFactorial_eq_univ_prod,
        Fintype.prod_sum_type]
      rfl
    rw [hcs s, hfac, Nat.cast_mul, mul_assoc]
end SymmetricAlgebraSplitting
/-! ### 3. Pieri, Gelfand–Tsetlin, and Exact Multiplicity-One Holomorphic Branching -/
section BranchingMultiplicityLaw
/-- Horizontal `U(p)` Pieri interlacing `σ_0 ≥ τ_0 ≥ σ_1 ≥ τ_1 ≥ ... ≥ σ_{p-1} ≥ τ_{p-1}`. -/
def PieriInterlaces {p : ℕ} (tau sig : Fin p → ℤ) : Prop :=
  (∀ i : Fin p, tau i ≤ sig i) ∧ ∀ a b : Fin p, a < b → sig b ≤ tau a
/-- Classical Gelfand–Tsetlin `U(q + 1) ↓ U(q)` interlacing `τ^-_0 ≥ σ^-_0 ≥ ... ≥ τ^-_q`. -/
def GtInterlaces {q : ℕ} (tauAnti : Fin (q + 1) → ℤ) (sigAnti : Fin q → ℤ) : Prop :=
  ∀ k : Fin q, sigAnti k ≤ tauAnti k.castSucc ∧ tauAnti k.succ ≤ sigAnti k
/-- Decidability of `PieriInterlaces tau sig`. -/
scoped instance instDecidablePieri {p : ℕ} (tau sig : Fin p → ℤ) :
    Decidable (PieriInterlaces tau sig) := by
  unfold PieriInterlaces
  infer_instance
/-- Decidability of `GtInterlaces tauAnti sigAnti`. -/
scoped instance instDecidableGt {q : ℕ} (tauAnti : Fin (q + 1) → ℤ) (sigAnti : Fin q → ℤ) :
    Decidable (GtInterlaces tauAnti sigAnti) := Fintype.decidableForallFintype
/-- Multiplicity (`0` or `1`) of `V_σ` in `V_τ ⊗ Sym^•(ℂ^p)` under the `U(p)` Pieri rule. -/
def pieriMultiplicity {p : ℕ} (tau sig : Fin p → ℤ) : ℕ := if PieriInterlaces tau sig then 1 else 0
/-- Multiplicity (`0` or `1`) of `V_{σ^-}` in `V_{τ^-}|_{U(q)}` under Gelfand–Tsetlin branching. -/
def gtMultiplicity {q : ℕ} (tauAnti : Fin (q + 1) → ℤ) (sigAnti : Fin q → ℤ) : ℕ :=
  if GtInterlaces tauAnti sigAnti then 1 else 0
/-- Finite box `∏ k : Fin q, [τ^-_{k+1}, τ^-_k]` of Gelfand–Tsetlin `U(q)` weights. -/
def gtInterlacingFinset {q : ℕ} (tauAnti : Fin (q + 1) → ℤ) : Finset (Fin q → ℤ) :=
  Fintype.piFinset fun k : Fin q => Finset.Icc (tauAnti k.succ) (tauAnti k.castSucc)
/-- Membership in `gtInterlacingFinset tauAnti` is equivalent to `GtInterlaces tauAnti sigAnti`. -/
@[scoped simp] theorem mem_gtInterlacingFinset {q : ℕ} {tauAnti : Fin (q + 1) → ℤ}
    {sigAnti : Fin q → ℤ} :
    sigAnti ∈ gtInterlacingFinset tauAnti ↔ GtInterlaces tauAnti sigAnti := by
  simp only [gtInterlacingFinset, GtInterlaces, Fintype.mem_piFinset, Finset.mem_Icc, and_comm]
/-- Integer-cast cardinality product formula for `gtInterlacingFinset tauAnti`. -/
theorem natCast_card_gtFinset {q : ℕ} {tauAnti : Fin (q + 1) → ℤ} (hdom : Antitone tauAnti) :
    ((gtInterlacingFinset tauAnti).card : ℤ) =
      ∏ k : Fin q, (tauAnti k.castSucc - tauAnti k.succ + 1) := by
  rw [gtInterlacingFinset, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : tauAnti k.succ ≤ tauAnti k.castSucc + 1 := by
    have hk := hdom k.castSucc_le_succ
    omega
  rw [Int.card_Icc_of_le (tauAnti k.succ) (tauAnti k.castSucc) hle]
  ring
/-- Strict holomorphic `U(p)` Pieri interlacing `λ̃_0 > λ_0 > λ̃_1 > ... > λ̃_{p-1} > λ_{p-1}`. -/
def HoloPieriStrict {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) : Prop :=
  (∀ i : Fin p, lam.holoParam i < mu.holoSub i) ∧
    ∀ a b : Fin p, a < b → mu.holoSub b < lam.holoParam a
/-- Strict compact `U(q + 1) ↓ U(q)` interlacing `μ'_0 > ν_0 > μ'_1 > ... > ν_{q-1} > μ'_q`. -/
def AntiGtStrict {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) : Prop :=
  ∀ k : Fin q, lam.antiParam k.succ < mu.antiSub k ∧ mu.antiSub k < lam.antiParam k.castSucc
/-- Full Jakobsen–Vergne and Gross–Wallach holomorphic chamber branching condition. -/
def InterlacesHolo {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) : Prop :=
  IsHoloChamberG lam ∧ HasSubgroupParity mu ∧ HoloPieriStrict lam mu ∧ AntiGtStrict lam mu
/-- Decidability of `InterlacesHolo lam mu`. -/
scoped instance instDecidableInterlacesHolo {p q : ℕ} (lam : AmbientParameter p q)
    (mu : SubgroupParameter p q) : Decidable (InterlacesHolo lam mu) := by
  unfold InterlacesHolo HoloPieriStrict AntiGtStrict
  infer_instance
/-- Representation-theoretic branching multiplicity of `π_mu` in `π_lam|_{U(p, q)}`. -/
def branchingMultiplicity {p q : ℕ} (lam : AmbientParameter p q)
    (mu : SubgroupParameter p q) : ℕ :=
  if IsHoloChamberG lam ∧ HasSubgroupParity mu then
    pieriMultiplicity (invHoloKTypeG lam) (invHoloKTypeH mu) *
      gtMultiplicity (invAntiKTypeG lam) (invAntiKTypeH mu)
  else 0
private theorem pieri_step_ind {p : ℕ} {tau sig : Fin p → ℤ} (hup : ∀ i : Fin p, tau i ≤ sig i)
    (hadj : ∀ m : ℕ, (hm : m + 1 < p) → sig ⟨m + 1, hm⟩ ≤ tau ⟨m, Nat.lt_of_succ_lt hm⟩) :
    ∀ a b : Fin p, a < b → sig b ≤ tau a := by
  intro a b hab
  have hstep : ∀ (d : ℕ) (x : Fin p), x.1 = a.1 + 1 + d → sig x ≤ tau a := fun d => by
    induction d with
    | zero => exact fun x hx => (Fin.ext (by omega) : x = ⟨a.1 + 1, by omega⟩) ▸ hadj a.1 (by omega)
    | succ k ih =>
      intro x hx
      set mid : Fin p := ⟨a.1 + 1 + k, by omega⟩
      have hm_val : mid.1 = a.1 + 1 + k := rfl
      have h1 : sig x ≤ tau mid :=
        (Fin.ext (by omega) : x = ⟨mid.1 + 1, by omega⟩) ▸ hadj mid.1 (by omega)
      have h2 : tau mid ≤ sig mid := hup mid
      have h3 : sig mid ≤ tau a := ih mid rfl
      omega
  exact hstep (b.1 - (a.1 + 1)) b (by omega)
private theorem int_le_iff_half_lt {a b : ℤ} {x y : ℚ}
    (hxy : x - y = (b : ℚ) - (a : ℚ) + 1 / 2) : a ≤ b ↔ y < x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
    linarith
  · have hq : ((a - 1 : ℤ) : ℚ) < (b : ℚ) := by
      push_cast
      linarith
    have hz : a - 1 < b := by exact_mod_cast hq
    omega
/-- Exact `1 / 2` `ρ`-shift equivalence between `PieriInterlaces` and `HoloPieriStrict`. -/
theorem pieri_iff_holoPieriStrict {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hG : HasAmbientParity lam) (hH : HasSubgroupParity mu) :
    PieriInterlaces (invHoloKTypeG lam) (invHoloKTypeH mu) ↔ HoloPieriStrict lam mu := by
  have hlam := (harishChandraG_inv hG).symm
  have hmu := (harishChandraH_inv hH).symm
  set tau := invHoloKTypeG lam
  set sig := invHoloKTypeH mu
  have hup_iff : ∀ i : Fin p, tau i ≤ sig i ↔ lam.holoParam i < mu.holoSub i := fun i =>
    int_le_iff_half_lt (by
      conv_lhs => rw [hlam, hmu, harishChandraG, harishChandraH]
      ring)
  refine ⟨fun ⟨hup, hdown⟩ => ⟨fun i => (hup_iff i).mp (hup i), fun a b hab => ?_⟩,
    fun ⟨hup, hdown⟩ => ?_⟩
  · have hsb : (sig b : ℚ) ≤ (tau a : ℚ) := by exact_mod_cast hdown a b hab
    have hab_q : (a : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast (hab : a.1 + 1 ≤ b.1)
    conv_lhs => rw [hmu, harishChandraH]
    conv_rhs => rw [hlam, harishChandraG]
    linarith
  · have hup_z : ∀ i : Fin p, tau i ≤ sig i := fun i => (hup_iff i).mpr (hup i)
    refine ⟨hup_z, pieri_step_ind hup_z fun m hm => (int_le_iff_half_lt ?_).mpr
      (hdown ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self m))⟩
    conv_lhs => rw [hlam, hmu, harishChandraG, harishChandraH]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
/-- Exact `-1 / 2` `ρ`-shift equivalence between `GtInterlaces` and `AntiGtStrict`. -/
theorem gt_iff_antiGtStrict {p q : ℕ} {lam : AmbientParameter p q} {mu : SubgroupParameter p q}
    (hG : HasAmbientParity lam) (hH : HasSubgroupParity mu) :
    GtInterlaces (invAntiKTypeG lam) (invAntiKTypeH mu) ↔ AntiGtStrict lam mu := by
  have hlam := (harishChandraG_inv hG).symm
  have hmu := (harishChandraH_inv hH).symm
  refine forall_congr' fun k => ?_
  have hc1 : invAntiKTypeH mu k ≤ invAntiKTypeG lam k.castSucc ↔
      mu.antiSub k < lam.antiParam k.castSucc := int_le_iff_half_lt (by
    conv_lhs => rw [hlam, hmu, harishChandraG, harishChandraH]
    simp only [Fin.val_castSucc]
    ring)
  have hc2 : invAntiKTypeG lam k.succ ≤ invAntiKTypeH mu k ↔
      lam.antiParam k.succ < mu.antiSub k := int_le_iff_half_lt (by
    conv_lhs => rw [hlam, hmu, harishChandraG, harishChandraH]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring)
  rw [hc1, hc2, and_comm]
/-- Factorwise strict interlacing and unit `pieriMultiplicity` and `gtMultiplicity` under
`InterlacesHolo`. -/
theorem factors_of_interlacesHolo {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hint : InterlacesHolo lam mu) :
    pieriMultiplicity (invHoloKTypeG lam) (invHoloKTypeH mu) = 1 ∧
      gtMultiplicity (invAntiKTypeG lam) (invAntiKTypeH mu) = 1 ∧
      HoloPieriStrict lam mu ∧ AntiGtStrict lam mu :=
  ⟨by simp [pieriMultiplicity, (pieri_iff_holoPieriStrict hint.1.1 hint.2.1).mpr hint.2.2.1],
    by simp [gtMultiplicity, (gt_iff_antiGtStrict hint.1.1 hint.2.1).mpr hint.2.2.2],
    hint.2.2.1, hint.2.2.2⟩
private theorem ite_one_zero_le_one (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1
/-- Multiplicity-one upper bound: `branchingMultiplicity lam mu ≤ 1`. -/
theorem branchingMult_le_one {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) :
    branchingMultiplicity lam mu ≤ 1 := by
  unfold branchingMultiplicity
  split_ifs
  · exact Nat.mul_le_mul (ite_one_zero_le_one _) (ite_one_zero_le_one _)
  · exact Nat.zero_le 1
/-- Multiplicity-one criterion: `branchingMultiplicity lam mu = 1 ↔ InterlacesHolo lam mu`. -/
theorem branchingMult_eq_one_iff {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} : branchingMultiplicity lam mu = 1 ↔ InterlacesHolo lam mu := by
  unfold branchingMultiplicity InterlacesHolo pieriMultiplicity gtMultiplicity
  split_ifs with hch hp hg hg
  · exact ⟨fun _ => ⟨hch.1, hch.2, (pieri_iff_holoPieriStrict hch.1.1 hch.2).mp hp,
      (gt_iff_antiGtStrict hch.1.1 hch.2).mp hg⟩, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h,
      fun h => absurd ((gt_iff_antiGtStrict hch.1.1 hch.2).mpr h.2.2.2) hg⟩
  · exact ⟨fun h => by norm_num at h,
      fun h => absurd ((pieri_iff_holoPieriStrict hch.1.1 hch.2).mpr h.2.2.1) hp⟩
  · exact ⟨fun h => by norm_num at h,
      fun h => absurd ((pieri_iff_holoPieriStrict hch.1.1 hch.2).mpr h.2.2.1) hp⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd ⟨h.1, h.2.1⟩ hch⟩
/-- Vanishing characterization: `branchingMultiplicity lam mu = 0 ↔ ¬ InterlacesHolo lam mu`. -/
theorem branchingMult_eq_zero_iff {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} : branchingMultiplicity lam mu = 0 ↔ ¬ InterlacesHolo lam mu := by
  have hle := branchingMult_le_one lam mu
  rw [← branchingMult_eq_one_iff]
  omega
/-- Kobayashi discrete chamber preservation: `InterlacesHolo lam mu → IsHoloChamberH mu`. -/
theorem holoChamberH_of_interlaces {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hint : InterlacesHolo lam mu) : IsHoloChamberH mu := by
  rcases hint with ⟨hG, hparH, ⟨hp_up, hp_down⟩, hgt⟩
  refine ⟨hparH, fun a b hab => lt_trans (hp_down a b hab) (hp_up a), fun a b hab => ?_,
    fun i k => lt_trans (lt_trans (hgt k).2 (hG.2.2.2 i k.castSucc)) (hp_up i)⟩
  have hanti : lam.antiParam b.castSucc ≤ lam.antiParam a.succ := hG.2.2.1.antitone hab
  linarith [(hgt a).1, (hgt b).2]
/-- Finite set of subgroup `U(q)` parameter tuples `ν` interlacing `lam.antiParam`. -/
def antiBranchFinset {p q : ℕ} (lam : AmbientParameter p q) : Finset (Fin q → ℚ) :=
  (gtInterlacingFinset (invAntiKTypeG lam)).image
    (fun sigAnti => (harishChandraH p q (fun i => (i : ℤ)) sigAnti).antiSub)
/-- Membership in `antiBranchFinset lam` characterizes subgroup-coset tuples interlacing `μ'`. -/
theorem mem_antiBranchFinset_iff {p q : ℕ} {lam : AmbientParameter p q} (hG : HasAmbientParity lam)
    {nu : Fin q → ℚ} : nu ∈ antiBranchFinset lam ↔ (∀ k : Fin q, InSubgroupCoset p q (nu k)) ∧
      ∀ k : Fin q, lam.antiParam k.succ < nu k ∧ nu k < lam.antiParam k.castSucc := by
  unfold antiBranchFinset
  rw [Finset.mem_image]
  set mu₀ : SubgroupParameter p q :=
    ⟨(harishChandraH p q (fun r => (r : ℤ)) (fun k => (k : ℤ))).holoSub, nu⟩
  refine ⟨fun ⟨sigA, hmem, heq⟩ => ?_, fun ⟨hpar_nu, hstrict_nu⟩ => ?_⟩
  · subst heq
    have hparS := hasSubgroupParity_hcH p q (fun i => (i : ℤ)) sigA
    exact ⟨hparS.2, (gt_iff_antiGtStrict hG hparS).mp
      (by simpa only [invAntiKTypeH_hcH] using mem_gtInterlacingFinset.mp hmem)⟩
  · have hpar0 : HasSubgroupParity mu₀ :=
      ⟨(hasSubgroupParity_hcH p q (fun r => (r : ℤ)) (fun k => (k : ℤ))).1, hpar_nu⟩
    refine ⟨invAntiKTypeH mu₀,
      mem_gtInterlacingFinset.mpr ((gt_iff_antiGtStrict hG hpar0).mpr hstrict_nu), funext fun k =>
        by simpa only [harishChandraH, mu₀] using
          congr_arg (fun m : SubgroupParameter p q => m.antiSub k) (harishChandraH_inv hpar0)⟩
/-- Exact closed-form cardinality `(antiBranchFinset lam).card = ∏ k, (μ'_k - μ'_{k+1})`. -/
theorem ratCast_card_antiBranch {p q : ℕ} {lam : AmbientParameter p q} (hG : IsHoloChamberG lam) :
    ((antiBranchFinset lam).card : ℚ) =
      ∏ k : Fin q, (lam.antiParam k.castSucc - lam.antiParam k.succ) := by
  unfold antiBranchFinset
  have hinj : Function.Injective
      (fun sigA : Fin q → ℤ => (harishChandraH p q (fun i => (i : ℤ)) sigA).antiSub) :=
    fun s₁ s₂ heq => by
      simpa only [invAntiKTypeH_hcH] using
        congr_arg invAntiKTypeH (SubgroupParameter.ext rfl heq :
          harishChandraH p q (fun i => (i : ℤ)) s₁ = harishChandraH p q (fun i => (i : ℤ)) s₂)
  rw [Finset.card_image_of_injective _ hinj]
  have hlam_eq := (harishChandraG_inv hG.1).symm
  have hdom := ((isHoloChamberG_hcG_iff p q _ _).mp (hlam_eq ▸ hG)).2.1
  have hcard_q : ((gtInterlacingFinset (invAntiKTypeG lam)).card : ℚ) =
      ((∏ k : Fin q, (invAntiKTypeG lam k.castSucc - invAntiKTypeG lam k.succ + 1) : ℤ) : ℚ) := by
    exact_mod_cast natCast_card_gtFinset hdom
  rw [hcard_q, Int.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  conv_rhs => rw [hlam_eq, harishChandraG]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_sub, Int.cast_one]
  ring
/-- Non-vacuous inhabitation: `antiBranchFinset lam` is nonempty for every `IsHoloChamberG lam`. -/
theorem antiBranchFinset_nonempty {p q : ℕ} {lam : AmbientParameter p q}
    (hG : IsHoloChamberG lam) : (antiBranchFinset lam).Nonempty := by
  rw [← Finset.card_pos]
  have hpos_q : (0 : ℚ) < ((antiBranchFinset lam).card : ℚ) := by
    rw [ratCast_card_antiBranch hG]
    exact Finset.prod_pos fun k _ => sub_pos.mpr (hG.2.2.1 k.castSucc_lt_succ)
  exact_mod_cast hpos_q
end BranchingMultiplicityLaw
/-! ### 4. Constructive Beuzart-Plessis and Gan–Gross–Prasad Sign-Interlacing Law -/
section GgpSignInterlacing
/-- Full `(p + (q + 1))`-tuple of Harish-Chandra parameters of `G = U(p, q + 1)`. -/
def fullParamG {p q : ℕ} (lam : AmbientParameter p q) (r : Fin (p + (q + 1))) : ℚ :=
  Sum.elim lam.holoParam lam.antiParam (finSumFinEquiv.symm r)
/-- Full `(p + q)`-tuple of Harish-Chandra parameters of `H = U(p, q)`. -/
def fullParamH {p q : ℕ} (mu : SubgroupParameter p q) (s : Fin (p + q)) : ℚ :=
  Sum.elim mu.holoSub mu.antiSub (finSumFinEquiv.symm s)
/-- Holomorphic chamber signature `+1` (`r < p`) and `-1` (`p ≤ r`) for `G = U(p, q + 1)`. -/
def chamberSignG (p q : ℕ) (r : Fin (p + (q + 1))) : ℤ := if r.1 < p then 1 else -1
/-- Holomorphic chamber signature `+1` (`s < p`) and `-1` (`p ≤ s`) for `H = U(p, q)`. -/
def chamberSignH (p q : ℕ) (s : Fin (p + q)) : ℤ := if s.1 < p then 1 else -1
/-- Number of ambient parameters `fullParamG lam r` strictly exceeding `x : ℚ`. -/
def exceedCountG {p q : ℕ} (lam : AmbientParameter p q) (x : ℚ) : ℕ :=
  (Finset.univ.filter fun r : Fin (p + (q + 1)) => x < fullParamG lam r).card
/-- Number of subgroup parameters `fullParamH mu s` strictly exceeding `x : ℚ`. -/
def exceedCountH {p q : ℕ} (mu : SubgroupParameter p q) (x : ℚ) : ℕ :=
  (Finset.univ.filter fun s : Fin (p + q) => x < fullParamH mu s).card
/-- Local Gan–Gross–Prasad alternating sign at subgroup index `s : Fin (p + q)`. -/
def ggpSignH {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q)
    (s : Fin (p + q)) : ℤ := (-1 : ℤ) ^ (exceedCountG lam (fullParamH mu s) + s.1)
/-- Local Gan–Gross–Prasad alternating sign at ambient index `r : Fin (p + (q + 1))`. -/
def ggpSignG {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q)
    (r : Fin (p + (q + 1))) : ℤ := (-1 : ℤ) ^ (exceedCountH mu (fullParamG lam r) + r.1 + 1)
/-- Total Gan–Gross–Prasad alternating sign product `∏ s, ggpSignH lam mu s`. -/
def ggpInterlacingSign {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) : ℤ :=
  ∏ s : Fin (p + q), ggpSignH lam mu s
/-- Two-sided Gan–Gross–Prasad and Beuzart-Plessis epsilon-dichotomy sign-matching condition. -/
def MatchesGgpSigns {p q : ℕ} (lam : AmbientParameter p q) (mu : SubgroupParameter p q) : Prop :=
  (∀ s : Fin (p + q), ggpSignH lam mu s = chamberSignH p q s) ∧
    ∀ r : Fin (p + (q + 1)), ggpSignG lam mu r = chamberSignG p q r
private theorem fullParamG_inl {p q : ℕ} (lam : AmbientParameter p q) (i : Fin p) :
    fullParamG lam (finSumFinEquiv (Sum.inl i)) = lam.holoParam i := by
  simp only [fullParamG, Equiv.symm_apply_apply, Sum.elim_inl]
private theorem fullParamG_inr {p q : ℕ} (lam : AmbientParameter p q) (j : Fin (q + 1)) :
    fullParamG lam (finSumFinEquiv (Sum.inr j)) = lam.antiParam j := by
  simp only [fullParamG, Equiv.symm_apply_apply, Sum.elim_inr]
private theorem fullParamH_inl {p q : ℕ} (mu : SubgroupParameter p q) (i : Fin p) :
    fullParamH mu (finSumFinEquiv (Sum.inl i)) = mu.holoSub i := by
  simp only [fullParamH, Equiv.symm_apply_apply, Sum.elim_inl]
private theorem fullParamH_inr {p q : ℕ} (mu : SubgroupParameter p q) (k : Fin q) :
    fullParamH mu (finSumFinEquiv (Sum.inr k)) = mu.antiSub k := by
  simp only [fullParamH, Equiv.symm_apply_apply, Sum.elim_inr]
/-- Left-block evaluations of `fullParamG`, `fullParamH`, `chamberSignG`, and `chamberSignH`. -/
theorem fullParam_and_chamberSign_inl {p q : ℕ} (lam : AmbientParameter p q)
    (mu : SubgroupParameter p q) (i : Fin p) :
    fullParamG lam (finSumFinEquiv (Sum.inl i)) = lam.holoParam i ∧
      fullParamH mu (finSumFinEquiv (Sum.inl i)) = mu.holoSub i ∧
      chamberSignG p q (finSumFinEquiv (Sum.inl i)) = 1 ∧
      chamberSignH p q (finSumFinEquiv (Sum.inl i)) = 1 :=
  ⟨fullParamG_inl lam i, fullParamH_inl mu i,
    by simp [chamberSignG, finSumFinEquiv_apply_left, i.2],
    by simp [chamberSignH, finSumFinEquiv_apply_left, i.2]⟩
private theorem sumElim_strictAnti {m n : ℕ} {f : Fin m → ℚ} {g : Fin n → ℚ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hfg : ∀ i j, g j < f i) :
    StrictAnti (fun r : Fin (m + n) => Sum.elim f g (finSumFinEquiv.symm r)) := by
  intro r₁ r₂ hr
  rcases finSumFinEquiv.surjective r₁ with ⟨i₁ | j₁, rfl⟩
  · rcases finSumFinEquiv.surjective r₂ with ⟨i₂ | j₂, rfl⟩
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left] at hr
      simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using hf hr
    · simpa only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using hfg i₁ j₂
  · rcases finSumFinEquiv.surjective r₂ with ⟨i₂ | j₂, rfl⟩
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_natAdd,
        Fin.val_castAdd] at hr
      omega
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd,
        Fin.val_natAdd] at hr
      simpa only [Equiv.symm_apply_apply, Sum.elim_inr] using hg (Fin.mk_lt_mk.mpr (by omega))
private theorem card_fin_lt_eq {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun t : Fin N => t.1 < m).card = m := by
  have heq : (Finset.univ.filter fun t : Fin N => t.1 < m).image Fin.val = Finset.range m := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨t, ht, hk⟩ => hk ▸ ht, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
private theorem cutoff_sum_card {p n m : ℕ} (hm : m ≤ p + n) {f : Fin p → ℚ} {g : Fin n → ℚ}
    {x : ℚ} (hf : ∀ a : Fin p, x < f a ↔ a.1 < m) (hg : ∀ b : Fin n, x < g b ↔ p + b.1 < m) :
    (Finset.univ.filter fun t : Fin (p + n) =>
      x < Sum.elim f g (finSumFinEquiv.symm t)).card = m := by
  have hfg : (Finset.univ.filter fun t : Fin (p + n) =>
      x < Sum.elim f g (finSumFinEquiv.symm t)) = Finset.univ.filter fun t => t.1 < m :=
    Finset.ext fun t => by
      rcases finSumFinEquiv.surjective t with ⟨a | b, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          Sum.elim_inl]
        simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd] using hf a
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          Sum.elim_inr]
        simpa only [finSumFinEquiv_apply_right, Fin.val_natAdd] using hg b
  rw [hfg, card_fin_lt_eq hm]
private theorem cutoff_iff_of_strictAnti_card {N m : ℕ} (hm : m ≤ N) {f : Fin N → ℚ}
    (hanti : StrictAnti f) {x : ℚ}
    (hcard : (Finset.univ.filter fun t : Fin N => x < f t).card = m) (t : Fin N) :
    x < f t ↔ t.1 < m := by
  set A := Finset.univ.filter fun u : Fin N => x < f u
  set B := Finset.univ.filter fun u : Fin N => u.1 < m
  have hB : B.card = m := card_fin_lt_eq hm
  refine ⟨fun hxt => ?_, fun htm => ?_⟩
  · by_contra hge
    have hsub : B ⊆ A := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      lt_trans hxt (hanti (Fin.mk_lt_mk.mpr (by
        have hu' := (Finset.mem_filter.mp hu).2
        omega)))⟩
    have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
      hge (Finset.mem_filter.mp (show t ∈ B from
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, hxt⟩)).2⟩)
    omega
  · by_contra hle
    have hsub : A ⊆ B := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
      by_contra huge
      exact hle (lt_of_lt_of_le (Finset.mem_filter.mp hu).2
        (hanti.antitone (Fin.mk_le_mk.mpr (by omega))))⟩
    have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
      hle (Finset.mem_filter.mp (show t ∈ A from
        heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, htm⟩)).2⟩)
    omega
private theorem neg_one_pow_even {n : ℕ} (heven : n % 2 = 0) : (-1 : ℤ) ^ n = 1 := by
  rw [(show n = 2 * (n / 2) by omega), pow_mul]
  norm_num
private theorem neg_one_pow_odd {n : ℕ} (hodd : n % 2 = 1) : (-1 : ℤ) ^ n = -1 := by
  rw [(show n = 2 * (n / 2) + 1 by omega), pow_add, pow_one, pow_mul]
  norm_num
/-- Forward GGP verification: `InterlacesHolo lam mu → MatchesGgpSigns lam mu`. -/
theorem matchesGgp_of_interlaces {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hint : InterlacesHolo lam mu) : MatchesGgpSigns lam mu := by
  have hH : IsHoloChamberH mu := holoChamberH_of_interlaces hint
  rcases hint with ⟨hG, _, ⟨hp_up, hp_down⟩, hgt⟩
  refine ⟨fun s => ?_, fun r => ?_⟩
  · obtain ⟨i | k, rfl⟩ := finSumFinEquiv.surjective s
    · have hcG : exceedCountG lam (mu.holoSub i) = i.1 := cutoff_sum_card (by omega)
        (fun a => ⟨fun hlt => by
          by_contra hge
          linarith [hG.2.1.antitone (Fin.mk_le_mk.mpr (by omega) : i ≤ a), hp_up i],
          fun hlt => hp_down a i hlt⟩)
        (fun j => ⟨fun hlt => by linarith [hG.2.2.2 i j, hp_up i],
          fun hlt => absurd hlt (by omega)⟩)
      unfold ggpSignH chamberSignH
      rw [fullParamH_inl, hcG, finSumFinEquiv_apply_left, Fin.val_castAdd]
      simp only [i.2, ↓reduceIte]
      exact neg_one_pow_even (by omega)
    · have hcG : exceedCountG lam (mu.antiSub k) = p + k.1 + 1 := cutoff_sum_card (by omega)
        (fun a => ⟨fun _ => by omega, fun _ => lt_trans (hgt k).2 (hG.2.2.2 a k.castSucc)⟩)
        (fun j => ⟨fun hlt => by
          by_contra hge
          linarith [hG.2.2.1.antitone (Fin.le_def.mpr (show k.succ.1 ≤ j.1 by
            rw [Fin.val_succ]
            omega)), (hgt k).1],
          fun hlt => lt_of_lt_of_le (hgt k).2 (hG.2.2.1.antitone (Fin.le_def.mpr
            (show j.1 ≤ k.castSucc.1 by
              rw [Fin.val_castSucc]
              omega)))⟩)
      unfold ggpSignH chamberSignH
      rw [fullParamH_inr, hcG, finSumFinEquiv_apply_right, Fin.val_natAdd]
      simp only [(show ¬ (p + k.1 < p) by omega), ↓reduceIte]
      exact neg_one_pow_odd (by omega)
  · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective r
    · have hcH : exceedCountH mu (lam.holoParam i) = i.1 + 1 := cutoff_sum_card (by omega)
        (fun a => ⟨fun hlt => by
          by_contra hge
          exact absurd hlt (not_lt_of_gt (hp_down i a (Fin.mk_lt_mk.mpr (by omega)))),
          fun hlt => lt_of_lt_of_le (hp_up i) (hH.2.1.antitone (Fin.mk_le_mk.mpr (by omega)))⟩)
        (fun k => ⟨fun hlt => by linarith [(hgt k).2, hG.2.2.2 i k.castSucc],
          fun hlt => absurd hlt (by omega)⟩)
      unfold ggpSignG chamberSignG
      rw [fullParamG_inl, hcH, finSumFinEquiv_apply_left, Fin.val_castAdd]
      simp only [i.2, ↓reduceIte]
      exact neg_one_pow_even (by omega)
    · have hcH : exceedCountH mu (lam.antiParam j) = p + j.1 := cutoff_sum_card (by omega)
        (fun a => ⟨fun _ => by omega, fun _ => lt_trans (hG.2.2.2 a j) (hp_up a)⟩)
        (fun k => ⟨fun hlt => by
          by_contra hge
          linarith [hG.2.2.1.antitone (Fin.le_def.mpr (show j.1 ≤ k.castSucc.1 by
            rw [Fin.val_castSucc]
            omega)), (hgt k).2],
          fun hlt => lt_of_le_of_lt (hG.2.2.1.antitone (Fin.le_def.mpr
            (show k.succ.1 ≤ j.1 by
              rw [Fin.val_succ]
              omega))) (hgt k).1⟩)
      unfold ggpSignG chamberSignG
      rw [fullParamG_inr, hcH, finSumFinEquiv_apply_right, Fin.val_natAdd]
      simp only [(show ¬ (p + j.1 < p) by omega), ↓reduceIte]
      exact neg_one_pow_odd (by omega)
/-- Under `InterlacesHolo lam mu`, `exceedCountH` vanishes at the top subgroup coordinate
`mu.holoSub ⟨0, hp⟩`, and `ggpSignH`, `ggpSignG` equal `chamberSignH`, `chamberSignG`. -/
theorem ggpSigns_eq_of_interlaces {p q : ℕ} (hp : 1 ≤ p) {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hint : InterlacesHolo lam mu) (s : Fin (p + q))
    (r : Fin (p + (q + 1))) :
    exceedCountH mu (mu.holoSub ⟨0, hp⟩) = 0 ∧
      ggpSignH lam mu s = chamberSignH p q s ∧ ggpSignG lam mu r = chamberSignG p q r := by
  have hH : IsHoloChamberH mu := holoChamberH_of_interlaces hint
  refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ => not_lt_of_ge ?_),
    (matchesGgp_of_interlaces hint).1 s, (matchesGgp_of_interlaces hint).2 r⟩
  rcases finSumFinEquiv.surjective t with ⟨a | k, rfl⟩
  · simpa only [fullParamH_inl] using hH.2.1.antitone (Fin.mk_le_mk.mpr (Nat.zero_le a.1))
  · simpa only [fullParamH_inr] using le_of_lt (hH.2.2.2 ⟨0, hp⟩ k)
/-- On every holomorphic branching summand, `ggpInterlacingSign lam mu = (-1)^q`. -/
theorem ggpInterlacingSign_eq {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hint : InterlacesHolo lam mu) :
    ggpInterlacingSign lam mu = (-1 : ℤ) ^ q := by
  unfold ggpInterlacingSign
  rw [Finset.prod_congr rfl (fun s _ => (matchesGgp_of_interlaces hint).1 s),
    ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  have hp1 : (∏ i : Fin p, chamberSignH p q (finSumFinEquiv (Sum.inl i))) = 1 :=
    Finset.prod_eq_one fun i _ => by
      rw [chamberSignH, finSumFinEquiv_apply_left, Fin.val_castAdd]
      simp only [i.2, ↓reduceIte]
  have hc : (∏ k : Fin q, chamberSignH p q (finSumFinEquiv (Sum.inr k))) = ∏ k : Fin q, (-1 : ℤ) :=
    Finset.prod_congr rfl fun k _ => by
      rw [chamberSignH, finSumFinEquiv_apply_right, Fin.val_natAdd]
      simp only [(show ¬ (p + k.1 < p) by omega), ↓reduceIte]
  rw [hp1, hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
/-- Constructive pigeonhole converse (`1 ≤ p`): `MatchesGgpSigns` implies `InterlacesHolo`. -/
theorem interlaces_of_matchesGgp {p q : ℕ} (hp : 1 ≤ p) {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hG : IsHoloChamberG lam) (hH : IsHoloChamberH mu)
    (hggp : MatchesGgpSigns lam mu) : InterlacesHolo lam mu := by
  have hantiG : StrictAnti (fullParamG lam) := sumElim_strictAnti hG.2.1 hG.2.2.1 hG.2.2.2
  have hantiH : StrictAnti (fullParamH mu) := sumElim_strictAnti hH.2.1 hH.2.2.1 hH.2.2.2
  set cH : Fin (p + (q + 1)) → ℕ := fun r => exceedCountH mu (fullParamG lam r)
  set tgt : ℕ → ℕ := fun r => if r < p then r + 1 else r
  have hcH_mono : Monotone cH := fun r₁ r₂ hr => Finset.card_le_card fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ s,
      lt_of_le_of_lt (hantiG.antitone hr) (Finset.mem_filter.mp hs).2⟩
  have htgt_step : ∀ r : ℕ, tgt (r + 1) ≤ tgt r + 1 := fun r => by
    dsimp only [tgt]
    split_ifs
    · omega
    · omega
    · omega
    · omega
  have hpar : ∀ (r : ℕ) (hr : r < p + (q + 1)), cH ⟨r, hr⟩ % 2 = tgt r % 2 := fun r hr => by
    have hg := hggp.2 ⟨r, hr⟩
    change (-1 : ℤ) ^ (cH ⟨r, hr⟩ + r + 1) = if r < p then 1 else -1 at hg
    by_cases hlt : r < p
    · simp only [tgt, hlt, ↓reduceIte] at hg ⊢
      by_contra hne
      rw [neg_one_pow_odd (by omega)] at hg
      omega
    · simp only [tgt, hlt, ↓reduceIte] at hg ⊢
      by_contra hne
      rw [neg_one_pow_even (by omega)] at hg
      omega
  have hlow : ∀ (r : ℕ) (hr : r < p + (q + 1)), tgt r ≤ cH ⟨r, hr⟩ := fun r => by
    induction r with
    | zero =>
      intro hr
      have hp0 := hpar 0 hr
      have h0p : 0 < p := hp
      simp only [tgt, h0p, ↓reduceIte] at hp0 ⊢
      omega
    | succ r ih =>
      intro hr
      have hip := ih (by omega)
      have hm := hcH_mono (Fin.mk_le_mk.mpr (Nat.le_succ r) :
        (⟨r, by omega⟩ : Fin (p + (q + 1))) ≤ ⟨r + 1, hr⟩)
      have hp1 := hpar (r + 1) hr
      have hst := htgt_step r
      omega
  have hup : ∀ (k : ℕ) (hk : k ≤ p + q), cH ⟨p + q - k, by omega⟩ ≤ tgt (p + q - k) := fun k => by
    induction k with
    | zero =>
      intro _
      have htop : cH ⟨p + q, by omega⟩ ≤ p + q := by
        simpa only [cH, exceedCountH, Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin (p + q)))
            (fun s => fullParamG lam ⟨p + q, by omega⟩ < fullParamH mu s)
      simpa only [Nat.sub_zero, tgt, (show ¬ (p + q < p) by omega), ↓reduceIte] using htop
    | succ k ih =>
      intro hk
      have hip := ih (Nat.le_of_succ_le hk)
      have hm := hcH_mono (Fin.mk_le_mk.mpr (by omega) :
        (⟨p + q - (k + 1), by omega⟩ : Fin (p + (q + 1))) ≤ ⟨p + q - k, by omega⟩)
      have hp0 := hpar (p + q - (k + 1)) (by omega)
      have hst : tgt (p + q - k) ≤ tgt (p + q - (k + 1)) + 1 := by
        simpa only [(show p + q - (k + 1) + 1 = p + q - k by omega)] using
          htgt_step (p + q - (k + 1))
      omega
  have hcH_eq : ∀ r : Fin (p + (q + 1)), cH r = tgt r.1 := fun r => by
    have hl : tgt r.1 ≤ cH r := hlow r.1 r.2
    have hr_sub : p + q - (p + q - r.1) = r.1 := by omega
    have hfin : (⟨p + q - (p + q - r.1), by omega⟩ : Fin (p + (q + 1))) = r := Fin.ext hr_sub
    have hu : cH r ≤ tgt r.1 := by simpa only [hfin, hr_sub] using hup (p + q - r.1) (by omega)
    omega
  have hc_inl : ∀ (i b : Fin p), lam.holoParam i < mu.holoSub b ↔ b.1 < i.1 + 1 := fun i b => by
    have he := hcH_eq (finSumFinEquiv (Sum.inl i))
    dsimp only [cH] at he
    rw [fullParamG_inl] at he
    have hc : exceedCountH mu (lam.holoParam i) = i.1 + 1 := by
      simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd, tgt, i.2, ↓reduceIte] using he
    have hiff := cutoff_iff_of_strictAnti_card (m := i.1 + 1) (by omega) hantiH hc
      (finSumFinEquiv (Sum.inl b))
    rwa [fullParamH_inl, finSumFinEquiv_apply_left, Fin.val_castAdd] at hiff
  have hc_inr : ∀ (j : Fin (q + 1)) (k : Fin q),
      lam.antiParam j < mu.antiSub k ↔ p + k.1 < p + j.1 := fun j k => by
    have he := hcH_eq (finSumFinEquiv (Sum.inr j))
    dsimp only [cH] at he
    rw [fullParamG_inr] at he
    have hc : exceedCountH mu (lam.antiParam j) = p + j.1 := by
      simpa only [finSumFinEquiv_apply_right, Fin.val_natAdd, tgt, (show ¬ (p + j.1 < p) by omega),
        ↓reduceIte] using he
    have hiff := cutoff_iff_of_strictAnti_card (m := p + j.1) (by omega) hantiH hc
      (finSumFinEquiv (Sum.inr k))
    rwa [fullParamH_inr, finSumFinEquiv_apply_right, Fin.val_natAdd] at hiff
  refine ⟨hG, hH.1, ⟨fun i => (hc_inl i i).mpr (Nat.lt_succ_self i.1), fun a b hab => ?_⟩,
    fun k => ⟨(hc_inr k.succ k).mpr (by
      rw [Fin.val_succ]
      omega), ?_⟩⟩
  · have hnb : ¬ (b.1 < a.1 + 1) := by
      have hab' : a.1 < b.1 := hab
      omega
    exact lt_of_le_of_ne (le_of_not_gt (mt (hc_inl a b).mp hnb))
      (ambient_ne_subgroup_of_coset (hG.1.1 a) (hH.1.1 b)).symm
  · have hnk : ¬ (p + k.1 < p + k.castSucc.1) := by
      rw [Fin.val_castSucc]
      omega
    exact lt_of_le_of_ne (le_of_not_gt (mt (hc_inr k.castSucc k).mp hnk))
      (ambient_ne_subgroup_of_coset (hG.1.2 k.castSucc) (hH.1.2 k)).symm
/-- Complete GGP and Jakobsen–Vergne equivalence on holomorphic chambers (`1 ≤ p`). -/
theorem branchingMult_one_iff_ggp {p q : ℕ} (hp : 1 ≤ p) {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} (hG : IsHoloChamberG lam) (hH : IsHoloChamberH mu) :
    branchingMultiplicity lam mu = 1 ↔ MatchesGgpSigns lam mu := by
  rw [branchingMult_eq_one_iff]
  exact ⟨matchesGgp_of_interlaces, interlaces_of_matchesGgp hp hG hH⟩
end GgpSignInterlacing
/-! ### 5. Concrete Ground Realizations at `(2, 2)` and `(3, 2)` and Sharpness Counterexamples -/
section GroundRealizationsAndSharpness
/-- Ambient holomorphic parameter at `(p, q) = (2, 2)` with entries `(6, 3)` and `(1, -1, -4)`. -/
def ambientRank22 : AmbientParameter 2 2 := ⟨![6, 3], ![1, -1, -4]⟩
/-- Ambient holomorphic parameter at `(p, q) = (3, 2)` with half-integer coordinates. -/
def ambientRank32 : AmbientParameter 3 2 := ⟨![13 / 2, 9 / 2, 5 / 2], ![1 / 2, -3 / 2, -7 / 2]⟩
/-- Interlacing subgroup parameter of `U(2, 2)` in `ℤ + 1 / 2`. -/
def subInterlacing22 : SubgroupParameter 2 2 := ⟨![15 / 2, 9 / 2], ![1 / 2, -5 / 2]⟩
/-- Non-interlacing subgroup parameter of `U(2, 2)` where `ν_0 = 5 / 2` enters `(1, 3)`. -/
def subWallViol22 : SubgroupParameter 2 2 := ⟨![15 / 2, 9 / 2], ![5 / 2, -5 / 2]⟩
/-- Interlacing subgroup parameter of `U(3, 2)` in `ℤ`. -/
def subInterlacing32 : SubgroupParameter 3 2 := ⟨![8, 5, 3], ![0, -2]⟩
/-- Non-interlacing subgroup parameter of `U(3, 2)` where `ν_0 = 4` exceeds `λ_2 = 5 / 2`. -/
def subOuterViol32 : SubgroupParameter 3 2 := ⟨![8, 6, 5], ![4, -2]⟩
/-- Degree-`2` monic normal-fiber highest-weight polynomial `X (0, 2) ^ 2` in rank `(2, 2)`. -/
noncomputable def normalHwv22 : MvPolynomial (Fin 2 × Fin 3) ℚ := MvPolynomial.X (0, 2) ^ 2
/-- Degree-`2` monic subgroup-tangent polynomial `X (0, 0) ^ 2` in rank `(2, 2)`. -/
noncomputable def tangentVec22 : MvPolynomial (Fin 2 × Fin 3) ℚ := MvPolynomial.X (0, 0) ^ 2
/-- Degree-`3` monic normal-fiber highest-weight polynomial `X (0, 2) ^ 3` in rank `(3, 2)`. -/
noncomputable def normalHwv32 : MvPolynomial (Fin 3 × Fin 3) ℚ := MvPolynomial.X (0, 2) ^ 3
private theorem vec2_eq {f g : Fin 2 → ℚ} (h : f 0 = g 0 ∧ f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.mpr h)
private theorem vec3_eq {f g : Fin 3 → ℚ} (h : f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2) : f = g :=
  funext fun i => by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
private theorem amb22_eq : ambientRank22 = harishChandraG 2 2 ![7, 5] ![-1, -2, -4] :=
  AmbientParameter.ext (vec2_eq (by norm_num [ambientRank22, harishChandraG]))
    (vec3_eq (by norm_num [ambientRank22, harishChandraG]))
private theorem amb32_eq : ambientRank32 = harishChandraG 3 2 ![7, 6, 5] ![-2, -3, -4] :=
  AmbientParameter.ext (vec3_eq (by norm_num [ambientRank32, harishChandraG]))
    (vec3_eq (by norm_num [ambientRank32, harishChandraG]))
private theorem mult_hc_eq_one {p q : ℕ} {tH : Fin p → ℤ} {tA : Fin (q + 1) → ℤ}
    {sH : Fin p → ℤ} {sA : Fin q → ℤ} (hG : IsHoloChamberG (harishChandraG p q tH tA))
    (hp : PieriInterlaces tH sH) (hg : GtInterlaces tA sA) :
    branchingMultiplicity (harishChandraG p q tH tA) (harishChandraH p q sH sA) = 1 := by
  have hH := hasSubgroupParity_hcH p q sH sA
  exact branchingMult_eq_one_iff.mpr ⟨hG, hH,
    (pieri_iff_holoPieriStrict hG.1 hH).mp (by simpa only [invHoloKTypeG_hcG, invHoloKTypeH_hcH]),
    (gt_iff_antiGtStrict hG.1 hH).mp (by simpa only [invAntiKTypeG_hcG, invAntiKTypeH_hcH])⟩
private theorem x_pow_fock_and_deg {σ : Type*} (ij : σ) (d : ℕ) :
    fockNormSq ((MvPolynomial.X ij : MvPolynomial σ ℚ) ^ d) = (d.factorial : ℚ) ∧
      ((MvPolynomial.X ij : MvPolynomial σ ℚ) ^ d).totalDegree = d := by
  rw [MvPolynomial.X_pow_eq_monomial, fockNormSq_monomial, multiFactorial,
    Finsupp.prod_single_index (by simp), MvPolynomial.totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_single_index rfl, one_pow, mul_one]
  exact ⟨rfl, rfl⟩
/-- Ground branching verification at `(p, q) = (2, 2)`. -/
theorem ground_rank22_branching : IsHoloChamberG ambientRank22 ∧ IsHoloChamberH subWallViol22 ∧
    branchingMultiplicity ambientRank22 subInterlacing22 = 1 ∧
    branchingMultiplicity ambientRank22 subWallViol22 = 0 := by
  have hG : IsHoloChamberG ambientRank22 := amb22_eq.symm ▸ (isHoloChamberG_hcG_iff 2 2 _ _).mpr
    ⟨Fin.antitone_iff_succ_le.mpr (by decide), Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩
  have hHv_eq : subWallViol22 = harishChandraH 2 2 ![8, 6] ![1, -3] :=
    SubgroupParameter.ext (vec2_eq (by norm_num [subWallViol22, harishChandraH]))
      (vec2_eq (by norm_num [subWallViol22, harishChandraH]))
  have hHv : IsHoloChamberH subWallViol22 := hHv_eq.symm ▸ (isHoloChamberH_hcH_iff 2 2 _ _).mpr
    ⟨Fin.antitone_iff_succ_le.mpr (by decide), Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩
  have hsi_eq : subInterlacing22 = harishChandraH 2 2 ![8, 6] ![-1, -3] :=
    SubgroupParameter.ext (vec2_eq (by norm_num [subInterlacing22, harishChandraH]))
      (vec2_eq (by norm_num [subInterlacing22, harishChandraH]))
  refine ⟨hG, hHv, ?_, branchingMult_eq_zero_iff.mpr fun hint => ?_⟩
  · rw [amb22_eq, hsi_eq]
    exact mult_hc_eq_one (amb22_eq ▸ hG) (by decide) (by decide)
  · have hk := (hint.2.2.2 0).2
    norm_num [ambientRank22, subWallViol22] at hk
/-- Sharpness theorem (iii): single-parameter wall crossing negates the GGP local sign. -/
theorem sharpness_ggp_wall_flip {p q : ℕ} (lam : AmbientParameter p q) (r₀ : Fin (p + (q + 1)))
    {x₁ x₂ : ℚ} (hx₁ : x₁ < fullParamG lam r₀) (hx₂ : fullParamG lam r₀ < x₂)
    (hiso : ∀ r : Fin (p + (q + 1)), r ≠ r₀ → (x₁ < fullParamG lam r ↔ x₂ < fullParamG lam r))
    (s : ℕ) : exceedCountG lam x₁ = exceedCountG lam x₂ + 1 ∧
      (-1 : ℤ) ^ (exceedCountG lam x₁ + s) = -((-1 : ℤ) ^ (exceedCountG lam x₂ + s)) := by
  set S₂ := Finset.univ.filter fun r : Fin (p + (q + 1)) => x₂ < fullParamG lam r
  have hnot2 : r₀ ∉ S₂ := fun hm => not_lt_of_gt hx₂ (Finset.mem_filter.mp hm).2
  have hins : (Finset.univ.filter fun r => x₁ < fullParamG lam r) = insert r₀ S₂ := Finset.ext
    fun r => by
      simp only [S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hr : r = r₀
      · subst hr
        exact ⟨fun _ => Or.inl rfl, fun _ => hx₁⟩
      · simpa only [hr, false_or] using hiso r hr
  have hcard : exceedCountG lam x₁ = exceedCountG lam x₂ + 1 := by
    change (Finset.univ.filter fun r => x₁ < fullParamG lam r).card = S₂.card + 1
    rw [hins, Finset.card_insert_of_notMem hnot2]
  refine ⟨hcard, ?_⟩
  rw [hcard, (show exceedCountG lam x₂ + 1 + s = (exceedCountG lam x₂ + s) + 1 by omega),
    pow_add, pow_one]
  ring
private theorem card_anti2 {p : ℕ} {lam : AmbientParameter p 2} (hG : IsHoloChamberG lam) {n : ℕ}
    (hr : (∏ k : Fin 2, (lam.antiParam k.castSucc - lam.antiParam k.succ)) = (n : ℚ)) :
    (antiBranchFinset lam).card = n := by
  have hq := (ratCast_card_antiBranch hG).trans hr
  exact_mod_cast hq
/-- Ground compact interlacing count and GGP sign dichotomy at `(p, q) = (2, 2)`. -/
theorem ground_rank22_ggp_and_card :
    (antiBranchFinset ambientRank22).card = 6 ∧ MatchesGgpSigns ambientRank22 subInterlacing22 ∧
    ggpInterlacingSign ambientRank22 subInterlacing22 = 1 ∧
    ¬ MatchesGgpSigns ambientRank22 subWallViol22 := by
  rcases ground_rank22_branching with ⟨hG, hHv, hm1, hm0⟩
  have hint := branchingMult_eq_one_iff.mp hm1
  have hcard : (antiBranchFinset ambientRank22).card = 6 := card_anti2 hG (by
    rw [Fin.prod_univ_two]
    norm_num [ambientRank22])
  refine ⟨hcard, matchesGgp_of_interlaces hint, ?_, fun hggp => ?_⟩
  · rw [ggpInterlacingSign_eq hint]
    norm_num
  · have h1 := (branchingMult_one_iff_ggp (by decide) hG hHv).mpr hggp
    omega
/-- Ground polynomial verification at `(p, q) = (2, 2)`. -/
theorem ground_rank22_normalHwv : normalHwv22 ∈ tangentInvSubalgebra ℚ 2 2 ∧
    fockNormSq normalHwv22 = 2 ∧ normalHwv22.totalDegree = 2 := by
  have heq : normalHwv22 = ((normalFiberLinEquiv ℚ 2 2 (MvPolynomial.X (0 : Fin 2) ^ 2) :
      tangentInvSubalgebra ℚ 2 2) : MvPolynomial (Fin 2 × Fin 3) ℚ) := by
    change normalHwv22 = normalPolyHom ℚ 2 2 (MvPolynomial.X (0 : Fin 2) ^ 2)
    rw [normalHwv22, normalPolyHom, map_pow, MvPolynomial.rename_X]
    rfl
  have hfd := x_pow_fock_and_deg ((0 : Fin 2), (2 : Fin 3)) 2
  exact ⟨heq ▸ (normalFiberLinEquiv ℚ 2 2 (MvPolynomial.X (0 : Fin 2) ^ 2)).2,
    hfd.1.trans (by norm_num [Nat.factorial]), hfd.2⟩
/-- Ground branching verification at `(p, q) = (3, 2)` (odd-sum coset parity). -/
theorem ground_rank32_branching :
    IsHoloChamberG ambientRank32 ∧ IsHoloChamberH subOuterViol32 ∧
    branchingMultiplicity ambientRank32 subInterlacing32 = 1 ∧
    branchingMultiplicity ambientRank32 subOuterViol32 = 0 := by
  have hG : IsHoloChamberG ambientRank32 := amb32_eq.symm ▸ (isHoloChamberG_hcG_iff 3 2 _ _).mpr
    ⟨Fin.antitone_iff_succ_le.mpr (by decide), Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩
  have hHv_eq : subOuterViol32 = harishChandraH 3 2 ![8, 7, 7] ![2, -3] :=
    SubgroupParameter.ext (vec3_eq (by norm_num [subOuterViol32, harishChandraH]))
      (vec2_eq (by norm_num [subOuterViol32, harishChandraH]))
  have hHv : IsHoloChamberH subOuterViol32 := hHv_eq.symm ▸ (isHoloChamberH_hcH_iff 3 2 _ _).mpr
    ⟨Fin.antitone_iff_succ_le.mpr (by decide), Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩
  have hsi_eq : subInterlacing32 = harishChandraH 3 2 ![8, 6, 5] ![-2, -3] :=
    SubgroupParameter.ext (vec3_eq (by norm_num [subInterlacing32, harishChandraH]))
      (vec2_eq (by norm_num [subInterlacing32, harishChandraH]))
  refine ⟨hG, hHv, ?_, branchingMult_eq_zero_iff.mpr fun hint => ?_⟩
  · rw [amb32_eq, hsi_eq]
    exact mult_hc_eq_one (amb32_eq ▸ hG) (by decide) (by decide)
  · have hk := (hint.2.2.2 0).2
    norm_num [ambientRank32, subOuterViol32] at hk
/-- Ground compact interlacing count and GGP sign match at `(p, q) = (3, 2)`. -/
theorem ground_rank32_ggp_and_card :
    (antiBranchFinset ambientRank32).card = 4 ∧ MatchesGgpSigns ambientRank32 subInterlacing32 ∧
    ggpInterlacingSign ambientRank32 subInterlacing32 = 1 := by
  have hint := branchingMult_eq_one_iff.mp ground_rank32_branching.2.2.1
  have hcard : (antiBranchFinset ambientRank32).card = 4 := card_anti2 ground_rank32_branching.1 (by
    rw [Fin.prod_univ_two]
    norm_num [ambientRank32])
  refine ⟨hcard, matchesGgp_of_interlaces hint, ?_⟩
  rw [ggpInterlacingSign_eq hint]
  norm_num
/-- Ground polynomial verification at `(p, q) = (3, 2)`. -/
theorem ground_rank32_normalHwv : normalHwv32 ∈ tangentInvSubalgebra ℚ 3 2 ∧
    fockNormSq normalHwv32 = 6 ∧ normalHwv32.totalDegree = 3 := by
  have heq : normalHwv32 = normalPolyHom ℚ 3 2 (MvPolynomial.X (0 : Fin 3) ^ 3) := by
    rw [normalHwv32, normalPolyHom, map_pow, MvPolynomial.rename_X]
    rfl
  have hfd := x_pow_fock_and_deg ((0 : Fin 3), (2 : Fin 3)) 3
  exact ⟨heq ▸ normalPoly_mem_tangentInv ℚ 3 2 _, hfd.1.trans (by norm_num [Nat.factorial]), hfd.2⟩
private theorem single_holoMultiWeight {p q : ℕ} (i₀ : Fin p) (j₀ : Fin (q + 1)) (d : ℕ)
    (i : Fin p) : holoMultiWeight (Finsupp.single (i₀, j₀) d) i = if i = i₀ then d else 0 := by
  unfold holoMultiWeight
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · exact Finsupp.single_eq_same
    · exact fun j _ hj => Finsupp.single_eq_of_ne' (fun h => hj (Prod.mk.inj h).2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ =>
      Finsupp.single_eq_of_ne' (fun h => hi (Prod.mk.inj h).1.symm)
/-- Sharpness theorem (i): multiplicity-one fails on `MvPolynomial` without tangent annihilation. -/
theorem sharpness_poly_mult_gt_one (K : Type*) [Field K] [CharZero K] {p q d : ℕ}
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hd : 2 ≤ d) :
    ∃ s₁ s₂ : (Fin p × Fin (q + 1)) →₀ ℕ, s₁ ≠ s₂ ∧ holoMultiWeight s₁ = holoMultiWeight s₂ ∧
      MvPolynomial.monomial s₁ (1 : K) ∈ tangentInvSubalgebra K p q ∧
      MvPolynomial.monomial s₂ (1 : K) ∉ tangentInvSubalgebra K p q := by
  set i₀ : Fin p := ⟨0, by omega⟩
  set k₀ : Fin q := ⟨0, hq⟩
  set s₁ : (Fin p × Fin (q + 1)) →₀ ℕ := Finsupp.single (i₀, Fin.last q) d
  set s₂ : (Fin p × Fin (q + 1)) →₀ ℕ := Finsupp.single (i₀, k₀.castSucc) d
  have hd_ne : d ≠ 0 := by omega
  refine ⟨s₁, s₂, fun heq => ?_, funext fun i => ?_, ?_, fun hmem => ?_⟩
  · have hv := congr_arg (fun f => f (i₀, Fin.last q)) heq
    have hne : (i₀, k₀.castSucc) ≠ (i₀, Fin.last q) := fun h =>
      Fin.castSucc_ne_last k₀ (Prod.mk.inj h).2
    simp only [s₁, s₂, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne] at hv
    exact hd_ne hv
  · rw [single_holoMultiWeight, single_holoMultiWeight]
  · have hm : MvPolynomial.monomial s₁ (1 : K) = normalPolyHom K p q (MvPolynomial.X i₀ ^ d) := by
      unfold normalPolyHom
      rw [map_pow, MvPolynomial.rename_X, MvPolynomial.X_pow_eq_monomial]
    exact hm ▸ normalPoly_mem_tangentInv K p q _
  · have hs_ne : s₂ (i₀, k₀.castSucc) ≠ 0 := by
      simp only [s₂, Finsupp.single_eq_same, ne_eq, hd_ne, not_false_eq_true]
    have hc0 := coeff_eq_zero_of_pderiv_zero K (hmem i₀ k₀) hs_ne
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc0
    exact one_ne_zero hc0
/-- Concrete ground witness for sharpness theorem (i) at `(p, q) = (2, 2)`. -/
theorem sharpness_rank22_tangent :
    tangentVec22 = tangentPolyHom ℚ 2 2 (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) ^ 2) ∧
    tangentVec22 ≠ normalHwv22 ∧ tangentVec22 ∉ tangentInvSubalgebra ℚ 2 2 := by
  have htan : tangentVec22 =
      tangentPolyHom ℚ 2 2 (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) ^ 2) := by
    unfold tangentVec22 tangentPolyHom
    rw [map_pow, MvPolynomial.rename_X]
    rfl
  have hnot : tangentVec22 ∉ tangentInvSubalgebra ℚ 2 2 := fun hmem => by
    unfold tangentVec22 at hmem
    rw [MvPolynomial.X_pow_eq_monomial] at hmem
    have hs_ne : (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 2) ((0 : Fin 2), (0 : Fin 3)) ≠ 0 := by
      rw [Finsupp.single_eq_same]
      decide
    have hc0 := coeff_eq_zero_of_pderiv_zero ℚ (hmem 0 0) hs_ne
    change (MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 2) (1 : ℚ)).coeff
      (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 2) = 0 at hc0
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc0
    exact one_ne_zero hc0
  exact ⟨htan, fun heq => hnot (heq ▸ ground_rank22_normalHwv.1), hnot⟩
/-- Sharpness theorem (ii-a): `branchingMultiplicity = 0` outside `(μ'_{k+1}, μ'_k)`. -/
theorem sharpness_mult_zero_anti {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} {k : Fin q}
    (hout : mu.antiSub k ≤ lam.antiParam k.succ ∨ lam.antiParam k.castSucc ≤ mu.antiSub k) :
    branchingMultiplicity lam mu = 0 := by
  rw [branchingMult_eq_zero_iff]
  intro hint
  have hk := hint.2.2.2 k
  rcases hout with hle | hge
  · linarith
  · linarith
/-- Sharpness theorem (ii-b): `branchingMultiplicity = 0` when `ν_k` crosses above `λ_i`. -/
theorem sharpness_mult_zero_wall {p q : ℕ} {lam : AmbientParameter p q}
    {mu : SubgroupParameter p q} {i : Fin p} {k : Fin q}
    (hwall : lam.holoParam i ≤ mu.antiSub k) : branchingMultiplicity lam mu = 0 := by
  rw [branchingMult_eq_zero_iff]
  intro hint
  linarith [(hint.2.2.2 k).2, hint.1.2.2.2 i k.castSucc]
end GroundRealizationsAndSharpness
end RepresentationTheory.RealReductive.HolomorphicChamberBranch
end
