module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.LagrangeCurve
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Veronese Quadrics, Roots of Unity, and Involution Witnesses

Constructs the `(r + 1) × (r + 1)` involution permutation matrix `involutionMat`, the three
Veronese-vanishing quadrics `q1Val`, `q2Val`, `q3Val`, the distinct `(r + 1)`-st roots of unity
`exists_roots_X_pow_sub_one`, and the anti-diagonal witness `witness_pair_no_common_zero` used to
prove nonvanishing of the universal spine-tooth and tooth-disjointness Sylvester resultants.

## Main declarations

* `AlgebraicGeometry.exists_roots_X_pow_sub_one`: `r + 1` distinct nonzero roots of
  `X^(r + 1) - 1` over an algebraically closed field of characteristic zero.
* `AlgebraicGeometry.involutionPerm`, `AlgebraicGeometry.involutionMat`,
  `AlgebraicGeometry.involutionMat_map`, `AlgebraicGeometry.involutionMat_mul_self`,
  `AlgebraicGeometry.involutionMat_det_ne_zero`,
  `AlgebraicGeometry.involutionMat_mulVec_veronese_root`,
  `AlgebraicGeometry.involutionMat_mulVec_veronese_inf`: involution tooth matrix `Π` and its
  action on Veronese vectors.
* `AlgebraicGeometry.q1Val`, `AlgebraicGeometry.q2Val`, `AlgebraicGeometry.q3Val`,
  `AlgebraicGeometry.q1Val_q2Val_q3Val_offVeronese_witness`: the three Veronese-vanishing quadrics
  `v₀ v₂ - v₁²`, `v₀ vᵣ - v₁ v_{r-1}`, and `v₁ v₃ - v₂²`, with definitional, ring-homomorphism,
  scaling, Veronese-vanishing, off-Veronese non-degeneracy, and involution evaluation lemmas.
* `AlgebraicGeometry.antiDiag_mulVec_veronese`, `AlgebraicGeometry.witness_pair_no_common_zero`:
  anti-diagonal symmetric-power witness showing `q₁` and `q₃` have no common projective zero on
  `Π * symPowMat r !![0, 1; 2, 0] * Π`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section RootsAndInvolution

/-- Over an algebraically closed field of characteristic zero, `X^(r+1) - 1` has `r + 1` distinct
nonzero roots whose monic linear product equals `X^(r+1) - 1`. -/
theorem exists_roots_X_pow_sub_one {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (r : ℕ) :
    ∃ ζ : Fin (r + 1) → k,
      Function.Injective ζ ∧
      (∀ m, ζ m ≠ 0) ∧
      (∀ m, ζ m ^ (r + 1) = 1) ∧
      (∏ m : Fin (r + 1), (Polynomial.X - Polynomial.C (ζ m))) =
        Polynomial.X ^ (r + 1) - 1 := by
  let p : k[X] := Polynomial.X ^ (r + 1) - 1
  have hp_monic : p.Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero r)
  have hp_deg : p.natDegree = r + 1 := by
    simpa [p] using Polynomial.natDegree_X_pow_sub_C (n := r + 1) (a := (1 : k))
  have hp_sep : p.Separable := by
    simpa [p] using Polynomial.separable_X_pow_sub_C (1 : k)
      (by exact_mod_cast Nat.succ_ne_zero r) one_ne_zero
  have hp_nodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
  have hp_card : p.roots.card = r + 1 := by
    rw [← hp_deg]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  let L : List k := p.roots.toList
  have hL_len : L.length = r + 1 := by
    simpa [L] using hp_card
  have hL_nodup : L.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]; exact hp_nodup
  let ζ : Fin (r + 1) → k := fun m ↦ L.get (m.cast hL_len.symm)
  have hζ_inj : Function.Injective ζ := by
    intro a b hab
    have hidx := List.Nodup.get_inj_iff hL_nodup |>.mp hab
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hζ_root : ∀ m, ζ m ^ (r + 1) = 1 := by
    intro m
    have hmem : ζ m ∈ p.roots := by
      have : ζ m ∈ L := List.get_mem _ _
      simpa [L] using this
    have hev : p.eval (ζ m) = 0 := Polynomial.isRoot_of_mem_roots hmem
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    exact sub_eq_zero.mp hev
  have hζ_ne0 : ∀ m, ζ m ≠ 0 := by
    intro m h0
    have h1 := hζ_root m
    rw [h0, zero_pow (Nat.succ_ne_zero r)] at h1
    exact zero_ne_one h1
  have hprod : (∏ m : Fin (r + 1), (Polynomial.X - Polynomial.C (ζ m))) = p := by
    have h1 : (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = p :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic (by rw [hp_card, hp_deg])
    rw [← h1]
    have hcoe : (L : Multiset k) = p.roots := Multiset.coe_toList p.roots
    rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
    have hL_ofFn : L = List.ofFn ζ := by
      refine List.ext_getElem (by simp [hL_len]) fun n h1 h2 ↦ ?_
      rw [List.getElem_ofFn]; rfl
    rw [hL_ofFn, List.map_ofFn, List.prod_ofFn]
    rfl
  exact ⟨ζ, hζ_inj, hζ_ne0, hζ_root, hprod⟩

/-- Involution permutation on `Fin (r + 1)`: fixes `0` and sends `j ≥ 1` to `r + 1 - j`. -/
def involutionPerm (r : ℕ) (j : Fin (r + 1)) : Fin (r + 1) :=
  if h : j.val = 0 then ⟨0, Nat.succ_pos r⟩ else ⟨r + 1 - j.val, by omega⟩

private theorem involutionPerm_involutive (r : ℕ) (j : Fin (r + 1)) :
    involutionPerm r (involutionPerm r j) = j := by
  ext
  by_cases hj : j.val = 0
  · simp [involutionPerm, hj]
  · have hlt := j.isLt
    have hne : r + 1 - j.val ≠ 0 := by omega
    simp [involutionPerm, hj, hne]
    omega

/-- The `(r + 1) × (r + 1)` involution permutation matrix `Π` defining the witness tooth
`y(u, v) = (u^r, v^r, u v^{r-1}, ..., u^{r-1} v)`. -/
def involutionMat (R : Type*) [CommSemiring R] (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i j ↦ if j = involutionPerm r i then 1 else 0

/-- Ring-homomorphism compatibility of `involutionMat`. -/
theorem involutionMat_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (r : ℕ) :
    (involutionMat R r).map φ = involutionMat S r := by
  ext i j
  simp only [Matrix.map_apply, involutionMat, Matrix.of_apply]
  split_ifs <;> simp

private theorem involutionMat_mulVec {R : Type*} [CommSemiring R] (r : ℕ) (v : Fin (r + 1) → R)
    (i : Fin (r + 1)) :
    (involutionMat R r).mulVec v i = v (involutionPerm r i) := by
  simp only [Matrix.mulVec, dotProduct, involutionMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (involutionPerm r i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `involutionMat R r` is an involution (`Π * Π = 1`). -/
@[simp]
theorem involutionMat_mul_self {R : Type*} [CommSemiring R] (r : ℕ) :
    involutionMat R r * involutionMat R r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, involutionMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (involutionPerm r i)]
  · by_cases hij : i = j
    · subst hij
      simp [involutionPerm_involutive]
    · have hne : j ≠ involutionPerm r (involutionPerm r i) := by
        rw [involutionPerm_involutive]
        exact Ne.symm hij
      simp [hij, hne]
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `involutionMat k r` is invertible over any field `k`. -/
theorem involutionMat_det_ne_zero {k : Type*} [Field k] (r : ℕ) :
    (involutionMat k r).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (involutionMat_mul_self (R := k) r)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Action of `involutionMat k r` on `veroneseHom r ζ 1` when `ζ^(r + 1) = 1`. -/
theorem involutionMat_mulVec_veronese_root {k : Type*} [Field k] (r : ℕ)
    {ζ : k} (hζ : ζ ^ (r + 1) = 1) :
    (involutionMat k r).mulVec (veroneseHom r ζ 1) = ζ ^ r • veroneseHom r 1 ζ := by
  ext j
  rw [involutionMat_mulVec, Pi.smul_apply, smul_eq_mul, veroneseHom_apply, veroneseHom_apply]
  simp only [one_pow, mul_one, one_mul]
  by_cases hj : j.val = 0
  · simp [involutionPerm, hj]
  · have hlt := j.isLt
    have hidx : (involutionPerm r j).val = r + 1 - j.val := by simp [involutionPerm, hj]
    rw [hidx, show r - (r + 1 - j.val) = j.val - 1 by omega]
    calc
      ζ ^ (j.val - 1) = 1 * ζ ^ (j.val - 1) := (one_mul _).symm
      _ = ζ ^ (r + 1) * ζ ^ (j.val - 1) := by rw [hζ]
      _ = ζ ^ (r + j.val) := by rw [← pow_add, show r + 1 + (j.val - 1) = r + j.val by omega]
      _ = ζ ^ r * ζ ^ j.val := pow_add ζ r j.val

/-- `involutionMat k r` fixes the point at infinity `veroneseHom r 1 0`. -/
theorem involutionMat_mulVec_veronese_inf {k : Type*} [Field k] (r : ℕ) :
    (involutionMat k r).mulVec (veroneseHom r 1 0) = veroneseHom r 1 0 := by
  ext j
  rw [involutionMat_mulVec, veroneseHom_apply, veroneseHom_apply]
  by_cases hj : j.val = 0
  · simp [involutionPerm, hj]
  · have hlt := j.isLt
    have hne : (involutionPerm r j).val ≠ 0 := by simp [involutionPerm, hj]; omega
    rw [zero_pow hne, zero_pow hj, mul_zero, mul_zero]

/-- Quadric `q₁(v) = v₀ v₂ - v₁²` vanishing on the Veronese curve (`r ≥ 3`). -/
def q1Val {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) : R :=
  v ⟨0, by omega⟩ * v ⟨2, by omega⟩ - v ⟨1, by omega⟩ ^ 2

/-- Quadric `q₂(v) = v₀ vᵣ - v₁ v_{r-1}` vanishing on the Veronese curve (`r ≥ 3`). -/
def q2Val {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) : R :=
  v ⟨0, by omega⟩ * v ⟨r, by omega⟩ - v ⟨1, by omega⟩ * v ⟨r - 1, by omega⟩

/-- Quadric `q₃(v) = v₁ v₃ - v₂²` vanishing on the Veronese curve (`r ≥ 3`). -/
def q3Val {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) : R :=
  v ⟨1, by omega⟩ * v ⟨3, by omega⟩ - v ⟨2, by omega⟩ ^ 2

/-- Definitional equation for `q1Val`. -/
theorem q1Val_def {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    q1Val hr v = v ⟨0, by omega⟩ * v ⟨2, by omega⟩ - v ⟨1, by omega⟩ ^ 2 :=
  rfl

/-- Definitional equation for `q2Val`. -/
theorem q2Val_def {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    q2Val hr v =
      v ⟨0, by omega⟩ * v ⟨r, by omega⟩ - v ⟨1, by omega⟩ * v ⟨r - 1, by omega⟩ :=
  rfl

/-- Definitional equation for `q3Val`. -/
theorem q3Val_def {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    q3Val hr v = v ⟨1, by omega⟩ * v ⟨3, by omega⟩ - v ⟨2, by omega⟩ ^ 2 :=
  rfl

/-- Ring-homomorphism compatibility of `q1Val`. -/
theorem q1Val_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    φ (q1Val hr v) = q1Val hr (fun d ↦ φ (v d)) := by
  simp [q1Val]

/-- Ring-homomorphism compatibility of `q2Val`. -/
theorem q2Val_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    φ (q2Val hr v) = q2Val hr (fun d ↦ φ (v d)) := by
  simp [q2Val]

/-- Ring-homomorphism compatibility of `q3Val`. -/
theorem q3Val_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (hr : 3 ≤ r) (v : Fin (r + 1) → R) :
    φ (q3Val hr v) = q3Val hr (fun d ↦ φ (v d)) := by
  simp [q3Val]

/-- Quadratic homogeneity of `q1Val`. -/
theorem q1Val_smul {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r)
    (c : R) (v : Fin (r + 1) → R) :
    q1Val hr (c • v) = c ^ 2 * q1Val hr v := by
  simp only [q1Val, Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic homogeneity of `q2Val`. -/
theorem q2Val_smul {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r)
    (c : R) (v : Fin (r + 1) → R) :
    q2Val hr (c • v) = c ^ 2 * q2Val hr v := by
  simp only [q2Val, Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic homogeneity of `q3Val`. -/
theorem q3Val_smul {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r)
    (c : R) (v : Fin (r + 1) → R) :
    q3Val hr (c • v) = c ^ 2 * q3Val hr v := by
  simp only [q3Val, Pi.smul_apply, smul_eq_mul]; ring

/-- The quadric `q1Val` vanishes identically on the Veronese curve `veroneseHom r u v`. -/
@[simp]
theorem q1Val_veronese {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (u v : R) :
    q1Val hr (veroneseHom r u v) = 0 := by
  simp only [q1Val, veroneseHom_apply, Nat.sub_zero, pow_zero, mul_one, pow_one]
  have h1 : u ^ r * (u ^ (r - 2) * v ^ 2) = u ^ (2 * r - 2) * v ^ 2 := by
    rw [← mul_assoc, ← pow_add, show r + (r - 2) = 2 * r - 2 by omega]
  have h2 : (u ^ (r - 1) * v) ^ 2 = u ^ (2 * r - 2) * v ^ 2 := by
    rw [mul_pow, ← pow_mul, show (r - 1) * 2 = 2 * r - 2 by omega]
  rw [h1, h2, sub_self]

/-- The quadric `q2Val` vanishes identically on the Veronese curve `veroneseHom r u v`. -/
@[simp]
theorem q2Val_veronese {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (u v : R) :
    q2Val hr (veroneseHom r u v) = 0 := by
  simp only [q2Val, veroneseHom_apply, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, one_mul,
    pow_one]
  have h1 : u ^ (r - 1) * v * (u ^ (r - (r - 1)) * v ^ (r - 1)) = u ^ r * v ^ r := by
    have he1 : r - (r - 1) = 1 := by omega
    rw [he1, pow_one]
    calc
      u ^ (r - 1) * v * (u * v ^ (r - 1)) = (u ^ (r - 1) * u) * (v * v ^ (r - 1)) := by ring
      _ = u ^ r * v ^ r := by
        rw [← pow_succ, ← pow_succ', show r - 1 + 1 = r by omega]
  rw [h1, sub_self]

/-- The quadric `q3Val` vanishes identically on the Veronese curve `veroneseHom r u v`. -/
@[simp]
theorem q3Val_veronese {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r) (u v : R) :
    q3Val hr (veroneseHom r u v) = 0 := by
  simp only [q3Val, veroneseHom_apply, pow_one]
  have h1 : u ^ (r - 1) * v * (u ^ (r - 3) * v ^ 3) = u ^ (2 * r - 4) * v ^ 4 := by
    calc
      u ^ (r - 1) * v * (u ^ (r - 3) * v ^ 3) =
          (u ^ (r - 1) * u ^ (r - 3)) * (v * v ^ 3) := by ring
      _ = u ^ (2 * r - 4) * v ^ 4 := by
        rw [← pow_add, show (r - 1) + (r - 3) = 2 * r - 4 by omega]; ring
  have h2 : (u ^ (r - 2) * v ^ 2) ^ 2 = u ^ (2 * r - 4) * v ^ 4 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show (r - 2) * 2 = 2 * r - 4 by omega]
  rw [h1, h2, sub_self]

/-- Off-Veronese non-degeneracy witness for all `r ≥ 3` over `ℤ`: none of `q1Val`, `q2Val`,
`q3Val` is identically zero (`q₁(e₁) = -1`, `q₂(e₀ + eᵣ) = 1`, `q₃(e₂) = -1`). -/
theorem q1Val_q2Val_q3Val_offVeronese_witness {r : ℕ} (hr : 3 ≤ r) :
    q1Val (R := ℤ) hr (Pi.single (⟨1, by omega⟩ : Fin (r + 1)) 1) = -1 ∧
    q2Val (R := ℤ) hr (Pi.single (⟨0, by omega⟩ : Fin (r + 1)) 1 +
      Pi.single (⟨r, by omega⟩ : Fin (r + 1)) 1) = 1 ∧
    q3Val (R := ℤ) hr (Pi.single (⟨2, by omega⟩ : Fin (r + 1)) 1) = -1 := by
  have hr0 : r ≠ 0 := by omega
  have h1r : 1 ≠ r := by omega
  have hr1_0 : r - 1 ≠ 0 := by omega
  have hr1_r : r - 1 ≠ r := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [q1Val]
  · simp [q2Val, Fin.ext_iff, hr0, h1r, hr1_0, hr1_r]
  · simp [q3Val]

/-- Evaluation of `q1Val` along the involution witness tooth `Π · veroneseHom r T 1`. -/
theorem q1Val_involution {k : Type*} [Field k] {r : ℕ} (hr : 3 ≤ r) (T : k[X]) :
    q1Val hr ((involutionMat k[X] r).mulVec (veroneseHom r T 1)) = T ^ (r + 1) - 1 := by
  simp only [q1Val, involutionMat_mulVec, involutionPerm, veroneseHom_apply, one_pow, mul_one]
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h2 : (2 : ℕ) ≠ 0 := by decide
  simp only [↓reduceDIte, h1, h2, Nat.sub_zero, show r - (r + 1 - 2) = 1 by omega,
    show r - (r + 1 - 1) = 0 by omega, pow_zero, pow_one, one_pow]
  rw [← pow_succ]

/-- Evaluation of `q2Val` along the involution witness tooth `Π · veroneseHom r T 1`. -/
theorem q2Val_involution {k : Type*} [Field k] {r : ℕ} (hr : 3 ≤ r) (T : k[X]) :
    q2Val hr ((involutionMat k[X] r).mulVec (veroneseHom r T 1)) =
      T ^ (r - 2) * (T ^ (r + 1) - 1) := by
  simp only [q2Val, involutionMat_mulVec, involutionPerm, veroneseHom_apply, one_pow, mul_one]
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have hr0 : r ≠ 0 := by omega
  have hr1 : r - 1 ≠ 0 := by omega
  simp only [↓reduceDIte, h1, hr0, hr1, Nat.sub_zero,
    show r - (r + 1 - r) = r - 1 by omega,
    show r - (r + 1 - 1) = 0 by omega,
    show r - (r + 1 - (r - 1)) = r - 2 by omega, pow_zero, one_mul]
  rw [mul_sub, mul_one, ← pow_add, ← pow_add,
    show r + (r - 1) = (r - 2) + (r + 1) by omega]

/-- Explicit action of the anti-diagonal matrix `symPowMat r !![0, 1; c, 0]` on `veroneseHom`. -/
theorem antiDiag_mulVec_veronese {k : Type*} [Field k] (r : ℕ) (c u v : k) :
    (symPowMat r !![(0 : k), 1; c, 0]).mulVec (veroneseHom r u v) =
      veroneseHom r v (c * u) := by
  have h := symPowMat_mulVec_veroneseHom r !![(0 : k), 1; c, 0] u v
  simpa using h

/-- Entrywise formula for `(symPowMat r !![0, 1; c, 0]).mulVec w` on any vector `w`
(since `symPowMat r !![0, 1; c, 0]` maps `e_{r - d}` to `c^d • e_d`). -/
private theorem antiDiag_mulVec_apply {k : Type*} [Field k] [CharZero k] (r : ℕ) (c : k)
    (w : Fin (r + 1) → k) (d : Fin (r + 1)) :
    (symPowMat r !![(0 : k), 1; c, 0]).mulVec w d = c ^ d.val * w ⟨r - d.val, by omega⟩ := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k := symPowMat r !![0, 1; c, 0]
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun i j ↦ if j.val = r - i.val then c ^ i.val else 0
  have hMN : M = N := by
    let s : Fin (r + 1) → k := fun m ↦ (m.val : k)
    have hV : (Matrix.of fun i m ↦ veroneseHom r 1 (s m) i).det ≠ 0 := by
      have hT : (Matrix.of fun i m ↦ veroneseHom r 1 (s m) i) =
          (Matrix.vandermonde s).transpose := by
        ext i m; simp [Matrix.vandermonde, veroneseHom_apply]
      rw [hT, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    -- Both `M` and `N` agree on all columns of the invertible Vandermonde matrix `V`.
    let V : Matrix (Fin (r + 1)) (Fin (r + 1)) k := Matrix.of fun i m ↦ veroneseHom r 1 (s m) i
    have heq : M * V = N * V := by
      ext i m
      change M.mulVec (V.col m) i = N.mulVec (V.col m) i
      have hcol : V.col m = veroneseHom r 1 (s m) := by ext j; rfl
      rw [hcol]
      have hL : M.mulVec (veroneseHom r 1 (s m)) i = c ^ i.val * (s m) ^ (r - i.val) := by
        rw [antiDiag_mulVec_veronese, veroneseHom_apply, mul_one]; ring
      have hR : N.mulVec (veroneseHom r 1 (s m)) i = c ^ i.val * (s m) ^ (r - i.val) := by
        simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply]
        rw [Finset.sum_eq_single (⟨r - i.val, by omega⟩ : Fin (r + 1))]
        · simp [veroneseHom_apply]
        · intro j _ hj
          have hne : j.val ≠ r - i.val := fun h ↦ hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
    have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV)
    calc
      M = M * (V * V⁻¹) := by rw [hVinv, Matrix.mul_one]
      _ = (M * V) * V⁻¹ := (Matrix.mul_assoc M V V⁻¹).symm
      _ = (N * V) * V⁻¹ := by rw [heq]
      _ = N * (V * V⁻¹) := Matrix.mul_assoc N V V⁻¹
      _ = N := by rw [hVinv, Matrix.mul_one]
  change M.mulVec w d = _
  rw [hMN]
  simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨r - d.val, by omega⟩ : Fin (r + 1))]
  · simp
  · intro j _ hj
    have hne : j.val ≠ r - d.val := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On `H = Π * symPowMat r !![0, 1; 2, 0] * Π`, the two quadrics `q₁` and `q₃` have no common
projective zero `(u, v) ≠ (0, 0)`. -/
theorem witness_pair_no_common_zero {k : Type*} [Field k] [CharZero k]
    {r : ℕ} (hr : 3 ≤ r) (u v : k) (huv : u ≠ 0 ∨ v ≠ 0) :
    let H := involutionMat k r * symPowMat r !![(0 : k), 1; 2, 0] * involutionMat k r
    let z := H.mulVec (veroneseHom r u v)
    q1Val hr z ≠ 0 ∨ q3Val hr z ≠ 0 := by
  intro H z
  have hz : ∀ d : Fin (r + 1),
      z d = (2 : k) ^ (involutionPerm r d).val *
        veroneseHom r u v (involutionPerm r ⟨r - (involutionPerm r d).val, by omega⟩) := by
    intro d
    simp only [z, H, ← Matrix.mulVec_mulVec]
    rw [involutionMat_mulVec, antiDiag_mulVec_apply, involutionMat_mulVec]
  have hz0 : z ⟨0, by omega⟩ = u ^ (r - 1) * v := by
    rw [hz ⟨0, by omega⟩]
    have hσ0 : (involutionPerm r ⟨0, by omega⟩).val = 0 := by simp [involutionPerm]
    have hidx : (⟨r - (involutionPerm r ⟨0, by omega⟩).val, by omega⟩ : Fin (r + 1)) =
        ⟨r, by omega⟩ := Fin.ext (show r - _ = r by rw [hσ0]; omega)
    have hσr : involutionPerm r ⟨r, by omega⟩ = ⟨1, by omega⟩ := by
      ext; simp [involutionPerm, show r ≠ 0 by omega]
    rw [hidx, hσ0, hσr, veroneseHom_apply]; simp
  have hz1 : z ⟨1, by omega⟩ = (2 : k) ^ r * u ^ r := by
    rw [hz ⟨1, by omega⟩]
    have hσ1 : (involutionPerm r ⟨1, by omega⟩).val = r := by simp [involutionPerm]
    have hidx : (⟨r - (involutionPerm r ⟨1, by omega⟩).val, by omega⟩ : Fin (r + 1)) =
        ⟨0, by omega⟩ := Fin.ext (show r - _ = 0 by rw [hσ1]; omega)
    have hσ0 : involutionPerm r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [involutionPerm]
    rw [hidx, hσ1, hσ0, veroneseHom_apply]; simp
  have hz2 : z ⟨2, by omega⟩ = (2 : k) ^ (r - 1) * v ^ r := by
    rw [hz ⟨2, by omega⟩]
    have hσ2 : (involutionPerm r ⟨2, by omega⟩).val = r - 1 := by simp [involutionPerm]
    have hidx : (⟨r - (involutionPerm r ⟨2, by omega⟩).val, by omega⟩ : Fin (r + 1)) =
        ⟨1, by omega⟩ := Fin.ext (show r - _ = 1 by rw [hσ2]; omega)
    have hσ1 : involutionPerm r ⟨1, by omega⟩ = ⟨r, by omega⟩ := by
      ext; simp [involutionPerm]
    rw [hidx, hσ2, hσ1, veroneseHom_apply]; simp
  have hz3 : z ⟨3, by omega⟩ = (2 : k) ^ (r - 2) * (u * v ^ (r - 1)) := by
    rw [hz ⟨3, by omega⟩]
    have hσ3 : (involutionPerm r ⟨3, by omega⟩).val = r - 2 := by simp [involutionPerm]
    have hidx : (⟨r - (involutionPerm r ⟨3, by omega⟩).val, by omega⟩ : Fin (r + 1)) =
        ⟨2, by omega⟩ := Fin.ext (show r - _ = 2 by rw [hσ3]; omega)
    have hσ2 : involutionPerm r ⟨2, by omega⟩ = ⟨r - 1, by omega⟩ := by
      ext; simp [involutionPerm]
    rw [hidx, hσ3, hσ2, veroneseHom_apply]
    simp only [show r - (r - 1) = 1 by omega, pow_one]
  have hq1 : q1Val hr z =
      (2 : k) ^ (r - 1) * u ^ (r - 1) * (v ^ (r + 1) - (2 : k) ^ (r + 1) * u ^ (r + 1)) := by
    rw [q1Val, hz0, hz1, hz2]
    have hpow2 : ((2 : k) ^ r) ^ 2 = (2 : k) ^ (r - 1) * (2 : k) ^ (r + 1) := by
      rw [← pow_mul, ← pow_add, show r * 2 = (r - 1) + (r + 1) by omega]
    have hpowu : (u ^ r) ^ 2 = u ^ (r - 1) * u ^ (r + 1) := by
      rw [← pow_mul, ← pow_add, show r * 2 = (r - 1) + (r + 1) by omega]
    have hpowv : v * v ^ r = v ^ (r + 1) := by rw [← pow_succ']
    calc
      u ^ (r - 1) * v * ((2 : k) ^ (r - 1) * v ^ r) - ((2 : k) ^ r * u ^ r) ^ 2
          = (2 : k) ^ (r - 1) * u ^ (r - 1) * (v * v ^ r) - ((2 : k) ^ r) ^ 2 * (u ^ r) ^ 2 := by
            ring
      _ = (2 : k) ^ (r - 1) * u ^ (r - 1) * v ^ (r + 1) -
            ((2 : k) ^ (r - 1) * (2 : k) ^ (r + 1)) * (u ^ (r - 1) * u ^ (r + 1)) := by
          rw [hpowv, hpow2, hpowu]
      _ = _ := by ring
  have hq3 : q3Val hr z = (2 : k) ^ (2 * r - 2) * v ^ (r - 1) * (u ^ (r + 1) - v ^ (r + 1)) := by
    rw [q3Val, hz1, hz2, hz3]
    have hpow2a : (2 : k) ^ r * (2 : k) ^ (r - 2) = (2 : k) ^ (2 * r - 2) := by
      rw [← pow_add, show r + (r - 2) = 2 * r - 2 by omega]
    have hpow2b : ((2 : k) ^ (r - 1)) ^ 2 = (2 : k) ^ (2 * r - 2) := by
      rw [← pow_mul, show (r - 1) * 2 = 2 * r - 2 by omega]
    have hpowv : (v ^ r) ^ 2 = v ^ (r - 1) * v ^ (r + 1) := by
      rw [← pow_mul, ← pow_add, show r * 2 = (r - 1) + (r + 1) by omega]
    have hpowu : u ^ r * u = u ^ (r + 1) := by rw [← pow_succ]
    calc
      (2 : k) ^ r * u ^ r * ((2 : k) ^ (r - 2) * (u * v ^ (r - 1))) -
          ((2 : k) ^ (r - 1) * v ^ r) ^ 2
          = ((2 : k) ^ r * (2 : k) ^ (r - 2)) * (u ^ r * u) * v ^ (r - 1) -
            ((2 : k) ^ (r - 1)) ^ 2 * (v ^ r) ^ 2 := by ring
      _ = (2 : k) ^ (2 * r - 2) * u ^ (r + 1) * v ^ (r - 1) -
            (2 : k) ^ (2 * r - 2) * (v ^ (r - 1) * v ^ (r + 1)) := by
          rw [hpow2a, hpowu, hpow2b, hpowv]
      _ = _ := by ring
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h3⟩
  rw [hq1] at h1
  rw [hq3] at h3
  have h2ne : (2 : k) ≠ 0 := by norm_num
  have h2pow_ne : (2 : k) ^ (r + 1) ≠ 1 := by
    intro h
    have hnat : (2 : ℕ) ^ (r + 1) = 1 := by exact_mod_cast h
    have hge : 2 ≤ 2 ^ (r + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero r)
    omega
  by_cases hu : u = 0
  · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
    rw [hu, zero_pow (Nat.succ_ne_zero r), zero_sub] at h3
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2ne) (pow_ne_zero _ hv))
      (neg_ne_zero.mpr (pow_ne_zero _ hv)) h3
  · by_cases hv : v = 0
    · rw [hv, zero_pow (Nat.succ_ne_zero r), zero_sub] at h1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2ne) (pow_ne_zero _ hu))
        (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2ne) (pow_ne_zero _ hu))) h1
    · have h1' : v ^ (r + 1) = (2 : k) ^ (r + 1) * u ^ (r + 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (pow_ne_zero _ h2ne) (pow_ne_zero _ hu)))
      have h3' : u ^ (r + 1) = v ^ (r + 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left
          (mul_ne_zero (pow_ne_zero _ h2ne) (pow_ne_zero _ hv)))
      have hdiff : ((2 : k) ^ (r + 1) - 1) * u ^ (r + 1) = 0 := by
        linear_combination -h1' - h3'
      exact mul_ne_zero (sub_ne_zero.mpr h2pow_ne) (pow_ne_zero _ hu) hdiff

end RootsAndInvolution

end AlgebraicGeometry
