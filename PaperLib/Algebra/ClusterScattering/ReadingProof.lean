module

public import PaperLib.Algebra.ClusterScattering.SevenCompanion
public import PaperLib.Algebra.ClusterScattering.SpeciesBricks

/-!
# Proof of the Reading–Speyer Acyclic Real-Root and Admissible Companion Theorem

This module completes the pure-proof under standard Lean axioms of the Reading–Speyer theorem for
acyclic
skew-symmetrizable cluster exchange matrices by connecting the support-tilting brick calculus of
`SpeciesBricks` to tropical `Y`-seed mutations, Kac–Moody real roots, and Seven's admissible
quasi-Cartan companion theory (`SevenCompanion`):

1. **Euler, Cartan, and skew-symmetric bilinear forms**: decomposes `eulerOp B₀ d` into its
   symmetrization `cartanBilinForm (cartanCounterpart B₀) d` and antisymmetrization
   `skewForm B₀ d`, deriving Cartan norms and sign-compatibility for the signed brick vectors
   `SupportTilt.signedBrick`.
2. **Skew-form preservation along mutation**: proves unconditionally that
   `skewForm B₀ d (c_w i) (c_w j) = d i * matrixAtWord B₀ w i j` for every mutation word `w`.
3. **Support-tilting / tropical `c`-matrix matching**: proves that the initial support-tilting
   tuple `SupportTilt.init` has signed brick matrix `1` and that support-tilting mutation
   `SupportTilt.mutate` updates `signedBrick` by `cMatrixMutation`, establishing
   `HasRealRootYSeedPattern B₀ d` for every acyclic `B₀` on `Fin n`.
4. **Index-type transport and final assembly**: transfers `HasRealRootYSeedPattern` from
   `Fin (Fintype.card I)` to any finite index type `I` via `Fintype.equivFin I` and applies
   `HasRealRootYSeedPattern.isAdmissibleQuasiCartanCompanion` to establish
   `readingSpeyer_acyclicRealRoot_proof`.

## Main declarations

- `TauCeti.skewForm`, `TauCeti.skewForm_def`, `TauCeti.skewForm_add_left`,
  `TauCeti.skewForm_add_right`, `TauCeti.skewForm_neg_left`, `TauCeti.skewForm_neg_right`,
  `TauCeti.skewForm_smul_left`, `TauCeti.skewForm_smul_right`, `TauCeti.skewForm_swap`,
  `TauCeti.skewForm_self`: skew-symmetric bilinear form $\omega_{B_0, d}$ and its bilinearity and
  alternating properties.
- `TauCeti.eulerOp_add_swap_eq_cartanBilinForm`, `TauCeti.eulerOp_sub_swap_eq_skewForm`,
  `TauCeti.eulerOp_smul_left`, `TauCeti.eulerOp_smul_right`: symmetric and antisymmetric
  decomposition of `SpeciesRep.eulerOp` into `cartanBilinForm` and `skewForm`.
- `TauCeti.cVectorSign_signedBrick`, `TauCeti.cartanBilinForm_signedBrick_self`,
  `TauCeti.cartanBilinForm_signedBrick_of_ne`: tropical signs, squared Cartan norms, and
  sign-compatibility identities for signed bricks.
- `TauCeti.cMatrix_skewForm_eq_matrixAtWord`: unconditional preservation of `skewForm` along
  tropical `Y`-seed mutations.
- `TauCeti.signedBrick_init`, `TauCeti.signedBrick_mutate_eq_cMatrixMutation`,
  `TauCeti.hasRealRootYSeedPattern_fin`, `TauCeti.readingSpeyer_acyclicRealRoot_proof`:
  support-tilting / `cMatrixMutation` matching, acyclic real-root pattern on `Fin n`, and
  complete proof under standard Lean axioms of the Reading–Speyer theorem on arbitrary finite
  index types.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace TauCeti

/-! ### 1. Euler, Cartan, and Skew-Symmetric Bilinear Forms -/

section BilinearForms

variable {n : ℕ}

/-- The skew-symmetric bilinear form $\omega_{B_0, d}(u, v) = \sum_{p, q} u_p (d_p (B_0)_{p,q}) v_q$
associated to a `d`-skew-symmetrizable integer matrix `B₀`. -/
def skewForm (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (u v : Fin n → ℤ) : ℤ :=
  ∑ p : Fin n, ∑ q : Fin n, u p * (d p * B₀ p q) * v q

/-- Definitional unfolding of `skewForm B₀ d u v`. -/
theorem skewForm_def (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (u v : Fin n → ℤ) :
    skewForm B₀ d u v = ∑ p : Fin n, ∑ q : Fin n, u p * (d p * B₀ p q) * v q := rfl

/-- `skewForm B₀ d` is additive in its first vector argument. -/
theorem skewForm_add_left (B₀ : Matrix (Fin n) (Fin n) ℤ) (d u₁ u₂ v : Fin n → ℤ) :
    skewForm B₀ d (u₁ + u₂) v = skewForm B₀ d u₁ v + skewForm B₀ d u₂ v := by
  simp only [skewForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `skewForm B₀ d` is additive in its second vector argument. -/
theorem skewForm_add_right (B₀ : Matrix (Fin n) (Fin n) ℤ) (d u v₁ v₂ : Fin n → ℤ) :
    skewForm B₀ d u (v₁ + v₂) = skewForm B₀ d u v₁ + skewForm B₀ d u v₂ := by
  simp only [skewForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negating the first vector argument negates `skewForm B₀ d`. -/
theorem skewForm_neg_left (B₀ : Matrix (Fin n) (Fin n) ℤ) (d u v : Fin n → ℤ) :
    skewForm B₀ d (-u) v = -skewForm B₀ d u v := by
  simp [skewForm, ← Finset.sum_neg_distrib]

/-- Negating the second vector argument negates `skewForm B₀ d`. -/
theorem skewForm_neg_right (B₀ : Matrix (Fin n) (Fin n) ℤ) (d u v : Fin n → ℤ) :
    skewForm B₀ d u (-v) = -skewForm B₀ d u v := by
  simp [skewForm, ← Finset.sum_neg_distrib]

/-- `skewForm B₀ d` is homogeneous under integer scalar multiplication in its first argument. -/
theorem skewForm_smul_left (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (c : ℤ)
    (u v : Fin n → ℤ) :
    skewForm B₀ d (c • u) v = c * skewForm B₀ d u v := by
  simp only [skewForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- `skewForm B₀ d` is homogeneous under integer scalar multiplication in its second argument. -/
theorem skewForm_smul_right (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (c : ℤ)
    (u v : Fin n → ℤ) :
    skewForm B₀ d u (c • v) = c * skewForm B₀ d u v := by
  simp only [skewForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- When `B₀` is `d`-skew-symmetrizable, `skewForm B₀ d` is skew-symmetric. -/
theorem skewForm_swap {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u v : Fin n → ℤ) :
    skewForm B₀ d v u = -skewForm B₀ d u v := by
  rw [skewForm_def, skewForm_def, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsk := hB₀.mul_apply q p
  linear_combination v q * u p * hsk

/-- When `B₀` is `d`-skew-symmetrizable, `skewForm B₀ d` vanishes on the diagonal. -/
theorem skewForm_self {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u : Fin n → ℤ) :
    skewForm B₀ d u u = 0 := by
  have h := skewForm_swap hB₀ u u
  omega

private theorem mul_posPart_swap {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (p q : Fin n) :
    d q * (B₀ q p)⁺ = d p * (B₀ p q)⁻ := by
  have hsk := hB₀.mul_apply q p
  have hdp := (hB₀.pos p).le
  have hdq := (hB₀.pos q).le
  rw [posPart_def, negPart_def, mul_max_of_nonneg _ _ hdq, mul_max_of_nonneg _ _ hdp,
    mul_zero, mul_zero, hsk]
  ring_nf

private theorem posPart_add_negPart (x : ℤ) : x⁺ + x⁻ = |x| := by
  rw [posPart_def, negPart_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

private theorem posPart_sub_negPart (x : ℤ) : x⁺ - x⁻ = x := by
  rw [posPart_def, negPart_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Symmetrizing the opposite Euler form `SpeciesRep.eulerOp B₀ d` recovers
`cartanBilinForm (cartanCounterpart B₀) d`. -/
theorem eulerOp_add_swap_eq_cartanBilinForm {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u v : Fin n → ℤ) :
    SpeciesRep.eulerOp B₀ d u v + SpeciesRep.eulerOp B₀ d v u =
      cartanBilinForm (cartanCounterpart B₀) d u v := by
  rw [SpeciesRep.eulerOp_def, SpeciesRep.eulerOp_def, cartanBilinForm_def]
  have hswap : ∑ p : Fin n, ∑ q : Fin n, d q * (B₀ q p)⁺ * v p * u q =
      ∑ p : Fin n, ∑ q : Fin n, d p * (B₀ p q)⁺ * u p * v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hswap]
  have hdiag : (∑ p : Fin n, d p * u p * v p) + ∑ p : Fin n, d p * v p * u p =
      ∑ p : Fin n, ∑ q : Fin n, if p = q then 2 * d p * u p * v q else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ p]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hsum :
      (∑ p : Fin n, d p * u p * v p) -
          (∑ p : Fin n, ∑ q : Fin n, d q * (B₀ q p)⁺ * u p * v q) +
        ((∑ p : Fin n, d p * v p * u p) -
          ∑ p : Fin n, ∑ q : Fin n, d p * (B₀ p q)⁺ * u p * v q) =
      ∑ p : Fin n, ∑ q : Fin n,
        ((if p = q then 2 * d p * u p * v q else 0) -
          (d q * (B₀ q p)⁺ * u p * v q + d p * (B₀ p q)⁺ * u p * v q)) := by
    have h1 : ∑ p : Fin n, ∑ q : Fin n,
        ((if p = q then 2 * d p * u p * v q else 0) -
          (d q * (B₀ q p)⁺ * u p * v q + d p * (B₀ p q)⁺ * u p * v q)) =
        (∑ p : Fin n, ∑ q : Fin n, if p = q then 2 * d p * u p * v q else 0) -
          ((∑ p : Fin n, ∑ q : Fin n, d q * (B₀ q p)⁺ * u p * v q) +
            ∑ p : Fin n, ∑ q : Fin n, d p * (B₀ p q)⁺ * u p * v q) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, ← hdiag]; ring
  rw [hsum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_posPart_swap hB₀ p q]
  by_cases hpq : p = q
  · subst hpq
    have hdiag0 : B₀ p p = 0 := by
      have h1 := hB₀.mul_apply p p
      have h2 := hB₀.pos p
      nlinarith
    rw [cartanCounterpart_apply_self, hdiag0]
    simp only [↓reduceIte, posPart_def, negPart_def, neg_zero, max_self, mul_zero, zero_mul,
      add_zero, sub_zero]
    ring
  · rw [cartanCounterpart_apply_of_ne B₀ hpq]
    simp only [hpq, ↓reduceIte, zero_sub]
    have habs := posPart_add_negPart (B₀ p q)
    linear_combination -d p * u p * v q * habs

/-- Antisymmetrizing the opposite Euler form `SpeciesRep.eulerOp B₀ d` recovers
`skewForm B₀ d`. -/
theorem eulerOp_sub_swap_eq_skewForm {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u v : Fin n → ℤ) :
    SpeciesRep.eulerOp B₀ d u v - SpeciesRep.eulerOp B₀ d v u = skewForm B₀ d u v := by
  rw [SpeciesRep.eulerOp_def, SpeciesRep.eulerOp_def, skewForm_def]
  have hdiag : ∑ p : Fin n, d p * v p * u p = ∑ p : Fin n, d p * u p * v p :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  have hswap : ∑ p : Fin n, ∑ q : Fin n, d q * (B₀ q p)⁺ * v p * u q =
      ∑ p : Fin n, ∑ q : Fin n, d p * (B₀ p q)⁺ * u p * v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hdiag, hswap]
  have hdiff :
      (∑ p : Fin n, d p * u p * v p) -
          (∑ p : Fin n, ∑ q : Fin n, d q * (B₀ q p)⁺ * u p * v q) -
        ((∑ p : Fin n, d p * u p * v p) -
          ∑ p : Fin n, ∑ q : Fin n, d p * (B₀ p q)⁺ * u p * v q) =
      ∑ p : Fin n, ∑ q : Fin n,
        (d p * (B₀ p q)⁺ * u p * v q - d q * (B₀ q p)⁺ * u p * v q) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_posPart_swap hB₀ p q]
  have hsub := posPart_sub_negPart (B₀ p q)
  linear_combination d p * u p * v q * hsub

/-- `SpeciesRep.eulerOp B₀ d` is homogeneous under integer scalar multiplication in its first
argument. -/
theorem eulerOp_smul_left (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (c : ℤ)
    (u v : Fin n → ℤ) :
    SpeciesRep.eulerOp B₀ d (c • u) v = c * SpeciesRep.eulerOp B₀ d u v := by
  simp only [SpeciesRep.eulerOp_def, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ by ring
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- `SpeciesRep.eulerOp B₀ d` is homogeneous under integer scalar multiplication in its second
argument. -/
theorem eulerOp_smul_right (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (c : ℤ)
    (u v : Fin n → ℤ) :
    SpeciesRep.eulerOp B₀ d u (c • v) = c * SpeciesRep.eulerOp B₀ d u v := by
  simp only [SpeciesRep.eulerOp_def, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ by ring
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end BilinearForms

/-! ### 2. Cartan Norms, Tropical Signs, and Sign-Compatibility of Signed Bricks -/

section SignedBrickForms

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

/-- The tropical `c`-vector sign of `T.signedBrick hB₀ hacyc i` equals `T.sign hB₀ hacyc i`. -/
theorem cVectorSign_signedBrick (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SpeciesRep.SupportTilt hB₀) (i : Fin n) :
    cVectorSign (T.signedBrick hB₀ hacyc i) = T.sign hB₀ hacyc i := by
  have hnn := T.brick_dimVec_nonneg hB₀ hacyc i
  have hne := T.brick_dimVec_ne_zero hB₀ hacyc i
  rcases Function.ne_iff.mp hne with ⟨p, hp⟩
  have hp_pos : 0 < (T.brick hB₀ hacyc i).dimVec p := lt_of_le_of_ne (hnn p) (Ne.symm hp)
  rcases T.sign_eq_one_or_neg_one hB₀ hacyc i with h1 | hm1
  · rw [h1, cVectorSign_eq_one_iff]
    refine ⟨p, ?_⟩
    simp only [SpeciesRep.SupportTilt.signedBrick_def, h1, Pi.smul_apply, smul_eq_mul, one_mul]
    exact hp_pos
  · rw [hm1, cVectorSign_eq_neg_one_iff]
    intro q
    simp only [SpeciesRep.SupportTilt.signedBrick_def, hm1, Pi.smul_apply, smul_eq_mul, neg_mul,
      one_mul, Left.neg_nonpos_iff]
    exact hnn q

/-- Every signed brick vector `T.signedBrick hB₀ hacyc i` has squared Cartan norm `2 * d i`. -/
theorem cartanBilinForm_signedBrick_self (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SpeciesRep.SupportTilt hB₀) (i : Fin n) :
    cartanBilinForm (cartanCounterpart B₀) d
        (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc i) = 2 * d i := by
  rw [← eulerOp_add_swap_eq_cartanBilinForm hB₀]
  simp only [SpeciesRep.SupportTilt.signedBrick_def, eulerOp_smul_left, eulerOp_smul_right,
    T.eulerOp_brick_self hB₀ hacyc i]
  rcases T.sign_eq_one_or_neg_one hB₀ hacyc i with h | h <;> rw [h] <;> ring

/-- Fundamental sign-compatibility of signed brick dimension vectors for any support-tilting
tuple `T`:
- if `sign T i = sign T j`, `(c_i, c_j)_A = -|ω(c_i, c_j)|`;
- if `sign T i ≠ sign T j`, `(c_i, c_j)_A = -sign T i * ω(c_i, c_j)`. -/
theorem cartanBilinForm_signedBrick_of_ne (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SpeciesRep.SupportTilt hB₀) {i j : Fin n}
    (hij : i ≠ j) :
    cartanBilinForm (cartanCounterpart B₀) d
        (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) =
      if T.sign hB₀ hacyc i = T.sign hB₀ hacyc j then
        -|skewForm B₀ d (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j)|
      else
        -T.sign hB₀ hacyc i *
          skewForm B₀ d (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) := by
  have hsum := eulerOp_add_swap_eq_cartanBilinForm hB₀
    (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j)
  have hdiff := eulerOp_sub_swap_eq_skewForm hB₀
    (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j)
  have hsame : ∀ x y : ℤ, x ≤ 0 → y ≤ 0 → (x = 0 ∨ y = 0) → x + y = -|x - y| := by
    intro x y hx hy h0
    rcases h0 with rfl | rfl
    · rw [zero_add, zero_sub, abs_neg, abs_of_nonpos hy, neg_neg]
    · rw [add_zero, sub_zero, abs_of_nonpos hx, neg_neg]
  by_cases hGi : T.isGreen hB₀ hacyc i <;> by_cases hGj : T.isGreen hB₀ hacyc j
  · have hsi := T.sign_of_isGreen hB₀ hacyc hGi
    have hsj := T.sign_of_isGreen hB₀ hacyc hGj
    have h1 := T.brick_green_green hB₀ hacyc hij hGi hGj
    have h2 := T.brick_green_green hB₀ hacyc hij.symm hGj hGi
    have hx :
        SpeciesRep.eulerOp B₀ d
          (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) ≤ 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
        eulerOp_smul_right, one_mul,
        SpeciesRep.eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton h1.1]
      omega
    have hy :
        SpeciesRep.eulerOp B₀ d
          (T.signedBrick hB₀ hacyc j) (T.signedBrick hB₀ hacyc i) ≤ 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
        eulerOp_smul_right, one_mul,
        SpeciesRep.eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton h2.1]
      omega
    have h0 :
        SpeciesRep.eulerOp B₀ d
            (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) = 0 ∨
          SpeciesRep.eulerOp B₀ d
            (T.signedBrick hB₀ hacyc j) (T.signedBrick hB₀ hacyc i) = 0 := by
      rcases h1.2 with hE | hE
      · left
        simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
          eulerOp_smul_right, one_mul, SpeciesRep.eulerOp_zero_of_subsingleton h1.1 hE]
      · right
        simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
          eulerOp_smul_right, one_mul, SpeciesRep.eulerOp_zero_of_subsingleton h2.1 hE]
    rw [hsi, hsj]
    simp only [↓reduceIte]
    rw [← hsum, ← hdiff]
    exact hsame _ _ hx hy h0
  · have hsi := T.sign_of_isGreen hB₀ hacyc hGi
    have hsj := T.sign_of_not_isGreen hB₀ hacyc hGj
    have hB3 := T.brick_hom_ext1_zero_of_green_red hB₀ hacyc hij hGi hGj
    have hE0 : SpeciesRep.eulerOp B₀ d
        (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) = 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, eulerOp_smul_left, eulerOp_smul_right,
        SpeciesRep.eulerOp_zero_of_subsingleton hB3.1 hB3.2, mul_zero]
    rw [hsi, hsj]
    have hne : (1 : ℤ) ≠ -1 := by decide
    simp only [hne, ↓reduceIte]
    linarith
  · have hsi := T.sign_of_not_isGreen hB₀ hacyc hGi
    have hsj := T.sign_of_isGreen hB₀ hacyc hGj
    have hB3 := T.brick_hom_ext1_zero_of_green_red hB₀ hacyc hij.symm hGj hGi
    have hE0 : SpeciesRep.eulerOp B₀ d
        (T.signedBrick hB₀ hacyc j) (T.signedBrick hB₀ hacyc i) = 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, eulerOp_smul_left, eulerOp_smul_right,
        SpeciesRep.eulerOp_zero_of_subsingleton hB3.1 hB3.2, mul_zero]
    rw [hsi, hsj]
    have hne : (-1 : ℤ) ≠ 1 := by decide
    simp only [hne, ↓reduceIte]
    linarith
  · have hsi := T.sign_of_not_isGreen hB₀ hacyc hGi
    have hsj := T.sign_of_not_isGreen hB₀ hacyc hGj
    have h1 := T.brick_red_red hB₀ hacyc hij hGi hGj
    have h2 := T.brick_red_red hB₀ hacyc hij.symm hGj hGi
    have hx :
        SpeciesRep.eulerOp B₀ d
          (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) ≤ 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
        eulerOp_smul_right, neg_mul, one_mul, neg_neg,
        SpeciesRep.eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton h1.1]
      omega
    have hy :
        SpeciesRep.eulerOp B₀ d
          (T.signedBrick hB₀ hacyc j) (T.signedBrick hB₀ hacyc i) ≤ 0 := by
      simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
        eulerOp_smul_right, neg_mul, one_mul, neg_neg,
        SpeciesRep.eulerOp_eq_neg_finrank_ext1_of_hom_subsingleton h2.1]
      omega
    have h0 :
        SpeciesRep.eulerOp B₀ d
            (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) = 0 ∨
          SpeciesRep.eulerOp B₀ d
            (T.signedBrick hB₀ hacyc j) (T.signedBrick hB₀ hacyc i) = 0 := by
      rcases h1.2 with hE | hE
      · left
        simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
          eulerOp_smul_right, SpeciesRep.eulerOp_zero_of_subsingleton h1.1 hE, mul_zero]
      · right
        simp only [SpeciesRep.SupportTilt.signedBrick_def, hsi, hsj, eulerOp_smul_left,
          eulerOp_smul_right, SpeciesRep.eulerOp_zero_of_subsingleton h2.1 hE, mul_zero]
    rw [hsi, hsj]
    simp only [↓reduceIte]
    rw [← hsum, ← hdiff]
    exact hsame _ _ hx hy h0

end SignedBrickForms

/-! ### 3. Unconditional Skew-Form Preservation Along Tropical `Y`-Seed Mutations -/

section SkewFormMutation

variable {n : ℕ}

private theorem posPart_mutation_identity (x y ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (-ε * x)⁺ * y + x * (ε * y)⁺ = x⁺ * y⁺ - x⁻ * y⁻ := by
  have hx := posPart_sub_negPart x
  have hy := posPart_sub_negPart y
  rcases hε with rfl | rfl
  · have h1 : (-1 * x)⁺ = x⁻ := by simp [posPart_def, negPart_def]
    have h2 : (1 * y)⁺ = y⁺ := by simp
    rw [h1, h2]
    linear_combination -x⁻ * hy - hx * y⁺
  · have h1 : (-(-1 : ℤ) * x)⁺ = x⁺ := by simp
    have h2 : (-1 * y)⁺ = y⁻ := by simp [posPart_def, negPart_def]
    rw [h1, h2]
    linear_combination -x⁺ * hy - hx * y⁻

/-- Unconditional preservation of the skew-symmetric form `skewForm B₀ d` along tropical `Y`-seed
mutations: `ω(c_w i, c_w j) = d i * matrixAtWord B₀ w i j` for every word `w`. -/
theorem cMatrix_skewForm_eq_matrixAtWord {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List (Fin n)) (i j : Fin n) :
    skewForm B₀ d ((ySeedAtWord B₀ w).cMatrix i) ((ySeedAtWord B₀ w).cMatrix j) =
      d i * matrixAtWord B₀ w i j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    rw [ySeedAtWord_nil, initialYSeed_cMatrix, matrixAtWord_nil, skewForm_def]
    rw [Finset.sum_eq_single i (fun p _ hp ↦ by simp [Matrix.one_apply, hp.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single j (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  | append_singleton u k ih =>
    let C := (ySeedAtWord B₀ u).cMatrix
    let B := matrixAtWord B₀ u
    let ε := cVectorSign (C k)
    have hBu : B.IsSkewSymmetrizer d := hB₀.matrixAtWord u
    have hstep_C : (ySeedAtWord B₀ (u ++ [k])).cMatrix = cMatrixMutation C B k := by
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]
    have hstep_B : matrixAtWord B₀ (u ++ [k]) = squareMatrixMutation B k := by
      rw [matrixAtWord_append, matrixAtWord_singleton]
    rw [hstep_C, hstep_B]
    have hrow : ∀ r : Fin n, r ≠ k →
        cMatrixMutation C B k r = C r + (ε * B k r)⁺ • C k := by
      intro r hr
      ext p
      simp only [cMatrixMutation_apply_of_ne hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ε]
    by_cases hik : i = k
    · subst i
      rw [cMatrixMutation_apply_same, squareMatrixMutation_apply_row]
      by_cases hjk : j = k
      · subst j
        have hdiag0 : B k k = 0 := by
          have h1 := hBu.mul_apply k k
          have h2 := hBu.pos k
          nlinarith
        rw [cMatrixMutation_apply_same, skewForm_self hB₀, hdiag0, neg_zero, mul_zero]
      · rw [hrow j hjk, skewForm_add_right, skewForm_smul_right, skewForm_neg_left,
          skewForm_neg_left, skewForm_self hB₀, neg_zero, mul_zero, add_zero, ih k j, mul_neg]
    · by_cases hjk : j = k
      · subst hjk
        rw [hrow i hik, cMatrixMutation_apply_same, squareMatrixMutation_apply_col,
          skewForm_add_left, skewForm_smul_left, skewForm_neg_right, skewForm_neg_right,
          skewForm_self hB₀, neg_zero, mul_zero, add_zero, ih i j, mul_neg]
      · rw [hrow i hik, hrow j hjk, squareMatrixMutation_apply_of_ne hik hjk,
          skewForm_add_left, skewForm_add_right, skewForm_add_right, skewForm_smul_left,
          skewForm_smul_left, skewForm_smul_right, skewForm_smul_right, skewForm_self hB₀,
          mul_zero, mul_zero, add_zero, ih i j, ih i k, ih k j]
        have hskew_ki : d k * (ε * B k i) = d i * (-ε * B i k) := by
          linear_combination ε * hBu.mul_apply k i
        have hpos_ki : (ε * B k i)⁺ * d k = d i * (-ε * B i k)⁺ := by
          rw [mul_comm _ (d k), posPart_def, posPart_def,
            mul_max_of_nonneg _ _ (hB₀.pos k).le, mul_max_of_nonneg _ _ (hB₀.pos i).le,
            mul_zero, mul_zero, hskew_ki]
        have hid := posPart_mutation_identity (B i k) (B k j) ε (cVectorSign_eq_one_or_neg_one _)
        linear_combination B k j * hpos_ki + d i * hid

end SkewFormMutation

/-! ### 4. Support-Tilting Matching and Acyclic Real-Root Theorem on `Fin n` -/

section FinProof

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

/-- At the initial support-tilting tuple `SupportTilt.init`, the signed bricks are the standard
basis vectors `1 : Matrix (Fin n) (Fin n) ℤ`. -/
theorem signedBrick_init (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (i p : Fin n) :
    (SpeciesRep.SupportTilt.init hB₀ hacyc).signedBrick hB₀ hacyc i p =
      (1 : Matrix (Fin n) (Fin n) ℤ) i p := by
  have hdual := (SpeciesRep.SupportTilt.init hB₀ hacyc).gVec_mul_d_mul_signedBrick hB₀ hacyc p i
  rw [SpeciesRep.SupportTilt.init_gVec hB₀ hacyc p] at hdual
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [Pi.single_eq_of_ne hq])
    (fun h ↦ absurd (Finset.mem_univ p) h)] at hdual
  simp only [Pi.single_eq_same, one_mul] at hdual
  by_cases hpi : p = i
  · subst hpi
    simp only [↓reduceIte, Matrix.one_apply_eq] at hdual ⊢
    exact mul_left_cancel₀ (hB₀.pos p).ne' (by linarith)
  · simp only [hpi, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hpi)] at hdual ⊢
    exact (mul_eq_zero.mp hdual).resolve_left (hB₀.pos p).ne'

/-- Support-tilting mutation updates the signed brick matrix by `cMatrixMutation`. -/
theorem signedBrick_mutate_eq_cMatrixMutation (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SpeciesRep.SupportTilt hB₀)
    {B_w : Matrix (Fin n) (Fin n) ℤ}
    (hskew : ∀ i j : Fin n,
      skewForm B₀ d (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) = d i * B_w i j)
    (k : Fin n) :
    ∀ i p : Fin n,
      (T.mutate hB₀ hacyc k).signedBrick hB₀ hacyc i p =
        cMatrixMutation (Matrix.of fun r q ↦ T.signedBrick hB₀ hacyc r q) B_w k i p := by
  let T' := T.mutate hB₀ hacyc k
  let c : Fin n → Fin n → ℤ := fun r ↦ T.signedBrick hB₀ hacyc r
  let c' : Fin n → Fin n → ℤ := fun r ↦ T'.signedBrick hB₀ hacyc r
  have hsign_k_flip : T'.sign hB₀ hacyc k = -T.sign hB₀ hacyc k := by
    by_cases hG : T.isGreen hB₀ hacyc k
    · have hG' : ¬ T'.isGreen hB₀ hacyc k := by
        rw [T.mutate_isGreen_self hB₀ hacyc k]; exact not_not.mpr hG
      rw [T.sign_of_isGreen hB₀ hacyc hG, T'.sign_of_not_isGreen hB₀ hacyc hG']
    · have hG' : T'.isGreen hB₀ hacyc k := (T.mutate_isGreen_self hB₀ hacyc k).mpr hG
      rw [T.sign_of_not_isGreen hB₀ hacyc hG, T'.sign_of_isGreen hB₀ hacyc hG', neg_neg]
  have hck' : c' k = -c k := by
    have hdim : (T'.brick hB₀ hacyc k).dimVec = (T.brick hB₀ hacyc k).dimVec :=
      SpeciesRep.SupportTilt.brick_dimVec_eq_of_agree_ne hB₀ hacyc
        (fun j hjk ↦ T.mutate_item_ne hB₀ hacyc hjk)
    ext p
    simp only [c', c, SpeciesRep.SupportTilt.signedBrick_def, hsign_k_flip, hdim, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, neg_mul]
  have hGD_inj : ∀ v : Fin n → ℤ,
      (∀ j : Fin n, ∑ p : Fin n, T.gVec j p * d p * v p = 0) → ∀ p : Fin n, v p = 0 := by
    intro v hv
    let GD : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun j p ↦ (T.gVec j p : ℚ) * (d p : ℚ)
    let CDinv : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun p r ↦ (c r p : ℚ) * ((d r : ℚ))⁻¹
    have hmul : GD * CDinv = 1 := by
      ext j r
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum_q :
          ∑ p : Fin n, ((T.gVec j p : ℚ) * (d p : ℚ)) * ((c r p : ℚ) * (d r : ℚ)⁻¹) =
            ((∑ p : Fin n, T.gVec j p * d p * c r p : ℤ) : ℚ) * (d r : ℚ)⁻¹ := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        push_cast
        ring
      change ∑ p : Fin n,
          ((T.gVec j p : ℚ) * (d p : ℚ)) * ((c r p : ℚ) * (d r : ℚ)⁻¹) = _
      rw [hsum_q, T.gVec_mul_d_mul_signedBrick hB₀ hacyc j r]
      have hdr : (d r : ℚ) ≠ 0 := by exact_mod_cast (hB₀.pos r).ne'
      by_cases hjr : j = r
      · subst hjr; simp [hdr]
      · simp [hjr]
    have hdet : IsUnit GD.det := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      have h1 : GD.det * CDinv.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hmul' : CDinv * GD = 1 := by
      rw [← Matrix.inv_eq_right_inv hmul]
      exact Matrix.nonsing_inv_mul GD hdet
    let vq : Fin n → ℚ := fun p ↦ (v p : ℚ)
    have hGDv : GD *ᵥ vq = 0 := by
      ext j
      change ∑ p : Fin n, ((T.gVec j p : ℚ) * (d p : ℚ)) * (v p : ℚ) = 0
      have hq : ∑ p : Fin n, ((T.gVec j p : ℚ) * (d p : ℚ)) * (v p : ℚ) =
          ((∑ p : Fin n, T.gVec j p * d p * v p : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        push_cast; ring
      rw [hq, hv j, Int.cast_zero]
    have hvq : vq = 0 := by
      calc vq = (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ vq := by simp
        _ = (CDinv * GD) *ᵥ vq := by rw [hmul']
        _ = CDinv *ᵥ (GD *ᵥ vq) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hGDv, Matrix.mulVec_zero]
    intro p
    have hp : (v p : ℚ) = 0 := congr_fun hvq p
    exact_mod_cast hp
  rcases T.mutate_gVec_self hB₀ hacyc k with ⟨m, hmk, hg_self⟩
  intro i
  by_cases hik : i = k
  · subst hik
    intro p
    rw [cMatrixMutation_apply_same]
    exact congr_fun hck' p
  · let b : ℤ := (m i : ℤ) * d i
    have hb_nonneg : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (hB₀.pos i).le
    have hrel_vec : d k • c' i = d k • c i + b • c k := by
      have hv0 : ∀ p : Fin n, (d k • c' i - d k • c i - b • c k) p = 0 := by
        apply hGD_inj
        intro j
        have hlin : ∑ p : Fin n, T.gVec j p * d p * (d k • c' i - d k • c i - b • c k) p =
            d k * (∑ p : Fin n, T.gVec j p * d p * c' i p) -
              d k * (∑ p : Fin n, T.gVec j p * d p * c i p) -
              b * (∑ p : Fin n, T.gVec j p * d p * c k p) := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hlin, T.gVec_mul_d_mul_signedBrick hB₀ hacyc j i,
          T.gVec_mul_d_mul_signedBrick hB₀ hacyc j k]
        by_cases hjk : j = k
        · subst hjk
          have hTg_k : T.gVec j = -T'.gVec j + ∑ r : Fin n, (m r : ℤ) • T.gVec r := by
            ext p
            have hp := congr_fun hg_self p
            simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul] at hp ⊢
            linarith
          have hpair : ∑ p : Fin n, T.gVec j p * d p * c' i p = b := by
            have h1 : ∑ p : Fin n, T.gVec j p * d p * c' i p =
                -(∑ p : Fin n, T'.gVec j p * d p * c' i p) +
                  ∑ r : Fin n, (m r : ℤ) * ∑ p : Fin n, T.gVec r p * d p * c' i p := by
              rw [hTg_k]
              simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
              congr 1
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
            rw [h1, T'.gVec_mul_d_mul_signedBrick hB₀ hacyc j i]
            have hji : j ≠ i := Ne.symm hik
            simp only [hji, ↓reduceIte, neg_zero, zero_add]
            rw [Finset.sum_eq_single i]
            · rw [← T.mutate_gVec_ne hB₀ hacyc hik,
                T'.gVec_mul_d_mul_signedBrick hB₀ hacyc i i]
              simp [b]
            · intro r _ hri
              by_cases hrk : r = j
              · subst hrk; simp [hmk]
              · rw [← T.mutate_gVec_ne hB₀ hacyc hrk,
                  T'.gVec_mul_d_mul_signedBrick hB₀ hacyc r i]
                simp [hri]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hji : j ≠ i := Ne.symm hik
          rw [hpair]
          simp only [hji, ↓reduceIte, mul_zero, sub_zero]
          ring
        · have hpair : ∑ p : Fin n, T.gVec j p * d p * c' i p = if j = i then d j else 0 := by
            rw [← T.mutate_gVec_ne hB₀ hacyc hjk]
            exact T'.gVec_mul_d_mul_signedBrick hB₀ hacyc j i
          rw [hpair]
          simp only [hjk, ↓reduceIte, mul_zero, sub_self]
      ext p
      have hp := hv0 p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      linarith
    -- Quadratic relation from Cartan norms gives `b = 0 ∨ b = -cartan(c k, c i)`.
    let a : ℤ := cartanBilinForm (cartanCounterpart B₀) d (c k) (c i)
    let a' : ℤ := cartanBilinForm (cartanCounterpart B₀) d (c' k) (c' i)
    let s : ℤ := skewForm B₀ d (c k) (c i)
    let s' : ℤ := skewForm B₀ d (c' k) (c' i)
    have hquad : b = 0 ∨ b = -a := by
      have hL : cartanBilinForm (cartanCounterpart B₀) d (d k • c' i) (d k • c' i) =
          d k * d k * (2 * d i) := by
        rw [cartanBilinForm_smul_left, cartanBilinForm_smul_right,
          cartanBilinForm_signedBrick_self hB₀ hacyc T' i]
        ring
      have hR : cartanBilinForm (cartanCounterpart B₀) d
            (d k • c i + b • c k) (d k • c i + b • c k) =
          d k * d k * (2 * d i) + 2 * d k * b * a + b * b * (2 * d k) := by
        rw [cartanBilinForm_add_left, cartanBilinForm_add_right, cartanBilinForm_add_right,
          cartanBilinForm_smul_left, cartanBilinForm_smul_left, cartanBilinForm_smul_left,
          cartanBilinForm_smul_left, cartanBilinForm_smul_right, cartanBilinForm_smul_right,
          cartanBilinForm_smul_right, cartanBilinForm_smul_right,
          cartanBilinForm_signedBrick_self hB₀ hacyc T i,
          cartanBilinForm_signedBrick_self hB₀ hacyc T k,
          cartanBilinForm_comm hB₀.symmetrizes_cartanCounterpart (c i) (c k)]
        change d k * (d k * (2 * d i)) + d k * (b * a) + (b * (d k * a) + b * (b * (2 * d k))) = _
        ring
      rw [hrel_vec] at hL
      have hfac : 2 * d k * (b * (a + b)) = 0 := by linarith
      have hdk2 : 2 * d k ≠ 0 := by have := hB₀.pos k; omega
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdk2) with hb0 | hab0
      · exact Or.inl hb0
      · exact Or.inr (by linarith)
    have ha'_eq : a' = -(a + 2 * b) := by
      have hmul : d k * a' = d k * -(a + 2 * b) := by
        calc d k * a' = cartanBilinForm (cartanCounterpart B₀) d (c' k) (d k • c' i) := by
              rw [cartanBilinForm_smul_right]
          _ = cartanBilinForm (cartanCounterpart B₀) d (-c k) (d k • c i + b • c k) := by
              rw [hck', hrel_vec]
          _ = -(d k * a + b * (2 * d k)) := by
              rw [cartanBilinForm_neg_left, cartanBilinForm_add_right, cartanBilinForm_smul_right,
                cartanBilinForm_smul_right, cartanBilinForm_signedBrick_self hB₀ hacyc T k]
          _ = d k * -(a + 2 * b) := by ring
      exact mul_left_cancel₀ (hB₀.pos k).ne' hmul
    have hs'_eq : s' = -s := by
      have hmul : d k * s' = d k * (-s) := by
        calc d k * s' = skewForm B₀ d (c' k) (d k • c' i) := by rw [skewForm_smul_right]
          _ = skewForm B₀ d (-c k) (d k • c i + b • c k) := by rw [hck', hrel_vec]
          _ = -(d k * s + b * 0) := by
              rw [skewForm_neg_left, skewForm_add_right, skewForm_smul_right, skewForm_smul_right,
                skewForm_self hB₀]
          _ = d k * (-s) := by ring
      exact mul_left_cancel₀ (hB₀.pos k).ne' hmul
    -- Sign-compatibility on `T` and `T'` uniquely determines `b = d k * (sign T k * B_w k i)⁺`.
    have hsc_T := cartanBilinForm_signedBrick_of_ne hB₀ hacyc T (Ne.symm hik)
    have hsc_T' := cartanBilinForm_signedBrick_of_ne hB₀ hacyc T' (Ne.symm hik)
    change a = if T.sign hB₀ hacyc k = T.sign hB₀ hacyc i then -|s|
      else -T.sign hB₀ hacyc k * s at hsc_T
    change a' = if T'.sign hB₀ hacyc k = T'.sign hB₀ hacyc i then -|s'|
      else -T'.sign hB₀ hacyc k * s' at hsc_T'
    rw [hsign_k_flip, hs'_eq, abs_neg, neg_neg, mul_neg, ← neg_mul] at hsc_T'
    have hs_eq : s = d k * B_w k i := hskew k i
    have hb_eq : b = d k * (T.sign hB₀ hacyc k * B_w k i)⁺ := by
      have hsign_k_pm := T.sign_eq_one_or_neg_one hB₀ hacyc k
      have hsign_i_pm := T.sign_eq_one_or_neg_one hB₀ hacyc i
      have hdk_pos := hB₀.pos k
      by_cases hb0 : b = 0
      · have hci_eq : c' i = c i := by
          ext p
          have hp := congr_fun hrel_vec p
          simp only [hb0, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul] at hp
          exact mul_left_cancel₀ hdk_pos.ne' hp
        have hsi_eq : T'.sign hB₀ hacyc i = T.sign hB₀ hacyc i := by
          rw [← cVectorSign_signedBrick hB₀ hacyc T' i,
            ← cVectorSign_signedBrick hB₀ hacyc T i]
          exact congr_arg cVectorSign hci_eq
        have ha'_neg : a' = -a := by rw [ha'_eq, hb0]; ring
        have hle_s : T.sign hB₀ hacyc k * s ≤ 0 := by
          rw [hsi_eq] at hsc_T'
          rcases hsign_k_pm with hk1 | hk1 <;> rcases hsign_i_pm with hi1 | hi1 <;>
            simp only [hk1, hi1, neg_neg, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide,
              show (-1 : ℤ) ≠ 1 by decide] at hsc_T hsc_T' ⊢
          · have := abs_nonneg s; linarith
          · have := abs_nonneg s; linarith
          · have := abs_nonneg s; linarith
          · have := abs_nonneg s; linarith
        have hle_B : T.sign hB₀ hacyc k * B_w k i ≤ 0 := by
          have h1 : d k * (T.sign hB₀ hacyc k * B_w k i) ≤ 0 := by
            rw [← mul_left_comm, ← hs_eq]; exact hle_s
          exact nonpos_of_mul_nonpos_right h1 hdk_pos
        rw [hb0, posPart_eq_zero.mpr hle_B, mul_zero]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
        have hba : b = -a := hquad.resolve_left hb0
        have ha_neg : a < 0 := by linarith
        have ha'_neg : a' < 0 := by rw [ha'_eq, hba]; linarith
        have habs_a : a = -|s| := by
          have habs : |a| = |s| := by
            rw [hsc_T]
            split_ifs
            · rw [abs_neg, abs_abs]
            · rcases hsign_k_pm with h | h <;> simp [h]
          rw [abs_of_neg ha_neg] at habs; linarith
        have hs_pos : 0 < T.sign hB₀ hacyc k * s := by
          by_contra hle
          push Not at hle
          have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero, neg_zero] at habs_a; omega
          have hneg_pos : 0 < -T.sign hB₀ hacyc k * s := by
            have hne0 : T.sign hB₀ hacyc k * s ≠ 0 := by
              rcases hsign_k_pm with h | h <;> simp [h, hs_ne]
            have hlt : T.sign hB₀ hacyc k * s < 0 := lt_of_le_of_ne hle hne0
            linarith
          have heq_ki : T.sign hB₀ hacyc k = T.sign hB₀ hacyc i := by
            by_contra hne
            simp only [hne, ↓reduceIte] at hsc_T; linarith
          have heq_ki' : -T.sign hB₀ hacyc k = T'.sign hB₀ hacyc i := by
            by_contra hne
            simp only [hne, ↓reduceIte] at hsc_T'; linarith
          -- `d k • c' i = d k • c i + b • c k` forces `sign T' i = sign T k`, contradiction.
          have hsign_same : T'.sign hB₀ hacyc i = T.sign hB₀ hacyc k := by
            rw [← cVectorSign_signedBrick hB₀ hacyc T' i]
            rcases hsign_k_pm with hk1 | hk1
            · rw [hk1, cVectorSign_eq_one_iff]
              have hne_k := T.brick_dimVec_ne_zero hB₀ hacyc k
              rcases Function.ne_iff.mp hne_k with ⟨p, hp⟩
              have hkp : 0 < (T.brick hB₀ hacyc k).dimVec p :=
                lt_of_le_of_ne (T.brick_dimVec_nonneg hB₀ hacyc k p) (Ne.symm hp)
              refine ⟨p, ?_⟩
              have hrel_p := congr_fun hrel_vec p
              simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, c', c,
                SpeciesRep.SupportTilt.signedBrick_def, hk1, ← heq_ki, one_mul] at hrel_p
              have hip : 0 ≤ (T.brick hB₀ hacyc i).dimVec p :=
                T.brick_dimVec_nonneg hB₀ hacyc i p
              have hprod : 0 < d k * T'.signedBrick hB₀ hacyc i p := by
                simp only [SpeciesRep.SupportTilt.signedBrick_def, Pi.smul_apply, smul_eq_mul]
                nlinarith
              exact pos_of_mul_pos_right hprod hdk_pos.le
            · rw [hk1, cVectorSign_eq_neg_one_iff]
              intro p
              have hrel_p := congr_fun hrel_vec p
              simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, c', c,
                SpeciesRep.SupportTilt.signedBrick_def, hk1, ← heq_ki, neg_mul, one_mul] at hrel_p
              have hip : 0 ≤ (T.brick hB₀ hacyc i).dimVec p :=
                T.brick_dimVec_nonneg hB₀ hacyc i p
              have hkp : 0 ≤ (T.brick hB₀ hacyc k).dimVec p :=
                T.brick_dimVec_nonneg hB₀ hacyc k p
              have hprod : d k * T'.signedBrick hB₀ hacyc i p ≤ 0 := by
                simp only [SpeciesRep.SupportTilt.signedBrick_def, Pi.smul_apply, smul_eq_mul]
                nlinarith
              exact nonpos_of_mul_nonpos_right hprod hdk_pos
          rcases hsign_k_pm with h | h <;> rw [h] at heq_ki' hsign_same <;> omega
        have hB_pos : 0 < T.sign hB₀ hacyc k * B_w k i := by
          have h1 : 0 < d k * (T.sign hB₀ hacyc k * B_w k i) := by
            rw [← mul_left_comm, ← hs_eq]; exact hs_pos
          exact pos_of_mul_pos_right h1 hdk_pos.le
        have hb_s : b = T.sign hB₀ hacyc k * s := by
          have habs_ks : |T.sign hB₀ hacyc k * s| = |s| := by
            rcases hsign_k_pm with h | h <;> simp [h]
          rw [hba, habs_a, neg_neg, ← habs_ks, abs_of_pos hs_pos]
        rw [posPart_eq_self.mpr hB_pos.le, hb_s, hs_eq]
        ring
    intro p
    rw [cMatrixMutation_apply_of_ne hik]
    change c' i p = c i p + (cVectorSign (c k) * B_w k i)⁺ * c k p
    rw [cVectorSign_signedBrick hB₀ hacyc T k]
    have hp := congr_fun hrel_vec p
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hp
    rw [hb_eq] at hp
    exact mul_left_cancel₀ (hB₀.pos k).ne' (by linarith)

/-- Main Reading–Speyer real-root theorem on `Fin n`: every acyclic `d`-skew-symmetrizable
matrix `B₀ : Matrix (Fin n) (Fin n) ℤ` has a real-root `Y`-seed pattern with respect to `d`. -/
theorem hasRealRootYSeedPattern_fin {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ d := by
  have hmain : ∀ w : List (Fin n),
      ∃ T : SpeciesRep.SupportTilt hB₀,
        (ySeedAtWord B₀ w).cMatrix = Matrix.of (fun i p ↦ T.signedBrick hB₀ hacyc i p) ∧
          IsRealRootYSeedAt B₀ d w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨SpeciesRep.SupportTilt.init hB₀ hacyc, ?_, isRealRootYSeedAt_nil hB₀⟩
      ext i p
      rw [ySeedAtWord_nil, initialYSeed_cMatrix, Matrix.of_apply, signedBrick_init hB₀ hacyc i p]
    | append_singleton u k ih =>
      rcases ih with ⟨T, hC, hw⟩
      let T' := T.mutate hB₀ hacyc k
      have hskew : ∀ i j : Fin n,
          skewForm B₀ d (T.signedBrick hB₀ hacyc i) (T.signedBrick hB₀ hacyc j) =
            d i * matrixAtWord B₀ u i j := by
        intro i j
        have hrow : ∀ r, (ySeedAtWord B₀ u).cMatrix r = T.signedBrick hB₀ hacyc r := by
          intro r; ext p; rw [hC]; rfl
        rw [← hrow i, ← hrow j]
        exact cMatrix_skewForm_eq_matrixAtWord hB₀ u i j
      have hC' : (ySeedAtWord B₀ (u ++ [k])).cMatrix =
          Matrix.of (fun i p ↦ T'.signedBrick hB₀ hacyc i p) := by
        ext i p
        rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange, hC,
          Matrix.of_apply]
        exact (signedBrick_mutate_eq_cMatrixMutation hB₀ hacyc T hskew k i p).symm
      have hrow' : ∀ r,
          (ySeedAtWord B₀ (u ++ [k])).cMatrix r = T'.signedBrick hB₀ hacyc r := by
        intro r; ext p; rw [hC']; rfl
      have hsc' : IsSignCompatibleCompanion (canonicalYSeedCompanion B₀ (u ++ [k]))
          (matrixAtWord B₀ (u ++ [k])) (ySeedAtWord B₀ (u ++ [k])).cMatrix := by
        intro i j hij
        have hmul := mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀ (u ++ [k]) i j
        rw [hrow' i, hrow' j, cartanBilinForm_signedBrick_of_ne hB₀ hacyc T' hij,
          ← hrow' i, ← hrow' j, cMatrix_skewForm_eq_matrixAtWord hB₀ (u ++ [k]) i j] at hmul
        rw [hrow' i, hrow' j, cVectorSign_signedBrick hB₀ hacyc T' i,
          cVectorSign_signedBrick hB₀ hacyc T' j]
        split_ifs at hmul ⊢
        · rw [abs_mul, abs_of_pos (hB₀.pos i), ← mul_neg] at hmul
          exact mul_left_cancel₀ (hB₀.pos i).ne' hmul
        · exact mul_left_cancel₀ (hB₀.pos i).ne' (by linarith)
      have hqcc' : IsQuasiCartanCompanion (matrixAtWord B₀ (u ++ [k]))
          (canonicalYSeedCompanion B₀ (u ++ [k])) d :=
        { isSkewSymmetrizer := hB₀.matrixAtWord (u ++ [k])
          symmetrizes := symmetrizes_canonicalYSeedCompanion hB₀ (u ++ [k])
          diag := canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt hw k
          abs_offDiag := fun i j hij ↦ by
            rw [hsc' i j hij]
            split_ifs
            · rw [abs_neg, abs_abs]
            · rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ (u ++ [k])).cMatrix i)
                with h | h <;> (rw [h]; simp) }
      refine ⟨T', hC',
        { isCartanRealRootOf := isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt hw k
          isSignCoherent := isSignCoherent_append_singleton_of_isRealRootYSeedAt hw k
          isQuasiCartanCompanion := hqcc'
          isSignCompatibleCompanion := hsc' }⟩
  intro w
  exact (hmain w).choose_spec.2

end FinProof

/-! ### 5. Index-Type Transport and Assembly of the Reading–Speyer Theorem -/

section EquivTransport

variable {I J : Type*}

private theorem isSkewSymmetrizer_reindex (e : I ≃ J) {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) :
    (Matrix.reindex e e B).IsSkewSymmetrizer (d ∘ e.symm) :=
  { pos := fun j ↦ hB.pos (e.symm j)
    mul_apply := fun i j ↦ hB.mul_apply (e.symm i) (e.symm j) }

private theorem isAcyclicDiagram_reindex (e : I ≃ J) {B : Matrix I I ℤ}
    (hacyc : IsAcyclicDiagram B) :
    IsAcyclicDiagram (Matrix.reindex e e B) := by
  have htr : ∀ a b : J,
      Relation.TransGen (HasDiagramArrow (Matrix.reindex e e B)) a b →
        Relation.TransGen (HasDiagramArrow B) (e.symm a) (e.symm b) := by
    intro a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  intro j hj
  exact hacyc (e.symm j) (htr j j hj)

private theorem cVectorSign_comp_equiv [Fintype I] [Fintype J] (e : I ≃ J) (c : I → ℤ) :
    cVectorSign (c ∘ e.symm) = cVectorSign c := by
  have hex : (∃ j : J, 0 < c (e.symm j)) ↔ ∃ i : I, 0 < c i :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩
  simp only [cVectorSign_def, Function.comp_apply, hex]

private theorem squareMatrixMutation_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (B : Matrix I I ℤ) (k : I) :
    squareMatrixMutation (Matrix.reindex e e B) (e k) =
      Matrix.reindex e e (squareMatrixMutation B k) := by
  ext i j
  by_cases hi : i = e k
  · subst hi
    simp [squareMatrixMutation_apply_row]
  · by_cases hj : j = e k
    · subst hj
      simp [squareMatrixMutation_apply_col]
    · have hi' : e.symm i ≠ k := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
      have hj' : e.symm j ≠ k := fun h ↦ hj (by rw [← h, e.apply_symm_apply])
      simp [squareMatrixMutation_apply_of_ne hi hj, squareMatrixMutation_apply_of_ne hi' hj']

private theorem cMatrixMutation_reindex [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (C B : Matrix I I ℤ) (k : I) :
    cMatrixMutation (Matrix.reindex e e C) (Matrix.reindex e e B) (e k) =
      Matrix.reindex e e (cMatrixMutation C B k) := by
  ext i j
  have hrow : (Matrix.reindex e e C) (e k) = C k ∘ e.symm := by ext q; simp
  have hsign : cVectorSign ((Matrix.reindex e e C) (e k)) = cVectorSign (C k) := by
    rw [hrow, cVectorSign_comp_equiv]
  by_cases hi : i = e k
  · subst hi; simp
  · have hi' : e.symm i ≠ k := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
    rw [cMatrixMutation_apply_of_ne hi, hsign]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply]
    rw [cMatrixMutation_apply_of_ne hi']

private theorem dualCMatrixMutation_reindex [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (D C B : Matrix I I ℤ) (k : I) :
    dualCMatrixMutation (Matrix.reindex e e D) (Matrix.reindex e e C) (Matrix.reindex e e B)
        (e k) =
      Matrix.reindex e e (dualCMatrixMutation D C B k) := by
  ext i j
  have hrow : (Matrix.reindex e e C) (e k) = C k ∘ e.symm := by ext q; simp
  have hsign : cVectorSign ((Matrix.reindex e e C) (e k)) = cVectorSign (C k) := by
    rw [hrow, cVectorSign_comp_equiv]
  by_cases hi : i = e k
  · subst hi; simp
  · have hi' : e.symm i ≠ k := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
    rw [dualCMatrixMutation_apply_of_ne hi, hsign]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply]
    rw [dualCMatrixMutation_apply_of_ne hi']

private theorem cartanCounterpart_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (B : Matrix I I ℤ) :
    cartanCounterpart (Matrix.reindex e e B) = Matrix.reindex e e (cartanCounterpart B) := by
  ext i j
  simp [cartanCounterpart_apply]

private theorem ySeedAtWord_reindex [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (B₀ : Matrix I I ℤ) (w : List I) :
    (ySeedAtWord (Matrix.reindex e e B₀) (w.map e)).exchange =
        Matrix.reindex e e (ySeedAtWord B₀ w).exchange ∧
      (ySeedAtWord (Matrix.reindex e e B₀) (w.map e)).cMatrix =
        Matrix.reindex e e (ySeedAtWord B₀ w).cMatrix := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, ?_⟩
    ext i j
    simp [Matrix.one_apply]
  | append_singleton u k ih =>
    rw [List.map_append, List.map_singleton, ySeedAtWord_append_singleton,
      ySeedAtWord_append_singleton, TropicalYSeed.mutate_exchange, TropicalYSeed.mutate_exchange,
      TropicalYSeed.mutate_cMatrix, TropicalYSeed.mutate_cMatrix, ih.1, ih.2]
    exact ⟨squareMatrixMutation_reindex e _ k, cMatrixMutation_reindex e _ _ k⟩

private theorem matrixAtWord_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (B₀ : Matrix I I ℤ) (w : List I) :
    matrixAtWord (Matrix.reindex e e B₀) (w.map e) =
      Matrix.reindex e e (matrixAtWord B₀ w) := by
  induction w using List.reverseRecOn with
  | nil => simp [matrixAtWord_nil]
  | append_singleton u k ih =>
    rw [List.map_append, List.map_singleton, matrixAtWord_append, matrixAtWord_singleton,
      matrixAtWord_append, matrixAtWord_singleton, ih]
    exact squareMatrixMutation_reindex e _ k

private theorem dualCVector_reindex [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (B₀ : Matrix I I ℤ) (w : List I) :
    dualCVector (Matrix.reindex e e B₀) (w.map e) = Matrix.reindex e e (dualCVector B₀ w) := by
  induction w using List.reverseRecOn with
  | nil => exact cartanCounterpart_reindex e B₀
  | append_singleton u k ih =>
    rw [List.map_append, List.map_singleton, dualCVector_append_singleton,
      dualCVector_append_singleton, ih, (ySeedAtWord_reindex e B₀ u).2,
      matrixAtWord_reindex e B₀ u]
    exact dualCMatrixMutation_reindex e _ _ _ k

private theorem canonicalYSeedCompanion_reindex [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (B₀ : Matrix I I ℤ) (w : List I) :
    canonicalYSeedCompanion (Matrix.reindex e e B₀) (w.map e) =
      Matrix.reindex e e (canonicalYSeedCompanion B₀ w) := by
  ext i j
  rw [canonicalYSeedCompanion_apply, dualCVector_reindex e B₀ w,
    (ySeedAtWord_reindex e B₀ w).2, dotProduct]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, canonicalYSeedCompanion_apply,
    dotProduct]
  exact Fintype.sum_equiv e.symm _ _ fun q ↦ by simp

private theorem hasRealRootYSeedPattern_of_equiv [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d)
    (hpat : HasRealRootYSeedPattern (Matrix.reindex e e B₀) (d ∘ e.symm)) :
    HasRealRootYSeedPattern B₀ d := by
  intro w
  have hw := hpat (w.map e)
  have hC := (ySeedAtWord_reindex e B₀ w).2
  have hB := matrixAtWord_reindex e B₀ w
  have hA := canonicalYSeedCompanion_reindex e B₀ w
  refine
    { isCartanRealRootOf := fun i ↦ ?_
      isSignCoherent := ?_
      isQuasiCartanCompanion := ?_
      isSignCompatibleCompanion := ?_ }
  · have hr := hw.isCartanRealRootOf (e i)
    have htr := Matrix.comp_equiv_mem_orbit (A := (cartanCounterpart (Matrix.reindex e e B₀))ᵀ)
      (hA := fun j ↦ cartanCounterpart_apply_self _ j)
      (A' := (cartanCounterpart B₀)ᵀ)
      (fun j ↦ cartanCounterpart_apply_self _ j) e
      (fun p q ↦ by simp [cartanCounterpart_apply]) hr
    have hcomp1 : (ySeedAtWord (Matrix.reindex e e B₀) (w.map e)).cMatrix (e i) ∘ e =
        (ySeedAtWord B₀ w).cMatrix i := by
      ext p; rw [Function.comp_apply, hC]; simp
    have hcomp2 : (Pi.single (e i) (1 : ℤ) : J → ℤ) ∘ e = Pi.single i 1 := by
      ext p; simp [Pi.single_apply]
    rw [hcomp1, hcomp2] at htr
    exact htr
  · rw [TropicalYSeed.isSignCoherent_iff]
    intro i
    have hsc := TropicalYSeed.isSignCoherent_iff.mp hw.isSignCoherent (e i)
    rw [isSignCoherentVec_iff] at hsc ⊢
    rcases hsc with hpos | hneg
    · left; intro p; have := hpos (e p); rw [hC] at this; simpa using this
    · right; intro p; have := hneg (e p); rw [hC] at this; simpa using this
  · refine
      { isSkewSymmetrizer := hB₀.matrixAtWord w
        symmetrizes := symmetrizes_canonicalYSeedCompanion hB₀ w
        diag := fun i ↦ by
          have hd := hw.isQuasiCartanCompanion.diag (e i)
          rw [hA] at hd; simpa using hd
        abs_offDiag := fun i j hij ↦ by
          have habs := hw.isQuasiCartanCompanion.abs_offDiag (e i) (e j) (e.injective.ne hij)
          rw [hA, hB] at habs; simpa using habs }
  · intro i j hij
    have hsc := hw.isSignCompatibleCompanion (e i) (e j) (e.injective.ne hij)
    have hrow : ∀ r : I, (ySeedAtWord (Matrix.reindex e e B₀) (w.map e)).cMatrix (e r) =
        (ySeedAtWord B₀ w).cMatrix r ∘ e.symm := by
      intro r; ext q; rw [hC]; simp
    rw [hA, hB, hrow i, hrow j, cVectorSign_comp_equiv, cVectorSign_comp_equiv] at hsc
    simpa using hsc

end EquivTransport

/-- Complete proof under standard Lean axioms of the Reading–Speyer acyclic real-root and
admissible quasi-Cartan
companion theorem for any finite index type `I`. -/
theorem readingSpeyer_acyclicRealRoot_proof.{u}
    {I : Type u} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ d ∧
      ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
        (canonicalYSeedCompanion B₀ w) d := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hpat_fin : HasRealRootYSeedPattern (Matrix.reindex e e B₀) (d ∘ e.symm) :=
    hasRealRootYSeedPattern_fin
      (isSkewSymmetrizer_reindex e hB₀) (isAcyclicDiagram_reindex e hacyc)
  have hpat : HasRealRootYSeedPattern B₀ d := hasRealRootYSeedPattern_of_equiv e hB₀ hpat_fin
  exact ⟨hpat, fun w ↦ hpat.isAdmissibleQuasiCartanCompanion w⟩

end TauCeti
