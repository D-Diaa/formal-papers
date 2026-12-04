module

public import PaperLib.RepresentationTheory.InvariantTheory.Symplectic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Symplectic Multilinear Pairings and Mixed Contragredient–Cogredient Invariants

This module classifies multilinear forms and mixed contragredient–cogredient polynomial and
multilinear invariants for the real symplectic group $\mathrm{Sp}(2m, \mathbb{R})$ under standard
Lean axioms.

First, for pure cogredient representations on $(\mathbb{R}^{2m})^d$, every odd-degree
$\mathrm{Sp}(2m, \mathbb{R})$-invariant multilinear form vanishes identically and the
$\mathrm{Sp}(2m, \mathbb{R})$-invariant $2k$-multilinear forms are spanned over $\mathbb{R}$ by
complete symplectic pairings indexed by permutations of $2k$ slots.

Second, using the symplectic intertwining identity $J_m (g^{-1})^{\mathsf{T}} = g J_m$ between the
contragredient and cogredient actions on $\mathbb{R}^{2m} \cong \mathbb{R}^m \oplus \mathbb{R}^m$,
we prove the mixed contragredient–cogredient First Fundamental Theorem in strict upper-triangular
form, classify all mixed $\mathrm{Sp}(2m, \mathbb{R})$-invariant $(l + k)$-multilinear forms in
terms of the mixed symplectic bracket, and exhibit a two-dimensional sharpness witness separating
mixed invariance from pure cogredient invariance.

## Main declarations

- `Matrix.symplecticPairingMultilinear`, `Matrix.evenSymplecticPairingSet`,
  `Matrix.multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant`,
  `Matrix.multilinearMap_mem_span_symplecticPairingMultilinear_iff`,
  `Matrix.multilinearMap_mem_span_evenSymplecticPairingSet_iff`: complete symplectic pairing
  multilinear forms, odd-degree vanishing, and classification of pure cogredient
  $\mathrm{Sp}(2m, \mathbb{R})$-invariant multilinear forms.
- `Matrix.J_mulVec_symplecticGroup_inv_transpose_mulVec`,
  `Matrix.symplecticGroup_inv_transpose_mulVec`,
  `Matrix.exists_mvPolynomial_mixedSymplectic_lt_iff`: symplectic contragredient–cogredient
  intertwining and the mixed contragredient–cogredient First Fundamental Theorem.
- `Matrix.mixedSymplecticBracket`, `Matrix.mixedSymplecticPairingMultilinear`,
  `Matrix.mixedSymplecticPairingSet`,
  `Matrix.multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant`,
  `Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff`: mixed symplectic bracket,
  complete mixed pairing multilinear forms, odd-degree vanishing, and the mixed multilinear
  pairing theorem for $\mathrm{Sp}(2m, \mathbb{R})$.
- `Matrix.exists_mixedSymplectic_not_cogredient_invariant`: sharpness witness showing that the
  Euclidean pairing on $\mathbb{R}^2 \times \mathbb{R}^2$ is mixed $\mathrm{Sp}(2, \mathbb{R})$
  invariant but not invariant under the pure cogredient action.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### 1. Pure Cogredient Symplectic Multilinear Pairings -/

section CogredientSymplecticPairing

private lemma prod_pair_update {α : Type*} {k : ℕ} [DecidableEq (Fin (2 * k))]
    (B : Fin k → α → α → ℝ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → α) (i : Fin (2 * k)) (w : α) :
    (∏ r : Fin k, B r (Function.update v i w (σ ⟨2 * r.1, by omega⟩))
        (Function.update v i w (σ ⟨2 * r.1 + 1, by omega⟩))) =
      (if (σ.symm i).1 % 2 = 0
        then B ⟨(σ.symm i).1 / 2, by omega⟩ w (v (σ ⟨2 * ((σ.symm i).1 / 2) + 1, by omega⟩))
        else B ⟨(σ.symm i).1 / 2, by omega⟩ (v (σ ⟨2 * ((σ.symm i).1 / 2), by omega⟩)) w) *
      ∏ r ∈ Finset.univ.erase (⟨(σ.symm i).1 / 2, by omega⟩ : Fin k),
        B r (v (σ ⟨2 * r.1, by omega⟩)) (v (σ ⟨2 * r.1 + 1, by omega⟩)) := by
  let r₀ : Fin k := ⟨(σ.symm i).1 / 2, by omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]; congr 1
  · by_cases hmod : (σ.symm i).1 % 2 = 0
    · have h0 : σ ⟨2 * r₀.1, by omega⟩ = i := by
        rw [show (⟨2 * r₀.1, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by simp [r₀]; omega)]; simp
      have h1 : σ ⟨2 * r₀.1 + 1, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp [r₀] at hv; omega
      simp [hmod, h0, Function.update_of_ne h1, r₀]
    · have h1 : σ ⟨2 * r₀.1 + 1, by omega⟩ = i := by
        rw [show (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * k)) = σ.symm i from
          Fin.ext (by simp [r₀]; omega)]; simp
      have h0 : σ ⟨2 * r₀.1, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp [r₀] at hv; omega
      simp [hmod, h1, Function.update_of_ne h0, r₀]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : r.1 ≠ (σ.symm i).1 / 2 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
    have h0 : σ ⟨2 * r.1, by omega⟩ ≠ i := fun h ↦
      hne (by have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp at hv; omega)
    have h1 : σ ⟨2 * r.1 + 1, by omega⟩ ≠ i := fun h ↦
      hne (by have hv := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); simp at hv; omega)
    simp [Function.update_of_ne h0, Function.update_of_ne h1]

/-- Complete symplectic-pairing `(2 * k)`-multilinear functional on `(Fin m ⊕ Fin m) → ℝ`
associated to a permutation `σ : Equiv.Perm (Fin (2 * k))`, sending `v` to
`∏ r : Fin k, dotProduct (v (σ (2 * r))) (Matrix.J (Fin m) ℝ *ᵥ v (σ (2 * r + 1)))`. -/
def symplecticPairingMultilinear (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ where
  toFun v := ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.1, by omega⟩))
    (Matrix.J (Fin m) ℝ *ᵥ v (σ ⟨2 * r.1 + 1, by omega⟩))
  map_update_add' := fun {_} v i x y ↦ by
    let B : Fin k → ((Fin m ⊕ Fin m) → ℝ) → ((Fin m ⊕ Fin m) → ℝ) → ℝ :=
      fun _ u w ↦ dotProduct u (Matrix.J (Fin m) ℝ *ᵥ w)
    change (∏ r : Fin k, B r _ _) = (∏ r : Fin k, B r _ _) + (∏ r : Fin k, B r _ _)
    rw [prod_pair_update B, prod_pair_update B, prod_pair_update B]
    split_ifs <;> simp only [B, add_dotProduct, Matrix.mulVec_add, dotProduct_add] <;> ring
  map_update_smul' := fun {_} v i c x ↦ by
    let B : Fin k → ((Fin m ⊕ Fin m) → ℝ) → ((Fin m ⊕ Fin m) → ℝ) → ℝ :=
      fun _ u w ↦ dotProduct u (Matrix.J (Fin m) ℝ *ᵥ w)
    change (∏ r : Fin k, B r _ _) = c • (∏ r : Fin k, B r _ _)
    rw [prod_pair_update B, prod_pair_update B]
    split_ifs <;>
      simp only [B, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] <;> ring

/-- Definitional expansion of `Matrix.symplecticPairingMultilinear`. -/
theorem symplecticPairingMultilinear_def (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ v =
      ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.1, by omega⟩))
        (Matrix.J (Fin m) ℝ *ᵥ v (σ ⟨2 * r.1 + 1, by omega⟩)) := by rfl

/-- Evaluation formula for `Matrix.symplecticPairingMultilinear`. -/
@[simp, grind =]
theorem symplecticPairingMultilinear_apply (m k : ℕ) (σ : Equiv.Perm (Fin (2 * k)))
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ v =
      ∏ r : Fin k, dotProduct (v (σ ⟨2 * r.1, by omega⟩))
        (Matrix.J (Fin m) ℝ *ᵥ v (σ ⟨2 * r.1 + 1, by omega⟩)) := by rfl

/-- The set of complete symplectic-pairing generators in
`MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ` for arbitrary degree `d`. -/
def evenSymplecticPairingSet (m d : ℕ) :
    Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :=
  { T | ∃ (k : ℕ) (h : 2 * k = d) (σ : Equiv.Perm (Fin (2 * k))),
    T = (symplecticPairingMultilinear m k σ).domDomCongr (finCongr h) }

/-- Definitional expansion of `Matrix.evenSymplecticPairingSet`. -/
theorem evenSymplecticPairingSet_def (m d : ℕ) :
    evenSymplecticPairingSet m d =
      { T | ∃ (k : ℕ) (h : 2 * k = d) (σ : Equiv.Perm (Fin (2 * k))),
        T = (symplecticPairingMultilinear m k σ).domDomCongr (finCongr h) } := by rfl

private lemma dotProduct_J_mulVec_symplectic {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ x)
        (Matrix.J (Fin m) ℝ *ᵥ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ y)) =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by
  calc dotProduct (g.1 *ᵥ x) (Matrix.J (Fin m) ℝ *ᵥ (g.1 *ᵥ y))
      = dotProduct x (g.1ᵀ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ (g.1 *ᵥ y))) := by
          rw [Matrix.dotProduct_mulVec x g.1ᵀ, Matrix.vecMul_transpose]
    _ = dotProduct x ((g.1ᵀ * Matrix.J (Fin m) ℝ * g.1) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rw [SymplecticGroup.mem_iff'.mp g.2]

/-- Every complete symplectic-pairing multilinear functional is `Sp(2m, ℝ)`-invariant. -/
theorem symplecticPairingMultilinear_symplecticGroup_invariant (m k : ℕ)
    (σ : Equiv.Perm (Fin (2 * k))) (g : Matrix.symplecticGroup (Fin m) ℝ)
    (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticPairingMultilinear m k σ
        (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) =
      symplecticPairingMultilinear m k σ v := by
  simp only [symplecticPairingMultilinear_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ dotProduct_J_mulVec_symplectic g _ _

/-- When `d` is odd, `Matrix.evenSymplecticPairingSet m d` is empty. -/
theorem evenSymplecticPairingSet_eq_empty_of_odd {m d : ℕ} (hd : Odd d) :
    evenSymplecticPairingSet m d = ∅ := by
  ext T; simp only [evenSymplecticPairingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, -⟩; obtain ⟨r, hr⟩ := hd; omega

private def negOneSymplectic (m : ℕ) : Matrix.symplecticGroup (Fin m) ℝ :=
  ⟨-1, by rw [SymplecticGroup.mem_iff']; simp⟩

/-- **Odd-degree vanishing**: every `Sp(2m, ℝ)`-invariant `d`-multilinear form on
`(Fin m ⊕ Fin m) → ℝ` with `Odd d` vanishes identically. -/
private theorem multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant {m d : ℕ} (hd : Odd d)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin d → (Fin m ⊕ Fin m) → ℝ),
      T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v) :
    T = 0 := by
  ext v
  have h1 := hinv (negOneSymplectic m) v
  have hvec : (fun i : Fin d ↦ ((negOneSymplectic m :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i)) =
      fun i : Fin d ↦ (-1 : ℝ) • v i := by
    ext i a; simp [negOneSymplectic, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hvec, MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hd.neg_one_pow, neg_one_smul] at h1
  rw [zero_apply]; linarith

private lemma multilinearMap_is_symplectic_poly {m d : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    ∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        T (fun i a ↦ X a i) =
          MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P := by
  classical
  refine ⟨∑ f : Fin d → Fin m ⊕ Fin m,
      MvPolynomial.C (T fun i ↦ Pi.single (f i) 1) * ∏ i : Fin d, MvPolynomial.X (f i, i),
    fun X ↦ ?_⟩
  calc T (fun i a ↦ X a i)
      = T (fun i ↦ ∑ a : Fin m ⊕ Fin m, X a i • Pi.single a (1 : ℝ)) := by
          congr 1; ext i a; simp [Pi.single_apply]
    _ = ∑ f : Fin d → Fin m ⊕ Fin m, T (fun i ↦ X (f i) i • Pi.single (f i) (1 : ℝ)) := by
          simpa [Fintype.piFinset_univ] using
            T.map_sum_finset (fun i a ↦ X a i • Pi.single a (1 : ℝ))
              (fun _ : Fin d ↦ (Finset.univ : Finset (Fin m ⊕ Fin m)))
    _ = ∑ f : Fin d → Fin m ⊕ Fin m,
          (∏ i : Fin d, X (f i) i) * T (fun i ↦ Pi.single (f i) (1 : ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul]
    _ = _ := by simp [mul_comm]

private lemma multilinearMap_eq_sum_symplectic_deg_one {m d : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin d → (Fin m ⊕ Fin m) → ℝ),
      T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v) :
    ∃ Q : MvPolynomial (Fin d × Fin d) ℝ,
      ∀ v : Fin d → (Fin m ⊕ Fin m) → ℝ,
        T v = ∑ β ∈ Q.support with
            (∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1),
          Q.coeff β * ∏ p ∈ β.support,
            dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) ^ (β p) := by
  classical
  let F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ := fun X ↦ T (fun i a ↦ X a i)
  have hF_inv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
      (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F X := fun g X ↦ by
    change T (fun i a ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) a i) =
      T (fun i a ↦ X a i)
    rw [show (fun i a ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) a i) =
        fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ fun a ↦ X a i by
      ext i a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]
    exact hinv g _
  obtain ⟨Q, hQ⟩ :=
    (exists_mvPolynomial_symplecticGram_iff m d F).mpr ⟨multilinearMap_is_symplectic_poly T, hF_inv⟩
  refine ⟨Q, fun v ↦ ?_⟩
  let ones : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ 1)
  let deg (β : Fin d × Fin d →₀ ℕ) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i ↦ (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)))
  have hpoly : (MvPolynomial.monomial ones (T v) : MvPolynomial (Fin d) ℝ) =
      ∑ β ∈ Q.support, MvPolynomial.monomial (deg β)
        (Q.coeff β * ∏ p ∈ β.support,
          dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) ^ (β p)) := by
    apply MvPolynomial.funext; intro t
    let X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ := Matrix.of fun a i ↦ (t i • v i) a
    have hL : MvPolynomial.eval t (MvPolynomial.monomial ones (T v)) = T (fun i ↦ t i • v i) := by
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, MvPolynomial.eval_monomial, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ by simp [ones] at hi)]
      simp [ones, mul_comm]
    have hR : MvPolynomial.eval t (∑ β ∈ Q.support, MvPolynomial.monomial (deg β)
          (Q.coeff β * ∏ p ∈ β.support,
            dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) ^ (β p))) =
        MvPolynomial.eval
          (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2) Q := by
      conv_rhs => rw [MvPolynomial.as_sum Q]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
      have hsub : ∏ p ∈ β.support, (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2 ^ (β p) =
          (∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p)) *
            ∏ p ∈ β.support, dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) ^ (β p) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hentry : (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2 =
            (t p.1 * t p.2) * dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) := by
          simp only [X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hentry, mul_pow]
      have htpow : ∏ i ∈ (deg β).support, t i ^ (deg β i) =
          ∏ p ∈ β.support, (t p.1 * t p.2) ^ (β p) := by
        rw [Finset.prod_subset (Finset.subset_univ _)
            (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
          Finset.prod_congr rfl fun i _ ↦ show t i ^ (deg β i) =
              (∏ j : Fin d, t i ^ (β (i, j))) * (∏ j : Fin d, t i ^ (β (j, i))) by
            change t i ^ ((∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i))) = _
            rw [pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum],
          Finset.prod_mul_distrib, ← Fintype.prod_prod_type', Finset.prod_comm,
          ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun p _ ↦ (mul_pow _ _ _).symm,
          ← Finset.prod_subset (Finset.subset_univ _)
            (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      rw [hsub, htpow]; ring
    rw [hL, hR]; exact hQ X
  have hcoeff := congrArg (fun q : MvPolynomial (Fin d) ℝ ↦ q.coeff ones) hpoly
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_sum] at hcoeff
  rw [hcoeff, Finset.sum_filter]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hiff : deg β = ones ↔
      ∀ i : Fin d, (∑ j : Fin d, β (i, j)) + (∑ j : Fin d, β (j, i)) = 1 := by
    simp [deg, ones, funext_iff]
  by_cases h : deg β = ones
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma exists_perm_symplecticPairing_of_deg_one {k : ℕ}
    {β : Fin (2 * k) × Fin (2 * k) →₀ ℕ}
    (hdeg : ∀ i : Fin (2 * k),
      (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1) :
    ∃ σ : Equiv.Perm (Fin (2 * k)),
      ∀ (m : ℕ) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ),
        ∏ p ∈ β.support, dotProduct (v p.1) (Matrix.J (Fin m) ℝ *ᵥ v p.2) ^ (β p) =
          symplecticPairingMultilinear m k σ v := by
  classical
  have hval1 : ∀ p ∈ β.support, β p = 1 := fun ⟨a, b⟩ hp ↦ by
    have hpos : 1 ≤ β (a, b) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle : β (a, b) ≤ ∑ j : Fin (2 * k), β (a, j) :=
      Finset.single_le_sum (f := fun j ↦ β (a, j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have h1 := hdeg a; omega
  have hcard : β.support.card = k := by
    have h1 : ∑ i : Fin (2 * k),
        ((∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i))) = 2 * k := by simp [hdeg]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j ↦ β (j, i)), ← two_mul,
      ← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ β.support)
        (fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp),
      Finset.sum_congr rfl hval1, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  let e : Fin k ≃ β.support := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let split : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun ⟨r, b⟩ ↦ ⟨2 * r.1 + b.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨r, b⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      right_inv := fun t ↦ Fin.ext (by simp; omega) }
  let g : β.support × Fin 2 → Fin (2 * k) := fun ⟨p, b⟩ ↦ if b = 0 then p.1.1 else p.1.2
  have hg_surj : Function.Surjective g := fun i ↦ by
    have hcnt : (Finset.univ.filter fun x : β.support × Fin 2 ↦ g x = i).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, g, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Finset.sum_add_distrib]
      rw [Finset.sum_coe_sort β.support (fun p ↦ if p.1 = i then 1 else 0),
        Finset.sum_coe_sort β.support (fun p ↦ if p.2 = i then 1 else 0)]
      have hL : ∑ p ∈ β.support, (if p.1 = i then 1 else 0) = ∑ j : Fin (2 * k), β (i, j) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.1 = i then 1 else 0) =
            if p.1 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type, Finset.sum_comm]; simp
      have hR : ∑ p ∈ β.support, (if p.2 = i then 1 else 0) = ∑ j : Fin (2 * k), β (j, i) := by
        rw [Finset.sum_congr rfl fun p hp ↦ show (if p.2 = i then 1 else 0) =
            if p.2 = i then β p else 0 by rw [hval1 p hp],
          Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp], Fintype.sum_prod_type_right, Finset.sum_comm]
        simp
      rw [hL, hR, hdeg i]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcnt]; omega)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let eg : β.support × Fin 2 ≃ Fin (2 * k) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by rw [Fintype.card_prod, Fintype.card_coe, hcard]; simp; ring⟩)
  let σ : Equiv.Perm (Fin (2 * k)) :=
    split.symm.trans ((e.prodCongr (Equiv.refl (Fin 2))).trans eg)
  refine ⟨σ, fun m v ↦ ?_⟩
  rw [symplecticPairingMultilinear_apply, ← Finset.prod_coe_sort β.support,
    Finset.prod_congr rfl fun p _ ↦
      show dotProduct (v p.1.1) (Matrix.J (Fin m) ℝ *ᵥ v p.1.2) ^ (β p.1) =
        dotProduct (v p.1.1) (Matrix.J (Fin m) ℝ *ᵥ v p.1.2) by rw [hval1 p.1 p.2, pow_one],
    ← Fintype.prod_equiv e
      (fun r ↦ dotProduct (v (e r).1.1) (Matrix.J (Fin m) ℝ *ᵥ v (e r).1.2))
      (fun p : β.support ↦ dotProduct (v p.1.1) (Matrix.J (Fin m) ℝ *ᵥ v p.1.2))
      (fun _ ↦ rfl)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [show σ ⟨2 * r.1, by omega⟩ = (e r).1.1 by
      rw [← show split (r, 0) = ⟨2 * r.1, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g],
    show σ ⟨2 * r.1 + 1, by omega⟩ = (e r).1.2 by
      rw [← show split (r, 1) = ⟨2 * r.1 + 1, by omega⟩ from Fin.ext (by simp [split])]
      simp [σ, eg, g]]

/-- **Multilinear pairing theorem for `Sp(2m, ℝ)`**: a `(2 * k)`-multilinear form on
`(Fin m ⊕ Fin m) → ℝ` lies in the `ℝ`-linear span of the complete symplectic-pairing functionals
`symplecticPairingMultilinear m k σ` if and only if it is invariant under the diagonal action of
`Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_symplecticPairingMultilinear_iff (m k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * k) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (Set.range (symplecticPairingMultilinear m k)) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin (2 * k) → (Fin m ⊕ Fin m) → ℝ),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v := by
  classical
  refine ⟨fun hT g v ↦ Submodule.span_induction
      (fun _ ⟨σ, h⟩ ↦ h ▸ symplecticPairingMultilinear_symplecticGroup_invariant m k σ g v)
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT,
    fun hinv ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := multilinearMap_eq_sum_symplectic_deg_one T hinv
  let S := Q.support.filter fun β ↦
    ∀ i : Fin (2 * k), (∑ j : Fin (2 * k), β (i, j)) + (∑ j : Fin (2 * k), β (j, i)) = 1
  choose σ hσ using fun β : S ↦
    exists_perm_symplecticPairing_of_deg_one (Finset.mem_filter.mp β.2).2
  rw [show T = ∑ β : S, Q.coeff β.1 • symplecticPairingMultilinear m k (σ β) by
    ext v; rw [hQ v, sum_apply, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_apply, smul_eq_mul, hσ β m v]]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ β, rfl⟩)

/-- **Arbitrary-degree pure cogredient multilinear pairing theorem for `Sp(2m, ℝ)`**: for all
`m d : ℕ`, a `d`-multilinear form on `(Fin m ⊕ Fin m) → ℝ` lies in the `ℝ`-linear span of
`Matrix.evenSymplecticPairingSet m d` if and only if it is invariant under the diagonal action of
`Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_evenSymplecticPairingSet_iff (m d : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (evenSymplecticPairingSet m d) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin d → (Fin m ⊕ Fin m) → ℝ),
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v := by
  classical
  constructor
  · intro hT g v
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT
    rintro _ ⟨k, rfl, σ, rfl⟩
    simpa using symplecticPairingMultilinear_symplecticGroup_invariant m k σ g v
  · intro hinv
    by_cases hodd : Odd d
    · rw [multilinearMap_eq_zero_of_odd_of_symplecticGroup_invariant hodd T hinv]
      exact zero_mem _
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      have h2k : 2 * k = d := by omega
      let T' := T.domDomCongr (finCongr h2k).symm
      have hT'_mem : T' ∈ Submodule.span ℝ (Set.range (symplecticPairingMultilinear m k)) :=
        (multilinearMap_mem_span_symplecticPairingMultilinear_iff m k T').mpr fun g v ↦ by
          simpa [T', Function.comp_def] using hinv g (v ∘ (finCongr h2k).symm)
      have hT_back : T'.domDomCongr (finCongr h2k) = T := by
        ext v; simp only [T', MultilinearMap.domDomCongr_apply]; congr 1
      rw [← hT_back]
      refine Submodule.span_induction ?_
        (by rw [show (0 : MultilinearMap (RingHom.id _) _ _).domDomCongr (finCongr h2k) = 0 by
              ext; simp]
            exact zero_mem _)
        (fun x y _ _ hx hy ↦ by
          rw [show (x + y).domDomCongr (finCongr h2k) =
              x.domDomCongr (finCongr h2k) + y.domDomCongr (finCongr h2k) by ext; simp]
          exact add_mem hx hy)
        (fun c x _ hx ↦ by
          rw [show (c • x).domDomCongr (finCongr h2k) =
              c • x.domDomCongr (finCongr h2k) by ext; simp]
          exact Submodule.smul_mem _ c hx) hT'_mem
      rintro _ ⟨σ, rfl⟩
      exact Submodule.subset_span ⟨k, h2k, σ, rfl⟩

end CogredientSymplecticPairing

/-! ### 2. Contragredient–Cogredient Intertwining and Mixed Polynomial Invariants -/

section MixedSymplecticFFT

private lemma J_mulVec_J_mulVec {m : ℕ} (u : (Fin m ⊕ Fin m) → ℝ) :
    Matrix.J (Fin m) ℝ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u) = -u := by
  rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma dotProduct_J_mulVec_left_right {m : ℕ} (x y : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct (Matrix.J (Fin m) ℝ *ᵥ x) (Matrix.J (Fin m) ℝ *ᵥ y) = dotProduct x y := by
  calc dotProduct (Matrix.J (Fin m) ℝ *ᵥ x) (Matrix.J (Fin m) ℝ *ᵥ y)
      = dotProduct x ((Matrix.J (Fin m) ℝ)ᵀ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ y)) := by
          rw [Matrix.dotProduct_mulVec x (Matrix.J (Fin m) ℝ)ᵀ, Matrix.vecMul_transpose]
    _ = dotProduct x (-(Matrix.J (Fin m) ℝ *ᵥ (Matrix.J (Fin m) ℝ *ᵥ y))) := by
          rw [Matrix.J_transpose, Matrix.neg_mulVec]
    _ = dotProduct x y := by rw [J_mulVec_J_mulVec, neg_neg]

private lemma J_mul_symplecticGroup_inv_transpose {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) :
    Matrix.J (Fin m) ℝ *
        ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * Matrix.J (Fin m) ℝ := by
  have hinv : (g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1 * g.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have htr : g.1ᵀ * ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  calc Matrix.J (Fin m) ℝ * ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ
      = (g.1 * Matrix.J (Fin m) ℝ * g.1ᵀ) * ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ := by
          rw [SymplecticGroup.mem_iff.mp g.2]
    _ = g.1 * Matrix.J (Fin m) ℝ * (g.1ᵀ * ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = g.1 * Matrix.J (Fin m) ℝ := by rw [htr, Matrix.mul_one]

/-- Left multiplication by `Matrix.J (Fin m) ℝ` intertwines the contragredient action
`u ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) : Matrix _ _ ℝ)ᵀ *ᵥ u` with the cogredient
action `w ↦ (g : Matrix _ _ ℝ) *ᵥ w`. -/
theorem J_mulVec_symplecticGroup_inv_transpose_mulVec {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (u : (Fin m ⊕ Fin m) → ℝ) :
    Matrix.J (Fin m) ℝ *ᵥ
        (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u) =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, J_mul_symplecticGroup_inv_transpose, ← Matrix.mulVec_mulVec]

/-- Explicit formula for the contragredient symplectic action in terms of the cogredient action
conjugated by `Matrix.J (Fin m) ℝ`. -/
theorem symplecticGroup_inv_transpose_mulVec {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (u : (Fin m ⊕ Fin m) → ℝ) :
    ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u =
      -Matrix.J (Fin m) ℝ *ᵥ
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ (Matrix.J (Fin m) ℝ *ᵥ u)) := by
  rw [Matrix.neg_mulVec, ← J_mulVec_symplecticGroup_inv_transpose_mulVec, J_mulVec_J_mulVec,
    neg_neg]

private lemma inv_transpose_mulVec_neg_J_mulVec {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (w : (Fin m ⊕ Fin m) → ℝ) :
    ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ (-Matrix.J (Fin m) ℝ *ᵥ w) =
      -Matrix.J (Fin m) ℝ *ᵥ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ w) := by
  rw [symplecticGroup_inv_transpose_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_neg, J_mulVec_J_mulVec, neg_neg, Matrix.neg_mulVec]

private def mixedToPureMatrix (m l k : ℕ)
    (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ :=
  Matrix.of fun a s ↦
    match finSumFinEquiv.symm s with
    | Sum.inl i => (Matrix.J (Fin m) ℝ *ᵥ fun b ↦ Z b (Sum.inl i)) a
    | Sum.inr j => Z a (Sum.inr j)

private def pureToMixedMatrix (m l k : ℕ)
    (X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ :=
  Matrix.of fun a c ↦
    match c with
    | Sum.inl i => (-Matrix.J (Fin m) ℝ *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i))) a
    | Sum.inr j => X a (finSumFinEquiv (Sum.inr j))

private lemma pureToMixed_mixedToPure {m l k : ℕ}
    (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ) :
    pureToMixedMatrix m l k (mixedToPureMatrix m l k Z) = Z := by
  ext a (i | j)
  · simp only [pureToMixedMatrix, mixedToPureMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.neg_mulVec, J_mulVec_J_mulVec, neg_neg]
  · simp [pureToMixedMatrix, mixedToPureMatrix]

private lemma pureToMixedMatrix_symplectic_mul {m l k : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ) :
    pureToMixedMatrix m l k ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) =
      Matrix.of fun a c ↦
        Sum.elim
          (fun i ↦ (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ
              fun b ↦ pureToMixedMatrix m l k X b (Sum.inl i)) a)
          (fun j ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ
              fun b ↦ pureToMixedMatrix m l k X b (Sum.inr j)) a) c := by
  ext a (i | j)
  · simp only [pureToMixedMatrix, Matrix.of_apply, Sum.elim_inl]
    have hcol : (fun b ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) b
        (finSumFinEquiv (Sum.inl i))) =
        g.1 *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i)) := by
      ext b; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hcol2 : (fun b ↦ (-Matrix.J (Fin m) ℝ *ᵥ
        fun b' ↦ X b' (finSumFinEquiv (Sum.inl i))) b) =
        -Matrix.J (Fin m) ℝ *ᵥ fun b ↦ X b (finSumFinEquiv (Sum.inl i)) := rfl
    rw [hcol, hcol2, inv_transpose_mulVec_neg_J_mulVec]
  · simp [pureToMixedMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private def pureToMixedEntryPoly (m l k : ℕ) :
    (Fin m ⊕ Fin m) × (Fin l ⊕ Fin k) → MvPolynomial ((Fin m ⊕ Fin m) × Fin (l + k)) ℝ
  | (a, Sum.inl i) =>
    -∑ b : Fin m ⊕ Fin m,
      MvPolynomial.C (Matrix.J (Fin m) ℝ a b) * MvPolynomial.X (b, finSumFinEquiv (Sum.inl i))
  | (a, Sum.inr j) => MvPolynomial.X (a, finSumFinEquiv (Sum.inr j))

private lemma eval_pureToMixedEntryPoly {m l k : ℕ}
    (X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ) (p : (Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) :
    MvPolynomial.eval (fun q ↦ X q.1 q.2) (pureToMixedEntryPoly m l k p) =
      pureToMixedMatrix m l k X p.1 p.2 := by
  rcases p with ⟨a, i | j⟩
  · simp [pureToMixedEntryPoly, pureToMixedMatrix, Matrix.mulVec, dotProduct]
  · simp [pureToMixedEntryPoly, pureToMixedMatrix]

private def toMixedUpperIdxAux {l k : ℕ} :
    ∀ (c₁ c₂ : Fin l ⊕ Fin k), finSumFinEquiv c₁ < finSumFinEquiv c₂ →
      (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 }
  | Sum.inl i₁, Sum.inr j₂, _ => Sum.inl (i₁, j₂)
  | Sum.inl i₁, Sum.inl i₂, h =>
    Sum.inr <| Sum.inl ⟨(i₁, i₂), by
      have hlt : (finSumFinEquiv (Sum.inl i₁ : Fin l ⊕ Fin k)).1 <
          (finSumFinEquiv (Sum.inl i₂ : Fin l ⊕ Fin k)).1 := h
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
        Fin.val_castAdd, Fin.val_castAdd] at hlt
      exact Fin.mk_lt_mk.mpr hlt⟩
  | Sum.inr j₁, Sum.inr j₂, h =>
    Sum.inr <| Sum.inr ⟨(j₁, j₂), by
      have hlt : (finSumFinEquiv (Sum.inr j₁ : Fin l ⊕ Fin k)).1 <
          (finSumFinEquiv (Sum.inr j₂ : Fin l ⊕ Fin k)).1 := h
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        Fin.val_natAdd, Fin.val_natAdd] at hlt
      exact Fin.mk_lt_mk.mpr (by omega)⟩
  | Sum.inr j₁, Sum.inl i₂, h =>
    False.elim (by
      have hlt : (finSumFinEquiv (Sum.inr j₁ : Fin l ⊕ Fin k)).1 <
          (finSumFinEquiv (Sum.inl i₂ : Fin l ⊕ Fin k)).1 := h
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Fin.val_natAdd, Fin.val_castAdd] at hlt
      omega)

private def toMixedUpperIdx {l k : ℕ}
    (s : { s : Fin (l + k) × Fin (l + k) // s.1 < s.2 }) :
    (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 } :=
  toMixedUpperIdxAux (finSumFinEquiv.symm s.1.1) (finSumFinEquiv.symm s.1.2) (by simpa using s.2)

private lemma mixedToPure_symplecticGram_entry {m l k : ℕ}
    (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ)
    (s : { s : Fin (l + k) × Fin (l + k) // s.1 < s.2 }) :
    ((mixedToPureMatrix m l k Z)ᵀ * Matrix.J (Fin m) ℝ * mixedToPureMatrix m l k Z)
        s.1.1 s.1.2 =
      Sum.elim
        (fun p : Fin l × Fin k ↦
          dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
        (Sum.elim
          (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
            dotProduct (fun a ↦ Z a (Sum.inl p.1.1))
              (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inl p.1.2)))
          (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
            dotProduct (fun a ↦ Z a (Sum.inr q.1.1))
              (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inr q.1.2))))
        (toMixedUpperIdx s) := by
  have hgram : ∀ (X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ) (u v : Fin (l + k)),
      (Xᵀ * Matrix.J (Fin m) ℝ * X) u v =
        dotProduct (fun a ↦ X a u) (Matrix.J (Fin m) ℝ *ᵥ fun b ↦ X b v) := fun X u v ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgram]
  rcases s with ⟨⟨s₁, s₂⟩, hs⟩
  obtain ⟨c₁, rfl⟩ := finSumFinEquiv.surjective s₁
  obtain ⟨c₂, rfl⟩ := finSumFinEquiv.surjective s₂
  have hidx : toMixedUpperIdx ⟨(finSumFinEquiv c₁, finSumFinEquiv c₂), hs⟩ =
      toMixedUpperIdxAux c₁ c₂ hs := by
    simp [toMixedUpperIdx]
  rw [hidx]
  rcases c₁ with i₁ | j₁ <;> rcases c₂ with i₂ | j₂
  · simp only [mixedToPureMatrix, Matrix.of_apply, Equiv.symm_apply_apply, toMixedUpperIdxAux,
      Sum.elim_inr, Sum.elim_inl]
    exact dotProduct_J_mulVec_left_right _ _
  · simp only [mixedToPureMatrix, Matrix.of_apply, Equiv.symm_apply_apply, toMixedUpperIdxAux,
      Sum.elim_inl]
    exact dotProduct_J_mulVec_left_right _ _
  · exfalso
    have hlt : (finSumFinEquiv (Sum.inr j₁ : Fin l ⊕ Fin k)).1 <
        (finSumFinEquiv (Sum.inl i₂ : Fin l ⊕ Fin k)).1 := hs
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Fin.val_natAdd, Fin.val_castAdd] at hlt
    omega
  · simp [mixedToPureMatrix, toMixedUpperIdxAux]

private def mixedGeneratorPoly (m l k : ℕ) :
    (Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 } →
      MvPolynomial ((Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) ℝ :=
  Sum.elim
    (fun p : Fin l × Fin k ↦
      ∑ a : Fin m ⊕ Fin m, MvPolynomial.X (a, Sum.inl p.1) * MvPolynomial.X (a, Sum.inr p.2))
    (Sum.elim
      (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
        ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
          MvPolynomial.C (Matrix.J (Fin m) ℝ a b) *
            MvPolynomial.X (a, Sum.inl p.1.1) * MvPolynomial.X (b, Sum.inl p.1.2))
      (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
        ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
          MvPolynomial.C (Matrix.J (Fin m) ℝ a b) *
            MvPolynomial.X (a, Sum.inr q.1.1) * MvPolynomial.X (b, Sum.inr q.1.2)))

private lemma dotProduct_inv_transpose_mulVec_symplectic {m : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (u v : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct
        (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u)
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v) =
      dotProduct u v := by
  have hinv : (g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1 * g.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  calc dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ *ᵥ u) (g.1 *ᵥ v)
      = dotProduct (g.1 *ᵥ v) (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ *ᵥ u) :=
          dotProduct_comm _ _
    _ = dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1 * g.1) *ᵥ v) u := by
          rw [Matrix.dotProduct_mulVec (g.1 *ᵥ v) ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ,
            ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct u v := by rw [hinv, Matrix.one_mulVec, dotProduct_comm]

/-- **Mixed contragredient–cogredient First Fundamental Theorem for `Sp(2m, ℝ)`**:
a real-valued function `F` on `Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ` is a polynomial function
in the entries of `Z` invariant under the mixed action (acting by `((g⁻¹ : _) : Matrix _ _ ℝ)ᵀ` on
`Sum.inl` columns and by `(g : Matrix _ _ ℝ)` on `Sum.inr` columns) if and only if `F` is a
polynomial in the cross Euclidean dot products `Z_col(inl i) ⬝ᵥ Z_col(inr j)`, the strict
upper-triangular contragredient symplectic pairings `Z_col(inl i₁) ⬝ᵥ (J *ᵥ Z_col(inl i₂))`
(`i₁ < i₂`), and the strict upper-triangular cogredient symplectic pairings
`Z_col(inr j₁) ⬝ᵥ (J *ᵥ Z_col(inr j₂))` (`j₁ < j₂`). -/
theorem exists_mvPolynomial_mixedSymplectic_lt_iff (m l k : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ → ℝ) :
    (∃ Q : MvPolynomial
        ((Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕
          { q : Fin k × Fin k // q.1 < q.2 }) ℝ,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ,
        F Z = MvPolynomial.eval
          (Sum.elim
            (fun p : Fin l × Fin k ↦
              dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
            (Sum.elim
              (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inl p.1.1))
                  (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inl p.1.2)))
              (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
                dotProduct (fun a ↦ Z a (Sum.inr q.1.1))
                  (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inr q.1.2))))) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) ℝ,
      ∀ Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ,
        F Z = MvPolynomial.eval (fun p ↦ Z p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
        (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ),
      F (Matrix.of fun a c ↦
        Sum.elim
          (fun i ↦ (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ
              fun b ↦ Z b (Sum.inl i)) a)
          (fun j ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ
              fun b ↦ Z b (Sum.inr j)) a) c) = F Z) := by
  let mixedEval (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ) :=
    Sum.elim
      (fun p : Fin l × Fin k ↦
        dotProduct (fun a ↦ Z a (Sum.inl p.1)) (fun a ↦ Z a (Sum.inr p.2)))
      (Sum.elim
        (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
          dotProduct (fun a ↦ Z a (Sum.inl p.1.1))
            (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inl p.1.2)))
        (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
          dotProduct (fun a ↦ Z a (Sum.inr q.1.1))
            (Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inr q.1.2))))
  constructor
  · rintro ⟨Q, hQ⟩
    have heval_gen (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ) :
        MvPolynomial.eval (fun p ↦ Z p.1 p.2)
            (MvPolynomial.aeval (mixedGeneratorPoly m l k) Q) =
          MvPolynomial.eval (mixedEval Z) Q := by
      have hcomp : (MvPolynomial.aeval (fun p ↦ Z p.1 p.2)).comp
          (MvPolynomial.aeval (mixedGeneratorPoly m l k)) =
          MvPolynomial.aeval (mixedEval Z) := by
        apply MvPolynomial.algHom_ext
        rintro (⟨i, j⟩ | ⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩)
        · simp [MvPolynomial.aeval_eq_eval, mixedGeneratorPoly, mixedEval, dotProduct]
        · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
            MvPolynomial.aeval_eq_eval, mixedGeneratorPoly, mixedEval, Sum.elim_inr, Sum.elim_inl,
            map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
            MvPolynomial.aeval_eq_eval, mixedGeneratorPoly, mixedEval, Sum.elim_inr,
            map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp Q
    refine ⟨⟨MvPolynomial.aeval (mixedGeneratorPoly m l k) Q,
      fun Z ↦ (hQ Z).trans (heval_gen Z).symm⟩, fun g Z ↦ ?_⟩
    rw [hQ, hQ]
    refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext ?_)
    rintro (⟨i, j⟩ | ⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩)
    · simp only [Sum.elim_inl, Matrix.of_apply]
      exact dotProduct_inv_transpose_mulVec_symplectic g _ _
    · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.of_apply]
      change dotProduct (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ *ᵥ fun b ↦ Z b (Sum.inl i₁))
          (Matrix.J (Fin m) ℝ *ᵥ
            (((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1)ᵀ *ᵥ fun b ↦ Z b (Sum.inl i₂))) = _
      rw [J_mulVec_symplecticGroup_inv_transpose_mulVec]
      exact dotProduct_inv_transpose_mulVec_symplectic g _ _
    · simp only [Sum.elim_inr, Matrix.of_apply]
      exact dotProduct_J_mulVec_symplectic g _ _
  · rintro ⟨⟨P, hP⟩, hinv⟩
    let F_pure : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ → ℝ :=
      fun X ↦ F (pureToMixedMatrix m l k X)
    have hF_pure_poly : ∃ P₀ : MvPolynomial ((Fin m ⊕ Fin m) × Fin (l + k)) ℝ,
        ∀ X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ,
          F_pure X = MvPolynomial.eval (fun q ↦ X q.1 q.2) P₀ := by
      refine ⟨MvPolynomial.aeval (pureToMixedEntryPoly m l k) P, fun X ↦ ?_⟩
      have hcomp : (MvPolynomial.aeval (fun q ↦ X q.1 q.2)).comp
          (MvPolynomial.aeval (pureToMixedEntryPoly m l k)) =
          MvPolynomial.aeval (fun p ↦ pureToMixedMatrix m l k X p.1 p.2) := by
        apply MvPolynomial.algHom_ext; intro p
        simpa [MvPolynomial.aeval_eq_eval] using eval_pureToMixedEntryPoly X p
      rw [show F_pure X = MvPolynomial.eval (fun p ↦ pureToMixedMatrix m l k X p.1 p.2) P from
        hP (pureToMixedMatrix m l k X)]
      simpa [MvPolynomial.aeval_eq_eval] using (AlgHom.congr_fun hcomp P).symm
    have hF_pure_inv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
        (X : Matrix (Fin m ⊕ Fin m) (Fin (l + k)) ℝ),
        F_pure ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F_pure X := fun g X ↦ by
      dsimp only [F_pure]
      rw [pureToMixedMatrix_symplectic_mul]
      exact hinv g (pureToMixedMatrix m l k X)
    obtain ⟨Q₀, hQ₀⟩ :=
      (exists_mvPolynomial_symplecticGram_lt_iff m (l + k) F_pure).mpr ⟨hF_pure_poly, hF_pure_inv⟩
    refine ⟨MvPolynomial.rename toMixedUpperIdx Q₀, fun Z ↦ ?_⟩
    have hFZ : F Z = F_pure (mixedToPureMatrix m l k Z) := by
      dsimp only [F_pure]; rw [pureToMixed_mixedToPure]
    rw [hFZ, hQ₀ (mixedToPureMatrix m l k Z), MvPolynomial.eval_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval f Q₀)
      (funext fun s ↦ mixedToPure_symplecticGram_entry Z s)

end MixedSymplecticFFT

/-! ### 3. Mixed Symplectic Bracket, Multilinear Pairings, and Sharpness -/

section MixedSymplecticPairing

/-- The mixed contragredient–cogredient symplectic bracket on `(Fin m ⊕ Fin m) → ℝ`, equal to the
Euclidean dot product `dotProduct x y` when one slot lies in `Fin l` and the other in `Fin k`, and
to the standard symplectic pairing `dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)` when both slots lie in
`Fin l` or both lie in `Fin k`. -/
def mixedSymplecticBracket (m : ℕ) {l k : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) : ℝ :=
  match s₁, s₂ with
  | Sum.inl _, Sum.inr _ => dotProduct x y
  | Sum.inr _, Sum.inl _ => dotProduct x y
  | Sum.inl _, Sum.inl _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)
  | Sum.inr _, Sum.inr _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)

/-- Definitional expansion of `Matrix.mixedSymplecticBracket`. -/
theorem mixedSymplecticBracket_def (m : ℕ) {l k : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ x s₂ y =
      match s₁, s₂ with
      | Sum.inl _, Sum.inr _ => dotProduct x y
      | Sum.inr _, Sum.inl _ => dotProduct x y
      | Sum.inl _, Sum.inl _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y)
      | Sum.inr _, Sum.inr _ => dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inl i, Sum.inr j)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inr (m : ℕ) {l k : ℕ} (i : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (j : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inl i) x (Sum.inr j) y = dotProduct x y := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inr j, Sum.inl i)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inl (m : ℕ) {l k : ℕ} (j : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (i : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inr j) x (Sum.inl i) y = dotProduct x y := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inl i₁, Sum.inl i₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inl_inl (m : ℕ) {l k : ℕ} (i₁ : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (i₂ : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inl i₁ : Fin l ⊕ Fin k) x
        (Sum.inl i₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

/-- Evaluation of `Matrix.mixedSymplecticBracket` on `(Sum.inr j₁, Sum.inr j₂)`. -/
@[simp, grind =]
theorem mixedSymplecticBracket_inr_inr (m : ℕ) {l k : ℕ} (j₁ : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (j₂ : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m (Sum.inr j₁ : Fin l ⊕ Fin k) x
        (Sum.inr j₂ : Fin l ⊕ Fin k) y =
      dotProduct x (Matrix.J (Fin m) ℝ *ᵥ y) := by rfl

private lemma mixedSymplecticBracket_add_left (m : ℕ) {l k : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (x₁ x₂ y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ (x₁ + x₂) s₂ y =
      mixedSymplecticBracket m s₁ x₁ s₂ y + mixedSymplecticBracket m s₁ x₂ s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> simp [add_dotProduct]

private lemma mixedSymplecticBracket_add_right (m : ℕ) {l k : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (x y₁ y₂ : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ x s₂ (y₁ + y₂) =
      mixedSymplecticBracket m s₁ x s₂ y₁ + mixedSymplecticBracket m s₁ x s₂ y₂ := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;>
    simp only [mixedSymplecticBracket_inl_inl, mixedSymplecticBracket_inl_inr,
      mixedSymplecticBracket_inr_inl, mixedSymplecticBracket_inr_inr,
      Matrix.mulVec_add, dotProduct_add]

private lemma mixedSymplecticBracket_smul_left (m : ℕ) {l k : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (c : ℝ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ (c • x) s₂ y = c * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> simp [smul_dotProduct, smul_eq_mul]

private lemma mixedSymplecticBracket_smul_right (m : ℕ) {l k : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (c : ℝ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁ x s₂ (c • y) = c * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;>
    simp only [mixedSymplecticBracket_inl_inl, mixedSymplecticBracket_inl_inr,
      mixedSymplecticBracket_inr_inl, mixedSymplecticBracket_inr_inr,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Mixed contragredient–cogredient complete-pairing multilinear functional on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` indexed by `(p : ℕ)`, `h : 2 * p = l + k`, and
`σ : Equiv.Perm (Fin (2 * p))`. -/
def mixedSymplecticPairingMultilinear (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  ({ toFun := fun v : Fin (2 * p) → (Fin m ⊕ Fin m) → ℝ ↦
       ∏ r : Fin p,
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
           (v (σ ⟨2 * r.1, by omega⟩))
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
           (v (σ ⟨2 * r.1 + 1, by omega⟩))
     map_update_add' := fun {_} v i x y ↦ by
       let B : Fin p → ((Fin m ⊕ Fin m) → ℝ) → ((Fin m ⊕ Fin m) → ℝ) → ℝ := fun r u w ↦
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)) u
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩)) w
       change (∏ r : Fin p, B r _ _) = (∏ r : Fin p, B r _ _) + (∏ r : Fin p, B r _ _)
       rw [prod_pair_update B, prod_pair_update B, prod_pair_update B]
       split_ifs <;>
         simp only [B, mixedSymplecticBracket_add_left, mixedSymplecticBracket_add_right] <;> ring
     map_update_smul' := fun {_} v i c x ↦ by
       let B : Fin p → ((Fin m ⊕ Fin m) → ℝ) → ((Fin m ⊕ Fin m) → ℝ) → ℝ := fun r u w ↦
         mixedSymplecticBracket m
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)) u
           ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩)) w
       change (∏ r : Fin p, B r _ _) = c • (∏ r : Fin p, B r _ _)
       rw [prod_pair_update B, prod_pair_update B]
       split_ifs <;>
         simp only [B, mixedSymplecticBracket_smul_left, mixedSymplecticBracket_smul_right,
           smul_eq_mul] <;> ring } :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * p) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ).domDomCongr
      ((finCongr h).trans finSumFinEquiv.symm)

/-- Definitional expansion of `Matrix.mixedSymplecticPairingMultilinear`. -/
theorem mixedSymplecticPairingMultilinear_def (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ z =
      ∏ r : Fin p,
        mixedSymplecticBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))) := by rfl

/-- Evaluation formula for `Matrix.mixedSymplecticPairingMultilinear`. -/
@[simp, grind =]
theorem mixedSymplecticPairingMultilinear_apply (m l k p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ z =
      ∏ r : Fin p,
        mixedSymplecticBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))) := by rfl

/-- The set of mixed contragredient–cogredient complete-pairing multilinear forms on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ`. -/
def mixedSymplecticPairingSet (m l k : ℕ) :
    Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :=
  { T | ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
    T = mixedSymplecticPairingMultilinear m l k p h σ }

/-- Definitional expansion of `Matrix.mixedSymplecticPairingSet`. -/
theorem mixedSymplecticPairingSet_def (m l k : ℕ) :
    mixedSymplecticPairingSet m l k =
      { T | ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
        T = mixedSymplecticPairingMultilinear m l k p h σ } := by rfl

/-- Every `Matrix.mixedSymplecticPairingMultilinear` belongs to
`Matrix.mixedSymplecticPairingSet`. -/
@[simp]
theorem mixedSymplecticPairingMultilinear_mem_mixedSymplecticPairingSet
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))) :
    mixedSymplecticPairingMultilinear m l k p h σ ∈ mixedSymplecticPairingSet m l k :=
  ⟨p, h, σ, rfl⟩

/-- Characterization of membership in `Matrix.mixedSymplecticPairingSet` by pointwise evaluation. -/
theorem mem_mixedSymplecticPairingSet_iff (m l k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ mixedSymplecticPairingSet m l k ↔
      ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
        ∀ z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ,
          T z = ∏ r : Fin p,
            mixedSymplecticBracket m
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)))
              ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
              (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))) := by
  rw [mixedSymplecticPairingSet_def]
  exact ⟨fun ⟨p, h, σ, hT⟩ ↦ ⟨p, h, σ, fun z ↦ by rw [hT]; rfl⟩,
    fun ⟨p, h, σ, hz⟩ ↦ ⟨p, h, σ, MultilinearMap.ext hz⟩⟩

/-- Invariance of `Matrix.mixedSymplecticBracket` under the mixed contragredient–cogredient action
of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mixedSymplecticBracket_mixedSymplectic_invariant (m : ℕ) {l k : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (s₁ s₂ : Fin l ⊕ Fin k)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticBracket m s₁
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₁)
        s₂
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₂) =
      mixedSymplecticBracket m s₁ (z s₁) s₂ (z s₂) := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
  · simp only [mixedSymplecticBracket_inl_inl, Sum.elim_inl]
    rw [J_mulVec_symplecticGroup_inv_transpose_mulVec]
    exact dotProduct_inv_transpose_mulVec_symplectic g _ _
  · simp only [mixedSymplecticBracket_inl_inr, Sum.elim_inl, Sum.elim_inr]
    exact dotProduct_inv_transpose_mulVec_symplectic g _ _
  · simp only [mixedSymplecticBracket_inr_inl, Sum.elim_inr, Sum.elim_inl]
    rw [dotProduct_comm, dotProduct_inv_transpose_mulVec_symplectic, dotProduct_comm]
  · simp only [mixedSymplecticBracket_inr_inr, Sum.elim_inr]
    exact dotProduct_J_mulVec_symplectic g _ _

/-- Every `Matrix.mixedSymplecticPairingMultilinear` is invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mixedSymplecticPairingMultilinear_mixedSymplectic_invariant
    (m l k p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p)))
    (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPairingMultilinear m l k p h σ
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) =
      mixedSymplecticPairingMultilinear m l k p h σ z := by
  simp only [mixedSymplecticPairingMultilinear_apply]
  exact Finset.prod_congr rfl fun r _ ↦ mixedSymplecticBracket_mixedSymplectic_invariant m g _ _ z

/-- When `l + k` is odd, `Matrix.mixedSymplecticPairingSet m l k` is empty. -/
theorem mixedSymplecticPairingSet_eq_empty_of_odd {m l k : ℕ} (hodd : Odd (l + k)) :
    mixedSymplecticPairingSet m l k = ∅ := by
  ext T
  simp only [mixedSymplecticPairingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, -⟩; obtain ⟨r, hr⟩ := hodd; omega

/-- **Odd-degree vanishing for mixed symplectic invariants**: when `Odd (l + k)`, every
multilinear form on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ` vanishes identically. -/
theorem multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant {m l k : ℕ}
    (hodd : Odd (l + k))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ)
    (hinv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ),
      T (Sum.elim
        (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
        (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) = T z) :
    T = 0 := by
  ext z
  have hneg_inv : (negOneSymplectic m)⁻¹ = negOneSymplectic m := by
    apply inv_eq_of_mul_eq_one_right; ext a b; simp [negOneSymplectic]
  have h1 := hinv (negOneSymplectic m) z
  have hvec : Sum.elim
      (fun i : Fin l ↦ (((negOneSymplectic m)⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
      (fun j : Fin k ↦ (negOneSymplectic m :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) =
      fun s : Fin l ⊕ Fin k ↦ (-1 : ℝ) • z s := by
    rw [hneg_inv]
    ext (i | j) a <;> simp [negOneSymplectic, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hvec, MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hodd.neg_one_pow, neg_one_smul] at h1
  rw [zero_apply]; linarith

private def twistLin (m l k : ℕ) :
    Fin l ⊕ Fin k → (((Fin m ⊕ Fin m) → ℝ) →ₗ[ℝ] ((Fin m ⊕ Fin m) → ℝ))
  | Sum.inl _ => Matrix.mulVecLin (Matrix.J (Fin m) ℝ)
  | Sum.inr _ => LinearMap.id

private def invTwistLin (m l k : ℕ) :
    Fin l ⊕ Fin k → (((Fin m ⊕ Fin m) → ℝ) →ₗ[ℝ] ((Fin m ⊕ Fin m) → ℝ))
  | Sum.inl _ => Matrix.mulVecLin (-Matrix.J (Fin m) ℝ)
  | Sum.inr _ => LinearMap.id

private lemma invTwistLin_twistLin {m l k : ℕ} (s : Fin l ⊕ Fin k) (x : (Fin m ⊕ Fin m) → ℝ) :
    invTwistLin m l k s (twistLin m l k s x) = x := by
  rcases s with i | j
  · simp only [invTwistLin, twistLin, Matrix.mulVecLin_apply, Matrix.neg_mulVec,
      J_mulVec_J_mulVec, neg_neg]
  · rfl

private def mixedPairSign {l k : ℕ} : Fin l ⊕ Fin k → Fin l ⊕ Fin k → ℝ
  | Sum.inr _, Sum.inl _ => -1
  | _, _ => 1

private lemma dotProduct_twistLin_J_mulVec {m l k : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (x y : (Fin m ⊕ Fin m) → ℝ) :
    dotProduct (twistLin m l k s₁ x) (Matrix.J (Fin m) ℝ *ᵥ twistLin m l k s₂ y) =
      mixedPairSign s₁ s₂ * mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
  · simp only [twistLin, Matrix.mulVecLin_apply, mixedPairSign, one_mul,
      mixedSymplecticBracket_inl_inl]
    exact dotProduct_J_mulVec_left_right _ _
  · simp only [twistLin, Matrix.mulVecLin_apply, LinearMap.id_coe, id_eq, mixedPairSign,
      one_mul, mixedSymplecticBracket_inl_inr]
    exact dotProduct_J_mulVec_left_right _ _
  · simp only [twistLin, LinearMap.id_coe, id_eq, Matrix.mulVecLin_apply, mixedPairSign,
      neg_one_mul, mixedSymplecticBracket_inr_inl, J_mulVec_J_mulVec, dotProduct_neg]
  · simp [twistLin, mixedPairSign]

/-- **Mixed contragredient–cogredient multilinear pairing theorem for `Sp(2m, ℝ)`**:
for all `m l k : ℕ`, a multilinear form `T` on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ` belongs to
`Submodule.span ℝ (mixedSymplecticPairingSet m l k)` if and only if `T` is invariant under the
mixed contragredient–cogredient action of `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem multilinearMap_mem_span_mixedSymplecticPairingSet_iff (m l k : ℕ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
    T ∈ Submodule.span ℝ (mixedSymplecticPairingSet m l k) ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ),
        T (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j))) = T z := by
  classical
  constructor
  · intro hT g z
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hT
    rintro _ ⟨p, h, σ, rfl⟩
    exact mixedSymplecticPairingMultilinear_mixedSymplectic_invariant m l k p h σ g z
  · intro hinv
    by_cases hodd : Odd (l + k)
    · rw [multilinearMap_eq_zero_of_odd_of_mixedSymplectic_invariant hodd T hinv]
      exact zero_mem _
    · obtain ⟨p, hp⟩ := Nat.not_odd_iff_even.mp hodd
      have h2p : 2 * p = l + k := by omega
      let e : Fin (2 * p) ≃ Fin l ⊕ Fin k := (finCongr h2p).trans finSumFinEquiv.symm
      let T_pure : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * p) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
        (T.compLinearMap (invTwistLin m l k)).domDomCongr e.symm
      have hT_pure_inv : ∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
          (v : Fin (2 * p) → (Fin m ⊕ Fin m) → ℝ),
          T_pure (fun r ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v r) =
            T_pure v := fun g v ↦ by
        simp only [T_pure, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
        have harg : (fun s : Fin l ⊕ Fin k ↦
            invTwistLin m l k s
              ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v (e.symm s))) =
            Sum.elim
              (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
                Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ
                  invTwistLin m l k (Sum.inl i) (v (e.symm (Sum.inl i))))
              (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ
                  invTwistLin m l k (Sum.inr j) (v (e.symm (Sum.inr j)))) := by
          ext (i | j) a
          · simp only [invTwistLin, Matrix.mulVecLin_apply, Sum.elim_inl]
            exact (congrFun (inv_transpose_mulVec_neg_J_mulVec g (v (e.symm (Sum.inl i)))) a).symm
          · rfl
        rw [harg]
        exact hinv g (fun s ↦ invTwistLin m l k s (v (e.symm s)))
      have hT_pure_mem :
          T_pure ∈ Submodule.span ℝ (Set.range (symplecticPairingMultilinear m p)) :=
        (multilinearMap_mem_span_symplecticPairingMultilinear_iff m p T_pure).mpr hT_pure_inv
      let pull (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * p) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :
          MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
        (M.domDomCongr e).compLinearMap (twistLin m l k)
      have hpull_T : pull T_pure = T := by
        ext z
        simp only [pull, T_pure, MultilinearMap.compLinearMap_apply,
          MultilinearMap.domDomCongr_apply]
        congr 1; ext s; simp [invTwistLin_twistLin]
      rw [← hpull_T]
      refine Submodule.span_induction ?_
        (by rw [show pull 0 = 0 by ext; simp [pull]]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by
          rw [show pull (x + y) = pull x + pull y by ext; simp [pull]]; exact add_mem hx hy)
        (fun c x _ hx ↦ by
          rw [show pull (c • x) = c • pull x by ext; simp [pull]]
          exact Submodule.smul_mem _ c hx) hT_pure_mem
      rintro _ ⟨σ, rfl⟩
      let sgn : ℝ :=
        ∏ r : Fin p, mixedPairSign (e (σ ⟨2 * r.1, by omega⟩)) (e (σ ⟨2 * r.1 + 1, by omega⟩))
      have hgen : pull (symplecticPairingMultilinear m p σ) =
          sgn • mixedSymplecticPairingMultilinear m l k p h2p σ := by
        ext z
        simp only [pull, MultilinearMap.compLinearMap_apply, MultilinearMap.domDomCongr_apply,
          symplecticPairingMultilinear_apply, smul_apply, smul_eq_mul,
          mixedSymplecticPairingMultilinear_apply]
        simp_rw [dotProduct_twistLin_J_mulVec, Finset.prod_mul_distrib, sgn]
        rfl
      rw [hgen]
      exact Submodule.smul_mem _ sgn (Submodule.subset_span ⟨p, h2p, σ, rfl⟩)

/-- **Sharpness witness (mixed vs. pure cogredient symplectic invariance)**: for `m = 1, l = 1,
k = 1`, the Euclidean bilinear pairing `z ↦ dotProduct (z (Sum.inl 0)) (z (Sum.inr 0))` on
`Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ` is nonzero and invariant under the mixed
contragredient–cogredient action of `Matrix.symplecticGroup (Fin 1) ℝ`, yet it is not invariant
under the pure cogredient diagonal action `z ↦ fun s ↦ (g : Matrix _ _ ℝ) *ᵥ z s`. -/
theorem exists_mixedSymplectic_not_cogredient_invariant :
    ∃ T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ Fin 1 ↦ (Fin 1 ⊕ Fin 1) → ℝ) ℝ,
      (∀ z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ,
        T z = dotProduct (z (Sum.inl 0)) (z (Sum.inr 0))) ∧
      T ≠ 0 ∧
      (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
        T (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ) :
            Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z (Sum.inr j))) = T z) ∧
      ¬ (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
        T (fun s ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z s) = T z) := by
  let T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ⊕ Fin 1 ↦ (Fin 1 ⊕ Fin 1) → ℝ) ℝ :=
    mixedSymplecticPairingMultilinear 1 1 1 1 rfl 1
  have hT_eval : ∀ z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ,
      T z = dotProduct (z (Sum.inl 0)) (z (Sum.inr 0)) := fun z ↦ by
    simp only [T, mixedSymplecticPairingMultilinear_apply, Fin.prod_univ_one, Fin.val_zero,
      mul_zero, zero_add, Equiv.Perm.coe_one, id_eq, Function.comp_apply, finCongr_apply]
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
    have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
    change mixedSymplecticBracket 1 (finSumFinEquiv.symm (0 : Fin (1 + 1)))
        (z (finSumFinEquiv.symm (0 : Fin (1 + 1)))) (finSumFinEquiv.symm (1 : Fin (1 + 1)))
        (z (finSumFinEquiv.symm (1 : Fin (1 + 1)))) = _
    rw [h0, h1, mixedSymplecticBracket_inl_inr]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    let z₀ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ := fun _ ↦ Pi.single (Sum.inl 0) 1
    have hev : T z₀ = 0 := by simpa using congrArg (fun M ↦ M z₀) h0
    rw [hT_eval] at hev; simp [z₀] at hev
  have hnot_cog : ¬ ∀ (g : Matrix.symplecticGroup (Fin 1) ℝ)
      (z : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
      T (fun s ↦ (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ z s) = T z := by
    intro hcog
    let g : Matrix.symplecticGroup (Fin 1) ℝ :=
      ⟨Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2⁻¹ : ℝ) • 1), by
        rw [SymplecticGroup.fromBlocks_mem_iff]; simp⟩
    let z₀ : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ :=
      fun _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
    have h := hcog g z₀
    rw [hT_eval, hT_eval] at h
    simp [g, z₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] at h
    norm_num at h
  exact ⟨T, hT_eval, hT_ne,
    mixedSymplecticPairingMultilinear_mixedSymplectic_invariant 1 1 1 1 rfl 1, hnot_cog⟩

end MixedSymplecticPairing

end Matrix
