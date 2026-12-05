module

public import Mathlib.Algebra.Polynomial.BigOperators
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.LanglandsDualTransfer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Satake Torus Cosection, Even/Odd Base-Change Polynomials, and Sharpness

Explicit Satake torus cosection $c_n : (C^\times)^{\lfloor n/2 \rfloor} \to \mathrm{GL}_n(C)$ for
quasi-split unramified unitary groups $U(n)$, diagonal eigenvalue spectrum of the unramified base
change $\mathrm{BC}_n(c_n(\alpha)) = c_n(\alpha)\,\theta_n(c_n(\alpha))$ in even ($n = 2r$) and odd
($n = 2r + 1$) ranks, exact reverse characteristic polynomial factorizations
\[
  \det\bigl(I_{2r} - X\,\mathrm{BC}_{2r}(c_{2r}(\alpha))\bigr)
  = \prod_{k=0}^{r-1} \bigl(1 - (\alpha_k + \alpha_k^{-1}) X + X^2\bigr),
\]
\[
  \det\bigl(I_{2r+1} - X\,\mathrm{BC}_{2r+1}(c_{2r+1}(\alpha))\bigr)
  = (1 - X) \prod_{k=0}^{r-1} \bigl(1 - (\alpha_k + \alpha_k^{-1}) X + X^2\bigr),
\]
hyperoctahedral relative Weyl group invariance under coordinate inversions and permutations,
concrete witnesses in ranks $n = 1, 2, 3, 4$ over $\mathbb{Z}$ and $\mathbb{Q}$, and sharpness
counterexamples (Cartier 1979, §3.9, Goldberg 1994, §§1--2).

## Main declarations

- `UnramifiedUnitarySatake.SatakeBaseChange.satakeCosection`,
  `UnramifiedUnitarySatake.SatakeBaseChange.satakeCosectionHom`,
  `UnramifiedUnitarySatake.SatakeBaseChange.satakeBaseChangeDiag`:
  Satake torus embedding $c_n(\alpha)$ and diagonal spectrum $(\alpha_k, 1, \alpha_k^{-1})$ of
  $\mathrm{BC}_n(c_n(\alpha))$.
- `UnramifiedUnitarySatake.SatakeBaseChange.revCharpoly`,
  `UnramifiedUnitarySatake.SatakeBaseChange.satakeCosectionEven`,
  `UnramifiedUnitarySatake.SatakeBaseChange.satakeCosectionOdd`,
  `UnramifiedUnitarySatake.SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosectionEven`,
  `UnramifiedUnitarySatake.SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosectionOdd`:
  reverse characteristic polynomial $\det(I_n - X M)$ and exact quadratic-factor decompositions in
  even and odd rank.
- `UnramifiedUnitarySatake.SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosection_update_inv`,
  `UnramifiedUnitarySatake.SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosection_comp_perm`,
  `UnramifiedUnitarySatake.SatakeBaseChange.isTwistedConj_satakeCosection_two_inv`:
  relative Weyl invariance and $\theta_2$-twisted conjugacy of $c_2(\alpha)$ and $c_2(\alpha^{-1})$.
- Concrete rank $1, 2, 3, 4$ witnesses over $\mathbb{Z}$ and $\mathbb{Q}$ and sharpness theorems
  `not_twistedConj_invariant_trace_rat`, `satake_baseChange_noninjective_up_to_conj`, and
  `satake_nonTwistedConj_and_selfReciprocal_obstruction`.

## References

* P. Cartier, *Representations of $\mathfrak{p}$-adic groups: a survey*, Proc. Sympos. Pure Math.,
  vol. 33, part 1, Amer. Math. Soc., 1979, pp. 111--155, §3.9.
* D. Goldberg, *Some results on reducibility for unitary groups and local Asai $L$-functions*,
  J. Reine Angew. Math. **448** (1994), 65--95, §§1--2.
-/

@[expose] public section

open Matrix Polynomial
open UnramifiedUnitarySatake.LanglandsDualTransfer

namespace UnramifiedUnitarySatake.SatakeBaseChange

/-! ### 1. Satake torus cosection $c_n(\alpha)$ and diagonal base-change spectrum -/

/-- Diagonal unit tuple of the Satake cosection `c_n(α)`: places `α ⟨i, hi⟩` for `i < n / 2` and
`1` for `i ≥ n / 2`. -/
def satakeCosectionDiag (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (i : Fin n) : Cˣ :=
  if hi : (i : ℕ) < n / 2 then α ⟨i, hi⟩ else 1

/-- Satake torus cosection $c_n : (C^\times)^{\lfloor n/2 \rfloor} \to \mathrm{GL}_n(C)$
embedding an unramified unitary Satake parameter `α : Fin (n / 2) → Cˣ` as
`diag(α_0, …, α_{r-1}, 1, …, 1)` (Cartier 1979, §3.9). -/
def satakeCosection (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) : Matrix.GeneralLinearGroup (Fin n) C :=
  TauCeti.diagGL (satakeCosectionDiag n α)

/-- Underlying matrix of `satakeCosection n α`. -/
@[simp] theorem val_satakeCosection (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    (satakeCosection n α).val = Matrix.diagonal (fun i ↦ (satakeCosectionDiag n α i : C)) :=
  TauCeti.diagGL_coe (satakeCosectionDiag n α)

/-- `satakeCosection n` maps the trivial parameter `1` to `1`. -/
@[simp] theorem satakeCosection_one (n : ℕ) (C : Type*) [CommRing C] :
    satakeCosection n (1 : Fin (n / 2) → Cˣ) = 1 := by
  have hdiag : satakeCosectionDiag n (1 : Fin (n / 2) → Cˣ) = 1 :=
    funext fun _ ↦ by simp [satakeCosectionDiag]
  rw [satakeCosection, hdiag, map_one]

/-- `satakeCosection n` is a multiplicative homomorphism in `α`. -/
theorem satakeCosection_mul (n : ℕ) {C : Type*} [CommRing C] (α β : Fin (n / 2) → Cˣ) :
    satakeCosection n (α * β) = satakeCosection n α * satakeCosection n β := by
  have hdiag : satakeCosectionDiag n (α * β) =
      satakeCosectionDiag n α * satakeCosectionDiag n β := by
    funext i
    by_cases hi : (i : ℕ) < n / 2
    · simp [satakeCosectionDiag, hi]
    · simp [satakeCosectionDiag, hi]
  rw [satakeCosection, satakeCosection, satakeCosection, hdiag, map_mul]

/-- `satakeCosection n` bundled as a group homomorphism `(Fin (n / 2) → Cˣ) →* GL_n(C)`. -/
def satakeCosectionHom (n : ℕ) (C : Type*) [CommRing C] :
    (Fin (n / 2) → Cˣ) →* Matrix.GeneralLinearGroup (Fin n) C where
  toFun := satakeCosection n
  map_one' := satakeCosection_one n C
  map_mul' := satakeCosection_mul n

/-- `satakeCosection n` is injective on `Fin (n / 2) → Cˣ`. -/
theorem satakeCosection_injective (n : ℕ) (C : Type*) [CommRing C] :
    Function.Injective (satakeCosection n (C := C)) := by
  intro α β h
  have hd := TauCeti.diagGL_injective h
  funext k
  have hk : k.1 < n := Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)
  simpa [satakeCosectionDiag, k.2] using congrFun hd ⟨k.1, hk⟩

/-- Diagonal unit tuple of `baseChangeGL (satakeCosection n α)`. -/
def satakeBaseChangeDiag (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (i : Fin n) : Cˣ :=
  satakeCosectionDiag n α i * (satakeCosectionDiag n α (Fin.rev i))⁻¹

/-- `baseChangeGL (satakeCosection n α)` equals `diagGL (satakeBaseChangeDiag n α)`. -/
theorem baseChangeGL_satakeCosection_eq_diagGL (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    baseChangeGL (satakeCosection n α) = TauCeti.diagGL (satakeBaseChangeDiag n α) := by
  rw [baseChangeGL_def, satakeCosection, outerTheta_diagGL, ← map_mul]
  rfl

/-- Underlying matrix of `baseChangeGL (satakeCosection n α)`. -/
theorem val_baseChangeGL_satakeCosection (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    (baseChangeGL (satakeCosection n α)).val =
      Matrix.diagonal (fun i ↦ (satakeBaseChangeDiag n α i : C)) := by
  rw [baseChangeGL_satakeCosection_eq_diagGL, TauCeti.diagGL_coe]

/-- On the lower half `i = k < n / 2`, `satakeBaseChangeDiag n α` evaluates to `α k`. -/
@[simp] theorem satakeBaseChangeDiag_castLE (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    satakeBaseChangeDiag n α (Fin.castLE (Nat.div_le_self n 2) k) = α k := by
  have hleft : satakeCosectionDiag n α (Fin.castLE (Nat.div_le_self n 2) k) = α k := by
    unfold satakeCosectionDiag
    split_ifs with h
    · rfl
    · exact False.elim (h k.2)
  have hright : satakeCosectionDiag n α (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)) = 1 := by
    unfold satakeCosectionDiag
    split_ifs with h
    · exfalso
      rw [Fin.val_rev, Fin.val_castLE] at h
      have hk2 : (k : ℕ) < n / 2 := k.2
      omega
    · rfl
  rw [satakeBaseChangeDiag, hleft, hright, inv_one, mul_one]

/-- On the reversed upper half `i = Fin.rev k` (`k < n / 2`), the entry equals `(α k)⁻¹`. -/
@[simp] theorem satakeBaseChangeDiag_rev_castLE (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    satakeBaseChangeDiag n α (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)) = (α k)⁻¹ := by
  have hleft : satakeCosectionDiag n α (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)) = 1 := by
    unfold satakeCosectionDiag
    split_ifs with h
    · exfalso
      rw [Fin.val_rev, Fin.val_castLE] at h
      have hk2 : (k : ℕ) < n / 2 := k.2
      omega
    · rfl
  have hright : satakeCosectionDiag n α (Fin.castLE (Nat.div_le_self n 2) k) = α k := by
    unfold satakeCosectionDiag
    split_ifs with h
    · rfl
    · exact False.elim (h k.2)
  rw [satakeBaseChangeDiag, Fin.rev_rev, hleft, hright, one_mul]

/-- At the middle index `i = r` in odd rank `n = 2 * r + 1`, `satakeBaseChangeDiag` equals `1`. -/
@[simp] theorem satakeBaseChangeDiag_odd_mid (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin ((2 * r + 1) / 2) → Cˣ) :
    satakeBaseChangeDiag (2 * r + 1) α ⟨r, by omega⟩ = 1 := by
  have hmid : satakeCosectionDiag (2 * r + 1) α ⟨r, by omega⟩ = 1 := by
    unfold satakeCosectionDiag
    split_ifs with h
    · exfalso
      dsimp only at h
      omega
    · rfl
  have hrev_eq : Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
    ext
    rw [Fin.val_rev]
    dsimp only
    omega
  rw [satakeBaseChangeDiag, hrev_eq, hmid, inv_one, mul_one]

/-- Explicit entry `α k` of `baseChangeGL (satakeCosection n α)` at `(k, k)` (`k < n / 2`). -/
theorem baseChangeGL_satakeCosection_apply_left (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    (baseChangeGL (satakeCosection n α)).val
        (Fin.castLE (Nat.div_le_self n 2) k) (Fin.castLE (Nat.div_le_self n 2) k) = (α k : C) := by
  rw [val_baseChangeGL_satakeCosection, Matrix.diagonal_apply_eq, satakeBaseChangeDiag_castLE]

/-- Explicit matrix entry `(α k)⁻¹` of `baseChangeGL (satakeCosection n α)` at `(rev k, rev k)`. -/
theorem baseChangeGL_satakeCosection_apply_rev (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (k : Fin (n / 2)) :
    (baseChangeGL (satakeCosection n α)).val
        (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k))
        (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)) = (((α k)⁻¹ : Cˣ) : C) := by
  rw [val_baseChangeGL_satakeCosection, Matrix.diagonal_apply_eq, satakeBaseChangeDiag_rev_castLE]

/-- Explicit middle entry `1` of `baseChangeGL (satakeCosection (2 * r + 1) α)` at `(r, r)`. -/
theorem baseChangeGL_satakeCosection_apply_mid (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin ((2 * r + 1) / 2) → Cˣ) :
    (baseChangeGL (satakeCosection (2 * r + 1) α)).val ⟨r, by omega⟩ ⟨r, by omega⟩ = 1 := by
  rw [val_baseChangeGL_satakeCosection, Matrix.diagonal_apply_eq, satakeBaseChangeDiag_odd_mid,
    Units.val_one]

/-- Off-diagonal entries of `baseChangeGL (satakeCosection n α)` vanish. -/
theorem baseChangeGL_satakeCosection_apply_ne (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) {i j : Fin n} (hij : i ≠ j) :
    (baseChangeGL (satakeCosection n α)).val i j = 0 := by
  rw [val_baseChangeGL_satakeCosection, Matrix.diagonal_apply_ne _ hij]

/-- `baseChangeGL (satakeCosection n α)` is strictly fixed by `outerTheta n`. -/
@[simp] theorem outerTheta_baseChangeGL_satakeCosection (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    outerTheta n (baseChangeGL (satakeCosection n α)) = baseChangeGL (satakeCosection n α) := by
  apply outerTheta_baseChangeGL_of_commute
  rw [satakeCosection, outerTheta_diagGL]
  exact (Commute.all _ _).map TauCeti.diagGL

/-! ### 2. Reverse characteristic polynomial and even/odd Satake factorizations -/

/-- Reverse characteristic polynomial $\det(I_n - X \cdot M) \in C[X]$ of an $n \times n$ matrix
$M \in \mathrm{M}_n(C)$, governing local Euler factors
$\det(1 - q^{-s} \mathrm{BC}(c_n(\alpha)))^{-1}$. -/
noncomputable def revCharpoly {n : ℕ} {C : Type*} [CommRing C]
    (M : Matrix (Fin n) (Fin n) C) : Polynomial C :=
  ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
    (Polynomial.X : Polynomial C) • M.map Polynomial.C).det

/-- Definitional unfolding of `revCharpoly`. -/
theorem revCharpoly_def {n : ℕ} {C : Type*} [CommRing C] (M : Matrix (Fin n) (Fin n) C) :
    revCharpoly M = ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
      (Polynomial.X : Polynomial C) • M.map Polynomial.C).det := rfl

/-- `revCharpoly` is invariant under conjugation by any unit `U ∈ GL_n(C)`. -/
@[simp] theorem revCharpoly_units_conj {n : ℕ} {C : Type*} [CommRing C]
    (U : Matrix.GeneralLinearGroup (Fin n) C) (M : Matrix (Fin n) (Fin n) C) :
    revCharpoly (U.val * M * U.val⁻¹) = revCharpoly M := by
  rw [← Matrix.GeneralLinearGroup.coe_inv]
  let f : C →+* Polynomial C := Polynomial.C
  let Xc : Polynomial C := Polynomial.X
  let Upoly : (Matrix (Fin n) (Fin n) (Polynomial C))ˣ := Matrix.GeneralLinearGroup.map f U
  have hconj :
      (1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • (U.val * M * (U⁻¹).val).map f =
        Upoly.val * ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • M.map f) *
          (Upoly⁻¹).val := by
    have hmul_inv : U.val.map f * (U⁻¹).val.map f = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one f (map_zero f) (map_one f)]
    calc
      (1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • (U.val * M * (U⁻¹).val).map f
          = U.val.map f * (U⁻¹).val.map f - Xc • (U.val.map f * M.map f * (U⁻¹).val.map f) := by
            rw [hmul_inv, Matrix.map_mul, Matrix.map_mul]
      _ = U.val.map f * ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • M.map f) *
            (U⁻¹).val.map f := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = Upoly.val * ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • M.map f) *
            (Upoly⁻¹).val := by simp [Upoly, ← map_inv]
  rw [revCharpoly_def, revCharpoly_def]
  change ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • (U.val * M * (U⁻¹).val).map f).det =
    ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • M.map f).det
  rw [hconj, Matrix.det_units_conj]

/-- $\theta_n$-twisted conjugacy preserves `revCharpoly` of `baseChangeGL`. -/
theorem revCharpoly_baseChangeGL_eq_of_isTwistedConj {n : ℕ} {C : Type*} [CommRing C]
    {g g' : Matrix.GeneralLinearGroup (Fin n) C} (h : IsTwistedConj g g') :
    revCharpoly (baseChangeGL g').val = revCharpoly (baseChangeGL g).val := by
  rcases h with ⟨u, rfl⟩
  rw [baseChangeGL_twistedConj_eq, Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv,
    revCharpoly_units_conj]

/-- Reverse characteristic polynomial of a diagonal matrix is `∏ i, (1 - C(d i) * X)`. -/
@[simp] theorem revCharpoly_diagonal {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    revCharpoly (Matrix.diagonal d) = ∏ i : Fin n, (1 - Polynomial.C (d i) * Polynomial.X) := by
  let f : C →+* Polynomial C := Polynomial.C
  let Xc : Polynomial C := Polynomial.X
  have hmat : (1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • (Matrix.diagonal d).map f =
      Matrix.diagonal (fun i ↦ 1 - Polynomial.C (d i) * Polynomial.X) := by
    rw [Matrix.diagonal_map (map_zero f)]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, f, Xc]
      ring_nf
    · simp [f, Xc, hij]
  rw [revCharpoly_def]
  change ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) - Xc • (Matrix.diagonal d).map f).det = _
  rw [hmat, Matrix.det_diagonal]

private lemma linear_mul_inv_linear_eq_quad {C : Type*} [CommRing C] (u : Cˣ) :
    (1 - Polynomial.C (u : C) * Polynomial.X) *
        (1 - Polynomial.C ((u⁻¹ : Cˣ) : C) * Polynomial.X) =
      1 - Polynomial.C ((u : C) + ((u⁻¹ : Cˣ) : C)) * Polynomial.X + Polynomial.X ^ 2 := by
  have hprod : Polynomial.C (u : C) * Polynomial.C ((u⁻¹ : Cˣ) : C) = 1 := by
    rw [← Polynomial.C.map_mul, Units.mul_inv, Polynomial.C_1]
  rw [Polynomial.C.map_add]
  calc
    (1 - Polynomial.C (u : C) * Polynomial.X) *
        (1 - Polynomial.C ((u⁻¹ : Cˣ) : C) * Polynomial.X)
        = 1 - (Polynomial.C (u : C) + Polynomial.C ((u⁻¹ : Cˣ) : C)) * Polynomial.X +
            (Polynomial.C (u : C) * Polynomial.C ((u⁻¹ : Cˣ) : C)) * Polynomial.X ^ 2 := by ring
    _ = 1 - (Polynomial.C (u : C) + Polynomial.C ((u⁻¹ : Cˣ) : C)) * Polynomial.X +
          Polynomial.X ^ 2 := by rw [hprod, one_mul]

private def evenHalfSplitEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr k => Fin.rev ⟨k.1, by omega⟩
  invFun i :=
    if hi : (i : ℕ) < r then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨2 * r - 1 - i.1, by omega⟩
  left_inv x := by
    rcases x with k | k
    · dsimp only
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt k.2)
    · dsimp only
      have hk : k.1 < r := k.2
      split_ifs with hlt
      · exfalso
        rw [Fin.val_rev] at hlt
        dsimp only at hlt
        omega
      · congr 1
        ext
        dsimp only
        rw [Fin.val_rev]
        dsimp only
        omega
  right_inv i := by
    dsimp only
    have hi2 : i.1 < 2 * r := i.2
    split_ifs with hi
    · rfl
    · ext
      rw [Fin.val_rev]
      dsimp only
      omega

private lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (r : ℕ) (f : Fin (2 * r) → M) :
    (∏ i : Fin (2 * r), f i) =
      ∏ k : Fin r, (f ⟨k.1, by omega⟩ * f (Fin.rev ⟨k.1, by omega⟩)) := by
  rw [← Fintype.prod_equiv (evenHalfSplitEquiv r) (fun x ↦ f (evenHalfSplitEquiv r x)) f
    (fun _ ↦ rfl), Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

private def oddHalfSplitEquiv (r : ℕ) : Unit ⊕ (Fin r ⊕ Fin r) ≃ Fin (2 * r + 1) where
  toFun
    | Sum.inl () => ⟨r, by omega⟩
    | Sum.inr (Sum.inl k) => ⟨k.1, by omega⟩
    | Sum.inr (Sum.inr k) => Fin.rev ⟨k.1, by omega⟩
  invFun i :=
    if hmid : (i : ℕ) = r then Sum.inl ()
    else if hlt : (i : ℕ) < r then Sum.inr (Sum.inl ⟨i.1, hlt⟩)
    else Sum.inr (Sum.inr ⟨2 * r - i.1, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (k | k)
    · simp
    · have hne : k.1 ≠ r := Nat.ne_of_lt k.2
      simp [hne, k.2]
    · have hk : k.1 < r := k.2
      have hne : ((Fin.rev (⟨k.1, by omega⟩ : Fin (2 * r + 1))) : ℕ) ≠ r := by
        rw [Fin.val_rev]
        dsimp only
        omega
      have hlt : ¬ ((Fin.rev (⟨k.1, by omega⟩ : Fin (2 * r + 1))) : ℕ) < r := by
        rw [Fin.val_rev]
        dsimp only
        omega
      dsimp only
      simp only [hne, hlt, ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp only
      rw [Fin.val_rev]
      dsimp only
      omega
  right_inv i := by
    dsimp only
    have hi2 : i.1 < 2 * r + 1 := i.2
    by_cases hmid : (i : ℕ) = r
    · simp only [hmid, ↓reduceDIte]
      ext
      exact hmid.symm
    · by_cases hlt : (i : ℕ) < r
      · simp [hmid, hlt]
      · simp only [hmid, hlt, ↓reduceDIte]
        ext
        rw [Fin.val_rev]
        dsimp only
        omega

private lemma prod_fin_two_mul_add_one {M : Type*} [CommMonoid M] (r : ℕ)
    (f : Fin (2 * r + 1) → M) :
    (∏ i : Fin (2 * r + 1), f i) =
      f ⟨r, by omega⟩ * ∏ k : Fin r, (f ⟨k.1, by omega⟩ * f (Fin.rev ⟨k.1, by omega⟩)) := by
  rw [← Fintype.prod_equiv (oddHalfSplitEquiv r) (fun x ↦ f (oddHalfSplitEquiv r x)) f
    (fun _ ↦ rfl), Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  rfl

/-- Even-rank Satake cosection $c_{2r}(\alpha) \in \mathrm{GL}_{2r}(C)$ indexed by `Fin r → Cˣ`. -/
def satakeCosectionEven (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) : Matrix.GeneralLinearGroup (Fin (2 * r)) C :=
  satakeCosection (2 * r) (fun k ↦ α ⟨k.1, by omega⟩)

/-- Odd-rank Satake cosection $c_{2r+1}(\alpha) \in \mathrm{GL}_{2r+1}(C)$ on `Fin r → Cˣ`. -/
def satakeCosectionOdd (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) : Matrix.GeneralLinearGroup (Fin (2 * r + 1)) C :=
  satakeCosection (2 * r + 1) (fun k ↦ α ⟨k.1, by omega⟩)

/-- **Even-rank Unramified Unitary Base-Change Polynomial ($n = 2r$)**:
$\det(I_{2r} - X\,\mathrm{BC}_{2r}(c_{2r}(\alpha))) =
\prod_{k=0}^{r-1} (1 - (\alpha_k + \alpha_k^{-1}) X + X^2)$. -/
theorem revCharpoly_baseChangeGL_satakeCosectionEven (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) :
    revCharpoly (baseChangeGL (satakeCosectionEven r α)).val =
      ∏ k : Fin r,
        (1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X +
          Polynomial.X ^ 2) := by
  rw [satakeCosectionEven, val_baseChangeGL_satakeCosection, revCharpoly_diagonal,
    prod_fin_two_mul]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let k' : Fin ((2 * r) / 2) := ⟨k.1, by omega⟩
  have hleft : (⟨k.1, by omega⟩ : Fin (2 * r)) = Fin.castLE (Nat.div_le_self (2 * r) 2) k' := rfl
  rw [hleft, satakeBaseChangeDiag_castLE, satakeBaseChangeDiag_rev_castLE]
  exact linear_mul_inv_linear_eq_quad (α k)

/-- **Odd-rank Unramified Unitary Base-Change Polynomial ($n = 2r + 1$)**:
$\det(I_{2r+1} - X\,\mathrm{BC}_{2r+1}(c_{2r+1}(\alpha))) =
(1 - X) \prod_{k=0}^{r-1} (1 - (\alpha_k + \alpha_k^{-1}) X + X^2)$. -/
theorem revCharpoly_baseChangeGL_satakeCosectionOdd (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) :
    revCharpoly (baseChangeGL (satakeCosectionOdd r α)).val =
      (1 - Polynomial.X) * ∏ k : Fin r,
        (1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X +
          Polynomial.X ^ 2) := by
  rw [satakeCosectionOdd, val_baseChangeGL_satakeCosection, revCharpoly_diagonal,
    prod_fin_two_mul_add_one, satakeBaseChangeDiag_odd_mid, Units.val_one, Polynomial.C_1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let k' : Fin ((2 * r + 1) / 2) := ⟨k.1, by omega⟩
  have hleft : (⟨k.1, by omega⟩ : Fin (2 * r + 1)) =
      Fin.castLE (Nat.div_le_self (2 * r + 1) 2) k' := rfl
  rw [hleft, satakeBaseChangeDiag_castLE, satakeBaseChangeDiag_rev_castLE]
  exact linear_mul_inv_linear_eq_quad (α k)

/-- General even-rank reverse characteristic polynomial directly on `satakeCosection n α`. -/
theorem revCharpoly_baseChangeGL_satakeCosection_of_even {n : ℕ} {C : Type*} [CommRing C]
    (hn : Even n) (α : Fin (n / 2) → Cˣ) :
    revCharpoly (baseChangeGL (satakeCosection n α)).val =
      ∏ k : Fin (n / 2),
        (1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X +
          Polynomial.X ^ 2) := by
  obtain ⟨r, hr⟩ := hn
  have h2r : n = 2 * r := by omega
  subst h2r
  let e : Fin r ≃ Fin ((2 * r) / 2) :=
    { toFun := fun k ↦ ⟨k.1, by omega⟩
      invFun := fun k ↦ ⟨k.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcosec : satakeCosection (2 * r) α = satakeCosectionEven r (fun k ↦ α (e k)) := rfl
  rw [hcosec, revCharpoly_baseChangeGL_satakeCosectionEven]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- General odd-rank reverse characteristic polynomial directly on `satakeCosection n α`. -/
theorem revCharpoly_baseChangeGL_satakeCosection_of_odd {n : ℕ} {C : Type*} [CommRing C]
    (hn : Odd n) (α : Fin (n / 2) → Cˣ) :
    revCharpoly (baseChangeGL (satakeCosection n α)).val =
      (1 - Polynomial.X) * ∏ k : Fin (n / 2),
        (1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X +
          Polynomial.X ^ 2) := by
  obtain ⟨r, hr⟩ := hn
  subst hr
  let e : Fin r ≃ Fin ((2 * r + 1) / 2) :=
    { toFun := fun k ↦ ⟨k.1, by omega⟩
      invFun := fun k ↦ ⟨k.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcosec : satakeCosection (2 * r + 1) α = satakeCosectionOdd r (fun k ↦ α (e k)) := rfl
  rw [hcosec, revCharpoly_baseChangeGL_satakeCosectionOdd]
  congr 1
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-! ### 3. Hyperoctahedral relative Weyl group invariance -/

/-- Coordinate inversion `α_k ↦ (α_k)⁻¹` leaves the Satake base-change polynomial invariant. -/
theorem revCharpoly_baseChangeGL_satakeCosection_update_inv (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (k₀ : Fin (n / 2)) :
    revCharpoly (baseChangeGL (satakeCosection n (Function.update α k₀ (α k₀)⁻¹))).val =
      revCharpoly (baseChangeGL (satakeCosection n α)).val := by
  have hquad : ∀ k : Fin (n / 2),
      ((Function.update α k₀ (α k₀)⁻¹ k : C) +
          ((((Function.update α k₀ (α k₀)⁻¹ k)⁻¹ : Cˣ) : C))) =
        ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp [add_comm]
    · simp [hk]
  rcases Nat.even_or_odd n with hn | hn
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_even hn,
      revCharpoly_baseChangeGL_satakeCosection_of_even hn]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hquad k]
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_odd hn,
      revCharpoly_baseChangeGL_satakeCosection_of_odd hn]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hquad k]

/-- Arbitrary coordinatewise sign-mask inversion leaves the Satake base-change polynomial
invariant in every rank `n`. -/
theorem revCharpoly_baseChangeGL_satakeCosection_signFlip (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (ε : Fin (n / 2) → Bool) :
    revCharpoly (baseChangeGL (satakeCosection n (fun k ↦ if ε k then (α k)⁻¹ else α k))).val =
      revCharpoly (baseChangeGL (satakeCosection n α)).val := by
  have hquad : ∀ k : Fin (n / 2),
      (((if ε k then (α k)⁻¹ else α k : Cˣ) : C) +
          ((((if ε k then (α k)⁻¹ else α k : Cˣ)⁻¹ : Cˣ) : C))) =
        ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) := by
    intro k
    cases ε k
    · simp
    · simp [add_comm]
  rcases Nat.even_or_odd n with hn | hn
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_even hn,
      revCharpoly_baseChangeGL_satakeCosection_of_even hn]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hquad k]
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_odd hn,
      revCharpoly_baseChangeGL_satakeCosection_of_odd hn]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hquad k]

/-- Every permutation `σ : Equiv.Perm (Fin (n / 2))` of the Satake coordinates leaves the Satake
base-change polynomial invariant in every rank `n`. -/
theorem revCharpoly_baseChangeGL_satakeCosection_comp_perm (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (σ : Equiv.Perm (Fin (n / 2))) :
    revCharpoly (baseChangeGL (satakeCosection n (α ∘ σ))).val =
      revCharpoly (baseChangeGL (satakeCosection n α)).val := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_even hn,
      revCharpoly_baseChangeGL_satakeCosection_of_even hn]
    exact Equiv.prod_comp σ fun k ↦
      1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X + Polynomial.X ^ 2
  · rw [revCharpoly_baseChangeGL_satakeCosection_of_odd hn,
      revCharpoly_baseChangeGL_satakeCosection_of_odd hn]
    congr 1
    exact Equiv.prod_comp σ fun k ↦
      1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X + Polynomial.X ^ 2

/-- Even-rank Weyl invariance under coordinate inversion and `Equiv.Perm (Fin r)`. -/
theorem revCharpoly_baseChangeGL_satakeCosectionEven_weyl (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) (ε : Fin r → Bool) (σ : Equiv.Perm (Fin r)) :
    revCharpoly (baseChangeGL
        (satakeCosectionEven r (fun k ↦ if ε k then (α (σ k))⁻¹ else α (σ k)))).val =
      revCharpoly (baseChangeGL (satakeCosectionEven r α)).val := by
  rw [revCharpoly_baseChangeGL_satakeCosectionEven, revCharpoly_baseChangeGL_satakeCosectionEven]
  refine Eq.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
    (Equiv.prod_comp σ fun k ↦
      1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X + Polynomial.X ^ 2)
  cases ε k
  · simp
  · simp [add_comm]

/-- Odd-rank Weyl invariance under coordinate inversion and `Equiv.Perm (Fin r)`. -/
theorem revCharpoly_baseChangeGL_satakeCosectionOdd_weyl (r : ℕ) {C : Type*} [CommRing C]
    (α : Fin r → Cˣ) (ε : Fin r → Bool) (σ : Equiv.Perm (Fin r)) :
    revCharpoly (baseChangeGL
        (satakeCosectionOdd r (fun k ↦ if ε k then (α (σ k))⁻¹ else α (σ k)))).val =
      revCharpoly (baseChangeGL (satakeCosectionOdd r α)).val := by
  rw [revCharpoly_baseChangeGL_satakeCosectionOdd, revCharpoly_baseChangeGL_satakeCosectionOdd]
  congr 1
  refine Eq.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
    (Equiv.prod_comp σ fun k ↦
      1 - Polynomial.C ((α k : C) + (((α k)⁻¹ : Cˣ) : C)) * Polynomial.X + Polynomial.X ^ 2)
  cases ε k
  · simp
  · simp [add_comm]

/-- In rank `2`, `satakeCosection 2 α` and `satakeCosection 2 α⁻¹` are genuinely $\theta_2$-twisted
conjugate in `GL_2(C)` via the monomial Weyl representative `diag(1, α_0⁻¹) * Φ_2`. -/
theorem isTwistedConj_satakeCosection_two_inv {C : Type*} [CommRing C] (α : Fin 1 → Cˣ) :
    IsTwistedConj (satakeCosection 2 α) (satakeCosection 2 α⁻¹) := by
  let h : Matrix.GeneralLinearGroup (Fin 2) C :=
    TauCeti.diagGL ![1, (α 0)⁻¹] * pinnedPhiGL 2 C
  refine ⟨h, ?_⟩
  have htheta_h : (outerTheta 2 h)⁻¹ = (pinnedPhiGL 2 C)⁻¹ * TauCeti.diagGL ![(α 0)⁻¹, 1] := by
    rw [map_mul, outerTheta_diagGL, outerTheta_pinnedPhiGL, _root_.mul_inv_rev, ← map_inv]
    congr 2
    funext i
    fin_cases i
    · simp
    · simp
  have hc_pos : satakeCosection 2 α = TauCeti.diagGL ![α 0, 1] := by
    apply congrArg TauCeti.diagGL
    funext i
    fin_cases i
    · rfl
    · rfl
  have hc_inv : satakeCosection 2 α⁻¹ = TauCeti.diagGL ![(α 0)⁻¹, 1] := by
    apply congrArg TauCeti.diagGL
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [htheta_h, hc_pos, hc_inv]
  calc
    TauCeti.diagGL ![(α 0)⁻¹, 1]
        = TauCeti.diagGL (![1, (α 0)⁻¹] * ![1, α 0] * ![(α 0)⁻¹, 1]) := by
          apply congrArg TauCeti.diagGL
          funext i
          fin_cases i
          · simp
          · simp
    _ = TauCeti.diagGL ![1, (α 0)⁻¹] * TauCeti.diagGL ![1, α 0] *
          TauCeti.diagGL ![(α 0)⁻¹, 1] := by rw [map_mul, map_mul]
    _ = TauCeti.diagGL ![1, (α 0)⁻¹] *
          (pinnedPhiGL 2 C * TauCeti.diagGL ![α 0, 1] * (pinnedPhiGL 2 C)⁻¹) *
          TauCeti.diagGL ![(α 0)⁻¹, 1] := by
          have hconj : pinnedPhiGL 2 C * TauCeti.diagGL ![α 0, 1] * (pinnedPhiGL 2 C)⁻¹ =
              TauCeti.diagGL ![1, α 0] := by
            rw [conj_pinnedPhiGL_diagGL]
            apply congrArg TauCeti.diagGL
            funext i
            fin_cases i
            · rfl
            · rfl
          rw [hconj]
    _ = h * TauCeti.diagGL ![α 0, 1] *
          ((pinnedPhiGL 2 C)⁻¹ * TauCeti.diagGL ![(α 0)⁻¹, 1]) := by
          dsimp only [h]
          group

/-! ### 4. Concrete witnesses ($n = 1, 2, 3, 4$ over $\mathbb{Z}$ and $\mathbb{Q}$) and sharpness -/

/-- The invertible rational scalar `2 ∈ ℚˣ` (`2⁻¹ = 1/2`). -/
def twoUnitQ : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- The invertible rational scalar `3 ∈ ℚˣ` (`3⁻¹ = 1/3`). -/
def threeUnitQ : ℚˣ := ⟨3, 1 / 3, by norm_num, by norm_num⟩

@[simp] private lemma val_twoUnitQ : (twoUnitQ : ℚ) = 2 := rfl

@[simp] private lemma val_inv_twoUnitQ : ((twoUnitQ⁻¹ : ℚˣ) : ℚ) = 1 / 2 := rfl

@[simp] private lemma val_threeUnitQ : (threeUnitQ : ℚ) = 3 := rfl

@[simp] private lemma val_inv_threeUnitQ : ((threeUnitQ⁻¹ : ℚˣ) : ℚ) = 1 / 3 := rfl

private lemma trace_baseChangeGL_satakeCosection_two {C : Type*} [CommRing C] (u : Cˣ) :
    Matrix.trace (baseChangeGL (satakeCosection 2 ![u])).val =
      (u : C) + ((u⁻¹ : Cˣ) : C) := by
  rw [val_baseChangeGL_satakeCosection, Matrix.trace_diagonal, Fin.sum_univ_two]
  have h0 : satakeBaseChangeDiag 2 ![u] 0 = u :=
    satakeBaseChangeDiag_castLE 2 ![u] 0
  have h1 : satakeBaseChangeDiag 2 ![u] 1 = u⁻¹ :=
    satakeBaseChangeDiag_rev_castLE 2 ![u] 0
  rw [h0, h1]

/-- Concrete rank-`1` witness over `ℤ` and `ℚ`: `pinnedPhi 1 ℤ = of ![![1]]`, every `g ∈ GL_1` has
`baseChangeGL g = 1`, and `revCharpoly (baseChangeGL (satakeCosection 1 ![])) = 1 - X`. -/
theorem witness_rank_one_int_rat :
    pinnedPhi 1 ℤ = Matrix.of ![![1]] ∧
      baseChangeGL (TauCeti.diagGL ![twoUnitQ]) = 1 ∧
      revCharpoly (baseChangeGL (satakeCosection 1 (![] : Fin 0 → ℚˣ))).val =
        1 - Polynomial.X := by
  refine ⟨by decide, ?_, ?_⟩
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i
    fin_cases j
    rw [baseChangeGL_def, outerTheta_diagGL]
    simp
  · have hodd : Odd 1 := ⟨0, rfl⟩
    rw [revCharpoly_baseChangeGL_satakeCosection_of_odd hodd]
    simp

/-- Concrete rank-`2` witness over `ℤ` and `ℚ` at Satake parameter `α_0 = 2`:
`pinnedPhi 2 ℤ = of ![![0, 1], ![-1, 0]]`, `BC_2(c_2(2)) = diag(2, 1/2)`, and
`revCharpoly = 1 - (5/2) X + X²`. -/
theorem witness_rank_two_satake_two :
    pinnedPhi 2 ℤ = Matrix.of ![![0, 1], ![-1, 0]] ∧
      (baseChangeGL (satakeCosection 2 ![twoUnitQ])).val =
        Matrix.of ![![(2 : ℚ), 0], ![0, 1 / 2]] ∧
      revCharpoly (baseChangeGL (satakeCosection 2 ![twoUnitQ])).val =
        1 - Polynomial.C (5 / 2 : ℚ) * Polynomial.X + Polynomial.X ^ 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [val_baseChangeGL_satakeCosection, satakeBaseChangeDiag, satakeCosectionDiag]
      · simp [val_baseChangeGL_satakeCosection]
    · fin_cases j
      · simp [val_baseChangeGL_satakeCosection]
      · simp [val_baseChangeGL_satakeCosection, satakeBaseChangeDiag, satakeCosectionDiag]
  · have heven : Even 2 := ⟨1, rfl⟩
    rw [revCharpoly_baseChangeGL_satakeCosection_of_even heven, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, val_twoUnitQ, val_inv_twoUnitQ]
    norm_num

/-- Concrete rank-`3` witness over `ℤ` and `ℚ` at Satake parameter `α_0 = 2`:
`pinnedPhi 3 ℤ = of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]]`, `BC_3(c_3(2)) = diag(2, 1, 1/2)`,
and `revCharpoly = (1 - X) * (1 - (5/2) X + X²)`. -/
theorem witness_rank_three_satake_two :
    pinnedPhi 3 ℤ = Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]] ∧
      (baseChangeGL (satakeCosection 3 ![twoUnitQ])).val = Matrix.diagonal ![2, 1, 1 / 2] ∧
      revCharpoly (baseChangeGL (satakeCosection 3 ![twoUnitQ])).val =
        (1 - Polynomial.X) *
          (1 - Polynomial.C (5 / 2 : ℚ) * Polynomial.X + Polynomial.X ^ 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [val_baseChangeGL_satakeCosection]
    congr 1
    funext i
    fin_cases i
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
  · have hodd : Odd 3 := ⟨1, rfl⟩
    rw [revCharpoly_baseChangeGL_satakeCosection_of_odd hodd, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, val_twoUnitQ, val_inv_twoUnitQ]
    norm_num

/-- Concrete rank-`4` witness over `ℚ` at Satake parameter `α = (2, 3)`:
`BC_4(c_4(2, 3)) = diag(2, 3, 1/3, 1/2)` and
`revCharpoly = (1 - (5/2) X + X²) * (1 - (10/3) X + X²)`. -/
theorem witness_rank_four_satake_two_three :
    (baseChangeGL (satakeCosection 4 ![twoUnitQ, threeUnitQ])).val =
        Matrix.diagonal ![2, 3, 1 / 3, 1 / 2] ∧
      revCharpoly (baseChangeGL (satakeCosection 4 ![twoUnitQ, threeUnitQ])).val =
        (1 - Polynomial.C (5 / 2 : ℚ) * Polynomial.X + Polynomial.X ^ 2) *
          (1 - Polynomial.C (10 / 3 : ℚ) * Polynomial.X + Polynomial.X ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [val_baseChangeGL_satakeCosection]
    congr 1
    funext i
    fin_cases i
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
    · simp [satakeBaseChangeDiag, satakeCosectionDiag]
  · have heven : Even 4 := ⟨2, rfl⟩
    rw [revCharpoly_baseChangeGL_satakeCosection_of_even heven, Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      val_twoUnitQ, val_inv_twoUnitQ, val_threeUnitQ, val_inv_threeUnitQ]
    norm_num

/-- **Sharpness counterexample (non-invariance of ordinary trace under $\theta_2$-twisted
conjugation)**: over `ℚ` at `n = 2`, `g = c_2(2) = diag(2, 1)` and `g' = c_2(1/2) = diag(1/2, 1)`
are $\theta_2$-twisted conjugate, yet have distinct traces (`3 ≠ 3/2`) before base-change squaring,
whereas their base-change squares both have trace `5/2`. -/
theorem not_twistedConj_invariant_trace_rat :
    ∃ g g' : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      IsTwistedConj g g' ∧
        Matrix.trace g.val ≠ Matrix.trace g'.val ∧
        Matrix.trace (baseChangeGL g).val = Matrix.trace (baseChangeGL g').val := by
  let g := satakeCosection 2 ![twoUnitQ]
  let g' := satakeCosection 2 ![twoUnitQ]⁻¹
  have htw : IsTwistedConj g g' := isTwistedConj_satakeCosection_two_inv ![twoUnitQ]
  refine ⟨g, g', htw, ?_, htw.trace_baseChangeGL_eq.symm⟩
  have htrg : Matrix.trace g.val = 3 := by
    rw [val_satakeCosection, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Fin.isValue, satakeCosectionDiag, Fin.val_zero, Nat.reduceDiv, zero_lt_one,
      ↓reduceDIte, Fin.zero_eta, Matrix.cons_val_zero, val_twoUnitQ, Fin.val_one, lt_self_iff_false,
      Units.val_one]
    norm_num
  have htrg' : Matrix.trace g'.val = 3 / 2 := by
    rw [val_satakeCosection, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Fin.isValue, satakeCosectionDiag, Fin.val_zero, Nat.reduceDiv, zero_lt_one,
      ↓reduceDIte, Pi.inv_apply, Fin.zero_eta, Matrix.cons_val_zero, val_inv_twoUnitQ, Fin.val_one,
      lt_self_iff_false, Units.val_one]
    norm_num
  rw [htrg, htrg']
  norm_num

/-- **Non-injectivity of Satake base-change up to `GL_2`-conjugacy on raw tuples**:
`α = ![2]` and `α⁻¹ = ![1/2]` are distinct Satake tuples (`α ≠ α⁻¹`) whose base-change matrices
`diag(2, 1/2)` and `diag(1/2, 2)` are distinct yet `GL_2(ℚ)`-conjugate with identical reverse
characteristic polynomial `1 - (5/2) X + X²` and identical ordinary characteristic polynomial. -/
theorem satake_baseChange_noninjective_up_to_conj :
    (![twoUnitQ] : Fin 1 → ℚˣ) ≠ ![twoUnitQ⁻¹] ∧
      baseChangeGL (satakeCosection 2 ![twoUnitQ]) ≠
        baseChangeGL (satakeCosection 2 ![twoUnitQ⁻¹]) ∧
      IsConj (baseChangeGL (satakeCosection 2 ![twoUnitQ]))
        (baseChangeGL (satakeCosection 2 ![twoUnitQ⁻¹])) ∧
      (baseChangeGL (satakeCosection 2 ![twoUnitQ])).val.charpoly =
        (baseChangeGL (satakeCosection 2 ![twoUnitQ⁻¹])).val.charpoly ∧
      revCharpoly (baseChangeGL (satakeCosection 2 ![twoUnitQ])).val =
        revCharpoly (baseChangeGL (satakeCosection 2 ![twoUnitQ⁻¹])).val := by
  have htw : IsTwistedConj (satakeCosection 2 ![twoUnitQ]) (satakeCosection 2 ![twoUnitQ⁻¹]) := by
    have heq : (![twoUnitQ⁻¹] : Fin 1 → ℚˣ) = (![twoUnitQ])⁻¹ := by
      funext k
      fin_cases k
      rfl
    rw [heq]
    exact isTwistedConj_satakeCosection_two_inv ![twoUnitQ]
  refine ⟨?_, ?_, htw.isConj_baseChangeGL, htw.charpoly_baseChangeGL_eq.symm,
    (revCharpoly_baseChangeGL_eq_of_isTwistedConj htw).symm⟩
  · intro h
    have h0 := congrArg (fun f : Fin 1 → ℚˣ ↦ (f 0 : ℚ)) h
    simp only [Matrix.cons_val_zero, val_twoUnitQ, val_inv_twoUnitQ] at h0
    norm_num at h0
  · intro h
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ M.val 0 0) h
    have heq00 : ∀ u : ℚˣ, (baseChangeGL (satakeCosection 2 ![u])).val 0 0 = (u : ℚ) :=
      fun u ↦ baseChangeGL_satakeCosection_apply_left 2 ![u] 0
    rw [heq00, heq00, val_twoUnitQ, val_inv_twoUnitQ] at h00
    norm_num at h00

/-- **Non-twisted-conjugate Satake parameters and self-reciprocity obstruction**:
(1) `c_2(2)` and `c_2(3)` in `GL_2(ℚ)` are NOT $\theta_2$-twisted conjugate (`5/2 ≠ 10/3`),
(2) dropping self-reciprocity, `diag(2, 3) ∈ GL_2(ℚ)` is not `GL_2(ℚ)`-conjugate to `baseChangeGL g`
for any `g ∈ GL_2(ℚ)` (and fails `charpoly(M) = charpoly(M⁻¹)`). -/
theorem satake_nonTwistedConj_and_selfReciprocal_obstruction :
    ¬ IsTwistedConj (satakeCosection 2 ![twoUnitQ]) (satakeCosection 2 ![threeUnitQ]) ∧
      (TauCeti.diagGL ![twoUnitQ, threeUnitQ]).val.charpoly ≠
        ((TauCeti.diagGL ![twoUnitQ, threeUnitQ])⁻¹).val.charpoly ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℚ,
        ¬ IsConj (baseChangeGL g) (TauCeti.diagGL ![twoUnitQ, threeUnitQ]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro htw
    have htr := htw.trace_baseChangeGL_eq
    rw [trace_baseChangeGL_satakeCosection_two, trace_baseChangeGL_satakeCosection_two,
      val_twoUnitQ, val_inv_twoUnitQ, val_threeUnitQ, val_inv_threeUnitQ] at htr
    norm_num at htr
  · intro hcp
    have hev := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) hcp
    rw [← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.charpoly_diagonal,
      Matrix.charpoly_diagonal, Polynomial.eval_prod, Polynomial.eval_prod, Fin.prod_univ_two,
      Fin.prod_univ_two] at hev
    simp only [Fin.isValue, Matrix.cons_val_zero, val_twoUnitQ, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      val_threeUnitQ, Pi.inv_apply, val_inv_twoUnitQ, val_inv_threeUnitQ] at hev
    norm_num at hev
  · intro g hconj
    rw [isConj_iff] at hconj
    rcases hconj with ⟨u, hu⟩
    have hdet := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦
      (Matrix.GeneralLinearGroup.det x : ℚ)) hu
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, det_baseChangeGL,
      TauCeti.det_diagGL, Fin.prod_univ_two] at hdet
    simp only [Fin.isValue, Units.val_one, Units.val_mul, Matrix.cons_val_zero, val_twoUnitQ,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, val_threeUnitQ] at hdet
    norm_num at hdet

end UnramifiedUnitarySatake.SatakeBaseChange

end
