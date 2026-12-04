module

public import PaperLib.Combinatorics.SymmetricFunction.CylindricTableau.SetValued

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-!
# Formal Group Law and Cylindric Skew Grothendieck Polynomials

The multiplicative formal group law `x ⊕ y = x + y + β x y`, factorial cylindric skew Grothendieck
polynomials `G_{θ / η}(x | t; β)`, Yeliussizov-type modified cylindric skew Grothendieck
polynomials `G_{θ // η}(x | t; β)`, loop-chain expansions, shift covariance, and `β = 0`
specializations to factorial cylindric (toric) Schur polynomials. Variable-splitting branching
recursions and concrete `(2, 2)` evaluations are proved in
`PaperLib.Combinatorics.SymmetricFunction.CylindricTableau.Branching`.

## Main definitions

- `PaperLib.fglAdd`: the multiplicative formal group law `x + y + β * x * y` over any commutative
  semiring.
- `PaperLib.CylindricLoop.cylindricGrothendieck`: factorial cylindric skew Grothendieck polynomial
  `G_{θ / η}(x | t; β)` summed over `PaperLib.CylindricSetValuedTableau η θ r`.
- `PaperLib.CylindricLoop.modCylindricGrothendieck`: modified cylindric skew Grothendieck
  polynomial `G_{θ // η}(x | t; β)` summed over cylindric rook strips `ρ ≤ η`.
- `PaperLib.CylindricLoop.cylindricSchur`: factorial cylindric (toric) Schur polynomial.

## Main results

- `PaperLib.fglAdd_comm`, `PaperLib.fglAdd_assoc`, `PaperLib.fglAdd_zero`, `PaperLib.zero_fglAdd`,
  `PaperLib.fglAdd_beta_zero`, `PaperLib.one_add_mul_fglAdd`, `PaperLib.map_fglAdd`: algebraic
  laws of the multiplicative formal group law.
- `PaperLib.CylindricLoop.cylindricGrothendieck_self`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_eq_zero_of_not_le`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_one`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_eq_sum_loopChain`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_shiftVal`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_shiftRow`,
  `PaperLib.CylindricLoop.cylindricGrothendieck_shiftDiag`: loop-chain expansion and shift
  covariance for `cylindricGrothendieck`.
- `PaperLib.CylindricLoop.modCylindricGrothendieck_one`,
  `PaperLib.CylindricLoop.modCylindricGrothendieck_shiftVal`,
  `PaperLib.CylindricLoop.modCylindricGrothendieck_shiftRow`,
  `PaperLib.CylindricLoop.modCylindricGrothendieck_shiftDiag`: single-variable and shift
  covariance properties for `modCylindricGrothendieck`.
- `PaperLib.CylindricLoop.cylindricGrothendieck_beta_zero`,
  `PaperLib.CylindricLoop.modCylindricGrothendieck_beta_zero`,
  `PaperLib.CylindricLoop.modCylindricGrothendieck_eq_cylindricGrothendieck_of_beta_zero`:
  `β = 0` specializations to cylindric Schur polynomials.

## References

- A. S. Buch, *A Littlewood–Richardson rule for the K-theory of Grassmannians*, Acta Math. **189**
  (2002), no. 1, 37–78, DOI `10.1007/bf02392644`.
- A. Postnikov, *Affine approach to quantum Schubert calculus*, Duke Math. J. **128** (2005),
  no. 3, 473–509, DOI `10.1215/s0012-7094-04-12832-5`.
- P. McNamara, *Cylindric skew Schur functions*, Adv. Math. **205** (2006), no. 1, 275–312,
  DOI `10.1016/j.aim.2005.07.011`.
- P. J. McNamara, *Factorial Grothendieck polynomials*, Electron. J. Combin. **13** (2006), no. 1,
  Research Paper 71, DOI `10.37236/1097`.
-/

public section

namespace PaperLib

/-! ### Multiplicative formal group law -/

section FormalGroupLaw

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The multiplicative formal group law addition `x ⊕_β y = x + y + β * x * y`. -/
def fglAdd (β x y : R) : R := x + y + β * x * y

/-- Unfolds `fglAdd`. -/
theorem fglAdd_def (β x y : R) : fglAdd β x y = x + y + β * x * y := (rfl)

/-- Commutativity of `fglAdd`. -/
theorem fglAdd_comm (β x y : R) : fglAdd β x y = fglAdd β y x := by
  rw [fglAdd_def, fglAdd_def]; ring

/-- Associativity of `fglAdd`. -/
theorem fglAdd_assoc (β x y z : R) : fglAdd β (fglAdd β x y) z = fglAdd β x (fglAdd β y z) := by
  simp only [fglAdd_def]; ring

/-- Right identity `x ⊕_β 0 = x`. -/
@[simp, grind =]
theorem fglAdd_zero (β x : R) : fglAdd β x 0 = x := by
  rw [fglAdd_def]; ring

/-- Left identity `0 ⊕_β y = y`. -/
@[simp, grind =]
theorem zero_fglAdd (β y : R) : fglAdd β 0 y = y := by
  rw [fglAdd_def]; ring

/-- Specialization `β = 0` recovers ordinary addition. -/
@[simp, grind =]
theorem fglAdd_beta_zero (x y : R) : fglAdd (0 : R) x y = x + y := by
  rw [fglAdd_def]; ring

/-- Multiplicative linearization `1 + β * (x ⊕_β y) = (1 + β * x) * (1 + β * y)`. -/
theorem one_add_mul_fglAdd (β x y : R) :
    1 + β * fglAdd β x y = (1 + β * x) * (1 + β * y) := by
  rw [fglAdd_def]; ring

/-- Semiring homomorphisms preserve `fglAdd`. -/
theorem map_fglAdd (f : R →+* S) (β x y : R) :
    f (fglAdd β x y) = fglAdd (f β) (f x) (f y) := by
  simp only [fglAdd_def, map_add, map_mul]

end FormalGroupLaw

namespace CylindricLoop

section Definitions

variable {k m r : ℕ} [NeZero k] {R : Type*} [CommSemiring R]

/-- Factorial cylindric skew Grothendieck polynomial `G_{θ / η}(x | t; β)` over a commutative
semiring `R`, summed over all cylindric set-valued tableaux of shape `θ / η` with entries in
`Fin r`. When `¬ η ≤ θ`, the tableau type is empty and the polynomial is `0`. -/
def cylindricGrothendieck (η θ : CylindricLoop k m) (β : R) (x : Fin r → R) (t : ℤ → R) : R :=
  ∑ T : CylindricSetValuedTableau η θ r,
    β ^ T.excess *
      ∏ b : η.skewBoxes θ, ∏ a ∈ T.entry b, fglAdd β (x a) (t ((a : ℤ) + boxContent b.1))

/-- Unfolds `CylindricLoop.cylindricGrothendieck`. -/
theorem cylindricGrothendieck_def (η θ : CylindricLoop k m) (β : R) (x : Fin r → R) (t : ℤ → R) :
    cylindricGrothendieck η θ β x t =
      ∑ T : CylindricSetValuedTableau η θ r,
        β ^ T.excess *
          ∏ b : η.skewBoxes θ, ∏ a ∈ T.entry b, fglAdd β (x a) (t ((a : ℤ) + boxContent b.1)) :=
  (rfl)

/-- Factorial modified cylindric skew Grothendieck polynomial `G_{θ // η}(x | t; β)`, obtained by
summing `β ^ |η / ρ| * G_{θ / ρ}(x | t; β)` over all cylindric rook strips `η / ρ` when `η ≤ θ`,
and `0` when `¬ η ≤ θ`. -/
def modCylindricGrothendieck (η θ : CylindricLoop k m) (β : R) (x : Fin r → R) (t : ℤ → R) : R :=
  if η ≤ θ then
    ∑ ρ ∈ η.rookStripsBelow, β ^ (ρ.skewCard η) * cylindricGrothendieck ρ θ β x t
  else 0

/-- Unfolds `CylindricLoop.modCylindricGrothendieck`. -/
theorem modCylindricGrothendieck_def (η θ : CylindricLoop k m) (β : R) (x : Fin r → R)
    (t : ℤ → R) :
    modCylindricGrothendieck η θ β x t =
      if η ≤ θ then
        ∑ ρ ∈ η.rookStripsBelow, β ^ (ρ.skewCard η) * cylindricGrothendieck ρ θ β x t
      else 0 := (rfl)

/-- Factorial cylindric (toric) Schur polynomial `s_{θ / η}(x | t)`, summed over cylindric
semi-standard tableaux (CSVTs of excess `0`). -/
def cylindricSchur (η θ : CylindricLoop k m) (x : Fin r → R) (t : ℤ → R) : R :=
  ∑ T ∈ Finset.univ.filter (fun T : CylindricSetValuedTableau η θ r ↦ T.excess = 0),
    ∏ b : η.skewBoxes θ, ∏ a ∈ T.entry b, (x a + t ((a : ℤ) + boxContent b.1))

/-- Unfolds `CylindricLoop.cylindricSchur`. -/
theorem cylindricSchur_def (η θ : CylindricLoop k m) (x : Fin r → R) (t : ℤ → R) :
    cylindricSchur η θ x t =
      ∑ T ∈ Finset.univ.filter (fun T : CylindricSetValuedTableau η θ r ↦ T.excess = 0),
        ∏ b : η.skewBoxes θ, ∏ a ∈ T.entry b, (x a + t ((a : ℤ) + boxContent b.1)) := (rfl)

end Definitions

/-! ### Basic evaluations, loop-chain expansion, and functoriality -/

section BasicProps

variable {k m r : ℕ} [NeZero k] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- `G_{θ / η}(x | t; β) = 0` when `¬ η ≤ θ`. -/
theorem cylindricGrothendieck_eq_zero_of_not_le {η θ : CylindricLoop k m} (h : ¬ η ≤ θ)
    (β : R) (x : Fin r → R) (t : ℤ → R) : cylindricGrothendieck η θ β x t = 0 := by
  have : IsEmpty (CylindricSetValuedTableau η θ r) := ⟨fun T ↦ h T.le⟩
  rw [cylindricGrothendieck_def]
  exact Fintype.sum_empty _

/-- `G_{θ / θ}(x | t; β) = 1` on the empty skew shape. -/
@[simp]
theorem cylindricGrothendieck_self (θ : CylindricLoop k m) (β : R) (x : Fin r → R) (t : ℤ → R) :
    cylindricGrothendieck θ θ β x t = 1 := by
  have hemp : IsEmpty (θ.skewBoxes θ) := ⟨fun b ↦ by simpa [skewBoxes_self] using b.2⟩
  let T₀ : CylindricSetValuedTableau θ θ r :=
    { le := le_rfl
      entry := fun b ↦ False.elim (hemp.false b)
      nonempty' := fun b ↦ False.elim (hemp.false b)
      row_weak' := fun _ _ h₁ _ _ _ _ _ ↦ False.elim (by simp [skewBoxes_self] at h₁)
      col_strict' := fun _ h₁ _ _ _ _ _ ↦ False.elim (by simp [skewBoxes_self] at h₁) }
  let _ : Unique (CylindricSetValuedTableau θ θ r) :=
    { default := T₀
      uniq := fun _ ↦ CylindricSetValuedTableau.ext (funext fun b ↦ False.elim (hemp.false b)) }
  rw [cylindricGrothendieck_def, Fintype.sum_unique]
  have hex : T₀.excess = 0 := by
    rw [CylindricSetValuedTableau.excess_eq_sum]; exact Fintype.sum_empty _
  change β ^ T₀.excess * _ = 1
  rw [hex, pow_zero, one_mul]; exact Fintype.prod_empty _

/-- Single-variable evaluation `G_{θ / η}(x₀ | t; β)`: equals the product of box weights when
`θ / η` is a cylindric horizontal strip, and `0` otherwise. -/
theorem cylindricGrothendieck_one (η θ : CylindricLoop k m) (β : R) (x : Fin 1 → R) (t : ℤ → R) :
    cylindricGrothendieck η θ β x t =
      if η.IsCylindricHorizStrip θ then
        ∏ b ∈ η.skewBoxes θ, fglAdd β (x 0) (t (boxContent b))
      else 0 := by
  rw [cylindricGrothendieck_def]
  split_ifs with h
  · let T₀ := CylindricSetValuedTableau.ofHorizStrip h
    let _ : Unique (CylindricSetValuedTableau η θ 1) :=
      { default := T₀, uniq := fun T ↦ Subsingleton.elim T T₀ }
    rw [Fintype.sum_unique]
    change β ^ T₀.excess * _ = _
    rw [CylindricSetValuedTableau.excess_ofHorizStrip h, pow_zero, one_mul, Finset.univ_eq_attach]
    conv_rhs => rw [← Finset.prod_attach]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [CylindricSetValuedTableau.entry_eq_singleton_zero _ b, Finset.prod_singleton]; simp
  · have : IsEmpty (CylindricSetValuedTableau η θ 1) :=
      not_nonempty_iff.mp (CylindricSetValuedTableau.nonempty_one_iff.not.mpr h)
    exact Fintype.sum_empty _

/-- Loop-chain expansion of `G_{θ / η}(x | t; β)` via `CylindricSetValuedTableau.equivLoopChain`. -/
theorem cylindricGrothendieck_eq_sum_loopChain (η θ : CylindricLoop k m) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    cylindricGrothendieck η θ β x t =
      ∑ C : CylindricLoopChain η θ r,
        ∏ a : Fin r,
          β ^ ((C.rho a.castSucc).skewCard (C.tau a.castSucc)) *
            ∏ b ∈ (C.rho a.castSucc).skewBoxes (C.tau a.succ),
              fglAdd β (x a) (t ((a : ℤ) + boxContent b)) := by
  rw [cylindricGrothendieck_def]
  refine Fintype.sum_equiv CylindricSetValuedTableau.equivLoopChain _ _ fun T ↦ ?_
  rw [CylindricSetValuedTableau.excess_eq_sum_equivLoopChain T, ← Finset.prod_pow_eq_pow_sum,
    CylindricSetValuedTableau.prod_entries_eq_prod_equivLoopChain T
      (fun a b ↦ fglAdd β (x a) (t ((a : ℤ) + boxContent b))),
    ← Finset.prod_mul_distrib]

/-- Semiring homomorphisms commute with `cylindricGrothendieck`. -/
theorem map_cylindricGrothendieck (f : R →+* S) (η θ : CylindricLoop k m) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    f (cylindricGrothendieck η θ β x t) =
      cylindricGrothendieck η θ (f β) (f ∘ x) (f ∘ t) := by
  simp only [cylindricGrothendieck_def, map_sum, map_mul, map_pow, map_prod, map_fglAdd,
    Function.comp_apply]

/-- For `η ≤ θ`, unfolds `modCylindricGrothendieck` to the sum over `η.rookStripsBelow`. -/
theorem modCylindricGrothendieck_of_le {η θ : CylindricLoop k m} (h : η ≤ θ) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ β x t =
      ∑ ρ ∈ η.rookStripsBelow, β ^ (ρ.skewCard η) * cylindricGrothendieck ρ θ β x t := by
  simp only [modCylindricGrothendieck_def, h, ↓reduceIte]

/-- `G_{θ // η}(x | t; β) = 0` when `¬ η ≤ θ`. -/
theorem modCylindricGrothendieck_eq_zero_of_not_le {η θ : CylindricLoop k m} (h : ¬ η ≤ θ)
    (β : R) (x : Fin r → R) (t : ℤ → R) : modCylindricGrothendieck η θ β x t = 0 := by
  simp only [modCylindricGrothendieck_def, h, ↓reduceIte]

/-- Single-variable evaluation of `modCylindricGrothendieck η θ β x t`: sums over cylindric rook
strips `η / ρ` for which `θ / ρ` is a cylindric horizontal strip (and vanishes if `¬ η ≤ θ`). -/
theorem modCylindricGrothendieck_one {η θ : CylindricLoop k m} (h : η ≤ θ) (β : R)
    (x : Fin 1 → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ β x t =
      ∑ ρ ∈ η.rookStripsBelow.filter (fun ρ ↦ ρ.IsCylindricHorizStrip θ),
        β ^ (ρ.skewCard η) * ∏ b ∈ ρ.skewBoxes θ, fglAdd β (x 0) (t (boxContent b)) := by
  rw [modCylindricGrothendieck_of_le h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [cylindricGrothendieck_one]
  split_ifs <;> simp

/-- Semiring homomorphisms commute with `modCylindricGrothendieck`. -/
theorem map_modCylindricGrothendieck (f : R →+* S) (η θ : CylindricLoop k m) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    f (modCylindricGrothendieck η θ β x t) =
      modCylindricGrothendieck η θ (f β) (f ∘ x) (f ∘ t) := by
  rw [modCylindricGrothendieck_def, modCylindricGrothendieck_def]
  split_ifs
  · simp only [map_sum, map_mul, map_pow, map_cylindricGrothendieck]
  · simp

end BasicProps

/-! ### Shift covariance of cylindric Grothendieck polynomials -/

section ShiftCovariance

variable {k m r : ℕ} [NeZero k] {R : Type*} [CommSemiring R]

omit [NeZero k] [CommSemiring R] in
private lemma periodic_add_mul_period {t : ℤ → R}
    (ht : ∀ c : ℤ, t (c + ((k + m : ℕ) : ℤ)) = t c) (c q : ℤ) :
    t (c + q * ((k + m : ℕ) : ℤ)) = t c := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : c + ((n : ℤ) + 1) * ((k + m : ℕ) : ℤ) =
        (c + (n : ℤ) * ((k + m : ℕ) : ℤ)) + ((k + m : ℕ) : ℤ) := by ring
    rw [h1, ht, ih]
  | pred n ih =>
    have h1 : c + (-(n : ℤ) - 1) * ((k + m : ℕ) : ℤ) + ((k + m : ℕ) : ℤ) =
        c + (-(n : ℤ)) * ((k + m : ℕ) : ℤ) := by ring
    rw [← ht, h1, ih]

/-- Value-shift covariance: shifting both loops by `+d` shifts the equivariant parameters `t` by
`+d`. -/
theorem cylindricGrothendieck_shiftVal (η θ : CylindricLoop k m) (d : ℤ) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    cylindricGrothendieck (η.shiftVal d) (θ.shiftVal d) β x t =
      cylindricGrothendieck η θ β x (fun c ↦ t (c + d)) := by
  symm
  rw [cylindricGrothendieck_def, cylindricGrothendieck_def]
  refine Fintype.sum_equiv (CylindricSetValuedTableau.shiftValEquiv η θ r d) _ _ fun T ↦ ?_
  rw [CylindricSetValuedTableau.excess_shiftValEquiv]
  congr 1
  refine Fintype.prod_equiv (CylindricSetValuedTableau.shiftValBoxEquiv η θ d) _ _ fun b ↦ ?_
  rw [CylindricSetValuedTableau.entry_shiftValEquiv, Equiv.symm_apply_apply]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [CylindricSetValuedTableau.boxContent_shiftValBoxEquiv, add_assoc]

/-- Row-shift covariance for `(k + m)`-periodic equivariant parameters `t`: shifting both loops
downward by `s` rows shifts `t` by `-s`. -/
theorem cylindricGrothendieck_shiftRow (η θ : CylindricLoop k m) (s : ℤ) (β : R)
    (x : Fin r → R) {t : ℤ → R} (ht : ∀ c : ℤ, t (c + ((k + m : ℕ) : ℤ)) = t c) :
    cylindricGrothendieck (η.shiftRow s) (θ.shiftRow s) β x t =
      cylindricGrothendieck η θ β x (fun c ↦ t (c - s)) := by
  symm
  rw [cylindricGrothendieck_def, cylindricGrothendieck_def]
  refine Fintype.sum_equiv (CylindricSetValuedTableau.shiftRowEquiv η θ r s) _ _ fun T ↦ ?_
  rw [CylindricSetValuedTableau.excess_shiftRowEquiv]
  congr 1
  refine Fintype.prod_equiv (CylindricSetValuedTableau.shiftRowBoxEquiv η θ s) _ _ fun b ↦ ?_
  rw [CylindricSetValuedTableau.entry_shiftRowEquiv, Equiv.symm_apply_apply]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [CylindricSetValuedTableau.boxContent_shiftRowBoxEquiv]
  have harg : (a : ℤ) + (boxContent b.1 - s + (((b.1.1 : ℤ) + s) / k) * ((k + m : ℕ) : ℤ)) =
      ((a : ℤ) + boxContent b.1 - s) + (((b.1.1 : ℤ) + s) / k) * ((k + m : ℕ) : ℤ) := by ring
  rw [harg, periodic_add_mul_period ht]

/-- Diagonal-shift invariance for `(k + m)`-periodic equivariant parameters `t`. -/
theorem cylindricGrothendieck_shiftDiag (η θ : CylindricLoop k m) (d : ℤ) (β : R)
    (x : Fin r → R) {t : ℤ → R} (ht : ∀ c : ℤ, t (c + ((k + m : ℕ) : ℤ)) = t c) :
    cylindricGrothendieck (η.shiftDiag d) (θ.shiftDiag d) β x t =
      cylindricGrothendieck η θ β x t := by
  rw [shiftDiag_def, shiftDiag_def, cylindricGrothendieck_shiftVal,
    cylindricGrothendieck_shiftRow _ _ _ _ _ (fun c ↦ by
      have h : c + ((k + m : ℕ) : ℤ) + d = (c + d) + ((k + m : ℕ) : ℤ) := by ring
      rw [h, ht])]
  congr 1; funext c; simp

/-- Value-shift covariance for `modCylindricGrothendieck`. -/
theorem modCylindricGrothendieck_shiftVal (η θ : CylindricLoop k m) (d : ℤ) (β : R)
    (x : Fin r → R) (t : ℤ → R) :
    modCylindricGrothendieck (η.shiftVal d) (θ.shiftVal d) β x t =
      modCylindricGrothendieck η θ β x (fun c ↦ t (c + d)) := by
  by_cases hle : η ≤ θ
  · rw [modCylindricGrothendieck_of_le (shiftVal_le_shiftVal_iff.mpr hle),
      modCylindricGrothendieck_of_le hle]
    refine Finset.sum_bij (fun ρ _ ↦ ρ.shiftVal (-d))
      (fun ρ hρ ↦ mem_rookStripsBelow_iff.mpr (by
        simpa [shiftVal_shiftVal] using
          isCylindricRookStrip_shiftVal_iff (d := -d).mpr (mem_rookStripsBelow_iff.mp hρ)))
      (fun _ _ _ _ heq ↦ by simpa [shiftVal_shiftVal] using congrArg (·.shiftVal d) heq)
      (fun ρ hρ ↦ ⟨ρ.shiftVal d, mem_rookStripsBelow_iff.mpr
        (isCylindricRookStrip_shiftVal_iff.mpr (mem_rookStripsBelow_iff.mp hρ)),
        by simp [shiftVal_shiftVal]⟩)
      (fun ρ _ ↦ by
        rw [show ρ.skewCard (η.shiftVal d) = (ρ.shiftVal (-d)).skewCard η by
            simpa [shiftVal_shiftVal] using (skewCard_shiftVal ρ (η.shiftVal d) (-d)).symm,
          show cylindricGrothendieck ρ (θ.shiftVal d) β x t =
              cylindricGrothendieck (ρ.shiftVal (-d)) θ β x (fun c ↦ t (c + d)) by
            simpa [shiftVal_shiftVal] using
              cylindricGrothendieck_shiftVal (ρ.shiftVal (-d)) θ d β x t])
  · rw [modCylindricGrothendieck_eq_zero_of_not_le (mt shiftVal_le_shiftVal_iff.mp hle),
      modCylindricGrothendieck_eq_zero_of_not_le hle]

/-- Row-shift covariance for `modCylindricGrothendieck` with `(k + m)`-periodic `t`. -/
theorem modCylindricGrothendieck_shiftRow (η θ : CylindricLoop k m) (s : ℤ) (β : R)
    (x : Fin r → R) {t : ℤ → R} (ht : ∀ c : ℤ, t (c + ((k + m : ℕ) : ℤ)) = t c) :
    modCylindricGrothendieck (η.shiftRow s) (θ.shiftRow s) β x t =
      modCylindricGrothendieck η θ β x (fun c ↦ t (c - s)) := by
  by_cases hle : η ≤ θ
  · rw [modCylindricGrothendieck_of_le (shiftRow_le_shiftRow_iff.mpr hle),
      modCylindricGrothendieck_of_le hle]
    refine Finset.sum_bij (fun ρ _ ↦ ρ.shiftRow (-s))
      (fun ρ hρ ↦ mem_rookStripsBelow_iff.mpr (by
        simpa [shiftRow_shiftRow] using
          isCylindricRookStrip_shiftRow_iff (r := -s).mpr (mem_rookStripsBelow_iff.mp hρ)))
      (fun _ _ _ _ heq ↦ by simpa [shiftRow_shiftRow] using congrArg (·.shiftRow s) heq)
      (fun ρ hρ ↦ ⟨ρ.shiftRow s, mem_rookStripsBelow_iff.mpr
        (isCylindricRookStrip_shiftRow_iff.mpr (mem_rookStripsBelow_iff.mp hρ)),
        by simp [shiftRow_shiftRow]⟩)
      (fun ρ _ ↦ by
        rw [show ρ.skewCard (η.shiftRow s) = (ρ.shiftRow (-s)).skewCard η by
            simpa [shiftRow_shiftRow] using (skewCard_shiftRow ρ (η.shiftRow s) (-s)).symm,
          show cylindricGrothendieck ρ (θ.shiftRow s) β x t =
              cylindricGrothendieck (ρ.shiftRow (-s)) θ β x (fun c ↦ t (c - s)) by
            simpa [shiftRow_shiftRow] using
              cylindricGrothendieck_shiftRow (ρ.shiftRow (-s)) θ s β x ht])
  · rw [modCylindricGrothendieck_eq_zero_of_not_le (mt shiftRow_le_shiftRow_iff.mp hle),
      modCylindricGrothendieck_eq_zero_of_not_le hle]

/-- Diagonal-shift invariance for `modCylindricGrothendieck` with `(k + m)`-periodic `t`. -/
theorem modCylindricGrothendieck_shiftDiag (η θ : CylindricLoop k m) (d : ℤ) (β : R)
    (x : Fin r → R) {t : ℤ → R} (ht : ∀ c : ℤ, t (c + ((k + m : ℕ) : ℤ)) = t c) :
    modCylindricGrothendieck (η.shiftDiag d) (θ.shiftDiag d) β x t =
      modCylindricGrothendieck η θ β x t := by
  rw [shiftDiag_def, shiftDiag_def, modCylindricGrothendieck_shiftVal,
    modCylindricGrothendieck_shiftRow _ _ _ _ _ (fun c ↦ by
      rw [show c + ((k + m : ℕ) : ℤ) + d = (c + d) + ((k + m : ℕ) : ℤ) by ring, ht])]
  congr 1; funext c; simp

end ShiftCovariance

/-! ### Specialization `β = 0` to cylindric Schur polynomials -/

section BetaZero

variable {k m r : ℕ} [NeZero k] {R : Type*} [CommSemiring R]

/-- At `β = 0`, `cylindricGrothendieck` specializes to the factorial cylindric Schur polynomial
`cylindricSchur`. -/
@[simp]
theorem cylindricGrothendieck_beta_zero (η θ : CylindricLoop k m) (x : Fin r → R) (t : ℤ → R) :
    cylindricGrothendieck η θ (0 : R) x t = cylindricSchur η θ x t := by
  rw [cylindricGrothendieck_def, cylindricSchur_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ by
    by_cases hex : T.excess = 0 <;> simp [hex, zero_pow]

/-- At `β = 0`, `modCylindricGrothendieck` also specializes to `cylindricSchur`. -/
@[simp]
theorem modCylindricGrothendieck_beta_zero (η θ : CylindricLoop k m) (x : Fin r → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ (0 : R) x t = cylindricSchur η θ x t := by
  by_cases hle : η ≤ θ
  · rw [modCylindricGrothendieck_of_le hle, Finset.sum_eq_single η]
    · simp
    · intro ρ hρ hne
      have hcard_ne : ρ.skewCard η ≠ 0 := fun h0 ↦
        hne ((skewCard_eq_zero_iff (mem_rookStripsBelow_iff.mp hρ).le).mp h0)
      rw [zero_pow hcard_ne, zero_mul]
    · exact fun hnot ↦ absurd (mem_rookStripsBelow_iff.mpr (isCylindricRookStrip_refl η)) hnot
  · rw [modCylindricGrothendieck_eq_zero_of_not_le hle, ← cylindricGrothendieck_beta_zero,
      cylindricGrothendieck_eq_zero_of_not_le hle]

/-- At `β = 0`, modified and ordinary cylindric skew Grothendieck polynomials coincide. -/
theorem modCylindricGrothendieck_eq_cylindricGrothendieck_of_beta_zero (η θ : CylindricLoop k m)
    (x : Fin r → R) (t : ℤ → R) :
    modCylindricGrothendieck η θ (0 : R) x t = cylindricGrothendieck η θ (0 : R) x t := by
  rw [modCylindricGrothendieck_beta_zero, cylindricGrothendieck_beta_zero]

end BetaZero

end CylindricLoop

end PaperLib
