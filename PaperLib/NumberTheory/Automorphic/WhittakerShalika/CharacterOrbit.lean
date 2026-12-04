/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.GlobalDuality
public import PaperLib.NumberTheory.Automorphic.WhittakerShalika.MirabolicOrbit

import Mathlib.Tactic.FinCases

/-!
# Vector Additive Characters, Global Adelic Mirabolic Characters, and Orbit Sharpness

Couples the Shalika–Piatetski-Shapiro mirabolic orbit-stabilizer geometry of
`PaperLib.NumberTheory.Automorphic.WhittakerShalika.MirabolicOrbit` with additive character
pairings over commutative $F$-algebras and Tate's global adelic self-duality on arbitrary number
fields:

1. **Algebraic Vector Additive Characters (`vecAddChar`)**: For any commutative ring $F$,
   commutative $F$-algebra $A$, and additive character $\psi : A \to \mathbb{C}^\times$, defines
   `vecAddChar ψ ξ : AddChar (Fin n → A) ℂ` by $v \mapsto \psi(\sum_i \iota(\xi_i) v_i)$, bundles
   $\xi \mapsto \psi_\xi$ as a group homomorphism `vecAddCharHom`, and proves rationality
   vanishing, mirabolic stabilizer invariance, unitarity, continuity, and exact
   $\mathrm{GL}_n(F)$-conjugation equivariance `vecAddChar_mulVec`.
2. **Unconditional Global Adelic Mirabolic Characters on Number Fields (`adelicMirabolicChar`)**:
   Specializes `vecAddChar` over any number field $F$ to $A = \mathbb{A}_F$ and
   $\psi = \mathrm{globalStdAddChar}\ F$, proving continuity, unitarity, rationality vanishing,
   Shalika orbit reduction to `stdGenericVec m F`, character injectivity
   `adelicMirabolicChar_injective`, injective nontrivial right-coset parameterization
   `adelicMirabolicCharOfRightCoset` with unique existence
   `existsUnique_mirabolicRightCoset_adelicMirabolicChar_eq`, the exact vector Pontryagin
   orthogonal $(F^n)^\perp = F^n$ (`adelicVecPrincipalOrtho_eq_rational`), and single-orbit
   rationality detection across $\mathrm{GL}_{m+1}(F)$-translates of `stdGenericVec m F`.
3. **Classical Witnesses & Sharpness Obstructions**: Explicit $\mathrm{GL}_2(\mathbb{Q})$,
   $\mathrm{GL}_3(\mathbb{Q})$, coordinate-swap, and $\mathrm{GL}_2(\mathbb{Q}(i))$ witnesses, an
   explicit global adele vector `ratNontrivialAdeleVec` over $\mathbb{Q}$ where
   `adelicMirabolicChar 2 ![1, 0]` evaluates to $-1 \neq 1$ while `adelicMirabolicChar 2 ![0, 1]`
   evaluates to $1$, failure of two-orbit transitivity over the non-field ring $\mathbb{Z}$
   (`not_exists_gl_int_charVecAction_stdGenericVec_two` and infinitely many disjoint orbits
   `not_exists_gl_int_charVecAction_zero_pair_of_natAbs_ne`), and failure of character injectivity
   and orthogonal collapse when $\psi = 1$.

## Main declarations

* Algebraic vector additive characters: `vecAddChar`, `vecAddChar_zero`, `vecAddChar_add`,
  `vecAddChar_single`, `vecAddChar_algebraMap_eq_one`, `vecAddChar_mulVec`,
  `vecAddChar_stdGenericVec_mulVec_of_mem_stabilizer`, `vecAddCharHom`, `norm_vecAddChar`,
  `continuous_vecAddChar`.
* Global adelic mirabolic characters and vector orthogonal: `adelicMirabolicChar`,
  `continuous_adelicMirabolicChar`, `norm_adelicMirabolicChar`,
  `adelicMirabolicChar_algebraMap_eq_one`, `adelicMirabolicChar_mulVec`,
  `adelicMirabolicChar_eq_stdGenericVec_mulVec`, `adelicMirabolicChar_injective`,
  `adelicMirabolicChar_eq_one_iff`, `adelicMirabolicCharOfRightCoset`,
  `adelicMirabolicCharOfRightCoset_injective`,
  `existsUnique_mirabolicRightCoset_adelicMirabolicChar_eq`, `adelicVecPrincipalOrtho`,
  `adelicVecPrincipalOrtho_eq_rational`,
  `forall_gl_adelicMirabolicChar_stdGenericVec_eq_one_iff`.
* Classical witnesses and sharpness: `ratGL2Witness23`, `ratGL3Witness1Neg25`,
  `ratGL2SwapWitness30`, `gaussianOneAddIUnit`, `gaussianGL2Witness`, `ratHalfInfiniteAdele`,
  `ratNontrivialAdeleVec`, `adelicMirabolicChar_ratNontrivialAdeleVec_ne_one`,
  `not_exists_gl_int_charVecAction_stdGenericVec_two`,
  `not_exists_gl_int_charVecAction_zero_pair_of_natAbs_ne`, `not_injective_vecAddChar_one`.

## References

* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) **100**
  (1974), 171–193.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  $L$-Functions*, Proc. Sympos. Pure Math. **33**, Part 1, Amer. Math. Soc., 1979, pp. 209–212.
* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
-/

public section

open scoped BigOperators NumberField

namespace PaperLib.Automorphic.CharacterOrbit

/-! ### Section 1: Vector Additive Characters over a Commutative $F$-Algebra -/

section AlgebraVecAddChar

variable {n : ℕ} {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]

/-- Vector additive character on $A^n$ attached to $\psi : A \to \mathbb{C}^\times$ and a row
vector $\xi \in F^n$: $v \mapsto \psi\bigl(\sum_{i=1}^n \mathrm{algebraMap}(F, A)(\xi_i)\,v_i
\bigr)$. -/
@[expose] def vecAddChar (ψ : AddChar A ℂ) (ξ : Fin n → F) : AddChar (Fin n → A) ℂ where
  toFun v := ψ (∑ i : Fin n, algebraMap F A (ξ i) * v i)
  map_zero_eq_one' := by
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Definitional unfolding of `vecAddChar` as a function `(Fin n → A) → ℂ`. -/
theorem vecAddChar_def (ψ : AddChar A ℂ) (ξ : Fin n → F) :
    ⇑(vecAddChar ψ ξ) = fun v : Fin n → A ↦ ψ (∑ i : Fin n, algebraMap F A (ξ i) * v i) := rfl

/-- Pointwise evaluation formula for `vecAddChar`. -/
theorem vecAddChar_apply (ψ : AddChar A ℂ) (ξ : Fin n → F) (v : Fin n → A) :
    vecAddChar ψ ξ v = ψ (∑ i : Fin n, algebraMap F A (ξ i) * v i) := rfl

/-- At the zero parameter $\xi = 0$, `vecAddChar ψ 0` is the trivial character `1`. -/
@[simp, grind =]
theorem vecAddChar_zero (ψ : AddChar A ℂ) : vecAddChar ψ (0 : Fin n → F) = 1 := by
  ext v
  simp only [vecAddChar_apply, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
    AddChar.map_zero_eq_one, one_apply]

/-- Additivity in $\xi$ becomes character multiplication:
`vecAddChar ψ (ξ₁ + ξ₂) = vecAddChar ψ ξ₁ * vecAddChar ψ ξ₂`. -/
@[simp, grind =]
theorem vecAddChar_add (ψ : AddChar A ℂ) (ξ₁ ξ₂ : Fin n → F) :
    vecAddChar ψ (ξ₁ + ξ₂) = vecAddChar ψ ξ₁ * vecAddChar ψ ξ₂ := by
  ext v
  simp only [vecAddChar_apply, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul, mul_apply]

/-- Negating the parameter $\xi$ agrees pointwise with negating the vector argument $v$. -/
theorem vecAddChar_neg_apply (ψ : AddChar A ℂ) (ξ : Fin n → F) (v : Fin n → A) :
    vecAddChar ψ (-ξ) v = vecAddChar ψ ξ (-v) := by
  rw [vecAddChar_apply, vecAddChar_apply]
  refine congrArg ψ (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Pi.neg_apply, map_neg, neg_mul, mul_neg]

/-- At the trivial base character $\psi = 1$, `vecAddChar 1 ξ` is identically `1`. -/
@[simp, grind =]
theorem vecAddChar_one_char (ξ : Fin n → F) : vecAddChar (1 : AddChar A ℂ) ξ = 1 := by
  ext v
  simp only [vecAddChar_apply, one_apply]

/-- Evaluation of `vecAddChar ψ ξ` at a single-coordinate vector `Pi.single i a`. -/
@[simp, grind =]
theorem vecAddChar_single (ψ : AddChar A ℂ) (ξ : Fin n → F) (i : Fin n) (a : A) :
    vecAddChar ψ ξ (Pi.single i a) = ψ (algebraMap F A (ξ i) * a) := by
  rw [vecAddChar_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- Group homomorphism `Multiplicative (Fin n → F) →* AddChar (Fin n → A) ℂ` bundling
$\xi \mapsto \mathrm{vecAddChar}\ \psi\ \xi$. -/
@[expose] def vecAddCharHom (ψ : AddChar A ℂ) :
    Multiplicative (Fin n → F) →* AddChar (Fin n → A) ℂ where
  toFun x := vecAddChar ψ x.toAdd
  map_one' := by
    rw [toAdd_one]
    exact vecAddChar_zero ψ
  map_mul' x y := by
    rw [toAdd_mul]
    exact vecAddChar_add ψ x.toAdd y.toAdd

/-- Definitional unfolding of `vecAddCharHom`. -/
theorem vecAddCharHom_def (ψ : AddChar A ℂ) (x : Multiplicative (Fin n → F)) :
    vecAddCharHom ψ x = vecAddChar ψ x.toAdd := rfl

@[simp, grind =]
theorem vecAddCharHom_ofAdd (ψ : AddChar A ℂ) (ξ : Fin n → F) :
    vecAddCharHom ψ (Multiplicative.ofAdd ξ) = vecAddChar ψ ξ := rfl

/-- At $\psi = 1$, `vecAddCharHom` is the trivial monoid homomorphism `1`. -/
theorem vecAddCharHom_one_char :
    vecAddCharHom (n := n) (F := F) (1 : AddChar A ℂ) = 1 :=
  DFunLike.ext _ _ fun x ↦ by rw [vecAddCharHom_def, vecAddChar_one_char, MonoidHom.one_apply]

/-- Rationality vanishing: if $\psi$ vanishes (takes value $1$) on the image of $F$ in $A$, then
`vecAddChar ψ ξ` takes value $1$ on every $F$-rational vector in $A^n$. -/
theorem vecAddChar_algebraMap_eq_one {ψ : AddChar A ℂ}
    (hψ : ∀ x : F, ψ (algebraMap F A x) = 1) (ξ v : Fin n → F) :
    vecAddChar ψ ξ (fun i ↦ algebraMap F A (v i)) = 1 := by
  rw [vecAddChar_apply]
  have hsum : (∑ i : Fin n, algebraMap F A (ξ i) * algebraMap F A (v i)) =
      algebraMap F A (∑ i : Fin n, ξ i * v i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_mul (algebraMap F A) (ξ i) (v i)).symm
  rw [hsum]
  exact hψ (∑ i : Fin n, ξ i * v i)

/-- **$\mathrm{GL}_n(F)$-Conjugation Equivariance of `vecAddChar`**: evaluating `vecAddChar ψ ξ` on
`(Matrix.map γ.val (algebraMap F A)).mulVec v` coincides with evaluating
`vecAddChar ψ (charVecAction ξ γ)` on `v`. -/
@[simp, grind =]
theorem vecAddChar_mulVec (ψ : AddChar A ℂ) (ξ : Fin n → F)
    (γ : Matrix.GeneralLinearGroup (Fin n) F) (v : Fin n → A) :
    vecAddChar ψ ξ ((Matrix.map γ.val (algebraMap F A)).mulVec v) =
      vecAddChar ψ (charVecAction ξ γ) v := by
  rw [vecAddChar_apply, vecAddChar_apply]
  refine congrArg ψ ?_
  change dotProduct (fun i ↦ algebraMap F A (ξ i))
      ((Matrix.map γ.val (algebraMap F A)).mulVec v) =
    dotProduct (fun j ↦ algebraMap F A (charVecAction ξ γ j)) v
  rw [Matrix.dotProduct_mulVec]
  refine congrArg (fun u ↦ dotProduct u v) ?_
  ext j
  change (∑ i : Fin n, algebraMap F A (ξ i) * algebraMap F A (γ.val i j)) =
    algebraMap F A (charVecAction ξ γ j)
  rw [charVecAction_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul (algebraMap F A) (ξ i) (γ.val i j)).symm

/-- Mirabolic stabilizer invariance of the standard generic character `vecAddChar ψ (stdGenericVec
m F)`: if $\gamma \in P_{m+1}(F)$, then $\psi_{e_{m+1}}(\gamma v) = \psi_{e_{m+1}}(v)$. -/
theorem vecAddChar_stdGenericVec_mulVec_of_mem_stabilizer {m : ℕ} (ψ : AddChar A ℂ)
    {γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hγ : γ ∈ stdGenericStabilizer m F)
    (v : Fin (m + 1) → A) :
    vecAddChar ψ (stdGenericVec m F) ((Matrix.map γ.val (algebraMap F A)).mulVec v) =
      vecAddChar ψ (stdGenericVec m F) v := by
  rw [vecAddChar_mulVec, (mem_stdGenericStabilizer_iff_charVecAction γ).mp hγ]

/-- Unitarity preservation for `vecAddChar`: if $\|\psi(a)\| = 1$ for all $a \in A$, then
$\|\mathrm{vecAddChar}\ \psi\ \xi\ v\| = 1$ for all $v \in A^n$. -/
theorem norm_vecAddChar {ψ : AddChar A ℂ} (hψ : ∀ a : A, ‖ψ a‖ = 1) (ξ : Fin n → F)
    (v : Fin n → A) : ‖vecAddChar ψ ξ v‖ = 1 :=
  hψ (∑ i : Fin n, algebraMap F A (ξ i) * v i)

/-- Continuity preservation for `vecAddChar` over any topological ring $A$. -/
theorem continuous_vecAddChar [TopologicalSpace A] [IsTopologicalRing A] {ψ : AddChar A ℂ}
    (hψ : Continuous ψ) (ξ : Fin n → F) : Continuous (vecAddChar ψ ξ) :=
  hψ.comp (by fun_prop)

end AlgebraVecAddChar

/-! ### Section 2: Unconditional Global Adelic Mirabolic Characters on Number Fields -/

section GlobalAdelicMirabolic

variable {F : Type*} [Field F] [NumberField F]

/-- Global adelic character on $\mathbb{A}_F^n$ parameterized by $\xi \in F^n$, pairing against
Tate's standard global additive character `NumberField.AdelicTamagawa.globalStdAddChar F`. -/
@[expose] noncomputable def adelicMirabolicChar (n : ℕ) (ξ : Fin n → F) :
    AddChar (Fin n → NumberField.AdeleRing (𝓞 F) F) ℂ :=
  vecAddChar (NumberField.AdelicTamagawa.globalStdAddChar F) ξ

/-- Definitional unfolding of `adelicMirabolicChar`. -/
theorem adelicMirabolicChar_def (n : ℕ) (ξ : Fin n → F) :
    adelicMirabolicChar n ξ = vecAddChar (NumberField.AdelicTamagawa.globalStdAddChar F) ξ := rfl

/-- Pointwise evaluation formula for `adelicMirabolicChar`. -/
theorem adelicMirabolicChar_apply (n : ℕ) (ξ : Fin n → F)
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    adelicMirabolicChar n ξ v =
      NumberField.AdelicTamagawa.globalStdAddChar F
        (∑ i : Fin n, algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ i) * v i) := rfl

@[simp, grind =]
theorem adelicMirabolicChar_zero (n : ℕ) : adelicMirabolicChar n (0 : Fin n → F) = 1 := by
  rw [adelicMirabolicChar_def, vecAddChar_zero]

/-- Parameter additivity for `adelicMirabolicChar`. -/
theorem adelicMirabolicChar_add (n : ℕ) (ξ₁ ξ₂ : Fin n → F) :
    adelicMirabolicChar n (ξ₁ + ξ₂) = adelicMirabolicChar n ξ₁ * adelicMirabolicChar n ξ₂ := by
  rw [adelicMirabolicChar_def, adelicMirabolicChar_def, adelicMirabolicChar_def, vecAddChar_add]

/-- Single-coordinate evaluation of `adelicMirabolicChar`. -/
theorem adelicMirabolicChar_single (n : ℕ) (ξ : Fin n → F) (i : Fin n)
    (a : NumberField.AdeleRing (𝓞 F) F) :
    adelicMirabolicChar n ξ (Pi.single i a) =
      NumberField.AdelicTamagawa.globalStdAddChar F
        (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ i) * a) := by
  rw [adelicMirabolicChar_def, vecAddChar_single]

/-- `adelicMirabolicChar n ξ` is continuous on $\mathbb{A}_F^n$. -/
@[continuity, fun_prop]
theorem continuous_adelicMirabolicChar (n : ℕ) (ξ : Fin n → F) :
    Continuous (adelicMirabolicChar n ξ) :=
  continuous_vecAddChar (NumberField.AdelicTamagawa.continuous_globalStdAddChar F) ξ

/-- `adelicMirabolicChar n ξ` is unitary (`‖adelicMirabolicChar n ξ v‖ = 1`) on $\mathbb{A}_F^n$. -/
@[simp, grind =]
theorem norm_adelicMirabolicChar (n : ℕ) (ξ : Fin n → F)
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    ‖adelicMirabolicChar n ξ v‖ = 1 :=
  norm_vecAddChar (NumberField.AdelicTamagawa.norm_globalStdAddChar F) ξ v

/-- **Global Rationality Vanishing**: `adelicMirabolicChar n ξ` takes value $1$ on every principal
rational vector `fun i ↦ algebraMap F (NumberField.AdeleRing (𝓞 F) F) (x i)`. -/
theorem adelicMirabolicChar_algebraMap_eq_one (n : ℕ) (ξ x : Fin n → F) :
    adelicMirabolicChar n ξ
      (fun i ↦ algebraMap F (NumberField.AdeleRing (𝓞 F) F) (x i)) = 1 :=
  vecAddChar_algebraMap_eq_one (NumberField.AdelicTamagawa.globalStdAddChar_algebraMap_eq_one F)
    ξ x

/-- **$\mathrm{GL}_n(F)$-Conjugation Equivariance on $\mathbb{A}_F^n$**:
$\psi_{F, \xi}(\gamma v) = \psi_{F, \xi \gamma}(v)$. -/
theorem adelicMirabolicChar_mulVec (n : ℕ) (ξ : Fin n → F)
    (γ : Matrix.GeneralLinearGroup (Fin n) F)
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    adelicMirabolicChar n ξ
      ((Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v) =
        adelicMirabolicChar n (charVecAction ξ γ) v := by
  rw [adelicMirabolicChar_def, adelicMirabolicChar_def, vecAddChar_mulVec]

/-- Mirabolic stabilizer invariance for `adelicMirabolicChar (m + 1) (stdGenericVec m F)`. -/
theorem adelicMirabolicChar_stdGenericVec_mulVec_of_mem_stabilizer {m : ℕ}
    {γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hγ : γ ∈ stdGenericStabilizer m F)
    (v : Fin (m + 1) → NumberField.AdeleRing (𝓞 F) F) :
    adelicMirabolicChar (m + 1) (stdGenericVec m F)
      ((Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v) =
        adelicMirabolicChar (m + 1) (stdGenericVec m F) v := by
  rw [adelicMirabolicChar_def]
  exact vecAddChar_stdGenericVec_mulVec_of_mem_stabilizer
    (NumberField.AdelicTamagawa.globalStdAddChar F) hγ v

/-- **Shalika Orbit Reduction for Adelic Characters**: every nonzero rational character
`adelicMirabolicChar (m + 1) ξ` ($\xi \neq 0$) is obtained from the single standard generic
character `adelicMirabolicChar (m + 1) (stdGenericVec m F)` via left column multiplication by an
explicit $\gamma \in \mathrm{GL}_{m+1}(F)$. -/
theorem adelicMirabolicChar_eq_stdGenericVec_mulVec {m : ℕ} {ξ : Fin (m + 1) → F} (hξ : ξ ≠ 0) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
      ∀ v : Fin (m + 1) → NumberField.AdeleRing (𝓞 F) F,
        adelicMirabolicChar (m + 1) ξ v =
          adelicMirabolicChar (m + 1) (stdGenericVec m F)
            ((Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v) := by
  obtain ⟨γ, hγ⟩ := exists_gl_charVecAction_stdGenericVec_eq hξ
  refine ⟨γ, fun v ↦ ?_⟩
  rw [adelicMirabolicChar_mulVec, hγ]

/-- **Injectivity of `adelicMirabolicChar` in $\xi \in F^n$**: distinct rational vectors induce
distinct additive characters of $\mathbb{A}_F^n$. -/
theorem adelicMirabolicChar_injective (n : ℕ) :
    Function.Injective (adelicMirabolicChar (F := F) n) := by
  obtain ⟨_, _, a₀, ha₀⟩ := NumberField.AdelicTamagawa.isSmoothUnitaryAddChar_globalStdAddChar F
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    rw [h0, AddChar.map_zero_eq_one] at ha₀
    exact ha₀ rfl
  intro ξ₁ ξ₂ h
  ext i
  have hval : ∀ a : NumberField.AdeleRing (𝓞 F) F,
      NumberField.AdelicTamagawa.globalStdAddChar F
          (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i) * a) =
        NumberField.AdelicTamagawa.globalStdAddChar F
          (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₂ i) * a) := by
    intro a
    have hpt : adelicMirabolicChar n ξ₁ (Pi.single i a) =
        adelicMirabolicChar n ξ₂ (Pi.single i a) :=
      congrArg (fun χ : AddChar (Fin n → NumberField.AdeleRing (𝓞 F) F) ℂ ↦ χ (Pi.single i a)) h
    rwa [adelicMirabolicChar_single, adelicMirabolicChar_single] at hpt
  have hchar :
      NumberField.AdelicTamagawa.globalDualityCharacter F
          (Multiplicative.ofAdd (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i))) =
        NumberField.AdelicTamagawa.globalDualityCharacter F
          (Multiplicative.ofAdd (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₂ i))) :=
    PontryaginDual.ext fun y ↦ Subtype.ext (hval y.toAdd)
  have halg :
      algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i) =
        algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₂ i) :=
    Multiplicative.ofAdd.injective
      (NumberField.AdelicTamagawa.globalDualityCharacter_injective F hchar)
  by_contra hne
  have hsub : algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i - ξ₂ i) = 0 := by
    rw [map_sub, halg, sub_self]
  have hone : (1 : NumberField.AdeleRing (𝓞 F) F) = 0 := by
    calc
      (1 : NumberField.AdeleRing (𝓞 F) F) =
          algebraMap F (NumberField.AdeleRing (𝓞 F) F) ((ξ₁ i - ξ₂ i) * (ξ₁ i - ξ₂ i)⁻¹) := by
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      _ = algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i - ξ₂ i) *
            algebraMap F (NumberField.AdeleRing (𝓞 F) F) (ξ₁ i - ξ₂ i)⁻¹ :=
        map_mul _ _ _
      _ = 0 := by rw [hsub, zero_mul]
  exact ha₀_ne (by
    calc
      a₀ = 1 * a₀ := (one_mul a₀).symm
      _ = 0 * a₀ := by rw [hone]
      _ = 0 := zero_mul a₀)

/-- `adelicMirabolicChar n ξ` equals the trivial character `1` if and only if $\xi = 0$. -/
@[simp, grind =]
theorem adelicMirabolicChar_eq_one_iff (n : ℕ) (ξ : Fin n → F) :
    adelicMirabolicChar n ξ = 1 ↔ ξ = 0 := by
  rw [← adelicMirabolicChar_zero (F := F) n]
  exact (adelicMirabolicChar_injective (F := F) n).eq_iff

/-- Canonical global adelic character attached to a mirabolic right coset
$c \in P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F)$. -/
@[expose] noncomputable def adelicMirabolicCharOfRightCoset (m : ℕ) (c : MirabolicRightCoset m F) :
    AddChar (Fin (m + 1) → NumberField.AdeleRing (𝓞 F) F) ℂ :=
  adelicMirabolicChar (m + 1) (mirabolicRightCosetEquivNonzeroVec m F c).val

/-- Definitional unfolding of `adelicMirabolicCharOfRightCoset`. -/
theorem adelicMirabolicCharOfRightCoset_def (m : ℕ) (c : MirabolicRightCoset m F) :
    adelicMirabolicCharOfRightCoset m c =
      adelicMirabolicChar (m + 1) (mirabolicRightCosetEquivNonzeroVec m F c).val := rfl

/-- On a coset representative $\gamma \in \mathrm{GL}_{m+1}(F)$, `adelicMirabolicCharOfRightCoset`
acts by $v \mapsto \psi_{F, e_{m+1}}(\gamma v)$. -/
theorem adelicMirabolicCharOfRightCoset_mk_apply (m : ℕ)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F)
    (v : Fin (m + 1) → NumberField.AdeleRing (𝓞 F) F) :
    adelicMirabolicCharOfRightCoset m (mirabolicRightCosetMk γ) v =
      adelicMirabolicChar (m + 1) (stdGenericVec m F)
        ((Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v) := by
  rw [adelicMirabolicCharOfRightCoset_def, mirabolicRightCosetEquivNonzeroVec_mk_val,
    adelicMirabolicChar_mulVec]

/-- Every mirabolic right coset $c \in P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F)$ induces a
nontrivial character of $\mathbb{A}_F^{m+1}$. -/
theorem adelicMirabolicCharOfRightCoset_ne_one (m : ℕ) (c : MirabolicRightCoset m F) :
    adelicMirabolicCharOfRightCoset m c ≠ 1 := by
  rw [adelicMirabolicCharOfRightCoset_def, ne_eq, adelicMirabolicChar_eq_one_iff]
  exact (mirabolicRightCosetEquivNonzeroVec m F c).property

/-- Distinct mirabolic right cosets in $P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F)$ induce distinct
additive characters on $\mathbb{A}_F^{m+1}$. -/
theorem adelicMirabolicCharOfRightCoset_injective (m : ℕ) :
    Function.Injective (adelicMirabolicCharOfRightCoset (F := F) m) := by
  intro c₁ c₂ h
  have hval := adelicMirabolicChar_injective (F := F) (m + 1) h
  exact (mirabolicRightCosetEquivNonzeroVec m F).injective (Subtype.ext hval)

/-- **Unique Mirabolic Coset Parameterization of Nontrivial Rational Characters**: every nonzero
$\xi \in F^{m+1}$ corresponds to a unique mirabolic right coset
$c \in P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F)$ with
`adelicMirabolicCharOfRightCoset m c = adelicMirabolicChar (m + 1) ξ`. -/
theorem existsUnique_mirabolicRightCoset_adelicMirabolicChar_eq {m : ℕ}
    {ξ : Fin (m + 1) → F} (hξ : ξ ≠ 0) :
    ∃! c : MirabolicRightCoset m F,
      adelicMirabolicCharOfRightCoset m c = adelicMirabolicChar (m + 1) ξ := by
  refine ⟨(mirabolicRightCosetEquivNonzeroVec m F).symm ⟨ξ, hξ⟩, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    rw [adelicMirabolicCharOfRightCoset_def, Equiv.apply_symm_apply]
  · dsimp only at hc
    apply adelicMirabolicCharOfRightCoset_injective (F := F) m
    rw [hc, adelicMirabolicCharOfRightCoset_def, Equiv.apply_symm_apply]

end GlobalAdelicMirabolic

/-- The vector orthogonal subgroup $(F^n)^\perp \le \mathbb{A}_F^n$ cut out by vanishing of all
rational characters `adelicMirabolicChar n ξ`. -/
@[expose] noncomputable def adelicVecPrincipalOrtho (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddSubgroup (Fin n → NumberField.AdeleRing (𝓞 F) F) where
  carrier := {v | ∀ ξ : Fin n → F, adelicMirabolicChar n ξ v = 1}
  zero_mem' ξ := AddChar.map_zero_eq_one (adelicMirabolicChar n ξ)
  add_mem' {v w} hv hw ξ := by
    change adelicMirabolicChar n ξ (v + w) = 1
    rw [AddChar.map_add_eq_mul, hv ξ, hw ξ, mul_one]
  neg_mem' {v} hv ξ := by
    change adelicMirabolicChar n ξ (-v) = 1
    have hmul : adelicMirabolicChar n ξ (-v) * adelicMirabolicChar n ξ v = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [hv ξ, mul_one] at hmul

/-- Definitional unfolding of `adelicVecPrincipalOrtho`. -/
theorem adelicVecPrincipalOrtho_def (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (adelicVecPrincipalOrtho F n : Set (Fin n → NumberField.AdeleRing (𝓞 F) F)) =
      {v | ∀ ξ : Fin n → F, adelicMirabolicChar n ξ v = 1} := rfl

section GlobalAdelicOrtho

variable {F : Type*} [Field F] [NumberField F]

@[grind =]
theorem mem_adelicVecPrincipalOrtho_iff {n : ℕ}
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    v ∈ adelicVecPrincipalOrtho F n ↔
      ∀ ξ : Fin n → F, adelicMirabolicChar n ξ v = 1 := Iff.rfl

/-- Every principal rational vector belongs to `adelicVecPrincipalOrtho F n`. -/
theorem algebraMapVec_mem_adelicVecPrincipalOrtho (n : ℕ) (x : Fin n → F) :
    (fun i ↦ algebraMap F (NumberField.AdeleRing (𝓞 F) F) (x i)) ∈
      adelicVecPrincipalOrtho F n :=
  fun ξ ↦ adelicMirabolicChar_algebraMap_eq_one n ξ x

/-- `adelicVecPrincipalOrtho F n` is closed under $\mathrm{GL}_n(F)$ column transformations. -/
theorem mulVec_mem_adelicVecPrincipalOrtho {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) F)
    {v : Fin n → NumberField.AdeleRing (𝓞 F) F} (hv : v ∈ adelicVecPrincipalOrtho F n) :
    (Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v ∈
      adelicVecPrincipalOrtho F n := by
  intro ξ
  rw [adelicMirabolicChar_mulVec]
  exact hv (charVecAction ξ γ)

/-- **Exact Vector Pontryagin Orthogonal $(F^n)^\perp = F^n$**: an adelic vector
$v \in \mathbb{A}_F^n$ pairs trivially against `adelicMirabolicChar n ξ` for all $\xi \in F^n$ if
and only if every coordinate $v_i$ belongs to `NumberField.AdeleRing.principalSubgroup (𝓞 F) F`. -/
theorem adelicVecPrincipalOrtho_eq_rational {n : ℕ}
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    (∀ ξ : Fin n → F, adelicMirabolicChar n ξ v = 1) ↔
      ∀ i : Fin n, v i ∈ NumberField.AdeleRing.principalSubgroup (𝓞 F) F := by
  refine ⟨fun hv i ↦ ?_, fun hrat ξ ↦ ?_⟩
  · rw [← NumberField.AdelicTamagawa.principalOrthoSubgroup_eq_principalSubgroup F,
      NumberField.AdelicTamagawa.mem_principalOrthoSubgroup_iff]
    intro x
    have hsingle := hv (Pi.single i x)
    rw [adelicMirabolicChar_apply, Finset.sum_eq_single i] at hsingle
    · rwa [Pi.single_eq_same] at hsingle
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  · choose x hx using hrat
    have hv_eq : v = fun i ↦ algebraMap F (NumberField.AdeleRing (𝓞 F) F) (x i) :=
      funext fun i ↦ (hx i).symm
    rw [hv_eq]
    exact adelicMirabolicChar_algebraMap_eq_one n ξ x

/-- Subgroup-level formulation of `adelicVecPrincipalOrtho_eq_rational`. -/
theorem mem_adelicVecPrincipalOrtho_iff_forall_mem_principalSubgroup {n : ℕ}
    (v : Fin n → NumberField.AdeleRing (𝓞 F) F) :
    v ∈ adelicVecPrincipalOrtho F n ↔
      ∀ i : Fin n, v i ∈ NumberField.AdeleRing.principalSubgroup (𝓞 F) F :=
  adelicVecPrincipalOrtho_eq_rational v

/-- **Single-Orbit Rationality Criterion**: for $m + 1 \ge 1$, an adelic vector
$v \in \mathbb{A}_F^{m+1}$ has all coordinates in $F$ if and only if the single generic character
`adelicMirabolicChar (m + 1) (stdGenericVec m F)` takes value $1$ on every
$\mathrm{GL}_{m+1}(F)$-translate $\gamma v$. -/
theorem forall_gl_adelicMirabolicChar_stdGenericVec_eq_one_iff {m : ℕ}
    (v : Fin (m + 1) → NumberField.AdeleRing (𝓞 F) F) :
    (∀ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
        adelicMirabolicChar (m + 1) (stdGenericVec m F)
          ((Matrix.map γ.val (algebraMap F (NumberField.AdeleRing (𝓞 F) F))).mulVec v) = 1) ↔
      ∀ i : Fin (m + 1), v i ∈ NumberField.AdeleRing.principalSubgroup (𝓞 F) F := by
  rw [← adelicVecPrincipalOrtho_eq_rational]
  refine ⟨fun hgl ξ ↦ ?_, fun hv γ ↦ ?_⟩
  · by_cases hξ : ξ = 0
    · rw [hξ, adelicMirabolicChar_zero, one_apply]
    · obtain ⟨γ, hγ⟩ := adelicMirabolicChar_eq_stdGenericVec_mulVec hξ
      rw [hγ v]
      exact hgl γ
  · rw [adelicMirabolicChar_mulVec]
    exact hv (charVecAction (stdGenericVec m F) γ)

end GlobalAdelicOrtho

/-! ### Section 3: Concrete Classical Witnesses and Proved Sharpness Results -/

section ConcreteWitnessesAndSharpness

/-- Explicit matrix $\begin{pmatrix} 1 & 0 \\ 2 & 3 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Q})$
sending `stdGenericVec 1 ℚ = ![0, 1]` to `![2, 3]`. -/
@[expose] def ratGL2Witness23 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  bottomRowGL (fun _ : Fin 1 ↦ (2 : ℚ)) (Units.mk0 (3 : ℚ) (by norm_num))

/-- Definitional unfolding of `ratGL2Witness23`. -/
theorem ratGL2Witness23_def :
    ratGL2Witness23 = bottomRowGL (fun _ : Fin 1 ↦ (2 : ℚ)) (Units.mk0 (3 : ℚ) (by norm_num)) :=
  rfl

/-- `ratGL2Witness23` maps `stdGenericVec 1 ℚ` to the rational vector `![2, 3]`. -/
theorem charVecAction_stdGenericVec_ratGL2Witness23 :
    charVecAction (stdGenericVec 1 ℚ) ratGL2Witness23 = ![2, 3] := by
  rw [ratGL2Witness23_def, charVecAction_stdGenericVec_bottomRowGL]
  refine funext fun j ↦ ?_
  fin_cases j
  · rfl
  · rfl

/-- Determinant of `ratGL2Witness23` equals `3`. -/
theorem det_ratGL2Witness23 : ratGL2Witness23.val.det = 3 := by
  rw [Matrix.det_fin_two, ratGL2Witness23_def, bottomRowGL_def]
  have h00 : bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (0 : Fin 1).castSucc
      (0 : Fin 1).castSucc = 1 := by
    rw [bottomRowMatrix_castSucc_castSucc]
    simp only [↓reduceIte]
  have h01 : bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (0 : Fin 1).castSucc (Fin.last 1) = 0 :=
    bottomRowMatrix_castSucc_last _ _ _
  have h11 : bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (Fin.last 1) (Fin.last 1) = 3 :=
    bottomRowMatrix_last_last _ _
  change bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (0 : Fin 1).castSucc (0 : Fin 1).castSucc *
      bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (Fin.last 1) (Fin.last 1) -
    bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (0 : Fin 1).castSucc (Fin.last 1) *
      bottomRowMatrix (fun _ : Fin 1 ↦ (2 : ℚ)) 3 (Fin.last 1) (0 : Fin 1).castSucc = 3
  rw [h00, h01, h11]
  ring

/-- Explicit matrix in $\mathrm{GL}_3(\mathbb{Q})$ sending `stdGenericVec 2 ℚ = ![0, 0, 1]` to
`![1, -2, 5]`. -/
@[expose] def ratGL3Witness1Neg25 : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  bottomRowGL ![1, -2] (Units.mk0 (5 : ℚ) (by norm_num))

/-- Definitional unfolding of `ratGL3Witness1Neg25`. -/
theorem ratGL3Witness1Neg25_def :
    ratGL3Witness1Neg25 = bottomRowGL ![1, -2] (Units.mk0 (5 : ℚ) (by norm_num)) := rfl

/-- `ratGL3Witness1Neg25` maps `stdGenericVec 2 ℚ` to the rational vector `![1, -2, 5]`. -/
theorem charVecAction_stdGenericVec_ratGL3Witness1Neg25 :
    charVecAction (stdGenericVec 2 ℚ) ratGL3Witness1Neg25 = ![1, -2, 5] := by
  rw [ratGL3Witness1Neg25_def, charVecAction_stdGenericVec_bottomRowGL]
  refine funext fun j ↦ ?_
  fin_cases j
  · rfl
  · rfl
  · rfl

/-- Right-coset class evaluation of `ratGL3Witness1Neg25` under
`mirabolicRightCosetEquivNonzeroVec`. -/
theorem mirabolicRightCosetEquivNonzeroVec_ratGL3Witness1Neg25 :
    (mirabolicRightCosetEquivNonzeroVec 2 ℚ (mirabolicRightCosetMk ratGL3Witness1Neg25)).val =
      ![1, -2, 5] := by
  rw [mirabolicRightCosetEquivNonzeroVec_mk_val]
  exact charVecAction_stdGenericVec_ratGL3Witness1Neg25

/-- Explicit coordinate-swap witness in $\mathrm{GL}_2(\mathbb{Q})$ sending `![0, 1]` to `![3, 0]`
(where the final coordinate vanishes, exercising the permutation factor in `glOfCoordUnit`). -/
@[expose] def ratGL2SwapWitness30 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  glOfCoordUnit (![3, 0] : Fin 2 → ℚ) 0 (Units.mk0 (3 : ℚ) (by norm_num))

/-- Definitional unfolding of `ratGL2SwapWitness30`. -/
theorem ratGL2SwapWitness30_def :
    ratGL2SwapWitness30 = glOfCoordUnit (![3, 0] : Fin 2 → ℚ) 0 (Units.mk0 (3 : ℚ) (by norm_num)) :=
  rfl

/-- `ratGL2SwapWitness30` maps `stdGenericVec 1 ℚ` to `![3, 0]`. -/
theorem charVecAction_stdGenericVec_ratGL2SwapWitness30 :
    charVecAction (stdGenericVec 1 ℚ) ratGL2SwapWitness30 = ![3, 0] := by
  rw [ratGL2SwapWitness30_def]
  exact charVecAction_stdGenericVec_glOfCoordUnit (![3, 0] : Fin 2 → ℚ) 0
    (Units.mk0 (3 : ℚ) (by norm_num)) rfl

/-- Distinct right cosets for `ratGL2Witness23` and `ratGL2SwapWitness30`. -/
theorem mirabolicRightCosetMk_ratGL2Witness23_ne_swapWitness30 :
    mirabolicRightCosetMk ratGL2Witness23 ≠ mirabolicRightCosetMk ratGL2SwapWitness30 := by
  rw [ne_eq, mirabolicRightCosetMk_eq_iff, ← charVecAction_stdGenericVec_eq_lastRow,
    ← charVecAction_stdGenericVec_eq_lastRow, charVecAction_stdGenericVec_ratGL2Witness23,
    charVecAction_stdGenericVec_ratGL2SwapWitness30]
  intro h
  have h0 : (![2, 3] : Fin 2 → ℚ) 0 = (![3, 0] : Fin 2 → ℚ) 0 := congrFun h 0
  norm_num at h0

/-- Explicit invertible Gaussian-rational unit $1 + i \in \mathbb{Q}(i)^\times$ with inverse
$\frac{1}{2} - \frac{1}{2} i$. -/
@[expose] def gaussianOneAddIUnit : (QuadraticAlgebra ℚ (-1 : ℚ) 0)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨2⁻¹, -2⁻¹⟩
  val_inv := QuadraticAlgebra.ext
    (by
      rw [QuadraticAlgebra.re_mul]
      change (1 : ℚ) * 2⁻¹ + (-1 : ℚ) * 1 * -2⁻¹ = 1
      norm_num)
    (by
      rw [QuadraticAlgebra.im_mul]
      change (1 : ℚ) * -2⁻¹ + 1 * 2⁻¹ + 0 * 1 * -2⁻¹ = 0
      norm_num)
  inv_val := QuadraticAlgebra.ext
    (by
      rw [QuadraticAlgebra.re_mul]
      change (2⁻¹ : ℚ) * 1 + (-1 : ℚ) * -2⁻¹ * 1 = 1
      norm_num)
    (by
      rw [QuadraticAlgebra.im_mul]
      change (2⁻¹ : ℚ) * 1 + -2⁻¹ * 1 + 0 * -2⁻¹ * 1 = 0
      norm_num)

/-- Definitional unfolding of `gaussianOneAddIUnit`. -/
theorem gaussianOneAddIUnit_def :
    (gaussianOneAddIUnit : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨1, 1⟩ := rfl

/-- Inverse of `gaussianOneAddIUnit` equals $\frac{1}{2} - \frac{1}{2}i$. -/
theorem gaussianOneAddIUnit_inv :
    (↑gaussianOneAddIUnit⁻¹ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨2⁻¹, -2⁻¹⟩ := rfl

/-- Explicit $\mathrm{GL}_2(\mathbb{Q}(i))$ witness mapping `stdGenericVec 1 (ℚ(i))` to
$(i, 1 + i)$. -/
@[expose]
def gaussianGL2Witness : Matrix.GeneralLinearGroup (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  bottomRowGL (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0)) gaussianOneAddIUnit

/-- Definitional unfolding of `gaussianGL2Witness`. -/
theorem gaussianGL2Witness_def :
    gaussianGL2Witness =
      bottomRowGL (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
        gaussianOneAddIUnit := rfl

/-- `gaussianGL2Witness` maps `stdGenericVec 1 (ℚ(i))` to `![⟨0, 1⟩, ⟨1, 1⟩]`. -/
theorem charVecAction_stdGenericVec_gaussianGL2Witness :
    charVecAction (stdGenericVec 1 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) gaussianGL2Witness =
      ![⟨0, 1⟩, ⟨1, 1⟩] := by
  rw [gaussianGL2Witness_def, charVecAction_stdGenericVec_bottomRowGL]
  refine funext fun j ↦ ?_
  fin_cases j
  · rfl
  · rfl

/-- Determinant of `gaussianGL2Witness` equals $1 + i$. -/
theorem det_gaussianGL2Witness : gaussianGL2Witness.val.det = ⟨1, 1⟩ := by
  rw [Matrix.det_fin_two, gaussianGL2Witness_def, bottomRowGL_def]
  have h00 : bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
      gaussianOneAddIUnit (0 : Fin 1).castSucc (0 : Fin 1).castSucc = 1 := by
    rw [bottomRowMatrix_castSucc_castSucc]
    simp only [↓reduceIte]
  have h01 : bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
      gaussianOneAddIUnit (0 : Fin 1).castSucc (Fin.last 1) = 0 :=
    bottomRowMatrix_castSucc_last _ _ _
  have h11 : bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
      gaussianOneAddIUnit (Fin.last 1) (Fin.last 1) = ⟨1, 1⟩ := by
    rw [bottomRowMatrix_last_last, gaussianOneAddIUnit_def]
  change bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
        gaussianOneAddIUnit (0 : Fin 1).castSucc (0 : Fin 1).castSucc *
      bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
        gaussianOneAddIUnit (Fin.last 1) (Fin.last 1) -
    bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
        gaussianOneAddIUnit (0 : Fin 1).castSucc (Fin.last 1) *
      bottomRowMatrix (fun _ : Fin 1 ↦ (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0))
        gaussianOneAddIUnit (Fin.last 1) (0 : Fin 1).castSucc = ⟨1, 1⟩
  rw [h00, h01, h11]
  ring

/-- Canonical rational adele $(1/2_\infty, 0_f) \in \mathbb{A}_{\mathbb{Q}}$ supported purely at the
Archimedean place. -/
@[expose] noncomputable def ratHalfInfiniteAdele : NumberField.AdeleRing (𝓞 ℚ) ℚ :=
  (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) (2⁻¹ : ℚ), 0)

/-- Definitional unfolding of `ratHalfInfiniteAdele`. -/
theorem ratHalfInfiniteAdele_def :
    ratHalfInfiniteAdele =
      (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) (2⁻¹ : ℚ),
        (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) := rfl

/-- Tate's global standard additive character on $\mathbb{A}_{\mathbb{Q}}$ evaluates to $-1$ at
`ratHalfInfiniteAdele`. -/
theorem globalStdAddChar_ratHalfInfiniteAdele :
    NumberField.AdelicTamagawa.globalStdAddChar ℚ ratHalfInfiniteAdele = -1 := by
  rw [NumberField.AdelicTamagawa.globalStdAddChar_apply, ratHalfInfiniteAdele_def]
  have hfin : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      NumberField.AdelicTamagawa.localFiniteStdAddChar v
        ((0 : IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) v)) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by
      rw [IsDedekindDomain.FiniteAdeleRing.zero_apply, AddChar.map_zero_eq_one]
  have hinf : (∏ w : NumberField.InfinitePlace ℚ,
      NumberField.AdelicTamagawa.localInfiniteStdAddChar w
        ((algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) (2⁻¹ : ℚ)) w)) =
      (Real.fourierChar (-(Algebra.trace ℚ ℚ (2⁻¹ : ℚ) : ℝ)) : ℂ) :=
    NumberField.AdelicTamagawa.prod_localInfiniteStdAddChar_algebraMap (F := ℚ) (2⁻¹ : ℚ)
  rw [hfin, mul_one, hinf, Algebra.trace_self_apply, Real.fourierChar_apply]
  have hexp : (↑(2 * Real.pi * -((2⁻¹ : ℚ) : ℝ)) * Complex.I : ℂ) =
      -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- Concrete adele vector `![ratHalfInfiniteAdele, 0]` in $\mathbb{A}_{\mathbb{Q}}^2$. -/
@[expose] noncomputable def ratNontrivialAdeleVec : Fin 2 → NumberField.AdeleRing (𝓞 ℚ) ℚ :=
  ![ratHalfInfiniteAdele, 0]

/-- Definitional unfolding of `ratNontrivialAdeleVec`. -/
theorem ratNontrivialAdeleVec_def : ratNontrivialAdeleVec = ![ratHalfInfiniteAdele, 0] := rfl

/-- Exact evaluation `adelicMirabolicChar 2 ![1, 0] ratNontrivialAdeleVec = -1` over
$\mathbb{Q}$. -/
theorem adelicMirabolicChar_ratNontrivialAdeleVec_eq_neg_one :
    adelicMirabolicChar 2 (![1, 0] : Fin 2 → ℚ) ratNontrivialAdeleVec = -1 := by
  rw [adelicMirabolicChar_apply, Fin.sum_univ_two, ratNontrivialAdeleVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul,
    map_zero, zero_mul, add_zero]
  exact globalStdAddChar_ratHalfInfiniteAdele

/-- Concrete nontrivial global adelic evaluation:
`adelicMirabolicChar 2 ![1, 0] ratNontrivialAdeleVec ≠ 1`. -/
theorem adelicMirabolicChar_ratNontrivialAdeleVec_ne_one :
    adelicMirabolicChar 2 (![1, 0] : Fin 2 → ℚ) ratNontrivialAdeleVec ≠ 1 := by
  rw [adelicMirabolicChar_ratNontrivialAdeleVec_eq_neg_one]
  norm_num

/-- Sharpness of full-orbit testing: `ratNontrivialAdeleVec` pairs trivially (`= 1`) with the
standard generic vector `![0, 1]`, yet `ratNontrivialAdeleVec ∉ adelicVecPrincipalOrtho ℚ 2`. -/
theorem adelicMirabolicChar_stdGenericVec_ratNontrivialAdeleVec_and_not_mem_ortho :
    adelicMirabolicChar 2 (stdGenericVec 1 ℚ) ratNontrivialAdeleVec = 1 ∧
      ratNontrivialAdeleVec ∉ adelicVecPrincipalOrtho ℚ 2 := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [adelicMirabolicChar_apply, Fin.sum_univ_two, ratNontrivialAdeleVec_def]
    have h0 : stdGenericVec 1 ℚ 0 = 0 := stdGenericVec_castSucc 1 ℚ 0
    have h1 : stdGenericVec 1 ℚ 1 = 1 := stdGenericVec_last 1 ℚ
    rw [h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
      zero_mul, mul_zero, add_zero, AddChar.map_zero_eq_one]
  · exact adelicMirabolicChar_ratNontrivialAdeleVec_ne_one (hmem ![1, 0])

/-- Determinant obstruction over $\mathbb{Z}$: any $2 \times 2$ integer matrix with bottom row
`![0, 2]` has even determinant $2 M_{0, 0}$ and therefore non-unit determinant in $\mathbb{Z}$. -/
theorem not_isUnit_det_int_of_lastRow_zero_two (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M 1 = ![0, 2]) : ¬ IsUnit M.det := by
  have h10 : M 1 0 = 0 := congrFun hM 0
  have h11 : M 1 1 = 2 := congrFun hM 1
  rw [Matrix.det_fin_two, h10, h11, mul_zero, sub_zero, Int.isUnit_iff]
  intro hu
  rcases hu with hpos | hneg
  · omega
  · omega

/-- **Sharpness of the Field Hypothesis over $\mathbb{Z}$**: there does not exist
$\gamma \in \mathrm{GL}_2(\mathbb{Z})$ mapping `stdGenericVec 1 ℤ = ![0, 1]` to `![0, 2]`. -/
theorem not_exists_gl_int_charVecAction_stdGenericVec_two :
    ¬ ∃ γ : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      charVecAction (stdGenericVec 1 ℤ) γ = ![0, 2] := by
  rintro ⟨γ, hγ⟩
  rw [charVecAction_stdGenericVec_eq_lastRow] at hγ
  have hmul : γ.val.det * (γ⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hmul' : (γ⁻¹).val.det * γ.val.det = 1 := by
    rw [mul_comm]
    exact hmul
  exact not_isUnit_det_int_of_lastRow_zero_two γ.val hγ
    ⟨⟨γ.val.det, (γ⁻¹).val.det, hmul, hmul'⟩, rfl⟩

/-- Infinitely many distinct $\mathrm{GL}_2(\mathbb{Z})$-orbits on $\mathbb{Z}^2$: whenever
$|a| \neq |b|$, `![0, a]` and `![0, b]` lie in disjoint $\mathrm{GL}_2(\mathbb{Z})$-orbits. -/
theorem not_exists_gl_int_charVecAction_zero_pair_of_natAbs_ne {a b : ℤ}
    (hab : a.natAbs ≠ b.natAbs) :
    ¬ ∃ γ : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      charVecAction (![0, a] : Fin 2 → ℤ) γ = ![0, b] := by
  rintro ⟨γ, hγ⟩
  have hb : b = a * γ.val 1 1 := by
    have h1 := congrFun hγ 1
    rw [charVecAction_apply, Fin.sum_univ_two] at h1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      zero_add] using h1.symm
  have ha : a = b * (γ⁻¹).val 1 1 := by
    have hinv : charVecAction (![0, b] : Fin 2 → ℤ) γ⁻¹ = ![0, a] := by
      rw [← hγ, charVecAction_mul_inv]
    have h1 := congrFun hinv 1
    rw [charVecAction_apply, Fin.sum_univ_two] at h1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      zero_add] using h1.symm
  have hdvd1 : a.natAbs ∣ b.natAbs := by
    rw [hb, Int.natAbs_mul]
    exact dvd_mul_right a.natAbs (γ.val 1 1).natAbs
  have hdvd2 : b.natAbs ∣ a.natAbs := by
    rw [ha, Int.natAbs_mul]
    exact dvd_mul_right b.natAbs ((γ⁻¹).val 1 1).natAbs
  exact hab (Nat.dvd_antisymm hdvd1 hdvd2)

/-- **Sharpness of Nontriviality of the Base Additive Character**: when $\psi = 1$ is the trivial
additive character on $A$, `vecAddChar (1 : AddChar A ℂ)` fails to be injective on
`Fin (m + 1) → F` over any nontrivial commutative ring $F$. -/
theorem not_injective_vecAddChar_one {m : ℕ} {F A : Type*} [CommRing F] [Nontrivial F]
    [CommRing A] [Algebra F A] :
    ¬ Function.Injective
      (vecAddChar (1 : AddChar A ℂ) : (Fin (m + 1) → F) → AddChar (Fin (m + 1) → A) ℂ) := by
  intro hinj
  have heq : vecAddChar (1 : AddChar A ℂ) (0 : Fin (m + 1) → F) =
      vecAddChar (1 : AddChar A ℂ) (stdGenericVec m F) := by
    rw [vecAddChar_one_char, vecAddChar_one_char]
  exact stdGenericVec_ne_zero m F (hinj heq).symm

/-- Degenerate orthogonal collapse: for the trivial additive character $\psi = 1$, every vector in
$A^n$ pairs trivially against `vecAddChar 1 ξ` for all $\xi \in F^n$. -/
theorem vecAddChar_one_ortho_eq_univ {n : ℕ} {F A : Type*} [CommRing F] [CommRing A]
    [Algebra F A] :
    {v : Fin n → A | ∀ ξ : Fin n → F, vecAddChar (1 : AddChar A ℂ) ξ v = 1} = Set.univ := by
  ext v
  simp only [vecAddChar_one_char, one_apply, implies_true, Set.mem_ofPred_eq, Set.mem_univ]

end ConcreteWitnessesAndSharpness

end PaperLib.Automorphic.CharacterOrbit

end
