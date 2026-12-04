module

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Polynomial.ContentIdeal

import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
import Mathlib.RingTheory.Polynomial.Opposites

/-!
# Armendariz Semirings and Rings, Polynomial Annihilators, and Zero Divisors

For an associative unital semiring `R`, we say that `R` is *Armendariz* (`Ring.IsArmendariz R`) if
for all polynomials `f, g : R[X]`, the product relation `f * g = 0` forces pairwise annihilation
`f.coeff i * g.coeff j = 0` for all `i j : ℕ`. Following Armendariz (1974), Rege and Chabert
(1997), Anderson and Camillo (1998), and Kim and Lee (2000), this module develops the foundational
permanence theory, reduced-ring and central-idempotent structure, polynomial annihilator and content
ideal characterizations, and dual-number and matrix separation witnesses:

1. **Definition and zero-divisor instances (`Ring.IsArmendariz`)**: coefficientwise product
   characterization `f * g = 0 ↔ ∀ i j : ℕ, f.coeff i * g.coeff j = 0`, together with instances for
   semirings without nonzero zero divisors (`NoZeroDivisors`) and subsingleton semirings.
2. **Structural permanence**: pullback along injective ring homomorphisms
   (`Ring.IsArmendariz.of_injective`), invariance under semiring isomorphisms
   (`RingEquiv.isArmendariz_iff`), inheritance by subsemirings and subrings, closure and equivalence
   under binary and indexed direct products (`Prod.isArmendariz_iff`, `Pi.isArmendariz_iff`), and
   opposite-semiring duality (`MulOpposite.isArmendariz_iff`).
3. **Anderson--Camillo polynomial permanence**: `R[X]` is Armendariz if and only if `R` is
   Armendariz (`Polynomial.isArmendariz_iff`), proved over arbitrary unital semirings via Kronecker
   substitution `Y ↦ X ^ d`.
4. **Armendariz's theorem for reduced rings and centrality of idempotents**: every reduced semiring
   is reversible, semicommutative, and Armendariz (`Ring.instIsArmendarizOfIsReduced`); conversely,
   every idempotent in an Armendariz ring commutes with all elements and lies in the center
   (`IsIdempotentElem.commute_of_isArmendariz`, `IsIdempotentElem.mem_center_of_isArmendariz`), so
   every Armendariz ring is abelian.
5. **Kim--Lee polynomial annihilator correspondence**: `List.TFAE` equivalence
   (`Ring.isArmendariz_annihilator_tfae`) over `[Semiring R]` between `Ring.IsArmendariz R`,
   coefficientwise decomposition of right polynomial annihilators `Ring.rightAnnihilator {f}`, and
   coefficientwise decomposition of left polynomial annihilators `Ring.leftAnnihilator {g}`,
   extended over `[CommSemiring R]` (`Ring.isArmendariz_comm_tfae`) by the content-ideal product
   criterion `f * g = 0 ↔ f.contentIdeal * g.contentIdeal = ⊥`.
6. **Rege--Chabert dual-number dichotomy and non-Armendariz witnesses**: `DualNumber D` is
   Armendariz over every commutative integral domain `D` (`DualNumber.instIsArmendariz`), making
   `DualNumber ℤ` a nontrivial commutative Armendariz ring that is not reduced
   (`DualNumber.isArmendariz_and_not_isReduced_int`), whereas `DualNumber (ZMod 4)` fails to be
   Armendariz (`DualNumber.not_isArmendariz_zmod_four`) and `Matrix (Fin 2) (Fin 2) R` is never
   Armendariz over a nontrivial ring `R` (`Matrix.not_isArmendariz_fin_two`).

## Main declarations

* `Ring.IsArmendariz`, `Ring.isArmendariz_iff`,
  `Polynomial.mul_eq_zero_of_coeff_mul_eq_zero`, `Polynomial.mul_eq_zero_iff_coeff_mul_eq_zero`,
  `Ring.instIsArmendarizOfNoZeroDivisors`, `Ring.instIsArmendarizOfSubsingleton`.
* `Ring.IsArmendariz.of_injective`, `RingEquiv.isArmendariz_iff`, `Subsemiring.instIsArmendariz`,
  `Subring.instIsArmendariz`, `Ring.instIsArmendarizProd`, `Prod.isArmendariz_iff`,
  `Ring.instIsArmendarizPi`, `Pi.isArmendariz_iff`, `Ring.instIsArmendarizMulOpposite`,
  `MulOpposite.isArmendariz_iff`.
* `Ring.instIsArmendarizPolynomial`, `Polynomial.isArmendariz_iff`.
* `Ring.isArmendariz_of_isReduced`, `Ring.instIsArmendarizOfIsReduced`,
  `IsIdempotentElem.commute_of_isArmendariz`, `IsIdempotentElem.mem_center_of_isArmendariz`,
  `IsIdempotentElem.mem_subsemiringCenter_of_isArmendariz`.
* `Ring.isArmendariz_annihilator_tfae`, `Polynomial.contentIdeal_mul_eq_bot_iff`,
  `Ring.isArmendariz_comm_tfae`.
* `DualNumber.instIsArmendariz`, `DualNumber.isArmendariz_and_not_isReduced_int`,
  `DualNumber.exists_mul_eq_zero_and_coeff_mul_ne_zero_zmod_four`,
  `DualNumber.not_isArmendariz_zmod_four`, `Matrix.not_isArmendariz_fin_two`.
-/

@[expose] public section

open Polynomial

/-! ### 1. Definition and Elementary Instances -/

namespace Ring

/-- An associative unital semiring `R` is *Armendariz* if whenever two polynomials `f, g : R[X]`
satisfy `f * g = 0`, every pair of coefficients satisfies `f.coeff i * g.coeff j = 0`. -/
class IsArmendariz (R : Type*) [Semiring R] : Prop where
  /-- Pairwise vanishing of coefficients of orthogonal polynomials in `R[X]`. -/
  coeff_mul_eq_zero : ∀ ⦃f g : R[X]⦄, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0

section BasicAPI

variable {R : Type*} [Semiring R]

/-- Definitional characterization of `Ring.IsArmendariz R`: `f * g = 0` in `R[X]` implies
`f.coeff i * g.coeff j = 0` for all `i j : ℕ`. -/
@[grind =]
theorem isArmendariz_iff :
    Ring.IsArmendariz R ↔ ∀ f g : R[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0 :=
  ⟨fun h f g hfg ↦ @IsArmendariz.coeff_mul_eq_zero R _ h f g hfg,
    fun h ↦ ⟨fun {_ _} hfg ↦ h _ _ hfg⟩⟩

end BasicAPI

end Ring

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- In any semiring `R`, pairwise vanishing `f.coeff i * g.coeff j = 0` for all `i j : ℕ` forces
`f * g = 0` in `R[X]`. -/
theorem mul_eq_zero_of_coeff_mul_eq_zero {f g : R[X]}
    (h : ∀ i j : ℕ, f.coeff i * g.coeff j = 0) : f * g = 0 := by
  ext n
  rw [coeff_mul, coeff_zero]
  exact Finset.sum_eq_zero fun x _ ↦ h x.1 x.2

/-- Over an Armendariz semiring `R`, two polynomials `f, g : R[X]` satisfy `f * g = 0` if and only
if `f.coeff i * g.coeff j = 0` for all `i j : ℕ`. -/
theorem mul_eq_zero_iff_coeff_mul_eq_zero [Ring.IsArmendariz R] {f g : R[X]} :
    f * g = 0 ↔ ∀ i j : ℕ, f.coeff i * g.coeff j = 0 :=
  ⟨fun hfg ↦ Ring.IsArmendariz.coeff_mul_eq_zero hfg, mul_eq_zero_of_coeff_mul_eq_zero⟩

end Semiring

end Polynomial

namespace Ring

/-- Every semiring without nonzero zero divisors (in particular, every domain and every division
ring) is Armendariz. -/
instance instIsArmendarizOfNoZeroDivisors {R : Type*} [Semiring R] [NoZeroDivisors R] :
    Ring.IsArmendariz R where
  coeff_mul_eq_zero {_ _} hfg i j := by
    rcases mul_eq_zero.mp hfg with rfl | rfl <;> simp

/-- Every subsingleton semiring is trivially Armendariz. -/
instance instIsArmendarizOfSubsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    Ring.IsArmendariz R where
  coeff_mul_eq_zero {_ _} _ _ _ := Subsingleton.elim _ _

end Ring

/-! ### 2. Permanence Under Embeddings, Products, and Opposite Semirings -/

section Permanence

/-- **Injective Pullback**: if `φ : S → R` is an injective semiring homomorphism and `R` is
Armendariz, then `S` is Armendariz. -/
theorem Ring.IsArmendariz.of_injective {S R F : Type*} [Semiring S] [Semiring R]
    [FunLike F S R] [RingHomClass F S R] [Ring.IsArmendariz R] (φ : F)
    (hφ : Function.Injective φ) : Ring.IsArmendariz S where
  coeff_mul_eq_zero {f g} hfg i j := by
    let ψ : S →+* R := φ
    have hmap : f.map ψ * g.map ψ = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have hij := Ring.IsArmendariz.coeff_mul_eq_zero hmap i j
    rw [coeff_map, coeff_map, ← map_mul] at hij
    exact hφ (hij.trans (map_zero ψ).symm)

/-- Semiring isomorphisms preserve and reflect the Armendariz condition. -/
theorem RingEquiv.isArmendariz_iff {S R : Type*} [Semiring S] [Semiring R] (e : S ≃+* R) :
    Ring.IsArmendariz S ↔ Ring.IsArmendariz R :=
  ⟨fun _ ↦ Ring.IsArmendariz.of_injective e.symm e.symm.injective,
    fun _ ↦ Ring.IsArmendariz.of_injective e e.injective⟩

namespace Subsemiring

/-- Every subsemiring of an Armendariz semiring is Armendariz. -/
instance instIsArmendariz {R : Type*} [Semiring R] [Ring.IsArmendariz R]
    (S : Subsemiring R) : Ring.IsArmendariz S :=
  Ring.IsArmendariz.of_injective S.subtype Subtype.val_injective

end Subsemiring

namespace Subring

/-- Every subring of an Armendariz ring is Armendariz. -/
instance instIsArmendariz {R : Type*} [Ring R] [Ring.IsArmendariz R] (S : Subring R) :
    Ring.IsArmendariz S :=
  Ring.IsArmendariz.of_injective S.subtype Subtype.val_injective

end Subring

namespace Ring

/-- Binary direct products of Armendariz semirings are Armendariz. -/
instance instIsArmendarizProd {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    [Ring.IsArmendariz R₁] [Ring.IsArmendariz R₂] : Ring.IsArmendariz (R₁ × R₂) where
  coeff_mul_eq_zero {f g} hfg i j := by
    let π₁ : R₁ × R₂ →+* R₁ := RingHom.fst R₁ R₂
    let π₂ : R₁ × R₂ →+* R₂ := RingHom.snd R₁ R₂
    have h₁ : f.map π₁ * g.map π₁ = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have h₂ : f.map π₂ * g.map π₂ = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have hij₁ := Ring.IsArmendariz.coeff_mul_eq_zero h₁ i j
    have hij₂ := Ring.IsArmendariz.coeff_mul_eq_zero h₂ i j
    rw [coeff_map, coeff_map] at hij₁ hij₂
    exact Prod.ext hij₁ hij₂

end Ring

private theorem isArmendariz_fst_of_prod {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (h : Ring.IsArmendariz (R₁ × R₂)) : Ring.IsArmendariz R₁ where
  coeff_mul_eq_zero {f g} hfg i j := by
    let inl : R₁[X] → (R₁ × R₂)[X] := fun p ↦
      .ofCoeff (p.coeff.mapRange (fun r ↦ (r, (0 : R₂))) Prod.mk_zero_zero)
    have hcoeff (p : R₁[X]) (k : ℕ) : (inl p).coeff k = (p.coeff k, 0) := by
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
    have hFG : inl f * inl g = 0 := by
      ext n
      · rw [coeff_zero, Prod.fst_zero, coeff_mul]
        have hsum : (∑ x ∈ Finset.antidiagonal n, (inl f).coeff x.1 * (inl g).coeff x.2).1 =
            ∑ x ∈ Finset.antidiagonal n, ((inl f).coeff x.1 * (inl g).coeff x.2).1 :=
          map_sum (AddMonoidHom.fst R₁ R₂) _ _
        rw [hsum]
        simp only [hcoeff, Prod.fst_mul, ← coeff_mul, hfg, coeff_zero]
      · rw [coeff_zero, Prod.snd_zero, coeff_mul]
        have hsum : (∑ x ∈ Finset.antidiagonal n, (inl f).coeff x.1 * (inl g).coeff x.2).2 =
            ∑ x ∈ Finset.antidiagonal n, ((inl f).coeff x.1 * (inl g).coeff x.2).2 :=
          map_sum (AddMonoidHom.snd R₁ R₂) _ _
        rw [hsum]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [hcoeff]
    have hij := h.coeff_mul_eq_zero hFG i j
    rw [hcoeff, hcoeff] at hij
    exact (Prod.ext_iff.mp hij).1

/-- A binary direct product `R₁ × R₂` of semirings is Armendariz if and only if both `R₁` and `R₂`
are Armendariz. -/
@[grind =]
theorem Prod.isArmendariz_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] :
    Ring.IsArmendariz (R₁ × R₂) ↔ Ring.IsArmendariz R₁ ∧ Ring.IsArmendariz R₂ :=
  ⟨fun h ↦ ⟨isArmendariz_fst_of_prod h,
      isArmendariz_fst_of_prod ((RingEquiv.prodComm : R₁ × R₂ ≃+* R₂ × R₁).isArmendariz_iff.mp h)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

namespace Ring

/-- Arbitrary indexed products `∀ ι, R ι` of Armendariz semirings are Armendariz. -/
instance instIsArmendarizPi {I : Type*} {R : I → Type*} [∀ ι, Semiring (R ι)]
    [∀ ι, Ring.IsArmendariz (R ι)] : Ring.IsArmendariz (∀ ι, R ι) where
  coeff_mul_eq_zero {f g} hfg i j := funext fun ι ↦ by
    have hι : f.map (Pi.evalRingHom R ι) * g.map (Pi.evalRingHom R ι) = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have hij := Ring.IsArmendariz.coeff_mul_eq_zero hι i j
    rw [coeff_map, coeff_map, Pi.evalRingHom_apply, Pi.evalRingHom_apply] at hij
    exact hij

end Ring

/-- An indexed direct product `∀ ι, R ι` of semirings is Armendariz if and only if every factor
`R ι` is Armendariz. -/
theorem Pi.isArmendariz_iff {I : Type*} {R : I → Type*} [∀ ι, Semiring (R ι)] :
    Ring.IsArmendariz (∀ ι, R ι) ↔ ∀ ι, Ring.IsArmendariz (R ι) := by
  classical
  refine ⟨fun h ι ↦ ⟨fun {f g} hfg i j ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let singlePoly : (R ι)[X] → (∀ k, R k)[X] := fun p ↦
    .ofCoeff (p.coeff.mapRange (Pi.single ι) (Pi.single_zero ι))
  have hcoeff (p : (R ι)[X]) (m : ℕ) : (singlePoly p).coeff m = Pi.single ι (p.coeff m) := by
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
  have hFG : singlePoly f * singlePoly g = 0 := by
    ext m k
    rw [coeff_zero, Pi.zero_apply, coeff_mul]
    change (Pi.evalRingHom R k) (∑ x ∈ Finset.antidiagonal m,
      (singlePoly f).coeff x.1 * (singlePoly g).coeff x.2) = 0
    rw [map_sum]
    by_cases hk : k = ι
    · subst hk
      simp only [Pi.evalRingHom_apply, hcoeff, Pi.mul_apply, Pi.single_eq_same, ← coeff_mul,
        hfg, coeff_zero]
    · exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [Pi.evalRingHom_apply, hcoeff, Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul]
  have hij := congr_fun (h.coeff_mul_eq_zero hFG i j) ι
  simpa only [hcoeff, Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using hij

namespace Ring

/-- If `R` is an Armendariz semiring, then its opposite semiring `Rᵐᵒᵖ` is Armendariz. -/
instance instIsArmendarizMulOpposite {R : Type*} [Semiring R] [Ring.IsArmendariz R] :
    Ring.IsArmendariz Rᵐᵒᵖ where
  coeff_mul_eq_zero {F G} hFG i j := by
    let e := Polynomial.opRingEquiv R
    let f : R[X] := MulOpposite.unop (e.symm F)
    let g : R[X] := MulOpposite.unop (e.symm G)
    have hF : e (MulOpposite.op f) = F := by simp only [f, MulOpposite.op_unop, e.apply_symm_apply]
    have hG : e (MulOpposite.op g) = G := by simp only [g, MulOpposite.op_unop, e.apply_symm_apply]
    have hgf : g * f = 0 := by
      apply MulOpposite.op_injective
      apply e.injective
      rw [MulOpposite.op_mul, map_mul, hF, hG, hFG, MulOpposite.op_zero, map_zero]
    have hji : g.coeff j * f.coeff i = 0 := Ring.IsArmendariz.coeff_mul_eq_zero hgf j i
    have hFi : F.coeff i = MulOpposite.op (f.coeff i) := by
      rw [← hF]; exact Polynomial.coeff_opRingEquiv (MulOpposite.op f) i
    have hGj : G.coeff j = MulOpposite.op (g.coeff j) := by
      rw [← hG]; exact Polynomial.coeff_opRingEquiv (MulOpposite.op g) j
    rw [hFi, hGj, ← MulOpposite.op_mul, hji, MulOpposite.op_zero]

end Ring

/-- **Opposite Duality**: the opposite semiring `Rᵐᵒᵖ` is Armendariz if and only if `R` is
Armendariz. -/
@[simp]
theorem MulOpposite.isArmendariz_iff {R : Type*} [Semiring R] :
    Ring.IsArmendariz Rᵐᵒᵖ ↔ Ring.IsArmendariz R :=
  ⟨fun _ ↦ (RingEquiv.opOp R).isArmendariz_iff.mpr inferInstance, fun _ ↦ inferInstance⟩

end Permanence

/-! ### 3. Anderson--Camillo Polynomial Permanence -/

section AndersonCamillo

variable {R : Type*} [Semiring R]

private noncomputable def kroneckerEval (d : ℕ) : R[X][X] →+* R[X] :=
  Polynomial.eval₂RingHom' (RingHom.id R[X]) (X ^ d) fun p ↦ (Polynomial.commute_X_pow p d).symm

private theorem coeff_kroneckerEval_off {d : ℕ} {F : R[X][X]}
    (hF : ∀ k, (F.coeff k).natDegree < d) {i k a : ℕ} (ha : a < d) (hki : k ≠ i) :
    (F.coeff k * (X ^ d) ^ k).coeff (d * i + a) = 0 := by
  rw [← pow_mul, coeff_mul_X_pow']
  split_ifs with hle
  · rcases lt_or_gt_of_ne hki with hlt | hgt
    · refine coeff_eq_zero_of_natDegree_lt ((hF k).trans_le ?_)
      have h1 : d * (k + 1) ≤ d * i := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · exfalso
      have h1 : d * (i + 1) ≤ d * k := Nat.mul_le_mul_left d hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  · rfl

private theorem coeff_kroneckerEval {d : ℕ} (F : R[X][X]) (hF : ∀ k, (F.coeff k).natDegree < d)
    (i a : ℕ) (ha : a < d) :
    (kroneckerEval d F).coeff (d * i + a) = (F.coeff i).coeff a := by
  rw [kroneckerEval, eval₂RingHom'_apply, eval₂_eq_sum, coeff_sum, sum_def]
  simp only [RingHom.id_apply]
  by_cases hi : i ∈ F.support
  · rw [Finset.sum_eq_single i]
    · rw [← pow_mul, coeff_mul_X_pow']
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro k _ hki
      exact coeff_kroneckerEval_off hF ha hki
    · intro hni; exact absurd hi hni
  · rw [notMem_support_iff.mp hi, coeff_zero]
    exact Finset.sum_eq_zero fun k hk ↦ coeff_kroneckerEval_off hF ha fun h ↦ hi (h ▸ hk)

private theorem natDegree_coeff_le_sup (F : R[X][X]) (k : ℕ) :
    (F.coeff k).natDegree ≤ F.support.sup fun i ↦ (F.coeff i).natDegree := by
  by_cases hk : k ∈ F.support
  · exact Finset.le_sup (f := fun i ↦ (F.coeff i).natDegree) hk
  · rw [notMem_support_iff.mp hk, natDegree_zero]
    exact Nat.zero_le _

namespace Ring

/-- **Anderson--Camillo Theorem** (forward instance): if `R` is an Armendariz semiring, then the
polynomial semiring `R[X]` is Armendariz. -/
instance instIsArmendarizPolynomial [Ring.IsArmendariz R] : Ring.IsArmendariz R[X] where
  coeff_mul_eq_zero {F G} hFG i j := by
    let d : ℕ :=
      max (F.support.sup fun u ↦ (F.coeff u).natDegree)
          (G.support.sup fun v ↦ (G.coeff v).natDegree) + 1
    have hFdeg : ∀ k, (F.coeff k).natDegree < d := fun k ↦
      Nat.lt_succ_of_le ((natDegree_coeff_le_sup F k).trans (le_max_left _ _))
    have hGdeg : ∀ k, (G.coeff k).natDegree < d := fun k ↦
      Nat.lt_succ_of_le ((natDegree_coeff_le_sup G k).trans (le_max_right _ _))
    have hpsi : kroneckerEval d F * kroneckerEval d G = 0 := by
      rw [← map_mul, hFG, map_zero]
    refine Polynomial.mul_eq_zero_of_coeff_mul_eq_zero fun a b ↦ ?_
    by_cases ha : a < d
    · by_cases hb : b < d
      · rw [← coeff_kroneckerEval F hFdeg i a ha, ← coeff_kroneckerEval G hGdeg j b hb]
        exact Ring.IsArmendariz.coeff_mul_eq_zero hpsi (d * i + a) (d * j + b)
      · rw [coeff_eq_zero_of_natDegree_lt ((hGdeg j).trans_le (not_lt.mp hb)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt ((hFdeg i).trans_le (not_lt.mp ha)), zero_mul]

end Ring

/-- **Anderson--Camillo Polynomial Permanence**: for any associative unital semiring `R`, the
polynomial semiring `R[X]` is Armendariz if and only if `R` is Armendariz. -/
@[simp]
theorem Polynomial.isArmendariz_iff : Ring.IsArmendariz R[X] ↔ Ring.IsArmendariz R :=
  ⟨fun _ ↦ Ring.IsArmendariz.of_injective (C : R →+* R[X]) C_injective, fun _ ↦ inferInstance⟩

end AndersonCamillo

/-! ### 4. Armendariz's Theorem for Reduced Rings and Centrality of Idempotents -/

section ReducedAndIdempotents

/-- In any reduced semiring `R`, `x * y = 0` implies both `y * x = 0` (reversibility) and
`x * r * y = 0` for all `r : R` (semicommutativity), reusing `IsReduced.toIsSymmetric`,
`Ring.IsSymmetric.toIsReversible`, and `Ring.IsReversible.toIsSemicommutative`. -/
theorem Ring.mul_zero_comm_and_insert_of_isReduced {R : Type*} [Semiring R] [IsReduced R]
    {x y : R} (hxy : x * y = 0) (r : R) : y * x = 0 ∧ x * r * y = 0 :=
  ⟨Ring.IsReversible.mul_zero_comm hxy, Ring.IsSemicommutative.mul_zero_insert hxy r⟩

/-- **Armendariz's Theorem**: every reduced associative unital semiring `R` (without assuming
commutativity or negation) is Armendariz. -/
theorem Ring.isArmendariz_of_isReduced (R : Type*) [Semiring R] [IsReduced R] :
    Ring.IsArmendariz R where
  coeff_mul_eq_zero {f g} hfg i := by
    induction i using Nat.strong_induction_on with
    | ind i ihi =>
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        have hcoeff : ∑ x ∈ Finset.antidiagonal (i + j), f.coeff x.1 * g.coeff x.2 = 0 := by
          simpa only [coeff_mul, coeff_zero] using congr_arg (fun p ↦ p.coeff (i + j)) hfg
        have hmul :
            (∑ x ∈ Finset.antidiagonal (i + j), f.coeff x.1 * g.coeff x.2) * f.coeff i = 0 := by
          rw [hcoeff, zero_mul]
        rw [Finset.sum_mul, Finset.sum_eq_single (i, j)] at hmul
        · exact IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_assoc, hmul, zero_mul]⟩
        · intro x hx hne
          have hsum : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp hx
          rcases lt_trichotomy x.1 i with hlt | heq | hgt
          · rw [ihi x.1 hlt x.2, zero_mul]
          · exfalso; apply hne; ext <;> omega
          · have hba : g.coeff x.2 * f.coeff i = 0 :=
              Ring.IsReversible.mul_zero_comm (ihj x.2 (by omega))
            rw [mul_assoc, hba, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : (i, j).1 + (i, j).2 = i + j)) hmem

namespace Ring

/-- Every reduced semiring is Armendariz. -/
instance instIsArmendarizOfIsReduced {R : Type*} [Semiring R] [IsReduced R] :
    Ring.IsArmendariz R :=
  Ring.isArmendariz_of_isReduced R

end Ring

private theorem linear_sub_mul_add {R : Type*} [Ring R] (a b w : R) :
    (C a - C w * X) * (C b + C w * X) =
      C (a * b) + C (a * w - w * b) * X - C (w * w) * X ^ 2 := by
  rw [sub_mul, mul_add, mul_add, ← C_mul, mul_assoc (C w) X (C b), X_mul_C,
    ← mul_assoc (C w) (C b) X, ← C_mul, ← mul_assoc (C a) (C w) X, ← C_mul,
    mul_assoc (C w) X (C w * X), ← mul_assoc X (C w) X, X_mul_C, mul_assoc (C w) X X,
    ← sq, ← mul_assoc (C w) (C w), ← C_mul, map_sub, sub_mul]
  abel

/-- **Abelianity of Armendariz Rings**: in an Armendariz ring `R`, every idempotent element
`e * e = e` commutes with every element `r : R`. -/
theorem IsIdempotentElem.commute_of_isArmendariz {R : Type*} [Ring R] [Ring.IsArmendariz R]
    {e : R} (he : IsIdempotentElem e) (r : R) : Commute e r := by
  have aux : ∀ {u : R}, IsIdempotentElem u → u * r * (1 - u) = 0 := fun {u} hu ↦ by
    let w : R := u * r * (1 - u)
    have h1u_u : (1 - u) * u = 0 := by rw [sub_mul, one_mul, hu.eq, sub_self]
    have hu_1u : u * (1 - u) = 0 := by rw [mul_sub, mul_one, hu.eq, sub_self]
    have huw : u * w = w := by simp only [w, ← mul_assoc, hu.eq]
    have hw1u : w * (1 - u) = w := by simp only [w, mul_assoc, hu.one_sub.eq]
    have hw2 : w * w = 0 := by
      calc w * w = u * r * ((1 - u) * u) * r * (1 - u) := by simp only [w, mul_assoc]
        _ = 0 := by rw [h1u_u, mul_zero, zero_mul, zero_mul]
    let f : R[X] := C u - C w * X
    let g : R[X] := C (1 - u) + C w * X
    have hfg : f * g = 0 := by
      rw [linear_sub_mul_add, hu_1u, huw, hw1u, sub_self, hw2, C_0, zero_mul, zero_mul,
        add_zero, sub_zero]
    have h01 := Ring.IsArmendariz.coeff_mul_eq_zero hfg 0 1
    have hf0 : f.coeff 0 = u := by simp [f]
    have hg1 : g.coeff 1 = w := by simp [g, coeff_one]
    rw [hf0, hg1, huw] at h01
    exact h01
  have h1 : e * r = e * r * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using aux he)
  have h2 : r * e = e * r * e := by
    have h := aux he.one_sub
    rw [sub_sub_cancel, sub_mul, one_mul, sub_mul] at h
    exact sub_eq_zero.mp h
  exact h1.trans h2.symm

/-- Every idempotent in an Armendariz ring belongs to the center `Subring.center R`. -/
theorem IsIdempotentElem.mem_center_of_isArmendariz {R : Type*} [Ring R] [Ring.IsArmendariz R]
    {e : R} (he : IsIdempotentElem e) : e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr fun r ↦ (he.commute_of_isArmendariz r).symm

/-- `Subsemiring.center` form of `IsIdempotentElem.mem_center_of_isArmendariz`. -/
theorem IsIdempotentElem.mem_subsemiringCenter_of_isArmendariz {R : Type*} [Ring R]
    [Ring.IsArmendariz R] {e : R} (he : IsIdempotentElem e) : e ∈ Subsemiring.center R :=
  Subsemiring.mem_center_iff.mpr fun r ↦ (he.commute_of_isArmendariz r).symm

end ReducedAndIdempotents

/-! ### 5. Kim--Lee Polynomial Annihilator Correspondence -/

section AnnihilatorCorrespondence

/-- An element `x : R` lies in the right annihilator of the nonzero coefficient set `f.coeffs` if
and only if `f.coeff i * x = 0` for every `i : ℕ`. -/
theorem Polynomial.mem_rightAnnihilator_coeffs_iff {R : Type*} [Semiring R] {f : R[X]} {x : R} :
    x ∈ Ring.rightAnnihilator (f.coeffs : Set R) ↔ ∀ i : ℕ, f.coeff i * x = 0 := by
  rw [Ring.mem_rightAnnihilator]
  refine ⟨fun h i ↦ ?_, fun h a ha ↦ ?_⟩
  · by_cases hfi : f.coeff i = 0
    · rw [hfi, zero_mul]
    · exact h (f.coeff i) (coeff_mem_coeffs hfi)
  · obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
    exact h i

/-- An element `x : R` lies in the left annihilator of the nonzero coefficient set `g.coeffs` if
and only if `x * g.coeff j = 0` for every `j : ℕ`. -/
theorem Polynomial.mem_leftAnnihilator_coeffs_iff {R : Type*} [Semiring R] {g : R[X]} {x : R} :
    x ∈ Ring.leftAnnihilator (g.coeffs : Set R) ↔ ∀ j : ℕ, x * g.coeff j = 0 := by
  rw [Ring.mem_leftAnnihilator]
  refine ⟨fun h j ↦ ?_, fun h b hb ↦ ?_⟩
  · by_cases hgj : g.coeff j = 0
    · rw [hgj, mul_zero]
    · exact h (g.coeff j) (coeff_mem_coeffs hgj)
  · obtain ⟨j, _, rfl⟩ := mem_coeffs_iff.mp hb
    exact h j

/-- **Kim--Lee Polynomial Annihilator Correspondence**: for any associative unital semiring `R`,
the following are equivalent:
1. `R` is Armendariz;
2. for all `f, g : R[X]`, `g ∈ Ring.rightAnnihilator ({f} : Set R[X])` iff every coefficient
   `g.coeff j` lies in `Ring.rightAnnihilator (f.coeffs : Set R)`;
3. for all `f, g : R[X]`, `f ∈ Ring.leftAnnihilator ({g} : Set R[X])` iff every coefficient
   `f.coeff i` lies in `Ring.leftAnnihilator (g.coeffs : Set R)`. -/
theorem Ring.isArmendariz_annihilator_tfae (R : Type*) [Semiring R] :
    List.TFAE
      [Ring.IsArmendariz R,
       ∀ f g : R[X], g ∈ Ring.rightAnnihilator ({f} : Set R[X]) ↔
         ∀ j : ℕ, g.coeff j ∈ Ring.rightAnnihilator (f.coeffs : Set R),
       ∀ f g : R[X], f ∈ Ring.leftAnnihilator ({g} : Set R[X]) ↔
         ∀ i : ℕ, f.coeff i ∈ Ring.leftAnnihilator (g.coeffs : Set R)] := by
  tfae_have 1 → 2 := fun h f g ↦ by
    simp_rw [Polynomial.mem_rightAnnihilator_coeffs_iff, Ring.mem_rightAnnihilator,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨fun hfg j i ↦ h.coeff_mul_eq_zero hfg i j,
      fun hcoeff ↦ Polynomial.mul_eq_zero_of_coeff_mul_eq_zero fun i j ↦ hcoeff j i⟩
  tfae_have 2 → 3 := fun h f g ↦ by
    have hfg_right := h f g
    simp_rw [Polynomial.mem_rightAnnihilator_coeffs_iff, Ring.mem_rightAnnihilator,
      Set.mem_singleton_iff, forall_eq] at hfg_right
    simp_rw [Polynomial.mem_leftAnnihilator_coeffs_iff, Ring.mem_leftAnnihilator,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨fun hfg i j ↦ hfg_right.mp hfg j i, Polynomial.mul_eq_zero_of_coeff_mul_eq_zero⟩
  tfae_have 3 → 1 := fun h ↦ ⟨fun {f g} hfg i j ↦ by
    have hfg_left := h f g
    simp_rw [Polynomial.mem_leftAnnihilator_coeffs_iff, Ring.mem_leftAnnihilator,
      Set.mem_singleton_iff, forall_eq] at hfg_left
    exact hfg_left.mp hfg i j⟩
  tfae_finish

/-- Over a commutative semiring `R`, the product of the content ideals `f.contentIdeal` and
`g.contentIdeal` vanishes if and only if `f.coeff i * g.coeff j = 0` for all `i j : ℕ`. -/
theorem Polynomial.contentIdeal_mul_eq_bot_iff {R : Type*} [CommSemiring R] {f g : R[X]} :
    f.contentIdeal * g.contentIdeal = ⊥ ↔ ∀ i j : ℕ, f.coeff i * g.coeff j = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · rw [← Ideal.mem_bot, ← h]
    exact Submodule.mul_mem_mul (f.coeff_mem_contentIdeal i) (g.coeff_mem_contentIdeal j)
  · rw [contentIdeal_def, contentIdeal_def, Ideal.span_mul_span, Ideal.span_eq_bot]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
    obtain ⟨j, _, rfl⟩ := mem_coeffs_iff.mp hb
    exact h i j

/-- **Commutative Kim--Lee and Content-Ideal Characterization**: over a commutative semiring `R`,
`Ring.IsArmendariz R`, the right-annihilator decomposition, the left-annihilator decomposition, and
the content-ideal vanishing equivalence `∀ f g : R[X], f * g = 0 ↔ f.contentIdeal * g.contentIdeal =
⊥` are all equivalent. -/
theorem Ring.isArmendariz_comm_tfae (R : Type*) [CommSemiring R] :
    List.TFAE
      [Ring.IsArmendariz R,
       ∀ f g : R[X], g ∈ Ring.rightAnnihilator ({f} : Set R[X]) ↔
         ∀ j : ℕ, g.coeff j ∈ Ring.rightAnnihilator (f.coeffs : Set R),
       ∀ f g : R[X], f ∈ Ring.leftAnnihilator ({g} : Set R[X]) ↔
         ∀ i : ℕ, f.coeff i ∈ Ring.leftAnnihilator (g.coeffs : Set R),
       ∀ f g : R[X], f * g = 0 ↔ f.contentIdeal * g.contentIdeal = ⊥] := by
  have h123 := Ring.isArmendariz_annihilator_tfae R
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 1 ↔ 4 := by
    simp only [Ring.isArmendariz_iff, Polynomial.contentIdeal_mul_eq_bot_iff]
    exact ⟨fun h f g ↦ ⟨h f g, Polynomial.mul_eq_zero_of_coeff_mul_eq_zero⟩,
      fun h f g hfg ↦ (h f g).mp hfg⟩
  tfae_finish

end AnnihilatorCorrespondence

/-! ### 6. Rege--Chabert Dual-Number Dichotomy and Non-Armendariz Witnesses -/

namespace DualNumber

open TrivSqZeroExt

/-- **Rege--Chabert Theorem**: for any commutative integral domain `D`, the dual-number ring
`DualNumber D` (`D[ε] = D ⊕ D ε`, `ε ^ 2 = 0`) is Armendariz. -/
instance instIsArmendariz {D : Type*} [CommRing D] [IsDomain D] :
    Ring.IsArmendariz (DualNumber D) where
  coeff_mul_eq_zero {f g} hfg i j := by
    let p₀ : D[X] := f.map (TrivSqZeroExt.fstHom D D D).toRingHom
    let q₀ : D[X] := g.map (TrivSqZeroExt.fstHom D D D).toRingHom
    let p₁ : D[X] := .ofCoeff (f.coeff.mapRange snd snd_zero)
    let q₁ : D[X] := .ofCoeff (g.coeff.mapRange snd snd_zero)
    have hp₀ : ∀ k, p₀.coeff k = (f.coeff k).fst := fun k ↦ coeff_map _ k
    have hq₀ : ∀ k, q₀.coeff k = (g.coeff k).fst := fun k ↦ coeff_map _ k
    have hp₁ : ∀ k, p₁.coeff k = (f.coeff k).snd := fun k ↦ by
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
    have hq₁ : ∀ k, q₁.coeff k = (g.coeff k).snd := fun k ↦ by
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
    have hp0q0 : p₀ * q₀ = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    have hp0q1_add : p₀ * q₁ + p₁ * q₀ = 0 := by
      ext n
      have hn : ((f * g).coeff n).snd = 0 := by rw [hfg, coeff_zero, snd_zero]
      rw [coeff_add, coeff_mul, coeff_mul, coeff_zero]
      rw [coeff_mul] at hn
      have hsum_snd : (∑ x ∈ Finset.antidiagonal n, f.coeff x.1 * g.coeff x.2).snd =
          ∑ x ∈ Finset.antidiagonal n, (f.coeff x.1 * g.coeff x.2).snd :=
        map_sum (TrivSqZeroExt.sndHom D D).toAddMonoidHom _ _
      rw [hsum_snd] at hn
      simpa only [DualNumber.snd_mul, hp₀, hq₀, hp₁, hq₁, Finset.sum_add_distrib] using hn
    have h_both_fst : p₀ = 0 → q₀ = 0 → f.coeff i * g.coeff j = 0 := fun hp0 hq0 ↦ by
      have hfi : (f.coeff i).fst = 0 := by
        simpa only [hp₀, coeff_zero] using congr_arg (fun p ↦ p.coeff i) hp0
      have hgj : (g.coeff j).fst = 0 := by
        simpa only [hq₀, coeff_zero] using congr_arg (fun p ↦ p.coeff j) hq0
      ext <;> simp [hfi, hgj]
    rcases mul_eq_zero.mp hp0q0 with hp0 | hq0
    · rw [hp0, zero_mul, zero_add] at hp0q1_add
      rcases mul_eq_zero.mp hp0q1_add with hp1 | hq0
      · have hfi : f.coeff i = 0 := TrivSqZeroExt.ext
          (by simpa only [hp₀, coeff_zero, fst_zero] using congr_arg (fun p ↦ p.coeff i) hp0)
          (by simpa only [hp₁, coeff_zero, snd_zero] using congr_arg (fun p ↦ p.coeff i) hp1)
        rw [hfi, zero_mul]
      · exact h_both_fst hp0 hq0
    · rw [hq0, mul_zero, add_zero] at hp0q1_add
      rcases mul_eq_zero.mp hp0q1_add with hp0 | hq1
      · exact h_both_fst hp0 hq0
      · have hgj : g.coeff j = 0 := TrivSqZeroExt.ext
          (by simpa only [hq₀, coeff_zero, fst_zero] using congr_arg (fun p ↦ p.coeff j) hq0)
          (by simpa only [hq₁, coeff_zero, snd_zero] using congr_arg (fun p ↦ p.coeff j) hq1)
        rw [hgj, mul_zero]

/-- `DualNumber ℤ` is a nontrivial commutative Armendariz ring that is not reduced. -/
theorem isArmendariz_and_not_isReduced_int :
    Ring.IsArmendariz (DualNumber ℤ) ∧ ¬ IsReduced (DualNumber ℤ) :=
  ⟨inferInstance, DualNumber.not_isReduced_int⟩

/-- Explicit witness in `(DualNumber (ZMod 4))[X]`: the polynomials `f = 2 + ε X` and `g = 2 - ε X`
satisfy `f * g = 0` while `f.coeff 0 * g.coeff 1 = -2 ε ≠ 0`. -/
theorem exists_mul_eq_zero_and_coeff_mul_ne_zero_zmod_four :
    let f : (DualNumber (ZMod 4))[X] := C (2 : DualNumber (ZMod 4)) + C DualNumber.eps * X
    let g : (DualNumber (ZMod 4))[X] := C (2 : DualNumber (ZMod 4)) - C DualNumber.eps * X
    f * g = 0 ∧ f.coeff 0 * g.coeff 1 ≠ 0 := by
  intro f g
  refine ⟨?_, ?_⟩
  · have h22 : (2 : DualNumber (ZMod 4)) * 2 = 0 := by
      apply TrivSqZeroExt.ext <;> [decide; rfl]
    calc f * g = C ((2 : DualNumber (ZMod 4)) * 2) -
            C (DualNumber.eps * DualNumber.eps) * X ^ 2 := by
          dsimp only [f, g]; simp only [map_mul]; ring
      _ = 0 := by rw [h22, DualNumber.eps_mul_eps, C_0, zero_mul]; ring
  · have hf0 : f.coeff 0 = 2 := by simp [f]
    have hg1 : g.coeff 1 = -DualNumber.eps := by simp [g]
    rw [hf0, hg1]
    intro h0
    have hsnd : ((2 * (-DualNumber.eps : DualNumber (ZMod 4))).snd : ZMod 4) = 0 := by
      rw [h0, snd_zero]
    have hcalc : ((2 * (-DualNumber.eps : DualNumber (ZMod 4))).snd : ZMod 4) = -2 := by
      change (2 : ZMod 4) * (-1) + 0 * 0 = -2
      decide
    rw [hcalc] at hsnd
    revert hsnd; decide

/-- Over `ZMod 4`, the commutative dual-number ring `DualNumber (ZMod 4)` is not Armendariz. -/
theorem not_isArmendariz_zmod_four : ¬ Ring.IsArmendariz (DualNumber (ZMod 4)) := fun h ↦ by
  obtain ⟨hfg, hne⟩ := exists_mul_eq_zero_and_coeff_mul_ne_zero_zmod_four
  exact hne (h.coeff_mul_eq_zero hfg 0 1)

end DualNumber

namespace Matrix

/-- Over any nontrivial associative unital ring `R`, the `2 × 2` matrix ring
`Matrix (Fin 2) (Fin 2) R` is not Armendariz (`E₀₀` is a non-central idempotent). -/
theorem not_isArmendariz_fin_two {R : Type*} [Ring R] [Nontrivial R] :
    ¬ Ring.IsArmendariz (Matrix (Fin 2) (Fin 2) R) := fun h ↦ by
  let E00 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have he : IsIdempotentElem E00 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [E00]
  have hcomm : E00 * E01 = E01 * E00 := he.commute_of_isArmendariz E01
  have hentry := congr_fun (congr_fun hcomm 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hentry
  simp [E00, E01] at hentry

end Matrix
