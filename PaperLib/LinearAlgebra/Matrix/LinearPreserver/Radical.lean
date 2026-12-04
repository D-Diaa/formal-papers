module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Waterhouse's Radical of a Function and Polynomial Vanishing

This module formalizes two domain-agnostic prerequisites for linear preserver problems under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Waterhouse's radical of an arbitrary function (`Waterhouse1983`, Propositions 1–2)**: for an
   arbitrary function `f : V → K` on an `F`-vector space `V` over a field `F`, the radical
   `PaperLib.Module.funcRadical F f` is the subspace of vectors `w : V` such that
   `f (v + c • w) = f v` for all `v : V` and `c : F`. The function `f` descends canonically to
   `PaperLib.Module.descendRadical F f : (V ⧸ PaperLib.Module.funcRadical F f) → K` with trivial
   radical. In finite dimensions, `PaperLib.Module.funcRadical F f ≠ ⊥` if and only if `f` admits a
   non-bijective linear preserver (`PaperLib.Module.funcRadical_ne_bot_iff`), and every linear
   preserver `T` satisfies
   `(PaperLib.Module.funcRadical F f).comap T = PaperLib.Module.funcRadical F f`,
   `(PaperLib.Module.funcRadical F f).map T ≤ PaperLib.Module.funcRadical F f`, and the
   quotient-descent equivalence `PaperLib.LinearMap.preserves_iff_map_le_and_descend`. Concrete
   witnesses on `Fin 2 → ℚ` and `Polynomial ℚ` demonstrate nontrivial radicals, trivial radicals,
   and sharpness of `[FiniteDimensional F V]`.
2. **Polynomial vanishing over finite and infinite fields (Lang, *Algebra*)**: univariate and
   multivariate polynomials over a field `F` whose degrees (respectively `natDegree` and each
   partial degree `degreeOf i`) are strictly smaller than `ENat.card F` vanish identically if and
   only if all coefficients vanish, together with a sharpness witness over `ZMod 2`.

## Main definitions

- `PaperLib.Module.funcRadical`: Waterhouse's radical subspace of `f : V → K`.
- `PaperLib.Module.descendRadical`: canonical descent of `f` to `V ⧸ funcRadical F f`.
- `PaperLib.Module.preserverSubgroup`: subgroup of `f`-preserving linear automorphisms.

## Main results

- `PaperLib.Module.funcRadical_def`, `PaperLib.Module.mem_funcRadical_iff`,
  `PaperLib.Module.mem_funcRadical_comp_iff`: radical membership and linear-equivalence transport.
- `PaperLib.Module.descendRadical_mk`, `PaperLib.Module.descendRadical_unique`,
  `PaperLib.Module.funcRadical_descendRadical_eq_bot`: quotient-descent properties.
- `PaperLib.LinearMap.ker_le_funcRadical_of_preserves`,
  `PaperLib.Module.funcRadical_ne_bot_iff`,
  `PaperLib.LinearMap.bijective_of_preserves_of_funcRadical_eq_bot`,
  `PaperLib.LinearMap.preserves_iff_exists_mem_preserverSubgroup`,
  `PaperLib.Module.preserverSubgroup_def`, `PaperLib.Module.mem_preserverSubgroup_iff`: preserver
  bijectivity criterion and automorphism group characterization.
- `PaperLib.LinearMap.comap_funcRadical_eq_of_preserves`,
  `PaperLib.LinearMap.map_funcRadical_le_of_preserves`,
  `PaperLib.LinearMap.preserves_iff_map_le_and_descend`: Waterhouse's Proposition 2 invariance and
  descent criterion.
- `PaperLib.Module.funcRadical_fst_finTwo_rat_ne_bot`,
  `PaperLib.LinearMap.exists_not_bijective_preserves_fst_finTwo_rat`,
  `PaperLib.Module.funcRadical_mul_finTwo_rat_eq_bot`,
  `PaperLib.LinearMap.exists_preserves_not_map_funcRadical_le_polynomial_rat`,
  `PaperLib.LinearMap.exists_not_bijective_preserves_funcRadical_eq_bot_polynomial_rat`: positive,
  trivial-radical, and infinite-dimensional sharpness witnesses.
- `PaperLib.Polynomial.eq_zero_of_eval_eq_zero_of_natDegree_lt_enatCard`,
  `PaperLib.Polynomial.eq_of_eval_eq_of_natDegree_lt_enatCard`,
  `PaperLib.MvPolynomial.eq_zero_of_eval_eq_zero_of_degreeOf_lt_enatCard`,
  `PaperLib.MvPolynomial.eq_of_eval_eq_of_degreeOf_lt_enatCard`,
  `PaperLib.Polynomial.X_sq_sub_X_zmodTwo_ne_zero_and_eval_eq_zero`: polynomial vanishing over
  finite and infinite fields and `ZMod 2` sharpness witness.

## References

- W. C. Waterhouse, *Invertibility of linear maps preserving matrix invariants*, Linear and
  Multilinear Algebra 13 (1983), 105–113, doi:10.1080/03081088308817510.
- C.-K. Li and N.-K. Tsing, *Linear preserver problems: A brief introduction and some special
  techniques*, Linear Algebra and its Applications 162–164 (1992), 217–235,
  doi:10.1016/0024-3795(92)90377-m.
- C.-K. Li and S. J. Pierce, *Linear Preserver Problems*, American Mathematical Monthly 108 (2001),
  591–605, doi:10.1080/00029890.2001.11919790.
- N. Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999),
  7–29, doi:10.1017/S0963548398003411.
- S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002,
  ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.
-/

public section

/-! ### Waterhouse's radical of a function -/

namespace PaperLib.Module

section RadicalBasics

/-- Waterhouse's radical of a function `f : V → K` on an `F`-vector space `V`, consisting of all
`w : V` such that `f (v + c • w) = f v` for every `v : V` and `c : F`. -/
def funcRadical (F : Type*) {V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) : Submodule F V where
  carrier := {w : V | ∀ (v : V) (c : F), f (v + c • w) = f v}
  zero_mem' v c := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ v c := by
    rw [smul_add, ← add_assoc, hw₂ (v + c • w₁) c, hw₁ v c]
  smul_mem' a {w} hw v c := by
    rw [smul_smul, hw v (c * a)]

/-- Definitional carrier characterization of `PaperLib.Module.funcRadical`. -/
theorem funcRadical_def (F : Type*) {V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) :
    (funcRadical F f : Set V) = {w : V | ∀ (v : V) (c : F), f (v + c • w) = f v} := by
  rfl

/-- Membership characterization for `PaperLib.Module.funcRadical`. -/
@[grind =]
theorem mem_funcRadical_iff {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : V → K} {w : V} :
    w ∈ funcRadical F f ↔ ∀ (v : V) (c : F), f (v + c • w) = f v :=
  Iff.rfl

/-- Transport of `PaperLib.Module.funcRadical` along a linear equivalence `e : V ≃ₗ[F] W`. -/
theorem mem_funcRadical_comp_iff {F V W K : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {e : V ≃ₗ[F] W} {g : W → K} {w : V} :
    w ∈ funcRadical F (g ∘ e) ↔ e w ∈ funcRadical F g := by
  simp only [mem_funcRadical_iff, Function.comp_apply]
  constructor
  · intro hw u c
    have h := hw (e.symm u) c
    simpa [map_add, map_smul] using h
  · intro hw v c
    simpa [map_add, map_smul] using hw (e v) c

/-- The canonical descent of `f : V → K` to the quotient `V ⧸ PaperLib.Module.funcRadical F f`. -/
def descendRadical (F : Type*) {V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) : (V ⧸ funcRadical F f) → K :=
  fun q ↦ Quotient.liftOn' q f fun a b hab ↦ by
    have hsub : a - b ∈ funcRadical F f :=
      (Submodule.Quotient.eq (funcRadical F f)).mp (Quotient.sound' hab)
    have ha := (mem_funcRadical_iff.mp hsub) b 1
    simpa [one_smul, add_sub_cancel] using ha

/-- Evaluation of `PaperLib.Module.descendRadical` on a quotient representative
`Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem descendRadical_mk {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) (v : V) :
    descendRadical F f (Submodule.Quotient.mk v) = f v := by
  rfl

/-- Uniqueness of the descended map `PaperLib.Module.descendRadical F f` on quotient classes. -/
theorem descendRadical_unique {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : V → K} {g : (V ⧸ funcRadical F f) → K}
    (hg : ∀ v : V, g (Submodule.Quotient.mk v) = f v) :
    g = descendRadical F f := by
  funext q
  induction q using Submodule.Quotient.induction_on with
  | H v => rw [hg v, descendRadical_mk]

/-- The descended function `PaperLib.Module.descendRadical F f` on
`V ⧸ PaperLib.Module.funcRadical F f` has trivial radical. -/
theorem funcRadical_descendRadical_eq_bot (F : Type*) {V K : Type*} [Field F] [AddCommGroup V]
    [Module F V] (f : V → K) :
    funcRadical F (descendRadical F f) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, mem_funcRadical_iff]
    intro v c
    have hq' := mem_funcRadical_iff.mp hq (Submodule.Quotient.mk v) c
    simpa [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add] using hq'

/-- The subgroup of `V ≃ₗ[F] V` consisting of linear automorphisms preserving `f : V → K`. -/
def preserverSubgroup (F : Type*) {V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) : Subgroup (V ≃ₗ[F] V) where
  carrier := {e : V ≃ₗ[F] V | ∀ v : V, f (e v) = f v}
  one_mem' _ := rfl
  mul_mem' {e₁ e₂} he₁ he₂ v := by
    change f (e₁ (e₂ v)) = f v
    rw [he₁ (e₂ v), he₂ v]
  inv_mem' {e} he v := by
    have h := he (e.symm v)
    change f (e (e.symm v)) = f (e.symm v) at h
    simpa [e.apply_symm_apply] using h.symm

/-- Definitional carrier characterization of `PaperLib.Module.preserverSubgroup`. -/
theorem preserverSubgroup_def (F : Type*) {V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V → K) :
    (preserverSubgroup F f : Set (V ≃ₗ[F] V)) =
      {e : V ≃ₗ[F] V | ∀ v : V, f (e v) = f v} := by
  rfl

/-- Membership characterization for `PaperLib.Module.preserverSubgroup`. -/
@[grind =]
theorem mem_preserverSubgroup_iff {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : V → K} {e : V ≃ₗ[F] V} :
    e ∈ preserverSubgroup F f ↔ ∀ v : V, f (e v) = f v :=
  Iff.rfl

end RadicalBasics

end PaperLib.Module

namespace PaperLib.LinearMap

section PreserverRadical

variable {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `T : V →ₗ[F] V` preserves `f : V → K`, then `LinearMap.ker T` is contained in
`PaperLib.Module.funcRadical F f`. -/
theorem ker_le_funcRadical_of_preserves {f : V → K} {T : V →ₗ[F] V}
    (hT : ∀ v, f (T v) = f v) :
    _root_.LinearMap.ker T ≤ PaperLib.Module.funcRadical F f := by
  intro w hw
  rw [PaperLib.Module.mem_funcRadical_iff]
  intro v c
  rw [← hT (v + c • w), map_add, map_smul, _root_.LinearMap.mem_ker.mp hw, smul_zero, add_zero,
    hT v]

/-- Over a finite-dimensional vector space `V`, if `PaperLib.Module.funcRadical F f = ⊥`, then
every `f`-preserving linear endomorphism `T : V →ₗ[F] V` is bijective. -/
theorem bijective_of_preserves_of_funcRadical_eq_bot [FiniteDimensional F V]
    {f : V → K} {T : V →ₗ[F] V}
    (hbot : PaperLib.Module.funcRadical F f = ⊥) (hT : ∀ v, f (T v) = f v) :
    Function.Bijective T := by
  have hker : _root_.LinearMap.ker T = ⊥ :=
    le_bot_iff.mp ((ker_le_funcRadical_of_preserves hT).trans hbot.le)
  have hinj : Function.Injective T := _root_.LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, (_root_.LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Over a finite-dimensional vector space `V` with `PaperLib.Module.funcRadical F f = ⊥`, an
`F`-linear endomorphism `T : V →ₗ[F] V` preserves `f` if and only if `T` arises from an element of
the group `PaperLib.Module.preserverSubgroup F f`. -/
theorem preserves_iff_exists_mem_preserverSubgroup [FiniteDimensional F V]
    {f : V → K} (hbot : PaperLib.Module.funcRadical F f = ⊥) (T : V →ₗ[F] V) :
    (∀ v, f (T v) = f v) ↔
      ∃ e ∈ PaperLib.Module.preserverSubgroup F f, e.toLinearMap = T := by
  constructor
  · intro hT
    refine ⟨LinearEquiv.ofBijective T (bijective_of_preserves_of_funcRadical_eq_bot hbot hT),
      hT, ?_⟩
    ext v
    rfl
  · rintro ⟨e, he, rfl⟩ v
    exact he v

/-- Over a finite-dimensional vector space `V`, every `f`-preserving linear endomorphism `T`
satisfies `(PaperLib.Module.funcRadical F f).comap T = PaperLib.Module.funcRadical F f`. -/
theorem comap_funcRadical_eq_of_preserves [FiniteDimensional F V]
    {f : V → K} {T : V →ₗ[F] V} (hT : ∀ v, f (T v) = f v) :
    (PaperLib.Module.funcRadical F f).comap T = PaperLib.Module.funcRadical F f := by
  set R := PaperLib.Module.funcRadical F f
  have hle : R.comap T ≤ R := by
    intro w hw v c
    have hTw := PaperLib.Module.mem_funcRadical_iff.mp hw (T v) c
    rw [← hT (v + c • w), map_add, map_smul, hTw, hT v]
  have hker : _root_.LinearMap.ker (R.mkQ ∘ₗ T) = R.comap T := by
    rw [_root_.LinearMap.ker_comp, Submodule.ker_mkQ]
  have hqdim : _root_.Module.finrank F (V ⧸ R.comap T) ≤ _root_.Module.finrank F (V ⧸ R) := by
    have heq := ((R.mkQ ∘ₗ T).quotKerEquivRange).finrank_eq
    rw [hker] at heq
    rw [heq]
    exact Submodule.finrank_le _
  have hdim_le : _root_.Module.finrank F R ≤ _root_.Module.finrank F (R.comap T) := by
    have h1 := Submodule.finrank_quotient_add_finrank (R.comap T)
    have h2 := Submodule.finrank_quotient_add_finrank R
    linarith
  exact Submodule.eq_of_le_of_finrank_le hle hdim_le

/-- Over a finite-dimensional vector space `V`, every `f`-preserving linear endomorphism `T`
maps `PaperLib.Module.funcRadical F f` into itself. -/
theorem map_funcRadical_le_of_preserves [FiniteDimensional F V]
    {f : V → K} {T : V →ₗ[F] V} (hT : ∀ v, f (T v) = f v) :
    (PaperLib.Module.funcRadical F f).map T ≤ PaperLib.Module.funcRadical F f :=
  Submodule.map_le_iff_le_comap.mpr (comap_funcRadical_eq_of_preserves hT).ge

/-- Over a finite-dimensional vector space `V`, a linear endomorphism `T : V →ₗ[F] V` preserves
`f : V → K` if and only if `T` stabilizes `PaperLib.Module.funcRadical F f` and the induced
quotient map on `V ⧸ PaperLib.Module.funcRadical F f` preserves
`PaperLib.Module.descendRadical F f`. -/
theorem preserves_iff_map_le_and_descend [FiniteDimensional F V]
    (f : V → K) (T : V →ₗ[F] V) :
    (∀ v, f (T v) = f v) ↔
      ∃ h : (PaperLib.Module.funcRadical F f).map T ≤ PaperLib.Module.funcRadical F f,
        ∀ q, PaperLib.Module.descendRadical F f
          (Submodule.mapQ _ _ T (Submodule.map_le_iff_le_comap.mp h) q) =
            PaperLib.Module.descendRadical F f q := by
  constructor
  · intro hT
    refine ⟨map_funcRadical_le_of_preserves hT, fun q ↦ ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mapQ_apply, PaperLib.Module.descendRadical_mk,
        PaperLib.Module.descendRadical_mk, hT v]
  · rintro ⟨h, hdesc⟩ v
    have hv := hdesc (Submodule.Quotient.mk v)
    simpa [Submodule.mapQ_apply, PaperLib.Module.descendRadical_mk] using hv

end PreserverRadical

end PaperLib.LinearMap

namespace PaperLib.Module

/-- Over a finite-dimensional vector space `V`, `PaperLib.Module.funcRadical F f` is nontrivial if
and only if `f` admits a non-bijective linear preserver `T : V →ₗ[F] V`. -/
theorem funcRadical_ne_bot_iff {F V K : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : V → K) :
    funcRadical F f ≠ ⊥ ↔
      ∃ T : V →ₗ[F] V, ¬ Function.Bijective T ∧ ∀ v, f (T v) = f v := by
  constructor
  · intro hne
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hnot : w ∉ (⊥ : Submodule F V) := by simp [hw0]
    obtain ⟨φ, _, hφw⟩ :=
      _root_.LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F V) →ₗ[F] F) hnot 1
    let T : V →ₗ[F] V := _root_.LinearMap.id - φ.smulRight w
    refine ⟨T, ?_, fun v ↦ ?_⟩
    · intro hbij
      have hTw : T w = 0 := by
        simp [T, hφw]
      have h0 : T 0 = 0 := map_zero T
      exact hw0 (hbij.injective (hTw.trans h0.symm))
    · have hT : T v = v + (-φ v) • w := by
        simp [T, neg_smul, sub_eq_add_neg]
      rw [hT]
      exact mem_funcRadical_iff.mp hw v (-φ v)
  · rintro ⟨T, hnbij, hT⟩ hbot
    exact hnbij (PaperLib.LinearMap.bijective_of_preserves_of_funcRadical_eq_bot hbot hT)

/-! ### Concrete radical and sharpness witnesses -/

/-- Positive witness: `fun x : Fin 2 → ℚ ↦ x 0` has nontrivial radical. -/
theorem funcRadical_fst_finTwo_rat_ne_bot :
    funcRadical ℚ (fun x : Fin 2 → ℚ ↦ x 0) ≠ ⊥ := by
  intro hbot
  have hmem : ![0, (1 : ℚ)] ∈ funcRadical ℚ (fun x : Fin 2 → ℚ ↦ x 0) := by
    intro v c
    simp
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : (![0, (1 : ℚ)] : Fin 2 → ℚ) 1 = 0 := congrFun hmem 1
  simp at h1

/-- Trivial-radical witness: `fun x : Fin 2 → ℚ ↦ x 0 * x 1` has `funcRadical = ⊥`. -/
theorem funcRadical_mul_finTwo_rat_eq_bot :
    funcRadical ℚ (fun x : Fin 2 → ℚ ↦ x 0 * x 1) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  have h01 := mem_funcRadical_iff.mp hw ![0, 1] 1
  have h0neg := mem_funcRadical_iff.mp hw ![0, 1] (-1)
  have h10 := mem_funcRadical_iff.mp hw ![1, 0] 1
  have h1neg := mem_funcRadical_iff.mp hw ![1, 0] (-1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, one_mul, zero_mul] at h01
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, one_mul, neg_mul, zero_mul] at h0neg
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, one_mul, mul_zero] at h10
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, one_mul, neg_mul, mul_zero] at h1neg
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  ext i
  fin_cases i <;> simp [hw0, hw1]

end PaperLib.Module

namespace PaperLib.LinearMap

/-- Positive witness: `fun x : Fin 2 → ℚ ↦ x 0` admits a non-bijective linear preserver. -/
theorem exists_not_bijective_preserves_fst_finTwo_rat :
    ∃ T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      ¬ Function.Bijective T ∧ ∀ x, (fun y : Fin 2 → ℚ ↦ y 0) (T x) = x 0 :=
  (PaperLib.Module.funcRadical_ne_bot_iff (fun x : Fin 2 → ℚ ↦ x 0)).mp
    PaperLib.Module.funcRadical_fst_finTwo_rat_ne_bot

private noncomputable def oddShiftWitnessFun (p : Polynomial ℚ) : ℚ :=
  let oddSupp := p.support.filter (fun n ↦ n % 2 = 1)
  if h : oddSupp.Nonempty then p.coeff (oddSupp.min' h + 1) else 0

private theorem oddShiftWitnessFun_X_sq_mul (p : Polynomial ℚ) :
    oddShiftWitnessFun (Polynomial.X ^ 2 * p) = oddShiftWitnessFun p := by
  classical
  have hsupp : (Polynomial.X ^ 2 * p).support.filter (fun n ↦ n % 2 = 1) =
      (p.support.filter (fun n ↦ n % 2 = 1)).map (addLeftEmbedding 2) := by
    ext n
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Finset.mem_map,
      addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul']
    constructor
    · rintro ⟨hcoeff, hmod⟩
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceIte] at hcoeff
        exact ⟨n - 2, ⟨hcoeff, by omega⟩, by omega⟩
      · simp [h2] at hcoeff
    · rintro ⟨k, ⟨hcoeff, hmod⟩, rfl⟩
      exact ⟨by simp [hcoeff], by omega⟩
  by_cases hp : (p.support.filter (fun n ↦ n % 2 = 1)).Nonempty
  · have hXp : ((Polynomial.X ^ 2 * p).support.filter (fun n ↦ n % 2 = 1)).Nonempty := by
      rw [hsupp]
      exact hp.map
    have hmin : ((Polynomial.X ^ 2 * p).support.filter (fun n ↦ n % 2 = 1)).min' hXp =
        2 + (p.support.filter (fun n ↦ n % 2 = 1)).min' hp := by
      apply le_antisymm
      · apply Finset.min'_le
        rw [hsupp, Finset.mem_map]
        exact ⟨_, Finset.min'_mem _ hp, rfl⟩
      · apply Finset.le_min'
        intro y hy
        rw [hsupp, Finset.mem_map] at hy
        rcases hy with ⟨k, hk, rfl⟩
        exact Nat.add_le_add_left (Finset.min'_le _ k hk) 2
    simp only [oddShiftWitnessFun, dite_eq_left hp, dite_eq_left hXp, hmin]
    have hadd : 2 + (p.support.filter (fun n ↦ n % 2 = 1)).min' hp + 1 =
        2 + ((p.support.filter (fun n ↦ n % 2 = 1)).min' hp + 1) := by omega
    rw [hadd, Polynomial.coeff_X_pow_mul']
    simp
  · have hXp : ¬ ((Polynomial.X ^ 2 * p).support.filter (fun n ↦ n % 2 = 1)).Nonempty := by
      rw [hsupp]
      simpa using hp
    simp only [oddShiftWitnessFun, dite_eq_right hp, dite_eq_right hXp]

private theorem oddShiftWitnessFun_add_C (p : Polynomial ℚ) (c : ℚ) :
    oddShiftWitnessFun (p + Polynomial.C c) = oddShiftWitnessFun p := by
  have hsupp : (p + Polynomial.C c).support.filter (fun n ↦ n % 2 = 1) =
      p.support.filter (fun n ↦ n % 2 = 1) := by
    ext n
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_add,
      Polynomial.coeff_C]
    constructor
    · rintro ⟨hcoeff, hmod⟩
      have hn : n ≠ 0 := by omega
      simpa [hn] using And.intro hcoeff hmod
    · rintro ⟨hcoeff, hmod⟩
      have hn : n ≠ 0 := by omega
      simpa [hn] using And.intro hcoeff hmod
  by_cases hp : (p.support.filter (fun n ↦ n % 2 = 1)).Nonempty
  · have hpc : ((p + Polynomial.C c).support.filter (fun n ↦ n % 2 = 1)).Nonempty :=
      hsupp ▸ hp
    have hmin : ((p + Polynomial.C c).support.filter (fun n ↦ n % 2 = 1)).min' hpc =
        (p.support.filter (fun n ↦ n % 2 = 1)).min' hp := by
      congr 1
    simp only [oddShiftWitnessFun, dite_eq_left hp, dite_eq_left hpc, hmin, Polynomial.coeff_add,
      Polynomial.coeff_C, add_eq_left, ite_eq_right_iff]
    intro h0
    omega
  · have hpc : ¬ ((p + Polynomial.C c).support.filter (fun n ↦ n % 2 = 1)).Nonempty :=
      hsupp ▸ hp
    simp only [oddShiftWitnessFun, dite_eq_right hp, dite_eq_right hpc]

/-- Infinite-dimensional sharpness witness on `Polynomial ℚ` with `T p = Polynomial.X ^ 2 * p`,
showing that `[FiniteDimensional F V]` cannot be dropped from
`PaperLib.LinearMap.map_funcRadical_le_of_preserves` (nor from
`PaperLib.LinearMap.comap_funcRadical_eq_of_preserves`). -/
theorem exists_preserves_not_map_funcRadical_le_polynomial_rat :
    ∃ (f : Polynomial ℚ → ℚ) (T : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ),
      (∀ p, T p = Polynomial.X ^ 2 * p) ∧
      (∀ p, f (T p) = f p) ∧
      ¬ ((PaperLib.Module.funcRadical ℚ f).map T ≤ PaperLib.Module.funcRadical ℚ f) := by
  refine ⟨oddShiftWitnessFun, _root_.LinearMap.mulLeft ℚ (Polynomial.X ^ 2),
    fun p ↦ rfl, oddShiftWitnessFun_X_sq_mul, ?_⟩
  intro hle
  have h1 : (1 : Polynomial ℚ) ∈ PaperLib.Module.funcRadical ℚ oddShiftWitnessFun := by
    intro v c
    rw [Polynomial.smul_eq_C_mul, mul_one]
    exact oddShiftWitnessFun_add_C v c
  have hX2 : Polynomial.X ^ 2 ∈ PaperLib.Module.funcRadical ℚ oddShiftWitnessFun := by
    simpa using hle (Submodule.mem_map_of_mem h1)
  have hcontra := PaperLib.Module.mem_funcRadical_iff.mp hX2 Polynomial.X 1
  rw [one_smul] at hcontra
  have hX_supp :
      ((Polynomial.X : Polynomial ℚ).support.filter (fun n ↦ n % 2 = 1)) = {1} := by
    ext n
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_X,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hn, _⟩
      rcases eq_or_ne n 1 with rfl | hne
      · rfl
      · exfalso
        exact hn (ite_eq_right hne.symm)
    · rintro rfl
      simp
  have hXX2_supp :
      (((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ)).support.filter (fun n ↦ n % 2 = 1)) =
        {1} := by
    ext n
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_add,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hmod⟩
      rcases eq_or_ne n 1 with rfl | hne
      · rfl
      · have hne2 : n ≠ 2 := by omega
        exfalso
        exact hn (by simp [hne.symm, hne2])
    · rintro rfl
      simp
  have hfX : oddShiftWitnessFun Polynomial.X = 0 := by
    have hne : ((Polynomial.X : Polynomial ℚ).support.filter (fun n ↦ n % 2 = 1)).Nonempty := by
      rw [hX_supp]
      exact Finset.singleton_nonempty 1
    have hmin : ((Polynomial.X : Polynomial ℚ).support.filter (fun n ↦ n % 2 = 1)).min' hne =
        1 := by
      apply le_antisymm
      · exact Finset.min'_le _ 1 (by rw [hX_supp]; exact Finset.mem_singleton_self 1)
      · exact Finset.le_min' _ _ _ fun y hy ↦ by rw [hX_supp, Finset.mem_singleton] at hy; omega
    rw [oddShiftWitnessFun, dite_eq_left hne, hmin]
    simp [Polynomial.coeff_X]
  have hfXX2 : oddShiftWitnessFun (Polynomial.X + Polynomial.X ^ 2) = 1 := by
    have hne :
        (((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ)).support.filter
          (fun n ↦ n % 2 = 1)).Nonempty := by
      rw [hXX2_supp]
      exact Finset.singleton_nonempty 1
    have hmin :
        (((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ)).support.filter
          (fun n ↦ n % 2 = 1)).min' hne = 1 := by
      apply le_antisymm
      · exact Finset.min'_le _ 1 (by rw [hXX2_supp]; exact Finset.mem_singleton_self 1)
      · exact Finset.le_min' _ _ _ fun y hy ↦ by rw [hXX2_supp, Finset.mem_singleton] at hy; omega
    rw [oddShiftWitnessFun, dite_eq_left hne, hmin]
    simp [Polynomial.coeff_X]
  rw [hfXX2, hfX] at hcontra
  norm_num at hcontra

private noncomputable def trailingEvenShift (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ (i - 2 * (p.natTrailingDegree / 2))

private theorem trailingEvenShift_X_sq_mul (p : Polynomial ℚ) :
    trailingEvenShift (Polynomial.X ^ 2 * p) = trailingEvenShift p := by
  by_cases hp : p = 0
  · subst hp
    simp [trailingEvenShift]
  · have htd : (Polynomial.X ^ 2 * p).natTrailingDegree = p.natTrailingDegree + 2 := by
      rw [mul_comm, Polynomial.natTrailingDegree_mul_X_pow hp]
    have hk : 2 * ((Polynomial.X ^ 2 * p).natTrailingDegree / 2) =
        2 * (p.natTrailingDegree / 2) + 2 := by
      rw [htd]
      omega
    have hsupp : (Polynomial.X ^ 2 * p).support = p.support.map (addLeftEmbedding 2) := by
      ext n
      simp only [Polynomial.mem_support_iff, Finset.mem_map, addLeftEmbedding_apply,
        Polynomial.coeff_X_pow_mul']
      constructor
      · intro hcoeff
        by_cases h2 : 2 ≤ n
        · simp only [h2, ↓reduceIte] at hcoeff
          exact ⟨n - 2, hcoeff, by omega⟩
        · simp [h2] at hcoeff
      · rintro ⟨k, hcoeff, rfl⟩
        simp [hcoeff]
    simp only [trailingEvenShift, hsupp, Finset.sum_map, addLeftEmbedding_apply, hk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul']
    simp [show 2 + i - (2 * (p.natTrailingDegree / 2) + 2) =
      i - 2 * (p.natTrailingDegree / 2) by omega]

/-- Infinite-dimensional sharpness witness on `Polynomial ℚ` with `T p = Polynomial.X ^ 2 * p`,
showing that `[FiniteDimensional F V]` cannot be dropped from
`PaperLib.LinearMap.bijective_of_preserves_of_funcRadical_eq_bot`. -/
theorem exists_not_bijective_preserves_funcRadical_eq_bot_polynomial_rat :
    ∃ (f : Polynomial ℚ → Polynomial ℚ) (T : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ),
      (∀ p, T p = Polynomial.X ^ 2 * p) ∧
      PaperLib.Module.funcRadical ℚ f = ⊥ ∧
      ¬ Function.Bijective T ∧
      ∀ p, f (T p) = f p := by
  refine ⟨trailingEvenShift, _root_.LinearMap.mulLeft ℚ (Polynomial.X ^ 2),
    fun p ↦ rfl, ?_, ?_, trailingEvenShift_X_sq_mul⟩
  · rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hw0
    have hev := PaperLib.Module.mem_funcRadical_iff.mp hw 0 1
    rw [zero_add, one_smul] at hev
    have h0 : trailingEvenShift 0 = 0 := by simp [trailingEvenShift]
    rw [h0] at hev
    let d := w.natTrailingDegree - 2 * (w.natTrailingDegree / 2)
    have hcoeff : (trailingEvenShift w).coeff d = 0 := by rw [hev, Polynomial.coeff_zero]
    rw [trailingEvenShift, Polynomial.finsetSum_coeff] at hcoeff
    have hd_single : ∀ i ∈ w.support,
        (Polynomial.C (w.coeff i) *
          Polynomial.X ^ (i - 2 * (w.natTrailingDegree / 2))).coeff d =
          if i = w.natTrailingDegree then w.coeff w.natTrailingDegree else 0 := by
      intro i hi
      have hle : w.natTrailingDegree ≤ i :=
        Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      have heq_iff : d = i - 2 * (w.natTrailingDegree / 2) ↔ i = w.natTrailingDegree := by
        dsimp only [d]
        omega
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hiw : i = w.natTrailingDegree
      · have hd : d = i - 2 * (w.natTrailingDegree / 2) := heq_iff.mpr hiw
        simp [hd, hiw]
      · have hd : d ≠ i - 2 * (w.natTrailingDegree / 2) := mt heq_iff.mp hiw
        simp [hd, hiw]
    rw [Finset.sum_congr rfl hd_single, Finset.sum_ite_eq'] at hcoeff
    simp only [Polynomial.natTrailingDegree_mem_support_of_ne_zero hw0, ↓reduceIte] at hcoeff
    exact Polynomial.trailingCoeff_ne_zero.mpr hw0 hcoeff
  · intro hbij
    obtain ⟨p, hp⟩ := hbij.surjective 1
    have h0 := congrArg (fun q : Polynomial ℚ ↦ q.coeff 0) hp
    change (Polynomial.X ^ 2 * p).coeff 0 = (1 : Polynomial ℚ).coeff 0 at h0
    simp at h0

end PaperLib.LinearMap

/-! ### Polynomial vanishing over finite and infinite fields -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- A univariate polynomial over a field `F` of `natDegree < ENat.card F` that vanishes
everywhere on `F` is the zero polynomial. -/
theorem eq_zero_of_eval_eq_zero_of_natDegree_lt_enatCard {F : Type*} [Field F]
    {p : Polynomial F} (hdeg : (p.natDegree : ℕ∞) < ENat.card F)
    (heval : ∀ x : F, p.eval x = 0) : p = 0 := by
  obtain hfin | hinf := finite_or_infinite F
  · have hft : Fintype F := Fintype.ofFinite F
    have hdeg' : p.natDegree < Fintype.card F := by
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hdeg
      exact hdeg
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero p Function.injective_id heval hdeg'
  · exact zero_of_eval_zero p heval

/-- Two univariate polynomials over a field `F` of `natDegree < ENat.card F` that agree
everywhere on `F` are equal. -/
theorem eq_of_eval_eq_of_natDegree_lt_enatCard {F : Type*} [Field F]
    {p q : Polynomial F}
    (hp : (p.natDegree : ℕ∞) < ENat.card F) (hq : (q.natDegree : ℕ∞) < ENat.card F)
    (heval : ∀ x : F, p.eval x = q.eval x) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_of_natDegree_lt_enatCard ?_ fun x ↦ by
    rw [eval_sub, heval x, sub_self]
  rcases le_max_iff.mp (natDegree_sub_le p q) with h | h
  · exact (Nat.cast_le.mpr h).trans_lt hp
  · exact (Nat.cast_le.mpr h).trans_lt hq

/-- Sharpness witness over `ZMod 2`: `X ^ 2 - X` is nonzero yet evaluates to `0` everywhere. -/
theorem X_sq_sub_X_zmodTwo_ne_zero_and_eval_eq_zero :
    (X ^ 2 - X : (ZMod 2)[X]) ≠ 0 ∧
      ∀ x : ZMod 2, (X ^ 2 - X : (ZMod 2)[X]).eval x = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff 2) h
    simp [coeff_X] at h2
  · intro x
    rw [eval_sub, eval_pow, eval_X]
    fin_cases x <;> decide

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- A multivariate polynomial `p : MvPolynomial (Fin n) F` over a field `F` whose partial degrees
`degreeOf i` are all strictly less than `ENat.card F` and which vanishes everywhere on
`Fin n → F` is the zero polynomial. -/
theorem eq_zero_of_eval_eq_zero_of_degreeOf_lt_enatCard {F : Type*} [Field F]
    {n : ℕ} {p : MvPolynomial (Fin n) F}
    (hdeg : ∀ i : Fin n, (p.degreeOf i : ℕ∞) < ENat.card F)
    (heval : ∀ x : Fin n → F, MvPolynomial.eval x p = 0) : p = 0 := by
  induction n with
  | zero =>
    have hC := p.eq_C_of_isEmpty
    have hev0 := heval Fin.elim0
    rw [hC, eval_C] at hev0
    rw [hC, hev0, map_zero]
  | succ n ih =>
    apply (finSuccEquiv F n).injective
    rw [map_zero]
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    rw [_root_.Polynomial.coeff_zero]
    refine ih (fun j ↦ ?_) fun x ↦ ?_
    · exact lt_of_le_of_lt (Nat.cast_le.mpr (degreeOf_coeff_finSuccEquiv p j k)) (hdeg j.succ)
    · have hmap : ((finSuccEquiv F n p).map (eval x)) = 0 := by
        refine PaperLib.Polynomial.eq_zero_of_eval_eq_zero_of_natDegree_lt_enatCard ?_ fun y ↦ ?_
        · exact lt_of_le_of_lt
            (Nat.cast_le.mpr
              (_root_.Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv p)))
            (hdeg 0)
        · rw [← eval_eq_eval_mv_eval']
          exact heval (Fin.cons y x)
      have hcoeff := congrArg (fun q ↦ q.coeff k) hmap
      simpa [_root_.Polynomial.coeff_map] using hcoeff

/-- Two multivariate polynomials `p q : MvPolynomial (Fin n) F` over a field `F` whose partial
degrees `degreeOf i` are all strictly less than `ENat.card F` are equal whenever they agree
everywhere on `Fin n → F`. -/
theorem eq_of_eval_eq_of_degreeOf_lt_enatCard {F : Type*} [Field F]
    {n : ℕ} {p q : MvPolynomial (Fin n) F}
    (hp : ∀ i : Fin n, (p.degreeOf i : ℕ∞) < ENat.card F)
    (hq : ∀ i : Fin n, (q.degreeOf i : ℕ∞) < ENat.card F)
    (heval : ∀ x : Fin n → F, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_of_degreeOf_lt_enatCard (fun i ↦ ?_) fun x ↦ by
    rw [map_sub, heval x, sub_self]
  rcases le_max_iff.mp (degreeOf_sub_le i p q) with h | h
  · exact (Nat.cast_le.mpr h).trans_lt (hp i)
  · exact (Nat.cast_le.mpr h).trans_lt (hq i)

end PaperLib.MvPolynomial
