module

public import PaperLib.RingTheory.HahnSeries.LexTower
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.LaurentSeries.Derivative

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.HahnSeries.Valuation
import TauCeti.RingTheory.HahnSeries.EmbDomain

/-!
# Nilsson-Class Formal Differential Ring

This module develops the formal differential ring of polynomials in a formal logarithm over complex
Hahn series with lexicographically ordered complex exponents:

1. **Lexicographic complex exponents and `ComplexHahn`**:
   - `LexComplex := LexAddPair ℝ ℝ`, additive equivalences `toLexComplex` / `ofLexComplex` with `ℂ`,
     strictly monotone embeddings `intToLexComplex : ℤ →+o LexComplex` and
     `ratToLexComplex : ℚ →+o LexComplex`;
   - `ComplexHahn := HahnSeries LexComplex ℂ`, injective embeddings `laurentToComplexHahn` and
     `ratHahnToComplexHahn`, and the Euler derivation `eulerDerivHahn = t d/dt` with constant field
     `ℂ`.
2. **Nilsson-class polynomial ring `NilssonRing = Polynomial ComplexHahn`**:
   - `eulerDerivNilsson` extending `eulerDerivHahn` with `D(L) = 1` (`L = Polynomial.X`), its
     localization `fracNilssonEulerDeriv` on `RatFunc ComplexHahn`, and exact constant-field
     characterizations;
   - the `LexComplex`-valued valuation `nilssonLexOrder` and real valuation `nilssonValReal`,
     multiplicativity, ultrametric bounds, non-decrease under `eulerDerivNilsson`, and the
     residue-valuation identity `coeff_zero_eq_of_eulerDerivNilsson_eq_mul`.

All results are proved under standard Lean axioms.

## Main declarations

* `HahnSeries.LexComplex`, `HahnSeries.toLexComplex`, `HahnSeries.ofLexComplex`,
  `HahnSeries.intToLexComplex`, `HahnSeries.ratToLexComplex`
* `HahnSeries.ComplexHahn`, `HahnSeries.laurentToComplexHahn`, `HahnSeries.ratHahnToComplexHahn`,
  `HahnSeries.eulerDerivHahn`, `HahnSeries.eulerDerivHahn_eq_zero_iff`
* `HahnSeries.NilssonRing`, `HahnSeries.laurentToNilsson`, `HahnSeries.eulerDerivNilsson`,
  `HahnSeries.fracNilssonEulerDeriv`, `HahnSeries.eulerDerivNilsson_eq_zero_iff`,
  `HahnSeries.fracNilssonEulerDeriv_eq_zero_iff`
* `HahnSeries.nilssonLexOrder`, `HahnSeries.nilssonValReal`, `HahnSeries.nilssonLexOrder_mul`,
  `HahnSeries.nilssonValReal_prod`, `HahnSeries.nilssonValReal_sum_ge`,
  `HahnSeries.nilssonLexOrder_eulerDeriv_ge`, `HahnSeries.coeff_zero_eq_of_eulerDerivNilsson_eq_mul`
-/

public section

namespace PaperLib.HahnSeries

open _root_.HahnSeries

/-! ### 1. Lexicographic complex exponents and `ComplexHahn` -/

/-- Complex numbers equipped with componentwise addition and lexicographic order comparing real
parts before imaginary parts. -/
abbrev LexComplex := LexAddPair ℝ ℝ

/-- Additive equivalence `ℂ ≃+ LexComplex` sending `z` to `⟨z.re, z.im⟩`. -/
def toLexComplex : ℂ ≃+ LexComplex where
  toFun z := ⟨z.re, z.im⟩
  invFun p := ⟨p.fst, p.snd⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl
  map_add' z w := by ext <;> rfl

/-- Additive equivalence `LexComplex ≃+ ℂ` sending `⟨x, y⟩` to `x + y i`. -/
def ofLexComplex : LexComplex ≃+ ℂ := toLexComplex.symm

@[simp] theorem toLexComplex_apply_fst (z : ℂ) : (toLexComplex z).fst = z.re := by rfl

@[simp] theorem toLexComplex_apply_snd (z : ℂ) : (toLexComplex z).snd = z.im := by rfl

@[simp] theorem ofLexComplex_apply_re (p : LexComplex) : (ofLexComplex p).re = p.fst := by rfl

@[simp] theorem ofLexComplex_apply_im (p : LexComplex) : (ofLexComplex p).im = p.snd := by rfl

@[simp] theorem ofLexComplex_toLexComplex (z : ℂ) : ofLexComplex (toLexComplex z) = z :=
  toLexComplex.symm_apply_apply z

@[simp] theorem toLexComplex_ofLexComplex (p : LexComplex) : toLexComplex (ofLexComplex p) = p :=
  toLexComplex.apply_symm_apply p

theorem ofLexComplex_eq_zero_iff (p : LexComplex) : ofLexComplex p = 0 ↔ p = 0 :=
  ofLexComplex.map_eq_zero_iff

private lemma lexComplex_fst_mono : Monotone (LexAddPair.fst : LexComplex → ℝ) := by
  intro p q hpq
  rcases LexAddPair.le_iff.mp hpq with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Order-preserving additive embedding `ℤ →+o LexComplex` sending `n` to `⟨(n : ℝ), 0⟩`. -/
def intToLexComplex : ℤ →+o LexComplex where
  toFun n := ⟨(n : ℝ), 0⟩
  map_zero' := by ext <;> simp
  map_add' m n := by ext <;> simp
  monotone' m n hmn := by
    rw [LexAddPair.le_iff]
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · exact Or.inl (Int.cast_lt.mpr hlt)
    · exact Or.inr ⟨rfl, le_rfl⟩

@[simp] theorem fst_intToLexComplex (n : ℤ) : (intToLexComplex n).fst = (n : ℝ) := by rfl

@[simp] theorem snd_intToLexComplex (n : ℤ) : (intToLexComplex n).snd = 0 := by rfl

theorem intToLexComplex_injective : Function.Injective intToLexComplex := by
  intro m n h
  exact Int.cast_injective (α := ℝ) (congrArg LexAddPair.fst h)

@[simp] theorem ofLexComplex_intToLexComplex (n : ℤ) :
    ofLexComplex (intToLexComplex n) = (n : ℂ) := by
  apply Complex.ext <;> simp

/-- Order-preserving additive embedding `ℚ →+o LexComplex` sending `q` to `⟨(q : ℝ), 0⟩`. -/
def ratToLexComplex : ℚ →+o LexComplex where
  toFun q := ⟨(q : ℝ), 0⟩
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  monotone' p q hpq := by
    rw [LexAddPair.le_iff]
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · exact Or.inl (Rat.cast_lt.mpr hlt)
    · exact Or.inr ⟨rfl, le_rfl⟩

@[simp] theorem fst_ratToLexComplex (q : ℚ) : (ratToLexComplex q).fst = (q : ℝ) := by rfl

@[simp] theorem snd_ratToLexComplex (q : ℚ) : (ratToLexComplex q).snd = 0 := by rfl

theorem ratToLexComplex_injective : Function.Injective ratToLexComplex := by
  intro p q h
  exact Rat.cast_injective (α := ℝ) (congrArg LexAddPair.fst h)

@[simp] theorem ofLexComplex_ratToLexComplex (q : ℚ) :
    ofLexComplex (ratToLexComplex q) = (q : ℂ) := by
  apply Complex.ext <;> simp

@[simp] theorem ratToLexComplex_intCast (n : ℤ) :
    ratToLexComplex (n : ℚ) = intToLexComplex n := by
  ext <;> simp

/-- Field of complex Hahn series with lexicographically ordered complex exponents. -/
abbrev ComplexHahn := HahnSeries LexComplex ℂ

/-- Canonical `ℂ`-algebra embedding `LaurentSeries ℂ →ₐ[ℂ] ComplexHahn`. -/
noncomputable def laurentToComplexHahn : LaurentSeries ℂ →ₐ[ℂ] ComplexHahn where
  toFun := embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom intToLexComplex
    intToLexComplex_injective)
  map_one' := embDomain_one _ (by
    rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_zero])
  map_mul' := embDomain_mul _ fun a b ↦ by
    rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_add]
  map_zero' := embDomain_zero
  map_add' := embDomain_add _
  commutes' c := by
    change embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom intToLexComplex
      intToLexComplex_injective) (ofPowerSeries ℤ ℂ (PowerSeries.C c)) = C c
    rw [ofPowerSeries_C, C_apply, embDomain_single,
      coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_zero, C_apply]

theorem laurentToComplexHahn_def (f : LaurentSeries ℂ) :
    laurentToComplexHahn f =
      embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom intToLexComplex
        intToLexComplex_injective) f := by
  rfl

theorem laurentToComplexHahn_injective : Function.Injective laurentToComplexHahn := by
  intro f g h
  rw [laurentToComplexHahn_def, laurentToComplexHahn_def] at h
  exact embDomain_injective h

@[simp] theorem coeff_laurentToComplexHahn_intToLexComplex (f : LaurentSeries ℂ) (n : ℤ) :
    (laurentToComplexHahn f).coeff (intToLexComplex n) = f.coeff n := by
  rw [laurentToComplexHahn_def]
  have h := embDomain_coeff
    (f := orderEmbeddingOfInjectiveOrderAddMonoidHom intToLexComplex intToLexComplex_injective)
    (x := f) (a := n)
  simpa [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] using h

theorem coeff_laurentToComplexHahn_of_notMem_range (f : LaurentSeries ℂ) {α : LexComplex}
    (hα : α ∉ Set.range intToLexComplex) :
    (laurentToComplexHahn f).coeff α = 0 := by
  rw [laurentToComplexHahn_def]
  exact embDomain_of_notMem_range (by
    simpa [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] using hα)

@[simp] theorem laurentToComplexHahn_single (n : ℤ) (c : ℂ) :
    laurentToComplexHahn (single n c) = single (intToLexComplex n) c := by
  rw [laurentToComplexHahn_def, embDomain_single,
    coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]

theorem order_laurentToComplexHahn (f : LaurentSeries ℂ) :
    (laurentToComplexHahn f).order = intToLexComplex f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : laurentToComplexHahn f ≠ 0 :=
      fun h0 ↦ hf (laurentToComplexHahn_injective (by simpa using h0))
    have htop : (laurentToComplexHahn f).orderTop = f.orderTop.map intToLexComplex := by
      rw [laurentToComplexHahn_def, orderTop_embDomain,
        coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
    rw [← order_eq_orderTop_of_ne_zero hne, ← order_eq_orderTop_of_ne_zero hf,
      WithTop.map_coe] at htop
    exact WithTop.coe_injective htop

/-- Canonical `ℂ`-algebra embedding `HahnSeries ℚ ℂ →ₐ[ℂ] ComplexHahn`. -/
noncomputable def ratHahnToComplexHahn : HahnSeries ℚ ℂ →ₐ[ℂ] ComplexHahn where
  toFun := embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom ratToLexComplex
    ratToLexComplex_injective)
  map_one' := embDomain_one _ (by
    rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_zero])
  map_mul' := embDomain_mul _ fun a b ↦ by
    rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_add]
  map_zero' := embDomain_zero
  map_add' := embDomain_add _
  commutes' c := by
    change embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom ratToLexComplex
      ratToLexComplex_injective) (ofPowerSeries ℚ ℂ (PowerSeries.C c)) = C c
    rw [ofPowerSeries_C, C_apply, embDomain_single,
      coe_orderEmbeddingOfInjectiveOrderAddMonoidHom, map_zero, C_apply]

theorem ratHahnToComplexHahn_def (f : HahnSeries ℚ ℂ) :
    ratHahnToComplexHahn f =
      embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom ratToLexComplex
        ratToLexComplex_injective) f := by
  rfl

theorem ratHahnToComplexHahn_injective : Function.Injective ratHahnToComplexHahn := by
  intro f g h
  rw [ratHahnToComplexHahn_def, ratHahnToComplexHahn_def] at h
  exact embDomain_injective h

@[simp] theorem coeff_ratHahnToComplexHahn_ratToLexComplex (f : HahnSeries ℚ ℂ) (q : ℚ) :
    (ratHahnToComplexHahn f).coeff (ratToLexComplex q) = f.coeff q := by
  rw [ratHahnToComplexHahn_def]
  have h := embDomain_coeff
    (f := orderEmbeddingOfInjectiveOrderAddMonoidHom ratToLexComplex ratToLexComplex_injective)
    (x := f) (a := q)
  simpa [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] using h

theorem coeff_ratHahnToComplexHahn_of_notMem_range (f : HahnSeries ℚ ℂ) {α : LexComplex}
    (hα : α ∉ Set.range ratToLexComplex) :
    (ratHahnToComplexHahn f).coeff α = 0 := by
  rw [ratHahnToComplexHahn_def]
  exact embDomain_of_notMem_range (by
    simpa [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom] using hα)

@[simp] theorem ratHahnToComplexHahn_single (q : ℚ) (c : ℂ) :
    ratHahnToComplexHahn (single q c) = single (ratToLexComplex q) c := by
  rw [ratHahnToComplexHahn_def, embDomain_single,
    coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]

theorem order_ratHahnToComplexHahn (f : HahnSeries ℚ ℂ) :
    (ratHahnToComplexHahn f).order = ratToLexComplex f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : ratHahnToComplexHahn f ≠ 0 :=
      fun h0 ↦ hf (ratHahnToComplexHahn_injective (by simpa using h0))
    have htop : (ratHahnToComplexHahn f).orderTop = f.orderTop.map ratToLexComplex := by
      rw [ratHahnToComplexHahn_def, orderTop_embDomain,
        coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
    rw [← order_eq_orderTop_of_ne_zero hne, ← order_eq_orderTop_of_ne_zero hf,
      WithTop.map_coe] at htop
    exact WithTop.coe_injective htop

@[simp] theorem ratHahnToComplexHahn_ramifiedEmbedding_one (f : LaurentSeries ℂ) :
    ratHahnToComplexHahn (LaurentSeries.ramifiedEmbedding ℂ 1 f) = laurentToComplexHahn f := by
  ext α
  by_cases hα : α ∈ Set.range ratToLexComplex
  · rcases hα with ⟨q, rfl⟩
    rw [coeff_ratHahnToComplexHahn_ratToLexComplex]
    by_cases hq : q.den = 1
    · have hqint : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hq]; simp
      rw [hqint, ratToLexComplex_intCast, coeff_laurentToComplexHahn_intToLexComplex]
      have hdiv : ((q.num : ℚ) / (1 : ℕ+)) = (q.num : ℚ) := by simp
      simpa [hdiv] using LaurentSeries.coeff_ramifiedEmbedding_intCast_div 1 f q.num
    · have hndvd : ¬ q.den ∣ (1 : ℕ+) := fun hd ↦ hq (Nat.dvd_one.mp hd)
      rw [LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 f hndvd]
      symm
      refine coeff_laurentToComplexHahn_of_notMem_range f ?_
      rintro ⟨n, hn⟩
      have hqn : q = (n : ℚ) := ratToLexComplex_injective (by simpa using hn.symm)
      exact hq (by rw [hqn]; simp)
  · rw [coeff_ratHahnToComplexHahn_of_notMem_range _ hα]
    symm
    refine coeff_laurentToComplexHahn_of_notMem_range f ?_
    rintro ⟨n, rfl⟩
    exact hα ⟨(n : ℚ), ratToLexComplex_intCast n⟩

/-- Euler derivation `t d/dt` on `ComplexHahn`, multiplying the `α`-th coefficient by
`ofLexComplex α`. -/
noncomputable def eulerDerivHahn : Derivation ℂ ComplexHahn ComplexHahn :=
  weightDerivation ofLexComplex.toAddMonoidHom

@[simp] theorem coeff_eulerDerivHahn (f : ComplexHahn) (α : LexComplex) :
    (eulerDerivHahn f).coeff α = ofLexComplex α * f.coeff α :=
  coeff_weightDerivation ofLexComplex.toAddMonoidHom f α

theorem support_eulerDerivHahn_subset (f : ComplexHahn) :
    (eulerDerivHahn f).support ⊆ f.support :=
  support_weightDerivation_subset ofLexComplex.toAddMonoidHom f

@[simp] theorem eulerDerivHahn_single (α : LexComplex) (c : ℂ) :
    eulerDerivHahn (single α c) = single α (ofLexComplex α * c) :=
  weightDerivation_single ofLexComplex.toAddMonoidHom α c

theorem eulerDerivHahn_C (c : ℂ) :
    eulerDerivHahn (C c : ComplexHahn) = 0 := by
  rw [C_apply, eulerDerivHahn_single, map_zero, zero_mul, map_zero]

/-- On Laurent series embedded into `ComplexHahn`, `eulerDerivHahn` agrees with `t d/dt`. -/
theorem eulerDerivHahn_laurentToComplexHahn (f : LaurentSeries ℂ) :
    eulerDerivHahn (laurentToComplexHahn f) =
      laurentToComplexHahn (single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f) := by
  ext α
  rw [coeff_eulerDerivHahn]
  by_cases hα : α ∈ Set.range intToLexComplex
  · rcases hα with ⟨n, rfl⟩
    rw [coeff_laurentToComplexHahn_intToLexComplex, coeff_laurentToComplexHahn_intToLexComplex,
      ofLexComplex_intToLexComplex, LaurentSeries.coeff_single_one_mul_derivative, zsmul_eq_mul]
  · rw [coeff_laurentToComplexHahn_of_notMem_range _ hα,
      coeff_laurentToComplexHahn_of_notMem_range _ hα, mul_zero]

/-- The kernel of `eulerDerivHahn` consists precisely of constant complex series `HahnSeries.C c`.
-/
theorem eulerDerivHahn_eq_zero_iff {f : ComplexHahn} :
    eulerDerivHahn f = 0 ↔ ∃ c : ℂ, (C c : ComplexHahn) = f := by
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, ?_⟩
  · ext α
    by_cases hα : α = 0
    · subst hα; simp
    · have hcoeff : ofLexComplex α * f.coeff α = 0 := by
        simpa [coeff_eulerDerivHahn] using congrArg (fun x : ComplexHahn ↦ x.coeff α) h
      have hne : ofLexComplex α ≠ 0 := by simpa using hα
      have hfα : f.coeff α = 0 := (mul_eq_zero.mp hcoeff).resolve_left hne
      simp [C_apply, coeff_single_of_ne hα, hfα]
  · rintro ⟨c, rfl⟩
    exact eulerDerivHahn_C c

/-! ### 2. `NilssonRing = Polynomial ComplexHahn`, Euler derivation, and valuation -/

/-- Formal Nilsson-class ring `ComplexHahn[L]` where `L = Polynomial.X` represents `log t`. -/
abbrev NilssonRing := Polynomial ComplexHahn

/-- Canonical `ℂ`-algebra embedding `LaurentSeries ℂ →ₐ[ℂ] NilssonRing`. -/
noncomputable def laurentToNilsson : LaurentSeries ℂ →ₐ[ℂ] NilssonRing where
  toFun f := Polynomial.C (laurentToComplexHahn f)
  map_one' := by simp
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp
  commutes' c := by
    change Polynomial.C (laurentToComplexHahn (algebraMap ℂ (LaurentSeries ℂ) c)) =
      Polynomial.C (algebraMap ℂ ComplexHahn c)
    rw [AlgHom.commutes]

@[simp] theorem laurentToNilsson_apply (f : LaurentSeries ℂ) :
    laurentToNilsson f = Polynomial.C (laurentToComplexHahn f) := by rfl

theorem laurentToNilsson_injective : Function.Injective laurentToNilsson :=
  Polynomial.C_injective.comp laurentToComplexHahn_injective

private noncomputable def coeffwisePolyMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (P : Polynomial A) : Polynomial A :=
  P.sum fun k a ↦ Polynomial.monomial k (d a)

private lemma coeff_coeffwisePolyMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (P : Polynomial A) (k : ℕ) :
    (coeffwisePolyMap d P).coeff k = d (P.coeff k) := by
  classical
  rw [coeffwisePolyMap, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro h; exact (h hk).elim
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
    simp [hbk]

private noncomputable def coeffwisePolyDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : Derivation R (Polynomial A) (Polynomial A) where
  toFun := coeffwisePolyMap d
  map_add' P Q := by
    ext k
    simp [coeff_coeffwisePolyMap]
  map_smul' r P := by
    ext k
    simp [coeff_coeffwisePolyMap]
  map_one_eq_zero' := by
    ext k
    by_cases hk : k = 0 <;> simp [coeff_coeffwisePolyMap, Polynomial.coeff_one, hk]
  leibniz' P Q := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, coeff_coeffwisePolyMap,
      Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
    · intro x
      simp [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
    · intro x _
      simp [mul_comm]

private lemma coeff_coeffwisePolyDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (P : Polynomial A) (k : ℕ) :
    (coeffwisePolyDeriv d P).coeff k = d (P.coeff k) :=
  coeff_coeffwisePolyMap d P k

private noncomputable def polyDerivC : Derivation ℂ NilssonRing NilssonRing where
  toFun := Polynomial.derivative
  map_add' _ _ := Polynomial.derivative_add
  map_smul' c P := by
    ext k
    simp [Polynomial.coeff_derivative]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' P Q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Polynomial.derivative_mul]
    ring

/-- Euler derivation on `NilssonRing = ComplexHahn[L]`, acting by `eulerDerivHahn` on coefficients
and sending `L = Polynomial.X` to `1`. -/
noncomputable def eulerDerivNilsson : Derivation ℂ NilssonRing NilssonRing :=
  coeffwisePolyDeriv eulerDerivHahn + polyDerivC

@[simp] theorem coeff_eulerDerivNilsson (P : NilssonRing) (k : ℕ) :
    (eulerDerivNilsson P).coeff k =
      eulerDerivHahn (P.coeff k) + ((k + 1 : ℂ) • P.coeff (k + 1)) := by
  change (coeffwisePolyDeriv eulerDerivHahn P).coeff k +
      (Polynomial.derivative P).coeff k = _
  rw [coeff_coeffwisePolyDeriv, Polynomial.coeff_derivative]
  congr 1
  rw [← C_mul_eq_smul, show (C ((k + 1 : ℂ)) : ComplexHahn) = ((k + 1 : ℕ) : ComplexHahn) by
    simp [← single_zero_natCast, C_apply], mul_comm]
  push_cast
  rfl

@[simp] theorem eulerDerivNilsson_C (f : ComplexHahn) :
    eulerDerivNilsson (Polynomial.C f) = Polynomial.C (eulerDerivHahn f) := by
  ext k
  rw [coeff_eulerDerivNilsson]
  by_cases hk : k = 0
  · subst hk; simp [Polynomial.coeff_C]
  · simp [Polynomial.coeff_C, hk]

@[simp] theorem eulerDerivNilsson_X :
    eulerDerivNilsson (Polynomial.X : NilssonRing) = 1 := by
  ext k
  rw [coeff_eulerDerivNilsson]
  rcases k with _ | _ | k
  · simp [Polynomial.coeff_X]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- On embedded Laurent series, `eulerDerivNilsson` agrees with `t d/dt`. -/
theorem eulerDerivNilsson_laurentToNilsson (f : LaurentSeries ℂ) :
    eulerDerivNilsson (laurentToNilsson f) =
      laurentToNilsson (single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f) := by
  simp [laurentToNilsson_apply, eulerDerivHahn_laurentToComplexHahn]

/-- The kernel of `eulerDerivNilsson` consists precisely of complex constants
`Polynomial.C (HahnSeries.C c)`. -/
theorem eulerDerivNilsson_eq_zero_iff {P : NilssonRing} :
    eulerDerivNilsson P = 0 ↔ ∃ c : ℂ, Polynomial.C (C c : ComplexHahn) = P := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hP : P = 0
    · exact ⟨0, by simp [hP]⟩
    · have hdeg : P.natDegree = 0 := by
        by_contra hpos
        have h1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hpos
        have htop : eulerDerivHahn (P.coeff P.natDegree) = 0 := by
          have hc := congrArg (fun Q : NilssonRing ↦ Q.coeff P.natDegree) h
          rw [coeff_eulerDerivNilsson, Polynomial.coeff_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), smul_zero,
            add_zero] at hc
          exact hc
        obtain ⟨c, hc⟩ := eulerDerivHahn_eq_zero_iff.mp htop
        have hc0 : c ≠ 0 := by
          intro h0
          apply Polynomial.leadingCoeff_ne_zero.mpr hP
          rw [Polynomial.leadingCoeff, ← hc, h0, C_zero]
        have hsub := congrArg (fun Q : NilssonRing ↦ Q.coeff (P.natDegree - 1)) h
        rw [coeff_eulerDerivNilsson, Polynomial.coeff_zero,
          show P.natDegree - 1 + 1 = P.natDegree from Nat.sub_add_cancel h1] at hsub
        have h0 := congrArg (fun f : ComplexHahn ↦ f.coeff 0) hsub
        rw [coeff_add, coeff_eulerDerivHahn, map_zero, zero_mul, zero_add,
          coeff_smul, ← hc, C_apply, coeff_single_same, coeff_zero, smul_eq_mul] at h0
        have hnat : ((P.natDegree - 1 : ℕ) : ℂ) + 1 = (P.natDegree : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel h1
        rw [hnat] at h0
        have hdeg_ne : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
        exact mul_ne_zero hdeg_ne hc0 h0
      have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : eulerDerivHahn (P.coeff 0) = 0 := by
        have := congrArg (fun Q : NilssonRing ↦ Q.coeff 0) h
        rw [hP_C, eulerDerivNilsson_C, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
        exact this
      obtain ⟨c, hc⟩ := eulerDerivHahn_eq_zero_iff.mp hc0
      exact ⟨c, by rw [hc, ← hP_C]⟩
  · rintro ⟨c, rfl⟩
    rw [eulerDerivNilsson_C, eulerDerivHahn_C, Polynomial.C_0]

/-- Extension of `eulerDerivNilsson` to the fraction field `RatFunc ComplexHahn`. -/
noncomputable def fracNilssonEulerDeriv :
    Derivation ℂ (RatFunc ComplexHahn) (RatFunc ComplexHahn) :=
  ((Algebra.linearMap NilssonRing (RatFunc ComplexHahn)).compDer
    eulerDerivNilsson).extendOfIsLocalization (nonZeroDivisors NilssonRing)

@[simp] theorem fracNilssonEulerDeriv_algebraMap (P : NilssonRing) :
    fracNilssonEulerDeriv (algebraMap NilssonRing (RatFunc ComplexHahn) P) =
      algebraMap NilssonRing (RatFunc ComplexHahn) (eulerDerivNilsson P) :=
  Derivation.extendOfIsLocalization_algebraMap (nonZeroDivisors NilssonRing) _ P

private lemma coeff_eulerDerivNilsson_eq_zero_of_monic_ge {d : NilssonRing} (hd : d.Monic)
    {k : ℕ} (hk : d.natDegree ≤ k) :
    (eulerDerivNilsson d).coeff k = 0 := by
  rw [coeff_eulerDerivNilsson]
  have hk1 : d.coeff (k + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hk)
  rw [hk1, smul_zero, add_zero]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · change eulerDerivHahn d.leadingCoeff = 0
    rw [hd.leadingCoeff]
    exact eulerDerivHahn.map_one_eq_zero
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]

/-- The kernel of `fracNilssonEulerDeriv` on `RatFunc ComplexHahn` consists precisely of complex
constants. -/
theorem fracNilssonEulerDeriv_eq_zero_iff {q : RatFunc ComplexHahn} :
    fracNilssonEulerDeriv q = 0 ↔ ∃ c : ℂ, algebraMap ℂ (RatFunc ComplexHahn) c = q := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · set p := q.num
    set d := q.denom
    have hd_monic : d.Monic := RatFunc.monic_denom q
    have hd_ne : d ≠ 0 := RatFunc.denom_ne_zero q
    have hcop : IsCoprime p d := RatFunc.isCoprime_num_denom q
    have hmul : algebraMap NilssonRing (RatFunc ComplexHahn) p =
        q * algebraMap NilssonRing (RatFunc ComplexHahn) d := by
      have hdiv := RatFunc.num_div_denom q
      have hd_alg : algebraMap NilssonRing (RatFunc ComplexHahn) d ≠ 0 :=
        RatFunc.algebraMap_ne_zero hd_ne
      exact (div_eq_iff hd_alg).mp hdiv
    have hder := congrArg fracNilssonEulerDeriv hmul
    rw [fracNilssonEulerDeriv_algebraMap, Derivation.leibniz, hq, smul_zero, add_zero,
      smul_eq_mul, fracNilssonEulerDeriv_algebraMap] at hder
    have hmul2 : algebraMap NilssonRing (RatFunc ComplexHahn) (eulerDerivNilsson p * d) =
        algebraMap NilssonRing (RatFunc ComplexHahn) (p * eulerDerivNilsson d) := by
      rw [map_mul, map_mul, hder, mul_assoc, mul_comm (algebraMap _ _ (eulerDerivNilsson d)),
        ← mul_assoc, ← hmul]
    have hpoly : eulerDerivNilsson p * d = p * eulerDerivNilsson d :=
      RatFunc.algebraMap_injective ComplexHahn hmul2
    have hdvd : d ∣ eulerDerivNilsson d :=
      hcop.symm.dvd_of_dvd_mul_left ⟨eulerDerivNilsson p, by rw [← hpoly, mul_comm]⟩
    have hDd : eulerDerivNilsson d = 0 := by
      by_contra hne
      have hle : d.natDegree ≤ (eulerDerivNilsson d).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hlc : (eulerDerivNilsson d).leadingCoeff = 0 :=
        coeff_eulerDerivNilsson_eq_zero_of_monic_ge hd_monic hle
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hlc
    obtain ⟨c_d, hcd⟩ := eulerDerivNilsson_eq_zero_iff.mp hDd
    have hd_deg : d.natDegree = 0 := by rw [← hcd]; exact Polynomial.natDegree_C _
    have hd_one : d = 1 := Polynomial.eq_one_of_monic_natDegree_zero hd_monic hd_deg
    have hDp : eulerDerivNilsson p = 0 := by
      simpa [hd_one, hDd] using hpoly
    obtain ⟨c, hc⟩ := eulerDerivNilsson_eq_zero_iff.mp hDp
    refine ⟨c, ?_⟩
    have hq_eq : q = algebraMap NilssonRing (RatFunc ComplexHahn) p := by
      simpa [hd_one] using hmul.symm
    rw [hq_eq, ← hc]
    change algebraMap ℂ (RatFunc ComplexHahn) c =
      algebraMap NilssonRing (RatFunc ComplexHahn) (algebraMap ℂ NilssonRing c)
    exact IsScalarTower.algebraMap_apply ℂ NilssonRing (RatFunc ComplexHahn) c
  · rintro ⟨c, rfl⟩
    exact fracNilssonEulerDeriv.map_algebraMap c

/-! #### Valuation `nilssonLexOrder` and `nilssonValReal` -/

/-- Minimum `LexComplex` order across the nonzero coefficients of a Nilsson polynomial `P`
(totalized to `0` when `P = 0`). -/
noncomputable def nilssonLexOrder (P : NilssonRing) : LexComplex :=
  if h : P.support.Nonempty then
    (P.support.image fun k ↦ (P.coeff k).order).min' (h.image _)
  else 0

/-- Dominant real part of `nilssonLexOrder P`. -/
noncomputable def nilssonValReal (P : NilssonRing) : ℝ :=
  (nilssonLexOrder P).fst

theorem nilssonValReal_def (P : NilssonRing) :
    nilssonValReal P = (nilssonLexOrder P).fst := by rfl

theorem nilssonLexOrder_eq_min' {P : NilssonRing} (hP : P.support.Nonempty) :
    nilssonLexOrder P = (P.support.image fun k ↦ (P.coeff k).order).min' (hP.image _) := by
  simp only [nilssonLexOrder, hP, ↓reduceDIte]

@[simp] theorem nilssonLexOrder_zero : nilssonLexOrder 0 = 0 := by
  simp [nilssonLexOrder]

@[simp] theorem nilssonValReal_zero : nilssonValReal 0 = 0 := by
  simp [nilssonValReal]

theorem nilssonLexOrder_le_order {P : NilssonRing} {k : ℕ} (hk : k ∈ P.support) :
    nilssonLexOrder P ≤ (P.coeff k).order := by
  have hne : P.support.Nonempty := ⟨k, hk⟩
  rw [nilssonLexOrder_eq_min' hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)

theorem exists_mem_support_order_eq_nilssonLexOrder {P : NilssonRing} (hP : P ≠ 0) :
    ∃ k ∈ P.support, (P.coeff k).order = nilssonLexOrder P := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  have hmem := Finset.min'_mem (P.support.image fun k ↦ (P.coeff k).order) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
  refine ⟨k, hk, ?_⟩
  rw [nilssonLexOrder_eq_min' hne]
  exact heq

@[simp] theorem nilssonLexOrder_neg (P : NilssonRing) :
    nilssonLexOrder (-P) = nilssonLexOrder P := by
  simp only [nilssonLexOrder, Polynomial.support_neg, Polynomial.coeff_neg, order_neg]

@[simp] theorem nilssonValReal_neg (P : NilssonRing) :
    nilssonValReal (-P) = nilssonValReal P := by
  simp [nilssonValReal]

@[simp] theorem nilssonValReal_units_smul (u : ℤˣ) (P : NilssonRing) :
    nilssonValReal (u • P) = nilssonValReal P := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem nilssonLexOrder_C {f : ComplexHahn} (hf : f ≠ 0) :
    nilssonLexOrder (Polynomial.C f) = f.order := by
  have hsupp : (Polynomial.C f).support = {0} := Polynomial.support_C hf
  have hne : (Polynomial.C f).support.Nonempty := by rw [hsupp]; exact Finset.singleton_nonempty 0
  rw [nilssonLexOrder_eq_min' hne]
  simp [hsupp]

theorem nilssonValReal_C {f : ComplexHahn} (hf : f ≠ 0) :
    nilssonValReal (Polynomial.C f) = f.order.fst := by
  rw [nilssonValReal, nilssonLexOrder_C hf]

@[simp] theorem nilssonLexOrder_one : nilssonLexOrder 1 = 0 := by
  rw [← Polynomial.C_1, nilssonLexOrder_C one_ne_zero, order_one]

@[simp] theorem nilssonValReal_one : nilssonValReal 1 = 0 := by
  simp [nilssonValReal]

theorem nilssonValReal_laurentToNilsson {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    nilssonValReal (laurentToNilsson f) = (f.order : ℝ) := by
  have hne : laurentToComplexHahn f ≠ 0 :=
    fun h0 ↦ hf (laurentToComplexHahn_injective (by simpa using h0))
  rw [laurentToNilsson_apply, nilssonValReal_C hne, order_laurentToComplexHahn,
    fst_intToLexComplex]

private lemma le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → ComplexHahn)
    (α : WithTop LexComplex) (h : ∀ i ∈ s, α ≤ (f i).orderTop) :
    α ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) ?_
    exact min_orderTop_le_orderTop_add

private lemma nilssonLexOrder_le_orderTop_coeff (P : NilssonRing) (k : ℕ) :
    (nilssonLexOrder P : WithTop LexComplex) ≤ (P.coeff k).orderTop := by
  by_cases hk : P.coeff k = 0
  · simp [hk]
  · rw [← order_eq_orderTop_of_ne_zero hk, WithTop.coe_le_coe]
    exact nilssonLexOrder_le_order (Polynomial.mem_support_iff.mpr hk)

/-- Multiplicativity of `nilssonLexOrder` on nonzero Nilsson polynomials. -/
theorem nilssonLexOrder_mul {P Q : NilssonRing} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    nilssonLexOrder (P * Q) = nilssonLexOrder P + nilssonLexOrder Q := by
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  apply le_antisymm
  · set α := nilssonLexOrder P
    set β := nilssonLexOrder Q
    set SP := P.support.filter (fun k ↦ (P.coeff k).order = α)
    set SQ := Q.support.filter (fun k ↦ (Q.coeff k).order = β)
    have hSP : SP.Nonempty := by
      obtain ⟨k, hk, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hP
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hord⟩⟩
    have hSQ : SQ.Nonempty := by
      obtain ⟨k, hk, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hQ
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hord⟩⟩
    set d₁ := SP.max' hSP
    set d₂ := SQ.max' hSQ
    have hd₁_mem := Finset.mem_filter.mp (Finset.max'_mem SP hSP)
    have hd₂_mem := Finset.mem_filter.mp (Finset.max'_mem SQ hSQ)
    have hd₁_ne : P.coeff d₁ ≠ 0 := Polynomial.mem_support_iff.mp hd₁_mem.1
    have hd₂_ne : Q.coeff d₂ ≠ 0 := Polynomial.mem_support_iff.mp hd₂_mem.1
    have hcoeff_ne : ((P * Q).coeff (d₁ + d₂)).coeff (α + β) ≠ 0 := by
      rw [Polynomial.coeff_mul, ← coeff.addMonoidHom_apply, map_sum]
      simp only [coeff.addMonoidHom_apply]
      rw [Finset.sum_eq_single (d₁, d₂)]
      · rw [← hd₁_mem.2, ← hd₂_mem.2, coeff_mul_order_add_order]
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hd₁_ne) (leadingCoeff_ne_zero.mpr hd₂_ne)
      · intro ij hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        refine coeff_eq_zero_of_lt_orderTop ?_
        rw [orderTop_mul]
        have hgt : d₁ < ij.1 ∨ d₂ < ij.2 := by
          by_contra hnot
          push Not at hnot
          have h1 : ij.1 = d₁ := by omega
          have h2 : ij.2 = d₂ := by omega
          exact hne (Prod.ext h1 h2)
        rcases hgt with hlt₁ | hlt₂
        · have h1 : (α : WithTop LexComplex) < (P.coeff ij.1).orderTop := by
            by_cases h0 : P.coeff ij.1 = 0
            · simp [h0]
            · rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_lt_coe]
              have hle := nilssonLexOrder_le_order (Polynomial.mem_support_iff.mpr h0)
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hmem : ij.1 ∈ SP :=
                Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h0, heq.symm⟩
              exact not_lt_of_ge (Finset.le_max' SP ij.1 hmem) hlt₁
          have h2 : (β : WithTop LexComplex) ≤ (Q.coeff ij.2).orderTop :=
            nilssonLexOrder_le_orderTop_coeff Q ij.2
          exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top h1 h2
        · have h1 : (α : WithTop LexComplex) ≤ (P.coeff ij.1).orderTop :=
            nilssonLexOrder_le_orderTop_coeff P ij.1
          have h2 : (β : WithTop LexComplex) < (Q.coeff ij.2).orderTop := by
            by_cases h0 : Q.coeff ij.2 = 0
            · simp [h0]
            · rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_lt_coe]
              have hle := nilssonLexOrder_le_order (Polynomial.mem_support_iff.mpr h0)
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hmem : ij.2 ∈ SQ :=
                Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h0, heq.symm⟩
              exact not_lt_of_ge (Finset.le_max' SQ ij.2 hmem) hlt₂
          exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top h1 h2
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
    have hm_ne : (P * Q).coeff (d₁ + d₂) ≠ 0 :=
      fun h0 ↦ hcoeff_ne (by simp [h0])
    have hord_le : ((P * Q).coeff (d₁ + d₂)).order ≤ α + β := by
      have htop := orderTop_le_of_coeff_ne_zero hcoeff_ne
      rwa [← order_eq_orderTop_of_ne_zero hm_ne, WithTop.coe_le_coe] at htop
    exact (nilssonLexOrder_le_order (Polynomial.mem_support_iff.mpr hm_ne)).trans hord_le
  · obtain ⟨m, hm, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hPQ
    have hm_ne : (P * Q).coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    rw [← hord, ← WithTop.coe_le_coe, order_eq_orderTop_of_ne_zero hm_ne, Polynomial.coeff_mul]
    refine le_orderTop_sum _ _ _ fun ij _ ↦ ?_
    rw [orderTop_mul, WithTop.coe_add]
    exact add_le_add (nilssonLexOrder_le_orderTop_coeff P ij.1)
      (nilssonLexOrder_le_orderTop_coeff Q ij.2)

theorem nilssonValReal_mul {P Q : NilssonRing} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    nilssonValReal (P * Q) = nilssonValReal P + nilssonValReal Q := by
  simp [nilssonValReal, nilssonLexOrder_mul hP hQ]

/-- Additivity of `nilssonValReal` on finite products of nonzero Nilsson polynomials. -/
theorem nilssonValReal_prod {ι : Type*} (s : Finset ι) (f : ι → NilssonRing)
    (h : ∀ i ∈ s, f i ≠ 0) :
    nilssonValReal (∏ i ∈ s, f i) = ∑ i ∈ s, nilssonValReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hprod : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [nilssonValReal_mul hfa hprod, ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Ultrametric inequality for `nilssonLexOrder` under addition. -/
theorem nilssonLexOrder_add_ge_min {P Q : NilssonRing} (hPQ : P + Q ≠ 0) :
    min (nilssonLexOrder P) (nilssonLexOrder Q) ≤ nilssonLexOrder (P + Q) := by
  obtain ⟨k, hk, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hPQ
  have hk_ne : (P + Q).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  rw [← hord, ← WithTop.coe_le_coe, order_eq_orderTop_of_ne_zero hk_ne, Polynomial.coeff_add]
  refine le_trans ?_ min_orderTop_le_orderTop_add
  rw [WithTop.coe_min]
  exact min_le_min (nilssonLexOrder_le_orderTop_coeff P k)
    (nilssonLexOrder_le_orderTop_coeff Q k)

/-- Ultrametric inequality for `nilssonValReal` under addition. -/
theorem nilssonValReal_add_ge_min {P Q : NilssonRing} (hPQ : P + Q ≠ 0) :
    min (nilssonValReal P) (nilssonValReal Q) ≤ nilssonValReal (P + Q) := by
  rw [nilssonValReal, nilssonValReal, nilssonValReal, ← lexComplex_fst_mono.map_min]
  exact lexComplex_fst_mono (nilssonLexOrder_add_ge_min hPQ)

/-- Ultrametric lower bound for `nilssonValReal` on finite sums. -/
theorem nilssonValReal_sum_ge {ι : Type*} (s : Finset ι) (f : ι → NilssonRing) (v : ℝ)
    (hne : ∑ i ∈ s, f i ≠ 0) (h : ∀ i ∈ s, f i ≠ 0 → v ≤ nilssonValReal (f i)) :
    v ≤ nilssonValReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hne Finset.sum_empty).elim
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases hfa : f a = 0
    · rw [hfa, zero_add] at hne ⊢
      exact ih hne fun i hi hfi ↦ h i (Finset.mem_insert_of_mem hi) hfi
    · by_cases hs : ∑ i ∈ s, f i = 0
      · rw [hs, add_zero]
        exact h a (Finset.mem_insert_self a s) hfa
      · exact (le_min (h a (Finset.mem_insert_self a s) hfa)
          (ih hs fun i hi hfi ↦ h i (Finset.mem_insert_of_mem hi) hfi)).trans
          (nilssonValReal_add_ge_min hne)

/-- The Euler derivation `eulerDerivNilsson` never decreases `nilssonLexOrder`. -/
theorem nilssonLexOrder_eulerDeriv_ge {P : NilssonRing} (hDP : eulerDerivNilsson P ≠ 0) :
    nilssonLexOrder P ≤ nilssonLexOrder (eulerDerivNilsson P) := by
  obtain ⟨k, hk, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hDP
  have hk_ne : (eulerDerivNilsson P).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  rw [← hord, ← WithTop.coe_le_coe, order_eq_orderTop_of_ne_zero hk_ne, coeff_eulerDerivNilsson]
  refine le_trans ?_ min_orderTop_le_orderTop_add
  refine le_min ?_ ?_
  · have hsub : (eulerDerivHahn (P.coeff k)).support ⊆ (P.coeff k).support :=
      support_eulerDerivHahn_subset _
    have hle : (P.coeff k).orderTop ≤ (eulerDerivHahn (P.coeff k)).orderTop := by
      by_cases h0 : eulerDerivHahn (P.coeff k) = 0
      · simp [h0]
      · obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr h0)
        rw [← hα]
        exact orderTop_le_of_coeff_ne_zero (hsub (coeff_orderTop_ne hα.symm))
    exact (nilssonLexOrder_le_orderTop_coeff P k).trans hle
  · have hle : (P.coeff (k + 1)).orderTop ≤ ((k + 1 : ℂ) • P.coeff (k + 1)).orderTop := by
      rw [← C_mul_eq_smul, orderTop_mul]
      by_cases hc : (C ((k + 1 : ℂ)) : ComplexHahn) = 0
      · simp [hc]
      · rw [← order_eq_orderTop_of_ne_zero hc, order_C, WithTop.coe_zero, zero_add]
    exact (nilssonLexOrder_le_orderTop_coeff P (k + 1)).trans hle

/-- The Euler derivation `eulerDerivNilsson` never decreases `nilssonValReal`. -/
theorem nilssonValReal_eulerDeriv_ge {P : NilssonRing} (hDP : eulerDerivNilsson P ≠ 0) :
    nilssonValReal P ≤ nilssonValReal (eulerDerivNilsson P) :=
  lexComplex_fst_mono (nilssonLexOrder_eulerDeriv_ge hDP)

/-- **Residue-Valuation Identity on `NilssonRing`**: if a nonzero Nilsson polynomial `H` satisfies
`eulerDerivNilsson H = Polynomial.C (ratHahnToComplexHahn r) * H` for `r : HahnSeries ℚ ℂ`, then
`r` has no negative-exponent terms and its constant term `r.coeff 0` equals
`ofLexComplex (nilssonLexOrder H)`. -/
theorem coeff_zero_eq_of_eulerDerivNilsson_eq_mul {H : NilssonRing} (hH : H ≠ 0)
    {r : HahnSeries ℚ ℂ}
    (heq : eulerDerivNilsson H = Polynomial.C (ratHahnToComplexHahn r) * H) :
    (∀ q < 0, r.coeff q = 0) ∧ r.coeff 0 = ofLexComplex (nilssonLexOrder H) := by
  have hnonneg : ∀ q < 0, r.coeff q = 0 := by
    intro q hq
    by_contra hne
    have hr0 : r ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hord_lt : r.order < 0 := by
      have hle : r.order ≤ q := by
        have htop := orderTop_le_of_coeff_ne_zero hne
        rwa [← order_eq_orderTop_of_ne_zero hr0, WithTop.coe_le_coe] at htop
      exact hle.trans_lt hq
    have hrat_ne : ratHahnToComplexHahn r ≠ 0 :=
      fun h0 ↦ hr0 (ratHahnToComplexHahn_injective (by simpa using h0))
    have hC_ne : Polynomial.C (ratHahnToComplexHahn r) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hrat_ne
    have hDH : eulerDerivNilsson H ≠ 0 := by
      rw [heq]; exact mul_ne_zero hC_ne hH
    have hge : nilssonLexOrder H ≤ nilssonLexOrder (eulerDerivNilsson H) :=
      nilssonLexOrder_eulerDeriv_ge hDH
    rw [heq, nilssonLexOrder_mul hC_ne hH, nilssonLexOrder_C hrat_ne,
      order_ratHahnToComplexHahn] at hge
    have hlt_lex : ratToLexComplex r.order < 0 := by
      rw [show (0 : LexComplex) = ratToLexComplex 0 from (map_zero ratToLexComplex).symm]
      exact ((OrderHomClass.mono ratToLexComplex).strictMono_of_injective
        ratToLexComplex_injective) hord_lt
    have hlt : ratToLexComplex r.order + nilssonLexOrder H < nilssonLexOrder H := by
      simpa using add_lt_add_right hlt_lex (nilssonLexOrder H)
    exact not_lt_of_ge hge hlt
  refine ⟨hnonneg, ?_⟩
  set α₀ := nilssonLexOrder H
  set S := H.support.filter (fun k ↦ (H.coeff k).order = α₀)
  have hS : S.Nonempty := by
    obtain ⟨k, hk, hord⟩ := exists_mem_support_order_eq_nilssonLexOrder hH
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hord⟩⟩
  set d := S.max' hS
  have hd_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hd_ne : H.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd_mem.1
  have hcoeff_ne : (H.coeff d).coeff α₀ ≠ 0 := by
    rw [← hd_mem.2]; exact coeff_order_eq_zero.not.mpr hd_ne
  have hd1_zero : (H.coeff (d + 1)).coeff α₀ = 0 := by
    by_cases h0 : H.coeff (d + 1) = 0
    · simp [h0]
    · refine coeff_eq_zero_of_lt_orderTop ?_
      rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_lt_coe]
      have hle := nilssonLexOrder_le_order (Polynomial.mem_support_iff.mpr h0)
      refine lt_of_le_of_ne hle fun heq' ↦ ?_
      have hmem : d + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h0, heq'.symm⟩
      exact Nat.not_succ_le_self d (Finset.le_max' S (d + 1) hmem)
  have hstep := congrArg (fun P : NilssonRing ↦ (P.coeff d).coeff α₀) heq
  rw [coeff_eulerDerivNilsson, coeff_add, coeff_eulerDerivHahn, coeff_smul, hd1_zero,
    smul_zero, add_zero, Polynomial.coeff_C_mul, coeff_mul] at hstep
  have hij_eq : ∀ ij ∈ Finset.antidiagonal (ratHahnToComplexHahn r).isPWO_support
      (H.coeff d).isPWO_support α₀, ij = (0, α₀) := by
    intro ij hij
    rcases Finset.mem_antidiagonal.mp hij with ⟨h1, h2, hsum⟩
    have h1_nonneg : 0 ≤ ij.1 := by
      by_cases hmem : ij.1 ∈ Set.range ratToLexComplex
      · rcases hmem with ⟨q, hq⟩
        rw [← hq] at h1 ⊢
        have hq_ne : r.coeff q ≠ 0 := by
          simpa [coeff_ratHahnToComplexHahn_ratToLexComplex] using h1
        have hq_ge : 0 ≤ q := not_lt.mp fun hlt ↦ hq_ne (hnonneg q hlt)
        simpa using OrderHomClass.mono ratToLexComplex hq_ge
      · exact (h1 (coeff_ratHahnToComplexHahn_of_notMem_range r hmem)).elim
    have h2_ge : α₀ ≤ ij.2 := by
      have htop := orderTop_le_of_coeff_ne_zero h2
      rw [← order_eq_orderTop_of_ne_zero hd_ne, hd_mem.2, WithTop.coe_le_coe] at htop
      exact htop
    have hij1 : ij.1 = 0 := by
      refine le_antisymm ?_ h1_nonneg
      have hle : ij.1 + α₀ ≤ ij.1 + ij.2 := add_le_add le_rfl h2_ge
      rw [hsum] at hle
      simpa using add_le_add hle (le_refl (-α₀))
    have hij2 : ij.2 = α₀ := by simpa [hij1] using hsum
    exact Prod.ext hij1 hij2
  have hrhs : ∑ ij ∈ Finset.antidiagonal (ratHahnToComplexHahn r).isPWO_support
      (H.coeff d).isPWO_support α₀,
      (ratHahnToComplexHahn r).coeff ij.1 * (H.coeff d).coeff ij.2 =
      r.coeff 0 * (H.coeff d).coeff α₀ := by
    by_cases h0mem : (0, α₀) ∈ Finset.antidiagonal (ratHahnToComplexHahn r).isPWO_support
        (H.coeff d).isPWO_support α₀
    · rw [Finset.sum_eq_single (0, α₀)]
      · have hzero : (0 : LexComplex) = ratToLexComplex 0 := (map_zero ratToLexComplex).symm
        rw [hzero, coeff_ratHahnToComplexHahn_ratToLexComplex]
      · intro ij hij hne
        exact (hne (hij_eq ij hij)).elim
      · intro hnot; exact (hnot h0mem).elim
    · have hr0_zero : r.coeff 0 = 0 := by
        by_contra hne0
        apply h0mem
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, hcoeff_ne, zero_add α₀⟩
        rw [mem_support, show (0 : LexComplex) = ratToLexComplex 0 from
          (map_zero ratToLexComplex).symm, coeff_ratHahnToComplexHahn_ratToLexComplex]
        exact hne0
      rw [hr0_zero, zero_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      exact (h0mem (hij_eq ij hij ▸ hij)).elim
  rw [hrhs] at hstep
  exact (mul_right_cancel₀ hcoeff_ne hstep).symm

/-- Real-part consequence of `coeff_zero_eq_of_eulerDerivNilsson_eq_mul`. -/
theorem re_coeff_zero_eq_of_eulerDerivNilsson_eq_mul {H : NilssonRing} (hH : H ≠ 0)
    {r : HahnSeries ℚ ℂ}
    (heq : eulerDerivNilsson H = Polynomial.C (ratHahnToComplexHahn r) * H) :
    (r.coeff 0).re = nilssonValReal H := by
  rw [(coeff_zero_eq_of_eulerDerivNilsson_eq_mul hH heq).2]
  rfl

end PaperLib.HahnSeries
