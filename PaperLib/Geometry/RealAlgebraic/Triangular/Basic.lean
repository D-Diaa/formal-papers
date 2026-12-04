module

public import PaperLib.Geometry.RealAlgebraic.Triangular.Formula
public import PaperLib.RingTheory.MvPolynomial.TriangularChain.Squarefree

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.ModelTheory.Order

/-!
# Free/Algebraic Variables, Border Polynomials, and Pre-Regular Systems

This module develops free and algebraic variable partitioning, UFM squarefree parts, border
polynomials, and pre-regular semi-algebraic systems (`PaperLib.MvPolynomial.PreRegularSAS`) over
`MvPolynomial (Fin n) k` (`X 0 < ⋯ < X (n - 1)`), extending
`PaperLib.Geometry.RealAlgebraic.Triangular.Formula` and
`PaperLib.RingTheory.MvPolynomial.TriangularChain.Squarefree`.

## Main declarations

- `PaperLib.MvPolynomial.algVars`, `PaperLib.MvPolynomial.freeVars`,
  `PaperLib.MvPolynomial.freeEmb`, `PaperLib.MvPolynomial.algEmb`,
  `PaperLib.MvPolynomial.splitCoordsEquiv`, `PaperLib.MvPolynomial.splitCoordsEquiv_cases`,
  `PaperLib.MvPolynomial.projFree`, `PaperLib.MvPolynomial.projAlg`,
  `PaperLib.MvPolynomial.combineVars`, `PaperLib.MvPolynomial.extendFree`,
  `PaperLib.MvPolynomial.specializeFreeHom`: free/algebraic coordinate partitioning and
  free-variable specialization algebra homomorphisms.
- `PaperLib.MvPolynomial.squarefreePart`, `PaperLib.MvPolynomial.borderProd`,
  `PaperLib.MvPolynomial.borderPoly`: squarefree part over any `UniqueFactorizationMonoid` and
  border polynomials of squarefree regular systems.
- `PaperLib.MvPolynomial.PreRegularSAS`, `PaperLib.MvPolynomial.PreRegularSAS.zeroSet`,
  `PaperLib.MvPolynomial.PreRegularSAS.isSemialgebraic_zeroSet`,
  `PaperLib.MvPolynomial.PreRegularSAS.exists_firstOrder_formula_projFree`: pre-regular
  semi-algebraic systems and first-order projection formulas over `ℚ`.
-/

public section

noncomputable section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

namespace PaperLib.MvPolynomial

/-! ### 1. Free and Algebraic Variable Partitioning -/

section FreeAlgVars

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- Algebraic variable indices of `T`: those `v : Fin n` with `mainVar t = some v` for some
`t ∈ T`. -/
def algVars (T : Finset (MvPolynomial (Fin n) R)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ∃ t ∈ T, mainVar t = some v

/-- Definitional equation for `PaperLib.MvPolynomial.algVars`. -/
theorem algVars_def (T : Finset (MvPolynomial (Fin n) R)) :
    algVars T = Finset.univ.filter fun v ↦ ∃ t ∈ T, mainVar t = some v := by rfl

@[grind =]
theorem mem_algVars_iff {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n} :
    v ∈ algVars T ↔ ∃ t ∈ T, mainVar t = some v := by simp [algVars_def]

/-- Free variable indices of `T`, defined as `Finset.univ \ algVars T`. -/
def freeVars (T : Finset (MvPolynomial (Fin n) R)) : Finset (Fin n) := Finset.univ \ algVars T

/-- Definitional equation for `MvPolynomial.freeVars`. -/
theorem freeVars_def (T : Finset (MvPolynomial (Fin n) R)) :
    freeVars T = Finset.univ \ algVars T := by rfl

@[simp, grind =]
theorem mem_freeVars_iff {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n} :
    v ∈ freeVars T ↔ v ∉ algVars T := by simp [freeVars_def]

/-- `freeVars T` and `algVars T` are disjoint. -/
theorem disjoint_freeVars_algVars (T : Finset (MvPolynomial (Fin n) R)) :
    Disjoint (freeVars T) (algVars T) := Finset.sdiff_disjoint

/-- Increasing order embedding of `Fin (freeVars T).card` onto `freeVars T`. -/
def freeEmb (T : Finset (MvPolynomial (Fin n) R)) : Fin (freeVars T).card ↪o Fin n :=
  (freeVars T).orderEmbOfFin rfl

/-- Definitional equation for `MvPolynomial.freeEmb`. -/
theorem freeEmb_def (T : Finset (MvPolynomial (Fin n) R)) :
    freeEmb T = (freeVars T).orderEmbOfFin rfl := by rfl

/-- Increasing order embedding of `Fin (algVars T).card` onto `algVars T`. -/
def algEmb (T : Finset (MvPolynomial (Fin n) R)) : Fin (algVars T).card ↪o Fin n :=
  (algVars T).orderEmbOfFin rfl

/-- Definitional equation for `MvPolynomial.algEmb`. -/
theorem algEmb_def (T : Finset (MvPolynomial (Fin n) R)) :
    algEmb T = (algVars T).orderEmbOfFin rfl := by rfl

/-- Every index `i` maps via `freeEmb T` into `freeVars T`. -/
theorem freeEmb_mem_freeVars (T : Finset (MvPolynomial (Fin n) R)) (i : Fin (freeVars T).card) :
    freeEmb T i ∈ freeVars T := (freeVars T).orderEmbOfFin_mem rfl i

/-- Every index `j` maps via `algEmb T` into `algVars T`. -/
theorem algEmb_mem_algVars (T : Finset (MvPolynomial (Fin n) R)) (j : Fin (algVars T).card) :
    algEmb T j ∈ algVars T := (algVars T).orderEmbOfFin_mem rfl j

/-- Every variable in `freeVars T` lies in the range of `freeEmb T`. -/
theorem exists_freeEmb_eq_of_mem_freeVars {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n}
    (hv : v ∈ freeVars T) : ∃ i : Fin (freeVars T).card, freeEmb T i = v :=
  ⟨((freeVars T).orderIsoOfFin rfl).symm ⟨v, hv⟩, by
    rw [freeEmb_def, ← Finset.coe_orderIsoOfFin_apply,
      ((freeVars T).orderIsoOfFin rfl).apply_symm_apply]⟩

/-- Every variable in `algVars T` lies in the range of `algEmb T`. -/
theorem exists_algEmb_eq_of_mem_algVars {T : Finset (MvPolynomial (Fin n) R)} {v : Fin n}
    (hv : v ∈ algVars T) : ∃ j : Fin (algVars T).card, algEmb T j = v :=
  ⟨((algVars T).orderIsoOfFin rfl).symm ⟨v, hv⟩, by
    rw [algEmb_def, ← Finset.coe_orderIsoOfFin_apply,
      ((algVars T).orderIsoOfFin rfl).apply_symm_apply]⟩

/-- Coordinate partition `Fin n ≃ Fin (freeVars T).card ⊕ Fin (algVars T).card`. -/
def splitCoordsEquiv (T : Finset (MvPolynomial (Fin n) R)) :
    Fin n ≃ Fin (freeVars T).card ⊕ Fin (algVars T).card :=
  (Equiv.sumCompl (· ∈ freeVars T)).symm.trans
    (Equiv.sumCongr ((freeVars T).orderIsoOfFin rfl).symm.toEquiv
      ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans
        ((algVars T).orderIsoOfFin rfl).symm.toEquiv))

@[simp, grind =]
theorem splitCoordsEquiv_symm_inl (T : Finset (MvPolynomial (Fin n) R))
    (i : Fin (freeVars T).card) : (splitCoordsEquiv T).symm (Sum.inl i) = freeEmb T i := by
  simp [splitCoordsEquiv, freeEmb_def, Finset.coe_orderIsoOfFin_apply]

@[simp, grind =]
theorem splitCoordsEquiv_symm_inr (T : Finset (MvPolynomial (Fin n) R))
    (j : Fin (algVars T).card) : (splitCoordsEquiv T).symm (Sum.inr j) = algEmb T j := by
  simp [splitCoordsEquiv, algEmb_def, Finset.coe_orderIsoOfFin_apply]

@[simp, grind =]
theorem splitCoordsEquiv_freeEmb (T : Finset (MvPolynomial (Fin n) R))
    (i : Fin (freeVars T).card) : splitCoordsEquiv T (freeEmb T i) = Sum.inl i := by
  rw [← splitCoordsEquiv_symm_inl, (splitCoordsEquiv T).apply_symm_apply]

@[simp, grind =]
theorem splitCoordsEquiv_algEmb (T : Finset (MvPolynomial (Fin n) R))
    (j : Fin (algVars T).card) : splitCoordsEquiv T (algEmb T j) = Sum.inr j := by
  rw [← splitCoordsEquiv_symm_inr, (splitCoordsEquiv T).apply_symm_apply]

/-- Case split on `splitCoordsEquiv T v`, identifying `v` as either `freeEmb T i` or
`algEmb T j`. -/
theorem splitCoordsEquiv_cases (T : Finset (MvPolynomial (Fin n) R)) (v : Fin n) :
    (∃ i, splitCoordsEquiv T v = Sum.inl i ∧ v = freeEmb T i) ∨
      (∃ j, splitCoordsEquiv T v = Sum.inr j ∧ v = algEmb T j) := by
  rcases h : splitCoordsEquiv T v with i | j
  · exact Or.inl ⟨i, rfl, by
      rw [← splitCoordsEquiv_symm_inl, ← h, (splitCoordsEquiv T).symm_apply_apply]⟩
  · exact Or.inr ⟨j, rfl, by
      rw [← splitCoordsEquiv_symm_inr, ← h, (splitCoordsEquiv T).symm_apply_apply]⟩

/-- Projection of `x : Fin n → S` onto the free-variable coordinates of `T`. -/
def projFree (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S) :
    Fin (freeVars T).card → S := fun i ↦ x (freeEmb T i)

/-- Definitional equation for `MvPolynomial.projFree`. -/
theorem projFree_def (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S) :
    projFree T x = fun i ↦ x (freeEmb T i) := by rfl

@[simp, grind =]
theorem projFree_apply (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S)
    (i : Fin (freeVars T).card) : projFree T x i = x (freeEmb T i) := by rfl

/-- Projection of `x : Fin n → S` onto the algebraic-variable coordinates of `T`. -/
def projAlg (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S) :
    Fin (algVars T).card → S := fun j ↦ x (algEmb T j)

/-- Definitional equation for `MvPolynomial.projAlg`. -/
theorem projAlg_def (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S) :
    projAlg T x = fun j ↦ x (algEmb T j) := by rfl

@[simp, grind =]
theorem projAlg_apply (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} (x : Fin n → S)
    (j : Fin (algVars T).card) : projAlg T x j = x (algEmb T j) := by rfl

/-- Reassemble a point in `Fin n → S` from free coordinates `u` and algebraic coordinates `y`. -/
def combineVars (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S) : Fin n → S :=
  fun v ↦ Sum.elim u y (splitCoordsEquiv T v)

/-- Definitional equation for `MvPolynomial.combineVars`. -/
theorem combineVars_def (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S) :
    combineVars T u y = fun v ↦ Sum.elim u y (splitCoordsEquiv T v) := by rfl

@[simp, grind =]
theorem combineVars_freeEmb (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S)
    (i : Fin (freeVars T).card) : combineVars T u y (freeEmb T i) = u i := by simp [combineVars_def]

@[simp, grind =]
theorem combineVars_algEmb (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S)
    (j : Fin (algVars T).card) : combineVars T u y (algEmb T j) = y j := by simp [combineVars_def]

@[simp, grind =]
theorem projFree_combineVars (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S) :
    projFree T (combineVars T u y) = u := by ext i; simp

@[simp, grind =]
theorem projAlg_combineVars (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S) :
    projAlg T (combineVars T u y) = y := by ext j; simp

@[simp, grind =]
theorem combineVars_projFree_projAlg (T : Finset (MvPolynomial (Fin n) R)) {S : Type*}
    (x : Fin n → S) : combineVars T (projFree T x) (projAlg T x) = x := by
  ext v
  rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> simp

/-- Extend free-variable coordinates `u` by `0` on algebraic coordinates. -/
def extendFree (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} [Zero S]
    (u : Fin (freeVars T).card → S) : Fin n → S := combineVars T u 0

/-- Definitional equation for `MvPolynomial.extendFree`. -/
theorem extendFree_def (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} [Zero S]
    (u : Fin (freeVars T).card → S) : extendFree T u = combineVars T u 0 := by rfl

@[simp, grind =]
theorem projFree_extendFree (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} [Zero S]
    (u : Fin (freeVars T).card → S) : projFree T (extendFree T u) = u := by simp [extendFree_def]

@[simp, grind =]
theorem projAlg_extendFree (T : Finset (MvPolynomial (Fin n) R)) {S : Type*} [Zero S]
    (u : Fin (freeVars T).card → S) : projAlg T (extendFree T u) = 0 := by simp [extendFree_def]

/-- Evaluating a polynomial supported on `freeVars T` at `combineVars T u y` equals evaluating it
at `extendFree T u`. -/
theorem aeval_combineVars_eq_extendFree_of_vars_subset_freeVars {S : Type*} [CommRing S]
    [Algebra R S] {T : Finset (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R}
    (hp : p.vars ⊆ freeVars T) (u : Fin (freeVars T).card → S) (y : Fin (algVars T).card → S) :
    aeval (combineVars T u y) p = aeval (extendFree T u) p := by
  refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
  obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars (hp hv); simp [extendFree_def]

end FreeAlgVars

section SpecializeFree

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}

/-- The `k`-algebra homomorphism `MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) K`
substituting `C (u i)` on free variables and keeping `X w` on algebraic variables. -/
def specializeFreeHom (T : Finset (MvPolynomial (Fin n) k)) (u : Fin (freeVars T).card → K) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun v ↦
    match splitCoordsEquiv T v with | Sum.inl i => C (u i) | Sum.inr _ => X v

/-- Definitional equation for `MvPolynomial.specializeFreeHom`. -/
theorem specializeFreeHom_def (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) :
    specializeFreeHom T u =
      MvPolynomial.aeval fun v ↦
        match splitCoordsEquiv T v with | Sum.inl i => C (u i) | Sum.inr _ => X v := by rfl

/-- Evaluating `specializeFreeHom T u` at a constant polynomial `C c`. -/
@[grind =]
theorem specializeFreeHom_C (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (c : k) :
    specializeFreeHom T u (C c) = C (algebraMap k K c) := by
  rw [specializeFreeHom_def, aeval_C,
    IsScalarTower.algebraMap_apply k K (MvPolynomial (Fin n) K), algebraMap_eq]

@[simp, grind =]
theorem specializeFreeHom_X_freeEmb (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (i : Fin (freeVars T).card) :
    specializeFreeHom T u (X (freeEmb T i)) = C (u i) := by simp [specializeFreeHom_def]

@[simp, grind =]
theorem specializeFreeHom_X_algEmb (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (j : Fin (algVars T).card) :
    specializeFreeHom T u (X (algEmb T j)) = X (algEmb T j) := by simp [specializeFreeHom_def]

@[simp]
theorem specializeFreeHom_X_of_mem_algVars {T : Finset (MvPolynomial (Fin n) k)}
    (u : Fin (freeVars T).card → K) {v : Fin n} (hv : v ∈ algVars T) :
    specializeFreeHom T u (X v) = X v := by
  obtain ⟨j, rfl⟩ := exists_algEmb_eq_of_mem_algVars hv; exact specializeFreeHom_X_algEmb T u j

/-- Evaluating `specializeFreeHom T u p` at `x` equals `aeval (combineVars T u (projAlg T x)) p`.
-/
theorem eval_specializeFreeHom_eq_aeval_combineVars (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (x : Fin n → K) (p : MvPolynomial (Fin n) k) :
    eval x (specializeFreeHom T u p) = aeval (combineVars T u (projAlg T x)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> simp

@[simp, grind =]
theorem eval_combineVars_specializeFreeHom (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (y : Fin (algVars T).card → K) (p : MvPolynomial (Fin n) k) :
    eval (combineVars T u y) (specializeFreeHom T u p) = aeval (combineVars T u y) p := by
  rw [eval_specializeFreeHom_eq_aeval_combineVars, projAlg_combineVars]

/-- Variables of `specializeFreeHom T u p` lie in `p.vars ∩ algVars T`. -/
theorem vars_specializeFreeHom_subset (T : Finset (MvPolynomial (Fin n) k))
    (u : Fin (freeVars T).card → K) (p : MvPolynomial (Fin n) k) :
    (specializeFreeHom T u p).vars ⊆ p.vars ∩ algVars T := by
  classical
  obtain ⟨q, hp⟩ := exists_rename_coe_vars_eq p
  have hsub : ∀ q' : MvPolynomial p.vars k,
      (specializeFreeHom T u (rename Subtype.val q')).vars ⊆ p.vars ∩ algVars T := by
    intro q'; induction q' using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb =>
      rw [map_add, map_add]
      exact (vars_add_subset _ _).trans (Finset.union_subset ha hb)
    | mul_X a i ha =>
      rw [map_mul, rename_X, map_mul]
      refine (vars_mul _ _).trans (Finset.union_subset ha ?_)
      rcases splitCoordsEquiv_cases T i.1 with ⟨i', _, hi⟩ | ⟨j', _, hi⟩
      · simp [hi]
      · rw [hi, specializeFreeHom_X_algEmb]
        rcases subsingleton_or_nontrivial K with _ | _
        · rw [Subsingleton.elim (X (algEmb T j') : MvPolynomial (Fin n) K) 0]; simp
        · intro v hv; obtain rfl : v = algEmb T j' := Finset.mem_singleton.mp (vars_X.subset hv)
          exact Finset.mem_inter.mpr ⟨hi ▸ i.2, algEmb_mem_algVars T j'⟩
  simpa [hp] using hsub q

/-- No free variable of `T` appears in `specializeFreeHom T u p`. -/
theorem notMem_vars_specializeFreeHom_of_mem_freeVars {T : Finset (MvPolynomial (Fin n) k)}
    (u : Fin (freeVars T).card → K) (p : MvPolynomial (Fin n) k) {v : Fin n}
    (hv : v ∈ freeVars T) : v ∉ (specializeFreeHom T u p).vars := fun hmem ↦
  (Finset.disjoint_left.mp (disjoint_freeVars_algVars T) hv)
    (Finset.mem_inter.mp (vars_specializeFreeHom_subset T u p hmem)).2

/-- If `p` only uses variables in `freeVars T`, then `specializeFreeHom T u p` collapses to
`C (aeval (extendFree T u) p)`. -/
theorem specializeFreeHom_eq_C_of_vars_subset_freeVars {T : Finset (MvPolynomial (Fin n) k)}
    (u : Fin (freeVars T).card → K) {p : MvPolynomial (Fin n) k} (hp : p.vars ⊆ freeVars T) :
    specializeFreeHom T u p = C (aeval (extendFree T u) p) := by
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  have heq : ∀ q' : MvPolynomial p.vars k,
      specializeFreeHom T u (rename Subtype.val q') =
        C (aeval (extendFree T u) (rename Subtype.val q')) := fun q' ↦ by
    induction q' using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, rename_X, ha]
      obtain ⟨j, hj⟩ := exists_freeEmb_eq_of_mem_freeVars (hp i.2)
      simp [← hj, extendFree_def]
  simpa [hq] using heq q

end SpecializeFree

/-! ### 2. Squarefree Part, Divisor Variables, and Border Polynomials -/

section SquarefreePart

private lemma prime_dvd_multiset_prod {R : Type*} [CommMonoidWithZero R] {p : R} (hp : Prime p)
    {s : Multiset R} (h : p ∣ s.prod) : ∃ r ∈ s, p ∣ r := by
  induction s using Multiset.induction with
  | empty => rw [Multiset.prod_zero] at h; exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Multiset.mem_cons_self a s, hpa⟩
    · obtain ⟨r, hrs, hpr⟩ := ih hps; exact ⟨r, Multiset.mem_cons_of_mem hrs, hpr⟩

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- Squarefree part of `a` in a `UniqueFactorizationMonoid`. -/
def squarefreePart (a : R) : R :=
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : DecidableEq R := Classical.decEq R
  if a = 0 then 0 else (UniqueFactorizationMonoid.normalizedFactors a).dedup.prod

/-- Definitional equation for `MvPolynomial.squarefreePart`. -/
theorem squarefreePart_def (a : R) :
    squarefreePart a =
      let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
      let _ : DecidableEq R := Classical.decEq R
      if a = 0 then 0 else (UniqueFactorizationMonoid.normalizedFactors a).dedup.prod := by rfl

@[simp, grind =]
theorem squarefreePart_zero : squarefreePart (0 : R) = 0 := by simp [squarefreePart_def]

/-- The squarefree part of any nonzero element is nonzero. -/
theorem squarefreePart_ne_zero {a : R} (ha : a ≠ 0) : squarefreePart a ≠ 0 := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : DecidableEq R := Classical.decEq R
  let _ := nontrivial_of_ne a 0 ha
  rw [squarefreePart_def, ite_eq_right ha]
  exact Multiset.prod_ne_zero fun h0 ↦
    UniqueFactorizationMonoid.zero_notMem_normalizedFactors a (Multiset.mem_dedup.mp h0)

private lemma squarefree_multiset_prod_of_primes {s : Multiset R} (hnodup : s.Nodup)
    (hprime : ∀ p ∈ s, Prime p) (heq : ∀ p ∈ s, ∀ q ∈ s, p ∣ q → p = q) : Squarefree s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons q s ih =>
    rw [Multiset.nodup_cons] at hnodup
    have hq_prime : Prime q := hprime q (Multiset.mem_cons_self q s)
    let _ := nontrivial_of_ne q 0 hq_prime.ne_zero
    have ih_sq := ih hnodup.2 (fun p hp ↦ hprime p (Multiset.mem_cons_of_mem hp))
      (fun p hp r hr ↦ heq p (Multiset.mem_cons_of_mem hp) r (Multiset.mem_cons_of_mem hr))
    have hnot_s : ∀ p, Prime p → Associated p q → ¬ (p ∣ s.prod) := fun p hp hpq hps ↦ by
      obtain ⟨r, hrs, hpr⟩ := prime_dvd_multiset_prod hp hps
      exact hnodup.1 ((heq q (Multiset.mem_cons_self q s) r (Multiset.mem_cons_of_mem hrs)
        (hpq.dvd'.trans hpr)) ▸ hrs)
    have hnot_dvd : ∀ p, Prime p → ¬ (p * p ∣ (q ::ₘ s).prod) := fun p hp hdvd ↦ by
      rw [Multiset.prod_cons] at hdvd
      rcases hp.dvd_or_dvd ((dvd_mul_left p p).trans hdvd) with hpq | ⟨c, hc⟩
      · obtain ⟨u, hu⟩ := hp.irreducible.associated_of_dvd hq_prime.irreducible hpq
        have hdiv := (mul_dvd_mul_iff_left hp.ne_zero).mp
          (by simpa only [← hu, mul_assoc] using hdvd)
        exact hnot_s p hp (hp.irreducible.associated_of_dvd hq_prime.irreducible hpq)
          ((u.isUnit.dvd_mul_left).mp hdiv)
      · rw [hc, mul_left_comm q p c] at hdvd
        rcases hp.dvd_or_dvd ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd) with hpq | ⟨d, rfl⟩
        · exact hnot_s p hp (hp.irreducible.associated_of_dvd hq_prime.irreducible hpq) ⟨c, hc⟩
        · exact hp.not_isUnit (ih_sq p ⟨d, by rw [hc, mul_assoc]⟩)
    intro x hx; by_contra hnu
    have hprod_ne : (q ::ₘ s).prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hprime 0 h0).ne_zero rfl
    obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hnu
      (ne_zero_of_dvd_ne_zero (ne_zero_of_dvd_ne_zero hprod_ne hx) (dvd_mul_left x x))
    exact hnot_dvd p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr)
      ((mul_dvd_mul hpx hpx).trans hx)

/-- `squarefreePart a` is squarefree for every `a ≠ 0`. -/
theorem squarefree_squarefreePart {a : R} (ha : a ≠ 0) : Squarefree (squarefreePart a) := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : DecidableEq R := Classical.decEq R
  rw [squarefreePart_def, ite_eq_right ha]
  exact squarefree_multiset_prod_of_primes (Multiset.nodup_dedup _)
    (fun p hp ↦ UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_dedup.mp hp))
    (fun p hp q hq hdvd ↦ UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd a p
      (Multiset.mem_dedup.mp hp) q (Multiset.mem_dedup.mp hq) hdvd)

/-- `squarefreePart a` divides `a`. -/
theorem squarefreePart_dvd (a : R) : squarefreePart a ∣ a := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : DecidableEq R := Classical.decEq R
  by_cases ha : a = 0
  · simp [ha]
  · rw [squarefreePart_def, ite_eq_right ha]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
      (UniqueFactorizationMonoid.prod_normalizedFactors ha).dvd

/-- Every element `a` divides some positive power of `squarefreePart a`. -/
theorem exists_dvd_squarefreePart_pow (a : R) : ∃ e : ℕ, 1 ≤ e ∧ a ∣ squarefreePart a ^ e := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : DecidableEq R := Classical.decEq R
  by_cases ha : a = 0
  · exact ⟨1, le_rfl, by simp [ha]⟩
  · let nf := UniqueFactorizationMonoid.normalizedFactors a
    refine ⟨nf.card + 1, Nat.succ_pos _, ?_⟩
    rw [squarefreePart_def, ite_eq_right ha, ← Multiset.prod_nsmul]
    refine (UniqueFactorizationMonoid.prod_normalizedFactors ha).symm.dvd.trans
      (Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun p ↦ ?_))
    rw [Multiset.count_nsmul]
    by_cases hp : p ∈ nf
    · exact (Multiset.count_le_card p nf |>.trans (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr (Multiset.mem_dedup.mpr hp)))
    · rw [Multiset.count_eq_zero_of_notMem hp]; exact Nat.zero_le _

end SquarefreePart

section BorderPoly

variable {k : Type*} [Field k] {n : ℕ}

/-- Border product `(∏ t ∈ T, iteratedResultant (mainDeriv t) T) * ∏ h ∈ H, iteratedResultant h T`.
-/
def borderProd (T H : Finset (MvPolynomial (Fin n) k)) : MvPolynomial (Fin n) k :=
  (∏ t ∈ T, iteratedResultant (mainDeriv t) T) * ∏ h ∈ H, iteratedResultant h T

/-- Definitional equation for `MvPolynomial.borderProd`. -/
theorem borderProd_def (T H : Finset (MvPolynomial (Fin n) k)) :
    borderProd T H =
      (∏ t ∈ T, iteratedResultant (mainDeriv t) T) * ∏ h ∈ H, iteratedResultant h T := by rfl

/-- The border polynomial `squarefreePart (borderProd T H)`. -/
def borderPoly (T H : Finset (MvPolynomial (Fin n) k)) : MvPolynomial (Fin n) k :=
  squarefreePart (borderProd T H)

/-- Definitional equation for `MvPolynomial.borderPoly`. -/
theorem borderPoly_def (T H : Finset (MvPolynomial (Fin n) k)) :
    borderPoly T H = squarefreePart (borderProd T H) := by rfl

/-- For any squarefree regular system `(T, H)` over a field `k`, `borderProd T H` is nonzero. -/
theorem IsSquarefreeRegularSystem.borderProd_ne_zero {T H : Finset (MvPolynomial (Fin n) k)}
    (h : IsSquarefreeRegularSystem T H) : borderProd T H ≠ 0 := by
  rw [borderProd_def]
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun t ht ↦
      h.isSquarefreeChain.iteratedResultant_mainDeriv_ne_zero ht)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ h.isRegularSystem.iteratedResultant_ne_zero hp)

/-- For any squarefree regular system `(T, H)` over a field `k`, `borderPoly T H` is nonzero. -/
theorem IsSquarefreeRegularSystem.borderPoly_ne_zero {T H : Finset (MvPolynomial (Fin n) k)}
    (h : IsSquarefreeRegularSystem T H) : borderPoly T H ≠ 0 :=
  squarefreePart_ne_zero (IsSquarefreeRegularSystem.borderProd_ne_zero h)

/-- For any squarefree regular system `(T, H)` over a field `k`, `borderPoly T H` is squarefree. -/
theorem IsSquarefreeRegularSystem.squarefree_borderPoly {T H : Finset (MvPolynomial (Fin n) k)}
    (h : IsSquarefreeRegularSystem T H) : Squarefree (borderPoly T H) :=
  squarefree_squarefreePart (IsSquarefreeRegularSystem.borderProd_ne_zero h)

/-- Every variable appearing in `borderProd T H` lies in `freeVars T`. -/
theorem vars_borderProd_subset_freeVars (T H : Finset (MvPolynomial (Fin n) k)) :
    (borderProd T H).vars ⊆ freeVars T := by
  classical
  have hres : ∀ p : MvPolynomial (Fin n) k, (iteratedResultant p T).vars ⊆ freeVars T :=
    fun p v hv ↦ mem_freeVars_iff.mpr fun hmem ↦ by
      obtain ⟨t, ht, htv⟩ := mem_algVars_iff.mp hmem
      exact notMem_vars_iteratedResultant_of_mainVar_eq_some p ht htv hv
  rw [borderProd_def]
  exact (vars_mul _ _).trans (Finset.union_subset
    ((vars_prod _).trans (Finset.biUnion_subset.mpr fun t _ ↦ hres (mainDeriv t)))
    ((vars_prod _).trans (Finset.biUnion_subset.mpr fun p _ ↦ hres p)))

/-- For any squarefree regular system `(T, H)` over a field `k`, every variable in `borderPoly T H`
is a free variable of `T`. -/
theorem IsSquarefreeRegularSystem.vars_borderPoly_subset_freeVars
    {T H : Finset (MvPolynomial (Fin n) k)} (h : IsSquarefreeRegularSystem T H) :
    (borderPoly T H).vars ⊆ freeVars T := by
  refine Finset.Subset.trans ?_ (vars_borderProd_subset_freeVars T H)
  obtain ⟨c, hc⟩ := squarefreePart_dvd (borderProd T H)
  rw [← borderPoly_def] at hc
  have hne := IsSquarefreeRegularSystem.borderProd_ne_zero h
  have ha : borderPoly T H ≠ 0 := left_ne_zero_of_mul (hc ▸ hne)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hne)
  intro v hv
  have hA : splitVarEquiv k v (borderPoly T H) ≠ 0 :=
    fun h0 ↦ ha ((splitVarEquiv k v).injective (by simpa using h0))
  have hC : splitVarEquiv k v c ≠ 0 :=
    fun h0 ↦ hc0 ((splitVarEquiv k v).injective (by simpa using h0))
  have hdeg : degVar v (borderProd T H) = degVar v (borderPoly T H) + degVar v c := by
    rw [hc, degVar_def, degVar_def, degVar_def, map_mul, Polynomial.natDegree_mul hA hC]
  have hva : degVar v (borderPoly T H) ≠ 0 :=
    mt degVar_eq_zero_iff_notMem_vars.mp (not_not.mpr hv)
  exact not_not.mp (mt degVar_eq_zero_iff_notMem_vars.mpr (by omega))

/-- Over any integral domain `k`-algebra `S`, `borderPoly T H` vanishes at `x` iff `borderProd T H`
vanishes at `x`. -/
theorem aeval_borderPoly_ne_zero_iff_borderProd {S : Type*} [CommRing S] [IsDomain S]
    [Algebra k S] (T H : Finset (MvPolynomial (Fin n) k)) (x : Fin n → S) :
    aeval x (borderPoly T H) ≠ 0 ↔ aeval x (borderProd T H) ≠ 0 := by
  refine ⟨fun hbp hprod ↦ ?_, fun hprod hbp ↦ ?_⟩
  · obtain ⟨e, _, q, hq⟩ := exists_dvd_squarefreePart_pow (borderProd T H)
    rw [← borderPoly_def] at hq
    exact hbp (eq_zero_of_pow_eq_zero (by rw [← map_pow, hq, map_mul, hprod, zero_mul]))
  · obtain ⟨q, hq⟩ := squarefreePart_dvd (borderProd T H)
    rw [← borderPoly_def] at hq; exact hprod (by rw [hq, map_mul, hbp, zero_mul])

/-- Nonvanishing of `borderPoly T H` at `extendFree T u` implies nonvanishing of
`iteratedResultant (mainDeriv t) T` at `extendFree T u` for every `t ∈ T`. -/
theorem aeval_extendFree_iteratedResultant_mainDeriv_ne_zero {S : Type*} [CommRing S]
    [IsDomain S] [Algebra k S] {T H : Finset (MvPolynomial (Fin n) k)}
    (u : Fin (freeVars T).card → S) (hbp : aeval (extendFree T u) (borderPoly T H) ≠ 0)
    {t : MvPolynomial (Fin n) k} (ht : t ∈ T) :
    aeval (extendFree T u) (iteratedResultant (mainDeriv t) T) ≠ 0 := by
  have hprod := (aeval_borderPoly_ne_zero_iff_borderProd T H (extendFree T u)).mp hbp
  rw [borderProd_def, map_mul, map_prod, map_prod] at hprod
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod) t ht

/-- Nonvanishing of `borderPoly T H` at `extendFree T u` implies nonvanishing of
`iteratedResultant h T` at `extendFree T u` for every `h ∈ H`. -/
theorem aeval_extendFree_iteratedResultant_ne_zero {S : Type*} [CommRing S] [IsDomain S]
    [Algebra k S] {T H : Finset (MvPolynomial (Fin n) k)} (u : Fin (freeVars T).card → S)
    (hbp : aeval (extendFree T u) (borderPoly T H) ≠ 0) {h : MvPolynomial (Fin n) k}
    (hh : h ∈ H) : aeval (extendFree T u) (iteratedResultant h T) ≠ 0 := by
  have hprod := (aeval_borderPoly_ne_zero_iff_borderProd T H (extendFree T u)).mp hbp
  rw [borderProd_def, map_mul, map_prod, map_prod] at hprod
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) h hh

end BorderPoly

/-! ### 3. Pre-Regular Semi-Algebraic Systems (`PreRegularSAS`) -/

/-- A pre-regular semi-algebraic system `[B_≠, T, P_>]` in `n` variables over a field `k`. -/
@[ext]
structure PreRegularSAS (n : ℕ) (k : Type*) [Field k] : Type _ where
  /-- Triangular regular chain of polynomial equations `t = 0`. -/
  chain : Finset (MvPolynomial (Fin n) k)
  /-- Finite set of strict positivity polynomial constraints `p > 0`. -/
  ineqs : Finset (MvPolynomial (Fin n) k)
  /-- Finite set of free-variable guard inequations `b ≠ 0`. -/
  guards : Finset (MvPolynomial (Fin n) k)
  /-- Witness that `(chain, ineqs)` is a squarefree regular system. -/
  isSquarefreeRegularSystem : IsSquarefreeRegularSystem chain ineqs
  /-- Every guard polynomial depends only on the free variables of `chain`. -/
  guards_vars_subset : ∀ b ∈ guards, b.vars ⊆ freeVars chain
  /-- The border polynomial of `(chain, ineqs)` divides the product of the guards. -/
  borderPoly_dvd_prod : borderPoly chain ineqs ∣ ∏ b ∈ guards, b

namespace PreRegularSAS

section Realization

variable {n : ℕ} {k : Type*} [Field k] [Algebra k ℝ]

/-- The real zero set `Z_ℝ(B_≠, T, P_>)` of a pre-regular semi-algebraic system `S`. -/
def zeroSet (S : PreRegularSAS n k) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ b ∈ S.guards, aeval x b ≠ 0) ∧ (∀ t ∈ S.chain, aeval x t = 0) ∧
    (∀ p ∈ S.ineqs, 0 < aeval x p)}

/-- Definitional equation for `PreRegularSAS.zeroSet`. -/
theorem zeroSet_def (S : PreRegularSAS n k) :
    S.zeroSet = {x : Fin n → ℝ | (∀ b ∈ S.guards, aeval x b ≠ 0) ∧
      (∀ t ∈ S.chain, aeval x t = 0) ∧ (∀ p ∈ S.ineqs, 0 < aeval x p)} := by rfl

@[grind =]
theorem mem_zeroSet_iff (S : PreRegularSAS n k) (x : Fin n → ℝ) :
    x ∈ S.zeroSet ↔ (∀ b ∈ S.guards, aeval x b ≠ 0) ∧ (∀ t ∈ S.chain, aeval x t = 0) ∧
      (∀ p ∈ S.ineqs, 0 < aeval x p) := Iff.rfl

/-- Every pre-regular semi-algebraic system defines a `TauCeti.IsSemialgebraic` subset of
`Fin n → ℝ`. -/
theorem isSemialgebraic_zeroSet (S : PreRegularSAS n k) : TauCeti.IsSemialgebraic S.zeroSet := by
  let P : SemialgebraicPresentation n k :=
    { eqs := S.chain, nonneg := ∅, pos := S.ineqs, neq := S.guards }
  have hEq : S.zeroSet = P.zeroSet ℝ := by
    ext x; simp only [mem_zeroSet_iff, SemialgebraicPresentation.mem_zeroSet_iff, P,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    tauto
  rw [hEq]; exact P.isSemialgebraic_zeroSet

end Realization

section FirstOrderProjection

private lemma exists_denom_intPoly_eq_C_mul {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ∃ (D : ℕ) (pℤ : MvPolynomial (Fin n) ℤ), 0 < D ∧
      pℤ.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  classical
  let D : ℕ := p.support.prod fun d ↦ (p.coeff d).den
  have hD : 0 < D := Finset.prod_pos fun d _ ↦ Rat.pos (p.coeff d)
  let cℤ : (Fin n →₀ ℕ) → ℤ := fun d ↦ if d ∈ p.support then
    (p.coeff d).num * ((p.support.erase d).prod fun d' ↦ (p.coeff d').den : ℕ) else 0
  let pℤ : MvPolynomial (Fin n) ℤ := ∑ d ∈ p.support, monomial d (cℤ d)
  refine ⟨D, pℤ, hD, ?_⟩
  ext d; rw [coeff_map, coeff_C_mul]
  change ((pℤ.coeff d : ℤ) : ℚ) = (D : ℚ) * p.coeff d
  have hpℤ_coeff : pℤ.coeff d = if d ∈ p.support then cℤ d else 0 := by
    simp only [pℤ, coeff_sum, coeff_monomial]; split_ifs with hd
    · rw [Finset.sum_eq_single d (fun d' _ hne ↦ ite_eq_right hne) (fun habs ↦ absurd hd habs),
        ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun d' hd' ↦ ite_eq_right fun heq ↦ absurd (heq ▸ hd') hd
  rw [hpℤ_coeff]; split_ifs with hd
  · simp only [cℤ, hd, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    have hD_fac : D = (p.coeff d).den * (p.support.erase d).prod fun d' ↦ (p.coeff d').den :=
      (Finset.mul_prod_erase p.support (fun d' ↦ (p.coeff d').den) hd).symm
    have hden : ((p.coeff d).den : ℚ) * p.coeff d = (p.coeff d).num := Rat.den_mul_eq_num _
    rw [hD_fac, Nat.cast_mul]; linear_combination
      (↑(∏ d' ∈ p.support.erase d, (p.coeff d').den) : ℚ) * (-hden)
  · rw [Int.cast_zero, notMem_support_iff.mp hd, mul_zero]

private lemma exists_term_realize_mul_pos_of_ratPoly {n : ℕ}
    (T : Finset (MvPolynomial (Fin n) ℚ)) (p : MvPolynomial (Fin n) ℚ) :
    ∃ (t : (Language.ring.sum Language.order).Term
        (Fin (freeVars T).card ⊕ Fin (algVars T).card)) (D : ℝ),
      0 < D ∧ ∀ (u : Fin (freeVars T).card → ℝ) (y : Fin (algVars T).card → ℝ),
        @Term.realize _ ℝ (@Language.sumStructure _ _ ℝ
          (Ring.compatibleRingOfRing ℝ).toStructure (Language.orderStructure ℝ))
          _ (Sum.elim u y) t = D * aeval (combineVars T u y) p := by
  let _ := Ring.compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
  obtain ⟨D, pℤ, hD, hpℤ⟩ := exists_denom_intPoly_eq_C_mul p
  obtain ⟨t, ht⟩ := Term.toMvPolynomial_surjective (L := Language.order)
    (rename (splitCoordsEquiv T) pℤ)
  have haev : ∀ (x : Fin n → ℝ) (r : MvPolynomial (Fin n) ℤ),
      aeval x r = aeval x (r.map (Int.castRingHom ℚ)) := fun x r ↦ by
    induction r using MvPolynomial.induction_on with
    | C c => simp | add a b ha hb => simp [ha, hb] | mul_X a i ha => simp [ha]
  refine ⟨t, (D : ℝ), Nat.cast_pos.mpr hD, fun u y ↦ ?_⟩
  rw [Term.realize_eq_aeval_toMvPolynomial, ht, aeval_rename,
    show (Sum.elim u y ∘ ⇑(splitCoordsEquiv T)) = combineVars T u y from rfl,
    haev (combineVars T u y) pℤ, hpℤ, map_mul, aeval_C]; simp

private def listConjFormula {α : Type*} {d : ℕ} :
    List ((Language.ring.sum Language.order).BoundedFormula α d) →
      (Language.ring.sum Language.order).BoundedFormula α d
  | [] => ⊤ | φ :: l => φ ⊓ listConjFormula l

private lemma realize_listConjFormula {α : Type*} {d : ℕ} {M : Type*}
    [(Language.ring.sum Language.order).Structure M]
    (l : List ((Language.ring.sum Language.order).BoundedFormula α d)) (v : α → M)
    (xs : Fin d → M) : (listConjFormula l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listConjFormula] | cons φ l ih => simp [listConjFormula, ih]

/-- For any pre-regular semi-algebraic system `S` over `ℚ`, the projection `projFree S.chain ''
S.zeroSet` onto the free coordinates is defined over `ℝ` by a parameter-free first-order formula
in `Language.ring.sum Language.order`. -/
theorem exists_firstOrder_formula_projFree {n : ℕ} (S : PreRegularSAS n ℚ) :
    ∃ φ : (Language.ring.sum Language.order).Formula (Fin (freeVars S.chain).card),
      {u : Fin (freeVars S.chain).card → ℝ | @Formula.Realize _ ℝ
        (@Language.sumStructure _ _ ℝ
          (Ring.compatibleRingOfRing ℝ).toStructure (Language.orderStructure ℝ)) _ φ u} =
        projFree S.chain '' S.zeroSet := by
  classical
  let _ := Ring.compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
  let df := (freeVars S.chain).card; let da := (algVars S.chain).card
  obtain ⟨zT, hzT_mv⟩ := Term.toMvPolynomial_surjective (L := Language.order)
    (0 : MvPolynomial (Fin df ⊕ Fin da) ℤ)
  have hzT : ∀ (u : Fin df → ℝ) (y : Fin da → ℝ), zT.realize (Sum.elim u y) = 0 := fun u y ↦ by
    rw [Term.realize_eq_aeval_toMvPolynomial, hzT_mv, map_zero]
  have hex_guard : ∀ b ∈ S.guards,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin df) da,
        ∀ (u : Fin df → ℝ) (y : Fin da → ℝ),
          ψ.Realize u y ↔ aeval (combineVars S.chain u y) b ≠ 0 := fun b _ ↦ by
    obtain ⟨t, D, hD, ht⟩ := exists_term_realize_mul_pos_of_ratPoly S.chain b
    exact ⟨∼(Term.bdEqual t zT), fun u y ↦ by simp [ht u y, hzT u y, hD.ne']⟩
  have hex_chain : ∀ s ∈ S.chain,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin df) da,
        ∀ (u : Fin df → ℝ) (y : Fin da → ℝ),
          ψ.Realize u y ↔ aeval (combineVars S.chain u y) s = 0 := fun s _ ↦ by
    obtain ⟨t, D, hD, ht⟩ := exists_term_realize_mul_pos_of_ratPoly S.chain s
    exact ⟨Term.bdEqual t zT, fun u y ↦ by simp [ht u y, hzT u y, hD.ne']⟩
  have hex_ineq : ∀ p ∈ S.ineqs,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin df) da,
        ∀ (u : Fin df → ℝ) (y : Fin da → ℝ),
          ψ.Realize u y ↔ 0 < aeval (combineVars S.chain u y) p := fun p _ ↦ by
    obtain ⟨t, D, hD, ht⟩ := exists_term_realize_mul_pos_of_ratPoly S.chain p
    refine ⟨∼(Term.le t zT), fun u y ↦ ?_⟩
    rw [BoundedFormula.realize_not, Term.le, BoundedFormula.realize_rel₂, ht u y, hzT u y,
      relMap_leSymb]; simp [mul_pos_iff_of_pos_left hD]
  choose fg hfg using hex_guard; choose fc hfc using hex_chain; choose fi hfi using hex_ineq
  let lG := S.guards.attach.toList.map fun b ↦ fg b.1 b.2
  let lC := S.chain.attach.toList.map fun s ↦ fc s.1 s.2
  let lI := S.ineqs.attach.toList.map fun p ↦ fi p.1 p.2
  refine ⟨(listConjFormula lG ⊓ listConjFormula lC ⊓ listConjFormula lI).exs, ?_⟩
  ext u; simp only [Set.mem_ofPred_eq, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
    realize_listConjFormula]
  constructor
  · rintro ⟨y, ⟨hyg, hyc⟩, hyi⟩
    refine ⟨combineVars S.chain u y, ?_, projFree_combineVars S.chain u y⟩
    exact ⟨fun b hb ↦ (hfg b hb u y).mp (hyg _ (List.mem_map.mpr ⟨⟨b, hb⟩, by simp, rfl⟩)),
      fun s hs ↦ (hfc s hs u y).mp (hyc _ (List.mem_map.mpr ⟨⟨s, hs⟩, by simp, rfl⟩)),
      fun p hp ↦ (hfi p hp u y).mp (hyi _ (List.mem_map.mpr ⟨⟨p, hp⟩, by simp, rfl⟩))⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_zeroSet_iff] at hx
    refine ⟨projAlg S.chain x, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rintro _ hm; obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp hm
      rw [hfg b hb, combineVars_projFree_projAlg]; exact hx.1 b hb
    · rintro _ hm; obtain ⟨⟨s, hs⟩, _, rfl⟩ := List.mem_map.mp hm
      rw [hfc s hs, combineVars_projFree_projAlg]; exact hx.2.1 s hs
    · rintro _ hm; obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hm
      rw [hfi p hp, combineVars_projFree_projAlg]; exact hx.2.2 p hp

end FirstOrderProjection

end PreRegularSAS

end PaperLib.MvPolynomial

end

