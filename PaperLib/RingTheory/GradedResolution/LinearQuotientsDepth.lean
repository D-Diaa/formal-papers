module

public import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
public import PaperLib.RingTheory.GradedResolution.LinearQuotients
public import PaperLib.RingTheory.MvPolynomial.VNumber

import PaperLib.RingTheory.Depth.Grade
import Mathlib.Algebra.Field.ULift
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Projective Dimension and Depth of Equigenerated Ideals with Linear Quotients

For an equigenerated monomial ideal `I ⊆ MvPolynomial V k` admitting a linear-quotients sequence
`(f, S)` (`f : Fin q → V →₀ ℕ`, `S : Fin q → Finset V`), this module defines the maximum colon
variable-set cardinality `MvPolynomial.linearQuotientsMaxColonCard S` and establishes the
Herzog–Takayama projective dimension and depth formulas over a field `k` and finite variable set `V`
in arbitrary universes, together with order independence of the maximum colon size, upper and lower
depth bounds from individual colon sets, a depth-zero criterion, and `Fin 3` witnesses over `ℚ`.

## Main declarations

* `MvPolynomial.linearQuotientsMaxColonCard`, `MvPolynomial.linearQuotientsMaxColonCard_def`,
  `MvPolynomial.linearQuotientsMaxColonCard_zero`, `MvPolynomial.le_linearQuotientsMaxColonCard`,
  `MvPolynomial.linearQuotientsMaxColonCard_le_iff`,
  `MvPolynomial.exists_card_eq_linearQuotientsMaxColonCard`: maximum colon cardinality invariant
  and its order-theoretic API.
* `MvPolynomial.HasLinearQuotientsSeq.card_pos_of_ne_bot`,
  `MvPolynomial.HasLinearQuotientsSeq.colon_finset_eq_coordVarSet`,
  `MvPolynomial.HasLinearQuotientsSeq.mem_colon_finset_iff`,
  `MvPolynomial.HasLinearQuotientsSeq.colon_finset_zero_eq_empty`: structural properties of
  linear-quotients sequences (`0 < q` when `I ≠ ⊥`, `coordVarSet` identification, and empty first
  colon set).
* `MvPolynomial.polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard`,
  `MvPolynomial.polyPd_quotientIdealObj_eq_linearQuotientsMaxColonCard_add_one`: graded projective
  dimension formulas `pd(I) = max_j |S_j|` and `pd(R / I) = max_j |S_j| + 1`.
* `MvPolynomial.linearQuotientsMaxColonCard_lt_card`,
  `MvPolynomial.depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq`,
  `MvPolynomial.linearQuotientsMaxColonCard_eq_of_hasLinearQuotientsSeq`,
  `MvPolynomial.depth_idealOfVars_quotient_le_of_hasLinearQuotientsSeq`,
  `MvPolynomial.le_depth_idealOfVars_quotient_of_hasLinearQuotientsSeq`,
  `MvPolynomial.depth_idealOfVars_quotient_eq_zero_iff_linearQuotientsMaxColonCard`:
  arbitrary-universe Herzog–Takayama depth formula `depth(R / I) = |V| - max_j |S_j| - 1`,
  order independence of `max_j |S_j|`, depth bounds, and depth-zero characterization.
* `MvPolynomial.witness_linearQuotientsDepth_finThree_rat`,
  `MvPolynomial.witness_linearQuotientsDepth_boundary_finThree_rat`: concrete `Fin 3` witnesses
  over `ℚ`.
-/

public section

open scoped BigOperators

universe u v

namespace MvPolynomial

/-! ### 1. Maximum colon cardinality and structural sequence lemmas -/

section MaxColonCard

variable {V : Type*}

/-- Maximum cardinality `max_{j : Fin q} (S j).card` among the variable-colon sets in a
linear-quotients sequence `S : Fin q → Finset V` (taking `0` when `q = 0`). -/
@[expose] def linearQuotientsMaxColonCard {q : ℕ} (S : Fin q → Finset V) : ℕ :=
  Finset.univ.sup fun j : Fin q ↦ (S j).card

/-- Definitional formula for `MvPolynomial.linearQuotientsMaxColonCard`. -/
theorem linearQuotientsMaxColonCard_def {q : ℕ} (S : Fin q → Finset V) :
    linearQuotientsMaxColonCard S = Finset.univ.sup fun j : Fin q ↦ (S j).card := rfl

/-- For the empty family `Fin 0 → Finset V`, `linearQuotientsMaxColonCard S = 0`. -/
@[simp]
theorem linearQuotientsMaxColonCard_zero (S : Fin 0 → Finset V) :
    linearQuotientsMaxColonCard S = 0 := by
  simp [linearQuotientsMaxColonCard_def]

/-- Each colon set cardinality `(S j).card` is at most `linearQuotientsMaxColonCard S`. -/
theorem le_linearQuotientsMaxColonCard {q : ℕ} (S : Fin q → Finset V) (j : Fin q) :
    (S j).card ≤ linearQuotientsMaxColonCard S :=
  Finset.le_sup (f := fun i : Fin q ↦ (S i).card) (Finset.mem_univ j)

/-- `linearQuotientsMaxColonCard S ≤ c` if and only if `(S j).card ≤ c` for every `j`. -/
theorem linearQuotientsMaxColonCard_le_iff {q : ℕ} (S : Fin q → Finset V) (c : ℕ) :
    linearQuotientsMaxColonCard S ≤ c ↔ ∀ j : Fin q, (S j).card ≤ c := by
  simp [linearQuotientsMaxColonCard_def, Finset.sup_le_iff]

/-- Whenever `0 < q`, some index `j : Fin q` attains `(S j).card = linearQuotientsMaxColonCard S`.
-/
theorem exists_card_eq_linearQuotientsMaxColonCard {q : ℕ} (hq : 0 < q) (S : Fin q → Finset V) :
    ∃ j : Fin q, (S j).card = linearQuotientsMaxColonCard S := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin q)) hne
    fun i : Fin q ↦ (S i).card
  exact ⟨j, hj.symm⟩

end MaxColonCard

section SequenceProperties

variable {V R : Type*} [CommSemiring R]

/-- If `I ≠ ⊥` has a linear-quotients sequence `(f, S)` of length `q`, then `0 < q`. -/
theorem HasLinearQuotientsSeq.card_pos_of_ne_bot {q : ℕ} {I : Ideal (MvPolynomial V R)}
    {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S)
    (hI : I ≠ ⊥) : 0 < q := by
  by_contra h
  have hq : q = 0 := Nat.eq_zero_of_not_pos h
  subst hq
  have hmin : minimalMonomialExponents I = ∅ := by
    rw [← hlq.2.2.1]
    exact Set.range_eq_empty f
  have hbot : I = ⊥ := by
    rw [hlq.1.eq_span_minimalMonomialExponents, hmin, Set.image_empty, Ideal.span_empty]
  exact hI hbot

/-- Over `[Nontrivial R]`, the `j`-th colon variable set `(S j : Set V)` equals the
`coordVarSet` of the prefix colon `(monomial (f i) 1 | i < j) : (monomial (f j) 1)`. -/
theorem HasLinearQuotientsSeq.colon_finset_eq_coordVarSet [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (j : Fin q) :
    (S j : Set V) =
      coordVarSet ((Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
        ({monomial (f j) (1 : R)} : Set (MvPolynomial V R))) := by
  rw [hlq.2.2.2 j, coordVarSet_coordVarIdeal]

/-- Over `[Nontrivial R]`, `v ∈ S j` if and only if `X v` lies in the `j`-th prefix colon
`(monomial (f i) 1 | i < j) : (monomial (f j) 1)`. -/
theorem HasLinearQuotientsSeq.mem_colon_finset_iff [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (j : Fin q) (v : V) :
    v ∈ S j ↔
      X v ∈ (Ideal.span {monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)}).colon
        ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) := by
  rw [← Finset.mem_coe, hlq.colon_finset_eq_coordVarSet j, mem_coordVarSet_iff]

/-- Over `[Nontrivial R]`, the initial colon set `S ⟨0, hq⟩` of any nonempty linear-quotients
sequence is empty. -/
theorem HasLinearQuotientsSeq.colon_finset_zero_eq_empty [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) : S ⟨0, hq⟩ = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hmem := (hlq.mem_colon_finset_iff ⟨0, hq⟩ v).mp hv
  have hemp : {monomial (f i) (1 : R) | (i : Fin q) (_ : i < ⟨0, hq⟩)} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i hi _
    exact Nat.not_lt_zero i.val (Fin.lt_def.mp hi)
  rw [hemp, Ideal.span_empty, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
    at hmem
  have hmul : X v * monomial (f ⟨0, hq⟩) (1 : R) =
      monomial (Finsupp.single v 1 + f ⟨0, hq⟩) (1 : R) := by
    rw [X, monomial_mul_monomial, one_mul]
  rw [hmul, monomial_eq_zero] at hmem
  exact one_ne_zero hmem

private lemma hasLinearQuotientsSeq_ne_bot [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) : I ≠ ⊥ := fun hbot ↦ by
  have hmem : monomial (f ⟨0, hq⟩) (1 : R) ∈ I := by
    have hf0 : f ⟨0, hq⟩ ∈ minimalMonomialExponents I := hlq.2.2.1 ▸ Set.mem_range_self _
    exact hf0.prop
  rw [hbot, Submodule.mem_bot, monomial_eq_zero] at hmem
  exact one_ne_zero hmem

private lemma hasLinearQuotientsSeq_le_idealOfVars {q : ℕ} {I : Ideal (MvPolynomial V R)}
    {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S)
    {d : ℕ} (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d) : I ≤ idealOfVars V R := by
  classical
  rw [hlq.1.eq_span_minimalMonomialExponents, ← hlq.2.2.1, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, ← ker_constantCoeff, RingHom.mem_ker, constantCoeff_eq, coeff_monomial,
    ite_eq_right_iff]
  intro h0
  have hdj := hdeg j
  rw [h0, map_zero] at hdj
  omega

private lemma hasLinearQuotientsSeq_ne_top [Nontrivial R] {q : ℕ}
    {I : Ideal (MvPolynomial V R)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) {d : ℕ} (hdeg : ∀ j, (f j).degree = d)
    (hd : 1 ≤ d) : I ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : MvPolynomial V R) ∈ idealOfVars V R :=
    hasLinearQuotientsSeq_le_idealOfVars hlq hdeg hd (htop ▸ Submodule.mem_top)
  rw [← ker_constantCoeff, RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end SequenceProperties

/-! ### 2. Herzog–Takayama projective dimension and depth formulas -/

section SameUniversePd

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over `[Field k]` and `[Finite V]` in the same universe, if `I` is generated in single degree
`d` with a nonempty linear-quotients sequence `(f, S)` (`0 < q`), then
`polyPd (ofIdealObj V k I hI) = linearQuotientsMaxColonCard S`. -/
theorem polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard {V k : Type u} [Field k] [Finite V]
    {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) {d : ℕ} (hdeg : ∀ j, (f j).degree = d)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) =
      (linearQuotientsMaxColonCard S : WithBot ℕ) := by
  have ⟨_, _, htot⟩ := TauCeti.herzog_hibi_linearQuotients hlq hdeg hI
  rw [TauCeti.polyPd_eq_iff_totalBetti]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [htot]
    obtain ⟨j₀, hj₀⟩ := exists_card_eq_linearQuotientsMaxColonCard hq S
    have hle : 1 ≤ ∑ j : Fin q, (S j).card.choose (linearQuotientsMaxColonCard S) := by
      have hself : (S j₀).card.choose (linearQuotientsMaxColonCard S) = 1 := by
        rw [hj₀, Nat.choose_self]
      rw [← hself]
      exact Finset.single_le_sum
        (f := fun j : Fin q ↦ (S j).card.choose (linearQuotientsMaxColonCard S))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    omega
  · rw [htot]
    exact Finset.sum_eq_zero fun j _ ↦
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_linearQuotientsMaxColonCard S j) hi)

/-- Over `[Field k]` and `[Finite V]` in the same universe, if `I` is generated in single positive
degree `d ≥ 1` with a nonempty linear-quotients sequence `(f, S)` (`0 < q`), then
`polyPd (quotientIdealObj V k I hI) = linearQuotientsMaxColonCard S + 1`. -/
theorem polyPd_quotientIdealObj_eq_linearQuotientsMaxColonCard_add_one {V k : Type u} [Field k]
    [Finite V] {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ}
    {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) {d : ℕ}
    (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyPd (TauCeti.quotientIdealObj V k I hI) =
      ((linearQuotientsMaxColonCard S + 1 : ℕ) : WithBot ℕ) := by
  rw [← TauCeti.polyPd_ofIdealObj_add_one hI (hasLinearQuotientsSeq_ne_bot hlq hq)
      (hasLinearQuotientsSeq_ne_top hlq hdeg hd),
    polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard hlq hq hdeg hI]
  norm_cast

end SameUniversePd

section UniverseTransport

private noncomputable def lqRingEquivULift {k : Type u} {V : Type v} [CommSemiring k] :
    MvPolynomial V k ≃+* MvPolynomial (ULift.{u} V) (ULift.{v} k) :=
  (MvPolynomial.mapEquiv V (ULift.ringEquiv (R := k)).symm).trans
    (MvPolynomial.renameEquiv (ULift.{v} k) Equiv.ulift.symm).toRingEquiv

private lemma lqRingEquivULift_X {k : Type u} {V : Type v} [CommSemiring k] (w : V) :
    lqRingEquivULift (k := k) (V := V) (X w) = X (ULift.up w) := by
  dsimp [lqRingEquivULift]
  simp

private lemma lqRingEquivULift_monomial_one {k : Type u} {V : Type v} [CommSemiring k]
    (α : V →₀ ℕ) :
    lqRingEquivULift (k := k) (V := V) (monomial α (1 : k)) =
      monomial (α.mapDomain ULift.up) (1 : ULift.{v} k) := by
  dsimp [lqRingEquivULift]
  simp [Equiv.ulift, rename_monomial]

private lemma map_idealOfVars_lqRingEquivULift {k : Type u} {V : Type v} [CommSemiring k] :
    (idealOfVars V k).map (lqRingEquivULift (k := k) (V := V)).toRingHom =
      idealOfVars (ULift.{u} V) (ULift.{v} k) := by
  rw [idealOfVars, Ideal.map_span, idealOfVars]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact ⟨fun ⟨_, ⟨w, rfl⟩, h⟩ ↦ ⟨ULift.up w, h ▸ (lqRingEquivULift_X w).symm⟩,
    fun ⟨⟨w⟩, h⟩ ↦ ⟨X w, ⟨w, rfl⟩, h ▸ lqRingEquivULift_X w⟩⟩

private lemma depth_map_ringEquiv.{w} {A B M N : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (e : A ≃+* B) (J : Ideal A)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Finite B N]
    (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = e a • φ m) :
    Ideal.depth J (ModuleCat.of A M) =
      Ideal.depth (J.map e.toRingHom) (ModuleCat.of B N) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  let _ : Module A N := Module.compHom N e.toRingHom
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  exact (Ideal.depth_eq_of_linearEquiv J φL).trans (Ideal.depth_restrictScalars_eq_map J)

private lemma depth_idealOfVars_quotient_eq_lift {k : Type u} {V : Type v} [Field k] [Finite V]
    (I : Ideal (MvPolynomial V k)) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) =
      (idealOfVars (ULift.{u} V) (ULift.{v} k)).depth
        (ModuleCat.of (MvPolynomial (ULift.{u} V) (ULift.{v} k))
          (MvPolynomial (ULift.{u} V) (ULift.{v} k) ⧸
            I.map (lqRingEquivULift (k := k) (V := V)).toRingHom)) := by
  let e := lqRingEquivULift (k := k) (V := V)
  let qEquiv := Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  rw [← map_idealOfVars_lqRingEquivULift]
  exact depth_map_ringEquiv e (idealOfVars V k) qEquiv.toAddEquiv fun a m ↦ by
    change qEquiv ((Ideal.Quotient.mk I a) * m) = e a • qEquiv m
    exact map_mul qEquiv (Ideal.Quotient.mk I a) m

private lemma ideal_colon_singleton_map {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (J : Ideal A) (a : A) :
    (J.map e.toRingHom).colon ({e a} : Set B) = (J.colon ({a} : Set A)).map e.toRingHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hmem (K : Ideal A) (z : A) : e z ∈ K.map e.toRingHom ↔ z ∈ K :=
    ⟨fun h ↦ by
      obtain ⟨w, hw, hew⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h
      exact e.injective hew ▸ hw,
    fun hz ↦ Ideal.mem_map_of_mem e.toRingHom hz⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, hmem, hmem,
    Submodule.mem_colon_singleton, smul_eq_mul]

private lemma hasLinearQuotientsSeq_map_ulift {k : Type u} {V : Type v} [Field k] {q : ℕ}
    {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) {d : ℕ} (hdeg : ∀ j, (f j).degree = d) :
    let e := lqRingEquivULift (k := k) (V := V)
    let fLift : Fin q → ULift.{u} V →₀ ℕ := fun j ↦ (f j).mapDomain ULift.up
    let SLift : Fin q → Finset (ULift.{u} V) := fun j ↦ (S j).map ⟨ULift.up, ULift.up_injective⟩
    HasLinearQuotientsSeq (I.map e.toRingHom) fLift SLift ∧
      (∀ j, (fLift j).degree = d) ∧
      linearQuotientsMaxColonCard SLift = linearQuotientsMaxColonCard S := by
  intro e fLift SLift
  have hIspan : I.map e.toRingHom =
      Ideal.span (Set.range fun j : Fin q ↦ monomial (fLift j) (1 : ULift.{v} k)) := by
    have hI : I = Ideal.span (Set.range fun j : Fin q ↦ monomial (f j) (1 : k)) := by
      rw [hlq.1.eq_span_minimalMonomialExponents, ← hlq.2.2.1, ← Set.range_comp]; rfl
    rw [hI, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext p
    simp [fLift, e, lqRingEquivULift_monomial_one]
  have hdegLift : ∀ j, (fLift j).degree = d := fun j ↦ by
    have hsum : (fLift j).degree = (f j).degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact Finsupp.sum_mapDomain_index (h := fun _ n ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact hsum.trans (hdeg j)
  have hcolLift : ∀ j : Fin q,
      (Ideal.span {monomial (fLift i) (1 : ULift.{v} k) | (i : Fin q) (_ : i < j)}).colon
          ({monomial (fLift j) (1 : ULift.{v} k)} :
            Set (MvPolynomial (ULift.{u} V) (ULift.{v} k))) =
        coordVarIdeal (ULift.{v} k) (SLift j : Set (ULift.{u} V)) := fun j ↦ by
    have hpre :
        Ideal.span {monomial (fLift i) (1 : ULift.{v} k) | (i : Fin q) (_ : i < j)} =
          (Ideal.span {monomial (f i) (1 : k) | (i : Fin q) (_ : i < j)}).map e.toRingHom := by
      rw [Ideal.map_span]
      congr 1
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨monomial (f i) 1, ⟨i, hi, rfl⟩, lqRingEquivULift_monomial_one (f i)⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, (lqRingEquivULift_monomial_one (f i)).symm⟩
    have hu : monomial (fLift j) (1 : ULift.{v} k) = e (monomial (f j) (1 : k)) :=
      (lqRingEquivULift_monomial_one (f j)).symm
    have hcoord : (coordVarIdeal k (S j : Set V)).map e.toRingHom =
        coordVarIdeal (ULift.{v} k) (SLift j : Set (ULift.{u} V)) := by
      rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def, Set.image_image]
      congr 1
      ext p
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, SLift]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨ULift.up w, ⟨w, hw, rfl⟩, (lqRingEquivULift_X w).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, lqRingEquivULift_X w⟩
    rw [hpre, hu, ideal_colon_singleton_map, hlq.2.2.2 j, hcoord]
  have hmax : linearQuotientsMaxColonCard SLift = linearQuotientsMaxColonCard S := by
    simp only [linearQuotientsMaxColonCard_def, SLift, Finset.card_map]
  exact ⟨hasLinearQuotientsSeq_of_monomialList fLift SLift hIspan hdegLift hcolLift, hdegLift, hmax⟩

end UniverseTransport

section HerzogTakayamaDepth

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma linearQuotientsMaxColonCard_add_depth_eq_card {V : Type v} {k : Type u} [Field k]
    [Fintype V] {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ}
    {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) {d : ℕ}
    (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d) :
    ∃ t : ℕ,
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) =
        (t : ℕ∞) ∧
      linearQuotientsMaxColonCard S + 1 + t = Fintype.card V := by
  let e := lqRingEquivULift (k := k) (V := V)
  let ILift := I.map e.toRingHom
  let SLift : Fin q → Finset (ULift.{u} V) := fun j ↦ (S j).map ⟨ULift.up, ULift.up_injective⟩
  obtain ⟨hlqLift, hdegLift, hmax⟩ := hasLinearQuotientsSeq_map_ulift hlq hdeg
  have hILift : ILift.IsHomogeneous (TauCeti.mvPolynomialGrade (ULift.{u} V) (ULift.{v} k)) :=
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _ hlqLift.1
  let MQ := TauCeti.quotientIdealObj (ULift.{u} V) (ULift.{v} k) ILift hILift
  have : Nontrivial MQ := Ideal.Quotient.nontrivial_iff.mpr
    (hasLinearQuotientsSeq_ne_top hlqLift hdegLift hd)
  have hpd := polyPd_quotientIdealObj_eq_linearQuotientsMaxColonCard_add_one
    hlqLift hq hdegLift hd hILift
  have hab := TauCeti.polyPd_add_depth_eq_card MQ
  rw [hpd, Fintype.card_ulift] at hab
  have hsum : ((linearQuotientsMaxColonCard SLift + 1 : ℕ) : ℕ∞) +
      (idealOfVars (ULift.{u} V) (ULift.{v} k)).depth (ModuleCat.of _ MQ) =
      (Fintype.card V : ℕ∞) :=
    WithBot.coe_eq_coe.mp hab
  cases hd_val : (idealOfVars (ULift.{u} V) (ULift.{v} k)).depth (ModuleCat.of _ MQ) with
  | top => rw [hd_val, add_top] at hsum; exact absurd hsum (ENat.top_ne_natCast _)
  | coe t =>
    rw [hd_val] at hsum
    have hn : linearQuotientsMaxColonCard SLift + 1 + t = Fintype.card V :=
      ENat.natCast_inj.mp hsum
    rw [hmax] at hn
    refine ⟨t, ?_, hn⟩
    rw [depth_idealOfVars_quotient_eq_lift]
    exact hd_val

/-- Over `[Field k]` and `[Fintype V]` in arbitrary universes, any nonempty equigenerated
linear-quotients sequence of positive degree `d ≥ 1` has `linearQuotientsMaxColonCard S < |V|`. -/
theorem linearQuotientsMaxColonCard_lt_card {V : Type v} {k : Type u} [Field k] [Fintype V]
    {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V}
    (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) {d : ℕ} (hdeg : ∀ j, (f j).degree = d)
    (hd : 1 ≤ d) : linearQuotientsMaxColonCard S < Fintype.card V := by
  obtain ⟨t, _, ht⟩ := linearQuotientsMaxColonCard_add_depth_eq_card hlq hq hdeg hd
  omega

/-- **Herzog–Takayama depth formula.** Over `[Field k]` and `[Fintype V]` in arbitrary universes,
if `I` is equigenerated in degree `d ≥ 1` with a nonempty linear-quotients sequence `(f, S)`, then
`depth_𝔪 (MvPolynomial V k ⧸ I) = Fintype.card V - linearQuotientsMaxColonCard S - 1`. -/
theorem depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq {V : Type v} {k : Type u} [Field k]
    [Fintype V] {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ}
    {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S) (hq : 0 < q) {d : ℕ}
    (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) =
      ((Fintype.card V - linearQuotientsMaxColonCard S - 1 : ℕ) : ℕ∞) := by
  obtain ⟨t, hdep, ht⟩ := linearQuotientsMaxColonCard_add_depth_eq_card hlq hq hdeg hd
  rw [hdep]
  exact congrArg Nat.cast (by omega)

/-- **Order independence of the maximum colon cardinality.** Over `[Field k]` and `[Finite V]`,
any two equigenerated linear-quotients sequences `(f₁, S₁)` and `(f₂, S₂)` for the same ideal `I`
have `linearQuotientsMaxColonCard S₁ = linearQuotientsMaxColonCard S₂`. -/
theorem linearQuotientsMaxColonCard_eq_of_hasLinearQuotientsSeq {V : Type v} {k : Type u} [Field k]
    [Finite V] {q₁ q₂ : ℕ} {I : Ideal (MvPolynomial V k)} {f₁ : Fin q₁ → V →₀ ℕ}
    {S₁ : Fin q₁ → Finset V} {f₂ : Fin q₂ → V →₀ ℕ} {S₂ : Fin q₂ → Finset V}
    (hlq₁ : HasLinearQuotientsSeq I f₁ S₁) (hlq₂ : HasLinearQuotientsSeq I f₂ S₂) {d₁ d₂ : ℕ}
    (hdeg₁ : ∀ j, (f₁ j).degree = d₁) (hdeg₂ : ∀ j, (f₂ j).degree = d₂) :
    linearQuotientsMaxColonCard S₁ = linearQuotientsMaxColonCard S₂ := by
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁
  · have hq₂ : q₂ = 0 := by
      by_contra hne
      have hpos : 0 < q₂ := Nat.pos_of_ne_zero hne
      have hmem : f₂ ⟨0, hpos⟩ ∈ Set.range f₁ := by
        rw [hlq₁.2.2.1, ← hlq₂.2.2.1]
        exact Set.mem_range_self _
      rw [Set.range_eq_empty] at hmem
      exact hmem
    subst hq₂
    simp
  · have hq₂ : 0 < q₂ := by
      by_contra hnot
      have h0 : q₂ = 0 := Nat.eq_zero_of_not_pos hnot
      subst h0
      have hmem : f₁ ⟨0, hq₁⟩ ∈ Set.range f₂ := by
        rw [hlq₂.2.2.1, ← hlq₁.2.2.1]
        exact Set.mem_range_self _
      rw [Set.range_eq_empty] at hmem
      exact hmem
    obtain ⟨hlq₁L, hdeg₁L, hmax₁⟩ := hasLinearQuotientsSeq_map_ulift hlq₁ hdeg₁
    obtain ⟨hlq₂L, hdeg₂L, hmax₂⟩ := hasLinearQuotientsSeq_map_ulift hlq₂ hdeg₂
    have hILift : (I.map (lqRingEquivULift (k := k) (V := V)).toRingHom).IsHomogeneous
        (TauCeti.mvPolynomialGrade (ULift.{u} V) (ULift.{v} k)) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _ hlq₁L.1
    have h1 := polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard hlq₁L hq₁ hdeg₁L hILift
    have h2 := polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard hlq₂L hq₂ hdeg₂L hILift
    have heq : (linearQuotientsMaxColonCard S₁ : WithBot ℕ) =
        (linearQuotientsMaxColonCard S₂ : WithBot ℕ) := by
      rw [← hmax₁, ← hmax₂, ← h1, ← h2]
    exact WithBot.coe_eq_coe.mp heq

end HerzogTakayamaDepth

/-! ### 3. Depth bounds from individual colon sets and depth-zero characterization -/

section DepthBounds

/-- **Depth upper bound from a colon set.** If `c ≤ (S j).card` for some `j : Fin q` in an
equigenerated linear-quotients sequence of degree `d ≥ 1`, then
`depth_𝔪 (MvPolynomial V k ⧸ I) ≤ Fintype.card V - c - 1`. -/
theorem depth_idealOfVars_quotient_le_of_hasLinearQuotientsSeq {V : Type v} {k : Type u} [Field k]
    [Fintype V] {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ}
    {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S) {d : ℕ}
    (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d) {j : Fin q} {c : ℕ} (hc : c ≤ (S j).card) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) ≤
      ((Fintype.card V - c - 1 : ℕ) : ℕ∞) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq hlq hq hdeg hd]
  have hle : c ≤ linearQuotientsMaxColonCard S := hc.trans (le_linearQuotientsMaxColonCard S j)
  exact Nat.cast_le.mpr (by omega)

/-- **Depth lower bound from uniform colon size.** If `(S j).card ≤ c` for all `j : Fin q` in an
equigenerated linear-quotients sequence `(f, S)`, then
`Fintype.card V - c - 1 ≤ depth_𝔪 (MvPolynomial V k ⧸ I)`. -/
theorem le_depth_idealOfVars_quotient_of_hasLinearQuotientsSeq {V : Type v} {k : Type u} [Field k]
    [Fintype V] {q : ℕ} {I : Ideal (MvPolynomial V k)} {f : Fin q → V →₀ ℕ}
    {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S) {d : ℕ}
    (hdeg : ∀ j, (f j).degree = d) {c : ℕ} (hc : ∀ j : Fin q, (S j).card ≤ c) :
    ((Fintype.card V - c - 1 : ℕ) : ℕ∞) ≤
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hIbot : I = ⊥ := by
      have hmin : minimalMonomialExponents I = ∅ := by
        rw [← hlq.2.2.1]
        exact Set.range_eq_empty f
      rw [hlq.1.eq_span_minimalMonomialExponents, hmin, Set.image_empty, Ideal.span_empty]
    let eQ : (MvPolynomial V k ⧸ I) ≃ₗ[MvPolynomial V k] MvPolynomial V k :=
      Submodule.quotEquivOfEqBot I hIbot
    rw [Ideal.depth_eq_of_linearEquiv (idealOfVars V k) eQ, depth_idealOfVars_self]
    exact Nat.cast_le.mpr (by omega)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hf0 : f ⟨0, hq⟩ = 0 := (Finsupp.degree_eq_zero_iff _).mp (hdeg ⟨0, hq⟩)
      have h1 : (1 : MvPolynomial V k) ∈ I := by
        have hfmem : f ⟨0, hq⟩ ∈ minimalMonomialExponents I :=
          hlq.2.2.1 ▸ Set.mem_range_self (⟨0, hq⟩ : Fin q)
        have hmem : monomial (f ⟨0, hq⟩) (1 : k) ∈ I := hfmem.prop
        simpa [hf0] using hmem
      have hItop : I = ⊤ := eq_top_iff.mpr fun x _ ↦ by simpa using I.mul_mem_left x h1
      have : Subsingleton (MvPolynomial V k ⧸ I) := Submodule.Quotient.subsingleton_iff.mpr hItop
      rw [Ideal.depth_eq_top_of_subsingleton]
      exact le_top
    · rw [depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq hlq hq hdeg hd]
      have hle : linearQuotientsMaxColonCard S ≤ c :=
        (linearQuotientsMaxColonCard_le_iff S c).mpr hc
      exact Nat.cast_le.mpr (by omega)

/-- **Depth-zero characterization.** For a nonempty equigenerated linear-quotients sequence of
positive degree `d ≥ 1`, `depth_𝔪 (MvPolynomial V k ⧸ I) = 0` if and only if
`linearQuotientsMaxColonCard S + 1 = Fintype.card V`. -/
theorem depth_idealOfVars_quotient_eq_zero_iff_linearQuotientsMaxColonCard {V : Type v}
    {k : Type u} [Field k] [Fintype V] {q : ℕ} {I : Ideal (MvPolynomial V k)}
    {f : Fin q → V →₀ ℕ} {S : Fin q → Finset V} (hlq : HasLinearQuotientsSeq I f S)
    (hq : 0 < q) {d : ℕ} (hdeg : ∀ j, (f j).degree = d) (hd : 1 ≤ d) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) = 0 ↔
      linearQuotientsMaxColonCard S + 1 = Fintype.card V := by
  have hlt := linearQuotientsMaxColonCard_lt_card hlq hq hdeg hd
  rw [depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq hlq hq hdeg hd, ← Nat.cast_zero,
    ENat.natCast_inj]
  omega

end DepthBounds

/-! ### 4. Concrete witnesses in `MvPolynomial (Fin 3) ℚ` -/

section Witnesses

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Positive witness in `MvPolynomial (Fin 3) ℚ`: `I = Ideal.span {X 0 * X 1, X 1 * X 2}` has
linear quotients `f = ![single 0 1 + single 1 1, single 1 1 + single 2 1]`, `S = ![∅, {0}]`,
`linearQuotientsMaxColonCard S = 1`, `polyPd I = 1`, `polyPd (R / I) = 2`, and `depth (R / I) = 1`.
-/
theorem witness_linearQuotientsDepth_finThree_rat :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 * X 1, X 1 * X 2}
    let f : Fin 2 → Fin 3 →₀ ℕ :=
      ![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1 + Finsupp.single 2 1]
    let S : Fin 2 → Finset (Fin 3) := ![∅, {0}]
    have hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 3) ℚ) :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ
        (TauCeti.witness_linearQuotients_finThree_rat).1.1
    HasLinearQuotientsSeq I f S ∧
      linearQuotientsMaxColonCard S = 1 ∧
      TauCeti.polyPd (TauCeti.ofIdealObj (Fin 3) ℚ I hI) = (1 : WithBot ℕ) ∧
      TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 3) ℚ I hI) = (2 : WithBot ℕ) ∧
      (idealOfVars (Fin 3) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ ⧸ I)) = 1 := by
  intro I f S hI
  have hseq : HasLinearQuotientsSeq I f S := (TauCeti.witness_linearQuotients_finThree_rat).1
  have hmax : linearQuotientsMaxColonCard S = 1 := by
    refine le_antisymm ((linearQuotientsMaxColonCard_le_iff S 1).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> simp [S]
    · simpa [S] using le_linearQuotientsMaxColonCard S 1
  have hdeg : ∀ j : Fin 2, (f j).degree = 2 := fun j ↦ by
    fin_cases j <;> simp [f, map_add, Finsupp.degree_single]
  have hpdI : TauCeti.polyPd (TauCeti.ofIdealObj (Fin 3) ℚ I hI) = (1 : WithBot ℕ) := by
    rw [polyPd_ofIdealObj_eq_linearQuotientsMaxColonCard hseq Nat.zero_lt_two hdeg hI, hmax]
    rfl
  have hpdQ : TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 3) ℚ I hI) = (2 : WithBot ℕ) := by
    rw [polyPd_quotientIdealObj_eq_linearQuotientsMaxColonCard_add_one
      hseq Nat.zero_lt_two hdeg (by decide) hI, hmax]
    rfl
  have hdepth : (idealOfVars (Fin 3) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ ⧸ I)) = 1 := by
    rw [depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq
      hseq Nat.zero_lt_two hdeg (by decide), hmax, Fintype.card_fin]
    rfl
  exact ⟨hseq, hmax, hpdI, hpdQ, hdepth⟩

/-- Sharpness and boundary witness in `MvPolynomial (Fin 3) ℚ`: the principal ideal
`J = Ideal.span {X 0}` admits a linear-quotients sequence with `q = 1`, `S 0 = ∅`,
`linearQuotientsMaxColonCard S = 0`, and `depth (R / J) = 2`, whereas `⊥` (`q = 0`) has
`depth (R / ⊥) = 3`. -/
theorem witness_linearQuotientsDepth_boundary_finThree_rat :
    let J : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0}
    let f : Fin 1 → Fin 3 →₀ ℕ := ![Finsupp.single 0 1]
    let S : Fin 1 → Finset (Fin 3) := ![∅]
    HasLinearQuotientsSeq J f S ∧
      linearQuotientsMaxColonCard S = 0 ∧
      (idealOfVars (Fin 3) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ ⧸ J)) = 2 ∧
      (idealOfVars (Fin 3) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 3) ℚ)
          (MvPolynomial (Fin 3) ℚ ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)))) = 3 := by
  intro J f S
  have hJspan : J = Ideal.span (Set.range fun j : Fin 1 ↦ monomial (f j) (1 : ℚ)) := by
    dsimp only [J]
    congr 1
    ext p
    simp only [Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_one,
      Matrix.cons_val_zero, f, X]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hdeg : ∀ j : Fin 1, (f j).degree = 1 := fun j ↦ by
    fin_cases j
    simp [f, Finsupp.degree_single]
  have hcol : ∀ j : Fin 1,
      (Ideal.span {monomial (f i) (1 : ℚ) | (i : Fin 1) (_ : i < j)}).colon
          ({monomial (f j) (1 : ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) =
        coordVarIdeal ℚ (S j : Set (Fin 3)) := fun j ↦ by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hemp : {monomial (f i) (1 : ℚ) | (i : Fin 1) (_ : i < 0)} = ∅ := by
      ext x
      simp
    have hbot : (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)).colon
        ({monomial (f 0) (1 : ℚ)} : Set (MvPolynomial (Fin 3) ℚ)) = ⊥ :=
      le_antisymm (fun x hx ↦ by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hx
        exact (mul_eq_zero.mp hx).resolve_right (monomial_eq_zero.not.mpr one_ne_zero)) bot_le
    rw [hemp, Ideal.span_empty, hbot]
    simp [S]
  have hseq : HasLinearQuotientsSeq J f S :=
    hasLinearQuotientsSeq_of_monomialList f S hJspan hdeg hcol
  have hmax : linearQuotientsMaxColonCard S = 0 := by
    refine le_antisymm ((linearQuotientsMaxColonCard_le_iff S 0).mpr fun j ↦ ?_) (Nat.zero_le _)
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rw [show S 0 = S ⟨0, Nat.one_pos⟩ from rfl, hseq.colon_finset_zero_eq_empty Nat.one_pos,
      Finset.card_empty]
  have hdepthJ : (idealOfVars (Fin 3) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ ⧸ J)) = 2 := by
    rw [depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq hseq Nat.one_pos hdeg le_rfl, hmax,
      Fintype.card_fin]
    rfl
  have hdepthBot : (idealOfVars (Fin 3) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 3) ℚ)
        (MvPolynomial (Fin 3) ℚ ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)))) = 3 := by
    let eQ : (MvPolynomial (Fin 3) ℚ ⧸ (⊥ : Ideal (MvPolynomial (Fin 3) ℚ))) ≃ₗ[
        MvPolynomial (Fin 3) ℚ] MvPolynomial (Fin 3) ℚ :=
      Submodule.quotEquivOfEqBot (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) rfl
    rw [Ideal.depth_eq_of_linearEquiv (idealOfVars (Fin 3) ℚ) eQ, depth_idealOfVars_self,
      Fintype.card_fin]
    rfl
  exact ⟨hseq, hmax, hdepthJ, hdepthBot⟩

end Witnesses

end MvPolynomial
