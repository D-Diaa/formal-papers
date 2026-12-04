module

public import PaperLib.AlgebraicGeometry.Variety.AffineOverField
public import PaperLib.InformationTheory.Extractor.Basic
public import PaperLib.InformationTheory.Extractor.Deterministic

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraic Sources over Finite Fields

This module develops the theory of algebraic sources over finite fields: probability distributions
on `Fin n → F` obtained as polynomial pushforwards of the uniform distribution on the `F`-rational
points of an affine variety `V ⊆ (AlgebraicClosure F)^r` defined over `F`, with controlled
dimension `k` and algebraic degree complexity `d`.

We define the witness-parametrized predicate `InformationTheory.IsAlgebraicSourceFrom` together
with the four standard classes of algebraic sources:
- `InformationTheory.IsAlgebraicSource`: general `(n, k, d)`-algebraic sources;
- `InformationTheory.IsIrreducibleAlgebraicSource`: sources whose underlying variety `V` is
  irreducible over `F` (which automatically forces absolute irreducibility);
- `InformationTheory.IsMinimalAlgebraicSource`: sources with `affineVarietyDim F V = k`;
- `InformationTheory.IsIrreduciblyMinimalAlgebraicSource`: sources satisfying both conditions.

Using transcendence degree bounds on coordinate rings, we prove that every one of the first `k`
spanning polynomials `h₀, …, h_{k-1}` has positive total degree (`≥ 1`), from which we deduce the
variety degree bound `affineVarietyDegree F V ≤ d` and antimonotonicity in the dimension parameter
`k`. We also establish the full inclusion hierarchy, monotonicity in the degree bound `d`, and
non-vacuity witnesses over arbitrary finite fields as well as a concrete witness over `ZMod 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace InformationTheory

open AlgebraicGeometry

section WitnessPredicate

variable {F : Type*} [Field F] [Fintype F]

/-- Witness-parametrized predicate stating that a distribution `D : PMF (Fin n → F)` is realized as
a `(k, d)`-algebraic source via an affine variety `V ⊆ (AlgebraicClosure F)^r` over `F`, a family
of spanning polynomials `h : Fin s → MvPolynomial (Fin r) F` ordered by non-increasing total
degree, and an output polynomial map `f : Fin n → MvPolynomial (Fin r) F` whose components lie in
the `F`-linear span of `{1} ∪ range h`. -/
def IsAlgebraicSourceFrom {n r s : ℕ} (k d : ℕ)
    (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F)
    (f : Fin n → MvPolynomial (Fin r) F)
    (D : PMF (Fin n → F)) : Prop :=
  IsAffineVarietyOverField F V ∧
  (∃ hVne : (affineRationalPoints F V).Nonempty,
    D = (flatKSource (Set.toFinite (affineRationalPoints F V)).toFinset
      (by simpa [Set.Finite.toFinset_nonempty] using hVne)).map
      (MvPolynomial.polyMapEval f)) ∧
  Antitone (fun i ↦ (h i).totalDegree) ∧
  (∀ j, f j ∈ MvPolynomial.polySpan h) ∧
  (∃ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
    affineVarietyDim F V₀ = affineVarietyDim F V ∧ IsAbsIrreducibleAffineVariety F V₀) ∧
  (∀ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
    affineVarietyDim F V₀ = affineVarietyDim F V → IsAbsIrreducibleAffineVariety F V₀ →
    k ≤ affineVarietyDim F
      (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀))) ∧
  (∃ hs : k ≤ s,
    affineVarietyDegree F V * ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree ≤ d)

/-- Definitional unfolding of `InformationTheory.IsAlgebraicSourceFrom`. -/
theorem isAlgebraicSourceFrom_def {n r s : ℕ} (k d : ℕ)
    (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F)
    (f : Fin n → MvPolynomial (Fin r) F)
    (D : PMF (Fin n → F)) :
    IsAlgebraicSourceFrom k d V h f D =
      (IsAffineVarietyOverField F V ∧
      (∃ hVne : (affineRationalPoints F V).Nonempty,
        D = (flatKSource (Set.toFinite (affineRationalPoints F V)).toFinset
          (by simpa [Set.Finite.toFinset_nonempty] using hVne)).map
          (MvPolynomial.polyMapEval f)) ∧
      Antitone (fun i ↦ (h i).totalDegree) ∧
      (∀ j, f j ∈ MvPolynomial.polySpan h) ∧
      (∃ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
        affineVarietyDim F V₀ = affineVarietyDim F V ∧ IsAbsIrreducibleAffineVariety F V₀) ∧
      (∀ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
        affineVarietyDim F V₀ = affineVarietyDim F V → IsAbsIrreducibleAffineVariety F V₀ →
        k ≤ affineVarietyDim F
          (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀))) ∧
      (∃ hs : k ≤ s,
        affineVarietyDegree F V *
          ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree ≤ d)) := by
  rfl

/-- Characterization of `InformationTheory.IsAlgebraicSourceFrom`. -/
theorem isAlgebraicSourceFrom_iff {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)} :
    IsAlgebraicSourceFrom k d V h f D ↔
      IsAffineVarietyOverField F V ∧
      (∃ hVne : (affineRationalPoints F V).Nonempty,
        D = (flatKSource (Set.toFinite (affineRationalPoints F V)).toFinset
          (by simpa [Set.Finite.toFinset_nonempty] using hVne)).map
          (MvPolynomial.polyMapEval f)) ∧
      Antitone (fun i ↦ (h i).totalDegree) ∧
      (∀ j, f j ∈ MvPolynomial.polySpan h) ∧
      (∃ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
        affineVarietyDim F V₀ = affineVarietyDim F V ∧ IsAbsIrreducibleAffineVariety F V₀) ∧
      (∀ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
        affineVarietyDim F V₀ = affineVarietyDim F V → IsAbsIrreducibleAffineVariety F V₀ →
        k ≤ affineVarietyDim F
          (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀))) ∧
      (∃ hs : k ≤ s,
        affineVarietyDegree F V *
          ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree ≤ d) := by
  rfl

/-- The underlying set `V` of an algebraic source witness is an affine variety over `F`. -/
theorem IsAlgebraicSourceFrom.isAffineVariety {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    IsAffineVarietyOverField F V :=
  hsrc.1

/-- The `F`-rational points of the underlying variety `V` of an algebraic source witness form a
nonempty set. -/
theorem IsAlgebraicSourceFrom.rationalPoints_nonempty {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    (affineRationalPoints F V).Nonempty :=
  hsrc.2.1.1

/-- The distribution `D` equals the polynomial pushforward of the uniform distribution on
`affineRationalPoints F V`. -/
theorem IsAlgebraicSourceFrom.eq_map_flatKSource {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    D = (flatKSource (Set.toFinite (affineRationalPoints F V)).toFinset
      (by simpa [Set.Finite.toFinset_nonempty] using hsrc.rationalPoints_nonempty)).map
      (MvPolynomial.polyMapEval f) := by
  obtain ⟨_, hD⟩ := hsrc.2.1
  exact hD

/-- The spanning polynomials `h` are ordered by non-increasing total degree. -/
theorem IsAlgebraicSourceFrom.antitone_totalDegree {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    Antitone (fun i ↦ (h i).totalDegree) :=
  hsrc.2.2.1

/-- Each coordinate polynomial `f j` lies in the `F`-linear span of `{1} ∪ range h`. -/
theorem IsAlgebraicSourceFrom.mem_polySpan {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) (j : Fin n) :
    f j ∈ MvPolynomial.polySpan h :=
  hsrc.2.2.2.1 j

/-- The variety `V` possesses a top-dimensional `F`-irreducible component that is absolutely
irreducible. -/
theorem IsAlgebraicSourceFrom.exists_absIrreducible_component {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    ∃ V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V,
      affineVarietyDim F V₀ = affineVarietyDim F V ∧ IsAbsIrreducibleAffineVariety F V₀ :=
  hsrc.2.2.2.2.1

/-- Every top-dimensional absolutely irreducible component `V₀` of `V` has Zariski-closed image
under `f` of dimension at least `k`. -/
theorem IsAlgebraicSourceFrom.le_dim_image {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D)
    {V₀ : Set (Fin r → AlgebraicClosure F)}
    (hV₀ : V₀ ∈ affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V)
    (hdim : affineVarietyDim F V₀ = affineVarietyDim F V)
    (habs : IsAbsIrreducibleAffineVariety F V₀) :
    k ≤ affineVarietyDim F
      (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀)) :=
  hsrc.2.2.2.2.2.1 V₀ hV₀ hdim habs

/-- The degree bound on `V` and the first `k` spanning polynomials `h₀, …, h_{k-1}`. -/
theorem IsAlgebraicSourceFrom.degree_mul_prod_le {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    ∃ hs : k ≤ s,
      affineVarietyDegree F V *
        ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree ≤ d :=
  hsrc.2.2.2.2.2.2

/-- Increasing the degree bound `d` preserves `IsAlgebraicSourceFrom`. -/
theorem IsAlgebraicSourceFrom.mono_degree {n r s k d d' : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) (hd : d ≤ d') :
    IsAlgebraicSourceFrom k d' V h f D := by
  obtain ⟨hs, hdeg⟩ := hsrc.degree_mul_prod_le
  exact ⟨hsrc.1, hsrc.2.1, hsrc.2.2.1, hsrc.2.2.2.1, hsrc.2.2.2.2.1,
    hsrc.2.2.2.2.2.1, hs, le_trans hdeg hd⟩

/-- If the underlying variety `V` of an algebraic source witness is irreducible over `F`, then it
is automatically absolutely irreducible. -/
theorem IsAlgebraicSourceFrom.isAbsIrreducible_of_isIrreducible {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D)
    (hIrr : IsIrreducibleAffineVariety F V) :
    IsAbsIrreducibleAffineVariety F V := by
  obtain ⟨V₀, hV₀mem, _, hV₀abs⟩ := hsrc.exists_absIrreducible_component
  have hcomp : affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin r) V = {V} :=
    affineZariskiOverIrreducibleComponents_of_isIrreducible
      ((isIrreducibleAffineVariety_iff F).1 hIrr).2
  rw [hcomp, Set.mem_singleton_iff] at hV₀mem
  rwa [← hV₀mem]

omit [Fintype F] in
/-- If `h i₀` has total degree `0` and `h` is ordered by non-increasing total degree, then every
element of `MvPolynomial.polySpan h` lies in the `F`-subalgebra generated by the strictly earlier
entries `h j` (`j < i₀`). -/
private lemma mem_adjoin_prefix_of_totalDegree_eq_zero {r s : ℕ}
    {h : Fin s → MvPolynomial (Fin r) F} (hant : Antitone (fun i ↦ (h i).totalDegree))
    {i₀ : Fin s} (hdeg0 : (h i₀).totalDegree = 0)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ MvPolynomial.polySpan h) :
    p ∈ Algebra.adjoin F
      (Set.range (fun a : Fin i₀.1 ↦ h ⟨a.1, lt_trans a.2 i₀.2⟩)) := by
  set A : Subalgebra F (MvPolynomial (Fin r) F) :=
    Algebra.adjoin F (Set.range (fun a : Fin i₀.1 ↦ h ⟨a.1, lt_trans a.2 i₀.2⟩))
  rw [MvPolynomial.mem_polySpan_iff] at hp
  obtain ⟨c₀, c, rfl⟩ := hp
  refine A.add_mem (A.algebraMap_mem c₀) (A.sum_mem fun j _ ↦ ?_)
  refine A.smul_mem ?_ (c j)
  by_cases hj : j.1 < i₀.1
  · exact Algebra.subset_adjoin ⟨⟨j.1, hj⟩, rfl⟩
  · have hle : i₀ ≤ j := Fin.le_def.2 (Nat.le_of_not_lt hj)
    have hj0 : (h j).totalDegree = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ hant hle)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hj0]
    exact A.algebraMap_mem _

/-- Every one of the first `k` spanning polynomials `h₀, …, h_{k-1}` of an algebraic source witness
has total degree at least `1`. -/
theorem IsAlgebraicSourceFrom.one_le_totalDegree_of_lt {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D)
    (hs : k ≤ s) (i : Fin k) :
    1 ≤ (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree := by
  by_contra hlt
  set i₀ : Fin s := ⟨i.1, lt_of_lt_of_le i.2 hs⟩
  have hdeg0 : (h i₀).totalDegree = 0 := by omega
  obtain ⟨V₀, hV₀mem, hV₀dim, hV₀abs⟩ := hsrc.exists_absIrreducible_component
  have hk_le : k ≤ affineVarietyDim F
      (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀)) :=
    hsrc.le_dim_image hV₀mem hV₀dim hV₀abs
  set W : Set (Fin n → AlgebraicClosure F) :=
    MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V₀)
  have hV₀irr : IsIrreducibleAffineVariety F V₀ := hV₀abs.isIrreducible
  have hWirr : IsIrreducibleAffineVariety F W :=
    (isIrreducibleAffineVariety_iff F).2
      ⟨isAffineVarietyOverField_zariskiClosure F _,
        isIrreducible_zariskiClosure_image_polyMapEval f
          ((isIrreducibleAffineVariety_iff F).1 hV₀irr).2⟩
  have _ : (MvPolynomial.vanishingIdeal F W).IsPrime :=
    ((isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal F).1 hWirr).2
  have _ : (MvPolynomial.vanishingIdeal F V₀).IsPrime :=
    ((isIrreducibleAffineVariety_iff_isPrime_vanishingIdeal F).1 hV₀irr).2
  let g : Fin i.1 → MvPolynomial (Fin r) F := fun a ↦ h ⟨a.1, lt_trans a.2 i₀.2⟩
  let qV₀ : MvPolynomial (Fin r) F →ₐ[F] affineCoordinateRing F V₀ :=
    Ideal.Quotient.mkₐ F (MvPolynomial.vanishingIdeal F V₀)
  let B : Subalgebra F (affineCoordinateRing F V₀) :=
    Algebra.adjoin F (Set.range (fun a : Fin i.1 ↦ qV₀ (g a)))
  have hfB : ∀ l : Fin n, qV₀ (f l) ∈ B := fun l ↦ by
    have hfl : f l ∈ Algebra.adjoin F (Set.range g) :=
      mem_adjoin_prefix_of_totalDegree_eq_zero hsrc.antitone_totalDegree hdeg0
        (hsrc.mem_polySpan l)
    have hmem : qV₀ (f l) ∈ (Algebra.adjoin F (Set.range g)).map qV₀ :=
      ⟨f l, hfl, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at hmem
    exact hmem
  let φB : MvPolynomial (Fin n) F →ₐ[F] B :=
    MvPolynomial.aeval (fun l ↦ (⟨qV₀ (f l), hfB l⟩ : B))
  have hval_comp : B.val.comp φB = qV₀.comp (MvPolynomial.aeval f) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [φB]
  have hker_eq : RingHom.ker φB.toRingHom = MvPolynomial.vanishingIdeal F W := by
    ext p
    have h1 : B.val (φB p) = qV₀ (MvPolynomial.aeval f p) :=
      AlgHom.congr_fun hval_comp p
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← map_eq_zero_iff B.val Subtype.val_injective, h1]
    simp only [qV₀, W, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      MvPolynomial.vanishingIdeal_zariskiClosure, MvPolynomial.vanishingIdeal_image_polyMapEval,
      Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  let ψ : affineCoordinateRing F W →ₐ[F] B :=
    Ideal.Quotient.liftₐ (MvPolynomial.vanishingIdeal F W) φB fun p hp ↦
      RingHom.mem_ker.1 (hker_eq.symm ▸ hp)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hp : φB p = 0 := hx
    have hpmem : p ∈ MvPolynomial.vanishingIdeal F W := hker_eq ▸ hp
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpmem
  let π : MvPolynomial (Fin i.1) F →ₐ[F] B :=
    MvPolynomial.aeval (fun a : Fin i.1 ↦ (⟨qV₀ (g a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : B))
  have hπ_surj : Function.Surjective π := by
    intro ⟨b, hb⟩
    have hb' : b ∈ (Algebra.adjoin F (Set.range (fun a : Fin i.1 ↦ qV₀ (g a)))) := hb
    rw [Algebra.adjoin_range_eq_range_aeval] at hb'
    obtain ⟨p, hp⟩ := hb'
    refine ⟨p, Subtype.ext ?_⟩
    have hcomp : B.val.comp π = MvPolynomial.aeval (fun a : Fin i.1 ↦ qV₀ (g a)) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [π]
    have hval := AlgHom.congr_fun hcomp p
    exact hval.trans hp
  have htr_le : Algebra.trdeg F (affineCoordinateRing F W) ≤ (i.1 : Cardinal) := by
    calc
      Algebra.trdeg F (affineCoordinateRing F W)
          ≤ Algebra.trdeg F B := trdeg_le_of_injective ψ hψ_inj
      _ ≤ Algebra.trdeg F (MvPolynomial (Fin i.1) F) := trdeg_le_of_surjective π hπ_surj
      _ = Cardinal.lift (Cardinal.mk (Fin i.1)) := MvPolynomial.trdeg_of_isDomain
      _ = (i.1 : Cardinal) := by simp
  have hdimW : affineVarietyDim F W = (Algebra.trdeg F (affineCoordinateRing F W)).toNat := by
    rw [affineVarietyDim_def]
    change ((ringKrullDim (affineCoordinateRing F W)).unbotD 0).toNat = _
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg F (affineCoordinateRing F W)]
    simp
  have hdim_le : affineVarietyDim F W ≤ i.1 := by
    rw [hdimW]
    have hlt_aleph0 : Algebra.trdeg F (affineCoordinateRing F W) < Cardinal.aleph0 :=
      lt_of_le_of_lt htr_le Cardinal.natCast_lt_aleph0
    simpa using
      (Cardinal.toNat_le_iff_le_of_lt_aleph0 hlt_aleph0 Cardinal.natCast_lt_aleph0).2 htr_le
  omega

/-- The product of the total degrees of the first `k` spanning polynomials of an algebraic source
witness is at least `1`. -/
theorem IsAlgebraicSourceFrom.one_le_prod_totalDegree {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D)
    (hs : k ≤ s) :
    1 ≤ ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree :=
  Finset.one_le_prod fun i _ ↦ hsrc.one_le_totalDegree_of_lt hs i

/-- The degree of the underlying variety `V` of a `(k, d)`-algebraic source witness is at most `d`.
-/
theorem IsAlgebraicSourceFrom.varietyDegree_le {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) :
    affineVarietyDegree F V ≤ d := by
  obtain ⟨hs, hdeg⟩ := hsrc.degree_mul_prod_le
  have hprod : 1 ≤ ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree :=
    hsrc.one_le_prod_totalDegree hs
  calc
    affineVarietyDegree F V = affineVarietyDegree F V * 1 := (mul_one _).symm
    _ ≤ affineVarietyDegree F V *
          ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree :=
        Nat.mul_le_mul_left _ hprod
    _ ≤ d := hdeg

/-- Lowering the dimension parameter `k` preserves `IsAlgebraicSourceFrom`. -/
theorem IsAlgebraicSourceFrom.le_of_le_k {n r s k d : ℕ}
    {V : Set (Fin r → AlgebraicClosure F)}
    {h : Fin s → MvPolynomial (Fin r) F}
    {f : Fin n → MvPolynomial (Fin r) F}
    {D : PMF (Fin n → F)}
    (hsrc : IsAlgebraicSourceFrom k d V h f D) {k' : ℕ} (hk : k' ≤ k) :
    IsAlgebraicSourceFrom k' d V h f D := by
  obtain ⟨hs, hdeg⟩ := hsrc.degree_mul_prod_le
  have hs' : k' ≤ s := le_trans hk hs
  refine ⟨hsrc.1, hsrc.2.1, hsrc.2.2.1, hsrc.2.2.2.1, hsrc.2.2.2.2.1,
    fun V₀ hV₀ hdim habs ↦ le_trans hk (hsrc.le_dim_image hV₀ hdim habs), hs', ?_⟩
  have hprod_le :
      ∏ i : Fin k', (h ⟨i.1, lt_of_lt_of_le i.2 hs'⟩).totalDegree ≤
        ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 hs⟩).totalDegree := by
    let emb : Fin k' ↪ Fin k :=
      ⟨Fin.castLE hk, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
    have hmap :
        ∏ i : Fin k', (h ⟨i.1, lt_of_lt_of_le i.2 hs'⟩).totalDegree =
          ∏ j ∈ Finset.univ.map emb, (h ⟨j.1, lt_of_lt_of_le j.2 hs⟩).totalDegree := by
      rw [Finset.prod_map]
      rfl
    rw [hmap]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun j _ _ ↦ hsrc.one_le_totalDegree_of_lt hs j
  exact le_trans (Nat.mul_le_mul_left _ hprod_le) hdeg

end WitnessPredicate

section SourceClasses

/-- A distribution `D : PMF (Fin n → F)` over a finite field `F` is a `(k, d)`-algebraic source if
there exist `r, s : ℕ`, an affine variety `V ⊆ (AlgebraicClosure F)^r` over `F`, spanning
polynomials `h : Fin s → MvPolynomial (Fin r) F`, and a polynomial map
`f : Fin n → MvPolynomial (Fin r) F` witnessing `IsAlgebraicSourceFrom k d V h f D`. -/
def IsAlgebraicSource (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) : Prop :=
  ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
    IsAlgebraicSourceFrom k d V h f D

/-- Definitional unfolding of `InformationTheory.IsAlgebraicSource`. -/
theorem isAlgebraicSource_def (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) :
    IsAlgebraicSource F n k d D =
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D := by
  rfl

/-- Characterization of `InformationTheory.IsAlgebraicSource`. -/
@[simp]
theorem isAlgebraicSource_iff {F : Type*} [Field F] [Fintype F] {n k d : ℕ}
    {D : PMF (Fin n → F)} :
    IsAlgebraicSource F n k d D ↔
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D := by
  rfl

/-- An irreducible `(k, d)`-algebraic source is one witnessed by an `F`-irreducible affine variety
`V` (which is automatically absolutely irreducible). -/
def IsIrreducibleAlgebraicSource (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) : Prop :=
  ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
    IsAlgebraicSourceFrom k d V h f D ∧ IsIrreducibleAffineVariety F V

/-- Definitional unfolding of `InformationTheory.IsIrreducibleAlgebraicSource`. -/
theorem isIrreducibleAlgebraicSource_def (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) :
    IsIrreducibleAlgebraicSource F n k d D =
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧ IsIrreducibleAffineVariety F V := by
  rfl

/-- Characterization of `InformationTheory.IsIrreducibleAlgebraicSource`. -/
@[simp]
theorem isIrreducibleAlgebraicSource_iff {F : Type*} [Field F] [Fintype F] {n k d : ℕ}
    {D : PMF (Fin n → F)} :
    IsIrreducibleAlgebraicSource F n k d D ↔
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧ IsIrreducibleAffineVariety F V := by
  rfl

/-- A minimal `(k, d)`-algebraic source is one witnessed by an affine variety `V` of dimension
exactly `k`. -/
def IsMinimalAlgebraicSource (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) : Prop :=
  ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
    IsAlgebraicSourceFrom k d V h f D ∧ affineVarietyDim F V = k

/-- Definitional unfolding of `InformationTheory.IsMinimalAlgebraicSource`. -/
theorem isMinimalAlgebraicSource_def (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) :
    IsMinimalAlgebraicSource F n k d D =
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧ affineVarietyDim F V = k := by
  rfl

/-- Characterization of `InformationTheory.IsMinimalAlgebraicSource`. -/
@[simp]
theorem isMinimalAlgebraicSource_iff {F : Type*} [Field F] [Fintype F] {n k d : ℕ}
    {D : PMF (Fin n → F)} :
    IsMinimalAlgebraicSource F n k d D ↔
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧ affineVarietyDim F V = k := by
  rfl

/-- An irreducibly minimal `(k, d)`-algebraic source is one witnessed by an `F`-irreducible affine
variety `V` of dimension exactly `k`. -/
def IsIrreduciblyMinimalAlgebraicSource (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) : Prop :=
  ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
    (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
    IsAlgebraicSourceFrom k d V h f D ∧
      IsIrreducibleAffineVariety F V ∧ affineVarietyDim F V = k

/-- Definitional unfolding of `InformationTheory.IsIrreduciblyMinimalAlgebraicSource`. -/
theorem isIrreduciblyMinimalAlgebraicSource_def (F : Type*) [Field F] [Fintype F] (n k d : ℕ)
    (D : PMF (Fin n → F)) :
    IsIrreduciblyMinimalAlgebraicSource F n k d D =
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧
          IsIrreducibleAffineVariety F V ∧ affineVarietyDim F V = k := by
  rfl

/-- Characterization of `InformationTheory.IsIrreduciblyMinimalAlgebraicSource`. -/
@[simp]
theorem isIrreduciblyMinimalAlgebraicSource_iff {F : Type*} [Field F] [Fintype F] {n k d : ℕ}
    {D : PMF (Fin n → F)} :
    IsIrreduciblyMinimalAlgebraicSource F n k d D ↔
      ∃ (r s : ℕ) (V : Set (Fin r → AlgebraicClosure F))
        (h : Fin s → MvPolynomial (Fin r) F) (f : Fin n → MvPolynomial (Fin r) F),
        IsAlgebraicSourceFrom k d V h f D ∧
          IsIrreducibleAffineVariety F V ∧ affineVarietyDim F V = k := by
  rfl

end SourceClasses

section HierarchyAndMonotonicity

variable {F : Type*} [Field F] [Fintype F]

/-- Every irreducibly minimal algebraic source is an irreducible algebraic source. -/
theorem IsIrreduciblyMinimalAlgebraicSource.isIrreducible {n k d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreduciblyMinimalAlgebraicSource F n k d D) :
    IsIrreducibleAlgebraicSource F n k d D := by
  obtain ⟨r, s, V, h, f, hsrc, hIrr, _⟩ := hD
  exact ⟨r, s, V, h, f, hsrc, hIrr⟩

/-- Every irreducibly minimal algebraic source is a minimal algebraic source. -/
theorem IsIrreduciblyMinimalAlgebraicSource.isMinimal {n k d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreduciblyMinimalAlgebraicSource F n k d D) :
    IsMinimalAlgebraicSource F n k d D := by
  obtain ⟨r, s, V, h, f, hsrc, _, hdim⟩ := hD
  exact ⟨r, s, V, h, f, hsrc, hdim⟩

/-- Every irreducible algebraic source is an algebraic source. -/
theorem IsIrreducibleAlgebraicSource.isAlgebraicSource {n k d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreducibleAlgebraicSource F n k d D) :
    IsAlgebraicSource F n k d D := by
  obtain ⟨r, s, V, h, f, hsrc, _⟩ := hD
  exact ⟨r, s, V, h, f, hsrc⟩

/-- Every minimal algebraic source is an algebraic source. -/
theorem IsMinimalAlgebraicSource.isAlgebraicSource {n k d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsMinimalAlgebraicSource F n k d D) :
    IsAlgebraicSource F n k d D := by
  obtain ⟨r, s, V, h, f, hsrc, _⟩ := hD
  exact ⟨r, s, V, h, f, hsrc⟩

/-- Every irreducibly minimal algebraic source is an algebraic source. -/
theorem IsIrreduciblyMinimalAlgebraicSource.isAlgebraicSource {n k d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreduciblyMinimalAlgebraicSource F n k d D) :
    IsAlgebraicSource F n k d D :=
  hD.isIrreducible.isAlgebraicSource

/-- Monotonicity of `IsAlgebraicSource` in the degree bound `d`. -/
theorem IsAlgebraicSource.mono_degree {n k d d' : ℕ} {D : PMF (Fin n → F)}
    (hD : IsAlgebraicSource F n k d D) (hd : d ≤ d') :
    IsAlgebraicSource F n k d' D := by
  obtain ⟨r, s, V, h, f, hsrc⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.mono_degree hd⟩

/-- Monotonicity of `IsIrreducibleAlgebraicSource` in the degree bound `d`. -/
theorem IsIrreducibleAlgebraicSource.mono_degree {n k d d' : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreducibleAlgebraicSource F n k d D) (hd : d ≤ d') :
    IsIrreducibleAlgebraicSource F n k d' D := by
  obtain ⟨r, s, V, h, f, hsrc, hIrr⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.mono_degree hd, hIrr⟩

/-- Monotonicity of `IsMinimalAlgebraicSource` in the degree bound `d`. -/
theorem IsMinimalAlgebraicSource.mono_degree {n k d d' : ℕ} {D : PMF (Fin n → F)}
    (hD : IsMinimalAlgebraicSource F n k d D) (hd : d ≤ d') :
    IsMinimalAlgebraicSource F n k d' D := by
  obtain ⟨r, s, V, h, f, hsrc, hdim⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.mono_degree hd, hdim⟩

/-- Monotonicity of `IsIrreduciblyMinimalAlgebraicSource` in the degree bound `d`. -/
theorem IsIrreduciblyMinimalAlgebraicSource.mono_degree {n k d d' : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreduciblyMinimalAlgebraicSource F n k d D) (hd : d ≤ d') :
    IsIrreduciblyMinimalAlgebraicSource F n k d' D := by
  obtain ⟨r, s, V, h, f, hsrc, hIrr, hdim⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.mono_degree hd, hIrr, hdim⟩

/-- Antimonotonicity of `IsAlgebraicSource` in the dimension parameter `k`. -/
theorem IsAlgebraicSource.anti_dim {n k k' d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsAlgebraicSource F n k d D) (hk : k' ≤ k) :
    IsAlgebraicSource F n k' d D := by
  obtain ⟨r, s, V, h, f, hsrc⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.le_of_le_k hk⟩

/-- Antimonotonicity of `IsIrreducibleAlgebraicSource` in the dimension parameter `k`. -/
theorem IsIrreducibleAlgebraicSource.anti_dim {n k k' d : ℕ} {D : PMF (Fin n → F)}
    (hD : IsIrreducibleAlgebraicSource F n k d D) (hk : k' ≤ k) :
    IsIrreducibleAlgebraicSource F n k' d D := by
  obtain ⟨r, s, V, h, f, hsrc, hIrr⟩ := hD
  exact ⟨r, s, V, h, f, hsrc.le_of_le_k hk, hIrr⟩

end HierarchyAndMonotonicity

section Witnesses

/-- For every finite field `F` and parameters `k ≤ n` and `1 ≤ d`, there exists an irreducibly
minimal `(k, d)`-algebraic source on `Fin n → F`. -/
theorem exists_isIrreduciblyMinimalAlgebraicSource (F : Type*) [Field F] [Fintype F]
    {n k d : ℕ} (hk : k ≤ n) (hd : 1 ≤ d) :
    ∃ D : PMF (Fin n → F), IsIrreduciblyMinimalAlgebraicSource F n k d D := by
  let V : Set (Fin k → AlgebraicClosure F) := Set.univ
  let h : Fin k → MvPolynomial (Fin k) F := fun i ↦ MvPolynomial.X i
  let f : Fin n → MvPolynomial (Fin k) F :=
    fun j ↦ if hj : j.1 < k then MvPolynomial.X ⟨j.1, hj⟩ else 0
  have hVne : (affineRationalPoints F V).Nonempty := by
    rw [affineRationalPoints_univ]
    exact ⟨fun _ ↦ 0, Set.mem_univ _⟩
  let D : PMF (Fin n → F) :=
    (flatKSource (Set.toFinite (affineRationalPoints F V)).toFinset
      (by simpa [Set.Finite.toFinset_nonempty] using hVne)).map
      (MvPolynomial.polyMapEval f)
  have hVabs : IsAbsIrreducibleAffineVariety F V := isAbsIrreducibleAffineVariety_univ F
  have hVirr : IsIrreducibleAffineVariety F V := hVabs.isIrreducible
  have hcomp : affineZariskiOverIrreducibleComponents F (AlgebraicClosure F) (Fin k) V = {V} :=
    affineZariskiOverIrreducibleComponents_of_isIrreducible
      ((isIrreducibleAffineVariety_iff F).1 hVirr).2
  have hdimV : affineVarietyDim F V = k := by
    rw [affineVarietyDim_univ]
    simp
  have hdim_im :
      affineVarietyDim F (MvPolynomial.zariskiClosure F (MvPolynomial.polyMapEval f '' V)) = k := by
    rw [affineVarietyDim_zariskiClosure]
    let g : Fin k → MvPolynomial (Fin n) F :=
      fun i ↦ MvPolynomial.X ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    have hfg : (MvPolynomial.aeval f).comp (MvPolynomial.aeval g) =
        AlgHom.id F (MvPolynomial (Fin k) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [f, g, i.2]
    let φ : MvPolynomial (Fin n) F →+*
        MvPolynomial (Fin k) F ⧸ MvPolynomial.vanishingIdeal F V :=
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal F V)).comp
        (MvPolynomial.aeval f : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin k) F).toRingHom
    have hker : RingHom.ker φ =
        MvPolynomial.vanishingIdeal F (MvPolynomial.polyMapEval f '' V) := by
      rw [MvPolynomial.vanishingIdeal_image_polyMapEval]
      ext p
      simp [φ, Ideal.Quotient.eq_zero_iff_mem]
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨MvPolynomial.aeval g q, ?_⟩
      change Ideal.Quotient.mk (MvPolynomial.vanishingIdeal F V)
        (((MvPolynomial.aeval f).comp (MvPolynomial.aeval g)) q) = _
      rw [hfg]
      rfl
    let e : (MvPolynomial (Fin n) F ⧸
        MvPolynomial.vanishingIdeal F (MvPolynomial.polyMapEval f '' V)) ≃+*
        (MvPolynomial (Fin k) F ⧸ MvPolynomial.vanishingIdeal F V) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [affineVarietyDim_def, ringKrullDim_eq_of_ringEquiv e, ← affineVarietyDim_def, hdimV]
  have hdeg_h : ∀ i : Fin k, (h i).totalDegree = 1 := fun i ↦ MvPolynomial.totalDegree_X i
  refine ⟨D, k, k, V, h, f, ⟨isAffineVarietyOverField_univ F, ⟨hVne, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩,
    hVirr, hdimV⟩
  · intro i j _
    simp [hdeg_h]
  · intro j
    dsimp only [f]
    split_ifs with hj
    · exact MvPolynomial.apply_mem_polySpan h ⟨j.1, hj⟩
    · exact Submodule.zero_mem _
  · exact ⟨V, by simp [hcomp], rfl, hVabs⟩
  · intro V₀ hV₀ _ _
    rw [hcomp, Set.mem_singleton_iff] at hV₀
    subst hV₀
    exact le_of_eq hdim_im.symm
  · refine ⟨le_rfl, ?_⟩
    rw [affineVarietyDegree_univ]
    have hprod : ∏ i : Fin k, (h ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩).totalDegree = 1 := by
      simp [hdeg_h]
    simpa [hprod] using hd

/-- For every finite field `F` and parameters `k ≤ n` and `1 ≤ d`, there exists a `(k, d)`-algebraic
source on `Fin n → F`. -/
theorem exists_isAlgebraicSource (F : Type*) [Field F] [Fintype F]
    {n k d : ℕ} (hk : k ≤ n) (hd : 1 ≤ d) :
    ∃ D : PMF (Fin n → F), IsAlgebraicSource F n k d D := by
  obtain ⟨D, hD⟩ := exists_isIrreduciblyMinimalAlgebraicSource F hk hd
  exact ⟨D, hD.isAlgebraicSource⟩

/-- Concrete non-vacuity witness: there exists an irreducibly minimal `(2, 1)`-algebraic source on
`Fin 3 → ZMod 3`. -/
theorem witness_irreduciblyMinimal_zmodThree :
    ∃ D : PMF (Fin 3 → ZMod 3), IsIrreduciblyMinimalAlgebraicSource (ZMod 3) 3 2 1 D :=
  exists_isIrreduciblyMinimalAlgebraicSource (ZMod 3) (by decide) (by decide)

end Witnesses

end InformationTheory
