module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Graded

import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# The Nodal Plane Curve Scheme and Its Zariski Dimension-Graded Stratifications

This module constructs the singular $1$-dimensional nodal plane curve scheme
$C_{\mathrm{node}, K} := \mathrm{Spec}(K[X_0, X_1] \mathbin{/} \langle X_0 X_1 \rangle)$,
its two coordinate-axis closed immersions, its topological Krull dimension $1$, its exact
scheme-theoretic regular locus (`Scheme.regularLocus = {p₀}ᶜ`), its two-stratum singular/regular
Zariski dimension-graded stratification `nodalPlaneCurveStrata`, and its three-stratum irreducible
branch stratification `nodalBranchStrata` indexed by `NodalBranch`.

## Main declarations

* `AlgebraicGeometry.nodalPlaneCurveIdeal`, `AlgebraicGeometry.nodalPlaneCurveScheme`,
  `AlgebraicGeometry.nodalAxisRingHom`, `AlgebraicGeometry.nodalAxisImmersion`,
  `AlgebraicGeometry.range_nodalAxisImmersion_union`,
  `AlgebraicGeometry.topologicalKrullDim_nodalPlaneCurveScheme`: nodal plane curve scheme,
  coordinate-axis closed immersions, cover, and topological Krull dimension $1$.
* `AlgebraicGeometry.nodalEvalZeroHom`, `AlgebraicGeometry.nodalPlaneCurveOrigin`,
  `AlgebraicGeometry.not_isRegularLocalRing_stalk_nodalPlaneCurveOrigin`,
  `AlgebraicGeometry.regularLocus_nodalPlaneCurveScheme`: node closed point, non-regularity of its
  stalk, and exact regular locus `{p₀}ᶜ`.
* `AlgebraicGeometry.nodalPlaneCurveStrata`,
  `AlgebraicGeometry.isGradedStratification_nodalPlaneCurveStrata`: two-stratum singular/regular
  Zariski dimension-graded stratification.
* `AlgebraicGeometry.NodalBranch`, `AlgebraicGeometry.instNontrivialNodalBranch`,
  `AlgebraicGeometry.nodalBranchStrata`,
  `AlgebraicGeometry.isGradedStratification_nodalBranchStrata`: three-stratum irreducible branch
  poset, nontriviality witness, and Zariski dimension-graded stratification.
-/

@[expose] public section

section NodalCurveStratification

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace Topology Order Function Set

universe u

namespace AlgebraicGeometry

/-- Principal ideal $\langle X_0 X_1 \rangle \triangleleft K[X_0, X_1]$ cutting out the nodal plane
curve in $\mathbb{A}^2_K$. -/
noncomputable def nodalPlaneCurveIdeal (K : Type u) [Field K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Definitional unfolding of `nodalPlaneCurveIdeal K`. -/
theorem nodalPlaneCurveIdeal_def (K : Type u) [Field K] :
    nodalPlaneCurveIdeal K = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := rfl

/-- The defining generator $X_0 X_1$ belongs to `nodalPlaneCurveIdeal K`. -/
@[simp]
theorem X_zero_mul_X_one_mem_nodalPlaneCurveIdeal (K : Type u) [Field K] :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∈ nodalPlaneCurveIdeal K :=
  Ideal.subset_span (mem_singleton _)

/-- The singular $1$-dimensional nodal plane curve scheme
$C_{\mathrm{node}, K} := \mathrm{Spec}(K[X_0, X_1] \mathbin{/} \langle X_0 X_1 \rangle)$. -/
noncomputable abbrev nodalPlaneCurveScheme (K : Type u) [Field K] : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K))

/-- Surjective ring homomorphism projecting $K[X_0, X_1] \mathbin{/} \langle X_0 X_1 \rangle
\twoheadrightarrow K[T]$ onto the $j$-th coordinate axis. -/
noncomputable def nodalAxisRingHom (K : Type u) [Field K] (j : Fin 2) :
    (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) →+* K[X] :=
  Ideal.Quotient.lift (nodalPlaneCurveIdeal K)
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = j then Polynomial.X else 0))
    (fun p hp ↦ by
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; fin_cases j <;> simp)

/-- Definitional unfolding of `nodalAxisRingHom K j`. -/
theorem nodalAxisRingHom_def (K : Type u) [Field K] (j : Fin 2) :
    nodalAxisRingHom K j =
      Ideal.Quotient.lift (nodalPlaneCurveIdeal K)
        (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = j then Polynomial.X else 0))
        (fun p hp ↦ by
          rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; fin_cases j <;> simp) := rfl

/-- Action of `nodalAxisRingHom K j` on the quotient class of the variable $X_i$: maps $X_j$ to $T$
and the complementary variable to $0$. -/
@[simp, grind =]
theorem nodalAxisRingHom_mk_X (K : Type u) [Field K] (j i : Fin 2) :
    nodalAxisRingHom K j (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X i)) =
      if i = j then Polynomial.X else 0 := by simp [nodalAxisRingHom_def]

/-- Action of `nodalAxisRingHom K j` on the quotient class of a scalar $c \in K$. -/
@[simp, grind =]
theorem nodalAxisRingHom_mk_C (K : Type u) [Field K] (j : Fin 2) (c : K) :
    nodalAxisRingHom K j (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.C c)) =
      Polynomial.C c := by simp [nodalAxisRingHom_def]

/-- Surjectivity of the $j$-th coordinate-axis quotient projection `nodalAxisRingHom K j`. -/
theorem surjective_nodalAxisRingHom (K : Type u) [Field K] (j : Fin 2) :
    Function.Surjective (nodalAxisRingHom K j) := fun q ↦ by
  refine ⟨Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X j) q), ?_⟩
  refine Polynomial.induction_on' q
    (fun p₁ p₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂]) fun n c ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow,
    nodalAxisRingHom_mk_C, nodalAxisRingHom_mk_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Closed immersion $\iota_j : \mathrm{Spec}(K[T]) \hookrightarrow C_{\mathrm{node}, K}$ of the
$j$-th coordinate-axis component ($j \in \{0, 1\}$). -/
noncomputable def nodalAxisImmersion (K : Type u) [Field K] (j : Fin 2) :
    Spec (.of K[X]) ⟶ nodalPlaneCurveScheme K :=
  Spec.map (CommRingCat.ofHom (nodalAxisRingHom K j))

/-- Definitional unfolding of `nodalAxisImmersion K j`. -/
theorem nodalAxisImmersion_def (K : Type u) [Field K] (j : Fin 2) :
    nodalAxisImmersion K j = Spec.map (CommRingCat.ofHom (nodalAxisRingHom K j)) := rfl

/-- Each coordinate-axis branch morphism `nodalAxisImmersion K j` is a closed immersion. -/
instance instIsClosedImmersionNodalAxis (K : Type u) [Field K] (j : Fin 2) :
    IsClosedImmersion (nodalAxisImmersion K j) :=
  IsClosedImmersion.spec_of_surjective _ (surjective_nodalAxisRingHom K j)

private lemma sub_aeval_nodalAxisRingHom_induction {K : Type u} [Field K] (j : Fin 2)
    (P : (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul_j : ∀ a, P a → P (a * Ideal.Quotient.mk _ (MvPolynomial.X j)))
    (hmul_other : ∀ a i, i ≠ j → P (a * Ideal.Quotient.mk _ (MvPolynomial.X i)))
    (p : MvPolynomial (Fin 2) K) :
    P (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) p -
      Ideal.Quotient.mk (nodalPlaneCurveIdeal K)
        (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) K)
          (nodalAxisRingHom K j (Ideal.Quotient.mk _ p)))) := by
  refine MvPolynomial.induction_on
    (motive := fun r : MvPolynomial (Fin 2) K ↦
      P (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) r -
        Ideal.Quotient.mk (nodalPlaneCurveIdeal K)
          (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) K)
            (nodalAxisRingHom K j (Ideal.Quotient.mk _ r))))) p
    (fun c ↦ by
      rw [nodalAxisRingHom_mk_C, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_self]
      exact h0)
    (fun f g hf hg ↦ by convert hadd _ _ hf hg using 1; simp only [map_add]; ring)
    fun f k hf ↦ ?_
  by_cases hkj : k = j
  · subst hkj; convert hmul_j _ hf using 1
    simp only [map_mul, nodalAxisRingHom_mk_X, ↓reduceIte, Polynomial.aeval_X]; ring
  · simp only [map_mul, nodalAxisRingHom_mk_X, hkj, ↓reduceIte, mul_zero, map_zero, sub_zero]
    exact hmul_other _ k hkj

private lemma mem_range_nodalAxisImmersion_of_mk_X_mem {K : Type u} [Field K] {i j : Fin 2}
    (hij : i ≠ j) {q : nodalPlaneCurveScheme K}
    (hXi : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X i) ∈ q.asIdeal) :
    q ∈ Set.range (nodalAxisImmersion K j) := by
  let q' : PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) := q
  have : q'.asIdeal.IsPrime := q'.isPrime
  have hker : RingHom.ker (nodalAxisRingHom K j) ≤ q'.asIdeal := fun x hx ↦ by
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩; rw [RingHom.mem_ker] at hx
    have hmem := sub_aeval_nodalAxisRingHom_induction j (· ∈ q'.asIdeal) q'.asIdeal.zero_mem
      (fun _ _ ↦ q'.asIdeal.add_mem) (fun _ ha ↦ q'.asIdeal.mul_mem_right _ ha)
      (fun a k hkj ↦ by
        have hki : k = i := by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
        exact hki ▸ q'.asIdeal.mul_mem_left a hXi) p
    rwa [hx, map_zero, map_zero, sub_zero] at hmem
  refine ⟨(⟨Ideal.map (nodalAxisRingHom K j) q'.asIdeal,
    Ideal.map_isPrime_of_surjective (surjective_nodalAxisRingHom K j) hker⟩ :
    PrimeSpectrum K[X]), ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (nodalAxisRingHom K j) (Ideal.map (nodalAxisRingHom K j) q'.asIdeal) =
    q'.asIdeal
  rw [Ideal.comap_map_of_surjective' _ (surjective_nodalAxisRingHom K j), sup_eq_left.mpr hker]

/-- The two coordinate-axis closed immersions cover `nodalPlaneCurveScheme K`. -/
theorem range_nodalAxisImmersion_union (K : Type u) [Field K] :
    Set.range (nodalAxisImmersion K 0) ∪ Set.range (nodalAxisImmersion K 1) = univ := by
  ext q; simp only [mem_union, mem_univ, iff_true]
  let q' : PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) := q
  have hmul : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 0) *
      Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 1) ∈ q'.asIdeal := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (X_zero_mul_X_one_mem_nodalPlaneCurveIdeal K)]
    exact q'.asIdeal.zero_mem
  rcases q'.isPrime.mem_or_mem hmul with hX0 | hX1
  · exact Or.inr (mem_range_nodalAxisImmersion_of_mk_X_mem (by decide : (0 : Fin 2) ≠ 1) hX0)
  · exact Or.inl (mem_range_nodalAxisImmersion_of_mk_X_mem (by decide : (1 : Fin 2) ≠ 0) hX1)

/-- Over any field $K$, `nodalPlaneCurveScheme K` has exact topological Krull dimension $1$. -/
theorem topologicalKrullDim_nodalPlaneCurveScheme (K : Type u) [Field K] :
    topologicalKrullDim (nodalPlaneCurveScheme K) = 1 := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed
    (fun j : Fin 2 ↦ Set.range (nodalAxisImmersion K j))
    (fun j ↦ (nodalAxisImmersion K j).isClosedEmbedding.isClosed_range)
    (fun x ↦ by
      rcases (range_nodalAxisImmersion_union K).symm ▸ mem_univ x with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩)]
  have hbranch : ∀ j : Fin 2, topologicalKrullDim ↥(Set.range (nodalAxisImmersion K j)) = 1 :=
    fun j ↦ (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
      (nodalAxisImmersion K j)).trans (topologicalKrullDim_spec_polynomial K)
  simp [hbranch]

/-- Origin evaluation homomorphism on $K[X_0, X_1] \mathbin{/} \langle X_0 X_1 \rangle$. -/
noncomputable def nodalEvalZeroHom (K : Type u) [Field K] :
    (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) →+* K :=
  Ideal.Quotient.lift (nodalPlaneCurveIdeal K) MvPolynomial.constantCoeff
    (fun p hp ↦ by rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; simp)

/-- Definitional unfolding of `nodalEvalZeroHom K`. -/
theorem nodalEvalZeroHom_def (K : Type u) [Field K] :
    nodalEvalZeroHom K =
      Ideal.Quotient.lift (nodalPlaneCurveIdeal K) MvPolynomial.constantCoeff
        (fun p hp ↦ by rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; simp) := rfl

/-- Evaluation of `nodalEvalZeroHom K` on the quotient class of a polynomial returns its constant
coefficient. -/
@[simp, grind =]
theorem nodalEvalZeroHom_mk (K : Type u) [Field K] (p : MvPolynomial (Fin 2) K) :
    nodalEvalZeroHom K (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) p) =
      MvPolynomial.constantCoeff p := rfl

/-- Surjectivity of the origin evaluation homomorphism `nodalEvalZeroHom K`. -/
theorem surjective_nodalEvalZeroHom (K : Type u) [Field K] :
    Function.Surjective (nodalEvalZeroHom K) :=
  fun c ↦ ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by simp⟩

/-- The singular node closed point $\mathfrak{m}_0 = \langle \overline{X_0}, \overline{X_1} \rangle$
of `nodalPlaneCurveScheme K`. -/
noncomputable def nodalPlaneCurveOrigin (K : Type u) [Field K] : nodalPlaneCurveScheme K :=
  (⟨RingHom.ker (nodalEvalZeroHom K),
    (RingHom.ker_isMaximal_of_surjective _ (surjective_nodalEvalZeroHom K)).isPrime⟩ :
    PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K))

/-- Definitional unfolding of `nodalPlaneCurveOrigin K`. -/
theorem nodalPlaneCurveOrigin_def (K : Type u) [Field K] :
    nodalPlaneCurveOrigin K =
      (⟨RingHom.ker (nodalEvalZeroHom K),
        (RingHom.ker_isMaximal_of_surjective _ (surjective_nodalEvalZeroHom K)).isPrime⟩ :
        PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K)) := rfl

/-- Membership in the maximal ideal of `nodalPlaneCurveOrigin K` is vanishing under
`nodalEvalZeroHom K`. -/
@[simp, grind =]
theorem mem_asIdeal_nodalPlaneCurveOrigin_iff {K : Type u} [Field K]
    (x : MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) :
    x ∈ (nodalPlaneCurveOrigin K).asIdeal ↔ nodalEvalZeroHom K x = 0 := Iff.rfl

private lemma eval_zero_nodalAxisRingHom_mk (K : Type u) [Field K] (j : Fin 2)
    (p : MvPolynomial (Fin 2) K) :
    (nodalAxisRingHom K j (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) p)).eval 0 =
      MvPolynomial.constantCoeff p := by
  refine MvPolynomial.induction_on
    (motive := fun r : MvPolynomial (Fin 2) K ↦
      (nodalAxisRingHom K j (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) r)).eval 0 =
        MvPolynomial.constantCoeff r) p
    (fun c ↦ by rw [nodalAxisRingHom_mk_C, Polynomial.eval_C, MvPolynomial.constantCoeff_C])
    (fun f g hf hg ↦ by rw [map_add, map_add, Polynomial.eval_add, map_add, hf, hg])
    fun f i _ ↦ ?_
  rw [map_mul, map_mul, Polynomial.eval_mul, nodalAxisRingHom_mk_X,
    map_mul MvPolynomial.constantCoeff, MvPolynomial.constantCoeff_X, mul_zero]
  by_cases hij : i = j <;> simp [hij]

/-- Each coordinate-axis closed immersion maps `affineLineOriginPoint K` to
`nodalPlaneCurveOrigin K`. -/
@[simp, grind =]
theorem nodalAxisImmersion_affineLineOriginPoint (K : Type u) [Field K] (j : Fin 2) :
    nodalAxisImmersion K j (affineLineOriginPoint K) = nodalPlaneCurveOrigin K := by
  apply PrimeSpectrum.ext; ext x; rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  exact Iff.of_eq (congrArg (· = 0) (eval_zero_nodalAxisRingHom_mk K j p))

private lemma asIdeal_nodalOrigin_le_of_mk_X_mem {K : Type u} [Field K]
    {q : nodalPlaneCurveScheme K}
    (hX0 : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 0) ∈ q.asIdeal)
    (hX1 : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 1) ∈ q.asIdeal) :
    q = nodalPlaneCurveOrigin K := by
  let q' : PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K) := q
  have hle : (nodalPlaneCurveOrigin K).asIdeal ≤ q'.asIdeal := fun x hx ↦ by
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [mem_asIdeal_nodalPlaneCurveOrigin_iff, nodalEvalZeroHom_mk] at hx
    suffices hp_sub : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) p -
        Ideal.Quotient.mk (nodalPlaneCurveIdeal K)
          (MvPolynomial.C (MvPolynomial.constantCoeff p)) ∈ q'.asIdeal by
      rwa [hx, map_zero, map_zero, sub_zero] at hp_sub
    refine MvPolynomial.induction_on
      (motive := fun r : MvPolynomial (Fin 2) K ↦
        Ideal.Quotient.mk (nodalPlaneCurveIdeal K) r -
          Ideal.Quotient.mk (nodalPlaneCurveIdeal K)
            (MvPolynomial.C (MvPolynomial.constantCoeff r)) ∈ q'.asIdeal) p
      (fun c ↦ by rw [MvPolynomial.constantCoeff_C, sub_self]; exact q'.asIdeal.zero_mem)
      (fun f g hf hg ↦ by convert q'.asIdeal.add_mem hf hg using 1; simp only [map_add]; ring)
      fun f i _ ↦ ?_
    rw [map_mul MvPolynomial.constantCoeff, MvPolynomial.constantCoeff_X, mul_zero, map_zero,
      map_zero, sub_zero, map_mul]
    fin_cases i
    · exact q'.asIdeal.mul_mem_left _ hX0
    · exact q'.asIdeal.mul_mem_left _ hX1
  exact PrimeSpectrum.ext ((RingHom.ker_isMaximal_of_surjective _
    (surjective_nodalEvalZeroHom K)).eq_of_le q'.isPrime.ne_top hle).symm

private lemma range_nodalAxisImmersion_inter (K : Type u) [Field K] :
    Set.range (nodalAxisImmersion K 0) ∩ Set.range (nodalAxisImmersion K 1) =
      {nodalPlaneCurveOrigin K} := by
  refine Subset.antisymm ?_ fun _ h ↦ ?_
  · rintro q ⟨⟨y₀, rfl⟩, ⟨y₁, hy₁⟩⟩
    have hX1 : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 1) ∈
        (nodalAxisImmersion K 0 y₀).asIdeal := by
      change nodalAxisRingHom K 0 (Ideal.Quotient.mk _ (MvPolynomial.X 1)) ∈ y₀.asIdeal
      simp [y₀.asIdeal.zero_mem]
    have hX0 : Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X 0) ∈
        (nodalAxisImmersion K 0 y₀).asIdeal := by
      rw [← hy₁]; change nodalAxisRingHom K 1 (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∈ y₁.asIdeal
      simp [y₁.asIdeal.zero_mem]
    exact mem_singleton_iff.mpr (asIdeal_nodalOrigin_le_of_mk_X_mem hX0 hX1)
  · rw [mem_singleton_iff] at h; subst h
    exact ⟨⟨affineLineOriginPoint K, nodalAxisImmersion_affineLineOriginPoint K 0⟩,
      ⟨affineLineOriginPoint K, nodalAxisImmersion_affineLineOriginPoint K 1⟩⟩

/-- Over any field $K$, the Zariski stalk of `nodalPlaneCurveScheme K` at `nodalPlaneCurveOrigin K`
is not a regular local ring. -/
theorem not_isRegularLocalRing_stalk_nodalPlaneCurveOrigin (K : Type u) [Field K] :
    ¬ IsRegularLocalRing ((nodalPlaneCurveScheme K).presheaf.stalk (nodalPlaneCurveOrigin K)) := by
  let B := MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K
  let q₀ : PrimeSpectrum B := nodalPlaneCurveOrigin K
  let p₀ : Ideal B := q₀.asIdeal
  have : p₀.IsPrime := q₀.isPrime
  let S := Localization.AtPrime p₀
  intro hreg
  have : IsRegularLocalRing ((structurePresheafInCommRingCat B).stalk q₀) := hreg
  have : IsDomain ((structurePresheafInCommRingCat B).stalk q₀) :=
    TauCeti.IsRegularLocalRing.isDomain
  let e : S ≃+* (structurePresheafInCommRingCat B).stalk q₀ :=
    (StructureSheaf.stalkIso B q₀).toRingEquiv
  have hkill : ∀ j : Fin 2, e (algebraMap B S (Ideal.Quotient.mk _ (MvPolynomial.X j))) ≠ 0 := by
    intro j hj0
    have hjS := e.injective (hj0.trans e.map_zero.symm)
    rcases (IsLocalization.map_eq_zero_iff p₀.primeCompl S _).mp hjS with ⟨⟨t, ht⟩, htx⟩
    rcases Ideal.Quotient.mk_surjective t with ⟨p, rfl⟩
    have h0 : (nodalAxisRingHom K j (Ideal.Quotient.mk _ p)).eval 0 ≠ 0 :=
      (eval_zero_nodalAxisRingHom_mk K j p).symm ▸ ht
    have hmul0 := congrArg (nodalAxisRingHom K j) htx
    simp only [map_mul, map_zero, nodalAxisRingHom_mk_X, ↓reduceIte] at hmul0
    exact h0 (by simp [(mul_eq_zero.mp hmul0).resolve_right Polynomial.X_ne_zero])
  have hprod : e (algebraMap B S (Ideal.Quotient.mk _ (MvPolynomial.X 0))) *
      e (algebraMap B S (Ideal.Quotient.mk _ (MvPolynomial.X 1))) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (X_zero_mul_X_one_mem_nodalPlaneCurveIdeal K),
      map_zero, map_zero]
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact hkill 0 h0
  · exact hkill 1 h1

private lemma isRegularRing_localization_away_nodalX (K : Type u) [Field K] (j : Fin 2) :
    IsRegularRing
      (Localization.Away (Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X j))) := by
  let B := MvPolynomial (Fin 2) K ⧸ nodalPlaneCurveIdeal K
  let xj : B := Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X j)
  have hf_eq : nodalAxisRingHom K j xj = Polynomial.X := by simp [xj]
  have : IsLocalization.Away (nodalAxisRingHom K j xj) (Localization.Away (Polynomial.X : K[X])) :=
    by rw [hf_eq]; infer_instance
  let φ := IsLocalization.Away.map (Localization.Away xj) (Localization.Away (Polynomial.X : K[X]))
    (nodalAxisRingHom K j) xj
  have hinj : Function.Injective φ :=
    (IsLocalization.Away.map_injective_iff _ _ _).mpr fun a ha ↦ ⟨1, by
      rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
      have hmul := sub_aeval_nodalAxisRingHom_induction j (fun u ↦ xj * u = 0) (mul_zero _)
        (fun u v hu hv ↦ by rw [mul_add, hu, hv, add_zero])
        (fun u hu ↦ by rw [← mul_assoc, hu, zero_mul])
        (fun u k hkj ↦ by
          have hprod : MvPolynomial.X j * MvPolynomial.X k ∈ nodalPlaneCurveIdeal K := by
            rw [nodalPlaneCurveIdeal_def, Ideal.mem_span_singleton]
            fin_cases j <;> fin_cases k
            · exact (hkj rfl).elim
            · exact ⟨1, (mul_one _).symm⟩
            · exact ⟨1, (mul_comm (MvPolynomial.X (1 : Fin 2))
                (MvPolynomial.X 0)).trans (mul_one _).symm⟩
            · exact (hkj rfl).elim
          calc xj * (u * Ideal.Quotient.mk _ (MvPolynomial.X k))
              = u * Ideal.Quotient.mk (nodalPlaneCurveIdeal K)
                  (MvPolynomial.X j * MvPolynomial.X k) := by rw [map_mul]; ring
            _ = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hprod, mul_zero]) p
      rw [ha, map_zero, map_zero, sub_zero] at hmul; simpa [xj] using hmul⟩
  have hsurj : Function.Surjective φ :=
    (IsLocalization.Away.map_surjective_iff _ _ _ _).mpr fun a ↦ by
      obtain ⟨b, hb⟩ := surjective_nodalAxisRingHom K j a; exact ⟨b, 0, by simpa using hb⟩
  exact IsRegularRing.of_ringEquiv (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Exact scheme-theoretic regular locus of `nodalPlaneCurveScheme K`:
`(nodalPlaneCurveScheme K).regularLocus = {nodalPlaneCurveOrigin K}ᶜ`. -/
theorem regularLocus_nodalPlaneCurveScheme (K : Type u) [Field K] :
    (nodalPlaneCurveScheme K).regularLocus = {nodalPlaneCurveOrigin K}ᶜ := by
  ext q; simp only [mem_compl_iff, mem_singleton_iff]
  refine ⟨fun hreg hq ↦ not_isRegularLocalRing_stalk_nodalPlaneCurveOrigin K
    (hq ▸ Scheme.mem_regularLocus.mp hreg), fun hne ↦ ?_⟩
  rw [Scheme.regularLocus_Spec]; by_contra hnotreg
  have hmemX : ∀ j : Fin 2,
      Ideal.Quotient.mk (nodalPlaneCurveIdeal K) (MvPolynomial.X j) ∈ q.asIdeal := fun j ↦ by
    by_contra hnotMem
    have := isRegularRing_localization_away_nodalX K j
    exact hnotreg (TauCeti.Excellence.basicOpen_subset_regularLocus_of_isRegularRing hnotMem)
  exact hne (asIdeal_nodalOrigin_le_of_mk_X_mem (hmemX 0) (hmemX 1))

/-- Two-stratum singular/regular Zariski decomposition of `nodalPlaneCurveScheme K` via
`Scheme.regularLocus`. -/
noncomputable def nodalPlaneCurveStrata (K : Type u) [Field K] :
    Bool → Set (nodalPlaneCurveScheme K)
  | false => {nodalPlaneCurveOrigin K}
  | true => (nodalPlaneCurveScheme K).regularLocus

/-- Definitional unfolding of `nodalPlaneCurveStrata K b`. -/
theorem nodalPlaneCurveStrata_def (K : Type u) [Field K] (b : Bool) :
    nodalPlaneCurveStrata K b =
      if b then (nodalPlaneCurveScheme K).regularLocus else {nodalPlaneCurveOrigin K} := by
  cases b <;> rfl

/-- The singular node stratum (`false`) of `nodalPlaneCurveStrata K`. -/
@[simp, grind =] theorem nodalPlaneCurveStrata_false (K : Type u) [Field K] :
    nodalPlaneCurveStrata K false = {nodalPlaneCurveOrigin K} := rfl

/-- The regular locus stratum (`true`) of `nodalPlaneCurveStrata K`. -/
@[simp, grind =] theorem nodalPlaneCurveStrata_true (K : Type u) [Field K] :
    nodalPlaneCurveStrata K true = (nodalPlaneCurveScheme K).regularLocus := rfl

private lemma closure_image_punctured_affineLine (K : Type u) [Field K] (j : Fin 2) :
    closure (nodalAxisImmersion K j '' ({affineLineOriginPoint K}ᶜ)) =
      Set.range (nodalAxisImmersion K j) := by
  have hclosed_pt := isClosed_singleton_affineLineOriginPoint K
  have hne := nonempty_compl_affineLineOriginPoint K
  have : IrreducibleSpace (Spec (.of K[X])) := PrimeSpectrum.irreducibleSpace (R := K[X])
  rw [(nodalAxisImmersion K j).isClosedEmbedding.closure_image_eq,
    (hclosed_pt.isOpen_compl.dense hne).closure_eq, image_univ]

/-- Over any field $K$, `nodalPlaneCurveStrata K` is a Zariski dimension-graded stratification of
`nodalPlaneCurveScheme K` with $d(\mathrm{false}) = 0$ and $d(\mathrm{true}) = 1$. -/
theorem isGradedStratification_nodalPlaneCurveStrata (K : Type u) [Field K] :
    (nodalPlaneCurveScheme K).IsGradedStratification (nodalPlaneCurveStrata K)
      (fun b ↦ if b then 1 else 0) := by
  have hclosed_orig : IsClosed ({nodalPlaneCurveOrigin K} : Set (nodalPlaneCurveScheme K)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (nodalPlaneCurveOrigin K)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (surjective_nodalEvalZeroHom K))
  have himg_sub : ∀ j : Fin 2,
      nodalAxisImmersion K j '' ({affineLineOriginPoint K}ᶜ) ⊆ {nodalPlaneCurveOrigin K}ᶜ := by
    rintro j _ ⟨y, hy, rfl⟩ hmem
    rw [mem_singleton_iff, ← nodalAxisImmersion_affineLineOriginPoint K j] at hmem
    exact hy (mem_singleton_iff.mpr ((nodalAxisImmersion K j).isClosedEmbedding.injective hmem))
  have hcl_true : closure (nodalPlaneCurveStrata K true) = univ :=
    Subset.antisymm (subset_univ _) <| by
      rw [← range_nodalAxisImmersion_union K, nodalPlaneCurveStrata_true,
        regularLocus_nodalPlaneCurveScheme]
      exact union_subset (closure_image_punctured_affineLine K 0 ▸ closure_mono (himg_sub 0))
        (closure_image_punctured_affineLine K 1 ▸ closure_mono (himg_sub 1))
  have hunion : (⋃ b, nodalPlaneCurveStrata K b) = univ := Set.ext fun x ↦ by
    simp only [mem_iUnion, Bool.exists_bool, nodalPlaneCurveStrata_false,
      nodalPlaneCurveStrata_true, regularLocus_nodalPlaneCurveScheme, mem_singleton_iff,
      mem_compl_iff, mem_univ, iff_true]
    exact em (x = nodalPlaneCurveOrigin K)
  refine ⟨hunion, fun b₁ b₂ hne ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun a b hab ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · rw [Function.onFun, nodalPlaneCurveStrata_false, nodalPlaneCurveStrata_true,
        regularLocus_nodalPlaneCurveScheme]; exact disjoint_compl_right
    · rw [Function.onFun, nodalPlaneCurveStrata_true, nodalPlaneCurveStrata_false,
        regularLocus_nodalPlaneCurveScheme]; exact disjoint_compl_left
    · exact (hne rfl).elim
  · cases b
    · exact singleton_nonempty _
    · obtain ⟨y, hy⟩ := nonempty_compl_affineLineOriginPoint K
      rw [nodalPlaneCurveStrata_true, regularLocus_nodalPlaneCurveScheme]
      exact ⟨nodalAxisImmersion K 0 y, himg_sub 0 ⟨y, hy, rfl⟩⟩
  · cases b
    · rw [nodalPlaneCurveStrata_false, hclosed_orig.closure_eq]; ext x; simp
    · rw [hcl_true, ← hunion]; ext x; simp [Bool.exists_bool]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      rw [nodalPlaneCurveStrata_false, hclosed_orig.closure_eq]
      exact topologicalKrullDim_singleton (nodalPlaneCurveOrigin K)
    · simp only [↓reduceIte, Nat.cast_one]; rw [hcl_true]
      exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.trans
        (topologicalKrullDim_nodalPlaneCurveScheme K)
  · cases a <;> cases b <;> first | decide | exact absurd hab (by decide)

/-- Poset indexing the three-stratum branch stratification of `nodalPlaneCurveScheme K`. -/
inductive NodalBranch : Type
  /-- The singular node $\{p_0\}$ ($\dim = 0$). -/
  | origin : NodalBranch
  /-- The punctured $X_0$-axis branch ($\dim = 1$). -/
  | branchZero : NodalBranch
  /-- The punctured $X_1$-axis branch ($\dim = 1$). -/
  | branchOne : NodalBranch
  deriving DecidableEq

/-- Finite enumeration of `NodalBranch`. -/
instance instFintypeNodalBranch : Fintype NodalBranch where
  elems := {.origin, .branchZero, .branchOne}
  complete x := by cases x <;> decide

/-- `NodalBranch` is nontrivial since `.origin ≠ .branchZero`. -/
instance instNontrivialNodalBranch : Nontrivial NodalBranch :=
  ⟨⟨.origin, .branchZero, by decide⟩⟩

/-- Expansion of a finite sum over `NodalBranch` into its three strata. -/
theorem NodalBranch.sum_univ {M : Type*} [AddCommMonoid M] (f : NodalBranch → M) :
    (∑ a : NodalBranch, f a) = f .origin + f .branchZero + f .branchOne := by
  change (∑ a ∈ ({.origin, .branchZero, .branchOne} : Finset NodalBranch), f a) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Dimension of each stratum in `NodalBranch`. -/
def NodalBranch.dim : NodalBranch → ℕ
  | .origin => 0
  | .branchZero => 1
  | .branchOne => 1

/-- Definitional unfolding of `NodalBranch.dim`. -/
theorem NodalBranch.dim_def (a : NodalBranch) :
    a.dim = match a with | .origin => 0 | .branchZero => 1 | .branchOne => 1 := rfl

/-- The singular node stratum `.origin` has dimension $0$. -/
@[simp, grind =] theorem NodalBranch.dim_origin : NodalBranch.origin.dim = 0 := rfl

/-- The punctured $X_0$-axis branch `.branchZero` has dimension $1$. -/
@[simp, grind =] theorem NodalBranch.dim_branchZero : NodalBranch.branchZero.dim = 1 := rfl

/-- The punctured $X_1$-axis branch `.branchOne` has dimension $1$. -/
@[simp, grind =] theorem NodalBranch.dim_branchOne : NodalBranch.branchOne.dim = 1 := rfl

/-- Specialization relation on `NodalBranch`. -/
def NodalBranch.leRel : NodalBranch → NodalBranch → Prop
  | .origin, _ => True
  | .branchZero, .branchZero => True
  | .branchOne, .branchOne => True
  | _, _ => False

/-- Partial order on `NodalBranch`. -/
instance instPartialOrderNodalBranch : PartialOrder NodalBranch where
  le := NodalBranch.leRel
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

/-- Kernel-reducible decidable `(· ≤ ·)` relation on `NodalBranch`. -/
@[instance_reducible]
def instDecidableLENodalBranch : DecidableRel ((· ≤ ·) : NodalBranch → NodalBranch → Prop)
  | .origin, _ => isTrue trivial
  | .branchZero, .branchZero => isTrue trivial
  | .branchOne, .branchOne => isTrue trivial
  | .branchZero, .origin | .branchZero, .branchOne
  | .branchOne, .origin | .branchOne, .branchZero => isFalse id

attribute [instance] instDecidableLENodalBranch

/-- Kernel-reducible decidable `(· < ·)` relation on `NodalBranch`. -/
@[instance_reducible]
def instDecidableLTNodalBranch : DecidableRel ((· < ·) : NodalBranch → NodalBranch → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

attribute [instance] instDecidableLTNodalBranch

/-- Three-stratum irreducible-branch decomposition of `nodalPlaneCurveScheme K`. -/
noncomputable def nodalBranchStrata (K : Type u) [Field K] :
    NodalBranch → Set (nodalPlaneCurveScheme K)
  | .origin => {nodalPlaneCurveOrigin K}
  | .branchZero => nodalAxisImmersion K 0 '' ({affineLineOriginPoint K}ᶜ)
  | .branchOne => nodalAxisImmersion K 1 '' ({affineLineOriginPoint K}ᶜ)

/-- Definitional unfolding of `nodalBranchStrata K a`. -/
theorem nodalBranchStrata_def (K : Type u) [Field K] (a : NodalBranch) :
    nodalBranchStrata K a =
      match a with
      | .origin => {nodalPlaneCurveOrigin K}
      | .branchZero => nodalAxisImmersion K 0 '' ({affineLineOriginPoint K}ᶜ)
      | .branchOne => nodalAxisImmersion K 1 '' ({affineLineOriginPoint K}ᶜ) := rfl

/-- The singular node stratum `.origin` of `nodalBranchStrata K`. -/
@[simp, grind =] theorem nodalBranchStrata_origin (K : Type u) [Field K] :
    nodalBranchStrata K .origin = {nodalPlaneCurveOrigin K} := rfl

/-- The punctured $X_0$-axis stratum `.branchZero` of `nodalBranchStrata K`. -/
@[simp, grind =] theorem nodalBranchStrata_branchZero (K : Type u) [Field K] :
    nodalBranchStrata K .branchZero = nodalAxisImmersion K 0 '' ({affineLineOriginPoint K}ᶜ) := rfl

/-- The punctured $X_1$-axis stratum `.branchOne` of `nodalBranchStrata K`. -/
@[simp, grind =] theorem nodalBranchStrata_branchOne (K : Type u) [Field K] :
    nodalBranchStrata K .branchOne = nodalAxisImmersion K 1 '' ({affineLineOriginPoint K}ᶜ) := rfl

private lemma image_punctured_affineLine_eq_range_sdiff (K : Type u) [Field K] (j : Fin 2) :
    nodalAxisImmersion K j '' ({affineLineOriginPoint K}ᶜ) =
      Set.range (nodalAxisImmersion K j) \ {nodalPlaneCurveOrigin K} := by
  ext x; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_sdiff, mem_range]
  refine ⟨?_, fun ⟨⟨y, hyx⟩, hne⟩ ↦
    ⟨y, fun hy ↦ hne (hyx.symm.trans (hy ▸ nodalAxisImmersion_affineLineOriginPoint K j)), hyx⟩⟩
  rintro ⟨y, hy, rfl⟩
  refine ⟨⟨y, rfl⟩, fun heq ↦ hy ?_⟩
  rw [← nodalAxisImmersion_affineLineOriginPoint K j] at heq
  exact (nodalAxisImmersion K j).isClosedEmbedding.injective heq

/-- Over any field $K$, `nodalBranchStrata K` is a Zariski dimension-graded stratification of
`nodalPlaneCurveScheme K` into irreducible strata. -/
theorem isGradedStratification_nodalBranchStrata (K : Type u) [Field K] :
    (nodalPlaneCurveScheme K).IsGradedStratification (nodalBranchStrata K) NodalBranch.dim := by
  have hclosed_orig : IsClosed ({nodalPlaneCurveOrigin K} : Set (nodalPlaneCurveScheme K)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (nodalPlaneCurveOrigin K)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (surjective_nodalEvalZeroHom K))
  have hclosed_pt := isClosed_singleton_affineLineOriginPoint K
  have hne_open := nonempty_compl_affineLineOriginPoint K
  have : IrreducibleSpace (Spec (.of K[X])) := PrimeSpectrum.irreducibleSpace (R := K[X])
  have hirr_open := isIrreducible_of_isOpen_nonempty hclosed_pt.isOpen_compl hne_open
  refine Scheme.IsGradedStratification.of_isIrreducible ?_ ?_ ?_ ?_ ?_
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx0 : x = nodalPlaneCurveOrigin K
    · exact ⟨.origin, by simp [hx0]⟩
    · rcases (range_nodalAxisImmersion_union K).symm ▸ mem_univ x with hx_r0 | hx_r1
      · refine ⟨.branchZero, ?_⟩
        rw [nodalBranchStrata_branchZero, image_punctured_affineLine_eq_range_sdiff]
        exact ⟨hx_r0, hx0⟩
      · refine ⟨.branchOne, ?_⟩
        rw [nodalBranchStrata_branchOne, image_punctured_affineLine_eq_range_sdiff]
        exact ⟨hx_r1, hx0⟩
  · intro a b hab; rw [Function.onFun, disjoint_left]; intro x hxa hxb
    have hdisj_br : ∀ i j : Fin 2, i ≠ j →
        x ∈ nodalAxisImmersion K i '' ({affineLineOriginPoint K}ᶜ) →
        x ∈ nodalAxisImmersion K j '' ({affineLineOriginPoint K}ᶜ) → False := by
      intro i j hij hxi hxj; rw [image_punctured_affineLine_eq_range_sdiff] at hxi hxj
      have hx_int : x ∈ Set.range (nodalAxisImmersion K 0) ∩ Set.range (nodalAxisImmersion K 1) :=
        by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact ⟨hxi.1, hxj.1⟩ |
          exact ⟨hxj.1, hxi.1⟩
      rw [range_nodalAxisImmersion_inter K] at hx_int; exact hxi.2 hx_int
    cases a <;> cases b
    · exact hab rfl
    · rw [nodalBranchStrata_branchZero, image_punctured_affineLine_eq_range_sdiff] at hxb
      exact hxb.2 hxa
    · rw [nodalBranchStrata_branchOne, image_punctured_affineLine_eq_range_sdiff] at hxb
      exact hxb.2 hxa
    · rw [nodalBranchStrata_branchZero, image_punctured_affineLine_eq_range_sdiff] at hxa
      exact hxa.2 hxb
    · exact hab rfl
    · exact hdisj_br 0 1 (by decide) hxa hxb
    · rw [nodalBranchStrata_branchOne, image_punctured_affineLine_eq_range_sdiff] at hxa
      exact hxa.2 hxb
    · exact hdisj_br 1 0 (by decide) hxa hxb
    · exact hab rfl
  · intro a; cases a
    · exact isIrreducible_singleton
    · exact hirr_open.image _ (nodalAxisImmersion K 0).continuous.continuousOn
    · exact hirr_open.image _ (nodalAxisImmersion K 1).continuous.continuousOn
  · intro b
    have hbranch_cl : ∀ (j : Fin 2) (br : NodalBranch),
        (∀ a : NodalBranch, a ≤ br ↔ a = .origin ∨ a = br) →
        nodalBranchStrata K br = nodalAxisImmersion K j '' ({affineLineOriginPoint K}ᶜ) →
        closure (nodalBranchStrata K br) = ⋃ a ≤ br, nodalBranchStrata K a := by
      intro j br hle hbr; rw [hbr, closure_image_punctured_affineLine]
      ext x; simp only [mem_iUnion, hle]; refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hx0 : x = nodalPlaneCurveOrigin K
        · exact ⟨.origin, Or.inl rfl, hx0⟩
        · refine ⟨br, Or.inr rfl, ?_⟩
          rw [hbr, image_punctured_affineLine_eq_range_sdiff]; exact ⟨hx, hx0⟩
      · rintro ⟨a, rfl | rfl, hxa⟩
        · rw [nodalBranchStrata_origin, mem_singleton_iff] at hxa
          rw [hxa, ← nodalAxisImmersion_affineLineOriginPoint K j]; exact mem_range_self _
        · rw [hbr, image_punctured_affineLine_eq_range_sdiff] at hxa; exact hxa.1
    cases b
    · rw [nodalBranchStrata_origin, hclosed_orig.closure_eq]; ext x
      simp only [mem_singleton_iff, mem_iUnion]
      refine ⟨fun hx ↦ ⟨.origin, le_rfl, hx⟩, fun ⟨a, ha, hxa⟩ ↦ ?_⟩
      cases a <;> first | exact hxa | exact False.elim ha
    · exact hbranch_cl 0 .branchZero (fun a ↦ by cases a <;> decide) rfl
    · exact hbranch_cl 1 .branchOne (fun a ↦ by cases a <;> decide) rfl
  · intro a; cases a
    · simp only [NodalBranch.dim_origin, Nat.cast_zero]
      rw [nodalBranchStrata_origin, hclosed_orig.closure_eq]
      exact topologicalKrullDim_singleton (nodalPlaneCurveOrigin K)
    · simp only [NodalBranch.dim_branchZero, Nat.cast_one]
      rw [nodalBranchStrata_branchZero, closure_image_punctured_affineLine]
      exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
        (nodalAxisImmersion K 0)).trans (topologicalKrullDim_spec_polynomial K)
    · simp only [NodalBranch.dim_branchOne, Nat.cast_one]
      rw [nodalBranchStrata_branchOne, closure_image_punctured_affineLine]
      exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
        (nodalAxisImmersion K 1)).trans (topologicalKrullDim_spec_polynomial K)

end AlgebraicGeometry

end NodalCurveStratification
