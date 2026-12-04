module

public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

/-!
# Subprincipal Symbols, Cotangent Poisson Brackets, and Composition Laws

This module develops the intrinsic subprincipal calculus of classical (one-step polyhomogeneous)
pseudodifferential symbols on Euclidean phase space `CoordinateSpace n × CoordinateSpace n`:
commutativity of second spatial and frequency partial derivatives on general homogeneous symbols,
the operator-valued cotangent Poisson bracket `{p, q}` of homogeneous symbols, the
divergence-corrected subprincipal symbol
`σ^sub(a) = a_{m - 1} + (i / 2) ∑ⱼ ∂_{xⱼ} ∂_{ξⱼ} a_m`
of a classical symbol `a ∈ S^m_cl`, its behavior under single-term quantization, order inclusions,
and smoothing perturbations, the Duistermaat–Hörmander noncommutative subprincipal composition
formula for `a # b`, its commutator specializations, and concrete nontriviality and vanishing
witnesses on `CoordinateSpace 1`.

## Main declarations

- `TauCeti.HomogeneousSymbol.spatialDeriv_spatialDeriv_comm`,
  `TauCeti.HomogeneousSymbol.frequencyDeriv_frequencyDeriv_comm`,
  `TauCeti.HomogeneousSymbol.spatialDeriv_frequencyDeriv_comm`: symmetry of second spatial,
  frequency, and mixed directional derivatives on homogeneous symbols over general normed spaces.
- `TauCeti.HomogeneousSymbol.poissonBracket`: operator-valued cotangent Poisson bracket
  `{p, q}` of homogeneous symbols of degrees `m'` and `m`, producing a homogeneous symbol of degree
  `m' + m - 1`, together with `ℂ`-bilinearity, degree-transport compatibility, and skew-symmetry
  under commuting first partial derivatives (`poissonBracket_swap_of_comm`,
  `poissonBracket_swap_scalar`, `poissonBracket_self_scalar`).
- `TauCeti.ClassicalSymbol.subprincipal`, `TauCeti.ClassicalSymbol.subprincipalLinearMap`: the
  Duistermaat–Hörmander subprincipal symbol of a classical symbol of order `m` as a homogeneous
  symbol of degree `m - 1` and bundled `ℂ`-linear map, together with single-term evaluation
  (`subprincipal_ofHomogeneous`, `subprincipal_ofHomogeneous_eq_zero_of_spatialDeriv_eq_zero`),
  order-inclusion laws (`subprincipal_inclusion_zero`, `subprincipal_inclusion_one`,
  `subprincipal_inclusion_of_two_le`), and smoothing vanishing
  (`subprincipal_eq_zero_of_isSmoothing`, `subprincipal_ofIsSmoothing`).
- `TauCeti.ClassicalSymbol.subprincipal_sharp`,
  `TauCeti.ClassicalSymbol.subprincipal_sharpCommutator`,
  `TauCeti.ClassicalSymbol.subprincipal_sharpCommutator_of_comm`,
  `TauCeti.ClassicalSymbol.subprincipal_sharpCommutator_scalar`: the Duistermaat–Hörmander
  subprincipal composition law
  `σ^sub(a # b) = σ(a) ∘ σ^sub(b) + σ^sub(a) ∘ σ(b) - (i / 2) {σ(a), σ(b)}`
  and its operator-valued and scalar commutator specializations.
- `TauCeti.ClassicalSymbol.exists_subprincipal_ne_zero`,
  `TauCeti.ClassicalSymbol.exists_ne_zero_and_subprincipal_eq_zero`: concrete scalar classical
  symbols of order `1` in dimension `1` witnessing both nonvanishing and nontrivial vanishing of
  the subprincipal symbol.
-/

public section

noncomputable section

open Filter Topology Finset
open scoped ContDiff

namespace TauCeti

private theorem continuousLinearMap_comm_scalar (S T : ℂ →L[ℂ] ℂ) : S.comp T = T.comp S := by
  have h (f : ℂ →L[ℂ] ℂ) (z : ℂ) : f z = z * f 1 := by simpa using f.map_smul z 1
  ext1
  simp only [ContinuousLinearMap.comp_apply]
  rw [h S, h T (S 1), mul_comm]

namespace HomogeneousSymbol

/-! ### Symmetry of Second Mixed Partial Derivatives -/

section MixedDerivComm

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}

private theorem fderiv_fderiv_coefficient_comm (p : HomogeneousSymbol X E V W m) {z : X × E}
    (hz : z.2 ≠ 0) (q₁ q₂ : X × E) :
    fderiv ℝ (fun y ↦ fderiv ℝ p.coefficient y q₂) z q₁ =
      fderiv ℝ (fun y ↦ fderiv ℝ p.coefficient y q₁) z q₂ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ p.coefficient) z :=
    ((p.contDiffAt_coefficient hz).fderiv_right (by simp)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hdf (differentiableAt_const q₂),
    fderiv_clm_apply hdf (differentiableAt_const q₁)]
  simpa using ((p.contDiffAt_coefficient hz).isSymmSndFDerivAt (by simp)).eq q₁ q₂

private theorem coefficient_spatialDeriv_eventuallyEq (p : HomogeneousSymbol X E V W m) (v : X)
    {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (p.spatialDeriv v).coefficient =ᶠ[𝓝 (x, ξ)] fun y ↦ fderiv ℝ p.coefficient y (v, 0) := by
  filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds hξ] with ⟨y, η⟩ _
  exact coefficient_spatialDeriv_eq_fderiv p v

private theorem coefficient_frequencyDeriv_eventuallyEq (p : HomogeneousSymbol X E V W m) (w : E)
    {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (p.frequencyDeriv w).coefficient =ᶠ[𝓝 (x, ξ)] fun y ↦ fderiv ℝ p.coefficient y (0, w) := by
  filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds hξ] with ⟨y, η⟩ hη
  exact coefficient_frequencyDeriv_eq_fderiv p w hη

/-- Spatial directional derivatives of a homogeneous symbol commute for arbitrary directions in
normed spaces. -/
theorem spatialDeriv_spatialDeriv_comm (p : HomogeneousSymbol X E V W m) (v v' : X) :
    (p.spatialDeriv v').spatialDeriv v = (p.spatialDeriv v).spatialDeriv v' :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_spatialDeriv_eq_fderiv, coefficient_spatialDeriv_eq_fderiv,
      (coefficient_spatialDeriv_eventuallyEq p v' hξ).fderiv_eq,
      (coefficient_spatialDeriv_eventuallyEq p v hξ).fderiv_eq]
    exact fderiv_fderiv_coefficient_comm p hξ (v, 0) (v', 0)

/-- Frequency directional derivatives of a homogeneous symbol commute for arbitrary directions in
normed spaces. -/
theorem frequencyDeriv_frequencyDeriv_comm (p : HomogeneousSymbol X E V W m) (w w' : E) :
    (p.frequencyDeriv w').frequencyDeriv w = (p.frequencyDeriv w).frequencyDeriv w' :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
      (coefficient_frequencyDeriv_eventuallyEq p w' hξ).fderiv_eq,
      (coefficient_frequencyDeriv_eventuallyEq p w hξ).fderiv_eq]
    exact fderiv_fderiv_coefficient_comm p hξ (0, w) (0, w')

/-- Spatial and frequency directional derivatives of a homogeneous symbol commute for arbitrary
directions in normed spaces. -/
theorem spatialDeriv_frequencyDeriv_comm (p : HomogeneousSymbol X E V W m) (v : X) (w : E) :
    (p.frequencyDeriv w).spatialDeriv v = (p.spatialDeriv v).frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_spatialDeriv_eq_fderiv, coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
      (coefficient_frequencyDeriv_eventuallyEq p w hξ).fderiv_eq,
      (coefficient_spatialDeriv_eventuallyEq p v hξ).fderiv_eq]
    exact fderiv_fderiv_coefficient_comm p hξ (v, 0) (0, w)

/-- Mixed spatial-frequency Leibniz rule for the pointwise composition of homogeneous symbols. -/
theorem spatialDeriv_frequencyDeriv_comp (p : HomogeneousSymbol X E W U m')
    (q : HomogeneousSymbol X E V W m) (v : X) (w : E) :
    ((p.comp q).frequencyDeriv w).spatialDeriv v =
      (((p.frequencyDeriv w).spatialDeriv v).comp q).castDegree (by ring) +
        ((p.frequencyDeriv w).comp (q.spatialDeriv v)).castDegree (by ring) +
        ((p.spatialDeriv v).comp (q.frequencyDeriv w)).castDegree (by ring) +
        (p.comp ((q.frequencyDeriv w).spatialDeriv v)).castDegree (by ring) := by
  rw [frequencyDeriv_comp, add_spatialDeriv, spatialDeriv_castDegree, spatialDeriv_castDegree,
    spatialDeriv_comp, spatialDeriv_comp, castDegree_add, castDegree_add]
  ext1
  funext z
  simp only [coefficient_add, Pi.add_apply, coefficient_castDegree]
  abel

end MixedDerivComm

/-! ### Operator-Valued Cotangent Poisson Bracket -/

section PoissonBracket

variable {n : ℕ} {m m' : ℝ}
  {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The operator-valued cotangent Poisson bracket
`{p, q} = ∑ⱼ ((∂_{ξⱼ} p) ∘ (∂_{xⱼ} q) - (∂_{xⱼ} p) ∘ (∂_{ξⱼ} q))`
of homogeneous symbols `p` of degree `m'` and `q` of degree `m` on `CoordinateSpace n`, yielding a
homogeneous symbol of degree `m' + m - 1`. -/
def poissonBracket (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V U (m' + m - 1) :=
  ∑ j : Fin n,
    (((p.frequencyDeriv (EuclideanSpace.single j 1)).comp
        (q.spatialDeriv (EuclideanSpace.single j 1))).castDegree (by ring) -
      ((p.spatialDeriv (EuclideanSpace.single j 1)).comp
        (q.frequencyDeriv (EuclideanSpace.single j 1))).castDegree (by ring))

/-- Definitional unfolding of `HomogeneousSymbol.poissonBracket` as the coordinate sum
`∑ j, (∂_{ξ_j} p ∘ ∂_{x_j} q - ∂_{x_j} p ∘ ∂_{ξ_j} q)`. -/
theorem poissonBracket_def (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p q =
      ∑ j : Fin n,
        (((p.frequencyDeriv (EuclideanSpace.single j 1)).comp
            (q.spatialDeriv (EuclideanSpace.single j 1))).castDegree (by ring) -
          ((p.spatialDeriv (EuclideanSpace.single j 1)).comp
            (q.frequencyDeriv (EuclideanSpace.single j 1))).castDegree (by ring)) := by
  rw [poissonBracket]

/-- Pointwise evaluation of the cotangent Poisson bracket `poissonBracket p q` at `(x, ξ)`. -/
@[simp, grind =]
theorem coefficient_poissonBracket
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    (z : CoordinateSpace n × CoordinateSpace n) :
    (poissonBracket p q).coefficient z =
      ∑ j : Fin n,
        (((p.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((q.spatialDeriv (EuclideanSpace.single j 1)).coefficient z) -
          ((p.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
            ((q.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z)) := by
  simp [poissonBracket_def]

/-- The cotangent Poisson bracket vanishes when its left argument is `0`. -/
@[simp]
theorem zero_poissonBracket
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (0 : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m') q =
      0 := by
  ext1; funext z; simp

/-- The cotangent Poisson bracket vanishes when its right argument is `0`. -/
@[simp]
theorem poissonBracket_zero (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m') :
    poissonBracket p (0 : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) = 0 := by
  ext1; funext z; simp

/-- Left additivity of the cotangent Poisson bracket. -/
@[simp]
theorem add_poissonBracket
    (p₁ p₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (p₁ + p₂) q = poissonBracket p₁ q + poissonBracket p₂ q := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_add, Pi.add_apply, add_frequencyDeriv,
    add_spatialDeriv, ContinuousLinearMap.add_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  abel

/-- Right additivity of the cotangent Poisson bracket. -/
@[simp]
theorem poissonBracket_add
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q₁ q₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p (q₁ + q₂) = poissonBracket p q₁ + poissonBracket p q₂ := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_add, Pi.add_apply, add_spatialDeriv,
    add_frequencyDeriv, ContinuousLinearMap.comp_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  abel

/-- Negating the left argument negates the cotangent Poisson bracket. -/
@[simp]
theorem neg_poissonBracket
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (-p) q = -poissonBracket p q := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_neg, Pi.neg_apply, neg_frequencyDeriv,
    neg_spatialDeriv, ContinuousLinearMap.neg_comp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  abel

/-- Negating the right argument negates the cotangent Poisson bracket. -/
@[simp]
theorem poissonBracket_neg
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p (-q) = -poissonBracket p q := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_neg, Pi.neg_apply, neg_spatialDeriv,
    neg_frequencyDeriv, ContinuousLinearMap.comp_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  abel

/-- Left compatibility of the cotangent Poisson bracket with subtraction. -/
@[simp]
theorem sub_poissonBracket
    (p₁ p₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (p₁ - p₂) q = poissonBracket p₁ q - poissonBracket p₂ q := by
  rw [sub_eq_add_neg (a := p₁), add_poissonBracket, neg_poissonBracket, ← sub_eq_add_neg]

/-- Right compatibility of the cotangent Poisson bracket with subtraction. -/
@[simp]
theorem poissonBracket_sub
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q₁ q₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p (q₁ - q₂) = poissonBracket p q₁ - poissonBracket p q₂ := by
  rw [sub_eq_add_neg (a := q₁), poissonBracket_add, poissonBracket_neg, ← sub_eq_add_neg]

/-- Left `ℂ`-homogeneity of the cotangent Poisson bracket. -/
@[simp]
theorem smul_poissonBracket (c : ℂ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (c • p) q = c • poissonBracket p q := by
  ext1
  funext z
  simp [smul_sub, Finset.smul_sum]

/-- Right `ℂ`-homogeneity of the cotangent Poisson bracket. -/
@[simp]
theorem poissonBracket_smul (c : ℂ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p (c • q) = c • poissonBracket p q := by
  ext1
  funext z
  simp [smul_sub, Finset.smul_sum]

/-- Degree transport in the left argument commutes with `HomogeneousSymbol.poissonBracket`. -/
@[simp]
theorem poissonBracket_castDegree_left {m'' : ℝ} (h : m' = m'')
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket (p.castDegree h) q = (poissonBracket p q).castDegree (by rw [h]) := by
  ext1
  funext z
  simp

/-- Degree transport in the right argument commutes with `HomogeneousSymbol.poissonBracket`. -/
@[simp]
theorem poissonBracket_castDegree_right {m'' : ℝ} (h : m = m'')
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    poissonBracket p (q.castDegree h) = (poissonBracket p q).castDegree (by rw [h]) := by
  ext1
  funext z
  simp

/-- When the coordinate first partial derivatives of `p` and `q` commute pointwise as endomorphisms
of `V`, the cotangent Poisson bracket is antisymmetric up to canonical degree transport. -/
theorem poissonBracket_swap_of_comm
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V m)
    (h₁ : ∀ (j : Fin n) z,
      ((q.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((p.spatialDeriv (EuclideanSpace.single j 1)).coefficient z) =
        ((p.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((q.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z))
    (h₂ : ∀ (j : Fin n) z,
      ((q.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((p.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z) =
        ((p.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((q.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) :
    poissonBracket q p = -(poissonBracket p q).castDegree (by ring) := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_neg, coefficient_castDegree, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h₁ j z, h₂ j z, neg_sub]

/-- For scalar homogeneous symbols (`V = ℂ`), the cotangent Poisson bracket is unconditionally
antisymmetric up to canonical degree transport. -/
theorem poissonBracket_swap_scalar
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ m')
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ m) :
    poissonBracket q p = -(poissonBracket p q).castDegree (by ring) :=
  poissonBracket_swap_of_comm p q
    (fun _ _ ↦ continuousLinearMap_comm_scalar _ _)
    (fun _ _ ↦ continuousLinearMap_comm_scalar _ _)

/-- For a scalar homogeneous symbol (`V = ℂ`), the cotangent Poisson bracket `{p, p}` vanishes. -/
@[simp]
theorem poissonBracket_self_scalar
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ m) :
    poissonBracket p p = 0 := by
  ext1
  funext z
  simp only [coefficient_poissonBracket, coefficient_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [continuousLinearMap_comm_scalar
    ((p.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z)
    ((p.spatialDeriv (EuclideanSpace.single j 1)).coefficient z), sub_self]

end PoissonBracket

end HomogeneousSymbol

/-! ### Subprincipal Symbol of a Classical Symbol -/

namespace ClassicalSymbol

section SubprincipalBasic

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

/-- The Duistermaat–Hörmander subprincipal symbol
`σ^sub(a) = a_{m - 1} + (i / 2) ∑ⱼ ∂_{xⱼ} ∂_{ξⱼ} a_m`
of a classical symbol `a` of order `m` on `CoordinateSpace n`, as a homogeneous symbol of degree
`m - 1`. -/
def subprincipal (a : ClassicalSymbol n V W m) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - 1) :=
  (a.term 1).castDegree (by simp) +
    ((Complex.I / 2 : ℂ) •
      ∑ j : Fin n,
        (a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
          (EuclideanSpace.single j 1))

/-- Definitional unfolding of `ClassicalSymbol.subprincipal` as
`a_{m - 1} + (i / 2) ∑_j ∂_{x_j} ∂_{ξ_j} a_m`. -/
theorem subprincipal_def (a : ClassicalSymbol n V W m) :
    a.subprincipal =
      (a.term 1).castDegree (by simp) +
        ((Complex.I / 2 : ℂ) •
          ∑ j : Fin n,
            (a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
              (EuclideanSpace.single j 1)) := by
  rw [subprincipal]

/-- Pointwise evaluation of the subprincipal symbol `a.subprincipal` at `(x, ξ)`. -/
@[simp, grind =]
theorem coefficient_subprincipal (a : ClassicalSymbol n V W m)
    (z : CoordinateSpace n × CoordinateSpace n) :
    a.subprincipal.coefficient z =
      (a.term 1).coefficient z +
        (Complex.I / 2 : ℂ) •
          ∑ j : Fin n,
            ((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
              (EuclideanSpace.single j 1)).coefficient z := by
  simp [subprincipal_def]

/-- The subprincipal symbol of the zero classical symbol vanishes. -/
@[simp]
theorem subprincipal_zero : (0 : ClassicalSymbol n V W m).subprincipal = 0 := by
  simp [subprincipal_def]

/-- Additivity of `ClassicalSymbol.subprincipal`. -/
@[simp]
theorem subprincipal_add (a b : ClassicalSymbol n V W m) :
    (a + b).subprincipal = a.subprincipal + b.subprincipal := by
  simp only [subprincipal_def, term_add, HomogeneousSymbol.castDegree_add, principal_add,
    HomogeneousSymbol.add_frequencyDeriv, HomogeneousSymbol.add_spatialDeriv,
    Finset.sum_add_distrib, smul_add]
  abel

/-- `ℂ`-homogeneity of `ClassicalSymbol.subprincipal`. -/
@[simp]
theorem subprincipal_smul (c : ℂ) (a : ClassicalSymbol n V W m) :
    (c • a).subprincipal = c • a.subprincipal := by
  simp only [subprincipal_def, term_smul, HomogeneousSymbol.castDegree_smul, principal_smul,
    HomogeneousSymbol.smul_frequencyDeriv, HomogeneousSymbol.smul_spatialDeriv, ← Finset.smul_sum,
    smul_add, smul_comm (Complex.I / 2 : ℂ) c]

/-- Negation compatibility of `ClassicalSymbol.subprincipal`. -/
@[simp]
theorem subprincipal_neg (a : ClassicalSymbol n V W m) :
    (-a).subprincipal = -a.subprincipal := by
  simpa using subprincipal_smul (-1 : ℂ) a

/-- Subtraction compatibility of `ClassicalSymbol.subprincipal`. -/
@[simp]
theorem subprincipal_sub (a b : ClassicalSymbol n V W m) :
    (a - b).subprincipal = a.subprincipal - b.subprincipal := by
  rw [sub_eq_add_neg (a := a), subprincipal_add, subprincipal_neg, ← sub_eq_add_neg]

variable (n V W m) in
/-- The subprincipal symbol as a `ℂ`-linear map from classical symbols of order `m` to homogeneous
symbols of degree `m - 1`. -/
def subprincipalLinearMap :
    ClassicalSymbol n V W m →ₗ[ℂ]
      HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - 1) where
  toFun := subprincipal
  map_add' := subprincipal_add
  map_smul' := subprincipal_smul

/-- Evaluation of `ClassicalSymbol.subprincipalLinearMap` on a classical symbol `a`. -/
@[simp]
theorem subprincipalLinearMap_apply (a : ClassicalSymbol n V W m) :
    subprincipalLinearMap n V W m a = a.subprincipal :=
  (rfl)

/-- The subprincipal symbol of a single cut-off homogeneous term `χ(ξ) p(x, ξ)` equals the
half-divergence `(i / 2) ∑ⱼ ∂_{xⱼ} ∂_{ξⱼ} p`. -/
@[simp]
theorem subprincipal_ofHomogeneous (χ : FrequencyCutoff (CoordinateSpace n))
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    (ofHomogeneous χ p).subprincipal =
      (Complex.I / 2 : ℂ) •
        ∑ j : Fin n,
          (p.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
            (EuclideanSpace.single j 1) := by
  simp [subprincipal_def]

/-- If a homogeneous symbol `p` is independent of the spatial coordinates (`∂_{xⱼ} p = 0` for
every coordinate `j`), then its cut-off quantization `χ(ξ) p(x, ξ)` has vanishing subprincipal
symbol. -/
theorem subprincipal_ofHomogeneous_eq_zero_of_spatialDeriv_eq_zero
    (χ : FrequencyCutoff (CoordinateSpace n))
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    (hp : ∀ j : Fin n, p.spatialDeriv (EuclideanSpace.single j 1) = 0) :
    (ofHomogeneous χ p).subprincipal = 0 := by
  rw [subprincipal_ofHomogeneous]
  suffices ∑ j : Fin n,
      (p.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
        (EuclideanSpace.single j 1) = 0 by
    rw [this, smul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [HomogeneousSymbol.spatialDeriv_frequencyDeriv_comm, hp j,
    HomogeneousSymbol.zero_frequencyDeriv]

/-- Order inclusion with step `k = 0` preserves the subprincipal symbol up to canonical degree
transport. -/
@[simp]
theorem subprincipal_inclusion_zero (hk : m' = m - (0 : ℕ)) (b : ClassicalSymbol n V W m') :
    (inclusion 0 hk b).subprincipal = b.subprincipal.castDegree (by rw [hk]; simp) := by
  have h0 : (inclusion 0 hk b).principal = b.principal.castDegree (by rw [hk]; simp) := by
    ext1; simp
  ext1
  funext z
  simp [h0]

/-- Order inclusion with step `k = 1` sends the subprincipal symbol to the principal symbol of the
lower-order classical symbol. -/
@[simp]
theorem subprincipal_inclusion_one (hk : m' = m - (1 : ℕ)) (b : ClassicalSymbol n V W m') :
    (inclusion 1 hk b).subprincipal = b.principal.castDegree (by rw [hk]; simp) := by
  have h1 : (inclusion 1 hk b).term 1 = (b.term 0).castDegree (by rw [hk]; simp) := by
    simpa using term_inclusion_add (n := n) (V := V) (W := W) 1 hk b 0
  have h0 : (inclusion 1 hk b).principal = 0 := principal_inclusion_succ b 0 hk
  simp [subprincipal_def, h1, h0, principal_def]

/-- Order inclusion with step `k ≥ 2` annihilates the subprincipal symbol. -/
@[simp]
theorem subprincipal_inclusion_of_two_le {k : ℕ} (hk2 : 2 ≤ k) (hk : m' = m - k)
    (b : ClassicalSymbol n V W m') :
    (inclusion k hk b).subprincipal = 0 := by
  have h0 : (inclusion k hk b).principal = 0 := by
    ext1
    rw [coefficient_principal, term_inclusion_of_lt k hk b (by omega)]
    rfl
  have h1 : (inclusion k hk b).term 1 = 0 := term_inclusion_of_lt k hk b (by omega)
  simp [subprincipal_def, h0, h1]

/-- Any classical symbol whose full symbol is smoothing has vanishing subprincipal symbol. -/
theorem subprincipal_eq_zero_of_isSmoothing {a : ClassicalSymbol n V W m}
    (ha : a.toSymbol.IsSmoothing) : a.subprincipal = 0 := by
  have hterms := (isSmoothing_toSymbol_iff a).1 ha
  have h0 : a.principal = 0 := by rw [principal_def, hterms 0, HomogeneousSymbol.castDegree_zero]
  rw [subprincipal_def, hterms 1, h0]
  simp

/-- The classical lift of a smoothing symbol has vanishing subprincipal symbol. -/
@[simp]
theorem subprincipal_ofIsSmoothing (a : Symbol n V W m) (ha : a.IsSmoothing) :
    (ofIsSmoothing a ha).subprincipal = 0 :=
  subprincipal_eq_zero_of_isSmoothing (by simpa using ha)

end SubprincipalBasic

/-! ### Duistermaat–Hörmander Subprincipal Composition and Commutator Laws -/

section SubprincipalSharp

variable {n : ℕ} {m m' : ℝ}
  {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- **Duistermaat–Hörmander subprincipal composition law.** For operator-valued classical symbols
`a` of order `m'` and `b` of order `m` (with `W, U` complete and `b` compactly spatially
supported), the subprincipal symbol of the composition `a # b` is
`σ(a) ∘ σ^sub(b) + σ^sub(a) ∘ σ(b) - (i / 2) {σ(a), σ(b)}`. -/
theorem subprincipal_sharp [CompleteSpace W] [CompleteSpace U]
    (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
    (hb : b.toSymbol.HasCompactSpatialSupport) :
    (a.sharp b hb).subprincipal =
      (a.principal.comp b.subprincipal).castDegree (by ring) +
        (a.subprincipal.comp b.principal).castDegree (by ring) -
        ((Complex.I / 2 : ℂ) • HomogeneousSymbol.poissonBracket a.principal b.principal) := by
  ext1
  funext z
  rw [coefficient_subprincipal, coefficient_term_one_sharp, principal_sharp]
  have hdiv :
      ∑ j : Fin n,
          (((a.principal.comp b.principal).frequencyDeriv
            (EuclideanSpace.single j 1)).spatialDeriv (EuclideanSpace.single j 1)).coefficient z =
        ∑ j : Fin n,
          ((((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
              (EuclideanSpace.single j 1)).coefficient z).comp (b.principal.coefficient z) +
            (((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
              ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) +
            (((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
              ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z)) +
            ((a.principal.coefficient z).comp
              (((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
                (EuclideanSpace.single j 1)).coefficient z))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HomogeneousSymbol.spatialDeriv_frequencyDeriv_comp]
    simp only [HomogeneousSymbol.coefficient_add, Pi.add_apply,
      HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp]
  simp only [HomogeneousSymbol.coefficient_sub, HomogeneousSymbol.coefficient_add, Pi.sub_apply,
    Pi.add_apply, HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    HomogeneousSymbol.coefficient_smul, Pi.smul_apply, coefficient_subprincipal,
    HomogeneousSymbol.coefficient_poissonBracket, hdiv]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
  module

/-- **Operator-valued subprincipal commutator formula.** For compactly spatially supported
endomorphism-valued classical symbols `a` and `b` on a complete space `V`, the subprincipal symbol
of `a # b - b # a` is the sum of the principal-subprincipal commutators minus `(i / 2)` times the
difference `{σ(a), σ(b)} - {σ(b), σ(a)}`. -/
theorem subprincipal_sharpCommutator [CompleteSpace V]
    (a : ClassicalSymbol n V V m') (b : ClassicalSymbol n V V m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport) :
    (sharpCommutator a b ha hb).subprincipal =
      ((a.principal.comp b.subprincipal).castDegree (by ring) -
          (b.subprincipal.comp a.principal).castDegree (by ring)) +
        ((a.subprincipal.comp b.principal).castDegree (by ring) -
          (b.principal.comp a.subprincipal).castDegree (by ring)) -
        ((Complex.I / 2 : ℂ) •
          (HomogeneousSymbol.poissonBracket a.principal b.principal -
            (HomogeneousSymbol.poissonBracket b.principal a.principal).castDegree (by ring))) := by
  have hcomm_def : sharpCommutator a b ha hb =
      a.sharp b hb - inclusion 0 (by push_cast; ring) (b.sharp a ha) := by
    ext : 2
    funext z
    simp
  rw [hcomm_def, subprincipal_sub, subprincipal_inclusion_zero, subprincipal_sharp,
    subprincipal_sharp]
  ext1
  funext z
  simp only [HomogeneousSymbol.coefficient_sub, HomogeneousSymbol.coefficient_add,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]
  module

/-- When the principal symbols and their first partial derivatives commute with the principal and
subprincipal symbols pointwise, `(a # b - b # a)` has subprincipal symbol `-i {σ(a), σ(b)}`. -/
theorem subprincipal_sharpCommutator_of_comm [CompleteSpace V]
    (a : ClassicalSymbol n V V m') (b : ClassicalSymbol n V V m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport)
    (hab_sub : ∀ z,
      (a.principal.coefficient z).comp (b.subprincipal.coefficient z) =
        (b.subprincipal.coefficient z).comp (a.principal.coefficient z))
    (hba_sub : ∀ z,
      (a.subprincipal.coefficient z).comp (b.principal.coefficient z) =
        (b.principal.coefficient z).comp (a.subprincipal.coefficient z))
    (hderiv₁ : ∀ (j : Fin n) z,
      ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z) =
        ((a.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((b.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z))
    (hderiv₂ : ∀ (j : Fin n) z,
      ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z) =
        ((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).coefficient z).comp
          ((b.principal.spatialDeriv (EuclideanSpace.single j 1)).coefficient z)) :
    (sharpCommutator a b ha hb).subprincipal =
      (-Complex.I) • HomogeneousSymbol.poissonBracket a.principal b.principal := by
  rw [subprincipal_sharpCommutator,
    HomogeneousSymbol.poissonBracket_swap_of_comm a.principal b.principal hderiv₁ hderiv₂]
  ext1
  funext z
  simp only [HomogeneousSymbol.coefficient_sub, HomogeneousSymbol.coefficient_add,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_neg, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, hab_sub z, hba_sub z, sub_self, zero_add]
  module

/-- For scalar classical symbols (`V = ℂ`) of compact spatial support, the commutator
`a # b - b # a` has vanishing principal symbol. -/
theorem principal_sharpCommutator_scalar
    (a : ClassicalSymbol n ℂ ℂ m') (b : ClassicalSymbol n ℂ ℂ m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport) :
    (sharpCommutator a b ha hb).principal = 0 := by
  ext1
  funext z
  simp only [principal_sharpCommutator, HomogeneousSymbol.coefficient_sub,
    HomogeneousSymbol.coefficient_comp, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_zero, Pi.sub_apply, Pi.zero_apply]
  rw [continuousLinearMap_comm_scalar (a.principal.coefficient z) (b.principal.coefficient z),
    sub_self]

/-- **Scalar subprincipal commutator formula.** For scalar classical symbols `a` and `b` of compact
spatial support, the subprincipal symbol of the commutator `a # b - b # a` equals
`-i {σ(a), σ(b)}`. -/
theorem subprincipal_sharpCommutator_scalar
    (a : ClassicalSymbol n ℂ ℂ m') (b : ClassicalSymbol n ℂ ℂ m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport) :
    (sharpCommutator a b ha hb).subprincipal =
      (-Complex.I) • HomogeneousSymbol.poissonBracket a.principal b.principal :=
  subprincipal_sharpCommutator_of_comm a b ha hb
    (fun _ ↦ continuousLinearMap_comm_scalar _ _)
    (fun _ ↦ continuousLinearMap_comm_scalar _ _)
    (fun _ _ ↦ continuousLinearMap_comm_scalar _ _)
    (fun _ _ ↦ continuousLinearMap_comm_scalar _ _)

end SubprincipalSharp

/-! ### Nontriviality and Vanishing Witnesses -/

section Witnesses

/-- Concrete nonvanishing witness: on `CoordinateSpace 1`, there exists a scalar classical symbol of
order `1` whose subprincipal symbol is nonzero (namely `χ(ξ) x₀ ξ₀`, whose mixed derivative
`(i / 2) ∂_{x₀} ∂_{ξ₀} (x₀ ξ₀)` equals `i / 2 ≠ 0` at nonzero frequencies). -/
theorem exists_subprincipal_ne_zero :
    ∃ a : ClassicalSymbol 1 ℂ ℂ 1, a.subprincipal ≠ 0 := by
  -- Build the homogeneous symbol `p(x, ξ) = (x 0 * ξ 0) • id` of degree `1` on `CoordinateSpace 1`.
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let f : CoordinateSpace 1 × CoordinateSpace 1 → ℂ →L[ℂ] ℂ := fun q ↦
    (q.1 0 * q.2 0 : ℝ) • ContinuousLinearMap.id ℂ ℂ
  have hf_smooth : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun q : CoordinateSpace 1 × CoordinateSpace 1 ↦
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ))
        (((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (CoordinateSpace 1) (CoordinateSpace 1)) q) *
          ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (CoordinateSpace 1) (CoordinateSpace 1)) q)))
    exact ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).contDiff.comp
      ((((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (CoordinateSpace 1) (CoordinateSpace 1))).contDiff).mul
        (((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (CoordinateSpace 1) (CoordinateSpace 1))).contDiff))
  let p : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ 1 :=
    HomogeneousSymbol.mk' f hf_smooth.contDiffOn fun x ξ _ t ht ↦ by
      simp only [f, PiLp.smul_apply, smul_eq_mul, Real.rpow_one]
      ext1
      simp only [smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
      push_cast
      ring
  refine ⟨ofHomogeneous default p, ?_⟩
  intro hzero
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h1 : e₀ 0 = 0 := by simp [h]
    simp [e₀] at h1
  -- Evaluate the coefficient at `(0, e₀)` applied to `1 : ℂ`.
  have heval := congrArg (fun s : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ
      (1 - 1) ↦ s.coefficient (0, e₀) 1) hzero
  rw [subprincipal_ofHomogeneous, Fin.sum_univ_one] at heval
  simp only [HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_zero,
    Pi.smul_apply, Pi.zero_apply, smul_apply, zero_apply] at heval
  -- Compute `((p.frequencyDeriv e₀).spatialDeriv e₀).coefficient (0, e₀)`.
  have hfreq : ∀ y : CoordinateSpace 1,
      (p.frequencyDeriv e₀).coefficient (y, e₀) = (y 0 : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
    intro y
    rw [HomogeneousSymbol.coefficient_frequencyDeriv p e₀ he₀_ne]
    have hev : (fun η : CoordinateSpace 1 ↦ p.coefficient (y, η)) =ᶠ[𝓝 e₀]
        fun η ↦ f (y, η) := by
      filter_upwards [isOpen_ne.mem_nhds he₀_ne] with η hη
      exact HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hη
    rw [hev.fderiv_eq]
    let Lη : CoordinateSpace 1 →L[ℝ] ℂ →L[ℂ] ℂ :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).comp
        ((y 0) • PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)
    have hLη : (fun η : CoordinateSpace 1 ↦ f (y, η)) = Lη := by
      funext η
      simp [f, Lη, mul_smul]
    rw [hLη, Lη.fderiv]
    simp [Lη, e₀]
  have hspat : ((p.frequencyDeriv e₀).spatialDeriv e₀).coefficient (0, e₀) =
      ContinuousLinearMap.id ℂ ℂ := by
    rw [HomogeneousSymbol.coefficient_spatialDeriv _ e₀]
    simp only [hfreq]
    let Ly : CoordinateSpace 1 →L[ℝ] ℂ →L[ℂ] ℂ :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)
    have hLy : (fun y : CoordinateSpace 1 ↦ (y 0 : ℝ) • ContinuousLinearMap.id ℂ ℂ) = Ly := by
      funext y
      simp [Ly]
    rw [hLy, Ly.fderiv]
    simp [Ly, e₀]
  rw [hspat, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at heval
  exact div_ne_zero Complex.I_ne_zero two_ne_zero heval

/-- Concrete nontrivial vanishing witness: on `CoordinateSpace 1`, there exists a nonzero scalar
classical symbol of order `1` whose subprincipal symbol vanishes (namely the translation-invariant
multiplier `χ(ξ) ‖ξ‖`). -/
theorem exists_ne_zero_and_subprincipal_eq_zero :
    ∃ a : ClassicalSymbol 1 ℂ ℂ 1, a ≠ 0 ∧ a.subprincipal = 0 := by
  let p : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ 1 :=
    HomogeneousSymbol.normRpow (CoordinateSpace 1) (CoordinateSpace 1) ℂ 1
  refine ⟨ofHomogeneous default p, ?_, ?_⟩
  · intro hzero
    have hp0 : p = 0 := by
      simpa using congrArg principal hzero
    let ξ : CoordinateSpace 1 := EuclideanSpace.single 0 1
    have hξ : ξ ≠ 0 := by
      intro h
      have h1 : ξ 0 = 0 := by simp [h]
      simp [ξ] at h1
    have heval := congrArg (fun s : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1)
        ℂ ℂ 1 ↦ s.coefficient (0, ξ) 1) hp0
    simp [p, hξ, ξ] at heval
  · refine subprincipal_ofHomogeneous_eq_zero_of_spatialDeriv_eq_zero default p fun j ↦ ?_
    refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
    rw [HomogeneousSymbol.coefficient_spatialDeriv p _]
    simp [p, hξ]

end Witnesses

end ClassicalSymbol

end TauCeti
