module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Analytic Function Spaces, Maximal Bounded-Evaluation Domains, and Cyclic Envelopes

This module develops the general theory of multivariable analytic Banach and Hilbert spaces
`Complex.AnalyticFunctionSpace Ω X` on open subsets `Ω ⊆ (Fin d → ℂ)`, establishing all results
under standard Lean axioms:

1. **Zero extension and `AnalyticFunctionSpace` typeclass**:
   `Complex.domainZeroExtend`, the `Complex.AnalyticFunctionSpace Ω X` typeclass, polynomial
   embedding `Complex.polyElem`, point-evaluation functionals `Complex.evalCLM`, coordinate
   multiplications `Complex.coordMulCLM`, polynomial multipliers `Complex.polyMulCLM`, and
   function multipliers `Complex.IsMultiplier`.
2. **Maximal bounded-evaluation domain and cyclic-polynomial envelope**:
   `Complex.omegaMax`, its norm-bound characterization `Complex.mem_omegaMax_iff`, polynomial
   cyclicity `Complex.IsCyclicPoly`, and the cyclic-polynomial zero-free envelope
   `Complex.omegaEnv`.
3. **Cyclicity equivalences, unbounded evaluation, and zero-locus obstructions**:
   `Complex.isCyclicPoly_tfae`, the polynomial vanishing ideal `Complex.polyVanishingIdeal` and
   its linear generator characterization `Complex.polyVanishingIdeal_eq_span`,
   `Complex.notMem_omegaMax_tfae`, the inclusion chain
   `Ω ⊆ Complex.omegaMax Ω X ⊆ Complex.omegaEnv Ω X` (`Complex.subset_omegaMax`,
   `Complex.omegaMax_subset_omegaEnv`), the zero-locus criterion
   `Complex.mem_omegaEnv_of_forall_zero_inter_nonempty`, and the univariate coincidence
   `Complex.omegaMax_eq_omegaEnv_of_dim_one` for `d = 1`.
4. **Isometric transport and Mironov--Sampat conjecture predicates**:
   `Complex.AnalyticFunctionSpace.ofLinearIsometryEquiv`, universe-indexed predicates
   `Complex.MironovSampatBanachConjectureAt` and `Complex.MironovSampatHilbertConjectureAt`,
   `ULift` universe transport, and universal predicates `Complex.MironovSampatBanachConjecture`
   and `Complex.MironovSampatHilbertConjecture`.
-/

public section

open Filter Function Metric Set Topology

namespace Complex

/-! ### Zero extension and the `AnalyticFunctionSpace` typeclass -/

section ZeroExtend

/-- Extension by zero outside `Ω : Set (Fin d → ℂ)` of a function `φ : Ω → ℂ`. -/
@[expose] noncomputable def domainZeroExtend {d : ℕ} (Ω : Set (Fin d → ℂ)) (φ : Ω → ℂ) :
    (Fin d → ℂ) → ℂ :=
  fun z ↦ by classical exact if hz : z ∈ Ω then φ ⟨z, hz⟩ else 0

/-- Unapplied definitional formula for `Complex.domainZeroExtend`. -/
theorem domainZeroExtend_def {d : ℕ} (Ω : Set (Fin d → ℂ)) (φ : Ω → ℂ) :
    domainZeroExtend Ω φ = fun z ↦ by classical exact if hz : z ∈ Ω then φ ⟨z, hz⟩ else 0 :=
  rfl

@[simp, grind =]
theorem domainZeroExtend_apply_mem {d : ℕ} (Ω : Set (Fin d → ℂ)) (φ : Ω → ℂ) {z : Fin d → ℂ}
    (hz : z ∈ Ω) : domainZeroExtend Ω φ z = φ ⟨z, hz⟩ := by
  classical simp [domainZeroExtend, hz]

@[simp, grind =]
theorem domainZeroExtend_apply_notMem {d : ℕ} (Ω : Set (Fin d → ℂ)) (φ : Ω → ℂ)
    {z : Fin d → ℂ} (hz : z ∉ Ω) : domainZeroExtend Ω φ z = 0 := by
  classical simp [domainZeroExtend, hz]

/-- Congruence of `DifferentiableOn ℂ (domainZeroExtend Ω φ) Ω` under pointwise agreement on
`Ω`. -/
theorem differentiableOn_domainZeroExtend_congr {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {φ₁ φ₂ : Ω → ℂ} (h : ∀ z : Ω, φ₁ z = φ₂ z) :
    DifferentiableOn ℂ (domainZeroExtend Ω φ₁) Ω ↔
      DifferentiableOn ℂ (domainZeroExtend Ω φ₂) Ω := by
  constructor <;> intro hdiff <;> refine hdiff.congr fun z hz ↦ ?_
  · rw [domainZeroExtend_apply_mem Ω φ₂ hz, domainZeroExtend_apply_mem Ω φ₁ hz, h ⟨z, hz⟩]
  · rw [domainZeroExtend_apply_mem Ω φ₁ hz, domainZeroExtend_apply_mem Ω φ₂ hz, h ⟨z, hz⟩]

end ZeroExtend

section ClassAndOperators

/-- An analytic normed space of holomorphic functions on `Ω ⊆ (Fin d → ℂ)` containing
`MvPolynomial (Fin d) ℂ` densely, having continuous point evaluations on `Ω`, and closed under
coordinate multiplications. -/
class AnalyticFunctionSpace {d : ℕ} (Ω : Set (Fin d → ℂ)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- Underlying function on `Ω` associated with each element of `X`. -/
  toFun : X →ₗ[ℂ] (Ω → ℂ)
  /-- Elements of `X` are uniquely determined by their values on `Ω`. -/
  injective_toFun : Function.Injective toFun
  /-- Every element of `X` represents a complex-differentiable function on `Ω`. -/
  differentiableOn : ∀ f : X, DifferentiableOn ℂ (domainZeroExtend Ω (toFun f)) Ω
  /-- Point evaluation at every `z : Ω` is continuous on `X`. -/
  continuous_eval : ∀ z : Ω, Continuous (fun f : X ↦ toFun f z)
  /-- Every multivariate polynomial restricts to an element of `X`. -/
  exists_poly :
    ∀ P : MvPolynomial (Fin d) ℂ, ∃ f : X, ∀ z : Ω, toFun f z = MvPolynomial.eval z.1 P
  /-- Polynomials form a dense subset of `X`. -/
  dense_poly :
    Dense {f : X | ∃ P : MvPolynomial (Fin d) ℂ, ∀ z : Ω, toFun f z = MvPolynomial.eval z.1 P}
  /-- `X` is invariant under multiplication by each coordinate function `z ↦ z j`. -/
  mul_coord_mem : ∀ (j : Fin d) (f : X), ∃ g : X, ∀ z : Ω, toFun g z = z.1 j * toFun f z

variable {d : ℕ} (Ω : Set (Fin d → ℂ)) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]

private lemma ext_toFun {f g : X} (h : ∀ z : Ω, AnalyticFunctionSpace.toFun f z =
    AnalyticFunctionSpace.toFun g z) : f = g :=
  AnalyticFunctionSpace.injective_toFun (funext h)

/-- Canonical `ℂ`-linear embedding of `MvPolynomial (Fin d) ℂ` into `X`. -/
noncomputable def polyElem : MvPolynomial (Fin d) ℂ →ₗ[ℂ] X where
  toFun P := Classical.choose (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) P)
  map_add' P Q := by
    apply ext_toFun Ω X
    intro z
    have hPQ := Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) (P + Q))
    have hP := Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) P)
    have hQ := Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) Q)
    rw [map_add, Pi.add_apply]
    exact (hPQ z).trans ((MvPolynomial.eval_add).trans (congrArg₂ (· + ·) (hP z).symm (hQ z).symm))
  map_smul' c P := by
    apply ext_toFun Ω X
    intro z
    have hcP := Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) (c • P))
    have hP := Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) P)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact (hcP z).trans ((MvPolynomial.smul_eval z.1 P c).trans (congrArg (c * ·) (hP z).symm))

@[simp, grind =]
theorem toFun_polyElem (P : MvPolynomial (Fin d) ℂ) (z : Ω) :
    AnalyticFunctionSpace.toFun (polyElem Ω X P) z = MvPolynomial.eval z.1 P :=
  Classical.choose_spec (AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) P) z

private lemma infinite_ball_complex (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (Metric.ball w r).Infinite := by
  have hsub : Infinite (Set.Ioo (0 : ℝ) r) := (Set.Ioo_infinite hr).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : Set.Ioo (0 : ℝ) r ↦ w + (t.1 : ℂ)) ?_ ?_
  · intro a b hab
    exact Subtype.ext (Complex.ofReal_injective (add_left_cancel hab))
  · intro t
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_of_nonneg t.2.1.le]
    exact t.2.2

/-- A multivariate polynomial vanishing on a nonempty open subset of `Fin d → ℂ` is identically
zero. -/
theorem mvPolynomial_eq_zero_of_eqOn_open {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (P : MvPolynomial (Fin d) ℂ)
    (hP : ∀ z ∈ U, MvPolynomial.eval z P = 0) : P = 0 := by
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  refine MvPolynomial.funext_set (fun j ↦ Metric.ball (z₀ j) r)
    (fun j ↦ infinite_ball_complex (z₀ j) hr) fun z hz ↦ ?_
  rw [map_zero]
  refine hP z (hball ?_)
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro j
  exact hz j trivial

/-- When `Ω` is open and nonempty, `polyElem Ω X` is injective. -/
theorem injective_polyElem (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    Function.Injective (polyElem Ω X) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  refine mvPolynomial_eq_zero_of_eqOn_open hΩ_open hΩ_ne P fun z hz ↦ ?_
  have h := congrArg (fun f : X ↦ AnalyticFunctionSpace.toFun f ⟨z, hz⟩) hP
  simpa using h

/-- The image of `polyElem Ω X` is dense in `X`. -/
theorem denseRange_polyElem : DenseRange (polyElem Ω X) := by
  have hset : Set.range (polyElem Ω X) =
      {f : X | ∃ P : MvPolynomial (Fin d) ℂ,
        ∀ z : Ω, AnalyticFunctionSpace.toFun f z = MvPolynomial.eval z.1 P} := by
    ext f
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨P, toFun_polyElem Ω X P⟩
    · rintro ⟨P, hP⟩
      exact ⟨P, ext_toFun Ω X fun z ↦ (toFun_polyElem Ω X P z).trans (hP z).symm⟩
  rw [DenseRange, hset]
  exact AnalyticFunctionSpace.dense_poly

/-- Continuous point-evaluation linear functional at `z : Ω`. -/
@[expose] noncomputable def evalCLM (z : Ω) : X →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun f ↦ AnalyticFunctionSpace.toFun f z
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
  cont := AnalyticFunctionSpace.continuous_eval z

@[simp, grind =]
theorem evalCLM_apply (z : Ω) (f : X) :
    evalCLM Ω X z f = AnalyticFunctionSpace.toFun f z :=
  rfl

/-- Coordinate multiplication operator `f ↦ (z ↦ z j * f z)` as a `ℂ`-linear map on `X`. -/
noncomputable def coordMul (j : Fin d) : X →ₗ[ℂ] X where
  toFun f := Classical.choose (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f)
  map_add' f g := by
    apply ext_toFun Ω X
    intro z
    have hfg := Classical.choose_spec
      (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j (f + g))
    have hf := Classical.choose_spec (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f)
    have hg := Classical.choose_spec (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j g)
    have hadd1 := map_add (AnalyticFunctionSpace.toFun (Ω := Ω) (X := X))
      (Classical.choose (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f))
      (Classical.choose (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j g))
    have hadd2 := map_add (AnalyticFunctionSpace.toFun (Ω := Ω) (X := X)) f g
    rw [congrFun hadd1 z, Pi.add_apply, hf z, hg z, ← mul_add, ← Pi.add_apply, ← congrFun hadd2 z]
    exact hfg z
  map_smul' c f := by
    apply ext_toFun Ω X
    intro z
    have hcf := Classical.choose_spec
      (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j (c • f))
    have hf := Classical.choose_spec (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f)
    have hsmul1 := map_smul (AnalyticFunctionSpace.toFun (Ω := Ω) (X := X)) c
      (Classical.choose (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f))
    have hsmul2 := map_smul (AnalyticFunctionSpace.toFun (Ω := Ω) (X := X)) c f
    rw [RingHom.id_apply, congrFun hsmul1 z, Pi.smul_apply, smul_eq_mul, hf z,
      ← mul_assoc, mul_comm c (z.1 j), mul_assoc]
    have h2 : c * AnalyticFunctionSpace.toFun f z =
        AnalyticFunctionSpace.toFun (c • f) z :=
      (congrFun hsmul2 z).symm
    rw [h2]
    exact hcf z

@[simp, grind =]
theorem toFun_coordMul (j : Fin d) (f : X) (z : Ω) :
    AnalyticFunctionSpace.toFun (coordMul Ω X j f) z = z.1 j * AnalyticFunctionSpace.toFun f z :=
  Classical.choose_spec (AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j f) z

/-- Coordinate multiplication operator `coordMulCLM Ω X j : X →L[ℂ] X` when `X` is complete,
proved bounded via the Closed Graph Theorem. -/
@[expose] noncomputable def coordMulCLM [CompleteSpace X] (j : Fin d) : X →L[ℂ] X where
  toLinearMap := coordMul Ω X j
  cont := by
    refine (coordMul Ω X j).continuous_of_isClosed_graph ?_
    have hgraph : ((coordMul Ω X j).graph : Set (X × X)) =
        ⋂ z : Ω, {p : X × X | evalCLM Ω X z p.2 = z.1 j * evalCLM Ω X z p.1} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, evalCLM_apply]
      constructor
      · rintro rfl z
        exact toFun_coordMul Ω X j f z
      · intro h
        exact ext_toFun Ω X fun z ↦ (h z).trans (toFun_coordMul Ω X j f z).symm
    rw [hgraph]
    exact isClosed_iInter fun z ↦
      isClosed_eq ((evalCLM Ω X z).continuous.comp continuous_snd)
        (continuous_const.mul ((evalCLM Ω X z).continuous.comp continuous_fst))

@[simp, grind =]
theorem coordMulCLM_apply [CompleteSpace X] (j : Fin d) (f : X) :
    coordMulCLM Ω X j f = coordMul Ω X j f :=
  rfl

private lemma commute_coordMulCLM [CompleteSpace X] (i j : Fin d) :
    Commute (coordMulCLM Ω X i) (coordMulCLM Ω X j) := by
  ext1 f
  apply ext_toFun Ω X
  intro z
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [coordMulCLM_apply, toFun_coordMul]
  ring

private noncomputable def coordSubalg [CompleteSpace X] : Subalgebra ℂ (X →L[ℂ] X) :=
  Algebra.adjoin ℂ (Set.range (coordMulCLM Ω X))

private lemma isMulCommutative_coordSubalg [CompleteSpace X] :
    IsMulCommutative (coordSubalg Ω X) :=
  Algebra.isMulCommutative_adjoin ℂ <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact commute_coordMulCLM Ω X i j

@[instance_reducible]
private noncomputable def coordSubalgCommRing [CompleteSpace X] : CommRing (coordSubalg Ω X) :=
  { (coordSubalg Ω X).toRing with
    mul_comm := (isMulCommutative_coordSubalg Ω X).is_comm.comm }

private noncomputable def coordSubalgHom [CompleteSpace X] :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] (coordSubalg Ω X) :=
  let instCR := coordSubalgCommRing Ω X
  { toRingHom := @MvPolynomial.eval₂Hom ℂ (coordSubalg Ω X) (Fin d) _ instCR.toCommSemiring
      (algebraMap ℂ (coordSubalg Ω X))
      (fun j ↦ ⟨coordMulCLM Ω X j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
    commutes' := fun c ↦ @MvPolynomial.eval₂Hom_C ℂ (coordSubalg Ω X) (Fin d) _
      instCR.toCommSemiring (algebraMap ℂ (coordSubalg Ω X)) _ c }

/-- Polynomial multiplication algebra homomorphism `MvPolynomial (Fin d) ℂ →ₐ[ℂ] (X →L[ℂ] X)`
into the commutative subalgebra generated by `coordMulCLM Ω X`. -/
noncomputable def polyMulCLM [CompleteSpace X] :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] (X →L[ℂ] X) :=
  (coordSubalg Ω X).val.comp (coordSubalgHom Ω X)

@[simp, grind =]
theorem toFun_polyMulCLM [CompleteSpace X] (P : MvPolynomial (Fin d) ℂ) (f : X) (z : Ω) :
    AnalyticFunctionSpace.toFun (polyMulCLM Ω X P f) z =
      MvPolynomial.eval z.1 P * AnalyticFunctionSpace.toFun f z := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C c =>
    have hC : polyMulCLM Ω X (MvPolynomial.C c) = algebraMap ℂ (X →L[ℂ] X) c := by
      let instCR := coordSubalgCommRing Ω X
      have h1 : coordSubalgHom Ω X (MvPolynomial.C c) = algebraMap ℂ (coordSubalg Ω X) c :=
        @MvPolynomial.eval₂Hom_C ℂ (coordSubalg Ω X) (Fin d) _ instCR.toCommSemiring
          (algebraMap ℂ (coordSubalg Ω X)) _ c
      change (coordSubalg Ω X).val (coordSubalgHom Ω X (MvPolynomial.C c)) = _
      rw [h1, AlgHom.commutes]
    rw [hC, Algebra.algebraMap_eq_smul_one, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, MvPolynomial.eval_C]
  | add P Q hP hQ =>
    rw [map_add, add_apply, map_add, Pi.add_apply,
      MvPolynomial.eval_add, add_mul, hP f, hQ f]
  | mul_X P j hP =>
    have hX : polyMulCLM Ω X (MvPolynomial.X j) = coordMulCLM Ω X j := by
      let instCR := coordSubalgCommRing Ω X
      have h1 : coordSubalgHom Ω X (MvPolynomial.X j) =
          ⟨coordMulCLM Ω X j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ :=
        @MvPolynomial.eval₂Hom_X' ℂ (coordSubalg Ω X) (Fin d) _ instCR.toCommSemiring
          (algebraMap ℂ (coordSubalg Ω X)) _ j
      change (coordSubalg Ω X).val (coordSubalgHom Ω X (MvPolynomial.X j)) = _
      rw [h1]
      rfl
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hX,
      coordMulCLM_apply, hP (coordMul Ω X j f), toFun_coordMul, MvPolynomial.eval_mul,
      MvPolynomial.eval_X]
    ring

@[simp, grind =]
theorem polyMulCLM_polyElem [CompleteSpace X] (P Q : MvPolynomial (Fin d) ℂ) :
    polyMulCLM Ω X P (polyElem Ω X Q) = polyElem Ω X (P * Q) := by
  apply ext_toFun Ω X
  intro z
  rw [toFun_polyMulCLM, toFun_polyElem, toFun_polyElem, MvPolynomial.eval_mul]

/-- A function `φ : Ω → ℂ` is a multiplier of `X` if `φ` is holomorphic on `Ω` and pointwise
multiplication by `φ` preserves `X`. -/
@[expose] def IsMultiplier (φ : Ω → ℂ) : Prop :=
  DifferentiableOn ℂ (domainZeroExtend Ω φ) Ω ∧
    ∀ f : X, ∃ g : X, ∀ z : Ω, AnalyticFunctionSpace.toFun g z =
      φ z * AnalyticFunctionSpace.toFun f z

theorem isMultiplier_def (φ : Ω → ℂ) :
    IsMultiplier Ω X φ =
      (DifferentiableOn ℂ (domainZeroExtend Ω φ) Ω ∧
        ∀ f : X, ∃ g : X,
          ∀ z : Ω, AnalyticFunctionSpace.toFun g z = φ z * AnalyticFunctionSpace.toFun f z) :=
  rfl

@[simp, grind =]
theorem isMultiplier_iff {φ : Ω → ℂ} :
    IsMultiplier Ω X φ ↔
      DifferentiableOn ℂ (domainZeroExtend Ω φ) Ω ∧
        ∀ f : X, ∃ g : X,
          ∀ z : Ω, AnalyticFunctionSpace.toFun g z = φ z * AnalyticFunctionSpace.toFun f z :=
  Iff.rfl

private lemma differentiableOn_mvPolynomial_eval (P : MvPolynomial (Fin d) ℂ) :
    DifferentiableOn ℂ (domainZeroExtend Ω (fun z : Ω ↦ MvPolynomial.eval z.1 P)) Ω := by
  have hp : Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact differentiable_const c
    | add P Q hP hQ =>
      simp only [MvPolynomial.eval_add]
      exact hP.fun_add hQ
    | mul_X P j hP =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hP.fun_mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).differentiable
  exact hp.differentiableOn.congr fun z hz ↦ domainZeroExtend_apply_mem Ω _ hz

/-- Every multivariate polynomial restricts to a multiplier of `X`. -/
theorem isMultiplier_mvPolynomial (P : MvPolynomial (Fin d) ℂ) :
    IsMultiplier Ω X (fun z : Ω ↦ MvPolynomial.eval z.1 P) := by
  refine ⟨differentiableOn_mvPolynomial_eval Ω P, fun f ↦ ?_⟩
  induction P using MvPolynomial.induction_on generalizing f with
  | C c =>
    exact ⟨c • f, fun z ↦ by simp⟩
  | add P Q hP hQ =>
    obtain ⟨g₁, hg₁⟩ := hP f
    obtain ⟨g₂, hg₂⟩ := hQ f
    exact ⟨g₁ + g₂, fun z ↦ by simp [hg₁ z, hg₂ z, add_mul]⟩
  | mul_X P j hP =>
    obtain ⟨g₁, hg₁⟩ := hP f
    exact ⟨coordMul Ω X j g₁, fun z ↦ by simp [toFun_coordMul, hg₁ z]; ring⟩

end ClassAndOperators

/-! ### Maximal bounded-evaluation domain and cyclic-polynomial envelope -/

section Envelopes

variable {d : ℕ} (Ω : Set (Fin d → ℂ)) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]

/-- The maximal domain `Ω_max(X) ⊆ (Fin d → ℂ)` where polynomial evaluation `P ↦ P(w)` extends to
a continuous linear functional on `X`. -/
@[expose] def omegaMax : Set (Fin d → ℂ) :=
  {w : Fin d → ℂ |
    ∃ Λ : X →L[ℂ] ℂ, ∀ P : MvPolynomial (Fin d) ℂ, Λ (polyElem Ω X P) = MvPolynomial.eval w P}

theorem omegaMax_def :
    omegaMax Ω X = {w : Fin d → ℂ |
      ∃ Λ : X →L[ℂ] ℂ, ∀ P : MvPolynomial (Fin d) ℂ, Λ (polyElem Ω X P) = MvPolynomial.eval w P} :=
  rfl

@[simp, grind =]
theorem mem_omegaMax_iff {w : Fin d → ℂ} :
    w ∈ omegaMax Ω X ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ P : MvPolynomial (Fin d) ℂ, ‖MvPolynomial.eval w P‖ ≤ C * ‖polyElem Ω X P‖ := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    refine ⟨‖Λ‖, norm_nonneg Λ, fun P ↦ ?_⟩
    rw [← hΛ P]
    exact Λ.le_opNorm (polyElem Ω X P)
  · rintro ⟨C, _, hC⟩
    let φ : MvPolynomial (Fin d) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun P ↦ MvPolynomial.eval w P
        map_add' := fun P Q ↦ MvPolynomial.eval_add
        map_smul' := fun c P ↦ by simp }
    let Λ : X →L[ℂ] ℂ := φ.extendOfNorm (polyElem Ω X)
    refine ⟨Λ, fun P ↦ ?_⟩
    exact LinearMap.extendOfNorm_eq (denseRange_polyElem Ω X) ⟨C, hC⟩ P

/-- A polynomial `P : MvPolynomial (Fin d) ℂ` is cyclic in `X` if `{polyElem (P * Q) | Q}` is
dense in `X`. -/
@[expose] def IsCyclicPoly (P : MvPolynomial (Fin d) ℂ) : Prop :=
  Dense {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)}

theorem isCyclicPoly_def (P : MvPolynomial (Fin d) ℂ) :
    IsCyclicPoly Ω X P = Dense {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)} :=
  rfl

/-- The constant polynomial `1` is cyclic in `X`. -/
theorem isCyclicPoly_one : IsCyclicPoly Ω X 1 := by
  have hset : {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (1 * Q)} =
      Set.range (polyElem Ω X) := by
    ext f
    simp [eq_comm]
  rw [IsCyclicPoly, hset]
  exact denseRange_polyElem Ω X

/-- The cyclic-polynomial zero-free envelope `Ω_env(X) ⊆ (Fin d → ℂ)`. -/
@[expose] def omegaEnv : Set (Fin d → ℂ) :=
  ⋂ P ∈ {P : MvPolynomial (Fin d) ℂ | IsCyclicPoly Ω X P},
    {z : Fin d → ℂ | MvPolynomial.eval z P = 0}ᶜ

theorem omegaEnv_def :
    omegaEnv Ω X =
      ⋂ P ∈ {P : MvPolynomial (Fin d) ℂ | IsCyclicPoly Ω X P},
        {z : Fin d → ℂ | MvPolynomial.eval z P = 0}ᶜ :=
  rfl

@[simp, grind =]
theorem mem_omegaEnv_iff {z : Fin d → ℂ} :
    z ∈ omegaEnv Ω X ↔ ∀ P : MvPolynomial (Fin d) ℂ, IsCyclicPoly Ω X P →
      MvPolynomial.eval z P ≠ 0 :=
  by simp [omegaEnv]

end Envelopes

/-! ### Cyclicity equivalences, unbounded-evaluation criterion, and zero-locus obstructions -/

section CyclicityAndObstruction

variable {d : ℕ} (Ω : Set (Fin d → ℂ)) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]

private lemma dense_poly_mul_iff_one_mem_closure [CompleteSpace X]
    (P : MvPolynomial (Fin d) ℂ) :
    polyElem Ω X 1 ∈ closure {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)} ↔
      IsCyclicPoly Ω X P := by
  let S : Set X := {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)}
  constructor
  · intro h1
    rw [IsCyclicPoly, dense_iff_closure_eq, eq_univ_iff_forall]
    intro f
    have hpoly_sub : ∀ R : MvPolynomial (Fin d) ℂ, polyElem Ω X R ∈ closure S := by
      intro R
      have hcont : Continuous (polyMulCLM Ω X R) := (polyMulCLM Ω X R).continuous
      have hmap : polyMulCLM Ω X R '' S ⊆ S := by
        rintro _ ⟨_, ⟨Q, rfl⟩, rfl⟩
        rw [polyMulCLM_polyElem]
        exact ⟨R * Q, by rw [mul_left_comm]⟩
      have hmem : polyMulCLM Ω X R (polyElem Ω X 1) ∈ closure S :=
        (closure_mono hmap) (image_closure_subset_closure_image hcont (mem_image_of_mem _ h1))
      simpa [polyMulCLM_polyElem] using hmem
    have hrange_sub : Set.range (polyElem Ω X) ⊆ closure S := by
      rintro _ ⟨R, rfl⟩
      exact hpoly_sub R
    exact closure_minimal hrange_sub isClosed_closure
      ((denseRange_polyElem Ω X).closure_eq ▸ mem_univ f)
  · intro hcyc
    rw [hcyc.closure_eq]
    exact mem_univ _

/-- Four-way characterization (`List.TFAE`) of polynomial cyclicity when `X` is complete. -/
theorem isCyclicPoly_tfae [CompleteSpace X] (P : MvPolynomial (Fin d) ℂ) :
    List.TFAE
      [ polyElem Ω X 1 ∈
          closure {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)},
        IsCyclicPoly Ω X P,
        closure {g : X | ∃ (φ : Ω → ℂ) (f : X), IsMultiplier Ω X φ ∧
          ∀ z : Ω, AnalyticFunctionSpace.toFun g z =
            MvPolynomial.eval z.1 P * φ z * AnalyticFunctionSpace.toFun f z} = Set.univ,
        DenseRange (polyMulCLM Ω X P) ] := by
  let S₁ : Set X := {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)}
  let S₃ : Set X := {g : X | ∃ (φ : Ω → ℂ) (f : X), IsMultiplier Ω X φ ∧
    ∀ z : Ω, AnalyticFunctionSpace.toFun g z =
      MvPolynomial.eval z.1 P * φ z * AnalyticFunctionSpace.toFun f z}
  have h13 : S₁ ⊆ S₃ := by
    rintro _ ⟨Q, rfl⟩
    refine ⟨fun z : Ω ↦ MvPolynomial.eval z.1 Q, polyElem Ω X 1,
      isMultiplier_mvPolynomial Ω X Q, fun z ↦ ?_⟩
    simp
  have h34 : S₃ ⊆ Set.range (polyMulCLM Ω X P) := by
    rintro g ⟨φ, f, hφ, hg⟩
    obtain ⟨h, hh⟩ := hφ.2 f
    refine ⟨h, ext_toFun Ω X fun z ↦ ?_⟩
    rw [toFun_polyMulCLM, hh z, hg z]
    ring
  have h42 : DenseRange (polyMulCLM Ω X P) → IsCyclicPoly Ω X P := by
    intro hdr
    have himg : polyMulCLM Ω X P '' Set.range (polyElem Ω X) ⊆ S₁ := by
      rintro _ ⟨_, ⟨Q, rfl⟩, rfl⟩
      rw [polyMulCLM_polyElem]
      exact ⟨Q, rfl⟩
    have huniv : Set.univ ⊆ closure S₁ := by
      rw [← hdr.closure_eq, ← Set.image_univ, ← (denseRange_polyElem Ω X).closure_eq,
        closure_image_closure (polyMulCLM Ω X P).continuous]
      exact closure_mono himg
    exact dense_iff_closure_eq.mpr (eq_univ_iff_forall.mpr fun x ↦ huniv (mem_univ x))
  tfae_have 1 ↔ 2 := dense_poly_mul_iff_one_mem_closure Ω X P
  tfae_have 2 → 3 := fun h2 ↦
    eq_univ_iff_forall.mpr fun x ↦ closure_mono h13 (h2.closure_eq ▸ mem_univ x)
  tfae_have 3 → 4 := fun h3 ↦
    dense_iff_closure_eq.mpr (eq_univ_iff_forall.mpr fun x ↦
      closure_mono h34 (h3 ▸ mem_univ x))
  tfae_have 4 → 2 := h42
  tfae_finish

/-- Polynomial vanishing ideal `I_w = {Q ∈ ℂ[z₁, …, z_d] : Q(w) = 0}` at `w : Fin d → ℂ`. -/
@[expose] noncomputable def polyVanishingIdeal (w : Fin d → ℂ) : Ideal (MvPolynomial (Fin d) ℂ) :=
  RingHom.ker (MvPolynomial.eval w)

theorem polyVanishingIdeal_def (w : Fin d → ℂ) :
    polyVanishingIdeal w = RingHom.ker (MvPolynomial.eval w) :=
  rfl

@[simp, grind =]
theorem mem_polyVanishingIdeal_iff (w : Fin d → ℂ) (Q : MvPolynomial (Fin d) ℂ) :
    Q ∈ polyVanishingIdeal w ↔ MvPolynomial.eval w Q = 0 :=
  Iff.rfl

/-- The polynomial vanishing ideal `I_w` is generated by the linear coordinate differences
`X j - C (w j)`. -/
theorem polyVanishingIdeal_eq_span (w : Fin d → ℂ) :
    polyVanishingIdeal w =
      Ideal.span (Set.range fun j : Fin d ↦ MvPolynomial.X j - MvPolynomial.C (w j)) := by
  apply le_antisymm
  · intro Q hQ
    rw [mem_polyVanishingIdeal_iff] at hQ
    have hmem : ∀ P : MvPolynomial (Fin d) ℂ, P - MvPolynomial.C (MvPolynomial.eval w P) ∈
        Ideal.span (Set.range fun j : Fin d ↦ MvPolynomial.X j - MvPolynomial.C (w j)) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P₁ P₂ h₁ h₂ =>
        have heq : (P₁ + P₂) - MvPolynomial.C (MvPolynomial.eval w (P₁ + P₂)) =
            (P₁ - MvPolynomial.C (MvPolynomial.eval w P₁)) +
              (P₂ - MvPolynomial.C (MvPolynomial.eval w P₂)) := by
          simp only [map_add]; ring
        rw [heq]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X P₁ j h₁ =>
        have heq : P₁ * MvPolynomial.X j -
          MvPolynomial.C (MvPolynomial.eval w (P₁ * MvPolynomial.X j)) =
            (P₁ - MvPolynomial.C (MvPolynomial.eval w P₁)) * MvPolynomial.X j +
              MvPolynomial.C (MvPolynomial.eval w P₁) * (MvPolynomial.X j -
                MvPolynomial.C (w j)) := by
          simp only [MvPolynomial.eval_X, map_mul]; ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h₁)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
    simpa [hQ] using hmem Q
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp

private lemma notMem_omegaMax_imp_seq (w : Fin d → ℂ) (hw : w ∉ omegaMax Ω X) :
    ∃ P : ℕ → MvPolynomial (Fin d) ℂ,
      (∀ n, MvPolynomial.eval w (P n) = 1) ∧
        Tendsto (fun n ↦ ‖polyElem Ω X (P n)‖) atTop (𝓝 0) := by
  rw [mem_omegaMax_iff] at hw
  push Not at hw
  have hex : ∀ n : ℕ, ∃ P : MvPolynomial (Fin d) ℂ,
      MvPolynomial.eval w P = 1 ∧ ‖polyElem Ω X P‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    obtain ⟨R, hR⟩ := hw ((n : ℝ) + 1) (by positivity)
    have hRw : MvPolynomial.eval w R ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hR
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (norm_nonneg (polyElem Ω X R))]
    refine ⟨(MvPolynomial.eval w R)⁻¹ • R, ?_, ?_⟩
    · simp [hRw]
    · rw [map_smul, norm_smul, norm_inv]
      have hpos : 0 < ‖MvPolynomial.eval w R‖ := norm_pos_iff.mpr hRw
      have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_mul_lt_iff₀ hpos]
      calc
        ‖polyElem Ω X R‖ = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * ‖polyElem Ω X R‖) := by
          field_simp [hpos'.ne']
        _ < ((n : ℝ) + 1)⁻¹ * ‖MvPolynomial.eval w R‖ :=
          mul_lt_mul_of_pos_left hR (inv_pos.mpr hpos')
        _ = ‖MvPolynomial.eval w R‖ * ((n : ℝ) + 1)⁻¹ := mul_comm _ _
  choose P hPw hPnorm using hex
  refine ⟨P, hPw, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact (hPnorm n).trans ((one_div ((n : ℝ) + 1)).symm ▸
    (one_div_le_one_div_of_le (by positivity) hn').trans_lt hN)

private lemma seq_imp_one_mem_closure_vanishing (w : Fin d → ℂ)
    (hseq : ∃ P : ℕ → MvPolynomial (Fin d) ℂ,
      (∀ n, MvPolynomial.eval w (P n) = 1) ∧
        Tendsto (fun n ↦ ‖polyElem Ω X (P n)‖) atTop (𝓝 0)) :
    polyElem Ω X 1 ∈
      closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) := by
  obtain ⟨P, hPw, hPnorm⟩ := hseq
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPnorm ε hε
  have hn := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  refine ⟨polyElem Ω X (1 - P N), ⟨1 - P N, ?_, rfl⟩, ?_⟩
  · simp [hPw N]
  · rw [dist_eq_norm, ← map_sub, sub_sub_self]
    exact hn

private lemma smul_mem_closure_vanishing (w : Fin d → ℂ) (c : ℂ) {x : X}
    (hx : x ∈ closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ)))) :
    c • x ∈ closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) := by
  let S : Set X := polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))
  have hmap : (c • ·) '' S ⊆ S := by
    rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    refine ⟨c • Q, ?_, map_smul (polyElem Ω X) c Q⟩
    rw [SetLike.mem_coe, mem_polyVanishingIdeal_iff] at hQ ⊢
    rw [MvPolynomial.smul_eval, hQ, mul_zero]
  exact (closure_mono hmap)
    (image_closure_subset_closure_image (continuous_const_smul c) (mem_image_of_mem _ hx))

private lemma add_mem_closure_vanishing (w : Fin d → ℂ) {x : X}
    (hx : x ∈ closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))))
    {R₀ : MvPolynomial (Fin d) ℂ} (hR₀ : R₀ ∈ polyVanishingIdeal w) :
    x + polyElem Ω X R₀ ∈
      closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) := by
  let S : Set X := polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))
  have hmap : (· + polyElem Ω X R₀) '' S ⊆ S := by
    rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    exact ⟨Q + R₀, (polyVanishingIdeal w).add_mem hQ hR₀, map_add (polyElem Ω X) Q R₀⟩
  exact (closure_mono hmap)
    (image_closure_subset_closure_image (continuous_id.add continuous_const)
      (mem_image_of_mem _ hx))

private lemma one_mem_closure_vanishing_imp_univ (w : Fin d → ℂ)
    (h1 : polyElem Ω X 1 ∈
      closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ)))) :
    closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) = Set.univ := by
  let S : Set X := polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))
  rw [eq_univ_iff_forall]
  intro f
  have hpoly : ∀ R : MvPolynomial (Fin d) ℂ, polyElem Ω X R ∈ closure S := by
    intro R
    have hpol : R = MvPolynomial.C (MvPolynomial.eval w R) * 1 +
        (R - MvPolynomial.C (MvPolynomial.eval w R)) := by
      rw [mul_one, add_sub_cancel]
    have hdecomp : polyElem Ω X R =
        MvPolynomial.eval w R • polyElem Ω X 1 +
          polyElem Ω X (R - MvPolynomial.C (MvPolynomial.eval w R)) := by
      conv_lhs => rw [hpol, map_add, ← MvPolynomial.smul_eq_C_mul, map_smul]
    rw [hdecomp]
    have hsmul := smul_mem_closure_vanishing Ω X w (MvPolynomial.eval w R) h1
    exact add_mem_closure_vanishing Ω X w hsmul (by simp)
  have hrange : Set.range (polyElem Ω X) ⊆ closure S := by
    rintro _ ⟨R, rfl⟩
    exact hpoly R
  exact closure_minimal hrange isClosed_closure
    ((denseRange_polyElem Ω X).closure_eq ▸ mem_univ f)

private lemma closure_vanishing_univ_imp_notMem (w : Fin d → ℂ)
    (hclo : closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) =
      Set.univ) : w ∉ omegaMax Ω X := by
  let S : Set X := polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))
  rintro ⟨Λ, hΛ⟩
  have hker : S ⊆ ↑Λ.toLinearMap.ker := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (congrFun (ContinuousLinearMap.coe_coe Λ) (polyElem Ω X Q)).trans ((hΛ Q).trans hQ)
  have hclo_sub : closure S ⊆ ↑Λ.toLinearMap.ker :=
    closure_minimal hker Λ.isClosed_ker
  have h1_mem : polyElem Ω X 1 ∈ Λ.toLinearMap.ker := hclo_sub (hclo ▸ mem_univ _)
  rw [LinearMap.mem_ker] at h1_mem
  have h1_eq : Λ (polyElem Ω X 1) = 0 :=
    (congrFun (ContinuousLinearMap.coe_coe Λ) (polyElem Ω X 1)).symm.trans h1_mem
  rw [hΛ 1, map_one] at h1_eq
  exact one_ne_zero h1_eq

/-- Four-way equivalence (`List.TFAE`) characterizing `w ∉ omegaMax Ω X`. -/
theorem notMem_omegaMax_tfae (w : Fin d → ℂ) :
    List.TFAE
      [ w ∉ omegaMax Ω X,
        ∃ P : ℕ → MvPolynomial (Fin d) ℂ,
          (∀ n, MvPolynomial.eval w (P n) = 1) ∧
            Tendsto (fun n ↦ ‖polyElem Ω X (P n)‖) atTop (𝓝 0),
        polyElem Ω X 1 ∈
          closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))),
        closure (polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin d) ℂ))) =
          Set.univ ] := by
  tfae_have 1 → 2 := notMem_omegaMax_imp_seq Ω X w
  tfae_have 2 → 3 := seq_imp_one_mem_closure_vanishing Ω X w
  tfae_have 3 → 4 := one_mem_closure_vanishing_imp_univ Ω X w
  tfae_have 4 → 1 := closure_vanishing_univ_imp_notMem Ω X w
  tfae_finish

/-- Every cyclic polynomial on a nonempty open domain `Ω` is nonzero. -/
theorem ne_zero_of_isCyclicPoly (hΩ_ne : Ω.Nonempty) {P : MvPolynomial (Fin d) ℂ}
    (hP : IsCyclicPoly Ω X P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  have hset : {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (0 * Q)} = {0} := by
    ext f
    simp
  rw [IsCyclicPoly, hset, dense_iff_closure_eq, closure_singleton] at hP
  have hmem : polyElem Ω X 1 ∈ ({0} : Set X) := hP ▸ mem_univ _
  rw [mem_singleton_iff] at hmem
  have hev := congrArg (fun f : X ↦ AnalyticFunctionSpace.toFun f ⟨z₀, hz₀⟩) hmem
  simp at hev

/-- Every cyclic polynomial `P` is nonvanishing on `omegaMax Ω X`. -/
theorem eval_ne_zero_of_isCyclicPoly_of_mem_omegaMax {P : MvPolynomial (Fin d) ℂ}
    (hP : IsCyclicPoly Ω X P) {w : Fin d → ℂ} (hw : w ∈ omegaMax Ω X) :
    MvPolynomial.eval w P ≠ 0 := by
  obtain ⟨Λ, hΛ⟩ := hw
  intro hPw
  have hsub : {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)} ⊆
      ↑Λ.toLinearMap.ker := by
    rintro _ ⟨Q, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine (congrFun (ContinuousLinearMap.coe_coe Λ) (polyElem Ω X (P * Q))).trans ?_
    rw [hΛ (P * Q), MvPolynomial.eval_mul, hPw, zero_mul]
  have hclo : closure {f : X | ∃ Q : MvPolynomial (Fin d) ℂ, f = polyElem Ω X (P * Q)} ⊆
      ↑Λ.toLinearMap.ker :=
    closure_minimal hsub Λ.isClosed_ker
  have h1 : polyElem Ω X 1 ∈ Λ.toLinearMap.ker := hclo (hP.closure_eq ▸ mem_univ _)
  rw [LinearMap.mem_ker] at h1
  have h1_eq : Λ (polyElem Ω X 1) = 0 :=
    (congrFun (ContinuousLinearMap.coe_coe Λ) (polyElem Ω X 1)).symm.trans h1
  rw [hΛ 1, map_one] at h1_eq
  exact one_ne_zero h1_eq

/-- The underlying domain `Ω` is contained in `omegaMax Ω X`. -/
theorem subset_omegaMax : Ω ⊆ omegaMax Ω X := by
  intro z hz
  refine ⟨evalCLM Ω X ⟨z, hz⟩, fun P ↦ ?_⟩
  simp

/-- The maximal bounded-evaluation domain `omegaMax Ω X` is contained in `omegaEnv Ω X`. -/
theorem omegaMax_subset_omegaEnv : omegaMax Ω X ⊆ omegaEnv Ω X := by
  intro w hw
  rw [mem_omegaEnv_iff]
  intro P hP
  exact eval_ne_zero_of_isCyclicPoly_of_mem_omegaMax Ω X hP hw

/-- If every nonzero polynomial vanishing at `w` also vanishes somewhere in `Ω`, then
`w ∈ omegaEnv Ω X`. -/
theorem mem_omegaEnv_of_forall_zero_inter_nonempty (hΩ_ne : Ω.Nonempty) {w : Fin d → ℂ}
    (hw : ∀ P : MvPolynomial (Fin d) ℂ, P ≠ 0 → MvPolynomial.eval w P = 0 →
      ∃ z ∈ Ω, MvPolynomial.eval z P = 0) :
    w ∈ omegaEnv Ω X := by
  rw [mem_omegaEnv_iff]
  intro P hP hPw
  obtain ⟨z, hz, hPz⟩ := hw P (ne_zero_of_isCyclicPoly Ω X hΩ_ne hP) hPw
  exact eval_ne_zero_of_isCyclicPoly_of_mem_omegaMax Ω X hP (subset_omegaMax Ω X hz) hPz

end CyclicityAndObstruction

/-- In dimension `d = 1`, `omegaMax Ω X` and `omegaEnv Ω X` always coincide. -/
theorem omegaMax_eq_omegaEnv_of_dim_one (Ω : Set (Fin 1 → ℂ)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X] :
    omegaMax Ω X = omegaEnv Ω X := by
  refine subset_antisymm (omegaMax_subset_omegaEnv Ω X) fun w hw ↦ ?_
  by_contra hw_not
  have hnot_cyc : ¬ IsCyclicPoly Ω X (MvPolynomial.X 0 - MvPolynomial.C (w 0)) := by
    intro hcyc
    exact (mem_omegaEnv_iff Ω X).mp hw _ hcyc (by simp)
  have hclo_ne : closure {f : X | ∃ Q : MvPolynomial (Fin 1) ℂ,
      f = polyElem Ω X ((MvPolynomial.X 0 - MvPolynomial.C (w 0)) * Q)} ≠ Set.univ := by
    intro huniv
    exact hnot_cyc (dense_iff_closure_eq.mpr huniv)
  have hdiv : ∀ P : MvPolynomial (Fin 1) ℂ, P ∈ polyVanishingIdeal w →
      ∃ Q : MvPolynomial (Fin 1) ℂ, P = (MvPolynomial.X 0 - MvPolynomial.C (w 0)) * Q := by
    intro P hP
    rw [mem_polyVanishingIdeal_iff] at hP
    let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
    have hev : (e P).eval (w 0) = 0 := by
      have h := MvPolynomial.eval₂_uniqueAlgEquiv (R := ℂ) (S := ℂ) (σ := Fin 1)
        (f := P) (φ := RingHom.id ℂ) (a := w)
      simpa [e, MvPolynomial.eval] using h.trans hP
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    have hX : e (MvPolynomial.X 0) = Polynomial.X := by
      simp [e, MvPolynomial.uniqueAlgEquiv_apply]
    have hC : e (MvPolynomial.C (w 0)) = Polynomial.C (w 0) := by
      simp [e, MvPolynomial.uniqueAlgEquiv_apply]
    rw [map_mul, map_sub, hX, hC, AlgEquiv.apply_symm_apply, hq]
  have himg_sub : polyElem Ω X '' (polyVanishingIdeal w : Set (MvPolynomial (Fin 1) ℂ)) ⊆
      {f : X | ∃ Q : MvPolynomial (Fin 1) ℂ,
        f = polyElem Ω X ((MvPolynomial.X 0 - MvPolynomial.C (w 0)) * Q)} := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, rfl⟩ := hdiv P hP
    exact ⟨Q, rfl⟩
  have h4 := ((notMem_omegaMax_tfae Ω X w).out 1 4).mp hw_not
  exact hclo_ne (eq_univ_iff_forall.mpr fun x ↦ closure_mono himg_sub (h4 ▸ mem_univ x))

/-! ### Isometric transport and Mironov--Sampat conjecture predicates -/

section TransportAndConjectures

/-- Transport an `AnalyticFunctionSpace Ω X` structure along a linear isometric equivalence
`e : X ≃ₗᵢ[ℂ] Y` whose underlying functions on `Ω` match via `h_toFun`. -/
@[instance_reducible]
def AnalyticFunctionSpace.ofLinearIsometryEquiv {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (toFunY : Y →ₗ[ℂ] (Ω → ℂ)) (h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x) :
    AnalyticFunctionSpace Ω Y where
  toFun := toFunY
  injective_toFun y₁ y₂ hy := by
    have h1 : AnalyticFunctionSpace.toFun (Ω := Ω) (X := X) (e.symm y₁) =
      AnalyticFunctionSpace.toFun (Ω := Ω) (X := X) (e.symm y₂) := by
      rw [← h_toFun (e.symm y₁), ← h_toFun (e.symm y₂), e.apply_symm_apply, e.apply_symm_apply, hy]
    exact e.symm.injective (AnalyticFunctionSpace.injective_toFun h1)
  differentiableOn y := by
    rw [← e.apply_symm_apply y, h_toFun]
    exact AnalyticFunctionSpace.differentiableOn (e.symm y)
  continuous_eval z := by
    have heq : (fun y : Y ↦ toFunY y z) =
      (fun x : X ↦ AnalyticFunctionSpace.toFun x z) ∘ e.symm := by
      ext y
      rw [Function.comp_apply, ← h_toFun, e.apply_symm_apply]
    rw [heq]
    exact (AnalyticFunctionSpace.continuous_eval z).comp e.symm.continuous
  exists_poly P := by
    obtain ⟨x, hx⟩ := AnalyticFunctionSpace.exists_poly (Ω := Ω) (X := X) P
    exact ⟨e x, fun z ↦ by rw [h_toFun x, hx z]⟩
  dense_poly := by
    have hset : {y : Y | ∃ P : MvPolynomial (Fin d) ℂ,
        ∀ z : Ω, toFunY y z = MvPolynomial.eval z.1 P} =
        e '' {x : X | ∃ P : MvPolynomial (Fin d) ℂ,
          ∀ z : Ω, AnalyticFunctionSpace.toFun x z = MvPolynomial.eval z.1 P} := by
      ext y
      constructor
      · rintro ⟨P, hP⟩
        refine ⟨e.symm y, ⟨P, fun z ↦ ?_⟩, e.apply_symm_apply y⟩
        rw [← h_toFun (e.symm y), e.apply_symm_apply, hP z]
      · rintro ⟨x, ⟨P, hx⟩, rfl⟩
        exact ⟨P, fun z ↦ by rw [h_toFun x, hx z]⟩
    rw [hset]
    exact e.toHomeomorph.surjective.denseRange.dense_image e.continuous
      AnalyticFunctionSpace.dense_poly
  mul_coord_mem j y := by
    obtain ⟨g, hg⟩ := AnalyticFunctionSpace.mul_coord_mem (Ω := Ω) (X := X) j (e.symm y)
    refine ⟨e g, fun z ↦ ?_⟩
    rw [h_toFun g, hg z, ← h_toFun (e.symm y), e.apply_symm_apply]

private lemma polyElem_ofLinearIsometryEquiv {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (toFunY : Y →ₗ[ℂ] (Ω → ℂ)) (h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x)
    (P : MvPolynomial (Fin d) ℂ) :
    let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
    @polyElem d Ω Y _ _ instY P = e (polyElem Ω X P) := by
  let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
  apply instY.injective_toFun
  ext z
  have h1 : @AnalyticFunctionSpace.toFun d Ω Y _ _ instY (@polyElem d Ω Y _ _ instY P) z =
      MvPolynomial.eval z.1 P := @toFun_polyElem d Ω Y _ _ instY P z
  have h2 : toFunY (e (polyElem Ω X P)) z = AnalyticFunctionSpace.toFun (polyElem Ω X P) z :=
    congrFun (h_toFun (polyElem Ω X P)) z
  exact h1.trans ((toFun_polyElem Ω X P z).symm.trans h2.symm)

/-- `AnalyticFunctionSpace.ofLinearIsometryEquiv` preserves `omegaMax`. -/
theorem omegaMax_ofLinearIsometryEquiv {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (toFunY : Y →ₗ[ℂ] (Ω → ℂ)) (h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x) :
    let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
    @omegaMax d Ω Y _ _ instY = omegaMax Ω X := by
  let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
  ext w
  simp only [@mem_omegaMax_iff d Ω Y _ _ instY, mem_omegaMax_iff,
    polyElem_ofLinearIsometryEquiv e toFunY h_toFun, e.norm_map]

/-- `AnalyticFunctionSpace.ofLinearIsometryEquiv` preserves `IsCyclicPoly`. -/
theorem isCyclicPoly_ofLinearIsometryEquiv {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (toFunY : Y →ₗ[ℂ] (Ω → ℂ)) (h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x)
    (P : MvPolynomial (Fin d) ℂ) :
    let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
    @IsCyclicPoly d Ω Y _ _ instY P ↔ IsCyclicPoly Ω X P := by
  let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
  have hset : {y : Y | ∃ Q : MvPolynomial (Fin d) ℂ, y = @polyElem d Ω Y _ _ instY (P * Q)} =
      e '' {x : X | ∃ Q : MvPolynomial (Fin d) ℂ, x = polyElem Ω X (P * Q)} := by
    ext y
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨polyElem Ω X (P * Q), ⟨Q, rfl⟩,
        (polyElem_ofLinearIsometryEquiv e toFunY h_toFun (P * Q)).symm⟩
    · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩
      refine ⟨Q, ?_⟩
      exact (polyElem_ofLinearIsometryEquiv e toFunY h_toFun (P * Q)).symm
  change Dense {y : Y | ∃ Q : MvPolynomial (Fin d) ℂ, y = @polyElem d Ω Y _ _ instY (P * Q)} ↔
    IsCyclicPoly Ω X P
  rw [hset, IsCyclicPoly]
  exact e.toHomeomorph.isDenseEmbedding.isDenseInducing.dense_image

/-- `AnalyticFunctionSpace.ofLinearIsometryEquiv` preserves `omegaEnv`. -/
theorem omegaEnv_ofLinearIsometryEquiv {d : ℕ} {Ω : Set (Fin d → ℂ)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AnalyticFunctionSpace Ω X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (toFunY : Y →ₗ[ℂ] (Ω → ℂ)) (h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x) :
    let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
    @omegaEnv d Ω Y _ _ instY = omegaEnv Ω X := by
  let instY := AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
  ext z
  simp only [@mem_omegaEnv_iff d Ω Y _ _ instY, mem_omegaEnv_iff,
    isCyclicPoly_ofLinearIsometryEquiv e toFunY h_toFun]

universe u

/-- Universe-indexed Banach-space statement of the Mironov--Sampat conjecture (`omegaMax Ω X =
omegaEnv Ω X` for every complete `AnalyticFunctionSpace Ω X` in universe `u` on a nonempty
connected open domain `Ω` with `d ≥ 2`). -/
@[expose] def MironovSampatBanachConjectureAt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Set (Fin d → ℂ)), IsOpen Ω → IsConnected Ω →
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      [AnalyticFunctionSpace Ω X], omegaMax Ω X = omegaEnv Ω X

/-- Universe-indexed Hilbert-space statement of the Mironov--Sampat conjecture (`omegaMax Ω X =
omegaEnv Ω X` for every complete inner-product `AnalyticFunctionSpace Ω X` in universe `u` on a
nonempty connected open domain `Ω` with `d ≥ 2`). -/
@[expose] def MironovSampatHilbertConjectureAt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Set (Fin d → ℂ)), IsOpen Ω → IsConnected Ω →
    ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      [AnalyticFunctionSpace Ω X], omegaMax Ω X = omegaEnv Ω X

@[instance_reducible]
private noncomputable def uliftInnerProductSpace (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] : InnerProductSpace ℂ (ULift.{u} X) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- Lifting a Hilbert-space counterexample in `Type` along `ULift.{u}` produces a Hilbert-space
counterexample in universe `u`. -/
theorem exists_counterexample_hilbert_of_type_zero {d : ℕ} (Ω : Set (Fin d → ℂ))
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [AnalyticFunctionSpace Ω X] (hne : omegaMax Ω X ≠ omegaEnv Ω X) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℂ Y) (_ : CompleteSpace Y)
      (_ : AnalyticFunctionSpace Ω Y), omegaMax Ω Y ≠ omegaEnv Ω Y := by
  let instIPS : InnerProductSpace ℂ (ULift.{u} X) := uliftInnerProductSpace X
  let e : X ≃ₗᵢ[ℂ] ULift.{u} X := (LinearIsometryEquiv.ulift ℂ X).symm
  let toFunY : ULift.{u} X →ₗ[ℂ] (Ω → ℂ) :=
    AnalyticFunctionSpace.toFun.comp e.symm.toLinearEquiv.toLinearMap
  have h_toFun : ∀ x : X, toFunY (e x) = AnalyticFunctionSpace.toFun x := fun x ↦ by
    simp [toFunY]
  let instAFS : AnalyticFunctionSpace Ω (ULift.{u} X) :=
    AnalyticFunctionSpace.ofLinearIsometryEquiv e toFunY h_toFun
  refine ⟨ULift.{u} X, ULift.normedAddCommGroup, instIPS, ULift.instCompleteSpace, instAFS, ?_⟩
  rw [omegaMax_ofLinearIsometryEquiv e toFunY h_toFun,
    omegaEnv_ofLinearIsometryEquiv e toFunY h_toFun]
  exact hne

/-- Any Hilbert-space counterexample in `Type` refutes `MironovSampatHilbertConjectureAt.{u}`
for every universe `u`. -/
theorem not_mironovSampatHilbertConjectureAt_of_type_zero {d : ℕ} (hd : 2 ≤ d)
    (Ω : Set (Fin d → ℂ)) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [AnalyticFunctionSpace Ω X] (hne : omegaMax Ω X ≠ omegaEnv Ω X) :
    ¬ MironovSampatHilbertConjectureAt.{u} := by
  intro hconj
  obtain ⟨Y, inst1, inst2, inst3, inst4, hY⟩ :=
    exists_counterexample_hilbert_of_type_zero.{u} Ω X hne
  exact hY (@hconj d hd Ω hΩ_open hΩ_conn Y inst1 inst2 inst3 inst4)

/-- Any Hilbert-space counterexample in `Type` refutes `MironovSampatBanachConjectureAt.{u}`
for every universe `u`. -/
theorem not_mironovSampatBanachConjectureAt_of_type_zero {d : ℕ} (hd : 2 ≤ d)
    (Ω : Set (Fin d → ℂ)) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [AnalyticFunctionSpace Ω X] (hne : omegaMax Ω X ≠ omegaEnv Ω X) :
    ¬ MironovSampatBanachConjectureAt.{u} := by
  intro hconj
  obtain ⟨Y, inst1, inst2, inst3, inst4, hY⟩ :=
    exists_counterexample_hilbert_of_type_zero.{u} Ω X hne
  exact hY (@hconj d hd Ω hΩ_open hΩ_conn Y inst1 inst2.toNormedSpace inst3 inst4)

/-- Statement of the Mironov--Sampat conjecture for analytic Banach spaces (`Type`). -/
@[expose] def MironovSampatBanachConjecture : Prop :=
  MironovSampatBanachConjectureAt.{0}

/-- Statement of the Mironov--Sampat conjecture for analytic Hilbert spaces (`Type`). -/
@[expose] def MironovSampatHilbertConjecture : Prop :=
  MironovSampatHilbertConjectureAt.{0}

end TransportAndConjectures

end Complex
