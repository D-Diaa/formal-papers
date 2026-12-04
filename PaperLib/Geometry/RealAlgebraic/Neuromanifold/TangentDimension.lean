module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Geometry.Neuromanifold.Neurovariety
public import TauCeti.Geometry.Neuromanifold.Polynomial.Coordinates
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import TauCeti.Geometry.Neuromanifold.Polynomial.Semialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Parameter Jacobians, Zariski Tangent Spaces, and Semialgebraic Dimension Bounds

This file develops the infinitesimal, dominant, and semialgebraic dimension theory of polynomial
coefficient parametrizations `PaperLib.Neuromanifold.polynomialMap Q : (W → R) → (σ → R)` and
jointly polynomial neural models (`TauCeti.Neuromanifold.polynomialCoefficientCoordinates`):
* parameter Jacobian matrices (`parameterJacobian`), linear differentials (`parameterDifferential`),
  ideal Zariski tangent submodules (`idealZariskiTangentSubmodule`), and neurovariety Zariski
  tangent spaces (`neurovarietyTangentSpace`);
* the multivariate polynomial chain rule for `MvPolynomial.bind₁` proved algebraically over the
  dual numbers `TrivSqZeroExt R R`;
* infinitesimal containment of `LinearMap.range (parameterDifferential Q w)` inside the ideal and
  (over infinite fields) neurovariety Zariski tangent spaces, Jacobian rank bounds, sharpness over
  `ZMod 2`, and dominant Jacobian criteria for Zariski density (`neurovariety = Set.univ`) and
  constructible principal-open coverage over algebraically closed fields;
* Tarski–Seidenberg semialgebraic dimension upper bounds, closure dimension invariance, finite-fiber
  dimension preservation, and dimension bounds for linearly enumerated neural coefficient images
  over `ℝ`.

## Main declarations

* `PaperLib.Neuromanifold.polynomialMap`, `PaperLib.Neuromanifold.parameterJacobian`,
  `PaperLib.Neuromanifold.parameterDifferential`: polynomial evaluation map, Jacobian matrix, and
  `R`-linear differential.
* `PaperLib.Neuromanifold.polynomialDifferentialAt`,
  `PaperLib.Neuromanifold.idealZariskiTangentSubmodule`,
  `PaperLib.Neuromanifold.neurovarietyTangentSpace`: Zariski tangent submodule of an ideal and
  Zariski tangent space of a neurovariety.
* `PaperLib.Neuromanifold.sum_pderiv_bind₁_mul_eq`: dual-number chain rule for `MvPolynomial.bind₁`.
* `PaperLib.Neuromanifold.range_parameterDifferential_le_idealZariskiTangentSubmodule`,
  `PaperLib.Neuromanifold.range_parameterDifferential_le_neurovarietyTangentSpace`,
  `PaperLib.Neuromanifold.rank_parameterJacobian_le_finrank_neurovarietyTangentSpace`: infinitesimal
  tangent containment and Jacobian rank upper bounds.
* `PaperLib.Neuromanifold.not_range_parameterDifferential_le_zmodTwo`: finite-field (`ZMod 2`)
  sharpness counterexample to tangent containment without `[Infinite K]`.
* `PaperLib.Neuromanifold.vanishingIdeal_neurovariety_polynomialMap_eq_bot_of_surjective`,
  `PaperLib.Neuromanifold.neurovariety_polynomialMap_eq_univ_of_surjective`,
  `PaperLib.Neuromanifold.exists_ne_zero_setOf_eval_ne_zero_subset_range_of_surjective`: dominant
  Jacobian criteria for neurovariety filling and dense principal-open image containment.
* `PaperLib.IsSemialgebraicOn.semialgebraicDim_image_le`,
  `PaperLib.Neuromanifold.semialgebraicDim_image_polynomialMap_le`,
  `PaperLib.Neuromanifold.semialgebraicDim_closure_image_polynomialMap`,
  `PaperLib.Neuromanifold.semialgebraicDim_range_polynomialMap_le_min`,
  `PaperLib.Neuromanifold.semialgebraicDim_image_polynomialMap_of_finite`,
  `PaperLib.Neuromanifold.semialgebraicDim_image_equiv_polynomialCoefficientCoordinates_le`: real
  semialgebraic dimension bounds and finite-fiber dimension preservation.

## References

* Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* Robin Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York, 1977, ISBN `0-387-90244-9`,
  DOI `10.1007/978-1-4757-3849-0`.
* Joe Kileel, Matthew Trager, and Joan Bruna, *On the Expressive Power of Deep Polynomial Neural
  Networks*, Advances in Neural Information Processing Systems 32 (2019).
* Kathlén Kohn, Thomas Merkh, Guido Montúfar, and Matthew Trager, *Geometry of Linear Convolutional
  Networks*, SIAM Journal on Applied Algebra and Geometry 6 (2022), no. 3, 368–406,
  DOI `10.1137/21m1441183`.
-/

public section

noncomputable section

/-! ### Semialgebraic graph-projection dimension inequality -/

namespace PaperLib.IsSemialgebraicOn

/-- For any semialgebraic map `f : (Fin p → ℝ) → Fin m → ℝ` on `S ⊆ Fin p → ℝ`, the semialgebraic
dimension of `f '' S` does not exceed that of `S`. -/
theorem semialgebraicDim_image_le {p m : ℕ} {S : Set (Fin p → ℝ)}
    {f : (Fin p → ℝ) → Fin m → ℝ} (hf : TauCeti.IsSemialgebraicOn f S) :
    TauCeti.semialgebraicDim (f '' S) ≤ TauCeti.semialgebraicDim S := by
  let G := Fin.appendEquiv p m '' S.graphOn f
  have hmem (z : Fin (p + m) → ℝ) : z ∈ G ↔
      (z ∘ Fin.castAdd m) ∈ S ∧ f (z ∘ Fin.castAdd m) = z ∘ Fin.natAdd p := by
    simp [G, Equiv.image_eq_preimage_symm, Set.mem_graphOn, Function.comp_def]
  have hG : TauCeti.IsSemialgebraic G := by
    convert hf.graph.preimage_comp (finSumFinEquiv : Fin p ⊕ Fin m ≃ Fin (p + m)) using 1
    ext z
    rw [hmem, Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    rfl
  have hleft : (fun z : Fin (p + m) → ℝ ↦ z ∘ Fin.castAdd m) '' G = S := by
    simp [G, Set.image_image, Function.comp_def]
  have hright : (fun z : Fin (p + m) → ℝ ↦ z ∘ Fin.natAdd p) '' G = f '' S := by
    simp [G, Set.image_image, Function.comp_def]
  have hsingle (x : Fin p → ℝ) : {z ∈ G | z ∘ Fin.castAdd m = x}.Finite := by
    refine (Set.finite_singleton (Fin.append x (f x))).subset ?_
    rintro z ⟨hz, hzx⟩
    obtain ⟨_, hfx⟩ := (hmem z).1 hz
    exact (Fin.append_castAdd_natAdd (f := z)).symm.trans
      (congrArg₂ Fin.append hzx (hfx.symm.trans (congrArg f hzx)))
  calc
    TauCeti.semialgebraicDim (f '' S)
      = TauCeti.semialgebraicDim ((fun z : Fin (p + m) → ℝ ↦ z ∘ Fin.natAdd p) '' G) := by
          rw [hright]
    _ ≤ TauCeti.semialgebraicDim G := hG.semialgebraicDim_image_comp_le (Fin.natAdd p)
    _ = TauCeti.semialgebraicDim ((fun z : Fin (p + m) → ℝ ↦ z ∘ Fin.castAdd m) '' G) :=
          (hG.semialgebraicDim_image_comp_of_finite (Fin.castAdd m) hsingle).symm
    _ = TauCeti.semialgebraicDim S := by rw [hleft]

end PaperLib.IsSemialgebraicOn

namespace PaperLib.Neuromanifold

open TauCeti.Neuromanifold

/-! ### Polynomial coefficient maps, parameter Jacobians, and Zariski tangent spaces -/

section ParameterJacobian

variable {R W σ : Type*} [CommSemiring R]

/-- The polynomial coefficient map `w ↦ fun i ↦ eval w (Q i)` of `Q : σ → MvPolynomial W R`. -/
def polynomialMap (Q : σ → MvPolynomial W R) (w : W → R) : σ → R :=
  fun i ↦ MvPolynomial.eval w (Q i)

/-- Definitional expansion of `polynomialMap`. -/
theorem polynomialMap_def (Q : σ → MvPolynomial W R) (w : W → R) :
    polynomialMap Q w = fun i ↦ MvPolynomial.eval w (Q i) := by rfl

/-- Pointwise coordinate evaluation `polynomialMap Q w i = MvPolynomial.eval w (Q i)`. -/
@[simp, grind =]
theorem polynomialMap_apply (Q : σ → MvPolynomial W R) (w : W → R) (i : σ) :
    polynomialMap Q w i = MvPolynomial.eval w (Q i) := by rfl

/-- The bounded-degree monomial coefficient presentation `polynomialCoefficientCoordinates P` is
`polynomialMap` of `fun i ↦ (inputPolynomial P i.1).coeff i.2`. -/
theorem polynomialCoefficientCoordinates_eq_polynomialMap {X J : Type*} [Fintype J] [Finite X]
    (P : J → MvPolynomial (W ⊕ X) R) :
    polynomialCoefficientCoordinates P =
      polynomialMap (fun i ↦ (inputPolynomial P i.1).coeff i.2) := by
  funext w i
  rw [polynomialCoefficientCoordinates_apply, polynomialMap_apply]

/-- Evaluating `polynomialCoefficientTransform P T` via `polynomialMap` agrees with
`T ∘ polynomialCoefficientMap P`. -/
theorem polynomialMap_polynomialCoefficientTransform {X J : Type*} [Fintype J] [Finite X]
    (P : J → MvPolynomial (W ⊕ X) R)
    (T : (J → MvPolynomial.restrictTotalDegree X R (polynomialInputDegree P)) →ₗ[R] (σ → R)) :
    polynomialMap (polynomialCoefficientTransform P T) = T ∘ polynomialCoefficientMap P := by
  funext w i
  rw [polynomialMap_apply, eval_polynomialCoefficientTransform, Function.comp_apply]

/-- The parameter Jacobian matrix `J_Q(w) = TauCeti.jacobiMatrixAt Q w` with `(σ, a)`-entry
`eval w (pderiv a (Q i))`. -/
def parameterJacobian (Q : σ → MvPolynomial W R) (w : W → R) : Matrix σ W R :=
  TauCeti.jacobiMatrixAt Q w

/-- Definitional identification of `parameterJacobian` with `TauCeti.jacobiMatrixAt`. -/
theorem parameterJacobian_def (Q : σ → MvPolynomial W R) (w : W → R) :
    parameterJacobian Q w = TauCeti.jacobiMatrixAt Q w := by rfl

/-- Entrywise evaluation of `parameterJacobian Q w` at `(i, a)`. -/
@[simp, grind =]
theorem parameterJacobian_apply (Q : σ → MvPolynomial W R) (w : W → R) (i : σ) (a : W) :
    parameterJacobian Q w i a = MvPolynomial.eval w (MvPolynomial.pderiv a (Q i)) := by
  rw [parameterJacobian_def, TauCeti.jacobiMatrixAt_apply]

/-- The `R`-linear differential `d c_Q(w) : (W → R) →ₗ[R] (σ → R)` sending `v` to
`parameterJacobian Q w *ᵥ v`. -/
def parameterDifferential [Fintype W] (Q : σ → MvPolynomial W R) (w : W → R) :
    (W → R) →ₗ[R] (σ → R) :=
  (parameterJacobian Q w).mulVecLin

/-- Definitional identification of `parameterDifferential` with
`(parameterJacobian Q w).mulVecLin`. -/
theorem parameterDifferential_def [Fintype W] (Q : σ → MvPolynomial W R) (w : W → R) :
    parameterDifferential Q w = (parameterJacobian Q w).mulVecLin := by rfl

/-- Underlying function of `parameterDifferential Q w` as matrix-vector multiplication. -/
theorem coe_parameterDifferential [Fintype W] (Q : σ → MvPolynomial W R) (w : W → R) :
    ⇑(parameterDifferential Q w) = (parameterJacobian Q w).mulVec := by rfl

/-- Pointwise coordinate evaluation of `parameterDifferential Q w v` at `i`. -/
@[simp, grind =]
theorem parameterDifferential_apply [Fintype W] (Q : σ → MvPolynomial W R) (w v : W → R)
    (i : σ) :
    parameterDifferential Q w v i =
      ∑ a : W, MvPolynomial.eval w (MvPolynomial.pderiv a (Q i)) * v a := by
  rw [parameterDifferential_def, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [parameterJacobian_apply]

/-- Multivariate polynomial chain rule for `MvPolynomial.bind₁ Q f`, proved via dual-number
evaluation over `TrivSqZeroExt R R`. -/
theorem sum_pderiv_bind₁_mul_eq [Fintype W] [Fintype σ] (Q : σ → MvPolynomial W R)
    (f : MvPolynomial σ R) (w v : W → R) :
    ∑ a : W, MvPolynomial.eval w (MvPolynomial.pderiv a (MvPolynomial.bind₁ Q f)) * v a =
      ∑ i : σ, MvPolynomial.eval (polynomialMap Q w) (MvPolynomial.pderiv i f) *
        parameterDifferential Q w v i := by
  let dw : W → TrivSqZeroExt R R := fun a ↦ TrivSqZeroExt.inl (w a) + TrivSqZeroExt.inr (v a)
  let dz : σ → TrivSqZeroExt R R := fun i ↦
    TrivSqZeroExt.inl (polynomialMap Q w i) + TrivSqZeroExt.inr (parameterDifferential Q w v i)
  have hQ : (fun i ↦ MvPolynomial.aeval dw (Q i)) = dz := by
    funext σ
    rw [MvPolynomial.aeval_inl_add_inr]
    ext
    · rfl
    · simp only [dz, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, parameterDifferential_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlhs : (MvPolynomial.aeval dw (MvPolynomial.bind₁ Q f)).snd =
      ∑ a : W, MvPolynomial.eval w (MvPolynomial.pderiv a (MvPolynomial.bind₁ Q f)) * v a := by
    rw [MvPolynomial.aeval_inl_add_inr]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrhs : (MvPolynomial.aeval dz f).snd =
      ∑ i : σ, MvPolynomial.eval (polynomialMap Q w) (MvPolynomial.pderiv i f) *
        parameterDifferential Q w v i := by
    rw [MvPolynomial.aeval_inl_add_inr]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← hlhs, ← hrhs, MvPolynomial.aeval_bind₁, hQ]

end ParameterJacobian

section ZariskiTangent

variable {R W σ : Type*} [CommRing R] [Fintype σ]

/-- Linear functional `u ↦ ∑ i, eval z (pderiv i f) * u i` giving the formal differential of
`f : MvPolynomial σ R` at `z : σ → R`. -/
def polynomialDifferentialAt (f : MvPolynomial σ R) (z : σ → R) : (σ → R) →ₗ[R] R where
  toFun u := ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i
  map_add' u₁ u₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional expansion of `polynomialDifferentialAt`. -/
theorem polynomialDifferentialAt_def (f : MvPolynomial σ R) (z : σ → R) (u : σ → R) :
    polynomialDifferentialAt f z u =
      ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i := by rfl

/-- Pointwise evaluation of `polynomialDifferentialAt f z` at tangent vector `u`. -/
@[simp, grind =]
theorem polynomialDifferentialAt_apply (f : MvPolynomial σ R) (z u : σ → R) :
    polynomialDifferentialAt f z u =
      ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i := by rfl

/-- The ideal Zariski tangent submodule `T_z(I) ⊆ σ → R` consisting of vectors `u` annihilated by
the formal differentials at `z` of all polynomials `f ∈ I`. -/
def idealZariskiTangentSubmodule (I : Ideal (MvPolynomial σ R)) (z : σ → R) :
    Submodule R (σ → R) where
  carrier :=
    {u : σ → R | ∀ f ∈ I, ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i = 0}
  zero_mem' := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ f hf := by
    simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_zero] using
      congrArg₂ (· + ·) (hu₁ f hf) (hu₂ f hf)
  smul_mem' c {u} hu f hf := by
    have h := congrArg (c * ·) (hu f hf)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Definitional carrier formula for `idealZariskiTangentSubmodule`. -/
theorem idealZariskiTangentSubmodule_def (I : Ideal (MvPolynomial σ R)) (z : σ → R) :
    (idealZariskiTangentSubmodule I z : Set (σ → R)) =
      {u : σ → R | ∀ f ∈ I, ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i = 0} :=
  by rfl

/-- Membership characterization for `idealZariskiTangentSubmodule I z`. -/
@[grind =]
theorem mem_idealZariskiTangentSubmodule_iff {I : Ideal (MvPolynomial σ R)} {z u : σ → R} :
    u ∈ idealZariskiTangentSubmodule I z ↔
      ∀ f ∈ I, ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i = 0 := Iff.rfl

/-- The Zariski tangent submodule of the zero ideal `⊥` is the full ambient module `⊤`. -/
@[simp]
theorem idealZariskiTangentSubmodule_bot (z : σ → R) :
    idealZariskiTangentSubmodule (⊥ : Ideal (MvPolynomial σ R)) z = ⊤ := by
  ext u
  simp [mem_idealZariskiTangentSubmodule_iff]

/-- The Zariski tangent submodule of the unit ideal `⊤` is the trivial submodule `⊥`. -/
@[simp]
theorem idealZariskiTangentSubmodule_top (z : σ → R) :
    idealZariskiTangentSubmodule (⊤ : Ideal (MvPolynomial σ R)) z = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro u hu
  ext i₀
  have hX := mem_idealZariskiTangentSubmodule_iff.mp hu (MvPolynomial.X i₀) Submodule.mem_top
  simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hX

/-- Enlarging the ideal shrinks `idealZariskiTangentSubmodule`. -/
theorem idealZariskiTangentSubmodule_antitone (z : σ → R) :
    Antitone (fun I : Ideal (MvPolynomial σ R) ↦ idealZariskiTangentSubmodule I z) :=
  fun _ _ hIJ _ hu f hf ↦ hu f (hIJ hf)

/-- At a common zero `z` of a generating set `S ⊆ MvPolynomial σ R`, membership in
`idealZariskiTangentSubmodule (Ideal.span S) z` reduces to vanishing on the generators `g ∈ S`. -/
theorem mem_idealZariskiTangentSubmodule_span_iff {S : Set (MvPolynomial σ R)} {z : σ → R}
    (hz : ∀ g ∈ S, MvPolynomial.eval z g = 0) {u : σ → R} :
    u ∈ idealZariskiTangentSubmodule (Ideal.span S) z ↔
      ∀ g ∈ S, ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i g) * u i = 0 := by
  refine ⟨fun hu g hg ↦ hu g (Ideal.subset_span hg), fun hu f hf ↦ ?_⟩
  suffices hboth : MvPolynomial.eval z f = 0 ∧
      ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i = 0 from hboth.2
  refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.eval z p = 0 ∧
      ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i p) * u i = 0)
    (fun g hg ↦ ⟨hz g hg, hu g hg⟩) ⟨by simp, by simp⟩
    (fun p q _ _ hp hq ↦ ⟨by simp [hp.1, hq.1], ?_⟩) (fun q p _ hp ↦ ⟨by simp [hp.1], ?_⟩) hf
  · simp only [map_add, add_mul, Finset.sum_add_distrib, hp.2, hq.2, add_zero]
  · simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, hp.1, zero_mul, add_zero]
    calc
      ∑ x : σ, MvPolynomial.eval z q * MvPolynomial.eval z ((MvPolynomial.pderiv x) p) * u x
        = MvPolynomial.eval z q *
            ∑ x : σ, MvPolynomial.eval z ((MvPolynomial.pderiv x) p) * u x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hp.2, mul_zero]

/-- At a common zero `z` of `S`, `idealZariskiTangentSubmodule (Ideal.span S) z` is the
intersection of the kernels of `polynomialDifferentialAt g z` over `g ∈ S`. -/
theorem idealZariskiTangentSubmodule_span {S : Set (MvPolynomial σ R)} {z : σ → R}
    (hz : ∀ g ∈ S, MvPolynomial.eval z g = 0) :
    idealZariskiTangentSubmodule (Ideal.span S) z =
      ⨅ g ∈ S, LinearMap.ker (polynomialDifferentialAt g z) := by
  ext u
  simp [mem_idealZariskiTangentSubmodule_span_iff hz]

/-- Positive witness on `Fin 2 → R`: `![0, 1]` lies in the Zariski tangent submodule of
`Ideal.span {X 0}` at the origin. -/
theorem vec_zero_one_mem_idealZariskiTangentSubmodule_span_X_zero :
    ![(0 : R), 1] ∈
      idealZariskiTangentSubmodule
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) R)}) 0 := by
  rw [mem_idealZariskiTangentSubmodule_span_iff (by simp)]
  intro g hg
  rw [Set.mem_singleton_iff.mp hg, Fin.sum_univ_two]
  simp [MvPolynomial.pderiv_X]

/-- Negative witness on `Fin 2 → R` (`[Nontrivial R]`): `![1, 0]` does not lie in the Zariski
tangent submodule of `Ideal.span {X 0}` at the origin. -/
theorem vec_one_zero_notMem_idealZariskiTangentSubmodule_span_X_zero [Nontrivial R] :
    ![(1 : R), 0] ∉
      idealZariskiTangentSubmodule
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) R)}) 0 := by
  rw [mem_idealZariskiTangentSubmodule_span_iff (by simp)]
  intro h
  have h0 := h (MvPolynomial.X 0) (Set.mem_singleton _)
  rw [Fin.sum_univ_two] at h0
  simp [MvPolynomial.pderiv_X] at h0

/-- Algebraic ideal tangent containment: if `bind₁ Q f = 0` for every `f ∈ I`, then the image of
`parameterDifferential Q w` lies inside `idealZariskiTangentSubmodule I (polynomialMap Q w)`. -/
theorem range_parameterDifferential_le_idealZariskiTangentSubmodule [Fintype W]
    {Q : σ → MvPolynomial W R} {I : Ideal (MvPolynomial σ R)}
    (hI : ∀ f ∈ I, MvPolynomial.bind₁ Q f = 0) (w : W → R) :
    LinearMap.range (parameterDifferential Q w) ≤
      idealZariskiTangentSubmodule I (polynomialMap Q w) := by
  rintro _ ⟨v, rfl⟩
  rw [mem_idealZariskiTangentSubmodule_iff]
  intro f hf
  rw [← sum_pderiv_bind₁_mul_eq, hI f hf]
  simp

end ZariskiTangent

section NeurovarietyTangent

variable {K α W σ : Type*} [Field K]

/-- Over any field `K`, the rank of `parameterJacobian Q w` is at most `Fintype.card W`. -/
theorem rank_parameterJacobian_le_card [Fintype W] (Q : σ → MvPolynomial W K) (w : W → K) :
    (parameterJacobian Q w).rank ≤ Fintype.card W := by
  rw [Matrix.rank]
  exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)

/-- Over an infinite field `K`, every `f ∈ vanishingIdeal K (neurovariety (polynomialMap Q))`
vanishes identically after substituting `Q`. -/
theorem bind₁_eq_zero_of_mem_vanishingIdeal_neurovariety [Infinite K] {Q : σ → MvPolynomial W K}
    {f : MvPolynomial σ K}
    (hf : f ∈ MvPolynomial.vanishingIdeal K (neurovariety (polynomialMap Q))) :
    MvPolynomial.bind₁ Q f = 0 := by
  rw [vanishingIdeal_neurovariety, MvPolynomial.mem_vanishingIdeal_iff] at hf
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
  exact hf (polynomialMap Q w) ⟨w, rfl⟩

variable [Fintype σ]

/-- The Zariski tangent space `T_z V(c)` of `neurovariety c` at `z : σ → K`, defined as the ideal
Zariski tangent submodule of `MvPolynomial.vanishingIdeal K (neurovariety c)`. -/
def neurovarietyTangentSpace (c : α → σ → K) (z : σ → K) : Submodule K (σ → K) :=
  idealZariskiTangentSubmodule (MvPolynomial.vanishingIdeal K (neurovariety c)) z

/-- Definitional expansion of `neurovarietyTangentSpace`. -/
theorem neurovarietyTangentSpace_def (c : α → σ → K) (z : σ → K) :
    neurovarietyTangentSpace c z =
      idealZariskiTangentSubmodule (MvPolynomial.vanishingIdeal K (neurovariety c)) z := by rfl

/-- Membership characterization for `neurovarietyTangentSpace c z`. -/
@[grind =]
theorem mem_neurovarietyTangentSpace_iff {c : α → σ → K} {z u : σ → K} :
    u ∈ neurovarietyTangentSpace c z ↔
      ∀ f ∈ MvPolynomial.vanishingIdeal K (neurovariety c),
        ∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i f) * u i = 0 := Iff.rfl

/-- Because `neurovariety c` and `Set.range c` share the same vanishing ideal,
`neurovarietyTangentSpace c z` agrees with the tangent submodule of `vanishingIdeal K (range c)`. -/
theorem neurovarietyTangentSpace_eq_vanishingIdeal_range (c : α → σ → K) (z : σ → K) :
    neurovarietyTangentSpace c z =
      idealZariskiTangentSubmodule (MvPolynomial.vanishingIdeal K (Set.range c)) z := by
  rw [neurovarietyTangentSpace_def, vanishingIdeal_neurovariety]

/-- The dimension of `neurovarietyTangentSpace c z` is at most the ambient coordinate count
`Fintype.card σ`. -/
theorem finrank_neurovarietyTangentSpace_le_card (c : α → σ → K) (z : σ → K) :
    Module.finrank K (neurovarietyTangentSpace c z) ≤ Fintype.card σ :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)

variable [Infinite K]

/-- Over an infinite field `K`, the image of `parameterDifferential Q w` is contained in
`neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q w)`. -/
theorem range_parameterDifferential_le_neurovarietyTangentSpace [Fintype W]
    (Q : σ → MvPolynomial W K) (w : W → K) :
    LinearMap.range (parameterDifferential Q w) ≤
      neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q w) :=
  range_parameterDifferential_le_idealZariskiTangentSubmodule
    (fun _ hf ↦ bind₁_eq_zero_of_mem_vanishingIdeal_neurovariety hf) w

/-- Over an infinite field `K`, the rank of `parameterJacobian Q w` is bounded above by the
`K`-dimension of `neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q w)`. -/
theorem rank_parameterJacobian_le_finrank_neurovarietyTangentSpace [Fintype W]
    (Q : σ → MvPolynomial W K) (w : W → K) :
    (parameterJacobian Q w).rank ≤
      Module.finrank K (neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q w)) := by
  rw [Matrix.rank, ← parameterDifferential_def]
  exact Submodule.finrank_mono (range_parameterDifferential_le_neurovarietyTangentSpace Q w)

/-- Specialization of tangent containment to jointly polynomial neural models `P`: the parameter
differential of the monomial coefficient polynomials lands in the neurovariety Zariski tangent
space of `polynomialCoefficientCoordinates P`. -/
theorem range_parameterDifferential_polynomialCoefficientCoordinates_le
    {X J : Type*} [Fintype W] [Fintype J] [Finite X] (P : J → MvPolynomial (W ⊕ X) K)
    [Fintype (J × {s : X →₀ ℕ // s.degree ≤ polynomialInputDegree P})] (w : W → K) :
    LinearMap.range
        (parameterDifferential (fun i : J × {s : X →₀ ℕ // s.degree ≤ polynomialInputDegree P} ↦
          (inputPolynomial P i.1).coeff i.2) w) ≤
      neurovarietyTangentSpace (polynomialCoefficientCoordinates P)
        (polynomialCoefficientCoordinates P w) := by
  rw [polynomialCoefficientCoordinates_eq_polynomialMap P]
  exact range_parameterDifferential_le_neurovarietyTangentSpace _ w

end NeurovarietyTangent

/-! ### Finite-field sharpness (`ZMod 2`) and dominant Jacobian criteria -/

section ZModTwoSharpness

/-- Over `ZMod 2`, `X () ^ 2 - X ()` belongs to the vanishing ideal of the neurovariety of the
identity univariate polynomial parametrization `fun _ : Unit ↦ X ()`. -/
theorem mem_vanishingIdeal_neurovariety_zmodTwo_id :
    (MvPolynomial.X () ^ 2 - MvPolynomial.X () : MvPolynomial Unit (ZMod 2)) ∈
      MvPolynomial.vanishingIdeal (ZMod 2)
        (neurovariety (polynomialMap
          fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2)))) := by
  rw [vanishingIdeal_neurovariety, MvPolynomial.mem_vanishingIdeal_iff]
  intro y _
  simp only [map_sub, map_pow, MvPolynomial.aeval_X]
  generalize y () = t
  fin_cases t <;> decide

/-- Over `ZMod 2`, the neurovariety Zariski tangent space of the identity parametrization at `0` is
the zero submodule `⊥`. -/
theorem neurovarietyTangentSpace_zmodTwo_id_zero :
    neurovarietyTangentSpace
        (polynomialMap fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2)))
        (polynomialMap
          (fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2))) 0) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  have hmem := mem_neurovarietyTangentSpace_iff.mp hu _ mem_vanishingIdeal_neurovariety_zmodTwo_id
  ext ⟨⟩
  simpa [Derivation.leibniz_pow] using hmem

/-- Sharpness of `[Infinite K]` in `range_parameterDifferential_le_neurovarietyTangentSpace`: over
`ZMod 2`, the differential image of `fun _ : Unit ↦ X ()` at `0` is not contained in the
neurovariety Zariski tangent space. -/
theorem not_range_parameterDifferential_le_zmodTwo :
    ¬ (LinearMap.range
          (parameterDifferential
            (fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2))) 0) ≤
        neurovarietyTangentSpace
          (polynomialMap fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2)))
          (polynomialMap (fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2))) 0)) := by
  intro hle
  have hv : parameterDifferential
      (fun _ : Unit ↦ (MvPolynomial.X () : MvPolynomial Unit (ZMod 2))) 0 (fun _ ↦ 1) ∈
      (⊥ : Submodule (ZMod 2) (Unit → ZMod 2)) := by
    rw [← neurovarietyTangentSpace_zmodTwo_id_zero]
    exact hle ⟨fun _ ↦ 1, rfl⟩
  rw [Submodule.mem_bot] at hv
  have h1 := congrFun hv ()
  simp at h1

end ZModTwoSharpness

section DominantFilling

/-- If `parameterDifferential Q w₀` is surjective at a single parameter `w₀` over a commutative
ring `R`, then the coordinate polynomials `Q` are algebraically independent over `R`. -/
theorem algebraicIndependent_of_surjective_parameterDifferential {R W σ : Type*} [CommRing R]
    [Fintype W] [Finite σ] {Q : σ → MvPolynomial W R} {w₀ : W → R}
    (hsurj : Function.Surjective (parameterDifferential Q w₀)) :
    AlgebraicIndependent R Q :=
  TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
    (by rwa [coe_parameterDifferential, parameterJacobian_def] at hsurj)

/-- Over an infinite field `K`, if `parameterDifferential Q w₀` is surjective at a single parameter
`w₀`, then `vanishingIdeal K (neurovariety (polynomialMap Q)) = ⊥`. -/
theorem vanishingIdeal_neurovariety_polynomialMap_eq_bot_of_surjective {K W σ : Type*} [Field K]
    [Infinite K] [Fintype W] [Finite σ] {Q : σ → MvPolynomial W K} {w₀ : W → K}
    (hsurj : Function.Surjective (parameterDifferential Q w₀)) :
    MvPolynomial.vanishingIdeal K (neurovariety (polynomialMap Q)) = ⊥ := by
  rw [vanishingIdeal_neurovariety, eq_bot_iff]
  intro q hq
  rw [Ideal.mem_bot]
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt
    (by rwa [coe_parameterDifferential, parameterJacobian_def] at hsurj) fun x ↦ ?_
  rw [← polynomialMap_def]
  simpa only [MvPolynomial.aeval_eq_eval] using
    MvPolynomial.mem_vanishingIdeal_iff.mp hq (polynomialMap Q x) ⟨x, rfl⟩

/-- Over an infinite field `K`, if `parameterDifferential Q w₀` is surjective at a single parameter
`w₀`, then `neurovariety (polynomialMap Q) = Set.univ`. -/
theorem neurovariety_polynomialMap_eq_univ_of_surjective {K W σ : Type*} [Field K] [Infinite K]
    [Fintype W] [Finite σ] {Q : σ → MvPolynomial W K} {w₀ : W → K}
    (hsurj : Function.Surjective (parameterDifferential Q w₀)) :
    neurovariety (polynomialMap Q) = Set.univ := by
  have hvan := vanishingIdeal_neurovariety_polynomialMap_eq_bot_of_surjective hsurj
  rw [vanishingIdeal_neurovariety] at hvan
  rw [neurovariety_def, MvPolynomial.zariskiClosure_apply, hvan, MvPolynomial.zeroLocus_bot,
    Set.top_eq_univ]

/-- Over an algebraically closed field `K`, if `parameterDifferential Q w₀` is surjective at one
parameter `w₀`, then `Set.range (polynomialMap Q)` contains a nonempty principal open set
`{z | eval z g ≠ 0}` (`g ≠ 0`). -/
theorem exists_ne_zero_setOf_eval_ne_zero_subset_range_of_surjective {K W σ : Type*} [Field K]
    [IsAlgClosed K] [Fintype W] [Finite σ] {Q : σ → MvPolynomial W K} {w₀ : W → K}
    (hsurj : Function.Surjective (parameterDifferential Q w₀)) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      {z : σ → K | MvPolynomial.eval z g ≠ 0} ⊆ Set.range (polynomialMap Q) :=
  (algebraicIndependent_of_surjective_parameterDifferential
    hsurj).exists_ne_zero_setOf_eval_ne_zero_subset_range

/-- For the real scalar quadratic parametrization `Q = fun _ : Unit ↦ X () ^ 2`, the differential
at `w₀ = fun _ ↦ 1` is surjective (giving `rank = 1` and `neurovariety = Set.univ`). -/
theorem surjective_parameterDifferential_realSq_one :
    Function.Surjective
      (parameterDifferential (fun _ : Unit ↦ (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℝ))
        (fun _ ↦ 1)) := by
  intro y
  refine ⟨fun _ ↦ y () / 2, ?_⟩
  ext ⟨⟩
  simp [Derivation.leibniz_pow]
  ring

/-- For the real scalar quadratic parametrization `Q = fun _ : Unit ↦ X () ^ 2`, at the singular
parameter `w₀ = 0` the Jacobian rank (`0`) is strictly smaller than the neurovariety Zariski
tangent dimension (`1`). -/
theorem rank_parameterJacobian_realSq_zero_lt_finrank :
    (parameterJacobian (fun _ : Unit ↦ (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℝ)) 0).rank <
      Module.finrank ℝ
        (neurovarietyTangentSpace
          (polynomialMap fun _ : Unit ↦ (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℝ))
          (polynomialMap (fun _ : Unit ↦ (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℝ)) 0)) := by
  let Q : Unit → MvPolynomial Unit ℝ := fun _ ↦ MvPolynomial.X () ^ 2
  have hjac : parameterJacobian Q 0 = 0 := by
    ext ⟨⟩ ⟨⟩
    simp [Q, Derivation.leibniz_pow]
  have hvan : MvPolynomial.vanishingIdeal ℝ (neurovariety (polynomialMap Q)) = ⊥ :=
    vanishingIdeal_neurovariety_polynomialMap_eq_bot_of_surjective
      surjective_parameterDifferential_realSq_one
  have htan : neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q 0) = ⊤ := by
    rw [neurovarietyTangentSpace_def, hvan, idealZariskiTangentSubmodule_bot]
  change (parameterJacobian Q 0).rank <
    Module.finrank ℝ (neurovarietyTangentSpace (polynomialMap Q) (polynomialMap Q 0))
  rw [hjac, Matrix.rank_zero, htan, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unit]
  exact Nat.zero_lt_one

end DominantFilling

/-! ### Real semialgebraic dimension bounds for polynomial coefficient images -/

section SemialgebraicDimension

/-- Over `ℝ`, every finite-target `polynomialMap Q` is semialgebraic on any semialgebraic parameter
set `S`. -/
theorem isSemialgebraicOn_polynomialMap {W σ : Type*} [Finite σ] (Q : σ → MvPolynomial W ℝ)
    {S : Set (W → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraicOn (polynomialMap Q) S :=
  TauCeti.isSemialgebraicOn_eval Q hs

/-- Over `ℝ`, the image `polynomialMap Q '' S` of any semialgebraic parameter set `S ⊆ Fin p → ℝ`
is semialgebraic. -/
theorem isSemialgebraic_image_polynomialMap {p m : ℕ} (Q : Fin m → MvPolynomial (Fin p) ℝ)
    {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (polynomialMap Q '' S) :=
  hs.image_eval Q

/-- Over `ℝ`, the Euclidean closure `closure (polynomialMap Q '' S)` of the coefficient image of a
semialgebraic parameter set `S` is semialgebraic. -/
theorem isSemialgebraic_closure_image_polynomialMap {p m : ℕ}
    (Q : Fin m → MvPolynomial (Fin p) ℝ) {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (closure (polynomialMap Q '' S)) :=
  (isSemialgebraic_image_polynomialMap Q hs).closure

/-- Over `ℝ`, the semialgebraic dimension of `polynomialMap Q '' S` is at most the semialgebraic
dimension of `S`. -/
theorem semialgebraicDim_image_polynomialMap_le {p m : ℕ} (Q : Fin m → MvPolynomial (Fin p) ℝ)
    {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.semialgebraicDim (polynomialMap Q '' S) ≤ TauCeti.semialgebraicDim S :=
  PaperLib.IsSemialgebraicOn.semialgebraicDim_image_le (isSemialgebraicOn_polynomialMap Q hs)

/-- Over `ℝ`, taking the Euclidean closure preserves the semialgebraic dimension of
`polynomialMap Q '' S`. -/
theorem semialgebraicDim_closure_image_polynomialMap {p m : ℕ}
    (Q : Fin m → MvPolynomial (Fin p) ℝ) {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.semialgebraicDim (closure (polynomialMap Q '' S)) =
      TauCeti.semialgebraicDim (polynomialMap Q '' S) :=
  (isSemialgebraic_image_polynomialMap Q hs).semialgebraicDim_closure

/-- Over `ℝ`, the full realized coefficient image `Set.range (polynomialMap Q)` has semialgebraic
dimension at most `min p m`. -/
theorem semialgebraicDim_range_polynomialMap_le_min {p m : ℕ}
    (Q : Fin m → MvPolynomial (Fin p) ℝ) :
    TauCeti.semialgebraicDim (Set.range (polynomialMap Q)) ≤
      min (p : WithBot ℕ∞) (m : WithBot ℕ∞) := by
  rw [← Set.image_univ]
  refine le_min ?_ (TauCeti.semialgebraicDim_le _)
  exact (semialgebraicDim_image_polynomialMap_le Q TauCeti.isSemialgebraic_univ).trans_eq
    TauCeti.semialgebraicDim_univ

/-- Finite-fiber dimension preservation: if `S ⊆ Fin p → ℝ` is semialgebraic and every fiber
`{w ∈ S | polynomialMap Q w = z}` is finite, then `polynomialMap Q '' S` has the same semialgebraic
dimension as `S`. -/
theorem semialgebraicDim_image_polynomialMap_of_finite {p m : ℕ}
    (Q : Fin m → MvPolynomial (Fin p) ℝ) {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S)
    (hfin : ∀ z, {w ∈ S | polynomialMap Q w = z}.Finite) :
    TauCeti.semialgebraicDim (polynomialMap Q '' S) = TauCeti.semialgebraicDim S :=
  (isSemialgebraicOn_polynomialMap Q hs).semialgebraicDim_image_of_finite hfin

private lemma equiv_comp_polynomialCoefficientCoordinates_eq {p m : ℕ} {J I : Type*} [Fintype J]
    [Finite I] (P : J → MvPolynomial (Fin p ⊕ I) ℝ)
    (e : (J × {s : I →₀ ℕ // s.degree ≤ polynomialInputDegree P} → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    e ∘ polynomialCoefficientCoordinates P =
      polynomialMap (polynomialCoefficientTransform P
        (e.toLinearMap.comp
          (MvPolynomial.boundedCoefficientEquiv I ℝ J (polynomialInputDegree P)).toLinearMap)) := by
  funext w
  rw [polynomialMap_polynomialCoefficientTransform, Function.comp_apply, Function.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  congr 1
  funext i
  rw [polynomialCoefficientCoordinates_apply, MvPolynomial.boundedCoefficientEquiv_apply,
    coeff_polynomialCoefficientMap]

/-- For any jointly polynomial neural model `P : J → MvPolynomial (Fin p ⊕ I) ℝ`, any linear
enumeration `e` of its bounded-degree coefficient space into `Fin m → ℝ`, and any semialgebraic
parameter set `S ⊆ Fin p → ℝ`, `(e ∘ polynomialCoefficientCoordinates P) '' S`
is semialgebraic. -/
theorem isSemialgebraic_image_equiv_polynomialCoefficientCoordinates {p m : ℕ} {J I : Type*}
    [Fintype J] [Finite I] (P : J → MvPolynomial (Fin p ⊕ I) ℝ)
    (e : (J × {s : I →₀ ℕ // s.degree ≤ polynomialInputDegree P} → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic ((e ∘ polynomialCoefficientCoordinates P) '' S) := by
  rw [equiv_comp_polynomialCoefficientCoordinates_eq P e]
  exact isSemialgebraic_image_polynomialMap _ hs

/-- For any jointly polynomial neural model `P : J → MvPolynomial (Fin p ⊕ I) ℝ`, any linear
enumeration `e` into `Fin m → ℝ`, and any semialgebraic parameter set `S ⊆ Fin p → ℝ`, the
semialgebraic dimension of `(e ∘ polynomialCoefficientCoordinates P) '' S` is at most
`min (semialgebraicDim S) m`. -/
theorem semialgebraicDim_image_equiv_polynomialCoefficientCoordinates_le {p m : ℕ} {J I : Type*}
    [Fintype J] [Finite I] (P : J → MvPolynomial (Fin p ⊕ I) ℝ)
    (e : (J × {s : I →₀ ℕ // s.degree ≤ polynomialInputDegree P} → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    {S : Set (Fin p → ℝ)} (hs : TauCeti.IsSemialgebraic S) :
    TauCeti.semialgebraicDim ((e ∘ polynomialCoefficientCoordinates P) '' S) ≤
      min (TauCeti.semialgebraicDim S) (m : WithBot ℕ∞) := by
  rw [equiv_comp_polynomialCoefficientCoordinates_eq P e]
  exact le_min (semialgebraicDim_image_polynomialMap_le _ hs) (TauCeti.semialgebraicDim_le _)

end SemialgebraicDimension

end PaperLib.Neuromanifold
