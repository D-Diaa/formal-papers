module

public import PaperLib.NumberTheory.IwasawaTateTwistFitting.FittingCharacteristic
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.TateTwistAction
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Fitting Ideal Specialization under Tate Twists

Let $\mathcal{O}$ be a local ring complete for its maximal ideal $\mathfrak{m}_{\mathcal{O}}$ and
let $u \in \mathcal{O}^\times$ be a principal unit ($u - 1 \in \mathfrak{m}_{\mathcal{O}}$).
Working over $\Lambda = \mathcal{O}\llbracket X \rrbracket$ using standard Lean axioms only, this
module develops the specialization theory of Fitting ideals under Tate twists:

1. **Twisted specialization homomorphisms (`NumberTheory.IwasawaTateTwistFitting.evalTwistAlgHom`,
  `NumberTheory.IwasawaTateTwistFitting.evalTwistHom`)**:
   Evaluation at $X = u^{-j} - 1$ (equivalently $1 + X \mapsto u^{-j}$), defined as the
   composition `PowerSeries.constantCoeff ∘ σ_{-j}`, with kernel `(1 + X - u^{-j})` and
   compatibility with continuous power-series evaluation `PowerSeries.aeval`.
2. **Tate-twist transformation of Fitting ideals and
  `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule`**:
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_tateTwist`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_tateTwist_eq_comap`,
   `NumberTheory.IwasawaTateTwistFitting.mem_pseudoNullSubmodule_tateTwist_iff`, and
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_pseudoNullSubmodule_tateTwist`, showing
   $\mathrm{Fitt}_k^{\Lambda}(M(j)) = \sigma_{-j}(\mathrm{Fitt}_k^{\Lambda}(M))$ and
   $\mathrm{Fitt}_k^{\Lambda}(M(j)_{\mathrm{pn}}) =
   \sigma_{-j}(\mathrm{Fitt}_k^{\Lambda}(M_{\mathrm{pn}}))$.
3. **Specialization to coinvariants and finite-level group algebras**:
   `NumberTheory.IwasawaTateTwistFitting.specializationFitting_X_eq`,
   `NumberTheory.IwasawaTateTwistFitting.specializationFitting_eq`,
   `NumberTheory.IwasawaTateTwistFitting.specializationFitting_quotient_span_eq`, and
   `NumberTheory.IwasawaTateTwistFitting.specializationFitting_level_eq`,
   identifying $\mathrm{Fitt}_k^{\mathcal{O}}(M(j)_\Gamma)$ with the specialization of
   $\mathrm{Fitt}_k^{\Lambda}(M)$ at $X = u^{-j} - 1$, as well as general quotients
   $M(j) / g M(j)$ and finite-level quotients along `TauCeti.Iwasawa.levelEquiv`.
4. **Concrete `[Nontrivial]` Eisenstein twisted specialization witness over
   $\mathbb{Z}_p\llbracket X \rrbracket$**:
   `padicInt_eisenstein_tateTwist_specializationFitting_witness`
   on
   $M = \mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p)$ with $u = 1 + p \in \mathbb{Z}_p^\times$.
-/

public section

open IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

open Iwasawa (omegaSeries omegaSeries_eq_one_add_X_pow_sub_one)

namespace NumberTheory.IwasawaTateTwistFitting

/-! ### 1. Augmentation Equivalence and Twisted Specialization Homomorphisms -/

section EvalTwistHom

section CommRingAug

variable (O : Type*) [CommRing O]

/-- Canonical `O`-algebra isomorphism `O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)} ≃ₐ[O] O` induced by
`PowerSeries.constantCoeff`. -/
noncomputable def augEquiv :
    (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) ≃ₐ[O] O where
  toFun := Ideal.Quotient.lift _ PowerSeries.constantCoeff fun _ hf ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp
  invFun r := Ideal.Quotient.mk _ (PowerSeries.C r)
  left_inv q := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f), ?_⟩
    have h := PowerSeries.eq_X_mul_shift_add_const f
    linear_combination -h
  right_inv _ := by simp
  map_mul' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul (Ideal.Quotient.mk _), Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk, map_mul]
  map_add' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add (Ideal.Quotient.mk _), Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk, map_add]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply O O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk, PowerSeries.algebraMap_eq,
      PowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- `RingHomInvPair` for `augEquiv O` and its `.symm`. -/
instance instRingHomInvPairAugEquiv :
    RingHomInvPair (augEquiv O : O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)} →+* O)
      ((augEquiv O).symm : O →+* O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) :=
  ⟨RingHom.ext fun _ ↦ (augEquiv O).symm_apply_apply _,
   RingHom.ext fun _ ↦ (augEquiv O).apply_symm_apply _⟩

/-- `RingHomInvPair` for `(augEquiv O).symm` and `augEquiv O`. -/
instance instRingHomInvPairAugEquivSymm :
    RingHomInvPair ((augEquiv O).symm : O →+* O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
      (augEquiv O : O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)} →+* O) :=
  ⟨RingHom.ext fun _ ↦ (augEquiv O).apply_symm_apply _,
   RingHom.ext fun _ ↦ (augEquiv O).symm_apply_apply _⟩

variable {O}

/-- Applying `augEquiv O` to a quotient class `Ideal.Quotient.mk _ f` returns
`PowerSeries.constantCoeff f`. -/
@[simp, grind =]
theorem augEquiv_mk (f : O⟦X⟧) :
    augEquiv O (Ideal.Quotient.mk _ f) = PowerSeries.constantCoeff f := by rfl

/-- Applying `(augEquiv O).symm` to `r : O` returns the quotient class of `PowerSeries.C r`. -/
@[simp, grind =]
theorem augEquiv_symm_apply (r : O) :
    (augEquiv O).symm r = Ideal.Quotient.mk _ (PowerSeries.C r) := by rfl

end CommRingAug

section LocalComplete

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)

/-- The twisted specialization `O`-algebra homomorphism `O⟦X⟧ →ₐ[O] O` sending
`1 + X ↦ u ^ (-j)` (`X ↦ u ^ (-j) - 1`), defined as `PowerSeries.constantCoeff ∘ σ_{-j}`. -/
noncomputable def evalTwistAlgHom : O⟦X⟧ →ₐ[O] O where
  toRingHom := PowerSeries.constantCoeff.comp
    (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)
  commutes' r := by
    change PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) (PowerSeries.C r)) = r
    rw [tateTwistAlgEquiv_C, PowerSeries.constantCoeff_C]

/-- The twisted specialization ring homomorphism `O⟦X⟧ →+* O` sending `1 + X ↦ u ^ (-j)`
(`X ↦ u ^ (-j) - 1`). -/
noncomputable def evalTwistHom : O⟦X⟧ →+* O :=
  (evalTwistAlgHom O u hu j).toRingHom

variable {O u hu j}

/-- Applying `evalTwistAlgHom` evaluates `constantCoeff (σ_{-j} f)`. -/
theorem evalTwistAlgHom_apply (f : O⟦X⟧) :
    evalTwistAlgHom O u hu j f =
      PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) := by rfl

/-- Coercing `evalTwistAlgHom` to a ring homomorphism yields `evalTwistHom`. -/
@[simp, grind =]
theorem toRingHom_evalTwistAlgHom :
    (evalTwistAlgHom O u hu j : O⟦X⟧ →+* O) = evalTwistHom O u hu j := by rfl

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.evalTwistHom`. -/
theorem evalTwistHom_def :
    evalTwistHom O u hu j =
      PowerSeries.constantCoeff.comp (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) := by rfl

/-- Applied form of `NumberTheory.IwasawaTateTwistFitting.evalTwistHom`:
`evalTwistHom O u hu j f = PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)`. -/
theorem evalTwistHom_apply (f : O⟦X⟧) :
    evalTwistHom O u hu j f =
      PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) := by rfl

/-- `evalTwistHom O u hu j` maps `X` to `u ^ (-j) - 1`. -/
@[simp, grind =]
theorem evalTwistHom_X :
    evalTwistHom O u hu j (PowerSeries.X : O⟦X⟧) = ((u ^ (-j) : Oˣ) : O) - 1 := by
  simp [evalTwistHom_apply]

/-- `evalTwistAlgHom O u hu j` maps `X` to `u ^ (-j) - 1`. -/
@[simp, grind =]
theorem evalTwistAlgHom_X :
    evalTwistAlgHom O u hu j (PowerSeries.X : O⟦X⟧) = ((u ^ (-j) : Oˣ) : O) - 1 :=
  evalTwistHom_X

/-- `evalTwistHom O u hu j` maps `1 + X` to `u ^ (-j)`. -/
@[grind =]
theorem evalTwistHom_one_add_X :
    evalTwistHom O u hu j (1 + PowerSeries.X) = ((u ^ (-j) : Oˣ) : O) := by
  rw [map_add, map_one, evalTwistHom_X, add_sub_cancel]

/-- `evalTwistAlgHom O u hu j` maps `1 + X` to `u ^ (-j)`. -/
@[grind =]
theorem evalTwistAlgHom_one_add_X :
    evalTwistAlgHom O u hu j (1 + PowerSeries.X) = ((u ^ (-j) : Oˣ) : O) :=
  evalTwistHom_one_add_X

/-- `evalTwistHom O u hu j` fixes constant series `PowerSeries.C r`. -/
@[simp, grind =]
theorem evalTwistHom_C (r : O) :
    evalTwistHom O u hu j (PowerSeries.C r) = r := by
  simp [evalTwistHom_apply]

/-- `evalTwistAlgHom O u hu j` fixes constant series `PowerSeries.C r`. -/
@[simp, grind =]
theorem evalTwistAlgHom_C (r : O) :
    evalTwistAlgHom O u hu j (PowerSeries.C r) = r :=
  evalTwistHom_C r

/-- On a polynomial `P : O[X]`, `evalTwistHom O u hu j` evaluates `P` at `u ^ (-j) - 1`. -/
theorem evalTwistHom_coe_poly (P : O[X]) :
    evalTwistHom O u hu j (P : O⟦X⟧) = P.eval (((u ^ (-j) : Oˣ) : O) - 1) := by
  rw [evalTwistHom_apply, constantCoeff_tateTwistAlgEquiv_coe_poly]

/-- On a polynomial `P : O[X]`, `evalTwistAlgHom O u hu j` evaluates `P` at `u ^ (-j) - 1`. -/
theorem evalTwistAlgHom_coe_poly (P : O[X]) :
    evalTwistAlgHom O u hu j (P : O⟦X⟧) = P.eval (((u ^ (-j) : Oˣ) : O) - 1) :=
  evalTwistHom_coe_poly P

/-- At twist `j = 0`, `evalTwistHom` reduces to `PowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem evalTwistHom_zero :
    evalTwistHom O u hu 0 = PowerSeries.constantCoeff := by
  ext1 f
  rw [evalTwistHom_apply, neg_zero, tateTwistAlgEquiv_zero_apply]

/-- At twist `j = 0`, `evalTwistAlgHom` reduces to `PowerSeries.constantCoeff` on elements. -/
@[simp, grind =]
theorem evalTwistAlgHom_zero (f : O⟦X⟧) :
    evalTwistAlgHom O u hu 0 f = PowerSeries.constantCoeff f := by
  rw [evalTwistAlgHom_apply, neg_zero, tateTwistAlgEquiv_zero_apply]

/-- Applied form of `NumberTheory.IwasawaTateTwistFitting.evalTwistHom_zero`. -/
theorem evalTwistHom_zero_apply (f : O⟦X⟧) :
    evalTwistHom O u hu 0 f = PowerSeries.constantCoeff f := by
  rw [evalTwistHom_zero]

/-- `evalTwistHom O u hu j` is surjective onto `O`. -/
theorem evalTwistHom_surjective :
    Function.Surjective (evalTwistHom O u hu j) := fun r ↦
  ⟨PowerSeries.C r, evalTwistHom_C r⟩

/-- The kernel of `evalTwistHom O u hu j` is the principal ideal `(1 + X - u ^ (-j))`. -/
theorem ker_evalTwistHom :
    RingHom.ker (evalTwistHom O u hu j) =
      Ideal.span {1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O)} := by
  ext f
  rw [RingHom.mem_ker, evalTwistHom_apply, ← RingHom.mem_ker,
    PowerSeries.ker_constantCoeff, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    have h1 := congrArg (tateTwistAlgEquiv O u hu j) hq
    rw [← tateTwistAlgEquiv_add, add_neg_cancel, tateTwistAlgEquiv_zero_apply, map_mul,
      tateTwistAlgEquiv_X_eq_mul_sub] at h1
    refine ⟨PowerSeries.C ((u ^ j : Oˣ) : O) * tateTwistAlgEquiv O u hu j q, ?_⟩
    rw [h1]
    ring
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, tateTwistAlgEquiv_one_add_X, tateTwistAlgEquiv_C]
    have h1 : PowerSeries.C ((u ^ (-j) : Oˣ) : O) * (1 + PowerSeries.X) -
        PowerSeries.C ((u ^ (-j) : Oˣ) : O) =
        PowerSeries.C ((u ^ (-j) : Oˣ) : O) * PowerSeries.X := by ring
    rw [h1]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Equivalent form of `NumberTheory.IwasawaTateTwistFitting.ker_evalTwistHom` generated by `X - C
(u ^ (-j) - 1)`. -/
theorem ker_evalTwistHom_eq_span_X_sub :
    RingHom.ker (evalTwistHom O u hu j) =
      Ideal.span {PowerSeries.X - PowerSeries.C (((u ^ (-j) : Oˣ) : O) - 1)} := by
  rw [ker_evalTwistHom]
  have hgen : (1 : O⟦X⟧) + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O) =
      PowerSeries.X - PowerSeries.C (((u ^ (-j) : Oˣ) : O) - 1) := by
    rw [map_sub (PowerSeries.C (R := O)), map_one (PowerSeries.C (R := O))]
    ring
  rw [hgen]

/-- A power series lies in `ker (evalTwistHom O u hu j)` iff `1 + X - u ^ (-j)` divides it. -/
theorem evalTwistHom_eq_zero_iff (f : O⟦X⟧) :
    evalTwistHom O u hu j f = 0 ↔
      1 + PowerSeries.X - PowerSeries.C ((u ^ (-j) : Oˣ) : O) ∣ f := by
  rw [← RingHom.mem_ker, ker_evalTwistHom, Ideal.mem_span_singleton]

/-- Compatibility with topological power-series evaluation `PowerSeries.aeval` at `u ^ (-j) - 1`. -/
theorem evalTwistHom_eq_aeval [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
    [T2Space O] [CompleteSpace O] [IsLinearTopology O O]
    (hEval : PowerSeries.HasEval (((u ^ (-j) : Oˣ) : O) - 1)) (f : O⟦X⟧) :
    evalTwistHom O u hu j f = PowerSeries.aeval hEval f :=
  constantCoeff_tateTwistAlgEquiv_eq_aeval hu (-j) hEval f

/-- `AlgHom` form of `NumberTheory.IwasawaTateTwistFitting.evalTwistHom_eq_aeval`. -/
theorem evalTwistAlgHom_eq_aeval [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
    [T2Space O] [CompleteSpace O] [IsLinearTopology O O]
    (hEval : PowerSeries.HasEval (((u ^ (-j) : Oˣ) : O) - 1)) (f : O⟦X⟧) :
    evalTwistAlgHom O u hu j f = PowerSeries.aeval hEval f :=
  evalTwistHom_eq_aeval hEval f

end LocalComplete

end EvalTwistHom

/-! ### 2. Transformation of Fitting Ideals and `pseudoNullSubmodule` under Tate Twist -/

section FittingTateTwist

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- **Fitting ideals of a Tate twist**:
`Fitt_k^Λ(M(j)) = Fitt_k^Λ(M).map (tateTwistAlgEquiv O u hu (-j))`. -/
theorem fittingIdeal_tateTwist [Module.Finite O⟦X⟧ M] (k : ℕ) :
    TauCeti.fittingIdeal O⟦X⟧ (TateTwist O u hu j M) k =
      (TauCeti.fittingIdeal O⟦X⟧ M k).map (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) := by
  let e := (ofTateTwistSemilinearEquiv O u hu j M).symm
  have he : TauCeti.fittingIdeal O⟦X⟧ (TateTwist O u hu j M) k =
      (TauCeti.fittingIdeal O⟦X⟧ M k).map
        (((tateTwistAlgEquiv O u hu j).symm : O⟦X⟧ ≃ₐ[O] O⟦X⟧) : O⟦X⟧ →+* O⟦X⟧) :=
    fittingIdeal_eq_map_of_semilinearEquiv e k
  simpa only [tateTwistAlgEquiv_symm] using he

/-- **Fitting ideals of a Tate twist as a pullback**:
`Fitt_k^Λ(M(j)) = Fitt_k^Λ(M).comap (tateTwistAlgEquiv O u hu j)`. -/
theorem fittingIdeal_tateTwist_eq_comap [Module.Finite O⟦X⟧ M] (k : ℕ) :
    TauCeti.fittingIdeal O⟦X⟧ (TateTwist O u hu j M) k =
      (TauCeti.fittingIdeal O⟦X⟧ M k).comap (tateTwistAlgEquiv O u hu j : O⟦X⟧ →+* O⟦X⟧) :=
  fittingIdeal_eq_comap_of_semilinearEquiv (ofTateTwistSemilinearEquiv O u hu j M) k

/-- Degree-zero specialization of `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_tateTwist`. -/
theorem fittingIdeal_zero_tateTwist [Module.Finite O⟦X⟧ M] :
    TauCeti.fittingIdeal O⟦X⟧ (TateTwist O u hu j M) 0 =
      (TauCeti.fittingIdeal O⟦X⟧ M 0).map (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) :=
  fittingIdeal_tateTwist u hu j 0

private noncomputable def untwistSubmodule (Q : Submodule O⟦X⟧ (TateTwist O u hu j M)) :
    Submodule O⟦X⟧ M where
  carrier := {m : M | toTateTwist O u hu j m ∈ Q}
  zero_mem' := by change toTateTwist O u hu j 0 ∈ Q; rw [map_zero]; exact Q.zero_mem
  add_mem' ha hb := by change toTateTwist O u hu j (_ + _) ∈ Q; rw [map_add]; exact Q.add_mem ha hb
  smul_mem' f m hm := by
    change toTateTwist O u hu j (f • m) ∈ Q
    rw [show toTateTwist O u hu j (f • m) =
        tateTwistAlgEquiv O u hu (-j) f • toTateTwist O u hu j m by
      simp [smul_toTateTwist, ← tateTwistAlgEquiv_add]]
    exact Q.smul_mem _ hm

private lemma mem_untwistSubmodule (Q : Submodule O⟦X⟧ (TateTwist O u hu j M)) (m : M) :
    m ∈ untwistSubmodule u hu j Q ↔ toTateTwist O u hu j m ∈ Q := Iff.rfl

private noncomputable def twistSubmodule (P : Submodule O⟦X⟧ M) :
    Submodule O⟦X⟧ (TateTwist O u hu j M) where
  carrier := {x : TateTwist O u hu j M | x.ofTateTwist ∈ P}
  zero_mem' := by change (0 : TateTwist O u hu j M).ofTateTwist ∈ P; simp [P.zero_mem]
  add_mem' ha hb := by
    change (_ + _ : TateTwist O u hu j M).ofTateTwist ∈ P
    rw [ofTateTwist_add]; exact P.add_mem ha hb
  smul_mem' f x hx := by
    change (f • x).ofTateTwist ∈ P; rw [ofTateTwist_smul]; exact P.smul_mem _ hx

private lemma mem_twistSubmodule (P : Submodule O⟦X⟧ M) (x : TateTwist O u hu j M) :
    x ∈ twistSubmodule u hu j P ↔ x.ofTateTwist ∈ P := Iff.rfl

private noncomputable def submoduleTateTwistOrderIso :
    Submodule O⟦X⟧ (TateTwist O u hu j M) ≃o Submodule O⟦X⟧ M where
  toFun := untwistSubmodule u hu j
  invFun := twistSubmodule u hu j
  left_inv Q := by ext x; rw [mem_twistSubmodule, mem_untwistSubmodule, toTateTwist_ofTateTwist]
  right_inv P := by ext m; rw [mem_untwistSubmodule, mem_twistSubmodule, ofTateTwist_toTateTwist]
  map_rel_iff' {Q₁ Q₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h m hm ↦ h hm⟩
    have h' : x.ofTateTwist ∈ untwistSubmodule u hu j Q₂ :=
      h ((mem_untwistSubmodule u hu j Q₁ x.ofTateTwist).mpr (by simpa using hx))
    rwa [mem_untwistSubmodule, toTateTwist_ofTateTwist] at h'

private noncomputable def submoduleTateTwistEquiv (Q : Submodule O⟦X⟧ (TateTwist O u hu j M)) :
    TateTwist O u hu j (untwistSubmodule u hu j Q) ≃ₗ[O⟦X⟧] Q where
  toFun x := ⟨toTateTwist O u hu j x.ofTateTwist.1, x.ofTateTwist.2⟩
  invFun y := toTateTwist O u hu j
    ⟨y.1.ofTateTwist, by rw [mem_untwistSubmodule, toTateTwist_ofTateTwist]; exact y.2⟩
  left_inv _ := TateTwist.ext (Subtype.ext (by simp))
  right_inv _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext <| by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, ofTateTwist_smul, smul_toTateTwist]

private noncomputable def invSubmoduleTateTwistEquiv (P : Submodule O⟦X⟧ M) :
    TateTwist O u hu j P ≃ₗ[O⟦X⟧] twistSubmodule u hu j P where
  toFun x := ⟨toTateTwist O u hu j x.ofTateTwist.1,
    by rw [mem_twistSubmodule, ofTateTwist_toTateTwist]; exact x.ofTateTwist.2⟩
  invFun y := toTateTwist O u hu j ⟨y.1.ofTateTwist, y.2⟩
  left_inv _ := TateTwist.ext (Subtype.ext (by simp))
  right_inv _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext <| by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, ofTateTwist_smul, smul_toTateTwist]

/-- Membership in `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule` commutes with Tate
twisting. -/
theorem mem_pseudoNullSubmodule_tateTwist_iff (x : TateTwist O u hu j M) :
    x ∈ pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M) ↔
      x.ofTateTwist ∈ pseudoNullSubmodule O⟦X⟧ M := by
  let iso := submoduleTateTwistOrderIso u hu j (M := M)
  have hset : iso '' {Q : Submodule O⟦X⟧ (TateTwist O u hu j M) |
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ Q} =
      {P : Submodule O⟦X⟧ M | TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ P} := by
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have he := hQ.of_surjective (submoduleTateTwistEquiv u hu j Q).symm.toLinearMap
        (submoduleTateTwistEquiv u hu j Q).symm.surjective
      exact (isPseudoNull_tateTwist_iff O u hu j _).mp he
    · intro hP
      refine ⟨twistSubmodule u hu j P, ?_, iso.apply_symm_apply P⟩
      have hT : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (TateTwist O u hu j P) :=
        (isPseudoNull_tateTwist_iff O u hu j _).mpr hP
      exact hT.of_surjective (invSubmoduleTateTwistEquiv u hu j P).toLinearMap
        (invSubmoduleTateTwistEquiv u hu j P).surjective
  have hsup : iso (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) =
      pseudoNullSubmodule O⟦X⟧ M := by
    rw [pseudoNullSubmodule_def, pseudoNullSubmodule_def, OrderIso.map_sSup, ← sSup_image, hset]
  have hx : x.ofTateTwist ∈ untwistSubmodule u hu j
      (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) ↔
      x ∈ pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M) := by
    rw [mem_untwistSubmodule, toTateTwist_ofTateTwist]
  exact hx.symm.trans (by
    change x.ofTateTwist ∈ iso (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) ↔ _
    rw [hsup])

variable (M)

/-- Canonical `tateTwistAlgEquiv O u hu j`-semilinear isomorphism
`pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M) ≃ₛₗ[σ_j] pseudoNullSubmodule O⟦X⟧ M`. -/
noncomputable def pseudoNullSubmoduleSemilinearEquiv :
    pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M) ≃ₛₗ[(tateTwistAlgEquiv O u hu j :
        O⟦X⟧ →+* O⟦X⟧)]
      pseudoNullSubmodule O⟦X⟧ M where
  toFun x := ⟨x.1.ofTateTwist, (mem_pseudoNullSubmodule_tateTwist_iff u hu j x.1).mp x.2⟩
  invFun y := ⟨toTateTwist O u hu j y.1,
    (mem_pseudoNullSubmodule_tateTwist_iff u hu j _).mpr <| by simp⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- Canonical `O⟦X⟧`-linear isomorphism
`TateTwist O u hu j (pseudoNullSubmodule O⟦X⟧ M) ≃ₗ[O⟦X⟧]
  pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)`. -/
noncomputable def pseudoNullSubmoduleTateTwistEquiv :
    TateTwist O u hu j (pseudoNullSubmodule O⟦X⟧ M) ≃ₗ[O⟦X⟧]
      pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M) where
  toFun x := ⟨toTateTwist O u hu j x.ofTateTwist.1,
    (mem_pseudoNullSubmodule_tateTwist_iff u hu j _).mpr <| by simp⟩
  invFun y := toTateTwist O u hu j ⟨y.1.ofTateTwist,
    (mem_pseudoNullSubmodule_tateTwist_iff u hu j y.1).mp y.2⟩
  left_inv _ := TateTwist.ext (Subtype.ext (by simp))
  right_inv _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext <| by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, ofTateTwist_smul, smul_toTateTwist]

variable {M}

/-- **Fitting ideals of `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule` under Tate
twist**:
`Fitt_k^Λ(M(j)_pn) = Fitt_k^Λ(M_pn).map (tateTwistAlgEquiv O u hu (-j))`. -/
theorem fittingIdeal_pseudoNullSubmodule_tateTwist [IsNoetherianRing O] [Module.Finite O⟦X⟧ M]
    (k : ℕ) :
    TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) k =
      (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) k).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) := by
  let e := (pseudoNullSubmoduleSemilinearEquiv u hu j M).symm
  have he :
      TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) k =
        (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) k).map
          (((tateTwistAlgEquiv O u hu j).symm : O⟦X⟧ ≃ₐ[O] O⟦X⟧) : O⟦X⟧ →+* O⟦X⟧) :=
    fittingIdeal_eq_map_of_semilinearEquiv e k
  simpa only [tateTwistAlgEquiv_symm] using he

/-- Degree-zero specialization of
`NumberTheory.IwasawaTateTwistFitting.fittingIdeal_pseudoNullSubmodule_tateTwist`. -/
theorem fittingIdeal_zero_pseudoNullSubmodule_tateTwist [IsNoetherianRing O]
    [Module.Finite O⟦X⟧ M] :
    TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ (TateTwist O u hu j M)) 0 =
      (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧) :=
  fittingIdeal_pseudoNullSubmodule_tateTwist u hu j 0

end FittingTateTwist

/-! ### 3. Specialization of Fitting Ideals to Coinvariants and Finite Levels -/

section Specialization

private noncomputable def quotSMulTopXSemilinearEquiv (O M : Type*) [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] :
    (M ⧸ (Ideal.span {(PowerSeries.X : O⟦X⟧)} • (⊤ : Submodule O⟦X⟧ M))) ≃ₛₗ[
        (augEquiv O : O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)} →+* O)]
      QuotSMulTop (PowerSeries.X : O⟦X⟧) M where
  toFun := (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul _ _)).toFun
  invFun := (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul _ _)).invFun
  left_inv := (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul _ _)).left_inv
  right_inv := (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul _ _)).right_inv
  map_add' _ _ :=
    map_add (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul _ _)) _ _
  map_smul' q x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (f • m) =
      (augEquiv O (Ideal.Quotient.mk _ f)) •
        (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X : O⟦X⟧) M)
    rw [augEquiv_mk, ← Submodule.Quotient.mk_smul,
      ← algebraMap_smul O⟦X⟧ (PowerSeries.constantCoeff f) m, PowerSeries.algebraMap_eq,
      Submodule.Quotient.eq]
    have hdec := PowerSeries.eq_X_mul_shift_add_const f
    have hsub : f • m - PowerSeries.C (PowerSeries.constantCoeff f) • m =
        (PowerSeries.X : O⟦X⟧) • ((PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f) • m) := by
      nth_rw 1 [hdec]
      rw [add_smul, add_sub_cancel_right, mul_smul]
    rw [hsub, ← Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- If `M` is finitely generated over `O⟦X⟧`, then `M / X M` is finitely generated over `O`. -/
theorem moduleFinite_quotSMulTop_X (O : Type*) {M : Type*} [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    Module.Finite O (QuotSMulTop (PowerSeries.X : O⟦X⟧) M) := by
  classical
  let I : Ideal O⟦X⟧ := Ideal.span {(PowerSeries.X : O⟦X⟧)}
  have hfinI : Module.Finite (O⟦X⟧ ⧸ I) (M ⧸ (I • (⊤ : Submodule O⟦X⟧ M))) := inferInstance
  obtain ⟨s, hs⟩ := hfinI.fg_top
  let e := quotSMulTopXSemilinearEquiv O M
  refine ⟨⟨s.image e, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  rw [Finset.coe_image, ← e.apply_symm_apply y]
  refine Submodule.span_induction
    (p := fun z _ ↦ e z ∈ Submodule.span O ((e : _ → _) '' (s : Set _)))
    (fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun q z _ hz ↦ by
      rw [e.map_smulₛₗ]
      exact Submodule.smul_mem _ _ hz)
    (hs ▸ Submodule.mem_top)

/-- **Fitting ideal specialization at $X = 0$**: for any commutative ring $O$, finitely generated
$O\llbracket X \rrbracket$-module $M$ with compatible $O$-scalar tower, and $k \in \mathbb{N}$,
$\mathrm{Fitt}_k^{\mathcal{O}}(M / X M) = \mathrm{constantCoeff}(\mathrm{Fitt}_k^{\Lambda}(M))$. -/
theorem specializationFitting_X_eq {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (k : ℕ) :
    @TauCeti.fittingIdeal O (QuotSMulTop (PowerSeries.X : O⟦X⟧) M) _ _ _
        (moduleFinite_quotSMulTop_X O) k =
      (TauCeti.fittingIdeal O⟦X⟧ M k).map (PowerSeries.constantCoeff : O⟦X⟧ →+* O) := by
  let I : Ideal O⟦X⟧ := Ideal.span {(PowerSeries.X : O⟦X⟧)}
  let e := quotSMulTopXSemilinearEquiv O M
  have _ : Module.Finite O (QuotSMulTop (PowerSeries.X : O⟦X⟧) M) :=
    moduleFinite_quotSMulTop_X O
  rw [fittingIdeal_eq_map_of_semilinearEquiv e k, fittingIdeal_quotient_smul_top_eq_map I k,
    Ideal.map_map]
  congr 1

/-- **Specialization of Fitting ideals under Tate twist**:
$\mathrm{Fitt}_k^{\mathcal{O}}(M(j)_\Gamma) =
\mathrm{Fitt}_k^{\Lambda}(M)|_{X = u^{-j} - 1}$. -/
theorem specializationFitting_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [Module O M]
    [IsScalarTower O O⟦X⟧ M] (k : ℕ) :
    @TauCeti.fittingIdeal O (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) k =
      (TauCeti.fittingIdeal O⟦X⟧ M k).map (evalTwistHom O u hu j) := by
  rw [specializationFitting_X_eq k, fittingIdeal_tateTwist u hu j k, Ideal.map_map]
  rfl

/-- **Quotient Fitting ideal specialization modulo an arbitrary element $g \in \Lambda$**:
$\mathrm{Fitt}_k^{\Lambda / (g)}(M(j) / g M(j)) =
\sigma_{-j}(\mathrm{Fitt}_k^{\Lambda}(M)) \cdot (\Lambda / (g))$. -/
theorem specializationFitting_quotient_span_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (g : O⟦X⟧) (k : ℕ) :
    @TauCeti.fittingIdeal (O⟦X⟧ ⧸ Ideal.span {g})
        (QuotSMulTop g (TateTwist O u hu j M)) _ _ _
        (Module.Finite.of_restrictScalars_finite O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g})
          (QuotSMulTop g (TateTwist O u hu j M))) k =
      ((TauCeti.fittingIdeal O⟦X⟧ M k).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)).map
          (Ideal.Quotient.mk (Ideal.span {g})) := by
  let N := TateTwist O u hu j M
  let Ig : Ideal O⟦X⟧ := Ideal.span {g}
  have _ : Module.Finite (O⟦X⟧ ⧸ Ig) (QuotSMulTop g N) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ (O⟦X⟧ ⧸ Ig) (QuotSMulTop g N)
  let e₀ : (N ⧸ (Ig • (⊤ : Submodule O⟦X⟧ N))) ≃ₗ[O⟦X⟧] QuotSMulTop g N :=
    Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul g ⊤)
  let e : (N ⧸ (Ig • (⊤ : Submodule O⟦X⟧ N))) ≃ₗ[O⟦X⟧ ⧸ Ig] QuotSMulTop g N :=
    { toLinearMap := LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective e₀.toLinearMap
      invFun := e₀.symm
      left_inv := e₀.left_inv
      right_inv := e₀.right_inv }
  rw [← TauCeti.fittingIdeal_congr e k, fittingIdeal_quotient_smul_top_eq_map Ig k,
    fittingIdeal_tateTwist u hu j k]

/-- **Specialization modulo $\omega_{p, n}$**: specialization of
`NumberTheory.IwasawaTateTwistFitting.specializationFitting_quotient_span_eq` at `g =
  omegaSeries p O n`. -/
theorem specializationFitting_omegaSeries_eq (p : ℕ) {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (n k : ℕ) :
    @TauCeti.fittingIdeal (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
        (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) _ _ _
        (Module.Finite.of_restrictScalars_finite O⟦X⟧
          (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
          (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M))) k =
      ((TauCeti.fittingIdeal O⟦X⟧ M k).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)).map
          (Ideal.Quotient.mk (Ideal.span {omegaSeries p O n})) :=
  specializationFitting_quotient_span_eq u hu j (omegaSeries p O n) k

section LevelGroupAlgebra

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]

/-- `O`-algebra isomorphism `O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} ≃ₐ[O] O[ℤ / p ^ n ℤ]`
obtained from `TauCeti.Iwasawa.levelEquiv` along `omegaSeries p O n = (1 + X) ^ p ^ n - 1`. -/
noncomputable def levelQuotEquiv (n : ℕ) :
    (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n}) ≃ₐ[O]
      MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  (Ideal.quotientEquivAlgOfEq O
    (congrArg (fun z : O⟦X⟧ ↦ Ideal.span {z}) (omegaSeries_eq_one_add_X_pow_sub_one p O n))).trans
      (TauCeti.Iwasawa.levelEquiv hp n)

/-- `RingHomInvPair` for `levelQuotEquiv hp n` and its `.symm`. -/
instance instRingHomInvPairLevelQuotEquiv (n : ℕ) :
    RingHomInvPair
      (levelQuotEquiv hp n :
        O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} →+*
          MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))
      ((levelQuotEquiv hp n).symm :
        MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) →+*
          O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n}) :=
  ⟨RingHom.ext fun _ ↦ (levelQuotEquiv hp n).symm_apply_apply _,
   RingHom.ext fun _ ↦ (levelQuotEquiv hp n).apply_symm_apply _⟩

/-- `RingHomInvPair` for `(levelQuotEquiv hp n).symm` and `levelQuotEquiv hp n`. -/
instance instRingHomInvPairLevelQuotEquivSymm (n : ℕ) :
    RingHomInvPair
      ((levelQuotEquiv hp n).symm :
        MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) →+*
          O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
      (levelQuotEquiv hp n :
        O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} →+*
          MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) :=
  ⟨RingHom.ext fun _ ↦ (levelQuotEquiv hp n).apply_symm_apply _,
   RingHom.ext fun _ ↦ (levelQuotEquiv hp n).symm_apply_apply _⟩

/-- Applying `levelQuotEquiv hp n` to `Ideal.Quotient.mk _ f` yields
`TauCeti.Iwasawa.levelCoordinate hp n f`. -/
@[simp, grind =]
theorem levelQuotEquiv_mk (n : ℕ) (f : O⟦X⟧) :
    levelQuotEquiv hp n (Ideal.Quotient.mk _ f) = TauCeti.Iwasawa.levelCoordinate hp n f := by
  simp [levelQuotEquiv, Ideal.quotientEquivAlgOfEq_mk, TauCeti.Iwasawa.levelEquiv_mk]

/-- **Finite-level group-algebra Fitting ideal specialization along `TauCeti.Iwasawa.levelEquiv`**:
pushing `Fitt_k^{Λ/(ω_n)}(M(j) / ω_n M(j))` forward along `TauCeti.Iwasawa.levelEquiv` (via
`levelQuotEquiv hp n`) yields the image of `Fitt_k^Λ(M)` under `levelCoordinate hp n ∘ σ_{-j}` in
`O[ℤ / p ^ n ℤ]`. -/
theorem specializationFitting_level_eq (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (n k : ℕ) :
    (@TauCeti.fittingIdeal (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
        (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) _ _ _
        (Module.Finite.of_restrictScalars_finite O⟦X⟧
          (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
          (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M))) k).map
        (levelQuotEquiv hp n :
          O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} →+*
            MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) =
      ((TauCeti.fittingIdeal O⟦X⟧ M k).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)).map
          (TauCeti.Iwasawa.levelCoordinate hp n :
            O⟦X⟧ →+* MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) := by
  rw [specializationFitting_omegaSeries_eq p u hu j n k, Ideal.map_map]
  congr 1
  ext1 f
  exact levelQuotEquiv_mk hp n f

/-- **Direct group-algebra Fitting ideal specialization**: for any finitely generated
`O[ℤ / p ^ n ℤ]`-module `N` isomorphic over `levelQuotEquiv hp n` (i.e. `levelEquiv hp n`) to
`QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)`,
`Fitt_k^{O[ℤ / p^n ℤ]}(N) = ((Fitt_k^Λ(M)).map σ_{-j}).map (levelCoordinate hp n)`. -/
theorem specializationFitting_level_semilinear_eq (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    (j : ℤ) (n : ℕ) {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    [AddCommGroup N] [Module (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) N]
    [Module.Finite (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) N]
    (e : QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M) ≃ₛₗ[(levelQuotEquiv hp n :
      O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} →+*
        MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))] N)
    (k : ℕ) :
    TauCeti.fittingIdeal (MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) N k =
      ((TauCeti.fittingIdeal O⟦X⟧ M k).map
        (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)).map
          (TauCeti.Iwasawa.levelCoordinate hp n :
            O⟦X⟧ →+* MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) := by
  rw [fittingIdeal_eq_map_of_semilinearEquiv e k]
  exact specializationFitting_level_eq hp u hu j n k

end LevelGroupAlgebra

end Specialization

/-! ### 4. Concrete `[Nontrivial]` Eisenstein Witness over `ℤ_[p]⟦X⟧` -/

section PadicWitness

/-- **Concrete `[Nontrivial]` Eisenstein twisted Fitting specialization witness over
$\mathbb{Z}_p\llbracket X \rrbracket$**: for any prime $p$, principal unit
$u = 1 + p \in \mathbb{Z}_p^\times$, and $M = \mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p)$,
$M$ is nontrivial and pseudo-null-free with no nonzero finite submodule and
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$, and for every twist $j \in \mathbb{Z}$,
$\mathrm{Fitt}_0^{\mathbb{Z}_p}(M(j)_\Gamma) = \bigl((u^{-j} - 1)^2 + p\bigr)$,
$M(j)^\Gamma = 0$, and $|M(j)_\Gamma| = p$. -/
theorem padicInt_eisenstein_tateTwist_specializationFitting_witness (p : ℕ) [Fact p.Prime] :
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
      rw [TauCeti.coe_unitsPrincipalMk, add_sub_cancel_left, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span rfl
    let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
    let M : Type := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}
    Nontrivial M ∧
      PseudoNullFree ℤ_[p]⟦X⟧ M ∧
      (∀ N : Submodule ℤ_[p]⟦X⟧ M, Finite N → N = ⊥) ∧
      TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ∧
      (∀ j : ℤ,
        @TauCeti.fittingIdeal ℤ_[p]
          (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) _ _ _
          (moduleFinite_quotSMulTop_X ℤ_[p]) 0 =
          Ideal.span {(((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1) ^ 2 + (p : ℤ_[p])}) ∧
      (∀ j : ℤ,
        Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ (TateTwist ℤ_[p] u hu j M)
          (PowerSeries.X : ℤ_[p]⟦X⟧))) ∧
      (∀ j : ℤ,
        Nat.card (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) = p) := by
  intro u hu P M
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hnt, _, hpnf, hfin, -, hfit_eq_char, hchar, -⟩ :=
    padicPowerSeries_eisenstein_fittingCharacteristic_witness p
  have hfit_P : TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 = Ideal.span {(P : ℤ_[p]⟦X⟧)} :=
    hfit_eq_char.trans hchar
  have hspan_j (j : ℤ) :
      let c : ℤ_[p] := ((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1
      c ^ 2 + (p : ℤ_[p]) ≠ 0 ∧
        Ideal.span {c ^ 2 + (p : ℤ_[p])} = Ideal.span {(p : ℤ_[p])} := by
    intro c
    have hc_mem : c ∈ maximalIdeal ℤ_[p] := principalUnit_zpow_sub_one_mem_maximalIdeal hu (-j)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hc_mem
    obtain ⟨a, ha⟩ := hc_mem
    have hunit : IsUnit (1 + (p : ℤ_[p]) * a ^ 2) :=
      PadicInt.isUnit_one_add_of_dvd ⟨a ^ 2, rfl⟩
    have hfac : c ^ 2 + (p : ℤ_[p]) = (p : ℤ_[p]) * (1 + (p : ℤ_[p]) * a ^ 2) := by
      rw [ha]
      ring
    refine ⟨?_, ?_⟩
    · rw [hfac]
      exact mul_ne_zero hp_ne hunit.ne_zero
    · exact (Ideal.span_singleton_eq_span_singleton.mpr
        ⟨hunit.unit, by rw [IsUnit.unit_spec, hfac, mul_comm]⟩).symm
  have hfit_spec (j : ℤ) :
      @TauCeti.fittingIdeal ℤ_[p]
          (QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)) _ _ _
          (moduleFinite_quotSMulTop_X ℤ_[p]) 0 =
        Ideal.span {(((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1) ^ 2 + (p : ℤ_[p])} := by
    rw [specializationFitting_eq u hu j 0, hfit_P, Ideal.map_span, Set.image_singleton,
      evalTwistHom_coe_poly]
    simp [P]
  refine ⟨hnt, hpnf, hfin, hfit_eq_char, hfit_spec, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine Submodule.subsingleton_iff_eq_bot.mpr (eq_bot_iff.mpr fun y hy ↦ ?_)
    rw [Submodule.mem_torsionBy_iff] at hy
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective y.ofTateTwist
    set c : ℤ_[p] := ((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1
    have hc_ne : c ^ 2 + (p : ℤ_[p]) ≠ 0 := (hspan_j j).1
    have hm0 : (tateTwistAlgEquiv ℤ_[p] u hu j PowerSeries.X) • y.ofTateTwist = 0 := by
      have hXy := congrArg TateTwist.ofTateTwist hy
      simpa only [ofTateTwist_smul, ofTateTwist_zero] using hXy
    have hmul0 : (PowerSeries.X - PowerSeries.C c) • y.ofTateTwist = 0 := by
      have hX_eq : PowerSeries.X - PowerSeries.C c =
          PowerSeries.C ((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) *
            tateTwistAlgEquiv ℤ_[p] u hu j PowerSeries.X := by
        rw [tateTwistAlgEquiv_X_eq_mul_sub, ← mul_assoc, ← map_mul, ← Units.val_mul,
          ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one, one_mul,
          map_sub, map_one]
        ring
      rw [hX_eq, mul_smul, hm0, smul_zero]
    rw [← hf, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmul0
    obtain ⟨r, hr⟩ := hmul0
    have hev := congrArg (evalTwistHom ℤ_[p] u hu j) hr
    have hev_lhs : evalTwistHom ℤ_[p] u hu j (PowerSeries.X - PowerSeries.C c) = 0 := by
      rw [map_sub, evalTwistHom_X, evalTwistHom_C, sub_self]
    have hev_P : evalTwistHom ℤ_[p] u hu j (P : ℤ_[p]⟦X⟧) = c ^ 2 + (p : ℤ_[p]) := by
      rw [evalTwistHom_coe_poly]
      simp [P, c]
    rw [map_mul, hev_lhs, zero_mul, map_mul, hev_P] at hev
    have hr_ev : evalTwistHom ℤ_[p] u hu j r = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left hc_ne
    have hr_dvd : PowerSeries.X - PowerSeries.C c ∣ r := by
      rw [← Ideal.mem_span_singleton, ← ker_evalTwistHom_eq_span_X_sub, RingHom.mem_ker]
      exact hr_ev
    obtain ⟨q, rfl⟩ := hr_dvd
    have hX_sub_ne : (PowerSeries.X - PowerSeries.C c : ℤ_[p]⟦X⟧) ≠ 0 := by
      intro h0
      have h1 := congrArg (PowerSeries.coeff (R := ℤ_[p]) 1) h0
      simp at h1
    have hf_eq : f = (P : ℤ_[p]⟦X⟧) * q :=
      mul_left_cancel₀ hX_sub_ne (by linear_combination hr)
    have hf_mem : f ∈ Ideal.span {(P : ℤ_[p]⟦X⟧)} :=
      Ideal.mem_span_singleton.mpr ⟨q, hf_eq⟩
    exact TateTwist.ext (by rw [ofTateTwist_zero, ← hf, Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem])
  · let Q := QuotSMulTop (PowerSeries.X : ℤ_[p]⟦X⟧) (TateTwist ℤ_[p] u hu j M)
    have _ : Module.Finite ℤ_[p] Q := moduleFinite_quotSMulTop_X ℤ_[p]
    have hfit_Q : TauCeti.fittingIdeal ℤ_[p] Q 0 = Ideal.span {(p : ℤ_[p])} :=
      (hfit_spec j).trans (hspan_j j).2
    have hfit_ne : TauCeti.fittingIdeal ℤ_[p] Q 0 ≠ ⊥ := by
      rw [hfit_Q, ne_eq, Ideal.span_singleton_eq_bot]
      exact hp_ne
    have hQ_tor : Module.IsTorsion ℤ_[p] Q :=
      fittingIdeal_zero_ne_bot_iff_isTorsion.mp hfit_ne
    rw [(natCard_quotient_fittingIdeal_zero_dvr hQ_tor).2,
      Nat.card_congr (Submodule.quotEquivOfEq _ _ hfit_Q).toEquiv,
      PadicInt.natCard_quotient_span hp_ne, PadicInt.valuation_p, pow_one]

end PadicWitness

end NumberTheory.IwasawaTateTwistFitting
