module

public import PaperLib.AlgebraicGeometry.Berkovich.TateSlice.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Polydisc Evaluation and Last-Coordinate Multi-Index Splitting for Tate Algebras

This module develops universal and pointwise closed unit-polydisc evaluation on the unit-polyradius
Tate algebra `MvPowerSeries.TateAlgebra n F` together with the combinatorial last-coordinate
multi-index splitting `(Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ)`:

1. **Universal and pointwise polydisc evaluation (`MvPowerSeries.TateAlgebra`)**:
   - Universal polydisc evaluation `aeval` delegating to `MvPowerSeries.restrictedEval₂`, together
     with unconditional evaluation summation `hasSum_aeval`, Gauss-norm contractivity
     `norm_aeval_le`, `1`-Lipschitz continuity `lipschitzWith_aeval`, continuity
     `continuous_aeval`, pointwise evaluation `eval` and `evalAlgHom`, and origin evaluation
     `eval_zero`, `isUnit_eval_zero`, and `eval_unit_zero_ne_zero`.
2. **Last-coordinate multi-index splitting**:
   - Last-coordinate multi-index operations `snocFinsupp`, `initFinsupp`, and `snocFinsuppEquiv`
     identifying `(Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ)`, together with algebraic and order
     identities for zero, addition, `Finsupp.embDomain Fin.castSuccEmb`, and single last-coordinate
     shifts.

## Main declarations

- `MvPowerSeries.TateAlgebra.aeval`, `MvPowerSeries.TateAlgebra.evalAlgHom`,
  `MvPowerSeries.TateAlgebra.eval`: universal and pointwise unit-polydisc evaluation.
- `MvPowerSeries.TateAlgebra.hasSum_aeval`, `MvPowerSeries.TateAlgebra.lipschitzWith_aeval`,
  `MvPowerSeries.TateAlgebra.eval_zero`, `MvPowerSeries.TateAlgebra.isUnit_eval_zero`:
  analytic and origin-evaluation properties.
- `MvPowerSeries.TateAlgebra.snocFinsupp`, `MvPowerSeries.TateAlgebra.initFinsupp`,
  `MvPowerSeries.TateAlgebra.snocFinsuppEquiv`: last-coordinate multi-index splitting.
-/

@[expose] public section

namespace MvPowerSeries

namespace TateAlgebra

/-! ### 1. Universal and pointwise polydisc evaluation -/

section Evaluation

variable {n : ℕ} {F : Type*} [NormedCommRing F] [IsUltrametricDist F]

/-- Universal evaluation of `TateAlgebra n F` at a tuple `y : Fin n → A` of norm at most `1` in a
complete ultrametric normed `F`-algebra `A` with norm-nonincreasing structure map, bundled as an
`F`-algebra homomorphism delegating to `MvPowerSeries.restrictedEval₂`. -/
noncomputable def aeval {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) : TateAlgebra n F →ₐ[F] A :=
  { MvPowerSeries.restrictedEval₂ (algebraMap F A) y halg hy with
    commutes' c := MvPowerSeries.restrictedEval₂_algebraMap (algebraMap F A) y halg hy c }

/-- Applying `TateAlgebra.aeval` computes `TauCeti.Huber.weightedEval`. -/
theorem aeval_def {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (f : TateAlgebra n F) :
    aeval y halg hy f =
      TauCeti.Huber.weightedEval (algebraMap F A) y (f : MvPowerSeries (Fin n) F) :=
  MvPowerSeries.restrictedEval₂_apply (algebraMap F A) y halg hy f

/-- Evaluating a constant series `C c` under `aeval` yields `algebraMap F A c`. -/
@[simp, grind =]
theorem aeval_C {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (c : F) :
    aeval y halg hy (C c) = algebraMap F A c :=
  (aeval y halg hy).commutes c

/-- Evaluating a coordinate variable `X i` under `aeval y halg hy` yields `y i`. -/
@[simp, grind =]
theorem aeval_X {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (i : Fin n) :
    aeval y halg hy (X i) = y i :=
  MvPowerSeries.restrictedEval₂_X (algebraMap F A) y halg hy i

/-- Evaluating a monomial `monomial I a` under `aeval y halg hy` yields
`algebraMap F A a * ∏ i, y i ^ I i`. -/
@[simp, grind =]
theorem aeval_monomial {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (I : Fin n →₀ ℕ) (a : F) :
    aeval y halg hy (monomial I a) = algebraMap F A a * ∏ i : Fin n, y i ^ I i :=
  MvPowerSeries.restrictedEval₂_monomial (algebraMap F A) y halg hy I a

/-- For every `f : TateAlgebra n F`, `aeval y halg hy f` is the unconditional sum of
`algebraMap F A (coeff I f) * ∏ i, y i ^ I i`. -/
theorem hasSum_aeval {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (f : TateAlgebra n F) :
    HasSum (fun I : Fin n →₀ ℕ ↦ algebraMap F A (coeff I f) * ∏ i : Fin n, y i ^ I i)
      (aeval y halg hy f) := by
  have h := MvPowerSeries.hasSum_restrictedEval₂ (algebraMap F A) y halg hy f
  have hterm : TauCeti.Huber.weightedEvalTerm (algebraMap F A) y (f : MvPowerSeries (Fin n) F) =
      fun I : Fin n →₀ ℕ ↦ algebraMap F A (coeff I f) * ∏ i : Fin n, y i ^ I i :=
    funext fun I ↦ by rw [TauCeti.Huber.weightedEvalTerm_def, coeff_apply]
  rwa [hterm, MvPowerSeries.restrictedEval₂_apply, ← aeval_def] at h

/-- Universal polydisc evaluation `aeval` is norm-nonincreasing (`‖aeval y halg hy f‖ ≤ ‖f‖`). -/
theorem norm_aeval_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) (f : TateAlgebra n F) :
    ‖aeval y halg hy f‖ ≤ ‖f‖ :=
  MvPowerSeries.norm_restrictedEval₂_le (algebraMap F A) y halg hy f

/-- Universal polydisc evaluation `aeval` is `1`-Lipschitz for the Gauss norm. -/
theorem lipschitzWith_aeval {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) :
    LipschitzWith 1 (aeval y halg hy) :=
  AddMonoidHomClass.lipschitz_of_bound_nnNorm (aeval y halg hy) 1 fun f ↦ by
    simpa only [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, one_mul] using
      norm_aeval_le y halg hy f

/-- Universal polydisc evaluation `aeval` is continuous for the Gauss norm. -/
@[continuity, fun_prop]
theorem continuous_aeval {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [Algebra F A] (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖)
    (hy : ∀ i, ‖y i‖ ≤ 1) :
    Continuous (aeval y halg hy) :=
  MvPowerSeries.continuous_restrictedEval₂ (algebraMap F A) y halg hy

/-- Pointwise evaluation `f(x)` of `f : TateAlgebra n F` at `x : Fin n → F`, defined via
`TauCeti.Huber.weightedEval (RingHom.id F) x`. -/
noncomputable def eval (f : TateAlgebra n F) (x : Fin n → F) : F :=
  TauCeti.Huber.weightedEval (RingHom.id F) x (f : MvPowerSeries (Fin n) F)

/-- Explicit `weightedEval` formula for `TateAlgebra.eval`. -/
theorem eval_def (f : TateAlgebra n F) (x : Fin n → F) :
    eval f x = TauCeti.Huber.weightedEval (RingHom.id F) x (f : MvPowerSeries (Fin n) F) :=
  rfl

/-- Evaluating the zero series at any `x : Fin n → F` yields `0`. -/
@[simp, grind =]
theorem eval_zero_left (x : Fin n → F) : eval (0 : TateAlgebra n F) x = 0 :=
  TauCeti.Huber.weightedEval_zero (RingHom.id F) x

/-- Evaluating `1 : TateAlgebra n F` at any `x : Fin n → F` yields `1`. -/
@[simp, grind =]
theorem eval_one (x : Fin n → F) : eval (1 : TateAlgebra n F) x = 1 :=
  TauCeti.Huber.weightedEval_C (RingHom.id F) x 1

/-- Evaluating a constant series `C c : TateAlgebra n F` at `x : Fin n → F` yields `c`. -/
@[simp, grind =]
theorem eval_C (c : F) (x : Fin n → F) : eval (C c : TateAlgebra n F) x = c :=
  TauCeti.Huber.weightedEval_C (RingHom.id F) x c

/-- Evaluating a coordinate variable `X i : TateAlgebra n F` at `x : Fin n → F` yields `x i`. -/
@[simp, grind =]
theorem eval_X (i : Fin n) (x : Fin n → F) : eval (X i : TateAlgebra n F) x = x i :=
  TauCeti.Huber.weightedEval_X (RingHom.id F) x i

/-- Evaluating a monomial `monomial I a : TateAlgebra n F` at `x : Fin n → F` yields
`a * ∏ i, x i ^ I i`. -/
@[simp, grind =]
theorem eval_monomial (I : Fin n →₀ ℕ) (a : F) (x : Fin n → F) :
    eval (monomial I a : TateAlgebra n F) x = a * ∏ i : Fin n, x i ^ I i :=
  TauCeti.Huber.weightedEval_monomial (RingHom.id F) x I a

/-- Pointwise evaluation on the closed unit polydisc `{x : Fin n → F | ∀ i, ‖x i‖ ≤ 1}` over a
complete ultrametric normed commutative ring `F`, bundled as an `F`-algebra homomorphism. -/
noncomputable def evalAlgHom [CompleteSpace F] (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    TateAlgebra n F →ₐ[F] F :=
  aeval x (fun _ ↦ le_rfl) hx

/-- `TateAlgebra.evalAlgHom` specializes `TateAlgebra.aeval` to `A = F`. -/
theorem evalAlgHom_def [CompleteSpace F] (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    evalAlgHom x hx = aeval x (fun _ ↦ le_rfl) hx :=
  rfl

/-- Applying `evalAlgHom x hx` to `f : TateAlgebra n F` agrees with pointwise evaluation
`eval f x`. -/
@[simp, grind =]
theorem evalAlgHom_apply [CompleteSpace F] (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1)
    (f : TateAlgebra n F) :
    evalAlgHom x hx f = eval f x := by
  rw [evalAlgHom_def, aeval_def, Algebra.algebraMap_self, eval_def]

/-- Evaluating any `f : TateAlgebra n F` at the origin `0 : Fin n → F` yields `constantCoeff f`,
with genuinely convergent single-term evaluation series. -/
@[simp, grind =]
theorem eval_zero (f : TateAlgebra n F) : eval f 0 = constantCoeff f := by
  have hsingle : HasSum
      (TauCeti.Huber.weightedEvalTerm (RingHom.id F) (0 : Fin n → F) (f : MvPowerSeries (Fin n) F))
      (constantCoeff f) := by
    rw [← coeff_zero]
    refine (hasSum_single (0 : Fin n →₀ ℕ) fun I hI ↦ ?_).trans_eq ?_
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, I i ≠ 0 := by
        by_contra! h
        exact hI (Finsupp.ext h)
      rw [TauCeti.Huber.weightedEvalTerm_def,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
    · simp [TauCeti.Huber.weightedEvalTerm_def, coeff_apply]
  rw [eval_def, TauCeti.Huber.weightedEval_def, hsingle.tsum_eq]

/-- Evaluating any unit `u` of `TateAlgebra n F` at the origin `0` yields a unit in `F`. -/
theorem isUnit_eval_zero {u : TateAlgebra n F} (hu : IsUnit u) : IsUnit (eval u 0) := by
  rw [eval_zero]
  exact hu.map constantCoeff

/-- Over a nontrivial ultrametric normed commutative ring `F`, evaluating any unit `u` of
`TateAlgebra n F` at the origin `0` gives a nonzero element of `F`. -/
theorem eval_unit_zero_ne_zero [Nontrivial F] {u : TateAlgebra n F} (hu : IsUnit u) :
    eval u 0 ≠ 0 :=
  (isUnit_eval_zero hu).ne_zero

end Evaluation

/-! ### 2. Last-coordinate multi-index splitting -/

section MultiIndexSplitting

variable {n : ℕ}

/-- Append a last coordinate exponent `s : ℕ` to a multi-index `J : Fin n →₀ ℕ` to obtain a
multi-index on `Fin (n + 1)`. -/
noncomputable def snocFinsupp (J : Fin n →₀ ℕ) (s : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑J) s)

/-- Explicit `Fin.snoc` formula for `TateAlgebra.snocFinsupp`. -/
theorem snocFinsupp_def (J : Fin n →₀ ℕ) (s : ℕ) :
    snocFinsupp J s = Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑J) s) :=
  rfl

/-- Drop the last coordinate exponent of a multi-index `I : Fin (n + 1) →₀ ℕ` to obtain a
multi-index on `Fin n`. -/
noncomputable def initFinsupp (I : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.init (⇑I))

/-- Explicit `Fin.init` formula for `TateAlgebra.initFinsupp`. -/
theorem initFinsupp_def (I : Fin (n + 1) →₀ ℕ) :
    initFinsupp I = Finsupp.equivFunOnFinite.symm (Fin.init (⇑I)) :=
  rfl

/-- Evaluating `snocFinsupp J s` at an initial coordinate `i.castSucc` yields `J i`. -/
@[simp, grind =]
theorem snocFinsupp_castSucc (J : Fin n →₀ ℕ) (s : ℕ) (i : Fin n) :
    snocFinsupp J s i.castSucc = J i := by
  simp [snocFinsupp_def]

/-- Evaluating `snocFinsupp J s` at the last coordinate `Fin.last n` yields `s`. -/
@[simp, grind =]
theorem snocFinsupp_last (J : Fin n →₀ ℕ) (s : ℕ) :
    snocFinsupp J s (Fin.last n) = s := by
  simp [snocFinsupp_def]

/-- Evaluating `initFinsupp I` at `i : Fin n` yields `I i.castSucc`. -/
@[simp, grind =]
theorem initFinsupp_apply (I : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    initFinsupp I i = I i.castSucc := by
  simp [initFinsupp_def, Fin.init]

/-- Every multi-index `I : Fin (n + 1) →₀ ℕ` is reconstructed from `initFinsupp I` and
`I (Fin.last n)` via `snocFinsupp`. -/
@[simp, grind =]
theorem snocFinsupp_initFinsupp_last (I : Fin (n + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp I) (I (Fin.last n)) = I := by
  ext i
  exact Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- Dropping the last coordinate of `snocFinsupp J s` recovers `J`. -/
@[simp, grind =]
theorem initFinsupp_snocFinsupp (J : Fin n →₀ ℕ) (s : ℕ) :
    initFinsupp (snocFinsupp J s) = J := by
  ext i
  simp

/-- `snocFinsupp` is jointly injective in `(J, s)`. -/
@[simp, grind =]
theorem snocFinsupp_inj {J₁ J₂ : Fin n →₀ ℕ} {s₁ s₂ : ℕ} :
    snocFinsupp J₁ s₁ = snocFinsupp J₂ s₂ ↔ J₁ = J₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg initFinsupp h,
    by simpa using congrArg (fun I ↦ I (Fin.last n)) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- Canonical equivalence `(Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ)` splitting off the last
coordinate `Fin.last n`. -/
noncomputable def snocFinsuppEquiv : (Fin n →₀ ℕ) × ℕ ≃ (Fin (n + 1) →₀ ℕ) where
  toFun p := snocFinsupp p.1 p.2
  invFun I := (initFinsupp I, I (Fin.last n))
  left_inv p := by simp
  right_inv I := snocFinsupp_initFinsupp_last I

/-- Applying `snocFinsuppEquiv` to `p : (Fin n →₀ ℕ) × ℕ` yields `snocFinsupp p.1 p.2`. -/
@[simp, grind =]
theorem snocFinsuppEquiv_apply (p : (Fin n →₀ ℕ) × ℕ) :
    snocFinsuppEquiv p = snocFinsupp p.1 p.2 :=
  rfl

/-- Applying `snocFinsuppEquiv.symm` to `I : Fin (n + 1) →₀ ℕ` splits off
`(initFinsupp I, I (Fin.last n))`. -/
@[simp, grind =]
theorem snocFinsuppEquiv_symm_apply (I : Fin (n + 1) →₀ ℕ) :
    snocFinsuppEquiv.symm I = (initFinsupp I, I (Fin.last n)) :=
  rfl

/-- Appending `0` to the zero multi-index yields `0 : Fin (n + 1) →₀ ℕ`. -/
@[simp, grind =]
theorem snocFinsupp_zero_zero : snocFinsupp (0 : Fin n →₀ ℕ) 0 = 0 := by
  ext i
  exact Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- `snocFinsupp J s = 0` holds if and only if both `J = 0` and `s = 0`. -/
@[simp, grind =]
theorem snocFinsupp_eq_zero {J : Fin n →₀ ℕ} {s : ℕ} :
    snocFinsupp J s = 0 ↔ J = 0 ∧ s = 0 := by
  rw [← snocFinsupp_zero_zero, snocFinsupp_inj]

/-- Dropping the last coordinate of `0 : Fin (n + 1) →₀ ℕ` yields `0 : Fin n →₀ ℕ`. -/
@[simp, grind =]
theorem initFinsupp_zero : initFinsupp (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  ext i
  simp

/-- `snocFinsupp` is additive in both arguments. -/
@[simp, grind =]
theorem snocFinsupp_add (J₁ J₂ : Fin n →₀ ℕ) (s₁ s₂ : ℕ) :
    snocFinsupp (J₁ + J₂) (s₁ + s₂) = snocFinsupp J₁ s₁ + snocFinsupp J₂ s₂ := by
  ext i
  exact Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- `initFinsupp` is additive. -/
@[simp, grind =]
theorem initFinsupp_add (I₁ I₂ : Fin (n + 1) →₀ ℕ) :
    initFinsupp (I₁ + I₂) = initFinsupp I₁ + initFinsupp I₂ := by
  ext i
  simp

/-- Appending `s` to the zero multi-index yields `Finsupp.single (Fin.last n) s`. -/
theorem snocFinsupp_zero_eq_single (s : ℕ) :
    snocFinsupp (0 : Fin n →₀ ℕ) s = Finsupp.single (Fin.last n) s := by
  ext i
  exact Fin.lastCases (by simp)
    (fun j ↦ by simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]) i

/-- Appending `0` in the last coordinate embeds `J : Fin n →₀ ℕ` along `Fin.castSuccEmb`. -/
theorem snocFinsupp_zero_eq_embDomain (J : Fin n →₀ ℕ) :
    snocFinsupp J 0 = Finsupp.embDomain Fin.castSuccEmb J := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [snocFinsupp_last, Finsupp.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    exact Fin.castSucc_ne_last k hk
  · simpa only [snocFinsupp_castSucc, Fin.coe_castSuccEmb] using
      (Finsupp.embDomain_apply_self Fin.castSuccEmb J j).symm

/-- Appending `0` to `Finsupp.single i d` yields `Finsupp.single i.castSucc d`. -/
@[simp, grind =]
theorem snocFinsupp_single_zero (i : Fin n) (d : ℕ) :
    snocFinsupp (Finsupp.single i d) 0 = Finsupp.single i.castSucc d := by
  rw [snocFinsupp_zero_eq_embDomain, Finsupp.embDomain_single, Fin.coe_castSuccEmb]

/-- Dropping the last coordinate of `Finsupp.single i.castSucc d` recovers `Finsupp.single i d`. -/
@[simp, grind =]
theorem initFinsupp_single_castSucc (i : Fin n) (d : ℕ) :
    initFinsupp (Finsupp.single i.castSucc d) = Finsupp.single i d := by
  rw [← snocFinsupp_single_zero, initFinsupp_snocFinsupp]

/-- Dropping the last coordinate of `Finsupp.single (Fin.last n) s` yields `0`. -/
@[simp, grind =]
theorem initFinsupp_single_last (s : ℕ) :
    initFinsupp (Finsupp.single (Fin.last n) s) = 0 := by
  rw [← snocFinsupp_zero_eq_single, initFinsupp_snocFinsupp]

/-- Adding `Finsupp.single (Fin.last n) m` to `snocFinsupp J s` increases the last coordinate by
`m`. -/
@[simp, grind =]
theorem snocFinsupp_add_single_last (J : Fin n →₀ ℕ) (s m : ℕ) :
    snocFinsupp J s + Finsupp.single (Fin.last n) m = snocFinsupp J (s + m) := by
  rw [← snocFinsupp_zero_eq_single, ← snocFinsupp_add, add_zero]

/-- Pointwise dominance `Finsupp.single (Fin.last n) s₀ ≤ snocFinsupp J s` holds iff `s₀ ≤ s`. -/
theorem single_last_le_snocFinsupp_iff (J : Fin n →₀ ℕ) (s₀ s : ℕ) :
    Finsupp.single (Fin.last n) s₀ ≤ snocFinsupp J s ↔ s₀ ≤ s := by
  rw [← snocFinsupp_zero_eq_single]
  refine ⟨fun h ↦ by simpa using h (Fin.last n), fun hs i ↦ ?_⟩
  exact Fin.lastCases (by simpa using hs) (fun j ↦ by simp) i

/-- Subtracting `Finsupp.single (Fin.last n) s₀` from `snocFinsupp J s` subtracts `s₀` from the
last coordinate (with truncated natural subtraction). -/
@[simp, grind =]
theorem snocFinsupp_sub_single_last (J : Fin n →₀ ℕ) (s₀ s : ℕ) :
    snocFinsupp J s - Finsupp.single (Fin.last n) s₀ = snocFinsupp J (s - s₀) := by
  ext i
  exact Fin.lastCases (by simp)
    (fun j ↦ by simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]) i

end MultiIndexSplitting

end TateAlgebra

end MvPowerSeries
