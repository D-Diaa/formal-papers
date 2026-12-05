module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology

/-!
# The Polynomial de Rham Differential Graded Algebra of the Affine Line

Constructs the polynomial de Rham differential graded algebra `Ω(𝔸¹_R) = R[t] ⊕ R[t] dt` over a
commutative ring `R` via `TrivSqZeroExt (Polynomial R) (Polynomial R)`:

1. **Carrier & constructors**: `TauCeti.PolynomialDeRham R`, `ofPoly` (`f(t)`), `dtMul`
   (`g(t) dt`), `dt`, `t`, bundled maps `ofPolyAlgHom`, `dtMulLinearMap`, `fstAlgHom`,
   `sndLinearMap`, and complete `@[simp]` evaluation rules.
2. **Internal `ℤ`-grading & CDGA structure**: `grading R` concentrated in degrees `0` (`R[t]`)
   and `1` (`R[t] dt`), `GradedAlgebra (grading R)`, `IsGradedCommutative (grading R)`, the de
   Rham differential `diff R` (`(f, g) ↦ (0, f')`), `IsDGAlgebra (grading R) (diff R)`, and
   `IsCommDGAlgebra (grading R) (diff R)`.
3. **Canonical DG algebra morphisms**: constant inclusion `incl R` (`unitHom`) and point
   evaluation augmentations `eval R a` (`evalZero := eval R 0`, `evalOne := eval R 1`), with
   `(eval R a).comp (incl R) = DGAlgHom.id`.
4. **Formal integration & contracting homotopies**: over `[Algebra ℚ R]`, `TauCeti.polyIntegral`
   satisfies `(polyIntegral g).derivative = g`, `polyIntegral f.derivative = f - C (f.eval 0)`,
   and `(polyIntegral g).eval 0 = 0`, yielding degree-`(-1)` homotopies `contractingHomotopy` and
   `contractingHomotopyAt a` with `diff R (h_a x) + h_a (diff R x) = x - incl R (eval R a x)`,
   and the path integral `pathIntegral R a b` with
   `pathIntegral R a b (diff R x) = eval R b x - eval R a x`.
5. **Algebraic Poincaré lemma**: over `[Algebra ℚ R]`, `ker (diff R)` consists of forms with
   constant degree-`0` part, `range (diff R) = grading R 1`, all `eval R a` agree on cycles and
   on cohomology, `incl R` and `eval R a` are mutually inverse quasi-isomorphisms, and
   `cohomologyAlgEquiv R : (isDGAlgebra R).Cohomology ≃ₐ[R] R` respects the grading.
6. **Positive-characteristic sharpness & nontriviality**: over any nontrivial ring of positive
   characteristic `p ≠ 0` (and concretely over `ZMod 2`), `X ^ p` is a nonconstant cycle and
   `X ^ (p - 1) dt` is non-exact, so `incl` is not a quasi-isomorphism and `evalZero`, `evalOne`
   induce distinct cohomology maps over `ZMod 2`.

## Main declarations

- `TauCeti.PolynomialDeRham`, `ofPoly`, `dtMul`, `dt`, `t`, `grading`,
  `instGradedAlgebraGrading`, `instIsGradedCommutativeGrading`.
- `diff`, `isDGAlgebra`, `isCommDGAlgebra`, `incl`, `eval`, `evalZero`, `evalOne`,
  `eval_comp_incl`.
- `TauCeti.polyIntegral`, `derivative_polyIntegral`, `polyIntegral_derivative`,
  `eval_zero_polyIntegral`.
- `contractingHomotopy`, `contractingHomotopyAt`, `pathIntegral`,
  `diff_comp_homotopy_add_homotopy_comp_diff`, `pathIntegral_diff`.
- `mem_ker_diff_iff_exists_C`, `range_diff_eq_grading_one`, `cohomologyMap_eval_eq`,
  `cohomologyMap_incl_bijective`, `cohomologyMap_eval_bijective`, `cohomologyAlgEquiv`,
  `map_cohomologyAlgEquiv_cohomologyGrading`, `cohomologyGrading_eq_bot_of_ne_zero`.
- `ofPoly_X_sq_mem_ker_diff_zmod_two`, `dtMul_X_not_mem_range_diff_zmod_two`,
  `cohomologyMap_evalZero_ne_evalOne_zmod_two`, `not_surjective_incl_cohomologyMap_of_charP`,
  `rational_poincare_witness`.
-/

@[expose] public section

noncomputable section

open scoped DirectSum Polynomial

namespace TauCeti

universe u

/-! ### Carrier and constructors for the polynomial de Rham algebra -/

/-- The **polynomial de Rham algebra of the affine line** `Ω(𝔸¹_R) = R[t] ⊕ R[t] dt`, realized as
the trivial square-zero extension `TrivSqZeroExt (Polynomial R) (Polynomial R)`. An element
`(f, g)` represents `f(t) + g(t) dt` with `(f₁, g₁) * (f₂, g₂) = (f₁ * f₂, f₁ * g₂ + g₁ * f₂)`. -/
abbrev PolynomialDeRham (R : Type u) [Semiring R] : Type u :=
  TrivSqZeroExt R[X] R[X]

namespace PolynomialDeRham

section Basic

variable {R : Type u} [Semiring R]

/-- Embed a polynomial `f ∈ R[t]` as the degree-`0` form `f(t) ∈ Ω(𝔸¹_R)`. -/
def ofPoly (f : R[X]) : PolynomialDeRham R := TrivSqZeroExt.inl f

/-- Embed a polynomial `g ∈ R[t]` as the degree-`1` form `g(t) dt ∈ Ω(𝔸¹_R)`. -/
def dtMul (g : R[X]) : PolynomialDeRham R := TrivSqZeroExt.inr g

/-- The basis `1`-form `dt = 1 · dt ∈ Ω¹(𝔸¹_R)`. -/
def dt : PolynomialDeRham R := dtMul 1

/-- The coordinate function `t = X ∈ Ω⁰(𝔸¹_R)`. -/
def t : PolynomialDeRham R := ofPoly Polynomial.X

theorem ofPoly_def (f : R[X]) : ofPoly f = TrivSqZeroExt.inl f := rfl

theorem dtMul_def (g : R[X]) : dtMul g = TrivSqZeroExt.inr g := rfl

theorem dt_def : (dt : PolynomialDeRham R) = dtMul 1 := rfl

theorem t_def : (t : PolynomialDeRham R) = ofPoly Polynomial.X := rfl

@[simp, grind =] theorem fst_ofPoly (f : R[X]) : (ofPoly f).fst = f := rfl

@[simp, grind =] theorem snd_ofPoly (f : R[X]) : (ofPoly f).snd = 0 := rfl

@[simp, grind =] theorem fst_dtMul (g : R[X]) : (dtMul g).fst = 0 := rfl

@[simp, grind =] theorem snd_dtMul (g : R[X]) : (dtMul g).snd = g := rfl

@[simp, grind =] theorem fst_dt : (dt : PolynomialDeRham R).fst = 0 := rfl

@[simp, grind =] theorem snd_dt : (dt : PolynomialDeRham R).snd = 1 := rfl

@[simp, grind =] theorem fst_t : (t : PolynomialDeRham R).fst = Polynomial.X := rfl

@[simp, grind =] theorem snd_t : (t : PolynomialDeRham R).snd = 0 := rfl

@[simp, grind =] theorem ofPoly_zero : ofPoly (0 : R[X]) = 0 := rfl

@[simp, grind =] theorem ofPoly_one : ofPoly (1 : R[X]) = 1 := rfl

@[simp, grind =] theorem dtMul_zero : dtMul (0 : R[X]) = 0 := rfl

@[simp, grind =] theorem ofPoly_add (f₁ f₂ : R[X]) : ofPoly (f₁ + f₂) = ofPoly f₁ + ofPoly f₂ :=
  TrivSqZeroExt.inl_add R[X] f₁ f₂

@[simp, grind =] theorem ofPoly_mul (f₁ f₂ : R[X]) : ofPoly (f₁ * f₂) = ofPoly f₁ * ofPoly f₂ :=
  TrivSqZeroExt.inl_mul R[X] f₁ f₂

@[simp, grind =] theorem ofPoly_pow (f : R[X]) (n : ℕ) : ofPoly (f ^ n) = ofPoly f ^ n :=
  (TrivSqZeroExt.inl_pow f n).symm

@[simp, grind =] theorem dtMul_add (g₁ g₂ : R[X]) : dtMul (g₁ + g₂) = dtMul g₁ + dtMul g₂ :=
  TrivSqZeroExt.inr_add R[X] g₁ g₂

@[simp, grind =] theorem ofPoly_mul_dtMul (f g : R[X]) : ofPoly f * dtMul g = dtMul (f * g) :=
  TrivSqZeroExt.ext (mul_zero f) (by simp [ofPoly_def, dtMul_def, smul_eq_mul])

@[simp, grind =] theorem dtMul_mul_ofPoly (g f : R[X]) : dtMul g * ofPoly f = dtMul (g * f) :=
  TrivSqZeroExt.ext (zero_mul f) (by simp [ofPoly_def, dtMul_def])

@[simp, grind =] theorem dtMul_mul_dtMul (g₁ g₂ : R[X]) : dtMul g₁ * dtMul g₂ = 0 :=
  TrivSqZeroExt.inr_mul_inr R[X] g₁ g₂

@[simp, grind =] theorem dt_mul_dt : (dt : PolynomialDeRham R) * dt = 0 := dtMul_mul_dtMul 1 1

@[simp, grind =] theorem ofPoly_mul_dt (g : R[X]) : ofPoly g * dt = dtMul g := by
  rw [dt_def, ofPoly_mul_dtMul, mul_one]

@[simp, grind =] theorem dt_mul_ofPoly (g : R[X]) : dt * ofPoly g = dtMul g := by
  rw [dt_def, dtMul_mul_ofPoly, one_mul]

/-- Every element of `Ω(𝔸¹_R)` decomposes uniquely as `ofPoly x.fst + dtMul x.snd`. -/
theorem ofPoly_fst_add_dtMul_snd (x : PolynomialDeRham R) : ofPoly x.fst + dtMul x.snd = x :=
  TrivSqZeroExt.inl_fst_add_inr_snd_eq x

/-- `ofPoly` is injective. -/
theorem ofPoly_injective : Function.Injective (ofPoly : R[X] → PolynomialDeRham R) :=
  TrivSqZeroExt.inl_injective

/-- `dtMul` is injective. -/
theorem dtMul_injective : Function.Injective (dtMul : R[X] → PolynomialDeRham R) :=
  TrivSqZeroExt.inr_injective

@[simp, grind =] theorem ofPoly_inj {f₁ f₂ : R[X]} : ofPoly f₁ = ofPoly f₂ ↔ f₁ = f₂ :=
  ofPoly_injective.eq_iff

@[simp, grind =] theorem dtMul_inj {g₁ g₂ : R[X]} : dtMul g₁ = dtMul g₂ ↔ g₁ = g₂ :=
  dtMul_injective.eq_iff

@[simp, grind =] theorem ofPoly_eq_zero_iff {f : R[X]} : ofPoly f = 0 ↔ f = 0 := by
  rw [← ofPoly_zero, ofPoly_inj]

@[simp, grind =] theorem dtMul_eq_zero_iff {g : R[X]} : dtMul g = 0 ↔ g = 0 := by
  rw [← dtMul_zero, dtMul_inj]

end Basic

section RingBasic

variable {R : Type u} [Ring R]

@[simp, grind =] theorem ofPoly_neg (f : R[X]) : ofPoly (-f) = -ofPoly f :=
  TrivSqZeroExt.inl_neg R[X] f

@[simp, grind =] theorem ofPoly_sub (f₁ f₂ : R[X]) : ofPoly (f₁ - f₂) = ofPoly f₁ - ofPoly f₂ :=
  TrivSqZeroExt.inl_sub R[X] f₁ f₂

@[simp, grind =] theorem dtMul_neg (g : R[X]) : dtMul (-g) = -dtMul g :=
  TrivSqZeroExt.inr_neg R[X] g

@[simp, grind =] theorem dtMul_sub (g₁ g₂ : R[X]) : dtMul (g₁ - g₂) = dtMul g₁ - dtMul g₂ :=
  TrivSqZeroExt.inr_sub R[X] g₁ g₂

end RingBasic

section CommSemiringBasic

variable (R : Type u) [CommSemiring R]

@[simp, grind =] theorem ofPoly_smul (r : R) (f : R[X]) : ofPoly (r • f) = r • ofPoly f :=
  TrivSqZeroExt.ext rfl (smul_zero r).symm

@[simp, grind =] theorem dtMul_smul (r : R) (g : R[X]) : dtMul (r • g) = r • dtMul g :=
  TrivSqZeroExt.ext (smul_zero r).symm rfl

/-- The algebra map `R → PolynomialDeRham R` sends `r` to `ofPoly (C r)`. -/
theorem algebraMap_eq_ofPoly_C (r : R) :
    algebraMap R (PolynomialDeRham R) r = ofPoly (Polynomial.C r) := rfl

/-- Canonical `R`-algebra inclusion `R[t] →ₐ[R] Ω(𝔸¹_R)` sending `f ↦ f(t)`. -/
def ofPolyAlgHom : R[X] →ₐ[R] PolynomialDeRham R := TrivSqZeroExt.inlAlgHom R R[X] R[X]

/-- Canonical `R`-linear inclusion `R[t] →ₗ[R] Ω(𝔸¹_R)` sending `g ↦ g(t) dt`. -/
def dtMulLinearMap : R[X] →ₗ[R] PolynomialDeRham R :=
  (TrivSqZeroExt.inrHom R[X] R[X]).restrictScalars R

/-- Canonical `R`-algebra projection `Ω(𝔸¹_R) →ₐ[R] R[t]` sending `(f, g) ↦ f`. -/
def fstAlgHom : PolynomialDeRham R →ₐ[R] R[X] := TrivSqZeroExt.fstHom R R[X] R[X]

/-- Canonical `R`-linear projection `Ω(𝔸¹_R) →ₗ[R] R[t]` sending `(f, g) ↦ g`. -/
def sndLinearMap : PolynomialDeRham R →ₗ[R] R[X] :=
  (TrivSqZeroExt.sndHom R[X] R[X]).restrictScalars R

theorem ofPolyAlgHom_def : ofPolyAlgHom R = TrivSqZeroExt.inlAlgHom R R[X] R[X] := rfl

theorem dtMulLinearMap_def :
    dtMulLinearMap R = (TrivSqZeroExt.inrHom R[X] R[X]).restrictScalars R := rfl

theorem fstAlgHom_def : fstAlgHom R = TrivSqZeroExt.fstHom R R[X] R[X] := rfl

theorem sndLinearMap_def :
    sndLinearMap R = (TrivSqZeroExt.sndHom R[X] R[X]).restrictScalars R := rfl

@[simp, grind =] theorem ofPolyAlgHom_apply (f : R[X]) : ofPolyAlgHom R f = ofPoly f := rfl

@[simp, grind =] theorem dtMulLinearMap_apply (g : R[X]) : dtMulLinearMap R g = dtMul g := rfl

@[simp, grind =] theorem fstAlgHom_apply (x : PolynomialDeRham R) : fstAlgHom R x = x.fst := rfl

@[simp, grind =] theorem sndLinearMap_apply (x : PolynomialDeRham R) : sndLinearMap R x = x.snd :=
  rfl

end CommSemiringBasic

/-! ### Internal `ℤ`-grading and Koszul graded commutativity -/

section Grading

variable (R : Type u) [CommSemiring R]

/-- The internal `ℤ`-grading of `Ω(𝔸¹_R) = R[t] ⊕ R[t] dt`, concentrated in degree `0` (`R[t]`)
and degree `1` (`R[t] dt`), and `⊥` in all other degrees. -/
def grading (p : ℤ) : Submodule R (PolynomialDeRham R) :=
  if p = 0 then LinearMap.range (ofPolyAlgHom R).toLinearMap
  else if p = 1 then LinearMap.range (dtMulLinearMap R)
  else ⊥

theorem grading_def (p : ℤ) :
    grading R p =
      if p = 0 then LinearMap.range (ofPolyAlgHom R).toLinearMap
      else if p = 1 then LinearMap.range (dtMulLinearMap R)
      else ⊥ := rfl

variable {R}

@[simp, grind =] theorem mem_grading_zero_iff {x : PolynomialDeRham R} :
    x ∈ grading R 0 ↔ x.snd = 0 := by
  simp only [grading, ↓reduceIte, LinearMap.mem_range, AlgHom.toLinearMap_apply,
    ofPolyAlgHom_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ by rw [← hf]; rfl, fun h ↦ ⟨x.fst, TrivSqZeroExt.ext rfl h.symm⟩⟩

@[simp, grind =] theorem mem_grading_one_iff {x : PolynomialDeRham R} :
    x ∈ grading R 1 ↔ x.fst = 0 := by
  simp only [grading, one_ne_zero, ↓reduceIte, LinearMap.mem_range, dtMulLinearMap_apply]
  exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg]; rfl, fun h ↦ ⟨x.snd, TrivSqZeroExt.ext h.symm rfl⟩⟩

/-- Outside degrees `0` and `1`, the graded pieces of `Ω(𝔸¹_R)` vanish. -/
theorem grading_eq_bot_of_ne {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) : grading R p = ⊥ := by
  simp [grading, hp0, hp1]

/-- Complete membership characterization for `grading R p`. -/
theorem mem_grading_iff {p : ℤ} {x : PolynomialDeRham R} :
    x ∈ grading R p ↔ (p = 0 ∧ x.snd = 0) ∨ (p = 1 ∧ x.fst = 0) ∨ x = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [mem_grading_zero_iff, true_and, zero_ne_one, false_and, false_or, iff_self_or]
    exact fun hx ↦ by subst hx; rfl
  · rcases eq_or_ne p 1 with rfl | hp1
    · simp only [mem_grading_one_iff, one_ne_zero, false_and, true_and, false_or, iff_self_or]
      exact fun hx ↦ by subst hx; rfl
    · simp [grading_eq_bot_of_ne hp0 hp1, hp0, hp1]

/-- Every `ofPoly f` is homogeneous of degree `0`. -/
theorem ofPoly_mem_grading_zero (f : R[X]) : ofPoly f ∈ grading R 0 := mem_grading_zero_iff.mpr rfl

/-- Every `dtMul g` is homogeneous of degree `1`. -/
theorem dtMul_mem_grading_one (g : R[X]) : dtMul g ∈ grading R 1 := mem_grading_one_iff.mpr rfl

/-- The basis `1`-form `dt` is homogeneous of degree `1`. -/
theorem dt_mem_grading_one : (dt : PolynomialDeRham R) ∈ grading R 1 := dtMul_mem_grading_one 1

variable (R)

/-- Internal `GradedAlgebra` instance on `Ω(𝔸¹_R)` with grading `grading R`. -/
instance instGradedAlgebraGrading : GradedAlgebra (grading R) := by
  let proj0 : PolynomialDeRham R →ₗ[R] ↥(grading R 0) :=
    ((ofPolyAlgHom R).toLinearMap.comp (fstAlgHom R).toLinearMap).codRestrict (grading R 0)
      fun x ↦ ofPoly_mem_grading_zero x.fst
  let proj1 : PolynomialDeRham R →ₗ[R] ↥(grading R 1) :=
    ((dtMulLinearMap R).comp (sndLinearMap R)).codRestrict (grading R 1)
      fun x ↦ dtMul_mem_grading_one x.snd
  let dec : PolynomialDeRham R →ₗ[R] ⨁ p : ℤ, ↥(grading R p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(grading R p)) 0).comp proj0 +
      (DirectSum.lof R ℤ (fun p ↦ ↥(grading R p)) 1).comp proj1
  have hdec : DirectSum.Decomposition (grading R) :=
    DirectSum.Decomposition.ofLinearMap (grading R) dec
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, dec, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof]
        exact ofPoly_fst_add_dtMul_snd x)
      (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply, dec,
          LinearMap.add_apply]
        rcases eq_or_ne p 0 with rfl | hp0
        · have hx := mem_grading_zero_iff.mp x.2
          rw [show proj0 x.1 = x from Subtype.ext (TrivSqZeroExt.ext rfl hx.symm),
            show proj1 x.1 = 0 from Subtype.ext (TrivSqZeroExt.ext rfl hx), map_zero, add_zero]
        · rcases eq_or_ne p 1 with rfl | hp1
          · have hx := mem_grading_one_iff.mp x.2
            rw [show proj0 x.1 = 0 from Subtype.ext (TrivSqZeroExt.ext hx rfl),
              show proj1 x.1 = x from Subtype.ext (TrivSqZeroExt.ext hx.symm rfl),
              map_zero, zero_add]
          · have hx0 : x = 0 :=
              Subtype.ext ((Submodule.eq_bot_iff _).mp (grading_eq_bot_of_ne hp0 hp1) x.1 x.2)
            subst hx0; simp)
  exact
    { one_mem := mem_grading_zero_iff.mpr rfl
      mul_mem := fun p q a b ha hb ↦ by
        rcases mem_grading_iff.mp ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
        · rcases mem_grading_iff.mp hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
          · simp [ha', hb']
          · simp [hb']
          · simp
        · rcases mem_grading_iff.mp hb with ⟨rfl, _⟩ | ⟨rfl, hb'⟩ | rfl
          · simp [ha']
          · rw [show a * b = 0 from TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', hb'])]
            exact zero_mem _
          · simp
        · simp
      __ := hdec }

/-- The degree-`0` homogeneous component of `x ∈ Ω(𝔸¹_R)` is `ofPoly x.fst`. -/
@[simp, grind =]
theorem decompose_zero_apply (x : PolynomialDeRham R) :
    (DirectSum.decompose (grading R) x 0 : PolynomialDeRham R) = ofPoly x.fst := by
  conv_lhs => rw [(ofPoly_fst_add_dtMul_snd x).symm]
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same (grading R) (ofPoly_mem_grading_zero x.fst),
    DirectSum.decompose_of_mem_ne (grading R) (dtMul_mem_grading_one x.snd) one_ne_zero, add_zero]

/-- The degree-`1` homogeneous component of `x ∈ Ω(𝔸¹_R)` is `dtMul x.snd`. -/
@[simp, grind =]
theorem decompose_one_apply (x : PolynomialDeRham R) :
    (DirectSum.decompose (grading R) x 1 : PolynomialDeRham R) = dtMul x.snd := by
  conv_lhs => rw [(ofPoly_fst_add_dtMul_snd x).symm]
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_ne (grading R) (ofPoly_mem_grading_zero x.fst) zero_ne_one,
    DirectSum.decompose_of_mem_same (grading R) (dtMul_mem_grading_one x.snd), zero_add]

/-- Every homogeneous component of `x ∈ Ω(𝔸¹_R)` in degree `p ≠ 0, 1` vanishes. -/
theorem decompose_of_ne {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (x : PolynomialDeRham R) :
    (DirectSum.decompose (grading R) x p : PolynomialDeRham R) = 0 :=
  (Submodule.eq_bot_iff _).mp (grading_eq_bot_of_ne hp0 hp1) _
    (DirectSum.decompose (grading R) x p).2

end Grading

/-- The polynomial de Rham algebra `Ω(𝔸¹_R)` is Koszul graded-commutative: degree-`0` elements
commute, while any two degree-`1` elements satisfy `a * b = 0 = -(b * a)`. -/
instance instIsGradedCommutativeGrading (R : Type u) [CommRing R] :
    IsGradedCommutative (grading R) where
  mul_comm_koszul p q a b ha hb := by
    rcases mem_grading_iff.mp ha with ⟨rfl, _⟩ | ⟨rfl, ha'⟩ | rfl
    · simp [mul_comm a b]
    · rcases mem_grading_iff.mp hb with ⟨rfl, _⟩ | ⟨rfl, hb'⟩ | rfl
      · simp [mul_comm a b]
      · simp [show a * b = 0 from TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', hb']),
          show b * a = 0 from TrivSqZeroExt.ext (by simp [hb']) (by simp [ha', hb'])]
      · simp
    · simp

/-! ### The de Rham differential and CDGA structure -/

section Differential

variable (R : Type u) [CommSemiring R]

/-- The **polynomial de Rham differential** `d : Ω(𝔸¹_R) →ₗ[R] Ω(𝔸¹_R)`, sending
`f(t) + g(t) dt ↦ f'(t) dt`. -/
def diff : PolynomialDeRham R →ₗ[R] PolynomialDeRham R :=
  (dtMulLinearMap R).comp (Polynomial.derivative.comp (fstAlgHom R).toLinearMap)

theorem diff_def :
    diff R = (dtMulLinearMap R).comp (Polynomial.derivative.comp (fstAlgHom R).toLinearMap) := rfl

@[simp, grind =] theorem diff_apply (x : PolynomialDeRham R) : diff R x = dtMul x.fst.derivative :=
  rfl

@[simp, grind =] theorem diff_ofPoly (f : R[X]) : diff R (ofPoly f) = dtMul f.derivative := rfl

@[grind =] theorem diff_dtMul (g : R[X]) : diff R (dtMul g) = 0 := by simp [diff_apply]

@[grind =] theorem diff_dt : diff R (dt : PolynomialDeRham R) = 0 := diff_dtMul R 1

@[simp, grind =] theorem fst_diff (x : PolynomialDeRham R) : (diff R x).fst = 0 := rfl

@[simp, grind =] theorem snd_diff (x : PolynomialDeRham R) : (diff R x).snd = x.fst.derivative :=
  rfl

@[grind =] theorem diff_t : diff R (t : PolynomialDeRham R) = dt := by
  rw [t_def, diff_ofPoly, Polynomial.derivative_X, dt_def]

@[grind =] theorem diff_sq_zero (x : PolynomialDeRham R) : diff R (diff R x) = 0 := by
  simp [diff_apply]

@[simp] theorem diff_comp_diff : (diff R).comp (diff R) = 0 := LinearMap.ext (diff_sq_zero R)

/-- Characterization of cycles (`ker d`) over an arbitrary commutative semiring. -/
theorem mem_ker_diff_iff (x : PolynomialDeRham R) :
    x ∈ LinearMap.ker (diff R) ↔ x.fst.derivative = 0 := by
  simp [LinearMap.mem_ker]

/-- Characterization of boundaries (`range d`) over an arbitrary commutative semiring. -/
theorem mem_range_diff_iff (x : PolynomialDeRham R) :
    x ∈ LinearMap.range (diff R) ↔ x.fst = 0 ∧ ∃ f : R[X], f.derivative = x.snd := by
  simp only [LinearMap.mem_range, diff_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨by rw [← hy]; rfl, y.fst, congrArg TrivSqZeroExt.snd hy⟩,
    fun ⟨hf, f, hfd⟩ ↦ ⟨ofPoly f, TrivSqZeroExt.ext hf.symm hfd⟩⟩

end Differential

section CDGA

variable (R : Type u) [CommRing R]

/-- The polynomial de Rham algebra `(Ω(𝔸¹_R), d)` is a differential graded `R`-algebra
(`TauCeti.IsDGAlgebra`). -/
theorem isDGAlgebra : IsDGAlgebra (grading R) (diff R) where
  map_mem {p a} ha := by
    rcases mem_grading_iff.mp ha with ⟨rfl, _⟩ | ⟨rfl, ha'⟩ | rfl
    · rw [zero_add, diff_apply]; exact dtMul_mem_grading_one a.fst.derivative
    · simp [ha']
    · simp
  sq_zero := diff_sq_zero R
  leibniz {p a} ha b := by
    rcases mem_grading_iff.mp ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · exact TrivSqZeroExt.ext (by simp)
        (by simp [Polynomial.derivative_mul, ha', smul_eq_mul, add_comm, mul_comm])
    · exact TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', Int.negOnePow_one])
    · simp

/-- The polynomial de Rham algebra `(Ω(𝔸¹_R), d)` is a **commutative differential graded algebra**
(`TauCeti.IsCommDGAlgebra`). -/
theorem isCommDGAlgebra : IsCommDGAlgebra (grading R) (diff R) :=
  (isDGAlgebra R).isCommDGAlgebra

/-! ### Canonical DG algebra morphisms: inclusion and evaluation augmentations -/

/-- The canonical inclusion of constants `R → Ω(𝔸¹_R)` as a morphism of differential graded
`R`-algebras from the trivially graded ground ring `R`. -/
def incl : DGAlgHom (isDGAlgebra_trivialGrading R) (isDGAlgebra R) := (isDGAlgebra R).unitHom

theorem incl_def : incl R = (isDGAlgebra R).unitHom := rfl

@[simp, grind =] theorem incl_apply (r : R) : incl R r = ofPoly (Polynomial.C r) :=
  ((isDGAlgebra R).unitHom_apply r).trans (algebraMap_eq_ofPoly_C R r)

/-- The underlying algebra map of `incl R` is `Algebra.ofId R (PolynomialDeRham R)`. -/
theorem incl_toAlgHom :
    (incl R).toGradedAlgHom.toAlgHom = Algebra.ofId R (PolynomialDeRham R) := by ext

/-- Evaluation at a point `a ∈ R` as an `R`-algebra homomorphism `Ω(𝔸¹_R) →ₐ[R] R` sending
`f(t) + g(t) dt ↦ f(a)`. -/
def evalAlgHom (a : R) : PolynomialDeRham R →ₐ[R] R := (Polynomial.aeval a).comp (fstAlgHom R)

theorem evalAlgHom_def (a : R) : evalAlgHom R a = (Polynomial.aeval a).comp (fstAlgHom R) := rfl

@[simp, grind =] theorem evalAlgHom_apply (a : R) (x : PolynomialDeRham R) :
    evalAlgHom R a x = x.fst.eval a := by simp [evalAlgHom]

/-- Evaluation at a point `a ∈ R` as a DG algebra augmentation `Ω(𝔸¹_R) → R` (where `R` carries the
trivial degree-`0` grading and zero differential). -/
def eval (a : R) : DGAlgAugmentation (isDGAlgebra R) where
  toGradedAlgHom :=
    { toAlgHom := evalAlgHom R a
      map_mem := fun {p x} hx ↦ by
        rcases mem_grading_iff.mp hx with ⟨rfl, _⟩ | ⟨rfl, hx'⟩ | rfl
        · exact (mem_trivialGrading_iff R R).mpr (Or.inl rfl)
        · change evalAlgHom R a x ∈ trivialGrading R R 1
          rw [evalAlgHom_apply, hx', Polynomial.eval_zero]; exact zero_mem _
        · simp }
  map_d' x := by
    change (0 : R) = evalAlgHom R a (diff R x)
    rw [evalAlgHom_apply, fst_diff, Polynomial.eval_zero]

theorem eval_toAlgHom (a : R) : (eval R a).toGradedAlgHom.toAlgHom = evalAlgHom R a := rfl

@[simp, grind =] theorem eval_apply (a : R) (x : PolynomialDeRham R) :
    eval R a x = x.fst.eval a := evalAlgHom_apply R a x

@[grind =] theorem eval_ofPoly (a : R) (f : R[X]) : eval R a (ofPoly f) = f.eval a :=
  eval_apply R a (ofPoly f)

@[grind =] theorem eval_dtMul (a : R) (g : R[X]) : eval R a (dtMul g) = 0 := by
  rw [eval_apply, fst_dtMul, Polynomial.eval_zero]

@[grind =] theorem eval_dt (a : R) : eval R a (dt : PolynomialDeRham R) = 0 :=
  eval_dtMul R a 1

@[grind =] theorem eval_t (a : R) : eval R a (t : PolynomialDeRham R) = a := by
  rw [t_def, eval_ofPoly, Polynomial.eval_X]

/-- Evaluation augmentation at `0 ∈ R`. -/
def evalZero : DGAlgAugmentation (isDGAlgebra R) := eval R 0

/-- Evaluation augmentation at `1 ∈ R`. -/
def evalOne : DGAlgAugmentation (isDGAlgebra R) := eval R 1

theorem evalZero_def : evalZero R = eval R 0 := rfl

theorem evalOne_def : evalOne R = eval R 1 := rfl

@[simp, grind =] theorem evalZero_apply (x : PolynomialDeRham R) : evalZero R x = x.fst.eval 0 :=
  eval_apply R 0 x

@[simp, grind =] theorem evalOne_apply (x : PolynomialDeRham R) : evalOne R x = x.fst.eval 1 :=
  eval_apply R 1 x

@[grind =] theorem eval_incl (a r : R) : eval R a (incl R r) = r := by
  simp [eval_apply, incl_apply]

@[simp, grind =] theorem eval_comp_incl (a : R) :
    (eval R a).comp (incl R) = DGAlgHom.id (isDGAlgebra_trivialGrading R) := by ext r; simp

@[grind =] theorem evalAlgHom_comp_ofId (a : R) :
    (evalAlgHom R a).comp (Algebra.ofId R (PolynomialDeRham R)) = AlgHom.id R R := by ext

@[simp, grind =] theorem evalZero_comp_incl :
    (evalZero R).comp (incl R) = DGAlgHom.id (isDGAlgebra_trivialGrading R) := eval_comp_incl R 0

@[simp, grind =] theorem evalOne_comp_incl :
    (evalOne R).comp (incl R) = DGAlgHom.id (isDGAlgebra_trivialGrading R) := eval_comp_incl R 1

/-- Unconditionally over any commutative ring `R`, `(eval R a).cohomologyMap` is a left inverse to
`(incl R).cohomologyMap`. -/
@[simp, grind =] theorem cohomologyMap_eval_comp_incl (a : R) :
    (eval R a).cohomologyMap.comp (incl R).cohomologyMap =
      GradedAlgHom.id R (isDGAlgebra_trivialGrading R).cohomologyGrading := by
  rw [← DGAlgHom.cohomologyMap_comp, eval_comp_incl, DGAlgHom.cohomologyMap_id]

@[simp, grind =] theorem cohomologyMap_eval_incl_apply (a : R) (c) :
    (eval R a).cohomologyMap ((incl R).cohomologyMap c) = c := by
  simpa only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply] using
    DFunLike.congr_fun (cohomologyMap_eval_comp_incl R a) c

end CDGA

end PolynomialDeRham

/-! ### Formal polynomial integration over `ℚ`-algebras -/

section PolyIntegral

variable {R : Type u} [CommRing R] [Algebra ℚ R]

private lemma algebraMap_inv_add_one_mul (n : ℕ) :
    algebraMap ℚ R (n + 1 : ℚ)⁻¹ * ((n : R) + 1) = 1 := by
  have hcast : ((n : R) + 1) = algebraMap ℚ R (n + 1 : ℚ) := by simp
  rw [hcast, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]

/-- The **formal polynomial antiderivative** `polyIntegral : R[X] →ₗ[R] R[X]` over a commutative
`ℚ`-algebra `R`, sending `∑ cₙ Xⁿ ↦ ∑ ((n + 1)⁻¹ · cₙ) Xⁿ⁺¹`. -/
def polyIntegral : R[X] →ₗ[R] R[X] where
  toFun g := g.sum fun n c ↦ Polynomial.monomial (n + 1) (algebraMap ℚ R (n + 1 : ℚ)⁻¹ * c)
  map_add' f g := by rw [Polynomial.sum_add_index] <;> simp [mul_add]
  map_smul' r g := by
    dsimp
    rw [Polynomial.sum_smul_index']
    · simp only [Polynomial.sum, Polynomial.smul_eq_C_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_monomial, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
    · intro n; simp

theorem polyIntegral_def (g : R[X]) :
    polyIntegral g =
      g.sum fun n c ↦ Polynomial.monomial (n + 1) (algebraMap ℚ R (n + 1 : ℚ)⁻¹ * c) := rfl

@[simp, grind =] theorem coeff_polyIntegral_zero (g : R[X]) : (polyIntegral g).coeff 0 = 0 := by
  rw [polyIntegral_def, Polynomial.coeff_sum, Polynomial.sum_def]; simp [Polynomial.coeff_monomial]

@[simp, grind =] theorem coeff_polyIntegral_succ (g : R[X]) (k : ℕ) :
    (polyIntegral g).coeff (k + 1) = algebraMap ℚ R (k + 1 : ℚ)⁻¹ * g.coeff k := by
  rw [polyIntegral_def, Polynomial.coeff_sum, Polynomial.sum_def, Finset.sum_eq_single k]
  · simp
  · intro n _ hnk; simp [Polynomial.coeff_monomial, hnk]
  · intro hk; simp [Polynomial.notMem_support_iff.mp hk]

@[simp, grind =] theorem polyIntegral_monomial (n : ℕ) (c : R) :
    polyIntegral (Polynomial.monomial n c) =
      Polynomial.monomial (n + 1) (algebraMap ℚ R (n + 1 : ℚ)⁻¹ * c) := by
  rw [polyIntegral_def, Polynomial.sum_monomial_index]; simp

@[simp, grind =] theorem polyIntegral_C (c : R) :
    polyIntegral (Polynomial.C c) = Polynomial.C c * Polynomial.X := by
  ext k; rcases k with _ | _ | m <;> simp

@[simp, grind =] theorem polyIntegral_X_pow (n : ℕ) :
    polyIntegral (Polynomial.X ^ n : R[X]) =
      algebraMap ℚ R (n + 1 : ℚ)⁻¹ • (Polynomial.X ^ (n + 1) : R[X]) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyIntegral_monomial, mul_one,
    ← Polynomial.monomial_one_right_eq_X_pow, Polynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Evaluating the formal integral at `0` yields `0`. -/
@[simp, grind =] theorem eval_zero_polyIntegral (g : R[X]) : (polyIntegral g).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyIntegral_zero]

/-- **First Fundamental Theorem of Calculus for polynomials**: `(polyIntegral g).derivative = g`. -/
@[simp, grind =] theorem derivative_polyIntegral (g : R[X]) : (polyIntegral g).derivative = g := by
  ext k
  rw [Polynomial.coeff_derivative, coeff_polyIntegral_succ, mul_right_comm,
    algebraMap_inv_add_one_mul, one_mul]

/-- **Second Fundamental Theorem of Calculus for polynomials**:
`polyIntegral f.derivative = f - C (f.eval 0)`. -/
@[simp, grind =]
theorem polyIntegral_derivative (f : R[X]) :
    polyIntegral f.derivative = f - Polynomial.C (f.eval 0) := by
  ext k
  cases k with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ m =>
    rw [coeff_polyIntegral_succ, Polynomial.coeff_derivative, mul_comm (f.coeff (m + 1)),
      ← mul_assoc, algebraMap_inv_add_one_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_succ, sub_zero]

/-- Over a commutative `ℚ`-algebra `R`, a polynomial has zero derivative iff it is constant. -/
theorem derivative_eq_zero_iff_exists_C (f : R[X]) :
    f.derivative = 0 ↔ ∃ r : R, f = Polynomial.C r := by
  refine ⟨fun hf ↦ ⟨f.eval 0, ?_⟩, fun ⟨r, hr⟩ ↦ by rw [hr, Polynomial.derivative_C]⟩
  have h := polyIntegral_derivative f
  rw [hf, map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Over a commutative `ℚ`-algebra `R`, the formal derivative `R[X] → R[X]` is surjective. -/
theorem derivative_surjective : Function.Surjective (Polynomial.derivative : R[X] → R[X]) :=
  fun g ↦ ⟨polyIntegral g, derivative_polyIntegral g⟩

end PolyIntegral

/-! ### Contracting homotopy, path integrals, and the algebraic Poincaré lemma -/

namespace PolynomialDeRham

private theorem mk_eq_mk_iff_sub_mem_range {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    {x y : hA.cycles} :
    Ideal.Quotient.mk hA.boundaries.asIdeal x = Ideal.Quotient.mk hA.boundaries.asIdeal y ↔
      (x : A) - (y : A) ∈ LinearMap.range dA := by
  rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, hA.mem_boundaries, Subalgebra.coe_sub]

private theorem cohomologyMap_eq_of_homotopy {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {f g : DGAlgHom hA hB} (H : A →ₗ[R] B)
    (hH : ∀ a : A, f a - g a = dB (H a) + H (dA a)) :
    f.cohomologyMap = g.cohomologyMap := by
  apply GradedAlgHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.cohomologyMap_mk, g.cohomologyMap_mk, mk_eq_mk_iff_sub_mem_range hB]
  refine ⟨H (z : A), ?_⟩
  rw [f.cyclesMap_apply_coe, g.cyclesMap_apply_coe]
  have key := hH (z : A)
  rw [hA.mem_cycles.mp z.2, map_zero, add_zero] at key
  exact key.symm

section Poincare

variable (R : Type u) [CommRing R] [Algebra ℚ R]

/-- The **contracting homotopy** `h : Ω(𝔸¹_R) →ₗ[R] Ω(𝔸¹_R)` anchored at `0`, of degree `-1`,
sending `f(t) + g(t) dt ↦ (∫₀ᵗ g(s) ds)`. -/
def contractingHomotopy : PolynomialDeRham R →ₗ[R] PolynomialDeRham R :=
  (ofPolyAlgHom R).toLinearMap.comp (polyIntegral.comp (sndLinearMap R))

theorem contractingHomotopy_def :
    contractingHomotopy R =
      (ofPolyAlgHom R).toLinearMap.comp (polyIntegral.comp (sndLinearMap R)) := rfl

@[simp, grind =] theorem contractingHomotopy_apply (x : PolynomialDeRham R) :
    contractingHomotopy R x = ofPoly (polyIntegral x.snd) := rfl

@[grind =] theorem contractingHomotopy_ofPoly (f : R[X]) :
    contractingHomotopy R (ofPoly f) = 0 := by simp [contractingHomotopy_apply]

@[simp, grind =] theorem contractingHomotopy_dtMul (g : R[X]) :
    contractingHomotopy R (dtMul g) = ofPoly (polyIntegral g) := rfl

/-- `contractingHomotopy R` lowers degree by `1`: it maps `grading R p` into `grading R (p - 1)`. -/
theorem contractingHomotopy_mem_grading {p : ℤ} {x : PolynomialDeRham R} (hx : x ∈ grading R p) :
    contractingHomotopy R x ∈ grading R (p - 1) := by
  rcases mem_grading_iff.mp hx with ⟨rfl, hx'⟩ | ⟨rfl, _⟩ | rfl
  · simp [hx']
  · rw [sub_self, contractingHomotopy_apply]; exact ofPoly_mem_grading_zero _
  · simp

/-- Basepoint-shifted contracting homotopy `h_a : Ω(𝔸¹_R) →ₗ[R] Ω(𝔸¹_R)` anchored at `a ∈ R`,
sending `f(t) + g(t) dt ↦ (∫ₐᵗ g(s) ds)`. -/
def contractingHomotopyAt (a : R) : PolynomialDeRham R →ₗ[R] PolynomialDeRham R :=
  contractingHomotopy R -
    (incl R).toGradedAlgHom.toAlgHom.toLinearMap.comp
      ((evalAlgHom R a).toLinearMap.comp (contractingHomotopy R))

theorem contractingHomotopyAt_def (a : R) :
    contractingHomotopyAt R a =
      contractingHomotopy R -
        (incl R).toGradedAlgHom.toAlgHom.toLinearMap.comp
          ((evalAlgHom R a).toLinearMap.comp (contractingHomotopy R)) := rfl

@[simp, grind =] theorem contractingHomotopyAt_apply (a : R) (x : PolynomialDeRham R) :
    contractingHomotopyAt R a x =
      ofPoly (polyIntegral x.snd - Polynomial.C ((polyIntegral x.snd).eval a)) := by
  simp [contractingHomotopyAt_def, incl_apply]

@[simp, grind =] theorem contractingHomotopyAt_zero :
    contractingHomotopyAt R 0 = contractingHomotopy R := by ext x <;> simp

/-- **Fundamental homotopy equation at any basepoint `a ∈ R`**:
`d (h_a x) + h_a (d x) = x - incl (eval a x)`. -/
theorem diff_comp_homotopyAt_add_homotopyAt_comp_diff (a : R) (x : PolynomialDeRham R) :
    diff R (contractingHomotopyAt R a x) + contractingHomotopyAt R a (diff R x) =
      x - incl R (eval R a x) := by
  have heval : (x.fst - Polynomial.C (x.fst.eval 0)).eval a = x.fst.eval a - x.fst.eval 0 := by simp
  exact TrivSqZeroExt.ext (by simp [heval]) (by simp)

/-- **Fundamental homotopy equation anchored at `0`**:
`d (h x) + h (d x) = x - incl (eval 0 x)`. -/
theorem diff_comp_homotopy_add_homotopy_comp_diff (x : PolynomialDeRham R) :
    diff R (contractingHomotopy R x) + contractingHomotopy R (diff R x) =
      x - incl R (eval R 0 x) := by
  simpa only [contractingHomotopyAt_zero] using
    diff_comp_homotopyAt_add_homotopyAt_comp_diff R 0 x

/-- Definite formal path integral `∫ₐᵇ : Ω(𝔸¹_R) →ₗ[R] R`, sending
`f(t) + g(t) dt ↦ (polyIntegral g)(b) - (polyIntegral g)(a)`. -/
def pathIntegral (a b : R) : PolynomialDeRham R →ₗ[R] R :=
  ((evalAlgHom R b).toLinearMap - (evalAlgHom R a).toLinearMap).comp (contractingHomotopy R)

theorem pathIntegral_def (a b : R) :
    pathIntegral R a b =
      ((evalAlgHom R b).toLinearMap - (evalAlgHom R a).toLinearMap).comp
        (contractingHomotopy R) := rfl

@[simp, grind =] theorem pathIntegral_apply (a b : R) (x : PolynomialDeRham R) :
    pathIntegral R a b x = (polyIntegral x.snd).eval b - (polyIntegral x.snd).eval a := rfl

/-- **Stokes / Fundamental Theorem of Calculus identity**: `∫ₐᵇ d x = eval b x - eval a x`. -/
@[grind =] theorem pathIntegral_diff (a b : R) (x : PolynomialDeRham R) :
    pathIntegral R a b (diff R x) = eval R b x - eval R a x := by simp [pathIntegral_apply]

/-- Over `[Algebra ℚ R]`, `ker (diff R)` consists of forms with constant degree-`0` part. -/
theorem mem_ker_diff_iff_exists_C (x : PolynomialDeRham R) :
    x ∈ LinearMap.ker (diff R) ↔ ∃ r : R, x.fst = Polynomial.C r := by
  rw [mem_ker_diff_iff, derivative_eq_zero_iff_exists_C]

/-- Over `[Algebra ℚ R]`, `range (diff R)` consists precisely of forms with `x.fst = 0`. -/
theorem mem_range_diff_iff_fst_eq_zero (x : PolynomialDeRham R) :
    x ∈ LinearMap.range (diff R) ↔ x.fst = 0 := by
  rw [mem_range_diff_iff]
  exact ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, polyIntegral x.snd, derivative_polyIntegral x.snd⟩⟩

/-- Over `[Algebra ℚ R]`, `LinearMap.range (diff R) = grading R 1`. -/
theorem range_diff_eq_grading_one : LinearMap.range (diff R) = grading R 1 := by
  ext x; rw [mem_range_diff_iff_fst_eq_zero, mem_grading_one_iff]

/-- Over `[Algebra ℚ R]`, any two point evaluations `eval a` and `eval b` agree on every cycle. -/
theorem eval_eq_of_mem_ker_diff {x : PolynomialDeRham R} (hx : x ∈ LinearMap.ker (diff R))
    (a b : R) : eval R a x = eval R b x := by
  have hpath := pathIntegral_diff R a b x
  rw [LinearMap.mem_ker.mp hx, map_zero] at hpath
  exact (sub_eq_zero.mp hpath.symm).symm

/-- Over `[Algebra ℚ R]`, `evalZero` and `evalOne` agree on every cycle `x ∈ ker (diff R)`. -/
theorem evalZero_eq_evalOne_of_mem_ker_diff {x : PolynomialDeRham R}
    (hx : x ∈ LinearMap.ker (diff R)) : evalZero R x = evalOne R x :=
  eval_eq_of_mem_ker_diff R hx 0 1

/-- Over `[Algebra ℚ R]`, `(incl R).cohomologyMap` is a left inverse to `(eval R a).cohomologyMap`
for every `a ∈ R`. -/
@[simp, grind =]
theorem cohomologyMap_incl_comp_eval (a : R) :
    (incl R).cohomologyMap.comp (eval R a).cohomologyMap =
      GradedAlgHom.id R (isDGAlgebra R).cohomologyGrading := by
  rw [← DGAlgHom.cohomologyMap_comp, ← DGAlgHom.cohomologyMap_id]
  exact cohomologyMap_eq_of_homotopy (-contractingHomotopyAt R a) fun x ↦ by
    have h := diff_comp_homotopyAt_add_homotopyAt_comp_diff R a x
    simp only [DGAlgHom.comp_apply, DGAlgHom.id_apply, LinearMap.neg_apply, map_neg]
    rw [← neg_add, h, neg_sub]

/-- Over `[Algebra ℚ R]`, all evaluation augmentations `eval R a` induce the exact same graded
algebra homomorphism on cohomology. -/
theorem cohomologyMap_eval_eq (a b : R) : (eval R a).cohomologyMap = (eval R b).cohomologyMap :=
  cohomologyMap_eq_of_homotopy (pathIntegral R b a) fun x ↦ by
    simp only [LinearMap.zero_apply, zero_add, pathIntegral_diff]

/-- Over `[Algebra ℚ R]`, `evalZero R` and `evalOne R` induce the same map on cohomology. -/
theorem cohomologyMap_evalZero_eq_evalOne :
    (evalZero R).cohomologyMap = (evalOne R).cohomologyMap := cohomologyMap_eval_eq R 0 1

@[simp, grind =] theorem cohomologyMap_incl_eval_apply (a : R) (c) :
    (incl R).cohomologyMap ((eval R a).cohomologyMap c) = c := by
  simpa only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply] using
    DFunLike.congr_fun (cohomologyMap_incl_comp_eval R a) c

/-- **Algebraic Poincaré Lemma (quasi-isomorphism)**: over any commutative `ℚ`-algebra `R`,
`incl R : R → Ω(𝔸¹_R)` induces a bijective graded algebra homomorphism on cohomology. -/
theorem cohomologyMap_incl_bijective : Function.Bijective (incl R).cohomologyMap :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(eval R 0).cohomologyMap, cohomologyMap_eval_incl_apply R 0, cohomologyMap_incl_eval_apply R 0⟩

/-- Over any commutative `ℚ`-algebra `R`, every point evaluation `eval R a : Ω(𝔸¹_R) → R` is a
quasi-isomorphism of differential graded algebras. -/
theorem cohomologyMap_eval_bijective (a : R) : Function.Bijective (eval R a).cohomologyMap :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(incl R).cohomologyMap, cohomologyMap_incl_eval_apply R a, cohomologyMap_eval_incl_apply R a⟩

/-- Explicit `R`-algebra isomorphism `H(Ω(𝔸¹_R)) ≃ₐ[R] R` induced by `evalZero R` and `incl R`
over any commutative `ℚ`-algebra `R`. -/
def cohomologyAlgEquiv : (isDGAlgebra R).Cohomology ≃ₐ[R] R :=
  (AlgEquiv.ofAlgHom (eval R 0).cohomologyMap.toAlgHom (incl R).cohomologyMap.toAlgHom
    (AlgHom.ext fun c ↦ cohomologyMap_eval_incl_apply R 0 c)
    (AlgHom.ext fun c ↦ cohomologyMap_incl_eval_apply R 0 c)).trans
    (algEquivCohomologyOfZero (trivialGrading R R)).symm

@[simp, grind =]
theorem cohomologyAlgEquiv_mk (z : (isDGAlgebra R).cycles) :
    cohomologyAlgEquiv R (Ideal.Quotient.mk (isDGAlgebra R).boundaries.asIdeal z) =
      z.1.fst.eval 0 := by
  change (algEquivCohomologyOfZero (trivialGrading R R)).symm
      ((eval R 0).cohomologyMap (Ideal.Quotient.mk _ z)) = z.1.fst.eval 0
  rw [DGAlgHom.cohomologyMap_mk]
  have hcyc : (eval R 0).cyclesMap z =
      ⟨z.1.fst.eval 0, (isDGAlgebra_trivialGrading R).mem_cycles.mpr rfl⟩ :=
    Subtype.ext (by rw [DGAlgHom.cyclesMap_apply_coe, eval_apply])
  rw [hcyc, ← algEquivCohomologyOfZero_apply (trivialGrading R R), AlgEquiv.symm_apply_apply]

@[simp, grind =]
theorem cohomologyAlgEquiv_symm_apply (r : R) :
    (cohomologyAlgEquiv R).symm r =
      Ideal.Quotient.mk (isDGAlgebra R).boundaries.asIdeal
        ⟨incl R r, (isDGAlgebra R).mem_cycles.mpr (by simp [incl_apply])⟩ := by
  change (incl R).cohomologyMap (algEquivCohomologyOfZero (trivialGrading R R) r) = _
  rw [algEquivCohomologyOfZero_apply, DGAlgHom.cohomologyMap_mk]
  congr 1; exact Subtype.ext (DGAlgHom.cyclesMap_apply_coe (incl R) _)

/-- All nonzero-degree cohomology pieces of `Ω(𝔸¹_R)` vanish over any commutative `ℚ`-algebra `R`.
-/
theorem cohomologyGrading_eq_bot_of_ne_zero {p : ℤ} (hp : p ≠ 0) :
    (isDGAlgebra R).cohomologyGrading p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra R).mem_cohomologyGrading.mp hc
  rw [(isDGAlgebra R).quotientMk_eq_zero_iff, (isDGAlgebra R).mem_boundaries]
  rcases eq_or_ne p 1 with rfl | hp1
  · exact (mem_range_diff_iff_fst_eq_zero R z.1).mpr (mem_grading_one_iff.mp hz)
  · rw [(Submodule.eq_bot_iff _).mp (grading_eq_bot_of_ne hp hp1) z.1 hz]; exact zero_mem _

/-- Over any commutative `ℚ`-algebra `R`, `H(Ω(𝔸¹_R))` is concentrated in degree `0`. -/
theorem cohomologyGrading_zero_eq_top : (isDGAlgebra R).cohomologyGrading 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨r, rfl⟩ := (cohomologyAlgEquiv R).symm.surjective c
  rw [cohomologyAlgEquiv_symm_apply]
  exact (isDGAlgebra R).mem_cohomologyGrading.mpr ⟨_, by simp [incl_apply], rfl⟩

/-- `cohomologyAlgEquiv R` respects the `ℤ`-gradings, carrying `(isDGAlgebra R).cohomologyGrading p`
onto `trivialGrading R R p` in every degree `p : ℤ`. -/
theorem map_cohomologyAlgEquiv_cohomologyGrading (p : ℤ) :
    ((isDGAlgebra R).cohomologyGrading p).map (cohomologyAlgEquiv R).toLinearMap =
      trivialGrading R R p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [cohomologyGrading_zero_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr (cohomologyAlgEquiv R).surjective]
    exact (eq_top_iff.mpr fun _ _ ↦ (mem_trivialGrading_iff R R).mpr (Or.inl rfl)).symm
  · rw [cohomologyGrading_eq_bot_of_ne_zero R hp, Submodule.map_bot]
    exact (Submodule.eq_bot_iff _).mpr (fun _ hx ↦
      ((mem_trivialGrading_iff R R).mp hx).resolve_left hp) |>.symm

end Poincare

/-! ### Positive-characteristic sharpness and nontriviality witnesses -/

section Sharpness

/-- In any commutative ring `R` of characteristic `p`, `(X ^ p)' = 0`. -/
theorem derivative_X_pow_eq_zero_of_charP (R : Type u) [CommRing R] (p : ℕ) [CharP R p] :
    ((Polynomial.X : R[X]) ^ p).derivative = 0 := by
  rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero R p, map_zero, zero_mul]

/-- In any nontrivial commutative ring `R` and any `p ≠ 0`, `X ^ p` is not a constant polynomial. -/
theorem X_pow_ne_C_of_ne_zero (R : Type u) [CommRing R] [Nontrivial R] {p : ℕ} (hp : p ≠ 0)
    (r : R) : (Polynomial.X : R[X]) ^ p ≠ Polynomial.C r := by
  intro h
  have hc := congrArg (fun f : R[X] ↦ f.coeff p) h
  simp [Polynomial.coeff_C, hp] at hc

/-- Over a nontrivial commutative ring `R` of positive characteristic `p ≠ 0`, `X ^ (p - 1) dt` is
not in the image of the de Rham differential `diff R`. -/
theorem dtMul_X_pow_pred_not_mem_range_diff_of_charP (R : Type u) [CommRing R] [Nontrivial R]
    (p : ℕ) [CharP R p] (hp : p ≠ 0) :
    dtMul ((Polynomial.X : R[X]) ^ (p - 1)) ∉ LinearMap.range (diff R) := by
  rw [mem_range_diff_iff]
  rintro ⟨_, f, hf⟩
  have hc := congrArg (fun g : R[X] ↦ g.coeff (p - 1)) hf
  rw [Polynomial.coeff_derivative, ← Nat.cast_add_one,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), CharP.cast_eq_zero R p, mul_zero, snd_dtMul,
    Polynomial.coeff_X_pow_self] at hc
  exact zero_ne_one hc

/-- Over any nontrivial commutative ring `R` of positive characteristic `p ≠ 0`, `incl R` fails to
be a quasi-isomorphism: `(incl R).cohomologyMap` is not surjective because `[X ^ (p - 1) dt]` is a
nonzero cohomology class outside the image of `incl R`. -/
theorem not_surjective_incl_cohomologyMap_of_charP (R : Type u) [CommRing R] [Nontrivial R]
    (p : ℕ) [CharP R p] (hp : p ≠ 0) : ¬ Function.Surjective (incl R).cohomologyMap := by
  intro hsurj
  let z : (isDGAlgebra R).cycles :=
    ⟨dtMul ((Polynomial.X : R[X]) ^ (p - 1)), (isDGAlgebra R).mem_cycles.mpr (diff_dtMul R _)⟩
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk (isDGAlgebra R).boundaries.asIdeal z)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [DGAlgHom.cohomologyMap_mk, mk_eq_mk_iff_sub_mem_range (isDGAlgebra R),
    mem_range_diff_iff] at hc
  obtain ⟨f, hf⟩ := hc.2
  have hsnd : f.derivative = -(Polynomial.X : R[X]) ^ (p - 1) := by
    simpa [z, incl_apply, DGAlgHom.cyclesMap_apply_coe] using hf
  exact dtMul_X_pow_pred_not_mem_range_diff_of_charP R p hp <|
    (mem_range_diff_iff R _).mpr ⟨rfl, -f, by rw [map_neg, hsnd, neg_neg, snd_dtMul]⟩

/-- Concrete characteristic-`2` counterexample: over `ZMod 2`, `(X ^ 2)' = 0`. -/
theorem derivative_X_sq_zmod_two : ((Polynomial.X : (ZMod 2)[X]) ^ 2).derivative = 0 :=
  derivative_X_pow_eq_zero_of_charP (ZMod 2) 2

/-- Over `ZMod 2`, `ofPoly (X ^ 2)` is a cycle (`∈ ker (diff (ZMod 2))`). -/
theorem ofPoly_X_sq_mem_ker_diff_zmod_two :
    ofPoly ((Polynomial.X : (ZMod 2)[X]) ^ 2) ∈ LinearMap.ker (diff (ZMod 2)) :=
  (mem_ker_diff_iff (ZMod 2) _).mpr derivative_X_sq_zmod_two

/-- Over `ZMod 2`, the cycle `ofPoly (X ^ 2)` does not have a constant degree-`0` part. -/
theorem ofPoly_X_sq_not_exists_C_zmod_two :
    ¬ ∃ r : ZMod 2, (ofPoly ((Polynomial.X : (ZMod 2)[X]) ^ 2)).fst = Polynomial.C r := by
  rintro ⟨r, hr⟩; exact X_pow_ne_C_of_ne_zero (ZMod 2) (by decide) r hr

/-- Over `ZMod 2`, `evalZero` and `evalOne` disagree on the cycle `ofPoly (X ^ 2)` (`0 ≠ 1`). -/
theorem evalZero_ne_evalOne_ofPoly_X_sq_zmod_two :
    evalZero (ZMod 2) (ofPoly ((Polynomial.X : (ZMod 2)[X]) ^ 2)) ≠
      evalOne (ZMod 2) (ofPoly ((Polynomial.X : (ZMod 2)[X]) ^ 2)) := by simp

/-- Over `ZMod 2`, `evalZero` and `evalOne` induce distinct maps on cohomology, witnessing the
sharpness of the `[Algebra ℚ R]` hypothesis. -/
theorem cohomologyMap_evalZero_ne_evalOne_zmod_two :
    (evalZero (ZMod 2)).cohomologyMap ≠ (evalOne (ZMod 2)).cohomologyMap := by
  intro h
  let z : (isDGAlgebra (ZMod 2)).cycles :=
    ⟨ofPoly ((Polynomial.X : (ZMod 2)[X]) ^ 2),
      (isDGAlgebra (ZMod 2)).mem_cycles.mpr ofPoly_X_sq_mem_ker_diff_zmod_two⟩
  have hc := DFunLike.congr_fun h (Ideal.Quotient.mk (isDGAlgebra (ZMod 2)).boundaries.asIdeal z)
  rw [DGAlgHom.cohomologyMap_mk, DGAlgHom.cohomologyMap_mk,
    mk_eq_mk_iff_sub_mem_range (isDGAlgebra_trivialGrading (ZMod 2))] at hc
  have hdiff : evalZero (ZMod 2) z.1 - evalOne (ZMod 2) z.1 = 0 := by
    simpa only [DGAlgHom.cyclesMap_apply_coe, LinearMap.range_zero, Submodule.mem_bot] using hc
  exact evalZero_ne_evalOne_ofPoly_X_sq_zmod_two (sub_eq_zero.mp hdiff)

/-- Over `ZMod 2`, the `1`-form `X dt` is not exact (`∉ range (diff (ZMod 2))`). -/
theorem dtMul_X_not_mem_range_diff_zmod_two :
    dtMul (Polynomial.X : (ZMod 2)[X]) ∉ LinearMap.range (diff (ZMod 2)) := by
  simpa only [Nat.reduceSub, pow_one] using
    dtMul_X_pow_pred_not_mem_range_diff_of_charP (ZMod 2) 2 (by decide)

/-- Over `ZMod 2`, the degree-`1` cohomology piece of `Ω(𝔸¹_{ZMod 2})` is nontrivial. -/
theorem cohomologyGrading_one_ne_bot_zmod_two : (isDGAlgebra (ZMod 2)).cohomologyGrading 1 ≠ ⊥ := by
  intro hbot
  let z : (isDGAlgebra (ZMod 2)).cycles :=
    ⟨dtMul (Polynomial.X : (ZMod 2)[X]), (isDGAlgebra (ZMod 2)).mem_cycles.mpr (diff_dtMul _ _)⟩
  have hzero : Ideal.Quotient.mk (isDGAlgebra (ZMod 2)).boundaries.asIdeal z = 0 :=
    (Submodule.eq_bot_iff _).mp hbot _ <|
      (isDGAlgebra (ZMod 2)).mem_cohomologyGrading.mpr
        ⟨z, dtMul_mem_grading_one Polynomial.X, rfl⟩
  rw [(isDGAlgebra (ZMod 2)).quotientMk_eq_zero_iff, (isDGAlgebra (ZMod 2)).mem_boundaries] at hzero
  exact dtMul_X_not_mem_range_diff_zmod_two hzero

/-- Over `ZMod 2`, `(incl (ZMod 2)).cohomologyMap` is not surjective. -/
theorem not_surjective_incl_cohomologyMap_zmod_two :
    ¬ Function.Surjective (incl (ZMod 2)).cohomologyMap :=
  not_surjective_incl_cohomologyMap_of_charP (ZMod 2) 2 (by decide)

/-- Over every nontrivial commutative semiring `R`, the de Rham differential `diff R` is nonzero
(witnessed by `d t = dt ≠ 0`). -/
theorem diff_ne_zero (R : Type u) [CommSemiring R] [Nontrivial R] : diff R ≠ 0 := by
  intro h
  have ht := LinearMap.congr_fun h (t : PolynomialDeRham R)
  rw [diff_t, LinearMap.zero_apply] at ht
  exact one_ne_zero (α := R[X]) (congrArg TrivSqZeroExt.snd ht)

/-- Concrete positive witness over `ℚ`: `Ω(𝔸¹_ℚ)` is a nontrivial commutative differential graded
algebra with nonzero differential whose constant inclusion `incl ℚ` is a quasi-isomorphism. -/
theorem rational_poincare_witness :
    Nontrivial (PolynomialDeRham ℚ) ∧ IsCommDGAlgebra (grading ℚ) (diff ℚ) ∧
      diff ℚ ≠ 0 ∧ Function.Bijective (incl ℚ).cohomologyMap :=
  ⟨inferInstance, isCommDGAlgebra ℚ, diff_ne_zero ℚ, cohomologyMap_incl_bijective ℚ⟩

end Sharpness

end PolynomialDeRham

end TauCeti
