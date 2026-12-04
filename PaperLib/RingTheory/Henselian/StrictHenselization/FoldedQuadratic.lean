module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Henselization.Algebra
public import TauCeti.RingTheory.LocalRing.Unibranch
public import TauCeti.RingTheory.StrictHenselization.Algebra

import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Henselization.Normal.Unibranch
import PaperLib.RingTheory.Henselization.Normal.Witness
import PaperLib.RingTheory.Henselian.StrictHenselization.Unibranch
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.IndEtale

/-!
# Folded Quadratic Local Domain: Unibranch Yet Not Geometrically Unibranch

Over the degree-`2` separable quadratic extension `L = AdjoinRoot (X ^ 2 + 1 : ℚ[X]) ≃ ℚ(i)` of `ℚ`,
pinching the origin of `𝔸¹_L` down to `ℚ` defines the subring
`foldedQuadraticSubring = {f ∈ L[X] | f(0) ∈ im(ℚ → L)}` and its maximal ideal
`foldedQuadraticMaximalIdeal = {f | f(0) = 0}` with quotient `ℚ`. Localizing at
`foldedQuadraticMaximalIdeal` gives a `1`-dimensional local integral domain `R` whose integral
closure in `Frac(R) ≃ Frac(L[X])` is the discrete valuation ring `L[X]_(X)` with residue field `L`.
Consequently, `R` is unibranch and its ordinary local henselization is an integral domain, yet
because `L / ℚ` is nontrivial and separable, `R` is not geometrically unibranch and its strict
henselization is not an integral domain.

## Main definitions

- `PaperLib.StrictHenselization.foldedQuadraticSubring`: the subring
  `{f ∈ ℚ(i)[X] | f(0) ∈ im(ℚ → ℚ(i))}`.
- `PaperLib.StrictHenselization.foldedQuadraticEvalHom`: the surjective rational
  origin-evaluation homomorphism `foldedQuadraticSubring →+* ℚ`.
- `PaperLib.StrictHenselization.foldedQuadraticMaximalIdeal`: the maximal ideal
  `{f ∈ foldedQuadraticSubring | f(0) = 0}`.

## Main results

All declarations below live in `namespace PaperLib.StrictHenselization`:

- `PaperLib.StrictHenselization.foldedQuadraticSubring_def`,
  `PaperLib.StrictHenselization.mem_foldedQuadraticSubring_iff`: membership API for
  `foldedQuadraticSubring`.
- `PaperLib.StrictHenselization.foldedQuadraticEvalHom_def`,
  `PaperLib.StrictHenselization.algebraMap_foldedQuadraticEvalHom`,
  `PaperLib.StrictHenselization.foldedQuadraticEvalHom_X`,
  `PaperLib.StrictHenselization.foldedQuadraticEvalHom_surjective`: evaluation and surjectivity API
  for `foldedQuadraticEvalHom`.
- `PaperLib.StrictHenselization.foldedQuadraticMaximalIdeal_def`,
  `PaperLib.StrictHenselization.mem_foldedQuadraticMaximalIdeal_iff`,
  `PaperLib.StrictHenselization.foldedQuadraticMaximalIdeal_isMaximal`: maximality and membership
  API for `foldedQuadraticMaximalIdeal`.
- `PaperLib.StrictHenselization.not_isField_localization_foldedQuadraticMaximalIdeal`,
  `PaperLib.StrictHenselization.isUnibranch_localization_foldedQuadraticMaximalIdeal`,
  `PaperLib.StrictHenselization.isDomain_henselization_localization_foldedQuadraticMaximalIdeal`,
  `not_isGeometricallyUnibranch_localization_foldedQuadraticMaximalIdeal`,
  `not_isDomain_strictHenselization_localization_foldedQuadraticMaximalIdeal`,
  `exists_isLocalRing_isDomain_isUnibranch_and_not_isDomain_strictHenselization`:
  separation of unibranchness and ordinary henselization domainness from geometric unibranchness
  and strict henselization domainness.

## References

- Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970
  (DOI: 10.1007/bfb0069571).
- Siegfried Bosch, Werner Lütkebohmert, Michel Raynaud, *Néron Models*, Springer, 1990
  (DOI: 10.1007/978-3-642-51438-8).
- Alexander Grothendieck, Jean Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*, Grundlehren der mathematischen Wissenschaften 166, Springer, 1971
  (ISBN: 978-3-540-05113-8).
- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987 (DOI: 10.1017/cbo9781139171762).
-/

public section

open IsLocalRing
open scoped Polynomial nonZeroDivisors

namespace PaperLib.StrictHenselization

/-! ### Folded quadratic local domain: unibranch yet not geometrically unibranch -/

section Witnesses

private abbrev QuadField : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])

private noncomputable instance instFactIrreducibleQuad :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X])) :=
  ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩

private theorem quad_root_sq :
    (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])) ^ 2 = -1 := by
  have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : ℚ[X])
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

private noncomputable def quadConj : QuadField →ₐ[ℚ] QuadField :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 + 1 : ℚ[X]) (Algebra.ofId ℚ QuadField)
    (-AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])) <| by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
        neg_sq, quad_root_sq, neg_add_cancel]

private theorem exists_eq_add_mul_root (z : QuadField) :
    ∃ a b : ℚ, z = algebraMap ℚ QuadField a +
      algebraMap ℚ QuadField b * AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  let r := p %ₘ (Polynomial.X ^ 2 + 1 : ℚ[X])
  have hmonic : (Polynomial.X ^ 2 + 1 : ℚ[X]).Monic := Polynomial.monic_X_pow_add_C 1 two_ne_zero
  have hdeg : (Polynomial.X ^ 2 + 1 : ℚ[X]).degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, show (1 : ℚ[X]) = Polynomial.C 1 from rfl,
      Polynomial.natDegree_X_pow_add_C]
    rfl
  have hrdeg : r.degree < 2 := hdeg ▸ Polynomial.degree_modByMonic_lt p hmonic
  have hmk : AdjoinRoot.mk (Polynomial.X ^ 2 + 1 : ℚ[X]) p =
      AdjoinRoot.mk (Polynomial.X ^ 2 + 1 : ℚ[X]) r := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div p (Polynomial.X ^ 2 + 1 : ℚ[X])]
    simp [r]
  have hreq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _),
        Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_ite, mul_one, mul_zero, zero_add]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Polynomial.coeff_eq_zero_of_degree_lt]
      exact lt_of_lt_of_le hrdeg (by exact_mod_cast Nat.le_add_left 2 n)
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hmk, hreq]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

private theorem mul_quadConj_mem_range (z : QuadField) :
    ∃ q : ℚ, z * quadConj z = algebraMap ℚ QuadField q := by
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_root z
  let i : QuadField := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])
  have hi : quadConj i = -i := AdjoinRoot.liftAlgHom_root (Polynomial.X ^ 2 + 1 : ℚ[X]) _ _ _
  have hconj : quadConj (algebraMap ℚ QuadField a + algebraMap ℚ QuadField b * i) =
      algebraMap ℚ QuadField a - algebraMap ℚ QuadField b * i := by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hi]; ring
  refine ⟨a ^ 2 + b ^ 2, ?_⟩
  rw [hconj, map_add, map_pow, map_pow]
  calc (algebraMap ℚ QuadField a + algebraMap ℚ QuadField b * i) *
        (algebraMap ℚ QuadField a - algebraMap ℚ QuadField b * i)
    _ = algebraMap ℚ QuadField a ^ 2 - algebraMap ℚ QuadField b ^ 2 * i ^ 2 := by ring
    _ = algebraMap ℚ QuadField a ^ 2 + algebraMap ℚ QuadField b ^ 2 := by
        rw [show i ^ 2 = -1 from quad_root_sq]; ring

/-- The folded quadratic subring
`{f ∈ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X] | f(0) ∈ im(ℚ → L)}`, coordinate ring of
`𝔸¹_{ℚ(i)}` with the origin pinched down to `ℚ`. -/
noncomputable def foldedQuadraticSubring :
    Subring (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X] where
  carrier := {f : (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X] |
    ∃ q : ℚ, algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) q = f.eval 0}
  mul_mem' {a b} := fun ⟨qa, hqa⟩ ⟨qb, hqb⟩ ↦ ⟨qa * qb, by
    rw [map_mul, hqa, hqb]; exact (Polynomial.eval_mul (p := a) (q := b) (x := 0)).symm⟩
  one_mem' := ⟨1, by rw [map_one]; exact Polynomial.eval_one.symm⟩
  add_mem' {a b} := fun ⟨qa, hqa⟩ ⟨qb, hqb⟩ ↦ ⟨qa + qb, by
    rw [map_add, hqa, hqb]; exact (Polynomial.eval_add (p := a) (q := b) (x := 0)).symm⟩
  zero_mem' := ⟨0, by rw [map_zero]; exact Polynomial.eval_zero.symm⟩
  neg_mem' {a} := fun ⟨qa, hqa⟩ ↦
    ⟨-qa, by rw [map_neg, hqa]; exact (Polynomial.eval_neg (p := a) (x := 0)).symm⟩

/-- Explicit set-builder characterization of the carrier of `foldedQuadraticSubring`. -/
theorem foldedQuadraticSubring_def :
    (foldedQuadraticSubring : Set (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X]) =
      {f : (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X] |
        f.eval 0 ∈ Set.range (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])))} := by
  ext f; rfl

/-- A polynomial `f ∈ ℚ(i)[X]` belongs to `foldedQuadraticSubring` iff `f.eval 0` lies in the
range of `algebraMap ℚ ℚ(i)`. -/
@[simp, grind =]
theorem mem_foldedQuadraticSubring_iff (f : (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))[X]) :
    f ∈ foldedQuadraticSubring ↔
      f.eval 0 ∈ Set.range (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X]))) := by
  rfl

private theorem exists_eval_zero_eq (f : foldedQuadraticSubring) :
    ∃ q : ℚ, algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) q = f.1.eval 0 :=
  (mem_foldedQuadraticSubring_iff f.1).mp f.2

/-- Rational evaluation at `0` on `foldedQuadraticSubring`, mapping each `f` to the unique `q : ℚ`
whose image in `AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])` equals `f.eval 0`. -/
noncomputable def foldedQuadraticEvalHom : foldedQuadraticSubring →+* ℚ where
  toFun f := (exists_eval_zero_eq f).choose
  map_one' := RingHom.injective (algebraMap ℚ QuadField) <| by
    change algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _ = _
    rw [(exists_eval_zero_eq 1).choose_spec, map_one]; exact Polynomial.eval_one
  map_mul' f g := RingHom.injective (algebraMap ℚ QuadField) <| by
    change algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _ =
      algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _
    rw [(exists_eval_zero_eq (f * g)).choose_spec, map_mul,
      (exists_eval_zero_eq f).choose_spec, (exists_eval_zero_eq g).choose_spec]
    exact Polynomial.eval_mul
  map_zero' := RingHom.injective (algebraMap ℚ QuadField) <| by
    change algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _ = _
    rw [(exists_eval_zero_eq 0).choose_spec, map_zero]; exact Polynomial.eval_zero
  map_add' f g := RingHom.injective (algebraMap ℚ QuadField) <| by
    change algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _ =
      algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) _
    rw [(exists_eval_zero_eq (f + g)).choose_spec, map_add,
      (exists_eval_zero_eq f).choose_spec, (exists_eval_zero_eq g).choose_spec]
    exact Polynomial.eval_add

/-- Explicit pointwise characterization of `foldedQuadraticEvalHom` via `Classical.choose`. -/
theorem foldedQuadraticEvalHom_def (f : foldedQuadraticSubring) :
    foldedQuadraticEvalHom f =
      Classical.choose ((mem_foldedQuadraticSubring_iff f.1).mp f.2) := by
  rfl

/-- Mapping `foldedQuadraticEvalHom f` into `AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])` gives
`f.1.eval 0`. -/
@[grind =]
theorem algebraMap_foldedQuadraticEvalHom (f : foldedQuadraticSubring) :
    algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) (foldedQuadraticEvalHom f) =
      f.1.eval 0 := by
  exact (exists_eval_zero_eq f).choose_spec

/-- Evaluating `foldedQuadraticEvalHom` on `Polynomial.X` gives `0`. -/
@[simp, grind =]
theorem foldedQuadraticEvalHom_X (hX : Polynomial.X ∈ foldedQuadraticSubring) :
    foldedQuadraticEvalHom ⟨Polynomial.X, hX⟩ = 0 :=
  RingHom.injective (algebraMap ℚ QuadField)
    ((algebraMap_foldedQuadraticEvalHom ⟨Polynomial.X, hX⟩).trans
      (Polynomial.eval_X.trans (map_zero _).symm))

/-- `foldedQuadraticEvalHom` is surjective onto `ℚ` since constant rational polynomials lie in
`foldedQuadraticSubring`. -/
theorem foldedQuadraticEvalHom_surjective : Function.Surjective foldedQuadraticEvalHom := fun q ↦
  let cq : foldedQuadraticSubring :=
    ⟨Polynomial.C (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])) q), ⟨q, by simp⟩⟩
  ⟨cq, RingHom.injective (algebraMap ℚ QuadField) <|
    (algebraMap_foldedQuadraticEvalHom cq).trans Polynomial.eval_C⟩

/-- The maximal ideal `{f ∈ foldedQuadraticSubring | f(0) = 0}` at the folded origin. -/
noncomputable def foldedQuadraticMaximalIdeal : Ideal foldedQuadraticSubring :=
  RingHom.ker foldedQuadraticEvalHom

/-- Explicit definition of `foldedQuadraticMaximalIdeal` as `RingHom.ker foldedQuadraticEvalHom`. -/
theorem foldedQuadraticMaximalIdeal_def :
    foldedQuadraticMaximalIdeal = RingHom.ker foldedQuadraticEvalHom := by
  rfl

/-- An element `f : foldedQuadraticSubring` belongs to `foldedQuadraticMaximalIdeal` iff
`f.1.eval 0 = 0`. -/
@[simp, grind =]
theorem mem_foldedQuadraticMaximalIdeal_iff (f : foldedQuadraticSubring) :
    f ∈ foldedQuadraticMaximalIdeal ↔ f.1.eval 0 = 0 := by
  rw [foldedQuadraticMaximalIdeal_def, RingHom.mem_ker,
    ← (RingHom.injective (algebraMap ℚ QuadField)).eq_iff]
  exact ⟨fun h ↦ (algebraMap_foldedQuadraticEvalHom f).symm.trans (h.trans (map_zero _)),
    fun h ↦ (algebraMap_foldedQuadraticEvalHom f).trans (h.trans (map_zero _).symm)⟩

/-- `foldedQuadraticMaximalIdeal` is a maximal ideal of `foldedQuadraticSubring` since
`foldedQuadraticEvalHom` is surjective onto `ℚ`. -/
instance foldedQuadraticMaximalIdeal_isMaximal : foldedQuadraticMaximalIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective foldedQuadraticEvalHom foldedQuadraticEvalHom_surjective

/-- The local integral domain `Localization.AtPrime foldedQuadraticMaximalIdeal` is not a field,
since `Polynomial.X` defines a nonzero element of its maximal ideal. -/
theorem not_isField_localization_foldedQuadraticMaximalIdeal :
    ¬ IsField (Localization.AtPrime foldedQuadraticMaximalIdeal) := by
  intro hf
  let xB : foldedQuadraticSubring := ⟨Polynomial.X, ⟨0, by simp⟩⟩
  have hx_mem : xB ∈ foldedQuadraticMaximalIdeal := by simp [xB]
  have hx_ne : xB ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (congrArg Subtype.val h0)
  let R := Localization.AtPrime foldedQuadraticMaximalIdeal
  have hm_bot : maximalIdeal R = ⊥ := isField_iff_maximalIdeal_eq.mp hf
  have hxR_mem : algebraMap foldedQuadraticSubring R xB ∈ maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx_mem
  rw [hm_bot, Ideal.mem_bot] at hxR_mem
  exact hx_ne (IsLocalization.injective R foldedQuadraticMaximalIdeal.primeCompl_le_nonZeroDivisors
    (hxR_mem.trans (map_zero _).symm))

private noncomputable def integralClosureReductionRingEquivOfOverring {A B : Type*}
    [CommRing A] [IsLocalRing A] [IsDomain A]
    [CommRing B] [IsLocalRing B] [IsDomain B] [IsIntegrallyClosed B]
    (ι : A →+* B) (hι : Function.Injective ι)
    (hint : ∀ b : B, ∃ P : A[X], P.Monic ∧ P.eval₂ ι b = 0)
    (hfrac : ∀ b : B, ∃ a s : A, s ≠ 0 ∧ b * ι s = ι a) :
    {e : B ≃+* integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A)) //
      ∀ a : A, e (ι a) = algebraMap A _ a} := by
  let := ι.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  let K := FractionRing B
  have hK_inj : Function.Injective (algebraMap A K) := (IsFractionRing.injective B K).comp hι
  have : IsFractionRing A K := by
    refine ⟨fun s ↦ ((map_ne_zero_iff _ hK_inj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp s.2)).isUnit, fun z ↦ ?_,
      fun {x y} hxy ↦ ⟨1, by simpa using hK_inj hxy⟩⟩
    obtain ⟨⟨b₁, ⟨b₂, hb₂⟩⟩, hbz⟩ := IsLocalization.surj B⁰ z
    obtain ⟨a₁, s₁, hs₁, hb₁⟩ := hfrac b₁
    obtain ⟨a₂, s₂, hs₂, hb₂_eq⟩ := hfrac b₂
    have ha₂_ne : a₂ ≠ 0 := fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hb₂ <|
      mul_right_cancel₀ ((map_ne_zero_iff ι hι).mpr hs₂) (by rw [zero_mul, hb₂_eq, h0, map_zero])
    refine ⟨⟨a₁ * s₂, ⟨a₂ * s₁, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero ha₂_ne hs₁)⟩⟩, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K]
    change z * algebraMap B K (ι (a₂ * s₁)) = algebraMap B K (ι (a₁ * s₂))
    rw [map_mul ι, map_mul ι, ← hb₂_eq, ← hb₁]
    simp only [map_mul]
    calc z * (algebraMap B K b₂ * algebraMap B K (ι s₂) * algebraMap B K (ι s₁))
        = (z * algebraMap B K b₂) * algebraMap B K (ι s₁) * algebraMap B K (ι s₂) := by ring
      _ = _ := by rw [hbz]
  have : IsIntegralClosure B A K := IsIntegralClosure.of_isIntegrallyClosedIn
  let eBK : B ≃ₐ[A] integralClosure A K := IsIntegralClosure.equiv A B K (integralClosure A K)
  have hN : nilradical A = ⊥ := nilradical_eq_zero A
  set Ared := A ⧸ nilradical A
  set L := FractionRing Ared
  let eRed : A ≃+* Ared := (RingEquiv.quotientBot A).symm.trans (Ideal.quotEquivOfEq hN.symm)
  have : IsFractionRing A L := by
    convert (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := L) eRed.symm).mp
      inferInstance
    exact Algebra.algebra_ext _ _ fun a ↦ IsScalarTower.algebraMap_apply A Ared L a
  have heq : (integralClosure Ared L).restrictScalars A = integralClosure A L :=
    Subalgebra.ext fun x ↦ ⟨fun hx ↦ isIntegral_trans x hx, fun hx ↦ hx.tower_top⟩
  let eBL_alg : B ≃ₐ[A] (integralClosure Ared L).restrictScalars A :=
    (eBK.trans ((FractionRing.algEquiv A K).symm.trans
      (FractionRing.algEquiv A L)).mapIntegralClosure).trans (Subalgebra.equivOfEq _ _ heq.symm)
  exact ⟨eBL_alg.toRingEquiv, eBL_alg.commutes⟩

private abbrev FoldedLocalRing : Type :=
  Localization.AtPrime foldedQuadraticMaximalIdeal

private noncomputable abbrev FoldedNormPrime : Ideal QuadField[X] :=
  Ideal.span {Polynomial.X}

private instance isPrime_foldedNormPrime : FoldedNormPrime.IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

private abbrev FoldedNormRing : Type :=
  Localization.AtPrime FoldedNormPrime

private theorem folded_primeCompl_unit (s : foldedQuadraticMaximalIdeal.primeCompl) :
    IsUnit (algebraMap QuadField[X] FoldedNormRing s.1.1) := by
  have hs_not : s.1 ∉ foldedQuadraticMaximalIdeal := s.2
  rw [mem_foldedQuadraticMaximalIdeal_iff] at hs_not
  have hnotpX : s.1.1 ∈ FoldedNormPrime.primeCompl := fun hmem ↦ hs_not <| by
    change s.1.1 ∈ Ideal.span {Polynomial.X} at hmem
    rwa [Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero] at hmem
  exact IsLocalization.map_units FoldedNormRing ⟨s.1.1, hnotpX⟩

private noncomputable def foldedToNorm : FoldedLocalRing →+* FoldedNormRing :=
  IsLocalization.lift (M := foldedQuadraticMaximalIdeal.primeCompl)
    (g := (algebraMap QuadField[X] FoldedNormRing).comp foldedQuadraticSubring.subtype)
    folded_primeCompl_unit

private theorem foldedToNorm_algebraMap (w : foldedQuadraticSubring) :
    foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing w) =
      algebraMap QuadField[X] FoldedNormRing w.1 :=
  IsLocalization.lift_eq folded_primeCompl_unit w

private theorem foldedToNorm_injective : Function.Injective foldedToNorm := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective foldedQuadraticMaximalIdeal.primeCompl r
  have hf0 : foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing f) = 0 := by
    rw [← IsLocalization.mk'_spec' FoldedLocalRing f s, map_mul, hr, mul_zero]
  have hf_eq : f = 0 := Subtype.ext <|
    IsLocalization.injective FoldedNormRing FoldedNormPrime.primeCompl_le_nonZeroDivisors
      (((foldedToNorm_algebraMap f).symm.trans hf0).trans (map_zero _).symm)
  dsimp only
  rw [hf_eq, IsLocalization.mk'_zero]

private theorem foldedToNorm_frac (s : FoldedNormRing) :
    ∃ a b : FoldedLocalRing, b ≠ 0 ∧ s * foldedToNorm b = foldedToNorm a := by
  obtain ⟨⟨g, u⟩, rfl⟩ := IsLocalization.mk'_surjective FoldedNormPrime.primeCompl s
  have hmulX_mem (h : QuadField[X]) : Polynomial.X * h ∈ foldedQuadraticSubring :=
    ⟨0, by rw [map_zero]; simp⟩
  let aB : foldedQuadraticSubring := ⟨Polynomial.X * g, hmulX_mem g⟩
  let bB : foldedQuadraticSubring := ⟨Polynomial.X * u.1, hmulX_mem u.1⟩
  have hbB_ne : bB ≠ 0 := fun h0 ↦ mul_ne_zero Polynomial.X_ne_zero
    (nonZeroDivisors.ne_zero (FoldedNormPrime.primeCompl_le_nonZeroDivisors u.2))
    (congrArg Subtype.val h0)
  have hinjBR : Function.Injective (algebraMap foldedQuadraticSubring FoldedLocalRing) :=
    IsLocalization.injective FoldedLocalRing
      foldedQuadraticMaximalIdeal.primeCompl_le_nonZeroDivisors
  refine ⟨algebraMap foldedQuadraticSubring FoldedLocalRing aB,
    algebraMap foldedQuadraticSubring FoldedLocalRing bB,
    fun h0 ↦ hbB_ne (hinjBR (h0.trans (map_zero _).symm)), ?_⟩
  rw [foldedToNorm_algebraMap aB, foldedToNorm_algebraMap bB]
  change IsLocalization.mk' FoldedNormRing g u *
      algebraMap QuadField[X] FoldedNormRing (Polynomial.X * u.1) =
    algebraMap QuadField[X] FoldedNormRing (Polynomial.X * g)
  rw [map_mul, map_mul, ← mul_assoc, mul_comm (IsLocalization.mk' FoldedNormRing g u),
    mul_assoc, IsLocalization.mk'_spec, mul_comm]

private theorem foldedToNorm_integral (s : FoldedNormRing) :
    ∃ P : FoldedLocalRing[X], P.Monic ∧ P.eval₂ foldedToNorm s = 0 := by
  let _ : Algebra FoldedLocalRing FoldedNormRing := foldedToNorm.toAlgebra
  let iQ : QuadField := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])
  let xB : foldedQuadraticSubring := ⟨Polynomial.X, ⟨0, by simp⟩⟩
  have hpoly_int (p : QuadField[X]) :
      IsIntegral FoldedLocalRing (algebraMap QuadField[X] FoldedNormRing p) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
    | monomial n z =>
      obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_root z
      have hX_int :
          IsIntegral FoldedLocalRing (algebraMap QuadField[X] FoldedNormRing Polynomial.X) := by
        rw [← foldedToNorm_algebraMap xB]; exact isIntegral_algebraMap
      have hq_int (q : ℚ) : IsIntegral FoldedLocalRing
          (algebraMap QuadField[X] FoldedNormRing (Polynomial.C (algebraMap ℚ QuadField q))) := by
        let qB : foldedQuadraticSubring := ⟨Polynomial.C (algebraMap ℚ QuadField q), ⟨q, by simp⟩⟩
        rw [← foldedToNorm_algebraMap qB]; exact isIntegral_algebraMap
      have hi_int :
          IsIntegral FoldedLocalRing (algebraMap QuadField[X] FoldedNormRing (Polynomial.C iQ)) :=
        ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by
          rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one, ← map_pow, ← Polynomial.C_pow,
            show iQ ^ 2 = -1 from quad_root_sq, Polynomial.C_neg, Polynomial.C_1,
            map_neg, map_one, neg_add_cancel]⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_add, Polynomial.C_mul,
        map_mul, map_add, map_mul, map_pow]
      exact ((hq_int a).add ((hq_int b).mul hi_int)).mul (hX_int.pow n)
  obtain ⟨⟨g, u⟩, rfl⟩ := IsLocalization.mk'_surjective FoldedNormPrime.primeCompl s
  dsimp only
  have hu0 : u.1.eval 0 ≠ 0 := fun h0 ↦
    u.2 (Ideal.mem_span_singleton.mpr
      (Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero u.1 ▸ h0)))
  let uConj : QuadField[X] := u.1.map quadConj.toRingHom
  have huu_eval : (u.1 * uConj).eval 0 = u.1.eval 0 * quadConj (u.1.eval 0) := by
    rw [Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero uConj,
      ← Polynomial.coeff_zero_eq_eval_zero u.1, Polynomial.coeff_map]
    rfl
  obtain ⟨q, hq⟩ := mul_quadConj_mem_range (u.1.eval 0)
  let wB : foldedQuadraticSubring := ⟨u.1 * uConj, ⟨q, hq.symm.trans huu_eval.symm⟩⟩
  have hwB_not_max : wB ∈ foldedQuadraticMaximalIdeal.primeCompl := by
    change wB ∉ foldedQuadraticMaximalIdeal
    rw [mem_foldedQuadraticMaximalIdeal_iff]
    change (u.1 * uConj).eval 0 ≠ 0
    rw [huu_eval]
    exact mul_ne_zero hu0 ((map_ne_zero_iff quadConj quadConj.injective).mpr hu0)
  let wR_inv : FoldedLocalRing := IsLocalization.mk' FoldedLocalRing 1 ⟨wB, hwB_not_max⟩
  have hwS_eq : IsLocalization.mk' FoldedNormRing g u =
      algebraMap QuadField[X] FoldedNormRing (g * uConj) * foldedToNorm wR_inv := by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hmk : wR_inv * algebraMap foldedQuadraticSubring FoldedLocalRing wB = 1 := by
      simpa only [map_one] using IsLocalization.mk'_spec FoldedLocalRing 1 ⟨wB, hwB_not_max⟩
    have h1 : foldedToNorm (wR_inv * algebraMap foldedQuadraticSubring FoldedLocalRing wB) = 1 := by
      rw [hmk, map_one]
    have h2 : foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing wB) =
        algebraMap QuadField[X] FoldedNormRing u.1 *
          algebraMap QuadField[X] FoldedNormRing uConj :=
      (foldedToNorm_algebraMap wB).trans
        (map_mul (algebraMap QuadField[X] FoldedNormRing) u.1 uConj)
    have h3 : algebraMap QuadField[X] FoldedNormRing (g * uConj) * foldedToNorm wR_inv *
          algebraMap QuadField[X] FoldedNormRing u.1 =
        algebraMap QuadField[X] FoldedNormRing g *
          (foldedToNorm wR_inv * (algebraMap QuadField[X] FoldedNormRing u.1 *
            algebraMap QuadField[X] FoldedNormRing uConj)) := by
      rw [map_mul]; ring
    rw [h3, ← h2, ← map_mul, h1, mul_one]
  rw [hwS_eq]
  exact (hpoly_int (g * uConj)).mul isIntegral_algebraMap

private noncomputable def foldedIntegralClosureEquiv :
    have : IsDomain (FoldedLocalRing ⧸ nilradical FoldedLocalRing) :=
      ((RingEquiv.quotientBot FoldedLocalRing).symm.trans
        (Ideal.quotEquivOfEq (nilradical_eq_zero FoldedLocalRing).symm)).symm.toMulEquiv.isDomain _
    {e : FoldedNormRing ≃+* integralClosure (FoldedLocalRing ⧸ nilradical FoldedLocalRing)
        (FractionRing (FoldedLocalRing ⧸ nilradical FoldedLocalRing)) //
      ∀ a : FoldedLocalRing, e (foldedToNorm a) = algebraMap FoldedLocalRing _ a} := by
  have : IsDomain (FoldedLocalRing ⧸ nilradical FoldedLocalRing) :=
    ((RingEquiv.quotientBot FoldedLocalRing).symm.trans
      (Ideal.quotEquivOfEq (nilradical_eq_zero FoldedLocalRing).symm)).symm.toMulEquiv.isDomain _
  have : IsIntegrallyClosed FoldedNormRing :=
    TauCeti.Algebra.IndEtale.isIntegrallyClosed (R := QuadField[X])
  exact integralClosureReductionRingEquivOfOverring foldedToNorm foldedToNorm_injective
    foldedToNorm_integral foldedToNorm_frac

private theorem folded_isUnibranch : IsUnibranch FoldedLocalRing := by
  have : IsDomain (FoldedLocalRing ⧸ nilradical FoldedLocalRing) :=
    ((RingEquiv.quotientBot FoldedLocalRing).symm.trans
      (Ideal.quotEquivOfEq (nilradical_eq_zero FoldedLocalRing).symm)).symm.toMulEquiv.isDomain _
  obtain ⟨eBL, _⟩ := foldedIntegralClosureEquiv
  exact ⟨inferInstance, .of_surjective' eBL.toRingHom eBL.surjective⟩

private theorem foldedNormPrimeCompl_eval_unit (u : FoldedNormPrime.primeCompl) :
    IsUnit ((Polynomial.evalRingHom (0 : QuadField)) u.1) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ u.2 <| by
    change u.1 ∈ Ideal.span {Polynomial.X}
    rwa [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

private noncomputable def foldedNormEvalHom : FoldedNormRing →+* QuadField :=
  IsLocalization.lift foldedNormPrimeCompl_eval_unit

private theorem foldedNormEvalHom_surjective : Function.Surjective foldedNormEvalHom := fun z ↦
  ⟨algebraMap QuadField[X] FoldedNormRing (Polynomial.C z), by
    change IsLocalization.lift foldedNormPrimeCompl_eval_unit _ = _
    rw [IsLocalization.lift_eq foldedNormPrimeCompl_eval_unit (Polynomial.C z),
      Polynomial.coe_evalRingHom, Polynomial.eval_C]⟩

private theorem ker_foldedNormEvalHom :
    RingHom.ker foldedNormEvalHom = maximalIdeal FoldedNormRing :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective foldedNormEvalHom
    foldedNormEvalHom_surjective)

private theorem exists_foldedNormEvalHom_foldedToNorm (r : FoldedLocalRing) :
    ∃ q : ℚ, foldedNormEvalHom (foldedToNorm r) = algebraMap ℚ QuadField q := by
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective foldedQuadraticMaximalIdeal.primeCompl r
  have hspec : foldedToNorm (IsLocalization.mk' FoldedLocalRing f u) *
        foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing u.1) =
      foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing f) := by
    rw [← map_mul, IsLocalization.mk'_spec]
  have hev_B (w : foldedQuadraticSubring) :
      foldedNormEvalHom (foldedToNorm (algebraMap foldedQuadraticSubring FoldedLocalRing w)) =
        algebraMap ℚ QuadField (foldedQuadraticEvalHom w) := by
    rw [foldedToNorm_algebraMap w]
    change IsLocalization.lift foldedNormPrimeCompl_eval_unit _ = _
    rw [IsLocalization.lift_eq foldedNormPrimeCompl_eval_unit w.1, Polynomial.coe_evalRingHom]
    exact (algebraMap_foldedQuadraticEvalHom w).symm
  have hu_ne : foldedQuadraticEvalHom u.1 ≠ 0 := fun h0 ↦ u.2 h0
  refine ⟨foldedQuadraticEvalHom f / foldedQuadraticEvalHom u.1, ?_⟩
  have hu_ne_Q : algebraMap ℚ QuadField (foldedQuadraticEvalHom u.1) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ QuadField).injective).mpr hu_ne
  rw [map_div₀, eq_div_iff hu_ne_Q, ← hev_B u.1, ← hev_B f, ← map_mul, hspec]

private theorem charZero_residueField_foldedLocalRing :
    CharZero (ResidueField FoldedLocalRing) :=
  charZero_of_inj_zero fun n hn ↦ by
    have hnR : (n : FoldedLocalRing) ∈ maximalIdeal FoldedLocalRing :=
      Ideal.Quotient.eq_zero_iff_mem.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · exfalso
      let nB : foldedQuadraticSubring :=
        ⟨Polynomial.C (algebraMap ℚ QuadField n), ⟨n, by simp⟩⟩
      have hnB_not : nB ∈ foldedQuadraticMaximalIdeal.primeCompl := by
        change nB ∉ foldedQuadraticMaximalIdeal
        rw [mem_foldedQuadraticMaximalIdeal_iff]
        change (Polynomial.C (algebraMap ℚ QuadField n)).eval 0 ≠ 0
        rw [Polynomial.eval_C]
        exact (map_ne_zero_iff _ (algebraMap ℚ QuadField).injective).mpr
          (Nat.cast_ne_zero.mpr hpos.ne')
      have hu : IsUnit (algebraMap foldedQuadraticSubring FoldedLocalRing nB) :=
        IsLocalization.map_units FoldedLocalRing ⟨nB, hnB_not⟩
      have heq : algebraMap foldedQuadraticSubring FoldedLocalRing nB = (n : FoldedLocalRing) := by
        have h1 : nB = (n : foldedQuadraticSubring) :=
          Subtype.ext (by change Polynomial.C (algebraMap ℚ QuadField n) = (n : QuadField[X]); simp)
        rw [h1, map_natCast]
      rw [heq] at hu
      exact notMem_maximalIdeal.mpr hu hnR

private theorem exists_foldedToNorm_sub_root_mem_of_geom {A : Type} [CommRing A] [IsLocalRing A]
    [IsGeometricallyUnibranch A] [CharZero (ResidueField A)]
    {S : Type} [CommRing S] [IsLocalRing S]
    (ι : A →+* S)
    (eBL : S ≃+* integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A)))
    (heBL : ∀ a : A, eBL (ι a) = algebraMap A _ a)
    (sRoot : S) :
    ∃ r : A, ι r - sRoot ∈ maximalIdeal S := by
  let Lmod := integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A))
  let yL : ResidueField Lmod := residue Lmod (eBL sRoot)
  obtain ⟨_, rbar, hrbar⟩ := IsPurelyInseparable.pow_mem (ResidueField A) 1 yL
  rw [one_pow, pow_one] at hrbar
  obtain ⟨r, rfl⟩ := residue_surjective rbar
  have hr_eq : residue Lmod (algebraMap A Lmod r) = residue Lmod (eBL sRoot) := by
    simpa [ResidueField.algebraMap_eq] using hrbar
  rw [← heBL r] at hr_eq
  have hmem_L : eBL (ι r) - eBL sRoot ∈ maximalIdeal Lmod := Ideal.Quotient.eq.mp hr_eq
  rw [← map_sub] at hmem_L
  refine ⟨r, ?_⟩
  rw [mem_maximalIdeal, mem_nonunits_iff] at hmem_L ⊢
  exact fun hu ↦ hmem_L (hu.map eBL.toRingHom)

private theorem folded_not_geometricallyUnibranch : ¬ IsGeometricallyUnibranch FoldedLocalRing := by
  intro hGeom
  have : IsUnibranch FoldedLocalRing := hGeom.toIsUnibranch
  have : CharZero (ResidueField FoldedLocalRing) := charZero_residueField_foldedLocalRing
  obtain ⟨eBL, heBL⟩ := foldedIntegralClosureEquiv
  let iQ : QuadField := AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X])
  let sRoot : FoldedNormRing := algebraMap QuadField[X] FoldedNormRing (Polynomial.C iQ)
  obtain ⟨r, hmem_S⟩ :=
    exists_foldedToNorm_sub_root_mem_of_geom foldedToNorm eBL heBL sRoot
  rw [← ker_foldedNormEvalHom, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem_S
  have hev_root : foldedNormEvalHom sRoot = iQ := by
    change IsLocalization.lift foldedNormPrimeCompl_eval_unit _ = _
    rw [IsLocalization.lift_eq foldedNormPrimeCompl_eval_unit,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
  rw [hev_root] at hmem_S
  obtain ⟨q, hq⟩ := exists_foldedNormEvalHom_foldedToNorm r
  have hsq : algebraMap ℚ QuadField (q ^ 2) = algebraMap ℚ QuadField (-1) := by
    rw [map_pow, ← hmem_S.symm.trans hq, show iQ ^ 2 = -1 from quad_root_sq, map_neg, map_one]
  have hq2 : q ^ 2 = -1 := (algebraMap ℚ QuadField).injective hsq
  have hnn : 0 ≤ q ^ 2 := sq_nonneg q
  linarith

/-- The local integral domain `Localization.AtPrime foldedQuadraticMaximalIdeal` is unibranch: its
normalization in its fraction field is isomorphic to
`Localization.AtPrime (Ideal.span {Polynomial.X})`. -/
theorem isUnibranch_localization_foldedQuadraticMaximalIdeal :
    IsUnibranch (Localization.AtPrime foldedQuadraticMaximalIdeal) :=
  folded_isUnibranch

/-- The ordinary local henselization of `Localization.AtPrime foldedQuadraticMaximalIdeal` is an
integral domain. -/
theorem isDomain_henselization_localization_foldedQuadraticMaximalIdeal :
    IsDomain (TauCeti.Henselization.algebra
      (maximalIdeal (Localization.AtPrime foldedQuadraticMaximalIdeal))) :=
  (TauCeti.Henselization.isUnibranch_iff_isDomain_of_isReduced
    (Localization.AtPrime foldedQuadraticMaximalIdeal)).mp
    isUnibranch_localization_foldedQuadraticMaximalIdeal

/-- The local integral domain `Localization.AtPrime foldedQuadraticMaximalIdeal` is not
geometrically unibranch: the residue field extension of its normalization is `ℚ(i) / ℚ`, which is
nontrivial and separable. -/
theorem not_isGeometricallyUnibranch_localization_foldedQuadraticMaximalIdeal :
    ¬ IsGeometricallyUnibranch (Localization.AtPrime foldedQuadraticMaximalIdeal) :=
  folded_not_geometricallyUnibranch

/-- The strict henselization of `Localization.AtPrime foldedQuadraticMaximalIdeal` with respect to
`SeparableClosure` of its residue field is not an integral domain. -/
theorem not_isDomain_strictHenselization_localization_foldedQuadraticMaximalIdeal :
    ¬ IsDomain (TauCeti.StrictHenselization.algebra
      (Localization.AtPrime foldedQuadraticMaximalIdeal)
      (SeparableClosure (ResidueField (Localization.AtPrime foldedQuadraticMaximalIdeal)))) := by
  rw [← isGeometricallyUnibranch_iff_isDomain_of_isReduced
    (Localization.AtPrime foldedQuadraticMaximalIdeal)
    (SeparableClosure (ResidueField (Localization.AtPrime foldedQuadraticMaximalIdeal)))]
  exact not_isGeometricallyUnibranch_localization_foldedQuadraticMaximalIdeal

/-- Existential separation witness: there exists a local integral domain `R` that is not a field,
is unibranch (so its ordinary local henselization is an integral domain), yet is not geometrically
unibranch and its strict henselization is not an integral domain. -/
theorem exists_isLocalRing_isDomain_isUnibranch_and_not_isDomain_strictHenselization :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      IsDomain R ∧ ¬ IsField R ∧ IsUnibranch R ∧
        IsDomain (TauCeti.Henselization.algebra (maximalIdeal R)) ∧
        ¬ IsGeometricallyUnibranch R ∧
        ¬ IsDomain (TauCeti.StrictHenselization.algebra R (SeparableClosure (ResidueField R))) :=
  ⟨Localization.AtPrime foldedQuadraticMaximalIdeal, inferInstance, inferInstance, inferInstance,
    not_isField_localization_foldedQuadraticMaximalIdeal,
    isUnibranch_localization_foldedQuadraticMaximalIdeal,
    isDomain_henselization_localization_foldedQuadraticMaximalIdeal,
    not_isGeometricallyUnibranch_localization_foldedQuadraticMaximalIdeal,
    not_isDomain_strictHenselization_localization_foldedQuadraticMaximalIdeal⟩

end Witnesses

end PaperLib.StrictHenselization
