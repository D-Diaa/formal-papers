/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.StepanovBound
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified

/-!
# Weil–Roquette Trace Formula and Reverse-Zeta Annihilation for Curve Frobenius

This module establishes the core polynomial/endomorphism Weil-purity predicates and proves via
Roquette's Rosati positivity that the geometric `q`-power Frobenius correspondence on a function
field `F / k'` over a finite field is annihilated by the reverse zeta polynomial under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Weight-`w` purity predicates**: defines `IsPurePolyOfWeight`, `IsIntegralPurePolyOfWeight`,
  and `IsEndPureOfWeight`, together with `IsEndPureOfWeight.of_injective_intertwiner`.
* **Geometric relative `q`-Frobenius correspondence**: defines `geomRelFrobAlgHomQ` and
  `frobCorrQ : CorrZero hF hex`, proves `finrank_geomRelFrobQ_one` and the fixed-place intersection
  count `graphInter_id_frobQ_pow`.
* **Reverse-zeta annihilation**: proves `isIntegralPure_zetaPoly_rev` and
  `aeval_frobCorrQ_zetaPoly_rev` by evaluating Rosati traces against reciprocal zeta roots.

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §21.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §19.
-/

public section
noncomputable section

open Polynomial TauCeti TauCeti.AlgebraicGeometry PaperLib
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
open scoped BigOperators TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

section PurityPredicates

/-- Monic `P ∈ ℚ[X]` is **pure of weight `w` relative to `q`** if `0 < q` and every complex
root `z` satisfies `‖z‖ = q ^ (w / 2)`. -/
@[expose] def IsPurePolyOfWeight (q : ℕ) (w : ℤ) (P : Polynomial ℚ) : Prop :=
  0 < q ∧ P.Monic ∧ ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- Monic `P ∈ ℤ[X]` is **pure of weight `w` relative to `q`** if `0 < q` and every complex
root `z` satisfies `‖z‖ = q ^ (w / 2)`. -/
@[expose] def IsIntegralPurePolyOfWeight (q : ℕ) (w : ℤ) (P : Polynomial ℤ) : Prop :=
  0 < q ∧ P.Monic ∧ ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- Endomorphism `F ∈ End_K(V)` (`CharZero K`) is **pure of weight `w` relative to `q`** if it is
annihilated by a monic polynomial `P ∈ ℚ[X]` pure of weight `w`. -/
@[expose] def IsEndPureOfWeight (q : ℕ) (w : ℤ) {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F : Module.End K V) : Prop :=
  ∃ P : Polynomial ℚ, IsPurePolyOfWeight q w P ∧ Polynomial.aeval F (P.map (algebraMap ℚ K)) = 0

/-- The constant polynomial `1` is pure of every weight relative to any `q > 0`. -/
@[simp] theorem isPurePolyOfWeight_one {q : ℕ} (hq : 0 < q) (w : ℤ) :
    IsPurePolyOfWeight q w 1 :=
  ⟨hq, Polynomial.monic_one, fun _ h ↦ by simp at h⟩

/-- Casting an integral weight-`w` pure polynomial to `ℚ[X]` preserves weight-`w` purity. -/
theorem IsIntegralPurePolyOfWeight.map_rat {q : ℕ} {w : ℤ} {P : Polynomial ℤ}
    (hP : IsIntegralPurePolyOfWeight q w P) : IsPurePolyOfWeight q w (P.map (Int.castRingHom ℚ)) :=
  ⟨hP.1, hP.2.1.map _, fun z hz ↦ hP.2.2 z <| by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ from RingHom.ext_int _ _,
      ← Polynomial.aeval_def] at hz⟩

/-- Every complex root `z` of a weight-`w` pure polynomial satisfies `‖z‖ ^ 2 = (q : ℝ) ^ w`. -/
theorem IsPurePolyOfWeight.norm_sq_eq {q : ℕ} {w : ℤ} {P : Polynomial ℚ}
    (hP : IsPurePolyOfWeight q w P) {z : ℂ} (hz : Polynomial.aeval z P = 0) :
    ‖z‖ ^ 2 = (q : ℝ) ^ w := by
  rw [hP.2.2 z hz, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q),
    show ((w : ℝ) / 2) * (2 : ℕ) = (w : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- Weight-`w` purity descends along any injective intertwining `K`-linear map. -/
theorem IsEndPureOfWeight.of_injective_intertwiner {q : ℕ} {w : ℤ} {K V W : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {F : Module.End K V} {G : Module.End K W} (hG : IsEndPureOfWeight q w G)
    (ι : V →ₗ[K] W) (hι : Function.Injective ι) (hcomm : ∀ v, ι (F v) = G (ι v)) :
    IsEndPureOfWeight q w F := by
  obtain ⟨P, hP, hGP⟩ := hG; refine ⟨P, hP, LinearMap.ext fun v ↦ hι ?_⟩
  have hpow : ∀ n : ℕ, ∀ x, ι ((F ^ n) x) = (G ^ n) (ι x) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', pow_succ']; exact (hcomm _).trans (congrArg G (ih x))
  have hpoly : ∀ Q : Polynomial K, ι (Polynomial.aeval F Q v) = Polynomial.aeval G Q (ι v) := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | monomial n a => simp [Polynomial.aeval_monomial, Module.algebraMap_end_apply, hpow n]
  rw [hpoly, hGP, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end PurityPredicates

section FrobeniusTraceFormula

private lemma mem_integers_placeRestrictAlgHom {Ω K₁ K₂ : Type u} [Field Ω] [Field K₁] [Field K₂]
    [Algebra Ω K₁] [Algebra Ω K₂] (h₁ : IsFunctionField Ω K₁) (h₂ : IsFunctionField Ω K₂)
    (f : K₁ →ₐ[Ω] K₂) (P : Place Ω K₂) (z : K₁) :
    z ∈ (placeRestrictAlgHom h₁ h₂ f P).integers ↔ f z ∈ P.integers := by
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω K₁ K₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField h₁ h₂ f
  exact Place.mem_integers_restrict_iff Ω K₁ P z

private lemma iterateFrobenius_apply_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (n : ℕ) (x : R) : iterateFrobenius R p n x = x ^ (p ^ n) :=
  let _ : ExpChar R p := ExpChar.prime Fact.out; iterateFrobenius_def p n x

private lemma finrank_fieldRange_iterateFrobenius {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (hE : IsFunctionField Ω E) (p : ℕ) [hp : Fact p.Prime] [CharP E p] [CharP Ω p] [IsAlgClosed Ω] :
    ∀ n : ℕ, FiniteDimensional (iterateFrobenius E p n).fieldRange E ∧
      Module.finrank (iterateFrobenius E p n).fieldRange E = p ^ n
  | 0 => by
    have htop : (iterateFrobenius E p 0).fieldRange = ⊤ := by
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z, by simp⟩⟩
    rw [htop]; exact ⟨Module.Finite.top_left E E,
      (Algebra.finrank_eq_of_equiv_equiv (Subfield.topEquiv (K := E)) (RingEquiv.refl E)
        (RingHom.ext fun _ ↦ rfl)).trans (Module.finrank_self E)⟩
  | n + 1 => by
    have _ : ExpChar E p := ExpChar.prime hp.out
    obtain ⟨_, hfr_n⟩ := finrank_fieldRange_iterateFrobenius hE p n
    have hfr_1 : Module.finrank (frobenius E p).fieldRange E = p :=
      hE.finrank_fieldRange_frobenius p
    let S₁ := (frobenius E p).fieldRange; let Sₙ := (iterateFrobenius E p n).fieldRange
    let Sₙ₁ := (iterateFrobenius E p (n + 1)).fieldRange
    have hle : Sₙ₁ ≤ Sₙ := fun _ ⟨x, hx⟩ ↦ ⟨x ^ p, by
      rw [← hx, iterateFrobenius_apply_pow, iterateFrobenius_apply_pow, ← pow_mul, ← pow_succ']⟩
    let _ : Algebra Sₙ₁ Sₙ := (Subring.inclusion hle).toAlgebra
    have _ : IsScalarTower Sₙ₁ Sₙ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let φn : E ≃+* Sₙ := RingEquiv.ofBijective (iterateFrobenius E p n).rangeRestrict
      ⟨fun _ _ h ↦ (iterateFrobenius E p n).injective (congrArg Subtype.val h),
        (iterateFrobenius E p n).rangeRestrict_surjective⟩
    let φ1 : S₁ ≃+* Sₙ₁ :=
      { toFun := fun z ↦ ⟨iterateFrobenius E p n z.1, by
          obtain ⟨x, hx⟩ := z.2; exact ⟨x, by
            rw [← hx, frobenius_def, iterateFrobenius_apply_pow, iterateFrobenius_apply_pow,
              ← pow_mul, ← pow_succ']⟩⟩,
        invFun := fun w ↦ ⟨φn.symm ⟨w.1, hle w.2⟩, by
          obtain ⟨x, hx⟩ := w.2; refine ⟨x, φn.injective (by
            rw [φn.apply_symm_apply]; apply Subtype.ext
            change iterateFrobenius E p n (frobenius E p x) = w.1
            rw [← hx, frobenius_def, iterateFrobenius_apply_pow, iterateFrobenius_apply_pow,
              ← pow_mul, ← pow_succ'])⟩⟩,
        left_inv := fun z ↦ Subtype.ext (φn.symm_apply_apply z.1),
        right_inv := fun w ↦
          Subtype.ext (congrArg (Subtype.val : Sₙ → E) (φn.apply_symm_apply ⟨w.1, hle w.2⟩)),
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul (iterateFrobenius E p n) _ _),
        map_add' := fun _ _ ↦ Subtype.ext (map_add (iterateFrobenius E p n) _ _) }
    have hcomp : RingHom.comp (algebraMap Sₙ₁ Sₙ) φ1.toRingHom =
        RingHom.comp φn.toRingHom (algebraMap S₁ E) := RingHom.ext fun _ ↦ Subtype.ext rfl
    have _ : FiniteDimensional S₁ E := FiniteDimensional.of_finrank_pos (hfr_1.symm ▸ hp.out.pos)
    have _ : FiniteDimensional Sₙ₁ Sₙ := Module.Finite.of_equiv_equiv φ1 φn hcomp
    have _ : FiniteDimensional Sₙ₁ E := Module.Finite.trans Sₙ E
    exact ⟨inferInstance, by
      rw [← Module.finrank_mul_finrank Sₙ₁ Sₙ E,
        (Algebra.finrank_eq_of_equiv_equiv φ1 φn hcomp).symm.trans hfr_1, hfr_n, pow_succ']⟩

private def qFrobAlgHom {k' F : Type*} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) : F →ₐ[k'] F := by
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap k' F).injective p
  exact { iterateFrobenius F p b with
    commutes' := fun c ↦ by
      have _ := Fintype.ofFinite k'
      rw [RingHom.toMonoidHom_eq_coe]; change iterateFrobenius F p b (algebraMap k' F c) = _
      rw [iterateFrobenius_apply_pow, ← map_pow, ← hb, Nat.card_eq_fintype_card,
        FiniteField.pow_card c] }

/-- The geometric relative `q`-power Frobenius endomorphism of `GeomFunctionField k' F hF hex`
over `AlgebraicClosure k'` (`a ⊗ c ↦ a ^ (p ^ b) ⊗ c`). -/
def geomRelFrobAlgHomQ {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    GeomFunctionField k' F hF hex →ₐ[AlgebraicClosure k'] GeomFunctionField k' F hF hex := by
  let j := RingEquiv.ofBijective (algebraMap (F ⊗[k'] AlgebraicClosure k')
    (GeomFunctionField k' F hF hex)) (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let φT := (Algebra.TensorProduct.map (qFrobAlgHom (k' := k') (F := F) p b hb)
    (AlgHom.id k' (AlgebraicClosure k'))).toRingHom
  refine { j.toRingHom.comp (φT.comp j.symm.toRingHom) with commutes' := fun c ↦ ?_ }
  let _ := Algebra.TensorProduct.rightAlgebra (R := k') (A := F) (B := AlgebraicClosure k')
  change j (φT (j.symm (j (1 ⊗ₜ[k'] c)))) = j (1 ⊗ₜ[k'] c)
  rw [j.symm_apply_apply]; change j (qFrobAlgHom p b hb 1 ⊗ₜ[k'] c) = _; rw [map_one]

/-- Evaluation of `geomRelFrobAlgHomQ` on pure tensors `a ⊗ₜ c`. -/
theorem geomRelFrobAlgHomQ_apply {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (a : F)
    (c : AlgebraicClosure k') :
    let j := RingEquiv.ofBijective (algebraMap (F ⊗[k'] AlgebraicClosure k')
      (GeomFunctionField k' F hF hex)) (algebraMap_tensor_geomFunctionField_bijective hF hex)
    geomRelFrobAlgHomQ hF hex p b hb (j (a ⊗ₜ[k'] c)) = j ((a ^ (p ^ b)) ⊗ₜ[k'] c) := by
  intro j; have _ : CharP F p := charP_of_injective_algebraMap (algebraMap k' F).injective p
  change j ((Algebra.TensorProduct.map (qFrobAlgHom p b hb) (AlgHom.id k' _))
    (j.symm (j (a ⊗ₜ[k'] c)))) = _
  rw [j.symm_apply_apply]; change j (iterateFrobenius F p b a ⊗ₜ[k'] c) = _
  rw [iterateFrobenius_apply_pow]

private lemma surjective_iterateFrobenius_algClosed (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (n : ℕ) : Function.Surjective (iterateFrobenius Ω p n) := by
  intro c; induction n generalizing c with
  | zero => exact ⟨c, by simp⟩
  | succ r ih =>
    obtain ⟨d, hd⟩ := surjective_frobenius Ω p c; obtain ⟨e, he⟩ := ih d
    exact ⟨e, by rw [iterateFrobenius_apply_pow, pow_succ, pow_mul,
      ← iterateFrobenius_apply_pow, he, ← frobenius_def, hd]⟩

private lemma finrank_geomRelFrobQ {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [hp : Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (m : ℕ) :
    let Fbar := GeomFunctionField k' F hF hex
    let φ := (geomRelFrobAlgHomQ hF hex p b hb) ^ m
    FiniteDimensional φ.fieldRange Fbar ∧
      IsPurelyInseparable φ.fieldRange Fbar ∧
      Module.finrank φ.fieldRange Fbar = (Nat.card k') ^ m := by
  let Ω := AlgebraicClosure k'; let Fbar := GeomFunctionField k' F hF hex
  let ψ := geomRelFrobAlgHomQ hF hex p b hb
  let j := RingEquiv.ofBijective (algebraMap (F ⊗[k'] Ω) Fbar)
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k' Ω).injective p
  have _ : ExpChar Ω p := ExpChar.prime hp.out
  have _ : CharP F p := charP_of_injective_algebraMap (algebraMap k' F).injective p
  have _ : CharP Fbar p := charP_of_injective_algebraMap (algebraMap k' Fbar).injective p
  have _ : ExpChar Fbar p := ExpChar.prime hp.out
  have hpow_j (n : ℕ) (a : F) (c : Ω) :
      (ψ ^ n) (j (a ⊗ₜ[k'] c)) = j ((a ^ (p ^ (b * n))) ⊗ₜ[k'] c) := by
    induction n with
    | zero => simp
    | succ r ih =>
      rw [show (ψ ^ (r + 1)) (j (a ⊗ₜ[k'] c)) = ψ ((ψ ^ r) (j (a ⊗ₜ[k'] c))) from by
        rw [pow_succ']; rfl, ih, geomRelFrobAlgHomQ_apply, ← pow_mul, ← pow_add, mul_add,
        mul_one, add_comm]
  have hiter_eq : (ψ ^ m).fieldRange.toSubfield = (iterateFrobenius Fbar p (b * m)).fieldRange := by
    ext w; constructor
    · rintro ⟨z, rfl⟩; obtain ⟨t, rfl⟩ := j.surjective z
      induction t using TensorProduct.inductionOn with
      | tmul a c =>
        obtain ⟨d, hd⟩ := surjective_iterateFrobenius_algClosed Ω p (b * m) c
        exact ⟨j (a ⊗ₜ[k'] d), by
          change iterateFrobenius Fbar p (b * m) (j (a ⊗ₜ[k'] d)) = (ψ ^ m) (j (a ⊗ₜ[k'] c))
          rw [iterateFrobenius_apply_pow, ← map_pow, Algebra.TensorProduct.tmul_pow,
            ← iterateFrobenius_apply_pow (R := Ω) p (b * m) d, hd, hpow_j]⟩
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact Subfield.add_mem _ h₁ h₂
    · rintro ⟨z, rfl⟩; obtain ⟨t, rfl⟩ := j.surjective z
      induction t using TensorProduct.inductionOn with
      | tmul a c =>
        exact ⟨j (a ⊗ₜ[k'] (c ^ (p ^ (b * m)))), by
          change (ψ ^ m) (j (a ⊗ₜ[k'] (c ^ (p ^ (b * m))))) = iterateFrobenius Fbar p (b * m) _
          rw [hpow_j, iterateFrobenius_apply_pow, ← map_pow, Algebra.TensorProduct.tmul_pow]⟩
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact (ψ ^ m).fieldRange.add_mem h₁ h₂
  obtain ⟨_, hfr⟩ := finrank_fieldRange_iterateFrobenius (isFunctionField_geomFunctionField hF hex)
    p (b * m)
  have hfin : Module.finrank (ψ ^ m).fieldRange Fbar = Nat.card k' ^ m := by
    change Module.finrank (ψ ^ m).fieldRange.toSubfield Fbar = _; rw [hiter_eq, hfr, hb, ← pow_mul]
  refine ⟨FiniteDimensional.of_finrank_pos (by rw [hfin]; exact pow_pos Nat.card_pos m), ?_, hfin⟩
  rw [isPurelyInseparable_iff_pow_mem (ψ ^ m).fieldRange p]; intro z
  refine ⟨b * m, ⟨z ^ (p ^ (b * m)), ?_⟩, rfl⟩
  change z ^ (p ^ (b * m)) ∈ (ψ ^ m).fieldRange.toSubfield
  rw [hiter_eq]; exact ⟨z, iterateFrobenius_apply_pow p (b * m) z⟩

/-- The geometric relative `q`-Frobenius extension is finite, purely inseparable, of degree `q`. -/
theorem finrank_geomRelFrobQ_one {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    let Fbar := GeomFunctionField k' F hF hex
    let φ := geomRelFrobAlgHomQ hF hex p b hb
    FiniteDimensional φ.fieldRange Fbar ∧
      IsPurelyInseparable φ.fieldRange Fbar ∧ Module.finrank φ.fieldRange Fbar = Nat.card k' := by
  have h := finrank_geomRelFrobQ hF hex p b hb 1; rwa [pow_one, pow_one] at h

/-- Geometric `q`-power Frobenius correspondence in `CorrZero hF hex`. -/
def frobCorrQ {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) : CorrZero hF hex :=
  have _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
  have _ := finiteDimensional_id_fieldRange (AlgebraicClosure k') (GeomFunctionField k' F hF hex)
  mkSpanCorr hF hex (isFunctionField_geomFunctionField hF hex)
    (geomRelFrobAlgHomQ hF hex p b hb)
    (AlgHom.id (AlgebraicClosure k') (GeomFunctionField k' F hF hex))

/-- Action of `frobCorrQ` on `Cl⁰(Fbar)` coincides with `spanPicZeroEnd`. -/
@[simp] theorem corrZeroToEnd_frobCorrQ {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    have _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
    have _ := finiteDimensional_id_fieldRange (AlgebraicClosure k') (GeomFunctionField k' F hF hex)
    corrZeroToEnd hF hex (frobCorrQ hF hex p b hb) =
      spanPicZeroEnd (isFunctionField_geomFunctionField hF hex)
        (isFunctionField_geomFunctionField hF hex)
        (geomRelFrobAlgHomQ hF hex p b hb)
        (AlgHom.id (AlgebraicClosure k') (GeomFunctionField k' F hF hex)) := by rfl

private def verschiebungCorrQ {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) : CorrZero hF hex :=
  have _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
  have _ := finiteDimensional_id_fieldRange (AlgebraicClosure k') (GeomFunctionField k' F hF hex)
  mkSpanCorr hF hex (isFunctionField_geomFunctionField hF hex)
    (AlgHom.id (AlgebraicClosure k') (GeomFunctionField k' F hF hex))
    (geomRelFrobAlgHomQ hF hex p b hb)

private lemma star_frobCorrQ {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    star (frobCorrQ hF hex p b hb) = verschiebungCorrQ hF hex p b hb := by
  let _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k') (GeomFunctionField k' F hF hex)
  exact star_mkSpanCorr hF hex (isFunctionField_geomFunctionField hF hex)
    (geomRelFrobAlgHomQ hF hex p b hb)
    (AlgHom.id (AlgebraicClosure k') (GeomFunctionField k' F hF hex))

private lemma verschiebungCorrQ_mul_frobCorrQ {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    verschiebungCorrQ hF hex p b hb * frobCorrQ hF hex p b hb =
      (Nat.card k' : CorrZero hF hex) := by
  obtain ⟨hfd, _, hfin⟩ := finrank_geomRelFrobQ_one hF hex p b hb
  let _ := hfd
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure k') (GeomFunctionField k' F hF hex)
  apply corrZeroToEnd_injective hF hex; rw [map_mul, map_natCast]
  exact (spanPicZeroEnd_transpose_mul_self (isFunctionField_geomFunctionField hF hex)
    (geomRelFrobAlgHomQ hF hex p b hb)).trans (by rw [hfin])

private lemma graphCorr_mul {Ω E : Type u} [Field Ω] [IsAlgClosed Ω] [Field E] [Algebra Ω E]
    (hE : IsFunctionField Ω E) [IsDomain (E ⊗[Ω] E)] (f g : E →ₐ[Ω] E) :
    graphCorr hE hE f * graphCorr hE hE g = graphCorr hE hE (g.comp f) := by
  apply toPicZeroHom_injective hE hE; refine picZero_hom_ext fun A hA ↦ ?_
  have hact (u : E →ₐ[Ω] E) (D : Divisor Ω E) :
      divAction hE hE (WeilDivisor.ofPoint (graphPlace hE hE u).1) D =
        D.sum fun P n ↦ n • WeilDivisor.ofPoint (placeRestrictAlgHom hE hE u P) := by
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
    rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [map_zsmul, divAction_ofPoint, specDiv_ofPoint_graphPlace]; rfl
  have hdeg (u : E →ₐ[Ω] E) : Divisor.degree
      (divAction hE hE (WeilDivisor.ofPoint (graphPlace hE hE u).1) A) = 0 := by
    rw [hact u A, Finsupp.sum, map_sum]
    refine (Finset.sum_congr rfl fun P _ ↦ ?_).trans ((by rw [← map_sum,
      ← WeilDivisor.eq_sum_coeff_smul_ofPoint A] :
        (∑ P ∈ A.support, Divisor.degree (WeilDivisor.coeff A P • WeilDivisor.ofPoint P)) =
          Divisor.degree A).trans hA)
    rw [map_zsmul, map_zsmul, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      place_degree_eq_one hE, place_degree_eq_one hE]; rfl
  change ((toPicZeroHom hE hE) (compCorr hE hE hE (graphCorr hE hE f) (graphCorr hE hE g)) _).1 = _
  rw [toPicZeroHom_compCorr, AddMonoidHom.comp_apply, graphCorr_def, graphCorr_def, graphCorr_def,
    toPicZeroHom_mkDivCorr, toPicZeroHom_mkDivCorr, toPicZeroHom_mkDivCorr]
  rw [show (divToPicZeroHom hE hE) (WeilDivisor.ofPoint (graphPlace hE hE g).1)
      ⟨(Place.orderSystem hE).divisorClass A, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩ =
      ⟨(Place.orderSystem hE).divisorClass
        (divAction hE hE (WeilDivisor.ofPoint (graphPlace hE hE g).1) A), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg g]⟩ from
    Subtype.ext (coe_divToPicZeroHom_mk _ _ _ A hA),
    coe_divToPicZeroHom_mk _ _ _ _ (hdeg g), coe_divToPicZeroHom_mk _ _ _ A hA]
  congr 1; rw [hact g A, hact (g.comp f) A, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [map_zsmul, divAction_ofPoint, specDiv_ofPoint_graphPlace, placeRestrictAlgHom_comp]

private lemma graphCorr_pow {Ω E : Type u} [Field Ω] [IsAlgClosed Ω] [Field E] [Algebra Ω E]
    (hE : IsFunctionField Ω E) [IsDomain (E ⊗[Ω] E)] (f : E →ₐ[Ω] E) :
    ∀ m : ℕ, (graphCorr hE hE f) ^ m = graphCorr hE hE (f ^ m)
  | 0 => by
    rw [pow_zero]; apply toPicZeroHom_injective hE hE; refine picZero_hom_ext fun A hA ↦ ?_
    change ((toPicZeroHom hE hE) (idCorr hE) _).1 = _
    rw [toPicZeroHom_idCorr, AddMonoidHom.id_apply, graphCorr_def, toPicZeroHom_mkDivCorr,
      coe_divToPicZeroHom_mk _ _ _ A hA]; dsimp only; congr 1
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint A]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint A, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [map_zsmul, divAction_ofPoint, specDiv_ofPoint_graphPlace,
      show placeRestrictAlgHom hE hE (f ^ 0) P = P from Place.integers_injective <| by
        ext z; rw [pow_zero]; exact mem_integers_placeRestrictAlgHom hE hE (1 : E →ₐ[Ω] E) P z]
  | m + 1 => by
    rw [pow_succ, graphCorr_pow hE f m, graphCorr_mul]; congr 1; ext z
    rw [AlgHom.comp_apply, pow_succ']; rfl

private lemma reverse_multiset_prod_one_sub (M : Multiset ℂ) (hne : ∀ α ∈ M, α ≠ 0) :
    (M.map fun α ↦ 1 - C α * X).prod.reverse = (M.map fun α ↦ X - C α).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [Polynomial.reverse]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.reverse_mul_of_domain, ih (fun b hb ↦ hne b (Multiset.mem_cons_of_mem hb))]
    congr 1; have ha : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
    have hdeg : (1 - C a * X).natDegree = 1 := by
      rw [show (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 by simp; ring,
        Polynomial.natDegree_linear (neg_ne_zero.mpr ha)]
    ext n; simp only [Polynomial.coeff_reverse, hdeg, coeff_sub, coeff_one, coeff_C_mul,
      coeff_X, coeff_C]
    rcases n with _ | _ | n
    · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]; simp
    · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]; simp
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2)]; simp

private lemma zetaPoly_reverse_map_eq (P : Polynomial ℤ) :
    P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
  have hnd : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  ext n; simp only [Polynomial.coeff_map, Polynomial.coeff_reverse, hnd]

/-- The reverse zeta polynomial of a function field `F / k'` over a finite field is integrally pure
of weight `1` relative to `Nat.card k'`. -/
theorem isIntegralPure_zetaPoly_rev {k' F : Type*} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F) :
    IsIntegralPurePolyOfWeight (Nat.card k') 1 (TauCeti.zetaPolynomial k' F).reverse := by
  have h0 : (TauCeti.zetaPolynomial k' F).coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hF
  have hmon : (TauCeti.zetaPolynomial k' F).reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hnd : (TauCeti.zetaPolynomial k' F).reverse.natDegree =
        (TauCeti.zetaPolynomial k' F).natDegree := le_antisymm (Polynomial.reverse_natDegree_le _)
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, h0]
        exact one_ne_zero))
    rw [hnd, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, h0]
  refine ⟨Nat.card_pos, hmon, fun z hz ↦ ?_⟩
  obtain ⟨R, -, hRne, hRprod, -⟩ := TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
  have hze : ((TauCeti.zetaPolynomial k' F).reverse.map (Int.castRingHom ℂ)).eval z = 0 := by
    rwa [Polynomial.eval_map]
  rw [zetaPoly_reverse_map_eq, hRprod, reverse_multiset_prod_one_sub R hRne,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hze
  obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hze; obtain ⟨α, hαR, rfl⟩ := Multiset.mem_map.mp hp
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
  subst hp0; simpa [Real.sqrt_eq_rpow] using
    TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hαR (hRne z hαR)

private lemma aeval_eq_zero_of_trace_formula {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (f : CorrZero hF hex) (R : Multiset ℂ)
    (hff : star f * f = (Nat.card k' : CorrZero hF hex))
    (hnorm : ∀ α ∈ R, star α * α = (Nat.card k' : ℂ))
    (htr : ∀ m : ℕ, (corrZeroRosatiTrace hF hex (f ^ m) : ℂ) = (R.map (· ^ m)).sum)
    (P : Polynomial ℤ) (hPR : ∀ α ∈ R, Polynomial.aeval α P = 0) :
    Polynomial.aeval f P = 0 := by
  classical
  by_contra hne; have hpos := corrZeroRosatiTrace_pos hF hex (Polynomial.aeval f P) hne
  set q : ℕ := Nat.card k'
  have htr_star (ξ : CorrZero hF hex) :
      corrZeroRosatiTrace hF hex (star ξ) = corrZeroRosatiTrace hF hex ξ := by
    let e := divCorrEquivCorrZero hF hex
    have hse : e.symm (star ξ) = star (e.symm ξ) := by
      change e.symm (e (star (e.symm ξ))) = _; exact e.symm_apply_apply _
    change rosatiTrace _ (e.symm (star ξ)) = _
    rw [hse, rosatiTrace_star]; rfl
  have hsq_pow (k : ℕ) : (star f) ^ k * f ^ k = (q : CorrZero hF hex) ^ k := by
    induction k with
    | zero => simp
    | succ r ih =>
      calc star f ^ (r + 1) * f ^ (r + 1) = star f * ((star f ^ r * f ^ r) * f) := by
            rw [pow_succ', pow_succ]; simp only [mul_assoc]
        _ = (q : CorrZero hF hex) ^ r * (star f * f) := by
            rw [ih, ← Nat.cast_pow, ← mul_assoc, (Nat.cast_commute (q ^ r) (star f)).symm.eq,
              mul_assoc]
        _ = (q : CorrZero hF hex) ^ (r + 1) := by rw [hff, ← pow_succ]
  have hpair (i j : ℕ) : (corrZeroRosatiTrace hF hex ((star f) ^ i * f ^ j) : ℂ) =
      (R.map fun α ↦ star α ^ i * α ^ j).sum := by
    rcases le_or_gt i j with hij | hij
    · have hpow : (star f) ^ i * f ^ j = q ^ i • f ^ (j - i) := by
        conv_lhs => rw [show j = i + (j - i) by omega, pow_add, ← mul_assoc, hsq_pow i]
        rw [nsmul_eq_mul, Nat.cast_pow]
      rw [hpow, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, htr (j - i),
        ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ by
        rw [← hnorm α hα, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hij])
    · have hpow : (star f) ^ i * f ^ j = q ^ j • (star f) ^ (i - j) := by
        conv_lhs => rw [show i = (i - j) + j by omega, pow_add, mul_assoc, hsq_pow j]
        rw [← Nat.cast_pow, (Nat.cast_commute (q ^ j) _).symm.eq, nsmul_eq_mul]
      rw [hpow, map_nsmul, show corrZeroRosatiTrace hF hex ((star f) ^ (i - j)) =
          corrZeroRosatiTrace hF hex (f ^ (i - j)) by rw [← star_pow, htr_star],
        nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_pow,
        ← star_intCast (corrZeroRosatiTrace hF hex (f ^ (i - j))), htr (i - j),
        show star (Multiset.map (fun x : ℂ ↦ x ^ (i - j)) R).sum =
          (starRingEnd ℂ) (Multiset.map (fun x : ℂ ↦ x ^ (i - j)) R).sum from rfl,
        map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ by
        simp only [Function.comp_apply, map_pow]
        change (q : ℂ) ^ j * star α ^ (i - j) = star α ^ i * α ^ j
        rw [← hnorm α hα, mul_pow]; conv_rhs => rw [show i = j + (i - j) by omega, pow_add]
        ring)
  have hP_f : Polynomial.aeval f P = ∑ j ∈ P.support, P.coeff j • f ^ j := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
  have hst : star (Polynomial.aeval f P) = ∑ i ∈ P.support, P.coeff i • (star f) ^ i := by
    rw [hP_f, star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zsmul_eq_mul, star_mul, star_intCast, star_pow, (Int.cast_commute (P.coeff i) _).symm.eq,
        ← zsmul_eq_mul]
  have hsum_zero : (corrZeroRosatiTrace hF hex
      (star (Polynomial.aeval f P) * Polynomial.aeval f P) : ℂ) = 0 := by
    rw [hst, hP_f, Finset.sum_mul_sum, map_sum, Int.cast_sum]
    simp_rw [map_sum, Int.cast_sum, smul_mul_assoc, mul_smul_comm, map_zsmul, zsmul_eq_mul,
      Int.cast_mul, Int.cast_id, hpair]
    have hswap (M : Multiset ℂ) : (∑ i ∈ P.support, ∑ j ∈ P.support,
        (P.coeff i : ℂ) * ((P.coeff j : ℂ) * (M.map fun α ↦ star α ^ i * α ^ j).sum)) =
        (M.map fun α ↦ star (Polynomial.aeval α P) * Polynomial.aeval α P).sum := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib, ih]
        congr 1; rw [show Polynomial.aeval a P = ∑ j ∈ P.support, (P.coeff j : ℂ) * a ^ j by
            conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp,
          star_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [star_mul', star_intCast, star_pow]; ring
    rw [hswap R]; exact Multiset.sum_eq_zero fun x hx ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; rw [hPR α hα, mul_zero]
  have hzero : corrZeroRosatiTrace hF hex
      (star (Polynomial.aeval f P) * Polynomial.aeval f P) = 0 :=
    Int.cast_injective (α := ℂ) (by simpa using hsum_zero)
  omega

private lemma degree_transposeDiv_graphPlace {Ω E : Type u} [Field Ω] [IsAlgClosed Ω] [Field E]
    [Algebra Ω E] (hE : IsFunctionField Ω E) [IsDomain (E ⊗[Ω] E)] (f : E →ₐ[Ω] E) :
    Divisor.degree (transposeDiv hE hE (WeilDivisor.ofPoint (graphPlace hE hE f).1)) =
      (algFinrank f : ℤ) := by
  rw [transposeDiv_ofPoint_nonConst, Divisor.degree_ofPoint]
  have h1 := degree_specDiv hE hE (Classical.choice (Place.nonempty hE))
    (WeilDivisor.ofPoint (swapNonConstPlace hE hE (graphPlace hE hE f)).1)
  rw [Divisor.degree_ofPoint] at h1; rw [← h1]
  let Γ := graphPlace hE hE f; let u := swapNonConstPlace hE hE Γ
  let eΓ : PrimeCorrField Γ ≃ₐ[Ω] E :=
    { (graphResidueEquiv hE hE f).toRingEquiv with
      commutes' := fun c ↦ (graphResidueEquiv hE hE f).commutes (algebraMap Ω E c) }
  let esw : PrimeCorrField u ≃ₐ[Ω] E := (swapPrimeCorrField hE hE Γ).symm.trans eΓ
  have hR : PrimeCorrField.rightHom u = esw.symm.toAlgHom := AlgHom.ext fun x ↦ esw.injective <| by
    change esw (PrimeCorrField.rightHom u x) = esw (esw.symm x); rw [AlgEquiv.apply_symm_apply]
    have hsw : (swapPrimeCorrField hE hE Γ).symm (PrimeCorrField.rightHom u x) =
        PrimeCorrField.leftHom Γ x := (swapPrimeCorrField hE hE Γ).injective <| by
      rw [AlgEquiv.apply_symm_apply]; exact (swapPrimeCorrField_leftHom hE hE Γ x).symm
    change eΓ ((swapPrimeCorrField hE hE Γ).symm (PrimeCorrField.rightHom u x)) = x
    rw [hsw]; exact (graphResidueEquiv hE hE f).commutes x
  have hL : PrimeCorrField.leftHom u = esw.symm.toAlgHom.comp f :=
    AlgHom.ext fun x ↦ esw.injective <| by
      change esw (PrimeCorrField.leftHom u x) = esw (esw.symm (f x)); rw [AlgEquiv.apply_symm_apply]
      have hsw : (swapPrimeCorrField hE hE Γ).symm (PrimeCorrField.leftHom u x) =
          PrimeCorrField.rightHom Γ x := (swapPrimeCorrField hE hE Γ).injective <| by
        rw [AlgEquiv.apply_symm_apply]; exact (swapPrimeCorrField_rightHom hE hE Γ x).symm
      change eΓ ((swapPrimeCorrField hE hE Γ).symm (PrimeCorrField.leftHom u x)) = f x
      rw [hsw, AlgHom.congr_fun ((graphPlace_eq_iff hE hE f Γ).mp rfl) x, AlgHom.comp_apply]
      exact (graphResidueEquiv hE hE f).commutes (f x)
  have hfr1 : algFinrank esw.symm.toAlgHom = 1 := by
    let _ := esw.symm.toAlgHom.toRingHom.toAlgebra
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl E) esw.toRingEquiv
      (RingHom.ext fun x ↦ by change x = esw (esw.symm x); rw [esw.apply_symm_apply])).trans
        (Module.finrank_self E)
  rw [specDiv_ofPoint_nonConst, specDivPrime_def, spanDivisorHom_apply, hL, hR,
    algConormDiv_comp hE hE (PrimeCorrField.isFunctionField u hE hE) f esw.symm.toAlgHom,
    algNormDiv_algConormDiv hE (PrimeCorrField.isFunctionField u hE hE) esw.symm.toAlgHom,
    hfr1, Nat.cast_one, one_zsmul, degree_algConormDiv hE hE f,
    Divisor.degree_ofPoint, place_degree_eq_one hE]; push_cast; ring

private lemma fixedPlaces_frobQ_pow {k' F : Type u} [Field k'] [Finite k'] [Field F] [Algebra k' F]
    (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [hp : Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (m : ℕ) (hm : 0 < m) :
    let Ω := AlgebraicClosure k'; let Fbar := GeomFunctionField k' F hF hex
    let hFbar0 : IsFunctionField Ω Fbar := isFunctionField_geomFunctionField hF hex
    let ψ := geomRelFrobAlgHomQ hF hex p b hb
    let S := {Q : Place Ω Fbar | placeRestrictAlgHom hFbar0 hFbar0 (ψ ^ m) Q = Q}
    S.Finite ∧ S.ncard = placeDegreeDivSum k' F m ∧
      ∀ Q ∈ S, ∃ u : Fbar, Q.ord u = 1 ∧ Q.ord ((ψ ^ m) u - u) = 1 := by
  classical
  let Ω := AlgebraicClosure k'; let Fbar := GeomFunctionField k' F hF hex
  let hFbar0 : IsFunctionField Ω Fbar := isFunctionField_geomFunctionField hF hex
  let ψ := geomRelFrobAlgHomQ hF hex p b hb
  have _ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k' Ω).injective p
  have _ : ExpChar Ω p := ExpChar.prime hp.out
  have _ : CharP F p := charP_of_injective_algebraMap (algebraMap k' F).injective p
  have _ : CharP Fbar p := charP_of_injective_algebraMap (algebraMap k' Fbar).injective p
  have _ : ExpChar Fbar p := ExpChar.prime hp.out
  have _ : Fintype k' := Fintype.ofFinite k'
  have hq_gt : 1 < Nat.card k' := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  let j := RingEquiv.ofBijective (algebraMap (F ⊗[k'] Ω) Fbar)
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let qm : ℕ := p ^ (b * m); have hqm_eq : qm = Nat.card k' ^ m := by rw [hb, ← pow_mul]
  have hqm_gt : 1 < qm := by rw [hqm_eq]; exact one_lt_pow₀ hq_gt hm.ne'
  let σ : Ω ≃ₐ[k'] Ω := AlgEquiv.ofBijective
    { iterateFrobenius Ω p (b * m) with
      commutes' := fun c ↦ by
        change iterateFrobenius Ω p (b * m) (algebraMap k' Ω c) = algebraMap k' Ω c
        rw [iterateFrobenius_apply_pow, ← map_pow, show p ^ (b * m) = Nat.card k' ^ m from hqm_eq]
        have h1 : c ^ Nat.card k' = c := by
          rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card c
        have hpow : ∀ n : ℕ, c ^ (Nat.card k' ^ n) = c := fun n ↦ by
          induction n with | zero => simp | succ r ih => rw [pow_succ, pow_mul, ih, h1]
        rw [hpow m] }
    ⟨(iterateFrobenius Ω p (b * m)).injective, surjective_iterateFrobenius_algClosed Ω p (b * m)⟩
  have hσ_app (c : Ω) : σ c = c ^ qm := iterateFrobenius_apply_pow p (b * m) c
  let km : IntermediateField k' Ω :=
    { carrier := {c : Ω | σ c = c},
      mul_mem' := fun ha hb ↦ by change σ _ = _; rw [map_mul, ha, hb],
      one_mem' := map_one σ,
      add_mem' := fun ha hb ↦ by change σ _ = _; rw [map_add, ha, hb],
      zero_mem' := map_zero σ,
      inv_mem' := fun _ ha ↦ by change σ _ = _; rw [map_inv₀, ha],
      algebraMap_mem' := fun c ↦ σ.commutes c }
  have hkm_fix (c : Ω) : σ.toRingEquiv c = c ↔ c ∈ Set.range (algebraMap km Ω) :=
    ⟨fun h ↦ ⟨⟨c, h⟩, rfl⟩, by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx⟩
  have hb_pos : 0 < b := by by_contra h0; rw [show b = 0 by omega, pow_zero] at hb; omega
  have hkm_fc := finite_and_card_fixedBy_iterateFrobenius (K := Ω) (p := p) (n := b * m)
    (Nat.mul_pos hb_pos hm)
  have _ : Finite km := Set.finite_coe_iff.mpr hkm_fc.1; let _ : Fintype km := Fintype.ofFinite km
  have hkm_fcard : Fintype.card km = Nat.card k' ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact hkm_fc.2.trans hqm_eq
  have _ : FiniteDimensional k' km :=
    ⟨⟨Finset.univ, eq_top_iff.mpr fun x _ ↦ Submodule.subset_span (Finset.mem_univ x)⟩⟩
  have hsplit_km : Polynomial.IsSplittingField k' km (X ^ (Nat.card k' ^ m) - X) := by
    refine ⟨?_, eq_top_iff.mpr fun c _ ↦ Algebra.subset_adjoin ?_⟩
    · rw [show (X ^ (Nat.card k' ^ m) - X : k'[X]).map (algebraMap k' km) =
          X ^ Fintype.card km - X by simp [hkm_fcard],
        Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        Polynomial.natDegree_X_pow_sub_X (hkm_fcard.symm ▸ one_lt_pow₀ hq_gt hm.ne')]
      exact Finset.card_univ
    · rw [Polynomial.mem_rootSet_of_ne (fun h0 ↦ by
        have h1 := congrArg (fun g : k'[X] ↦ g.coeff 1) h0
        have hne : 1 ≠ Fintype.card k' ^ m := by
          rw [← Nat.card_eq_fintype_card]; have := one_lt_pow₀ hq_gt hm.ne'; omega
        simp [coeff_X, coeff_X_pow, hne] at h1),
        map_sub, map_pow, aeval_X, sub_eq_zero]
      exact Subtype.ext (by
        change c.1 ^ (Nat.card k' ^ m) = c.1; rw [← hqm_eq, ← hσ_app]; exact c.2)
  have _ : Normal k' km := Normal.of_isSplittingField (X ^ (Nat.card k' ^ m) - X)
  let τT := Algebra.TensorProduct.congr (AlgEquiv.refl (R := k') (A₁ := F)) σ
  let τ : Fbar ≃+* Fbar := j.symm.trans (τT.toRingEquiv.trans j)
  have hτ_const (c : Ω) : τ (algebraMap Ω Fbar c) = algebraMap Ω Fbar (σ c) := by
    let _ := Algebra.TensorProduct.rightAlgebra (R := k') (A := F) (B := Ω)
    change j (τT (j.symm (j ((1 : F) ⊗ₜ[k'] c)))) = j ((1 : F) ⊗ₜ[k'] (σ c))
    rw [j.symm_apply_apply]; rfl
  have hτ_base (a : F) : τ (algebraMap F Fbar a) = algebraMap F Fbar a := by
    change j (τT (j.symm (j (a ⊗ₜ[k'] (1 : Ω))))) = j (a ⊗ₜ[k'] (1 : Ω))
    rw [j.symm_apply_apply]; change j (a ⊗ₜ[k'] σ (1 : Ω)) = _; rw [map_one]
  have hψτ (z : Fbar) : (ψ ^ m) (τ z) = z ^ qm := by
    obtain ⟨t, rfl⟩ := j.surjective z
    induction t using TensorProduct.inductionOn with
    | tmul a c =>
      have h0 : ∀ n, (ψ ^ n) (j (a ⊗ₜ[k'] σ c)) = j ((a ^ (p ^ (b * n))) ⊗ₜ[k'] σ c) := fun n ↦ by
        induction n with
        | zero => simp
        | succ r ih =>
          rw [show (ψ ^ (r + 1)) _ = ψ ((ψ ^ r) _) from by rw [pow_succ']; rfl, ih,
            geomRelFrobAlgHomQ_apply, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
      change (ψ ^ m) (j (τT (j.symm (j (a ⊗ₜ[k'] c))))) = _
      rw [j.symm_apply_apply]; change (ψ ^ m) (j (a ⊗ₜ[k'] σ c)) = _
      rw [h0 m, hσ_app, ← Algebra.TensorProduct.tmul_pow, map_pow]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, add_pow_char_pow]
  let Fm : IntermediateField F Fbar := constantCompositum F km Fbar
  let _ : Algebra km Fm :=
    ((algebraMap km Fbar).codRestrict Fm (algebraMap_mem_constantCompositum F km Fbar)).toAlgebra
  have _ : IsScalarTower k' km Fm := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k' km Fbar c)
  have _ : IsScalarTower k' F Fm := IsScalarTower.of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k' F Fbar c)
  have _ : IsScalarTower km Fm Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower km Ω Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic km Ω := Algebra.IsAlgebraic.tower_top (K := k') (L := km) (A := Ω)
  have hcomp_F_km : constantCompositum F km Fm = ⊤ := by
    ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hsub : constantCompositum F km Fbar ≤
        { carrier := Subtype.val '' (constantCompositum F km Fm : Set Fm),
          mul_mem' := fun ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦
            ⟨a * b, mul_mem ha hb, by rw [← hae, ← hbe]; rfl⟩,
          one_mem' := ⟨1, one_mem _, rfl⟩,
          add_mem' := fun ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦
            ⟨a + b, add_mem ha hb, by rw [← hae, ← hbe]; rfl⟩,
          zero_mem' := ⟨0, zero_mem _, rfl⟩,
          inv_mem' := fun _ ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, inv_mem ha, by rw [← hae]; rfl⟩,
          algebraMap_mem' := fun x ↦
            ⟨algebraMap F Fm x, IntermediateField.algebraMap_mem _ x, rfl⟩ } := by
      rw [constantCompositum_def, IntermediateField.adjoin_le_iff]; rintro _ ⟨c, rfl⟩
      exact ⟨algebraMap km Fm c, by rw [constantCompositum_def]
                                    exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub z.2; rwa [← Subtype.ext hyz]
  have hcomp_Fm_Ω : constantCompositum Fm Ω Fbar = ⊤ := by
    suffices h : ∀ t : F ⊗[k'] Ω, j t ∈ constantCompositum Fm Ω Fbar by
      rw [eq_top_iff]; intro z _; obtain ⟨t, rfl⟩ := j.surjective z; exact h t
    intro t; induction t using TensorProduct.inductionOn with
    | tmul a c =>
      rw [show j (a ⊗ₜ[k'] c) = j (a ⊗ₜ[k'] (1 : Ω)) * j ((1 : F) ⊗ₜ[k'] c) by rw [← map_mul]; simp]
      exact mul_mem (IntermediateField.algebraMap_mem _ (algebraMap F Fm a))
        (by rw [constantCompositum_def]; exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  have hFm_ff : IsFunctionField km Fm := hF.of_constantCompositum_eq_top hcomp_F_km
  have _ : Algebra.IsAlgebraic Fm Fbar :=
    isAlgebraic_of_constantCompositum_eq_top (k := km) hcomp_Fm_Ω
  have _ : Algebra.IsIntegral Fm Fbar := Algebra.IsAlgebraic.isIntegral
  have hτ_fix_Fm (z : Fm) : τ z.1 = z.1 := by
    let fixS : IntermediateField F Fbar :=
      { carrier := {w : Fbar | τ w = w},
        mul_mem' := fun ha hb ↦ by change τ _ = _; rw [map_mul, ha, hb],
        one_mem' := map_one τ,
        add_mem' := fun ha hb ↦ by change τ _ = _; rw [map_add, ha, hb],
        zero_mem' := map_zero τ,
        inv_mem' := fun _ ha ↦ by change τ _ = _; rw [map_inv₀, ha],
        algebraMap_mem' := hτ_base }
    have hle : constantCompositum F km Fbar ≤ fixS := by
      rw [constantCompositum_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨c, hc⟩, rfl⟩
      change τ (algebraMap Ω Fbar c) = algebraMap Ω Fbar c; rw [hτ_const, hc]
    exact hle z.2
  let Φτ := Place.equivOfRingEquiv σ.toRingEquiv τ hτ_const
  have hΦ_mem (Q : Place Ω Fbar) (x : Fbar) : x ∈ (Φτ Q).integers ↔ τ.symm x ∈ Q.integers := by
    rw [Place.mem_integers_iff, Place.mem_integers_iff,
      Place.valuation_equivOfRingEquiv σ.toRingEquiv τ hτ_const Q x]
  have hSet_eq : {Q : Place Ω Fbar | placeRestrictAlgHom hFbar0 hFbar0 (ψ ^ m) Q = Q} =
      {Q : Place Ω Fbar | Φτ Q = Q} := Set.ext fun Q ↦ by
    have hval_pow (x : Fbar) : x ^ qm ∈ Q.integers ↔ x ∈ Q.integers := by
      rw [Place.mem_integers_iff, Place.mem_integers_iff, map_pow]
      exact ⟨fun h ↦ by by_contra hlt; push Not at hlt
                        exact absurd h (not_le_of_gt (one_lt_pow₀ hlt (by omega))),
             fun h ↦ pow_le_one' h qm⟩
    constructor <;> intro h <;> apply Place.integers_injective <;> ext x
    · have hx := SetLike.ext_iff.mp (congrArg Place.integers h) x
      rw [mem_integers_placeRestrictAlgHom] at hx
      rw [hΦ_mem, ← hval_pow (τ.symm x), ← hψτ (τ.symm x), τ.apply_symm_apply]; exact hx
    · have hx := SetLike.ext_iff.mp (congrArg Place.integers h) x
      rw [hΦ_mem] at hx
      rw [mem_integers_placeRestrictAlgHom, ← hx, ← hval_pow (τ.symm x), ← hψτ (τ.symm x),
        τ.apply_symm_apply]
  have hΦ_count := fixedPlaces_finite_and_ncard_eq_rationalPlaceCount (k := km) (K := Ω)
    (F := Fm) (F' := Fbar) hFm_ff hcomp_Fm_Ω σ.toRingEquiv hkm_fix τ hτ_const hτ_fix_Fm
  refine ⟨hSet_eq ▸ hΦ_count.1, by
      rw [hSet_eq, hΦ_count.2, rationalPlaceCard_def]
      exact rationalPlaceCount_constantExtension hF hex hm hsplit_km hcomp_F_km,
    fun Q _ ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := Place.exists_isUniformizer (Q.restrict km Fm)
  have hu_ord : Q.ord (u₀ : Fbar) = 1 := by
    change Q.ord (algebraMap Fm Fbar u₀) = 1
    rw [Place.ord_algebraMap_restrict km Fm Q u₀,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := km) hcomp_Fm_Ω Q,
      Nat.cast_one, one_mul, (Q.restrict km Fm).isUniformizer_iff_ord_eq_one.mp hu₀]
  refine ⟨(u₀ : Fbar), hu_ord, ?_⟩
  rw [show (ψ ^ m) u₀.1 = u₀.1 ^ qm by rw [← hτ_fix_Fm u₀, hψτ, hτ_fix_Fm u₀]]
  have hfact : (u₀ : Fbar) ^ qm - (u₀ : Fbar) = (u₀ : Fbar) * ((u₀ : Fbar) ^ (qm - 1) - 1) := by
    rw [show (u₀ : Fbar) ^ qm = (u₀ : Fbar) ^ (qm - 1) * (u₀ : Fbar) by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
  have hu_ne : (u₀ : Fbar) ≠ 0 := fun h0 ↦ by simp [h0] at hu_ord
  have hsub_val : Q.valuation ((u₀ : Fbar) ^ (qm - 1) - 1) = 1 := by
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ (by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le (by
        rw [Q.valuation_eq_exp_neg_ord hu_ne, hu_ord]
        exact WithZero.exp_lt_exp.mpr (by omega : (-1 : ℤ) < 0)) (by omega)), map_one]
  have hsub_ne : (u₀ : Fbar) ^ (qm - 1) - 1 ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, map_zero] at hsub_val)
  have hsub_ord : Q.ord ((u₀ : Fbar) ^ (qm - 1) - 1) = 0 := by
    have : -Q.ord ((u₀ : Fbar) ^ (qm - 1) - 1) = 0 := by
      rw [← WithZero.exp_inj, ← Q.valuation_eq_exp_neg_ord hsub_ne, hsub_val]; rfl
    omega
  rw [hfact, Q.ord_mul hu_ne hsub_ne, hu_ord, hsub_ord, add_zero]

private lemma algFinrank_eq_finrank_fieldRange_of_eq {Ω₁ Ω₂ E : Type u} [Field Ω₁] [Field Ω₂]
    [Field E] [Algebra Ω₁ E] [Algebra Ω₂ E] (f : E →ₐ[Ω₁] E) (g : E →ₐ[Ω₂] E)
    (hfg : ∀ x, f x = g x) : algFinrank f = Module.finrank g.fieldRange E := by
  let eR : E ≃+* g.fieldRange := RingEquiv.ofBijective g.toRingHom.rangeRestrict
    ⟨fun _ _ h ↦ g.injective (congrArg Subtype.val h), g.toRingHom.rangeRestrict_surjective⟩
  have h (A : Type u) [Field A] (eA : E ≃+* A) :
      let _ : Algebra E A := (eA.toRingHom.comp f.toRingHom).toAlgebra
      Module.finrank E A = Module.finrank g.fieldRange E := by
    let _ : Algebra E A := (eA.toRingHom.comp f.toRingHom).toAlgebra
    exact Algebra.finrank_eq_of_equiv_equiv eR eA.symm (RingHom.ext fun x ↦ by
      change g x = eA.symm (eA (f x)); rw [eA.symm_apply_apply, hfg])
  exact h E (RingEquiv.refl E)

private lemma graphInter_id_frobQ_pow {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [hp : Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) (m : ℕ) (hm : 0 < m) :
    let hFbar := isFunctionField_liftAlgClosure (isFunctionField_geomFunctionField hF hex)
    let ψ := geomRelFrobAlgHomQ hF hex p b hb
    let ψL : GeomFunctionField k' F hF hex →ₐ[LiftAlgClosure.{u, u} k']
        GeomFunctionField k' F hF hex :=
      { ψ.toRingHom with commutes' := fun c ↦ ψ.commutes (liftAlgClosureEquiv.{u, u} k' c) }
    graphInter hFbar hFbar (AlgHom.id _ _)
      (WeilDivisor.ofPoint (graphPlace hFbar hFbar (ψL ^ m)).1) =
      (placeDegreeDivSum k' F m : ℤ) := by
  classical
  let Ω := AlgebraicClosure k'; let Fbar := GeomFunctionField k' F hF hex
  let ΩL := LiftAlgClosure.{u, u} k'
  let hFbar0 : IsFunctionField Ω Fbar := isFunctionField_geomFunctionField hF hex
  let hFbar : IsFunctionField ΩL Fbar := isFunctionField_liftAlgClosure hFbar0
  let ψ := geomRelFrobAlgHomQ hF hex p b hb
  let ψL : Fbar →ₐ[ΩL] Fbar :=
    { ψ.toRingHom with commutes' := fun c ↦ ψ.commutes (liftAlgClosureEquiv.{u, u} k' c) }
  have _ : Fintype k' := Fintype.ofFinite k'
  have hq_gt : 1 < Nat.card k' := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hψ_pow_eq (n : ℕ) (x : Fbar) : (ψL ^ n) x = (ψ ^ n) x := by
    induction n with
    | zero => rfl
    | succ r ih => rw [pow_succ', pow_succ']; change ψL ((ψL ^ r) x) = ψ ((ψ ^ r) x); rw [ih]; rfl
  let v := graphPlace hFbar hFbar (ψL ^ m)
  have hv_ne : v ≠ graphPlace hFbar hFbar (AlgHom.id ΩL Fbar) := fun h ↦ by
    have heq : ψL ^ m = AlgHom.id ΩL Fbar :=
      AlgHom.ext fun x ↦ (PrimeCorrField.leftHom v).injective <|
        (AlgHom.congr_fun ((graphPlace_eq_iff hFbar hFbar (ψL ^ m) v).mp rfl) x).symm.trans
          (AlgHom.congr_fun ((graphPlace_eq_iff hFbar hFbar (AlgHom.id ΩL Fbar) v).mp h) x)
    have h1 : Nat.card k' ^ m = 1 := by
      rw [← (finrank_geomRelFrobQ hF hex p b hb m).2.2,
        ← algFinrank_eq_finrank_fieldRange_of_eq (ψL ^ m) (ψ ^ m) (hψ_pow_eq m), heq]
      let _ := (AlgHom.id ΩL Fbar).toRingHom.toAlgebra; exact Module.finrank_self Fbar
    have := one_lt_pow₀ hq_gt hm.ne'; omega
  dsimp only; rw [graphInter_ofPoint_nonConst_ne hFbar hFbar (AlgHom.id ΩL Fbar) hv_ne]
  let eΓ : PrimeCorrField v ≃ₐ[ΩL] Fbar :=
    { (graphResidueEquiv hFbar hFbar (ψL ^ m)).toRingEquiv with
      commutes' := fun c ↦
        (graphResidueEquiv hFbar hFbar (ψL ^ m)).commutes (algebraMap ΩL Fbar c) }
  let eΩ : ΩL ≃+* Ω := liftAlgClosureEquiv.{u, u} k'
  let Φ_v := Place.equivOfRingEquiv (RingEquiv.refl ΩL) eΓ.toRingEquiv (fun c ↦ eΓ.commutes c)
  let Φ_Ω := Place.equivOfRingEquiv eΩ (RingEquiv.refl Fbar) (fun _ ↦ rfl)
  obtain ⟨hS_fin, hS_card, hS_ord⟩ := fixedPlaces_frobQ_pow hF hex p b hb m hm
  let S := {Q : Place Ω Fbar | placeRestrictAlgHom hFbar0 hFbar0 (ψ ^ m) Q = Q}
  have hval_w (w : Place ΩL (PrimeCorrField v)) :
      primePlaceInter hFbar hFbar (AlgHom.id ΩL Fbar) v w = if Φ_Ω (Φ_v w) ∈ S then 1 else 0 := by
    let Q_L : Place ΩL Fbar := Φ_v w; let Q : Place Ω Fbar := Φ_Ω Q_L
    have hleft_eΓ (x : Fbar) : PrimeCorrField.leftHom v x = eΓ.symm x := eΓ.injective <|
      ((graphResidueEquiv hFbar hFbar (ψL ^ m)).commutes x).trans (eΓ.apply_symm_apply x).symm
    have hL_w : placeRestrictAlgHom hFbar (PrimeCorrField.isFunctionField v hFbar hFbar)
        (PrimeCorrField.leftHom v) w = Q_L := Place.integers_injective <| by
      ext x; rw [mem_integers_placeRestrictAlgHom, hleft_eΓ, Place.mem_integers_iff,
        Place.mem_integers_iff]
      have hv : Q_L.valuation x = w.valuation (eΓ.symm x) :=
        Place.valuation_equivOfRingEquiv (RingEquiv.refl ΩL) eΓ.toRingEquiv
          (fun c ↦ eΓ.commutes c) w x
      rw [hv]
    have hR_w : placeRestrictAlgHom hFbar (PrimeCorrField.isFunctionField v hFbar hFbar)
        (PrimeCorrField.rightHom v) w = placeRestrictAlgHom hFbar hFbar (ψL ^ m) Q_L :=
      Place.integers_injective <| by
        ext x; rw [mem_integers_placeRestrictAlgHom, mem_integers_placeRestrictAlgHom,
          AlgHom.congr_fun ((graphPlace_eq_iff hFbar hFbar (ψL ^ m) v).mp rfl) x,
          AlgHom.comp_apply, hleft_eΓ, Place.mem_integers_iff, Place.mem_integers_iff]
        have hv : Q_L.valuation ((ψL ^ m) x) = w.valuation (eΓ.symm ((ψL ^ m) x)) :=
          Place.valuation_equivOfRingEquiv (RingEquiv.refl ΩL) eΓ.toRingEquiv
            (fun c ↦ eΓ.commutes c) w ((ψL ^ m) x)
        rw [hv]
    have hQ_mem (x : Fbar) : x ∈ Q.integers ↔ x ∈ Q_L.integers := by
      rw [Place.mem_integers_iff, Place.mem_integers_iff]
      have hv : Q.valuation x = Q_L.valuation x :=
        Place.valuation_equivOfRingEquiv eΩ (RingEquiv.refl Fbar) (fun _ ↦ rfl) Q_L x
      rw [hv]
    have hQ_fix_iff : placeRestrictAlgHom hFbar hFbar (ψL ^ m) Q_L = Q_L ↔ Q ∈ S := by
      constructor <;> intro h <;> apply Place.integers_injective <;> ext x
      · have h0 := SetLike.ext_iff.mp (congrArg Place.integers h) x
        rw [mem_integers_placeRestrictAlgHom] at h0 ⊢
        rw [hQ_mem, hQ_mem, ← hψ_pow_eq]; exact h0
      · have h0 := SetLike.ext_iff.mp (congrArg Place.integers h) x
        rw [mem_integers_placeRestrictAlgHom, hQ_mem, hQ_mem] at h0
        rw [mem_integers_placeRestrictAlgHom, hψ_pow_eq]; exact h0
    have hid_w : placeRestrictAlgHom hFbar hFbar (AlgHom.id ΩL Fbar) Q_L = Q_L :=
      Place.integers_injective <| by ext x; exact mem_integers_placeRestrictAlgHom ..
    by_cases hfx : Q ∈ S
    · rw [ite_eq_left hfx]; obtain ⟨u, hu_ord, hdu_ord⟩ := hS_ord Q hfx
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_ord
      have huL_ord : Q_L.ord u = 1 := by
        have hv : Q.valuation u = Q_L.valuation u :=
          Place.valuation_equivOfRingEquiv eΩ (RingEquiv.refl Fbar) (fun _ ↦ rfl) Q_L u
        rw [Q.valuation_eq_exp_neg_ord hu_ne, Q_L.valuation_eq_exp_neg_ord hu_ne,
          WithZero.exp_inj] at hv; omega
      rw [primePlaceInter_eq_of_uniformizer hFbar hFbar (AlgHom.id ΩL Fbar) hv_ne w
        (by rw [hR_w, hL_w, hid_w, hQ_fix_iff.mpr hfx]) (u := u)
        (by rw [hL_w, hid_w]; exact huL_ord),
        AlgHom.id_apply, AlgHom.congr_fun ((graphPlace_eq_iff hFbar hFbar (ψL ^ m) v).mp rfl) u,
        AlgHom.comp_apply, hleft_eΓ, hleft_eΓ, ← map_sub]
      change w.ord (eΓ.symm ((ψL ^ m) u - u)) = 1; rw [hψ_pow_eq]; set d := (ψ ^ m) u - u
      have hd : d ≠ 0 := fun h0 ↦ by simp [h0] at hdu_ord
      have hde : eΓ.symm d ≠ 0 := fun h ↦ hd (eΓ.symm.injective (h.trans (map_zero _).symm))
      have hveq : Q.valuation d = w.valuation (eΓ.symm d) :=
        (Place.valuation_equivOfRingEquiv eΩ (RingEquiv.refl Fbar) _ Q_L d).trans
          (Place.valuation_equivOfRingEquiv (RingEquiv.refl ΩL) eΓ.toRingEquiv _ w d)
      rw [Q.valuation_eq_exp_neg_ord hd, w.valuation_eq_exp_neg_ord hde, WithZero.exp_inj] at hveq
      omega
    · rw [ite_eq_right (fun h ↦ absurd h hfx)]
      exact primePlaceInter_eq_zero_of_ne hFbar hFbar (AlgHom.id ΩL Fbar) v w (by
        rw [hR_w, hL_w, hid_w]; exact fun h ↦ hfx (hQ_fix_iff.mp h))
  simp_rw [hval_w]; let eAll := Φ_v.trans Φ_Ω
  let T : Finset (Place ΩL (PrimeCorrField v)) := hS_fin.toFinset.map eAll.symm.toEmbedding
  rw [finsum_eq_sum_of_support_subset _ (s := T) (fun w hw ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hw
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨eAll w, hS_fin.mem_toFinset.mpr hw.1, eAll.symm_apply_apply w⟩)),
    Finset.sum_congr (g := fun _ ↦ (1 : ℤ)) rfl fun w hw ↦ by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hw
      rw [show Φ_Ω (Φ_v (eAll.symm.toEmbedding Q)) = Q from eAll.apply_symm_apply Q]
      exact ite_eq_left (hS_fin.mem_toFinset.mp hQ),
    Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hS_fin, hS_card]

private lemma corrZeroRosatiTrace_frobCorrQ_pow {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [hp : Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b)
    (R : Multiset ℂ) (hRcard : R.card = 2 * genus k' F)
    (hRtr : ∀ n : ℕ, 0 < n → (placeDegreeDivSum k' F n : ℂ) =
      (Nat.card k' : ℂ) ^ n + 1 - (R.map (· ^ n)).sum) (m : ℕ) :
    (corrZeroRosatiTrace hF hex (frobCorrQ hF hex p b hb ^ m) : ℂ) = (R.map (· ^ m)).sum := by
  let Ω := AlgebraicClosure k'; let Fbar := GeomFunctionField k' F hF hex
  let ΩL := LiftAlgClosure.{u, u} k'
  let hFbar0 : IsFunctionField Ω Fbar := isFunctionField_geomFunctionField hF hex
  let hFbar : IsFunctionField ΩL Fbar := isFunctionField_liftAlgClosure hFbar0
  let e := divCorrEquivCorrZero hF hex
  cases m with
  | zero =>
    rw [pow_zero]; change (rosatiTrace hFbar (e.symm (1 : CorrZero hF hex)) : ℂ) = _
    rw [map_one, rosatiTrace_one hFbar,
      show genus ΩL Fbar = genus k' F from
        (genus_eq_of_ringEquiv (liftAlgClosureEquiv.{u, u} k').symm (RingEquiv.refl Fbar) fun c ↦ by
          change algebraMap Ω Fbar c = algebraMap Ω Fbar ((liftAlgClosureEquiv.{u, u} k')
            ((liftAlgClosureEquiv.{u, u} k').symm c)); rw [RingEquiv.apply_symm_apply]).trans
          (genus_geomFunctionField_eq hF hex),
      show (R.map fun x : ℂ ↦ x ^ 0) = Multiset.replicate R.card (1 : ℂ) by
        simp [Multiset.map_const'],
      Multiset.sum_replicate, nsmul_eq_mul, mul_one, hRcard]; push_cast; ring
  | succ m' =>
    set m : ℕ := m' + 1; have hm : 0 < m := Nat.succ_pos m'
    let ψ := geomRelFrobAlgHomQ hF hex p b hb
    let ψL : Fbar →ₐ[ΩL] Fbar :=
      { ψ.toRingHom with commutes' := fun c ↦ ψ.commutes (liftAlgClosureEquiv.{u, u} k' c) }
    have h_v_eq : e.symm (verschiebungCorrQ hF hex p b hb) = graphCorr hFbar hFbar ψL := by
      let _ := (finrank_geomRelFrobQ_one hF hex p b hb).1
      let _ := finiteDimensional_id_fieldRange Ω Fbar
      apply e.injective; rw [e.apply_symm_apply]
      change mkSpanCorr hF hex hFbar0 (AlgHom.id Ω Fbar) ψ = e (graphCorr hFbar hFbar ψL)
      rw [← divCorrEquivCorrZero_spanCorr hF hex hFbar0 (AlgHom.id Ω Fbar) ψ]; congr 1
      let Γ := graphPlace hFbar hFbar ψL
      let eΓ : PrimeCorrField Γ ≃ₐ[ΩL] Fbar :=
        { (graphResidueEquiv hFbar hFbar ψL).toRingEquiv with
          commutes' := fun c ↦ (graphResidueEquiv hFbar hFbar ψL).commutes (algebraMap ΩL Fbar c) }
      have h1 : eΓ.toAlgHom.comp (PrimeCorrField.leftHom Γ) =
          { (AlgHom.id Ω Fbar).toRingHom with
            commutes' := fun c ↦ (AlgHom.id Ω Fbar).commutes (liftAlgClosureEquiv.{u, u} k' c) } :=
        AlgHom.ext fun x ↦ (graphResidueEquiv hFbar hFbar ψL).commutes x
      have h2 : eΓ.toAlgHom.comp (PrimeCorrField.rightHom Γ) = ψL := AlgHom.ext fun x ↦ by
        rw [AlgHom.comp_apply, AlgHom.congr_fun ((graphPlace_eq_iff hFbar hFbar ψL Γ).mp rfl) x]
        exact (graphResidueEquiv hFbar hFbar ψL).commutes (ψL x)
      change spanCorr hFbar hFbar hFbar _ ψL = graphCorr hFbar hFbar ψL
      conv_lhs => rw [← h1, ← h2]
      rw [spanCorr_of_algEquiv hFbar hFbar (PrimeCorrField.isFunctionField Γ hFbar hFbar) hFbar,
        spanCorr_primeCorrField, ← graphCorr_def]
    have htr_st : corrZeroRosatiTrace hF hex (frobCorrQ hF hex p b hb ^ m) =
        rosatiTrace hFbar (graphCorr hFbar hFbar (ψL ^ m)) := by
      have hse : e.symm (star (frobCorrQ hF hex p b hb ^ m)) =
          star (e.symm (frobCorrQ hF hex p b hb ^ m)) := by
        change e.symm (e (star (e.symm (frobCorrQ hF hex p b hb ^ m)))) = _
        exact e.symm_apply_apply _
      change rosatiTrace hFbar (e.symm (frobCorrQ hF hex p b hb ^ m)) = _
      rw [← rosatiTrace_star hFbar, ← hse, star_pow, star_frobCorrQ, map_pow, h_v_eq, graphCorr_pow]
    have hψ_pow_eq (n : ℕ) (x : Fbar) : (ψL ^ n) x = (ψ ^ n) x := by
      induction n with
      | zero => rfl
      | succ r ih => rw [pow_succ', pow_succ']; change ψL ((ψL ^ r) x) = ψ ((ψ ^ r) x); rw [ih]; rfl
    rw [htr_st, graphCorr_def, rosatiTrace_mkDivCorr, Divisor.degree_ofPoint, graphPlace_degree,
      degree_transposeDiv_graphPlace,
      (algFinrank_eq_finrank_fieldRange_of_eq (ψL ^ m) (ψ ^ m) (hψ_pow_eq m)).trans
        (finrank_geomRelFrobQ hF hex p b hb m).2.2,
      graphInter_id_frobQ_pow hF hex p b hb m hm]
    push_cast; rw [hRtr m hm]; ring

/-- **Weil–Roquette Reverse-Zeta Annihilation**: the geometric `q`-power Frobenius correspondence
`frobCorrQ` in `CorrZero hF hex` is annihilated by `(TauCeti.zetaPolynomial k' F).reverse`. -/
theorem aeval_frobCorrQ_zetaPoly_rev {k' F : Type u} [Field k'] [Finite k'] [Field F]
    [Algebra k' F] (hF : IsFunctionField k' F) (hex : IsIntegrallyClosedIn k' F)
    (p b : ℕ) [Fact p.Prime] [CharP k' p] (hb : Nat.card k' = p ^ b) :
    Polynomial.aeval (frobCorrQ hF hex p b hb) (TauCeti.zetaPolynomial k' F).reverse = 0 := by
  obtain ⟨R, hRcard, hRne, hRprod, hRtr⟩ := TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
  refine aeval_eq_zero_of_trace_formula hF hex (frobCorrQ hF hex p b hb) R
    (by rw [star_frobCorrQ]; exact verschiebungCorrQ_mul_frobCorrQ hF hex p b hb)
    (fun α hα ↦ by
      have hn := TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hα (hRne α hα)
      have hcc : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        simpa [mul_comm, Complex.normSq_eq_norm_sq] using Complex.mul_conj α
      rw [hcc, hn, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast])
    (corrZeroRosatiTrace_frobCorrQ_pow hF hex p b hb R hRcard hRtr) _ fun α hα ↦ by
      change Polynomial.eval₂ (Int.castRingHom ℂ) α (TauCeti.zetaPolynomial k' F).reverse = 0
      rw [← Polynomial.eval_map, zetaPoly_reverse_map_eq, hRprod,
        reverse_multiset_prod_one_sub R hRne, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨X - C α, Multiset.mem_map.mpr ⟨α, hα, rfl⟩, by simp⟩

end FrobeniusTraceFormula

end PaperLib.AlgebraicGeometry.Cohomology.Etale
