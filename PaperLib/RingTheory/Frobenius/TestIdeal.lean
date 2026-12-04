module

public import PaperLib.RingTheory.Frobenius.FThreshold

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Frobenius Roots, Generalized Test Ideals, and $F$-Jumping Numbers

This module develops the constructive ring-level theory of Frobenius roots `I^{[1/p^e]}`
(`Ideal.frobeniusRoot`), generalized test ideals `τ(I^c)` (`Ideal.testIdeal`), $F$-jumping numbers
(`Ideal.fJumpingNumbers`), and $F$-pure thresholds (`Ideal.fPureThreshold`) on Noetherian rings with
flat and finite Frobenius in prime characteristic `p`, following Blickle–Mustață–Smith (*Michigan
Math. J.* **57**, 2008; *Trans. Amer. Math. Soc.* **361**, 2009) and Hara–Takagi (*Nagoya Math. J.*
**175**, 2004).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Ideal.frobeniusRoot`, `Ideal.le_bracketPow_iff_frobeniusRoot_le`,
  `Ideal.frobeniusRoot_bracketPow_eq_self`, `Ideal.frobeniusRoot_frobeniusRoot`,
  `Ideal.frobeniusRoot_bracketPow_mul`, `Ideal.map_frobeniusRoot_localizationAway`,
  `Ideal.map_frobeniusRoot_finiteField_tensor`: Frobenius roots, Cartier-splitting Galois
  connection, iteration, Skoda projection, localization, and finite-field base change.
- `Ideal.testIdeal`, `Ideal.frobeniusRoot_pow_ceil_mono`, `Ideal.exists_forall_ge_testIdeal_eq`,
  `Ideal.testIdeal_span_le_of_mem_pow`, `Ideal.testIdeal_span_singleton_sub_one`,
  `Ideal.frobeniusRoot_testIdeal_mul_char`, `Ideal.exists_gt_testIdeal_eq_of_pos`,
  `Ideal.exists_gt_testIdeal_zero_eq_top`: generalized test ideals, Noetherian stabilization,
  ideal-power comparison, Skoda principal shift, `p`-scaling, and right-continuity.
- `Ideal.IsFJumpingNumber`, `Ideal.fJumpingNumbers`, `Ideal.fPureThreshold`,
  `Ideal.mem_fJumpingNumbers_span_singleton_iff_exists_fThreshold`,
  `Ideal.mul_char_mem_fJumpingNumbers`, `Ideal.pow_char_mul_mem_fJumpingNumbers`,
  `Ideal.mem_fJumpingNumbers_span_singleton_sub_one_iff`: $F$-jumping numbers, equivalence with
  positive $F$-thresholds (BMS1 Cor. 2.30), `p`-scaling, and integer shift.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Ideal

/-! ### 1. Frobenius roots and Cartier splittings -/

section FrobeniusRootBasic

variable {R : Type*} [CommSemiring R]

/-- The `e`-th *Frobenius root* `I^{[1/p^e]}` of an ideal `I : Ideal R` at base `p`, defined as the
smallest ideal `J` of `R` satisfying `I ≤ J.bracketPow (p ^ e)`. -/
noncomputable def frobeniusRoot (p e : ℕ) (I : Ideal R) : Ideal R :=
  sInf {J : Ideal R | I ≤ J.bracketPow (p ^ e)}

/-- Definitional formula for `Ideal.frobeniusRoot`. -/
theorem frobeniusRoot_def (p e : ℕ) (I : Ideal R) :
    I.frobeniusRoot p e = sInf {J : Ideal R | I ≤ J.bracketPow (p ^ e)} := by
  rfl

/-- `Ideal.frobeniusRoot` is monotone in the ideal argument. -/
theorem frobeniusRoot_mono (p e : ℕ) {I₁ I₂ : Ideal R} (h : I₁ ≤ I₂) :
    I₁.frobeniusRoot p e ≤ I₂.frobeniusRoot p e :=
  sInf_le_sInf fun _ hJ ↦ h.trans hJ

/-- If `I ≤ J.bracketPow (p ^ e)`, then `I.frobeniusRoot p e ≤ J`. -/
theorem frobeniusRoot_le_of_le_bracketPow {p e : ℕ} {I J : Ideal R}
    (h : I ≤ J.bracketPow (p ^ e)) :
    I.frobeniusRoot p e ≤ J :=
  sInf_le h

/-- `(J.bracketPow (p ^ e)).frobeniusRoot p e ≤ J` for every ideal `J`. -/
theorem frobeniusRoot_bracketPow_le (p e : ℕ) (J : Ideal R) :
    (J.bracketPow (p ^ e)).frobeniusRoot p e ≤ J :=
  frobeniusRoot_le_of_le_bracketPow le_rfl

/-- At `e = 0`, `I.frobeniusRoot p 0 = I`. -/
@[simp]
theorem frobeniusRoot_zero (p : ℕ) (I : Ideal R) : I.frobeniusRoot p 0 = I := by
  refine le_antisymm (frobeniusRoot_le_of_le_bracketPow ?_) (le_sInf fun J hJ ↦ ?_)
  · rw [pow_zero, bracketPow_one]
  · change I ≤ J.bracketPow (p ^ 0) at hJ
    rwa [pow_zero, bracketPow_one] at hJ

/-- The Frobenius root of `⊥` is `⊥`. -/
@[simp]
theorem frobeniusRoot_bot (p e : ℕ) : (⊥ : Ideal R).frobeniusRoot p e = ⊥ :=
  le_bot_iff.mp (frobeniusRoot_le_of_le_bracketPow bot_le)

/-- When `p ≠ 0`, the Frobenius root of `⊤` is `⊤`. -/
@[simp]
theorem frobeniusRoot_top {p : ℕ} (hp : p ≠ 0) (e : ℕ) :
    (⊤ : Ideal R).frobeniusRoot p e = ⊤ :=
  top_le_iff.mp <| le_sInf fun J hJ ↦ hJ.trans (J.bracketPow_le (pow_ne_zero e hp))

end FrobeniusRootBasic

section CartierSplitting

private structure CartierSplitting (p e : ℕ) (R : Type*) [CommSemiring R] where
  n : ℕ
  b : Fin n → R
  σ : Fin n → R →+ R
  map_pow_mul : ∀ (i : Fin n) (r x : R), σ i (r ^ p ^ e * x) = r * σ i x
  sum_pow_mul : ∀ x : R, ∑ i : Fin n, (σ i x) ^ p ^ e * b i = x

private lemma CartierSplitting.mem_bracketPow_iff {p e : ℕ} {R : Type*} [CommSemiring R]
    (C : CartierSplitting p e R) {J : Ideal R} {x : R} :
    x ∈ J.bracketPow (p ^ e) ↔ ∀ i : Fin C.n, C.σ i x ∈ J := by
  refine ⟨fun hx i ↦ ?_, fun hall ↦ ?_⟩
  · have hmul : ∀ s : R, C.σ i (s * x) ∈ J := by
      rw [Ideal.bracketPow_def] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        intro s
        obtain ⟨r, hr, rfl⟩ := hy
        rw [mul_comm s, C.map_pow_mul]
        exact J.mul_mem_right _ hr
      | zero =>
        intro s
        rw [mul_zero, map_zero]
        exact J.zero_mem
      | add u v _ _ ihu ihv =>
        intro s
        rw [mul_add, map_add]
        exact J.add_mem (ihu s) (ihv s)
      | smul t u _ ihu =>
        intro s
        change C.σ i (s * (t * u)) ∈ J
        rw [← mul_assoc]
        exact ihu (s * t)
    simpa only [one_mul] using hmul 1
  · rw [← C.sum_pow_mul x]
    exact Submodule.sum_mem _ fun i _ ↦
      (J.bracketPow (p ^ e)).mul_mem_right (C.b i) (Ideal.pow_mem_bracketPow (hall i) (p ^ e))

private lemma CartierSplitting.le_bracketPow_iff {p e : ℕ} {R : Type*} [CommSemiring R]
    (C : CartierSplitting p e R) {I J : Ideal R} :
    I ≤ J.bracketPow (p ^ e) ↔
      Ideal.span {y : R | ∃ x ∈ I, ∃ i : Fin C.n, C.σ i x = y} ≤ J := by
  rw [Ideal.span_le]
  refine ⟨fun h y ⟨x, hx, i, hxy⟩ ↦ hxy ▸ (C.mem_bracketPow_iff.mp (h hx)) i,
    fun h x hx ↦ C.mem_bracketPow_iff.mpr fun i ↦ h ⟨x, hx, i, rfl⟩⟩

private lemma CartierSplitting.frobeniusRoot_eq_span {p e : ℕ} {R : Type*} [CommSemiring R]
    (C : CartierSplitting p e R) (I : Ideal R) :
    I.frobeniusRoot p e = Ideal.span {y : R | ∃ x ∈ I, ∃ i : Fin C.n, C.σ i x = y} := by
  let K := Ideal.span {y : R | ∃ x ∈ I, ∃ i : Fin C.n, C.σ i x = y}
  have hIK : I ≤ K.bracketPow (p ^ e) := C.le_bracketPow_iff.mpr le_rfl
  exact le_antisymm (frobeniusRoot_le_of_le_bracketPow hIK)
    (le_sInf fun J hJ ↦ C.le_bracketPow_iff.mp hJ)

private lemma CartierSplitting.le_bracketPow_frobeniusRoot {p e : ℕ} {R : Type*} [CommSemiring R]
    (C : CartierSplitting p e R) (I : Ideal R) :
    I ≤ (I.frobeniusRoot p e).bracketPow (p ^ e) := by
  rw [C.frobeniusRoot_eq_span]
  exact C.le_bracketPow_iff.mpr le_rfl

private lemma iterateFrobenius_finite {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfin : (frobenius R p).Finite) : ∀ e : ℕ, (iterateFrobenius R p e).Finite
  | 0 => by
    rw [iterateFrobenius_zero]
    exact RingHom.Finite.id R
  | e + 1 => by
    have hstep : iterateFrobenius R p (e + 1) =
        (frobenius R p).comp (iterateFrobenius R p e) := by
      rw [add_comm e 1, iterateFrobenius_add, iterateFrobenius_one]
    rw [hstep]
    exact RingHom.Finite.comp hfin (iterateFrobenius_finite p hfin e)

private lemma iterateFrobenius_flat {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hflat : (frobenius R p).Flat) : ∀ e : ℕ, (iterateFrobenius R p e).Flat
  | 0 => by
    rw [iterateFrobenius_zero]
    exact RingHom.Flat.id R
  | e + 1 => by
    have hstep : iterateFrobenius R p (e + 1) =
        (frobenius R p).comp (iterateFrobenius R p e) := by
      rw [add_comm e 1, iterateFrobenius_add, iterateFrobenius_one]
    rw [hstep]
    exact RingHom.Flat.comp (iterateFrobenius_flat p hflat e) hflat

private structure FrobModule (R : Type*) (p e : ℕ) where
  val : R

private instance instCommRingFrobModule {R : Type*} [CommRing R] (p e : ℕ) :
    CommRing (FrobModule R p e) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := congrArg FrobModule.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg FrobModule.mk (zero_add _)
  add_zero _ := congrArg FrobModule.mk (add_zero _)
  nsmul k x := ⟨k • x.val⟩
  nsmul_zero _ := congrArg FrobModule.mk (zero_smul ℕ _)
  nsmul_succ k _ := congrArg FrobModule.mk (succ_nsmul _ k)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := congrArg FrobModule.mk (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.val⟩
  zsmul_zero' _ := congrArg FrobModule.mk (zero_smul ℤ _)
  zsmul_succ' k _ := congrArg FrobModule.mk (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := congrArg FrobModule.mk (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel _ := congrArg FrobModule.mk (neg_add_cancel _)
  add_comm _ _ := congrArg FrobModule.mk (add_comm _ _)
  mul x y := ⟨x.val * y.val⟩
  left_distrib _ _ _ := congrArg FrobModule.mk (mul_add _ _ _)
  right_distrib _ _ _ := congrArg FrobModule.mk (add_mul _ _ _)
  zero_mul _ := congrArg FrobModule.mk (zero_mul _)
  mul_zero _ := congrArg FrobModule.mk (mul_zero _)
  mul_assoc _ _ _ := congrArg FrobModule.mk (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := congrArg FrobModule.mk (one_mul _)
  mul_one _ := congrArg FrobModule.mk (mul_one _)
  natCast n := ⟨n⟩
  natCast_zero := congrArg FrobModule.mk Nat.cast_zero
  natCast_succ n := congrArg FrobModule.mk (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := congrArg FrobModule.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg FrobModule.mk (Int.cast_negSucc n)
  npow k x := ⟨x.val ^ k⟩
  npow_zero _ := congrArg FrobModule.mk (pow_zero _)
  npow_succ k _ := congrArg FrobModule.mk (pow_succ _ k)
  mul_comm _ _ := congrArg FrobModule.mk (mul_comm _ _)

private def FrobModule.ringEquiv {R : Type*} [CommRing R] (p e : ℕ) :
    FrobModule R p e ≃+* R where
  toFun := FrobModule.val
  invFun := FrobModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] :
    Algebra R (FrobModule R p e) :=
  ((FrobModule.ringEquiv (R := R) p e).symm.toRingHom.comp (iterateFrobenius R p e)).toAlgebra

private lemma frobModule_finite_and_projective {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [ExpChar R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (e : ℕ) :
    Module.Finite R (FrobModule R p e) ∧ Module.Projective R (FrobModule R p e) := by
  have hfin_hom : (algebraMap R (FrobModule R p e)).Finite :=
    RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (FrobModule.ringEquiv (R := R) p e).symm.surjective)
      (iterateFrobenius_finite p hfin e)
  have hflat_hom : (algebraMap R (FrobModule R p e)).Flat :=
    RingHom.Flat.comp (iterateFrobenius_flat p hflat e)
      (RingHom.Flat.of_bijective (FrobModule.ringEquiv (R := R) p e).symm.bijective)
  have _ : Module.Finite R (FrobModule R p e) := RingHom.finite_algebraMap.mp hfin_hom
  have _ : Module.Flat R (FrobModule R p e) := RingHom.flat_algebraMap_iff.mp hflat_hom
  have _ : Module.FinitePresentation R (FrobModule R p e) :=
    Module.finitePresentation_of_finite R (FrobModule R p e)
  have hproj : Module.Projective R (FrobModule R p e) :=
    (Module.freeLocus_eq_univ_iff (R := R) (M := FrobModule R p e)).mp
      (Module.freeLocus_eq_univ (R := R) (M := FrobModule R p e))
  exact ⟨inferInstance, hproj⟩

private lemma exists_cartierSplitting {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [ExpChar R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) : Nonempty (CartierSplitting p e R) := by
  classical
  obtain ⟨_, _⟩ := frobModule_finite_and_projective p hflat hfin e
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := FrobModule R p e)
  let π : (s →₀ R) →ₗ[R] FrobModule R p e := Finsupp.linearCombination R Subtype.val
  have hsurj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
    exact hs
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let eqv := s.equivFin
  refine ⟨{
    n := s.card
    b := fun i ↦ (eqv.symm i).1.val
    σ := fun i ↦
      { toFun := fun x ↦ σ₀ ⟨x⟩ (eqv.symm i)
        map_zero' := by
          change σ₀ (0 : FrobModule R p e) (eqv.symm i) = 0
          rw [map_zero, Finsupp.zero_apply]
        map_add' := fun x y ↦ by
          change σ₀ (⟨x⟩ + ⟨y⟩) (eqv.symm i) = _
          rw [map_add, Finsupp.add_apply] }
    map_pow_mul := fun i r x ↦ by
      change σ₀ (r • ⟨x⟩) (eqv.symm i) = r * σ₀ ⟨x⟩ (eqv.symm i)
      rw [σ₀.map_smul, Finsupp.smul_apply, smul_eq_mul]
    sum_pow_mul := fun x ↦ by
      have hx : (π (σ₀ ⟨x⟩)).val = x := congrArg FrobModule.val (LinearMap.congr_fun hσ₀ ⟨x⟩)
      have hπ : π (σ₀ ⟨x⟩) = ∑ a : s, (σ₀ ⟨x⟩ a) • a.1 := by
        dsimp only [π]
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype (σ₀ ⟨x⟩) (fun i a ↦ a • i.1) (fun _ ↦ zero_smul R _)]
      have hval : ∀ t : Finset s, (∑ a ∈ t, (σ₀ ⟨x⟩ a) • a.1).val =
          ∑ a ∈ t, (σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          exact congrArg ((σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val + ·) ih
      exact (Equiv.sum_comp eqv.symm fun a : s ↦ (σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val).trans
        ((hval Finset.univ).symm.trans (by rw [← hπ, hx])) }⟩

/-- Over a Noetherian commutative ring `R` of prime characteristic `p` with flat and finite
Frobenius, every ideal `I` satisfies `I ≤ (I.frobeniusRoot p e).bracketPow (p ^ e)`. -/
theorem le_bracketPow_frobeniusRoot {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) (I : Ideal R) :
    I ≤ (I.frobeniusRoot p e).bracketPow (p ^ e) := by
  have _ : ExpChar R p := .prime Fact.out
  obtain ⟨C⟩ := exists_cartierSplitting p hflat hfin e
  exact C.le_bracketPow_frobeniusRoot I

/-- **Galois connection between `frobeniusRoot` and `bracketPow`**: over a Noetherian ring `R` of
prime characteristic `p` with flat and finite Frobenius, `I ≤ J.bracketPow (p ^ e) ↔
I.frobeniusRoot p e ≤ J`. -/
theorem le_bracketPow_iff_frobeniusRoot_le {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) {I J : Ideal R} :
    I ≤ J.bracketPow (p ^ e) ↔ I.frobeniusRoot p e ≤ J :=
  ⟨frobeniusRoot_le_of_le_bracketPow, fun h ↦
    (le_bracketPow_frobeniusRoot p hflat hfin e I).trans (Ideal.bracketPow_mono h (p ^ e))⟩

/-- Over a commutative ring `R` of prime characteristic `p` with flat Frobenius,
`(J.bracketPow (p ^ e)).frobeniusRoot p e = J`. -/
theorem frobeniusRoot_bracketPow_eq_self {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (e : ℕ) (J : Ideal R) :
    (J.bracketPow (p ^ e)).frobeniusRoot p e = J := by
  have _ : ExpChar R p := .prime Fact.out
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  refine le_antisymm (frobeniusRoot_bracketPow_le p e J) (le_sInf fun K hK ↦ ?_)
  intro x hx
  have hmem : x ^ p ^ e ∈ K.frobeniusBracketPow p e := by
    rw [frobeniusBracketPow_def, ← Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0]
    exact hK (Ideal.pow_mem_bracketPow hx (p ^ e))
  exact (K.isFrobeniusClosed_iff p).mp (K.isFrobeniusClosed_of_flat hflat) e x hmem

/-- **Tower property of Frobenius roots**: `(I.frobeniusRoot p e₁).frobeniusRoot p e₂ =
I.frobeniusRoot p (e₁ + e₂)`. -/
theorem frobeniusRoot_frobeniusRoot {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e₁ e₂ : ℕ) (I : Ideal R) :
    (I.frobeniusRoot p e₁).frobeniusRoot p e₂ = I.frobeniusRoot p (e₁ + e₂) := by
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  refine le_antisymm ?_ ?_
  · rw [← le_bracketPow_iff_frobeniusRoot_le p hflat hfin e₂,
      ← le_bracketPow_iff_frobeniusRoot_le p hflat hfin e₁,
      Ideal.bracketPow_pow_bracketPow_pow hp0, add_comm e₂ e₁]
    exact le_bracketPow_frobeniusRoot p hflat hfin (e₁ + e₂) I
  · rw [← le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e₁ + e₂), add_comm e₁ e₂,
      ← Ideal.bracketPow_pow_bracketPow_pow hp0]
    exact (le_bracketPow_frobeniusRoot p hflat hfin e₁ I).trans
      (Ideal.bracketPow_mono (le_bracketPow_frobeniusRoot p hflat hfin e₂ _) (p ^ e₁))

/-- `frobeniusRoot` commutes with arbitrary `iSup` of ideals via its Galois connection. -/
theorem frobeniusRoot_iSup {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (e : ℕ)
    {ι : Sort*} (I : ι → Ideal R) :
    (⨆ i, I i).frobeniusRoot p e = ⨆ i, (I i).frobeniusRoot p e := by
  refine le_antisymm ?_ (iSup_le fun i ↦ frobeniusRoot_mono p e (le_iSup I i))
  rw [← le_bracketPow_iff_frobeniusRoot_le p hflat hfin e, iSup_le_iff]
  intro i
  rw [le_bracketPow_iff_frobeniusRoot_le p hflat hfin e]
  exact le_iSup (fun j ↦ (I j).frobeniusRoot p e) i

/-- **Skoda projection formula for Frobenius roots (BMS1 Prop. 2.5(e))**:
`(K.bracketPow (p ^ e) * I).frobeniusRoot p e = K * I.frobeniusRoot p e`. -/
theorem frobeniusRoot_bracketPow_mul {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) (K I : Ideal R) :
    (K.bracketPow (p ^ e) * I).frobeniusRoot p e = K * I.frobeniusRoot p e := by
  have _ : ExpChar R p := .prime Fact.out
  obtain ⟨C⟩ := exists_cartierSplitting p hflat hfin e
  refine le_antisymm ?_ ?_
  · rw [C.frobeniusRoot_eq_span, Ideal.span_le]
    rintro _ ⟨z, hz, i, rfl⟩
    refine Submodule.mul_induction_on hz (fun u hu x hx ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hmul : ∀ s : R, C.σ i ((s * u) * x) ∈ K * I.frobeniusRoot p e := by
        rw [Ideal.bracketPow_def] at hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          intro s
          obtain ⟨r, hr, rfl⟩ := hy
          have hassoc : (s * r ^ p ^ e) * x = r ^ p ^ e * (s * x) := by ring
          rw [hassoc, C.map_pow_mul]
          refine Ideal.mul_mem_mul hr ?_
          rw [C.frobeniusRoot_eq_span]
          exact Ideal.subset_span ⟨s * x, I.mul_mem_left s hx, i, rfl⟩
        | zero =>
          intro s
          rw [mul_zero, zero_mul, map_zero]
          exact (K * I.frobeniusRoot p e).zero_mem
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          intro s
          rw [mul_add, add_mul, map_add]
          exact (K * I.frobeniusRoot p e).add_mem (ih₁ s) (ih₂ s)
        | smul t u₁ _ ih₁ =>
          intro s
          change C.σ i ((s * (t * u₁)) * x) ∈ K * I.frobeniusRoot p e
          rw [← mul_assoc s t u₁]
          exact ih₁ (s * t)
      have h1 := hmul 1
      rwa [one_mul] at h1
    · rw [map_add]
      exact (K * I.frobeniusRoot p e).add_mem hu hv
  · rw [C.frobeniusRoot_eq_span I, C.frobeniusRoot_eq_span]
    refine Submodule.mul_le.mpr fun k hk y hy ↦ ?_
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, i, rfl⟩ := h
      rw [← C.map_pow_mul]
      exact Ideal.subset_span
        ⟨k ^ p ^ e * x, Ideal.mul_mem_mul (Ideal.pow_mem_bracketPow hk _) hx, i, rfl⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact add_mem ih₁ ih₂
    | smul r _ _ ih =>
      change k * (r * _) ∈ _
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ r ih

private noncomputable def CartierSplitting.localizationAway {p e : ℕ} (hp : p ≠ 0) {R : Type*}
    [CommRing R] (C : CartierSplitting p e R) (r : R) :
    CartierSplitting p e (Localization.Away r) :=
  let S := Submonoid.powers r
  let L := Localization.Away r
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.pos_of_ne_zero hp)
  have hpow_pe : ∀ z : R, z ^ p ^ e = z ^ (p ^ e - 1) * z := fun z ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
  let f (i : Fin C.n) (z : L) : L :=
    let p_z := IsLocalization.sec S z
    IsLocalization.mk' L (C.σ i (p_z.1 * p_z.2.1 ^ (p ^ e - 1))) p_z.2
  have hf_mk : ∀ (i : Fin C.n) (x : R) (s : S),
      f i (IsLocalization.mk' L x s) =
        IsLocalization.mk' L (C.σ i (x * s.1 ^ (p ^ e - 1))) s := fun i x s ↦ by
    dsimp only [f]
    set p_z := IsLocalization.sec S (IsLocalization.mk' L x s)
    have hsec : IsLocalization.mk' L p_z.1 p_z.2 = IsLocalization.mk' L x s :=
      IsLocalization.mk'_sec (M := S) L (IsLocalization.mk' L x s)
    have heq_alg : algebraMap R L (s.1 * p_z.1) = algebraMap R L (p_z.2.1 * x) :=
      (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mp hsec
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists S L).mp heq_alg
    refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
    refine (IsLocalization.eq_iff_exists S L).mpr ⟨t, ?_⟩
    have hpow_eq : (t.1 * s.1) ^ p ^ e * (p_z.1 * p_z.2.1 ^ (p ^ e - 1)) =
        (t.1 * p_z.2.1) ^ p ^ e * (x * s.1 ^ (p ^ e - 1)) := by
      calc (t.1 * s.1) ^ p ^ e * (p_z.1 * p_z.2.1 ^ (p ^ e - 1))
          = (t.1 * s.1) ^ (p ^ e - 1) * p_z.2.1 ^ (p ^ e - 1) * (t.1 * (s.1 * p_z.1)) := by
            rw [hpow_pe (t.1 * s.1)]; ring
        _ = (t.1 * s.1) ^ (p ^ e - 1) * p_z.2.1 ^ (p ^ e - 1) * (t.1 * (p_z.2.1 * x)) := by
            rw [ht]
        _ = (t.1 * p_z.2.1) ^ p ^ e * (x * s.1 ^ (p ^ e - 1)) := by
            rw [hpow_pe (t.1 * p_z.2.1), mul_pow, mul_pow]; ring
    have hσ := congrArg (C.σ i) hpow_eq
    rw [C.map_pow_mul, C.map_pow_mul] at hσ
    change (t : R) * (s.1 * C.σ i (p_z.1 * p_z.2.1 ^ (p ^ e - 1))) =
      (t : R) * (p_z.2.1 * C.σ i (x * s.1 ^ (p ^ e - 1)))
    linear_combination hσ
  { n := C.n
    b := fun i ↦ algebraMap R L (C.b i)
    σ := fun i ↦
      { toFun := f i
        map_zero' := by
          have h0 : (0 : L) = IsLocalization.mk' L 0 (1 : S) :=
            (IsLocalization.mk'_zero (M := S) 1).symm
          rw [h0, hf_mk, zero_mul, map_zero, IsLocalization.mk'_zero]
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨⟨x₁, s₁⟩, hz₁⟩ := IsLocalization.mk'_surjective S z₁
          obtain ⟨⟨x₂, s₂⟩, hz₂⟩ := IsLocalization.mk'_surjective S z₂
          dsimp only at hz₁ hz₂
          rw [← hz₁, ← hz₂, ← IsLocalization.mk'_add, hf_mk, hf_mk, hf_mk,
            ← IsLocalization.mk'_add]
          congr 1
          have hsum : (x₁ * s₂.1 + x₂ * s₁.1) * (s₁ * s₂).1 ^ (p ^ e - 1) =
              s₂.1 ^ p ^ e * (x₁ * s₁.1 ^ (p ^ e - 1)) +
                s₁.1 ^ p ^ e * (x₂ * s₂.1 ^ (p ^ e - 1)) := by
            change (x₁ * s₂.1 + x₂ * s₁.1) * (s₁.1 * s₂.1) ^ (p ^ e - 1) = _
            rw [mul_pow, hpow_pe s₁.1, hpow_pe s₂.1]
            ring
          rw [hsum, map_add, C.map_pow_mul, C.map_pow_mul]
          ring }
    map_pow_mul := fun i z w ↦ by
      obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.mk'_surjective S z
      obtain ⟨⟨y, t⟩, hw⟩ := IsLocalization.mk'_surjective S w
      dsimp only at hz hw
      rw [← hz, ← hw]
      change f i (IsLocalization.mk' L x s ^ p ^ e * IsLocalization.mk' L y t) =
        IsLocalization.mk' L x s * f i (IsLocalization.mk' L y t)
      rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, hf_mk, hf_mk,
        ← IsLocalization.mk'_mul]
      refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
      congr 1
      have hmul : (x ^ p ^ e * y) * (s ^ p ^ e * t).1 ^ (p ^ e - 1) =
          (x * s.1 ^ (p ^ e - 1)) ^ p ^ e * (y * t.1 ^ (p ^ e - 1)) := by
        change (x ^ p ^ e * y) * (s.1 ^ p ^ e * t.1) ^ (p ^ e - 1) = _
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (p ^ e) (p ^ e - 1), pow_mul]
        ring
      rw [hmul, C.map_pow_mul]
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [hpow_pe s.1]
      ring
    sum_pow_mul := fun z ↦ by
      obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.mk'_surjective S z
      dsimp only at hz
      rw [← hz]
      have hterm : ∀ i : Fin C.n,
          (f i (IsLocalization.mk' L x s)) ^ p ^ e * algebraMap R L (C.b i) =
            IsLocalization.mk' L
              ((C.σ i (x * s.1 ^ (p ^ e - 1))) ^ p ^ e * C.b i) (s ^ p ^ e) := fun i ↦ by
        rw [hf_mk, ← IsLocalization.mk'_pow, ← IsLocalization.mk'_one (M := S) L (C.b i),
          ← IsLocalization.mk'_mul, mul_one]
      refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
      have hsum_mk : ∀ (t : Finset (Fin C.n)) (g : Fin C.n → R),
          (∑ i ∈ t, IsLocalization.mk' L (g i) (s ^ p ^ e)) =
            IsLocalization.mk' L (∑ i ∈ t, g i) (s ^ p ^ e) := fun t g ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, IsLocalization.mk'_zero]
        | insert i t hit ih =>
          rw [Finset.sum_insert hit, Finset.sum_insert hit, ih, ← IsLocalization.mk'_add]
          refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
          congr 1
          simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
          ring
      rw [hsum_mk, C.sum_pow_mul]
      refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
      congr 1
      simp only [SubmonoidClass.coe_pow]
      rw [hpow_pe s.1]
      ring }

/-- **Localization compatibility of Frobenius roots**: over a Noetherian commutative ring `R` of
prime characteristic `p` with flat and finite Frobenius, `(I.frobeniusRoot p e).map (algebraMap R
(Localization.Away r)) = (I.map (algebraMap R (Localization.Away r))).frobeniusRoot p e`. -/
theorem map_frobeniusRoot_localizationAway {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) (r : R) (I : Ideal R) :
    (I.frobeniusRoot p e).map (algebraMap R (Localization.Away r)) =
      (I.map (algebraMap R (Localization.Away r))).frobeniusRoot p e := by
  have _ : ExpChar R p := .prime Fact.out
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  have hpow_pe : ∀ z : R, z ^ p ^ e = z ^ (p ^ e - 1) * z := fun z ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
  obtain ⟨C⟩ := exists_cartierSplitting p hflat hfin e
  let L := Localization.Away r
  let S := Submonoid.powers r
  let CL := C.localizationAway hp r
  have halg : ∀ (i : Fin C.n) (y : R),
      CL.σ i (algebraMap R L y) = algebraMap R L (C.σ i y) := fun i y ↦ by
    dsimp only [CL, CartierSplitting.localizationAway]
    set p_z := IsLocalization.sec S (algebraMap R L y)
    have hsec : IsLocalization.mk' L p_z.1 p_z.2 = IsLocalization.mk' L y (1 : S) :=
      (IsLocalization.mk'_sec (M := S) L (algebraMap R L y)).trans
        (IsLocalization.mk'_one (M := S) L y).symm
    have heq_alg : algebraMap R L ((1 : S).1 * p_z.1) = algebraMap R L (p_z.2.1 * y) :=
      (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mp hsec
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists S L).mp heq_alg
    rw [← IsLocalization.mk'_one (M := S) L (C.σ i y)]
    refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
    refine (IsLocalization.eq_iff_exists S L).mpr ⟨t, ?_⟩
    have h1 : (t.1 * 1) ^ p ^ e * (p_z.1 * p_z.2.1 ^ (p ^ e - 1)) =
        (t.1 * p_z.2.1) ^ p ^ e * y := by
      have ht' : t.1 * p_z.1 = t.1 * (p_z.2.1 * y) := by
        simpa [Submonoid.coe_one] using ht
      calc (t.1 * 1) ^ p ^ e * (p_z.1 * p_z.2.1 ^ (p ^ e - 1))
          = t.1 ^ (p ^ e - 1) * p_z.2.1 ^ (p ^ e - 1) * (t.1 * p_z.1) := by
            rw [mul_one, hpow_pe t.1]; ring
        _ = t.1 ^ (p ^ e - 1) * p_z.2.1 ^ (p ^ e - 1) * (t.1 * (p_z.2.1 * y)) := by rw [ht']
        _ = (t.1 * p_z.2.1) ^ p ^ e * y := by
            rw [hpow_pe (t.1 * p_z.2.1), mul_pow]; ring
    have hσ := congrArg (C.σ i) h1
    rw [C.map_pow_mul, C.map_pow_mul] at hσ
    change (t : R) * ((1 : S).1 * C.σ i (p_z.1 * p_z.2.1 ^ (p ^ e - 1))) =
      (t : R) * (p_z.2.1 * C.σ i y)
    simp only [Submonoid.coe_one]
    linear_combination hσ
  have hCL_mk : ∀ (i : Fin C.n) (x : R) (s : S),
      CL.σ i (IsLocalization.mk' L x s) =
        IsLocalization.mk' L (C.σ i (x * s.1 ^ (p ^ e - 1))) s := fun i x s ↦ by
    have hmul : IsLocalization.mk' L x s =
        (IsLocalization.mk' L 1 s) ^ p ^ e * algebraMap R L (x * s.1 ^ (p ^ e - 1)) := by
      rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_one (M := S) L (x * s.1 ^ (p ^ e - 1)),
        ← IsLocalization.mk'_mul]
      refine (IsLocalization.mk'_eq_iff_eq (M := S) (S := L)).mpr ?_
      congr 1
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, Submonoid.coe_one]
      rw [hpow_pe s.1]
      ring
    calc CL.σ i (IsLocalization.mk' L x s)
        = CL.σ i ((IsLocalization.mk' L 1 s) ^ p ^ e * algebraMap R L (x * s.1 ^ (p ^ e - 1))) :=
          congrArg (CL.σ i) hmul
      _ = IsLocalization.mk' L 1 s * CL.σ i (algebraMap R L (x * s.1 ^ (p ^ e - 1))) :=
          CL.map_pow_mul i _ _
      _ = IsLocalization.mk' L (C.σ i (x * s.1 ^ (p ^ e - 1))) s := by
          rw [halg, ← IsLocalization.mk'_one (M := S) L (C.σ i _), ← IsLocalization.mk'_mul,
            one_mul, mul_one]
  rw [C.frobeniusRoot_eq_span, CL.frobeniusRoot_eq_span, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨y, ⟨x, hx, i, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨algebraMap R L x, Ideal.mem_map_of_mem _ hx, i, halg i x⟩
  · rintro _ ⟨z, hz, i, rfl⟩
    obtain ⟨⟨x, s⟩, hzs⟩ := (IsLocalization.mem_map_algebraMap_iff S L).mp hz
    dsimp only at hzs
    have hz_eq : z = IsLocalization.mk' L x.1 s :=
      (IsLocalization.eq_mk'_iff_mul_eq (M := S) (S := L)).mpr hzs
    have hmk_eq : CL.σ i z = IsLocalization.mk' L (C.σ i (x.1 * s.1 ^ (p ^ e - 1))) s := by
      rw [hz_eq]
      exact hCL_mk i x.1 s
    rw [hmk_eq, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨C.σ i (x.1 * s.1 ^ (p ^ e - 1)), ?_, rfl⟩)
    exact ⟨x.1 * s.1 ^ (p ^ e - 1), I.mul_mem_right _ x.2, i, rfl⟩

private lemma add_pow_char_pow_of_cast_eq_zero {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime]
    (hp0 : (p : S) = 0) : ∀ (e : ℕ) (x y : S), (x + y) ^ p ^ e = x ^ p ^ e + y ^ p ^ e
  | 0, x, y => by simp
  | e + 1, x, y => by
    have ih := add_pow_char_pow_of_cast_eq_zero p hp0 e x y
    have h1 : (x ^ p ^ e + y ^ p ^ e) ^ p = (x ^ p ^ e) ^ p + (y ^ p ^ e) ^ p := by
      simpa using (TauCeti.powRingHom S p hp0).map_add (x ^ p ^ e) (y ^ p ^ e)
    rw [pow_succ, pow_mul, ih, h1, ← pow_mul, ← pow_mul]

private noncomputable def CartierSplitting.finiteFieldTensor {p e : ℕ} {k k' R : Type*} [Field k]
    [Finite k] [CharP k p] [Fact p.Prime] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    [CommRing R] [Algebra k R] (C : CartierSplitting p e R) :
    CartierSplitting p e (k' ⊗[k] R) := by
  have _ : ExpChar k p := .prime Fact.out
  have _ : CharP k' p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap k k') n, ← map_zero (algebraMap k k'),
      (algebraMap k k').injective.eq_iff, CharP.cast_eq_zero_iff k p]⟩
  have _ : ExpChar k' p := .prime Fact.out
  have _ : Finite k' := Module.finite_of_finite k
  have hp0 : (p : k' ⊗[k] R) = 0 := by
    rw [← map_natCast (algebraMap k' (k' ⊗[k] R)) p, CharP.cast_eq_zero k' p, map_zero]
  let φk : k →+* k := iterateFrobenius k p e
  let φk' : k' →+* k' := iterateFrobenius k' p e
  let ek : k ≃+* k := RingEquiv.ofBijective φk (Finite.injective_iff_bijective.mp φk.injective)
  let ek' : k' ≃+* k' :=
    RingEquiv.ofBijective φk' (Finite.injective_iff_bijective.mp φk'.injective)
  have hek_apply : ∀ a : k, ek a = a ^ p ^ e := fun _ ↦ rfl
  have hek'_apply : ∀ c : k', ek' c = c ^ p ^ e := fun _ ↦ rfl
  have hcomm_symm : ∀ a : k, ek'.symm (algebraMap k k' a) = algebraMap k k' (ek.symm a) :=
    fun a ↦ ek'.injective <| by
      rw [ek'.apply_symm_apply, hek'_apply, ← map_pow, ← hek_apply, ek.apply_symm_apply]
  let blin (i : Fin C.n) : k' →+ R →+ (k' ⊗[k] R) :=
    AddMonoidHom.mk' (fun c ↦ AddMonoidHom.mk' (fun x ↦ ek'.symm c ⊗ₜ[k] C.σ i x)
      (fun x y ↦ by rw [map_add, TensorProduct.tmul_add]))
      (fun c₁ c₂ ↦ by ext x; simp [map_add, TensorProduct.add_tmul])
  have hmid : ∀ (i : Fin C.n) (a : k) (c : k') (x : R),
      blin i (a • c) x = blin i c (a • x) := fun i a c x ↦ by
    change ek'.symm (a • c) ⊗ₜ[k] C.σ i x = ek'.symm c ⊗ₜ[k] C.σ i (a • x)
    have hac : ek'.symm (a • c) = ek.symm a • ek'.symm c := by
      rw [Algebra.smul_def, map_mul, hcomm_symm, ← Algebra.smul_def]
    have hax : C.σ i (a • x) = ek.symm a • C.σ i x := by
      have ha : a = (ek.symm a) ^ p ^ e := (ek.apply_symm_apply a).symm
      conv_lhs => rw [ha]
      rw [Algebra.smul_def, map_pow, C.map_pow_mul, ← Algebra.smul_def]
    rw [hac, hax, TensorProduct.smul_tmul]
  let τ (i : Fin C.n) : (k' ⊗[k] R) →+ (k' ⊗[k] R) := TensorProduct.liftAddHom (blin i) (hmid i)
  have hτ_tmul : ∀ (i : Fin C.n) (c : k') (x : R),
      τ i (c ⊗ₜ[k] x) = ek'.symm c ⊗ₜ[k] C.σ i x := fun _ _ _ ↦ rfl
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  refine
    { n := C.n
      b := fun i ↦ (1 : k') ⊗ₜ[k] C.b i
      σ := τ
      map_pow_mul := fun i z w ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c₁ x₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ x₂ =>
            rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, hτ_tmul,
              hτ_tmul, Algebra.TensorProduct.tmul_mul_tmul, C.map_pow_mul, map_mul,
              ← hek'_apply c₁, ek'.symm_apply_apply]
          | add w₁ w₂ ihw₁ ihw₂ =>
            rw [mul_add, map_add, ihw₁, ihw₂, map_add, mul_add]
        | add z₁ z₂ ih₁ ih₂ =>
          rw [add_pow_char_pow_of_cast_eq_zero p hp0, add_mul, map_add, ih₁, ih₂, add_mul]
      sum_pow_mul := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          have hterm : ∀ i : Fin C.n,
              (τ i (c ⊗ₜ[k] x)) ^ p ^ e * ((1 : k') ⊗ₜ[k] C.b i) =
                c ⊗ₜ[k] ((C.σ i x) ^ p ^ e * C.b i) := fun i ↦ by
            rw [hτ_tmul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, ← hek'_apply, ek'.apply_symm_apply]
          simp_rw [hterm]
          rw [← TensorProduct.tmul_sum, C.sum_pow_mul]
        | add z₁ z₂ ih₁ ih₂ =>
          have hstep : ∀ i : Fin C.n,
              (τ i (z₁ + z₂)) ^ p ^ e * ((1 : k') ⊗ₜ[k] C.b i) =
                (τ i z₁) ^ p ^ e * ((1 : k') ⊗ₜ[k] C.b i) +
                  (τ i z₂) ^ p ^ e * ((1 : k') ⊗ₜ[k] C.b i) := fun i ↦ by
            rw [map_add, add_pow_char_pow_of_cast_eq_zero p hp0, add_mul]
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, ih₁, ih₂] }

/-- **Finite-field extension base change of Frobenius roots**: for a finite field `k` of prime
characteristic `p`, a finite field extension `k ⊆ k'`, and a Noetherian `k`-algebra `R` with flat
and finite Frobenius, extending an ideal `I ⊆ R` to `k' ⊗[k] R` commutes with `frobeniusRoot`. -/
theorem map_frobeniusRoot_finiteField_tensor {k k' R : Type*} [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (e : ℕ) (I : Ideal R) :
    (I.frobeniusRoot p e).map
        (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom =
      (I.map (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
        ).frobeniusRoot p e := by
  have _ : ExpChar R p := .prime Fact.out
  obtain ⟨C⟩ := exists_cartierSplitting p hflat hfin e
  let CT := C.finiteFieldTensor (k := k) (k' := k')
  let inc : R →+* k' ⊗[k] R :=
    (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := R)).toRingHom
  have hinc_apply : ∀ x : R, inc x = (1 : k') ⊗ₜ[k] x := fun _ ↦ rfl
  have hCT_tmul : ∀ (i : Fin C.n) (c : k') (x : R),
      ∃ c₀ : k', CT.σ i (c ⊗ₜ[k] x) = c₀ ⊗ₜ[k] C.σ i x := fun i c x ↦ by
    dsimp only [CT, CartierSplitting.finiteFieldTensor]
    exact ⟨_, rfl⟩
  have hCT_inc : ∀ (i : Fin C.n) (x : R), CT.σ i (inc x) = inc (C.σ i x) := fun i x ↦ by
    dsimp only [CT, CartierSplitting.finiteFieldTensor, inc]
    change (RingEquiv.ofBijective _ _).symm 1 ⊗ₜ[k] C.σ i x = (1 : k') ⊗ₜ[k] C.σ i x
    rw [map_one]
  rw [C.frobeniusRoot_eq_span, CT.frobeniusRoot_eq_span, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨y, ⟨x, hx, i, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨inc x, Ideal.mem_map_of_mem _ hx, i, hCT_inc i x⟩
  · rintro _ ⟨z, hz, i, rfl⟩
    have hmul : ∀ w ∈ I.map inc, ∀ t : k' ⊗[k] R,
        CT.σ i (t * w) ∈ Ideal.span (inc '' {y | ∃ x ∈ I, ∃ j, C.σ j x = y}) := by
      intro w hw
      rw [Ideal.map] at hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        intro t
        obtain ⟨x, hx, rfl⟩ := h
        induction t using TensorProduct.inductionOn with
        | tmul c r =>
          rw [hinc_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          obtain ⟨c₀, hc₀⟩ := hCT_tmul i c (r * x)
          rw [hc₀]
          have hdecomp : c₀ ⊗ₜ[k] C.σ i (r * x) =
              (c₀ ⊗ₜ[k] (1 : R)) * inc (C.σ i (r * x)) := by
            rw [hinc_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hdecomp]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span ⟨C.σ i (r * x), ⟨r * x, I.mul_mem_left r hx, i, rfl⟩, rfl⟩)
        | add t₁ t₂ iht₁ iht₂ =>
          rw [add_mul, map_add]
          exact add_mem iht₁ iht₂
      | zero =>
        intro t
        rw [mul_zero, map_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ ihu ihv =>
        intro t
        rw [mul_add, map_add]
        exact add_mem (ihu t) (ihv t)
      | smul s u _ ihu =>
        intro t
        change CT.σ i (t * (s * u)) ∈ _
        rw [← mul_assoc]
        exact ihu (t * s)
    have h1 := hmul z hz 1
    rwa [one_mul] at h1

end CartierSplitting

/-! ### 2. Generalized test ideals, $F$-jumping numbers, and $F$-pure thresholds -/

section TestIdeal

/-- The *generalized test ideal* `τ(I^c)` (`c : ℝ`) of an ideal `I : Ideal R` at prime base `p`,
defined constructively following Blickle–Mustață–Smith (2008, Definition 2.9) as
`⨆ e : ℕ+, (I ^ ⌈c * p ^ e⌉₊).frobeniusRoot p e`. -/
noncomputable def testIdeal {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) (c : ℝ) : Ideal R :=
  ⨆ e : ℕ+, (I ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ)

/-- Definitional formula for `Ideal.testIdeal`. -/
theorem testIdeal_def {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) (c : ℝ) :
    I.testIdeal p c = ⨆ e : ℕ+, (I ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ) := by
  rfl

/-- For `c ≤ 0` and `p ≠ 0`, `I.testIdeal p c = ⊤`. -/
theorem testIdeal_of_nonpos {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) (I : Ideal R)
    {c : ℝ} (hc : c ≤ 0) :
    I.testIdeal p c = ⊤ := by
  rw [testIdeal_def, eq_top_iff]
  have h1 : ⌈c * (p : ℝ) ^ ((1 : ℕ+) : ℕ)⌉₊ = 0 :=
    Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
  refine le_trans ?_ (le_iSup (fun e : ℕ+ ↦ (I ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p e) 1)
  rw [h1, pow_zero, Ideal.one_eq_top, frobeniusRoot_top hp]

/-- At `c = 0` (`p ≠ 0`), `I.testIdeal p 0 = ⊤`. -/
@[simp]
theorem testIdeal_zero {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) (I : Ideal R) :
    I.testIdeal p 0 = ⊤ :=
  I.testIdeal_of_nonpos hp le_rfl

/-- For `I = ⊤` (`p ≠ 0`), `(⊤ : Ideal R).testIdeal p c = ⊤`. -/
@[simp]
theorem testIdeal_top {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) (c : ℝ) :
    (⊤ : Ideal R).testIdeal p c = ⊤ := by
  rw [testIdeal_def, eq_top_iff]
  refine le_trans ?_ (le_iSup (fun e : ℕ+ ↦ ((⊤ : Ideal R) ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊
    ).frobeniusRoot p e) 1)
  rw [ ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, frobeniusRoot_top hp]

/-- At `I = ⊥` and `0 < c` (`p ≠ 0`), `(⊥ : Ideal R).testIdeal p c = ⊥`. -/
theorem testIdeal_bot_of_pos {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    (⊥ : Ideal R).testIdeal p c = ⊥ := by
  rw [testIdeal_def, iSup_eq_bot]
  intro e
  have hpos : 0 < c * (p : ℝ) ^ (e : ℕ) :=
    mul_pos hc (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) (e : ℕ))
  have hceil : 1 ≤ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hceil
  rw [hk, add_comm 1 k, pow_succ, Ideal.mul_bot, frobeniusRoot_bot]

/-- `Ideal.testIdeal p I` is antitone in the exponent `c : ℝ`. -/
theorem testIdeal_anti {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) {c₁ c₂ : ℝ}
    (h : c₁ ≤ c₂) :
    I.testIdeal p c₂ ≤ I.testIdeal p c₁ :=
  iSup_mono fun e ↦ frobeniusRoot_mono p (e : ℕ) <|
    Ideal.pow_le_pow_right (Nat.ceil_mono
      (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg p) (e : ℕ))))

/-- `Ideal.testIdeal p · c` is monotone in the ideal argument. -/
theorem testIdeal_mono {R : Type*} [CommSemiring R] (p : ℕ) {I₁ I₂ : Ideal R} (h : I₁ ≤ I₂)
    (c : ℝ) :
    I₁.testIdeal p c ≤ I₂.testIdeal p c :=
  iSup_mono fun e ↦ frobeniusRoot_mono p (e : ℕ) (Ideal.pow_right_mono h _)

/-- **Ideal-power comparison (`eq101` in Mustață Remark 3.5)**: if `h ∈ I ^ d` (`1 ≤ d`), then
`(Ideal.span {h}).testIdeal p (α / d) ≤ I.testIdeal p α` for any `α : ℝ`. -/
theorem testIdeal_span_le_of_mem_pow {R : Type*} [CommSemiring R] (p : ℕ) {I : Ideal R} {h : R}
    {d : ℕ} (hd : 1 ≤ d) (hh : h ∈ I ^ d) (α : ℝ) :
    (Ideal.span {h}).testIdeal p (α / (d : ℝ)) ≤ I.testIdeal p α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine iSup_mono fun e ↦ frobeniusRoot_mono p (e : ℕ) ?_
  have hspan : Ideal.span {h} ≤ I ^ d := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh)
  have hpow₁ : (Ideal.span {h}) ^ ⌈(α / (d : ℝ)) * (p : ℝ) ^ (e : ℕ)⌉₊ ≤
      I ^ (d * ⌈(α / (d : ℝ)) * (p : ℝ) ^ (e : ℕ)⌉₊) := by
    rw [pow_mul]
    exact Ideal.pow_right_mono hspan _
  have hceil : ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ d * ⌈(α / (d : ℝ)) * (p : ℝ) ^ (e : ℕ)⌉₊ := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    calc α * (p : ℝ) ^ (e : ℕ)
        = (d : ℝ) * ((α / (d : ℝ)) * (p : ℝ) ^ (e : ℕ)) := by field_simp
      _ ≤ (d : ℝ) * (⌈(α / (d : ℝ)) * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd_pos.le
  exact hpow₁.trans (Ideal.pow_le_pow_right hceil)

/-- **Monotonicity of the Frobenius-root approximations (BMS1 Lemma 2.8)**: over a Noetherian ring
`R` of prime characteristic `p` with flat and finite Frobenius, for any `c : ℝ`, the sequence
`e ↦ (I ^ ⌈c * p ^ e⌉₊).frobeniusRoot p e` is monotone increasing in `e : ℕ`. -/
theorem frobeniusRoot_pow_ceil_mono {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (c : ℝ) :
    Monotone fun e : ℕ ↦ (I ^ ⌈c * (p : ℝ) ^ e⌉₊).frobeniusRoot p e := by
  refine monotone_nat_of_le_succ fun e ↦ ?_
  have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hceil : ⌈c * (p : ℝ) ^ (e + 1)⌉₊ ≤ ⌈c * (p : ℝ) ^ e⌉₊ * p := by
    refine Nat.ceil_le.mpr ?_
    rw [pow_succ, ← mul_assoc, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hp_pos
  have hinc : (I ^ ⌈c * (p : ℝ) ^ e⌉₊).bracketPow p ≤ I ^ ⌈c * (p : ℝ) ^ (e + 1)⌉₊ := by
    calc (I ^ ⌈c * (p : ℝ) ^ e⌉₊).bracketPow p
        ≤ (I ^ ⌈c * (p : ℝ) ^ e⌉₊) ^ p := Ideal.bracketPow_le_pow _ p
      _ = I ^ (⌈c * (p : ℝ) ^ e⌉₊ * p) := (pow_mul I _ p).symm
      _ ≤ I ^ ⌈c * (p : ℝ) ^ (e + 1)⌉₊ := Ideal.pow_le_pow_right hceil
  calc (I ^ ⌈c * (p : ℝ) ^ e⌉₊).frobeniusRoot p e
      = (((I ^ ⌈c * (p : ℝ) ^ e⌉₊).bracketPow p).frobeniusRoot p 1).frobeniusRoot p e := by
        have hself := frobeniusRoot_bracketPow_eq_self p hflat 1 (I ^ ⌈c * (p : ℝ) ^ e⌉₊)
        rw [pow_one] at hself
        rw [hself]
    _ = ((I ^ ⌈c * (p : ℝ) ^ e⌉₊).bracketPow p).frobeniusRoot p (1 + e) :=
        frobeniusRoot_frobeniusRoot p hflat hfin 1 e _
    _ ≤ (I ^ ⌈c * (p : ℝ) ^ (e + 1)⌉₊).frobeniusRoot p (e + 1) := by
        rw [add_comm 1 e]
        exact frobeniusRoot_mono p (e + 1) hinc

/-- **Noetherian stabilization of test-ideal approximations (BMS1 Lemma 2.8 & Def. 2.9)**: for any
`c : ℝ`, there exists `e₀ : ℕ+` such that `I.testIdeal p c =
(I ^ ⌈c * p ^ e⌉₊).frobeniusRoot p e` for all `e ≥ e₀`. -/
theorem exists_forall_ge_testIdeal_eq {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (c : ℝ) :
    ∃ e₀ : ℕ+, ∀ e : ℕ+, e₀ ≤ e →
      I.testIdeal p c = (I ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ) := by
  have hmono := frobeniusRoot_pow_ceil_mono p hflat hfin I c
  let seq : ℕ →o Ideal R :=
    ⟨fun n ↦ (I ^ ⌈c * (p : ℝ) ^ (n + 1)⌉₊).frobeniusRoot p (n + 1),
      fun a b hab ↦ hmono (Nat.add_le_add_right hab 1)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
  let e₀ : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  refine ⟨e₀, fun e he ↦ le_antisymm (iSup_le fun k ↦ ?_)
    (le_iSup (fun k : ℕ+ ↦ (I ^ ⌈c * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ)) e)⟩
  by_cases hke : k ≤ e
  · exact hmono hke
  · have he₀k : N ≤ (k : ℕ) - 1 := by
      have : N + 1 ≤ (e : ℕ) := he
      have : (e : ℕ) < (k : ℕ) := not_le.mp hke
      omega
    have he₀e : N ≤ (e : ℕ) - 1 := by
      have : N + 1 ≤ (e : ℕ) := he
      omega
    have hk_eq : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.pos
    have he_eq : (e : ℕ) - 1 + 1 = (e : ℕ) := Nat.sub_add_cancel e.pos
    have h1 : seq N =
        (I ^ ⌈c * (p : ℝ) ^ ((k : ℕ) - 1 + 1)⌉₊).frobeniusRoot p ((k : ℕ) - 1 + 1) :=
      hN ((k : ℕ) - 1) he₀k
    have h2 : seq N =
        (I ^ ⌈c * (p : ℝ) ^ ((e : ℕ) - 1 + 1)⌉₊).frobeniusRoot p ((e : ℕ) - 1 + 1) :=
      hN ((e : ℕ) - 1) he₀e
    rw [hk_eq] at h1
    rw [he_eq] at h2
    exact (h1.symm.trans h2).le

/-- **Skoda shift for principal test ideals (BMS1 Prop. 2.25)**: for `g : R` and `1 ≤ α`,
`(Ideal.span {g}).testIdeal p α = Ideal.span {g} * (Ideal.span {g}).testIdeal p (α - 1)`. -/
theorem testIdeal_span_singleton_sub_one {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (g : R) {α : ℝ} (hα : 1 ≤ α) :
    (Ideal.span {g}).testIdeal p α =
      Ideal.span {g} * (Ideal.span {g}).testIdeal p (α - 1) := by
  have hα0 : 0 ≤ α - 1 := sub_nonneg.mpr hα
  rw [testIdeal_def, testIdeal_def, Submodule.mul_iSup]
  refine iSup_congr fun e ↦ ?_
  have hceil : ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ = ⌈(α - 1) * (p : ℝ) ^ (e : ℕ)⌉₊ + p ^ (e : ℕ) := by
    have heq : α * (p : ℝ) ^ (e : ℕ) =
        (α - 1) * (p : ℝ) ^ (e : ℕ) + ((p ^ (e : ℕ) : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact Nat.ceil_add_natCast (mul_nonneg hα0 (by positivity)) (p ^ (e : ℕ))
  rw [hceil, add_comm _ (p ^ (e : ℕ)), pow_add, Ideal.span_singleton_pow,
    ← Ideal.span_singleton_bracketPow, frobeniusRoot_bracketPow_mul p hflat hfin]

/-- **`p`-scaling of test ideals**: for any `c : ℝ`, `(I.testIdeal p (p * c)).frobeniusRoot p 1 =
I.testIdeal p c`. -/
theorem frobeniusRoot_testIdeal_mul_char {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (c : ℝ) :
    (I.testIdeal p ((p : ℝ) * c)).frobeniusRoot p 1 = I.testIdeal p c := by
  rw [testIdeal_def, frobeniusRoot_iSup p hflat hfin 1]
  have hstep : ∀ e : ℕ+,
      ((I ^ ⌈((p : ℝ) * c) * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ)).frobeniusRoot p 1 =
        (I ^ ⌈c * (p : ℝ) ^ ((e : ℕ) + 1)⌉₊).frobeniusRoot p ((e : ℕ) + 1) := fun e ↦ by
    rw [frobeniusRoot_frobeniusRoot p hflat hfin (e : ℕ) 1]
    have hmul : ((p : ℝ) * c) * (p : ℝ) ^ (e : ℕ) = c * (p : ℝ) ^ ((e : ℕ) + 1) := by
      rw [pow_succ]; ring
    rw [hmul]
  simp_rw [hstep]
  refine le_antisymm (iSup_le fun e ↦ ?_) ?_
  · let e1 : ℕ+ := ⟨(e : ℕ) + 1, Nat.succ_pos _⟩
    exact le_iSup (fun k : ℕ+ ↦ (I ^ ⌈c * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ)) e1
  · rw [testIdeal_def]
    refine iSup_le fun k ↦ ?_
    rcases eq_or_ne (k : ℕ) 1 with hk1 | hk_ne
    · have hmono := frobeniusRoot_pow_ceil_mono p hflat hfin I c (by omega : 1 ≤ 2)
      rw [← hk1] at hmono
      exact hmono.trans (le_iSup (fun e : ℕ+ ↦
        (I ^ ⌈c * (p : ℝ) ^ ((e : ℕ) + 1)⌉₊).frobeniusRoot p ((e : ℕ) + 1)) 1)
    · have hk2 : 2 ≤ (k : ℕ) := by have := k.pos; omega
      let e0 : ℕ+ := ⟨(k : ℕ) - 1, by omega⟩
      have he0 : (e0 : ℕ) + 1 = (k : ℕ) := by simp [e0]; omega
      simpa only [he0] using le_iSup (fun e : ℕ+ ↦
        (I ^ ⌈c * (p : ℝ) ^ ((e : ℕ) + 1)⌉₊).frobeniusRoot p ((e : ℕ) + 1)) e0

private lemma right_continuity_core {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (c : ℝ)
    (hvanish : 0 < c ∨ (I : Submodule R R).annihilator = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c' ∈ Set.Icc c (c + δ), I.testIdeal p c' = I.testIdeal p c := by
  have _ : ExpChar R p := .prime Fact.out
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  let K : ℕ →o Ideal R :=
    ⟨fun n ↦ I.testIdeal p (c + 1 / ((n : ℝ) + 1)), fun a b hab ↦ by
      apply I.testIdeal_anti p
      gcongr⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  suffices hle : I.testIdeal p c ≤ K N by
    refine ⟨δ, hδ, fun c' hc' ↦ le_antisymm (I.testIdeal_anti p hc'.1) ?_⟩
    exact hle.trans (I.testIdeal_anti p hc'.2)
  rw [testIdeal_def]
  refine iSup_le fun e ↦ ?_
  let m : ℕ := ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊
  rcases (Nat.le_ceil (c * (p : ℝ) ^ (e : ℕ))).lt_or_eq with hlt | heq
  · let η : ℝ := (m : ℝ) - c * (p : ℝ) ^ (e : ℕ)
    have hη : 0 < η := sub_pos.mpr hlt
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((p : ℝ) ^ (e : ℕ) / η)
    let n : ℕ := max N n₀
    have hnN : N ≤ n := le_max_left N n₀
    have hceil_le : ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ m := by
      refine Nat.ceil_le.mpr ?_
      have hgt : (p : ℝ) ^ (e : ℕ) / η < (n : ℝ) + 1 :=
        lt_of_lt_of_le hn₀ (by exact_mod_cast Nat.le_succ_of_le (le_max_right N n₀))
      have hdiv : (p : ℝ) ^ (e : ℕ) / ((n : ℝ) + 1) ≤ η :=
        ((div_lt_iff₀ hη).mp hgt |> le_of_lt |> fun h ↦ by
          rw [mul_comm] at h; exact (div_le_iff₀ (by positivity)).mpr h)
      calc (c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (e : ℕ)
          = c * (p : ℝ) ^ (e : ℕ) + (p : ℝ) ^ (e : ℕ) / ((n : ℝ) + 1) := by ring
        _ ≤ c * (p : ℝ) ^ (e : ℕ) + η := by linarith
        _ = (m : ℝ) := by dsimp only [η]; ring
    calc (I ^ m).frobeniusRoot p (e : ℕ)
        ≤ (I ^ ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ) :=
          frobeniusRoot_mono p (e : ℕ) (Ideal.pow_le_pow_right hceil_le)
      _ ≤ K n := by
          change _ ≤ I.testIdeal p (c + 1 / ((n : ℝ) + 1))
          rw [testIdeal_def]
          exact le_iSup (fun k : ℕ+ ↦
            (I ^ ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ)) e
      _ = K N := (hN n hnN).symm
  · rw [← le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)]
    let L : Ideal R := (K N).bracketPow (p ^ (e : ℕ))
    intro x hx
    have hstep_k : ∀ k : ℕ, I ≤ (L.colon (Ideal.span {x} : Set R)).bracketPow (p ^ k) := fun k ↦ by
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((p : ℝ) ^ ((e : ℕ) + k))
      let n : ℕ := max N n₀
      have hnN : N ≤ n := le_max_left N n₀
      have hceil_k : ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ ((e : ℕ) + k)⌉₊ ≤ m * p ^ k + 1 := by
        refine Nat.ceil_le.mpr ?_
        have hlt_n : (p : ℝ) ^ ((e : ℕ) + k) < (n : ℝ) + 1 :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast Nat.le_succ_of_le (le_max_right N n₀))
        have hdiv : (p : ℝ) ^ ((e : ℕ) + k) / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr hlt_n.le
        have hcm : c * (p : ℝ) ^ ((e : ℕ) + k) = (m : ℝ) * (p : ℝ) ^ k := by
          rw [pow_add, ← mul_assoc, heq]
        push_cast
        calc (c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ ((e : ℕ) + k)
            = c * (p : ℝ) ^ ((e : ℕ) + k) + (p : ℝ) ^ ((e : ℕ) + k) / ((n : ℝ) + 1) := by ring
          _ ≤ (m : ℝ) * (p : ℝ) ^ k + 1 := by rw [hcm]; linarith
      let ek : ℕ+ := ⟨(e : ℕ) + k, Nat.add_pos_left e.pos k⟩
      have hroot_le : (I ^ (m * p ^ k + 1)).frobeniusRoot p ((e : ℕ) + k) ≤ K N := by
        calc (I ^ (m * p ^ k + 1)).frobeniusRoot p ((e : ℕ) + k)
            ≤ (I ^ ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (ek : ℕ)⌉₊).frobeniusRoot p (ek : ℕ) :=
              frobeniusRoot_mono p _ (Ideal.pow_le_pow_right hceil_k)
          _ ≤ K n := by
              change _ ≤ I.testIdeal p (c + 1 / ((n : ℝ) + 1))
              rw [testIdeal_def]
              exact le_iSup (fun j : ℕ+ ↦
                (I ^ ⌈(c + 1 / ((n : ℝ) + 1)) * (p : ℝ) ^ (j : ℕ)⌉₊).frobeniusRoot p (j : ℕ)) ek
          _ = K N := (hN n hnN).symm
      have hbr_le : I ^ (m * p ^ k + 1) ≤ L.bracketPow (p ^ k) := by
        rw [show L.bracketPow (p ^ k) = (K N).bracketPow (p ^ ((e : ℕ) + k)) from
          Ideal.bracketPow_pow_bracketPow_pow hp0 (K N) (e : ℕ) k]
        exact (le_bracketPow_iff_frobeniusRoot_le p hflat hfin ((e : ℕ) + k)).mpr hroot_le
      have hcolon_eq : (L.colon (Ideal.span {x} : Set R)).bracketPow (p ^ k) =
          (L.bracketPow (p ^ k)).colon (Ideal.span {x ^ p ^ k} : Set R) := by
        have hspan_br : (Ideal.span {x}).frobeniusBracketPow p k = Ideal.span {x ^ p ^ k} := by
          rw [Ideal.frobeniusBracketPow_def, ← Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0,
            Ideal.span_singleton_bracketPow]
        rw [Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0,
          Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0,
          ← Ideal.frobeniusBracketPow_def, ← Ideal.frobeniusBracketPow_def,
          Ideal.colon_frobeniusBracketPow_of_flat hflat L ⟨{x}, by simp⟩ k, hspan_br]
      rw [hcolon_eq]
      intro a ha
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
      have hxpk : x ^ p ^ k ∈ I ^ (m * p ^ k) := by
        rw [pow_mul]
        exact Ideal.pow_mem_pow hx (p ^ k)
      have hxa : a * x ^ p ^ k ∈ I ^ (m * p ^ k + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha hxpk
      exact hbr_le hxa
    let C : Ideal R := L.colon (Ideal.span {x} : Set R)
    by_contra hxL
    have hC_ne : C ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : R) ∈ C := htop ▸ Submodule.mem_top
      dsimp only [C] at h1
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, one_smul] at h1
      exact hxL h1
    obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal C hC_ne
    let _ : M.IsPrime := hM.isPrime
    let RM := Localization.AtPrime M
    have _ : IsNoetherianRing RM := IsLocalization.isNoetherianRing M.primeCompl RM inferInstance
    let mLoc : Ideal RM := M.map (algebraMap R RM)
    have hmLoc_ne_top : mLoc ≠ ⊤ := by
      change M.map (algebraMap R RM) ≠ ⊤
      rw [Localization.AtPrime.map_eq_maximalIdeal]
      exact (IsLocalRing.maximalIdeal.isMaximal RM).ne_top
    have hI_pow : ∀ d : ℕ, I ≤ M ^ d := fun d ↦ by
      rcases d with _ | d
      · simp
      · have hd_le : d + 1 ≤ p ^ (d + 1) :=
          (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
        exact (hstep_k (d + 1)).trans <|
          (C.bracketPow_le_pow (p ^ (d + 1))).trans <|
            (Ideal.pow_le_pow_right hd_le).trans (Ideal.pow_right_mono hCM (d + 1))
    have hI_bot : I.map (algebraMap R RM) = ⊥ := by
      rw [← le_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing mLoc hmLoc_ne_top, le_iInf_iff]
      intro d
      rw [← Ideal.map_pow]
      exact Ideal.map_mono (hI_pow d)
    rcases hvanish with hc_pos | hann
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hm_ne : m ≠ 0 := by
        have hpos : 0 < (m : ℝ) := heq ▸ mul_pos hc_pos (pow_pos hp_pos (e : ℕ))
        have : 0 < m := by exact_mod_cast hpos
        omega
      have hxI : x ∈ I := Ideal.pow_le_self hm_ne hx
      have hx0 : algebraMap R RM x = 0 := by
        have hx_mem : algebraMap R RM x ∈ I.map (algebraMap R RM) := Ideal.mem_map_of_mem _ hxI
        rwa [hI_bot, Ideal.mem_bot] at hx_mem
      obtain ⟨s, hsx0⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl RM x).mp hx0
      have hsC : s.1 ∈ C := by
        dsimp only [C]
        rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, hsx0]
        exact L.zero_mem
      exact s.2 (hCM hsC)
    · obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
      have hkill : ∀ g : G, ∃ s : M.primeCompl, s.1 * g.1 = 0 := fun g ↦ by
        have hg0 : algebraMap R RM g.1 = 0 := by
          have hg_mem : algebraMap R RM g.1 ∈ I.map (algebraMap R RM) :=
            Ideal.mem_map_of_mem _ (hG ▸ Submodule.subset_span g.2)
          rwa [hI_bot, Ideal.mem_bot] at hg_mem
        exact (IsLocalization.map_eq_zero_iff M.primeCompl RM g.1).mp hg0
      classical
      choose s hs using hkill
      let S_prod : M.primeCompl := Finset.univ.prod s
      have hS_ann : S_prod.1 ∈ (I : Submodule R R).annihilator := by
        rw [Submodule.mem_annihilator]
        change ∀ y ∈ (I : Submodule R R), S_prod.1 • y = 0
        rw [← hG]
        intro y hy
        induction hy using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (⟨g, hg⟩ : G))
          change S_prod.1 * g = 0
          have hval : S_prod.1 = (s ⟨g, hg⟩).1 * t.1 := by
            simpa only [Submonoid.coe_mul] using congrArg Subtype.val ht
          rw [hval, mul_right_comm, hs ⟨g, hg⟩, zero_mul]
        | zero => simp
        | add u v _ _ ihu ihv => rw [smul_add, ihu, ihv, add_zero]
        | smul r u _ ihu =>
          change S_prod.1 * (r * u) = 0
          rw [mul_left_comm]
          change r * (S_prod.1 • u) = 0
          rw [ihu, mul_zero]
      rw [hann, Submodule.mem_bot] at hS_ann
      exact S_prod.2 (hS_ann ▸ M.zero_mem)

/-- **Right-continuity of generalized test ideals for `0 < c` (BMS1 Prop. 2.14)**: for every ideal
`I` and every `c > 0`, `I.testIdeal p c' = I.testIdeal p c` on `[c, c + δ]` for some `δ > 0`. -/
theorem exists_gt_testIdeal_eq_of_pos {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c' ∈ Set.Icc c (c + δ), I.testIdeal p c' = I.testIdeal p c :=
  right_continuity_core p hflat hfin I c (Or.inl hc)

/-- **Right-continuity at `c = 0` for faithful ideals (BMS1 Prop. 2.14)**: if
`(I : Submodule R R).annihilator = ⊥`, there exists `δ > 0` such that `I.testIdeal p c' = ⊤` for
all `c' ≤ δ`. -/
theorem exists_gt_testIdeal_zero_eq_top {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    {I : Ideal R} (hann : (I : Submodule R R).annihilator = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c' : ℝ, c' ≤ δ → I.testIdeal p c' = ⊤ := by
  obtain ⟨δ, hδ, hEq⟩ := right_continuity_core p hflat hfin I 0 (Or.inr hann)
  refine ⟨δ, hδ, fun c' hc' ↦ ?_⟩
  by_cases hc0 : c' ≤ 0
  · exact I.testIdeal_of_nonpos (Fact.out : p.Prime).ne_zero hc0
  · have hmem : c' ∈ Set.Icc (0 : ℝ) (0 + δ) := ⟨le_of_not_ge hc0, by linarith⟩
    exact (hEq c' hmem).trans (I.testIdeal_zero (Fact.out : p.Prime).ne_zero)

/-- Predicate stating that `c : ℝ` is an *$F$-jumping number* of `I : Ideal R` at prime `p`
(`0 < c` and `I.testIdeal p c' ≠ I.testIdeal p c` for all `0 ≤ c' < c`). -/
def IsFJumpingNumber {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) (c : ℝ) : Prop :=
  0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → I.testIdeal p c' ≠ I.testIdeal p c

/-- Definitional unfolding of `Ideal.IsFJumpingNumber`. -/
theorem isFJumpingNumber_def {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) (c : ℝ) :
    I.IsFJumpingNumber p c =
      (0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → I.testIdeal p c' ≠ I.testIdeal p c) :=
  rfl

/-- Equivalence for `Ideal.IsFJumpingNumber`. -/
theorem isFJumpingNumber_iff {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) (c : ℝ) :
    I.IsFJumpingNumber p c ↔
      0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → I.testIdeal p c' ≠ I.testIdeal p c :=
  Iff.rfl

/-- The set of *$F$-jumping numbers* `{c > 0 | ∀ c' ∈ [0, c), τ(I^{c'}) ≠ τ(I^c)}` of `I : Ideal R`.
-/
def fJumpingNumbers {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) : Set ℝ :=
  {c : ℝ | I.IsFJumpingNumber p c}

/-- Definitional unfolding of `Ideal.fJumpingNumbers`. -/
theorem fJumpingNumbers_def {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) :
    I.fJumpingNumbers p = {c : ℝ | I.IsFJumpingNumber p c} :=
  rfl

/-- Membership characterization for `Ideal.fJumpingNumbers`. -/
@[simp]
theorem mem_fJumpingNumbers_iff {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) {c : ℝ} :
    c ∈ I.fJumpingNumbers p ↔ I.IsFJumpingNumber p c :=
  Iff.rfl

/-- The *$F$-pure threshold* `fpt(I)` of `I : Ideal R` at prime `p`, defined as the infimum of
`I.fJumpingNumbers p`. -/
noncomputable def fPureThreshold {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) : ℝ :=
  sInf (I.fJumpingNumbers p)

/-- Definitional formula for `Ideal.fPureThreshold`. -/
theorem fPureThreshold_def {R : Type*} [CommSemiring R] (p : ℕ) (I : Ideal R) :
    I.fPureThreshold p = sInf (I.fJumpingNumbers p) :=
  rfl

/-- **Equivalence of $F$-jumping numbers and positive $F$-thresholds (BMS1 Cor. 2.30)**: over a
Noetherian regular ring `R` of prime characteristic `p` with finite Frobenius, for any non-zero-
divisor `g ∈ nonZeroDivisors R`, `c` is an $F$-jumping number of `Ideal.span {g}` iff `c =
fThreshold p g J` for some proper ideal `J ≠ ⊤` with `g ∈ J.radical`. -/
theorem mem_fJumpingNumbers_span_singleton_iff_exists_fThreshold {R : Type*} [CommRing R]
    [IsRegularRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hfin : (frobenius R p).Finite) {g : R} (hg_nzd : g ∈ nonZeroDivisors R) (c : ℝ) :
    c ∈ (Ideal.span {g}).fJumpingNumbers p ↔
      ∃ J : Ideal R, J ≠ ⊤ ∧ g ∈ J.radical ∧ fThreshold p g J = c := by
  have hflat : (frobenius R p).Flat := TauCeti.IsRegularRing.flat_frobenius p
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨fun ⟨hc_pos, hjump⟩ ↦ ?_, fun ⟨J, hJ_ne, hg_rad, hEq⟩ ↦ ?_⟩
  · let J : Ideal R := (Ideal.span {g}).testIdeal p c
    have hJ_ne : J ≠ ⊤ := fun htop ↦
      hjump 0 le_rfl hc_pos (((Ideal.span {g}).testIdeal_zero hp_ne).trans htop.symm)
    have hg_rad : g ∈ J.radical := by
      let m : ℕ := ⌈c * (p : ℝ) ^ (1 : ℕ)⌉₊
      refine ⟨m, ?_⟩
      have hm_br : (Ideal.span {g}) ^ m ≤ J.bracketPow (p ^ 1) := by
        refine (le_bracketPow_iff_frobeniusRoot_le p hflat hfin 1).mpr ?_
        change _ ≤ (Ideal.span {g}).testIdeal p c
        rw [testIdeal_def]
        exact le_iSup (fun e : ℕ+ ↦
          ((Ideal.span {g}) ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊).frobeniusRoot p (e : ℕ)) 1
      have hgm : g ^ m ∈ (Ideal.span {g}) ^ m :=
        Ideal.pow_mem_pow (Ideal.mem_span_singleton_self g) m
      exact J.bracketPow_le (pow_ne_zero 1 hp_ne) (hm_br hgm)
    refine ⟨J, hJ_ne, hg_rad, le_antisymm ?_ ?_⟩
    · rw [fThreshold_def]
      refine ciSup_le fun e ↦ ?_
      have hm_br : (Ideal.span {g}) ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ J.bracketPow (p ^ (e : ℕ)) := by
        refine (le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)).mpr ?_
        change _ ≤ (Ideal.span {g}).testIdeal p c
        rw [testIdeal_def]
        exact le_iSup (fun k : ℕ+ ↦
          ((Ideal.span {g}) ^ ⌈c * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ)) e
      have hgm : g ^ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ ∈ J.bracketPow (p ^ (e : ℕ)) :=
        hm_br (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self g) _)
      have hnu_lt : nuThreshold p g J (e : ℕ) < ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ :=
        (nuThreshold_lt_iff p hJ_ne hg_rad (e : ℕ) _).mpr hgm
      have hnu_le : nuThreshold p g J (e : ℕ) + 1 ≤ ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ := hnu_lt
      have hlt_real : (⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) < c * (p : ℝ) ^ (e : ℕ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (by positivity))
      have hnu_real : (nuThreshold p g J (e : ℕ) : ℝ) ≤ c * (p : ℝ) ^ (e : ℕ) := by
        have h1 : (nuThreshold p g J (e : ℕ) : ℝ) + 1 ≤ (⌈c * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) := by
          exact_mod_cast hnu_le
        linarith
      exact (div_le_iff₀ (pow_pos hp_pos (e : ℕ))).mpr hnu_real
    · by_contra hgt
      have hlt_c : fThreshold p g J < c := not_le.mp hgt
      have hc'_nonneg : 0 ≤ fThreshold p g J := fThreshold_nonneg p g J
      have hle_J : (Ideal.span {g}).testIdeal p (fThreshold p g J) ≤ J := by
        rw [testIdeal_def]
        refine iSup_le fun e ↦ (le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)).mp ?_
        have hnu_eq := nuThreshold_add_one_eq_ceil_fThreshold_mul p hJ_ne hg_rad hg_nzd (e : ℕ)
        have hceil_eq :
            ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ = nuThreshold p g J (e : ℕ) + 1 := by
          have hz : (⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ : ℤ) =
              ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉ :=
            Int.natCast_ceil_eq_ceil (mul_nonneg hc'_nonneg (by positivity))
          exact_mod_cast hz.trans hnu_eq.symm
        rw [hceil_eq, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
        exact pow_nuThreshold_succ_mem p hg_rad (e : ℕ)
      exact hjump _ hc'_nonneg hlt_c
        (le_antisymm ((Ideal.span {g}).testIdeal_anti p hlt_c.le) hle_J |>.symm)
  · subst hEq
    have hc_pos : 0 < fThreshold p g J :=
      lt_of_le_of_lt (by positivity) (nuThreshold_div_lt_fThreshold p hJ_ne hg_rad hg_nzd 1)
    refine ⟨hc_pos, fun c' hc'_nonneg hc'_lt hEq_test ↦ ?_⟩
    have hle_J : (Ideal.span {g}).testIdeal p (fThreshold p g J) ≤ J := by
      rw [testIdeal_def]
      refine iSup_le fun e ↦ (le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)).mp ?_
      have hnu_eq := nuThreshold_add_one_eq_ceil_fThreshold_mul p hJ_ne hg_rad hg_nzd (e : ℕ)
      have hceil_eq : ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ = nuThreshold p g J (e : ℕ) + 1 := by
        have hz : (⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ : ℤ) =
            ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉ :=
          Int.natCast_ceil_eq_ceil (mul_nonneg hc_pos.le (by positivity))
        exact_mod_cast hz.trans hnu_eq.symm
      rw [hceil_eq, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      exact pow_nuThreshold_succ_mem p hg_rad (e : ℕ)
    have hgap : 0 < fThreshold p g J - c' := sub_pos.mpr hc'_lt
    have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    obtain ⟨e₀, he₀_nat⟩ := exists_nat_gt (1 / (fThreshold p g J - c'))
    have he₀ : 1 / (fThreshold p g J - c') < (p : ℝ) ^ e₀ :=
      he₀_nat.trans (by exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    let e : ℕ+ := ⟨e₀ + 1, Nat.succ_pos e₀⟩
    have hpe_gt : 1 < (fThreshold p g J - c') * (p : ℝ) ^ (e : ℕ) := by
      have hpow_le : (p : ℝ) ^ e₀ ≤ (p : ℝ) ^ (e : ℕ) :=
        pow_le_pow_right₀ hp_gt.le (Nat.le_succ e₀)
      have hgt' : 1 / (fThreshold p g J - c') < (p : ℝ) ^ (e : ℕ) := lt_of_lt_of_le he₀ hpow_le
      have h1 := (div_lt_iff₀ hgap).mp hgt'
      linarith
    have hceil_le_nu : ⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ nuThreshold p g J (e : ℕ) := by
      have hnu_eq := nuThreshold_add_one_eq_ceil_fThreshold_mul p hJ_ne hg_rad hg_nzd (e : ℕ)
      have hceil_f : ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ = nuThreshold p g J (e : ℕ) + 1 := by
        have hz : (⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ : ℤ) =
            ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉ :=
          Int.natCast_ceil_eq_ceil (mul_nonneg hc_pos.le (by positivity))
        exact_mod_cast hz.trans hnu_eq.symm
      have hceil_lt : ⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ + 1 ≤ ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ := by
        have hlt1 : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) < c' * (p : ℝ) ^ (e : ℕ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hc'_nonneg (by positivity))
        have hlt2 : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) < fThreshold p g J * (p : ℝ) ^ (e : ℕ) := by
          linarith
        have hle_ceil : (⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) <
            (⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) :=
          lt_of_lt_of_le hlt2 (Nat.le_ceil _)
        have hnat_lt : ⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ < ⌈fThreshold p g J * (p : ℝ) ^ (e : ℕ)⌉₊ := by
          exact_mod_cast hle_ceil
        omega
      omega
    have hc'_le_J : (Ideal.span {g}).testIdeal p c' ≤ J := hEq_test ▸ hle_J
    have hbr : (Ideal.span {g}) ^ ⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ ≤ J.bracketPow (p ^ (e : ℕ)) := by
      rw [le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)]
      exact (le_iSup (fun k : ℕ+ ↦
        ((Ideal.span {g}) ^ ⌈c' * (p : ℝ) ^ (k : ℕ)⌉₊).frobeniusRoot p (k : ℕ)) e).trans hc'_le_J
    have hg_mem : g ^ ⌈c' * (p : ℝ) ^ (e : ℕ)⌉₊ ∈ J.bracketPow (p ^ (e : ℕ)) :=
      hbr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self g) _)
    exact ((le_nuThreshold_iff p hJ_ne hg_rad (e : ℕ) _).mp hceil_le_nu) hg_mem

/-- **`p`-scaling of $F$-jumping numbers (BMS1 Prop. 3.4(1))**: if `c ∈ I.fJumpingNumbers p`, then
`(p : ℝ) * c ∈ I.fJumpingNumbers p`. -/
theorem mul_char_mem_fJumpingNumbers {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    {I : Ideal R} {c : ℝ} (hc : c ∈ I.fJumpingNumbers p) :
    (p : ℝ) * c ∈ I.fJumpingNumbers p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨mul_pos hp_pos hc.1, fun u hu_nonneg hu_lt hEq ↦ ?_⟩
  let c' : ℝ := u / (p : ℝ)
  have hc'_nonneg : 0 ≤ c' := div_nonneg hu_nonneg hp_pos.le
  have hc'_lt : c' < c := (div_lt_iff₀ hp_pos).mpr (by linarith)
  have hpc' : (p : ℝ) * c' = u := mul_div_cancel₀ u hp_pos.ne'
  have heq_root := congrArg (Ideal.frobeniusRoot p 1) hEq
  rw [← hpc', frobeniusRoot_testIdeal_mul_char p hflat hfin I c',
    frobeniusRoot_testIdeal_mul_char p hflat hfin I c] at heq_root
  exact hc.2 c' hc'_nonneg hc'_lt heq_root

/-- Iterated `p^e`-scaling of $F$-jumping numbers: if `c ∈ I.fJumpingNumbers p`, then
`(p : ℝ) ^ e * c ∈ I.fJumpingNumbers p`. -/
theorem pow_char_mul_mem_fJumpingNumbers {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    {I : Ideal R} {c : ℝ} (hc : c ∈ I.fJumpingNumbers p) :
    ∀ e : ℕ, (p : ℝ) ^ e * c ∈ I.fJumpingNumbers p
  | 0 => by simpa using hc
  | e + 1 => by
    rw [pow_succ', mul_assoc]
    exact mul_char_mem_fJumpingNumbers p hflat hfin
      (pow_char_mul_mem_fJumpingNumbers p hflat hfin hc e)

private lemma span_singleton_mul_injective {R : Type*} [CommRing R] {g : R}
    (hg : g ∈ nonZeroDivisors R) {J₁ J₂ : Ideal R}
    (h : Ideal.span {g} * J₁ = Ideal.span {g} * J₂) : J₁ = J₂ := by
  have hsub : ∀ {A B : Ideal R}, Ideal.span {g} * A ≤ Ideal.span {g} * B → A ≤ B := by
    intro A B hle x hx
    have hgx : g * x ∈ Ideal.span {g} * B :=
      hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hx)
    have hmem : ∀ z ∈ Ideal.span {g} * B, ∃ y ∈ B, z = g * y := fun z hz ↦ by
      refine Submodule.mul_induction_on hz (fun u hu b hb ↦ ?_)
        (fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦ ?_)
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
        exact ⟨r * b, B.mul_mem_left r hb, by ring⟩
      · exact ⟨y₁ + y₂, B.add_mem hy₁ hy₂, by rw [h₁, h₂, mul_add]⟩
    obtain ⟨y, hyB, hgy⟩ := hmem (g * x) hgx
    have hdiff : g * (x - y) = 0 := by linear_combination hgy
    have hxy : x = y := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hg).1 _ hdiff)
    exact hxy ▸ hyB
  exact le_antisymm (hsub h.le) (hsub h.ge)

/-- **Integer shift of principal $F$-jumping numbers (BMS1 Prop. 2.25)**: for `g ∈
nonZeroDivisors R` and `1 < c`, `c ∈ (Ideal.span {g}).fJumpingNumbers p ↔ c - 1 ∈
(Ideal.span {g}).fJumpingNumbers p`. -/
theorem mem_fJumpingNumbers_span_singleton_sub_one_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) {g : R} (hg : g ∈ nonZeroDivisors R) {c : ℝ} (hc : 1 < c) :
    c ∈ (Ideal.span {g}).fJumpingNumbers p ↔ c - 1 ∈ (Ideal.span {g}).fJumpingNumbers p := by
  refine ⟨fun ⟨_, hjump⟩ ↦ ⟨sub_pos.mpr hc, fun u hu₀ hu_lt hEq ↦ ?_⟩,
    fun ⟨_, hjump⟩ ↦ ⟨by linarith, fun c' hc'₀ hc'_lt hEq ↦ ?_⟩⟩
  · have hu1 : 1 ≤ u + 1 := by linarith
    have hc1 : 1 ≤ c := hc.le
    have hEq' : (Ideal.span {g}).testIdeal p (u + 1) = (Ideal.span {g}).testIdeal p c := by
      rw [testIdeal_span_singleton_sub_one p hflat hfin g hu1,
        testIdeal_span_singleton_sub_one p hflat hfin g hc1, add_sub_cancel_right, hEq]
    exact hjump (u + 1) (by linarith) (by linarith) hEq'
  · let c₁ : ℝ := max c' 1
    have hc₁_ge1 : 1 ≤ c₁ := le_max_right c' 1
    have hc₁_lt : c₁ < c := max_lt hc'_lt hc
    have hEq₁ : (Ideal.span {g}).testIdeal p c₁ = (Ideal.span {g}).testIdeal p c :=
      le_antisymm (((Ideal.span {g}).testIdeal_anti p (le_max_left c' 1)).trans hEq.le)
        ((Ideal.span {g}).testIdeal_anti p hc₁_lt.le)
    rw [testIdeal_span_singleton_sub_one p hflat hfin g hc₁_ge1,
      testIdeal_span_singleton_sub_one p hflat hfin g hc.le] at hEq₁
    exact hjump (c₁ - 1) (sub_nonneg.mpr hc₁_ge1) (by linarith)
      (span_singleton_mul_injective hg hEq₁)

end TestIdeal

end Ideal

end

