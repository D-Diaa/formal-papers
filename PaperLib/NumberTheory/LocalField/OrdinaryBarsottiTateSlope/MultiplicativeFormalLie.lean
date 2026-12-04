module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleSplit
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CotangentLie
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FormalLieDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
import TauCeti.RingTheory.Henselian.Basic

/-!
# Formal Lie Algebra of Multiplicative and Etale Barsotti-Tate Groups

This module computes the level-wise cotangent spaces, inverse-limit formal cotangent spaces, and
formal Lie algebras of multiplicative Barsotti-Tate groups `μ_{p^∞}^d` over `p`-adically complete
commutative rings and of étale Barsotti-Tate groups over arbitrary commutative rings, together with
adic completeness transfer criteria for ideals in complete Noetherian local rings and `ℤ_[p]`.

## Main definitions

- `PaperLib.BarsottiTate.cotangentSpaceMultiplicativeEquiv`: canonical `R`-linear isomorphism
  `ω_{μ_{p^n}^d} ≃ₗ[R] (Fin d → R ⧸ (p^n))` compatible with the transition inclusions
  `μ_{p^n}^d ↪ μ_{p^{n+1}}^d` over any commutative ring `R`.
- `PaperLib.BarsottiTate.formalCotangentMultiplicativeEquiv`: `R`-linear isomorphism
  `ω_{μ_{p^∞}^d} ≃ₗ[R] (Fin d → R)` over any `p`-adically complete commutative ring `R`.
- `PaperLib.BarsottiTate.formalLieAlgebraMultiplicativeEquiv`: `R`-linear isomorphism
  `Lie(μ_{p^∞}^d) ≃ₗ[R] (Fin d → R)` over any `p`-adically complete commutative ring `R`.

## Main results

- `PaperLib.BarsottiTate.isAdicComplete_of_le_maximalIdeal` and
  `PaperLib.BarsottiTate.isAdicComplete_span_p_of_charP_residueField`: every ideal contained in
  the maximal ideal of a complete Noetherian local ring (in particular `(p)` when the residue field
  has characteristic `p`) is adically complete.
- `PaperLib.BarsottiTate.isAdicComplete_maximalIdeal_padicInt`,
  `PaperLib.BarsottiTate.isAdicComplete_span_p_padicInt`, and
  `PaperLib.BarsottiTate.henselianLocalRing_padicInt`: completeness and Henselianity of `ℤ_[p]`.
- `PaperLib.BarsottiTate.cotangentSpaceMultiplicativeEquiv_incl`: compatibility of
  `cotangentSpaceMultiplicativeEquiv` with the coordinatewise quotient reduction
  `R ⧸ (p^{n+1}) → R ⧸ (p^n)`.
- `PaperLib.BarsottiTate.formalCotangent_free_multiplicativeBT`,
  `PaperLib.BarsottiTate.formalCotangent_finrank_multiplicativeBT`,
  `PaperLib.BarsottiTate.formalLieAlgebra_free_multiplicativeBT`,
  `PaperLib.BarsottiTate.formalLieAlgebra_projective_multiplicativeBT`,
  `PaperLib.BarsottiTate.formalLieAlgebra_finrank_multiplicativeBT`, and their isomorphism transport
  variants (`formalLieAlgebra_free_of_iso_multiplicativeBT`,
  `formalLieAlgebra_projective_of_iso_multiplicativeBT`,
  `formalLieAlgebra_finrank_of_iso_multiplicativeBT`).
- `PaperLib.BarsottiTate.subsingleton_formalCotangent_of_isEtale`,
  `PaperLib.BarsottiTate.subsingleton_formalLieAlgebra_of_isEtale`,
  `PaperLib.BarsottiTate.formalLieAlgebra_free_of_isEtale`,
  `PaperLib.BarsottiTate.formalLieAlgebra_projective_of_isEtale`, and
  `PaperLib.BarsottiTate.formalLieAlgebra_finrank_of_isEtale`: vanishing, freeness, projectivity,
  and rank `0` of the formal Lie algebra of any étale Barsotti-Tate group.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

public section

namespace PaperLib.BarsottiTate

/-! ## Section 1: Adic Completeness in Complete Noetherian Local Rings and `ℤ_[p]` -/

section AdicCompleteness

private lemma smul_top_eq_self {R : Type u} [CommRing R] (J : Ideal R) :
    (J • (⊤ : Submodule R R) : Submodule R R) = J := by
  rw [smul_eq_mul, Ideal.mul_top]

/-- In a complete Noetherian local ring `R`, every ideal `I` contained in the maximal ideal is
adically complete: `R` is both `I`-adically Hausdorff and `I`-adically precomplete. -/
theorem isAdicComplete_of_le_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) :
    IsAdicComplete I R := by
  have hHaus : IsHausdorff I R := by
    refine ⟨fun x hx ↦
      IsHausdorff.haus (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal R) R) x fun n ↦ ?_⟩
    exact SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono hI n)) (hx n)
  have hPrec : IsPrecomplete I R := by
    refine ⟨fun f hf ↦ ?_⟩
    have hf_max : ∀ {m n}, m ≤ n →
        f m ≡ f n [SMOD ((IsLocalRing.maximalIdeal R) ^ m • ⊤ : Submodule R R)] :=
      fun hmn ↦ SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono hI _)) (hf hmn)
    obtain ⟨L, hL⟩ :=
      IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal R) R) hf_max
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_top_eq_self]
    have hfin : Module.Finite R (R ⧸ I ^ n) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (I ^ n)).toLinearMap
        Ideal.Quotient.mk_surjective
    have hHausQ : IsHausdorff (IsLocalRing.maximalIdeal R) (R ⧸ I ^ n) := inferInstance
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hHausQ.haus
    intro k
    let j := max n k
    have hnj : n ≤ j := le_max_left n k
    have hkj : k ≤ j := le_max_right n k
    have hfnj : f n - f j ∈ I ^ n := by
      have h1 := SModEq.sub_mem.mp (hf hnj)
      rwa [smul_top_eq_self] at h1
    have hfjL : f j - L ∈ (IsLocalRing.maximalIdeal R) ^ k := by
      have h1 := SModEq.sub_mem.mp (hL j)
      rw [smul_top_eq_self] at h1
      exact Ideal.pow_le_pow_right hkj h1
    have hsplit : Ideal.Quotient.mk (I ^ n) (f n - L) = Ideal.Quotient.mk (I ^ n) (f j - L) := by
      have : f n - L = (f n - f j) + (f j - L) := by ring
      rw [this, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hfnj, zero_add]
    rw [hsplit, SModEq.zero]
    have hsmul : Ideal.Quotient.mk (I ^ n) (f j - L) =
        (f j - L) • Ideal.Quotient.mk (I ^ n) (1 : R) := by
      change Ideal.Quotient.mk (I ^ n) (f j - L) =
        Ideal.Quotient.mk (I ^ n) (f j - L) * Ideal.Quotient.mk (I ^ n) 1
      rw [map_one, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem_smul hfjL Submodule.mem_top
  exact ⟨⟩

/-- In a complete Noetherian local ring `R` whose residue field has characteristic `p`, `R` is
`(p)`-adically complete. -/
theorem isAdicComplete_span_p_of_charP_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (p : ℕ) [CharP (IsLocalRing.ResidueField R) p] :
    IsAdicComplete (Ideal.span {(p : R)}) R := by
  apply isAdicComplete_of_le_maximalIdeal
  rw [Ideal.span_singleton_le_iff_mem, ← IsLocalRing.ker_residue, RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero (IsLocalRing.ResidueField R) p

/-- The ring of `p`-adic integers `ℤ_[p]` is adically complete with respect to its maximal ideal. -/
theorem isAdicComplete_maximalIdeal_padicInt (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] :=
  inferInstance

/-- The ring of `p`-adic integers `ℤ_[p]` is `(p)`-adically complete. -/
theorem isAdicComplete_span_p_padicInt (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact isAdicComplete_maximalIdeal_padicInt p

/-- The ring of `p`-adic integers `ℤ_[p]` is a Henselian local ring. -/
theorem henselianLocalRing_padicInt (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing ℤ_[p] :=
  TauCeti.IsAdicComplete.henselianLocalRing ℤ_[p]

end AdicCompleteness

/-! ## Section 2: Cotangent Space of `μ_{p^n}^d` and Transition Inclusion Compatibility -/

section CotangentMultiplicative

variable {R : Type u} [CommRing R]

private lemma counit_single_monoidAlgebra {G : Type u} [Monoid G] (g : G) (r : R) :
    Coalgebra.counit (R := R) (MonoidAlgebra.single g r) = r := by
  have hgl := MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) g
  have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, hgl.counit_eq_one, smul_eq_mul, mul_one]

private lemma cotangentMap_single_mul {G : Type u} [CommGroup G] (g h : G) :
    TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single (g * h) 1) =
      TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g 1) +
        TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single h 1) := by
  have hmul : MonoidAlgebra.single (g * h) (1 : R) =
      MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [hmul, TauCeti.Bialgebra.cotangentMap_mul, counit_single_monoidAlgebra,
    counit_single_monoidAlgebra, one_smul, one_smul, add_comm]

private lemma cotangentMap_single_pow {G : Type u} [CommGroup G] (g : G) (k : ℕ) :
    TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single (g ^ k) 1) =
      k • TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g 1) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_smul]
    exact TauCeti.Bialgebra.cotangentMap_one R (MonoidAlgebra R G)
  | succ k ih =>
    rw [pow_succ, cotangentMap_single_mul, ih, succ_nsmul]

private lemma cotangentMap_single_prod {G : Type u} [CommGroup G] {ι : Type*}
    (s : Finset ι) (f : ι → G) :
    TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G)
        (MonoidAlgebra.single (∏ i ∈ s, f i) 1) =
      ∑ i ∈ s, TauCeti.Bialgebra.cotangentMap R (MonoidAlgebra R G)
        (MonoidAlgebra.single (f i) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact TauCeti.Bialgebra.cotangentMap_one R (MonoidAlgebra R G)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, cotangentMap_single_mul, ih]

private lemma mk_zmod_val_add {m : ℕ} [NeZero m] (a b : ZMod m) :
    Ideal.Quotient.mk (Ideal.span {(m : R)}) (((a + b).val : ℕ) : R) =
      Ideal.Quotient.mk (Ideal.span {(m : R)}) ((a.val : ℕ) : R) +
        Ideal.Quotient.mk (Ideal.span {(m : R)}) ((b.val : ℕ) : R) := by
  rw [← map_add, ← Nat.cast_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hmod : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
  have hdiv : m * ((a.val + b.val) / m) + (a.val + b.val) % m = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) m
  refine ⟨-(((a.val + b.val) / m : ℕ) : R), ?_⟩
  have hcast : ((m * ((a.val + b.val) / m) + (a + b).val : ℕ) : R) =
      ((a.val + b.val : ℕ) : R) := by
    rw [hmod, hdiv]
  push_cast at hcast ⊢
  linear_combination hcast

private lemma mk_zmod_val_one {m : ℕ} :
    Ideal.Quotient.mk (Ideal.span {(m : R)}) (((1 : ZMod m).val : ℕ) : R) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(m : R)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  have hval : (1 : ZMod m).val = 1 % m := by rw [← Nat.cast_one, ZMod.val_natCast]
  have hdiv : m * (1 / m) + 1 % m = 1 := Nat.div_add_mod 1 m
  refine ⟨-(((1 / m : ℕ) : R)), ?_⟩
  have hcast : ((m * (1 / m) + (1 : ZMod m).val : ℕ) : R) = (1 : R) := by
    rw [hval, hdiv, Nat.cast_one]
  push_cast at hcast ⊢
  linear_combination hcast

private abbrev zmodMulGrp (d m : ℕ) : Type u :=
  ULift.{u} (Multiplicative (Fin d → ZMod m))

private noncomputable def cotangentSpaceMonoidAlgebraEquiv (d m : ℕ) [NeZero m] :
    TauCeti.Bialgebra.CotangentSpace R (MonoidAlgebra R (zmodMulGrp.{u} d m)) ≃ₗ[R]
      (Fin d → R ⧸ Ideal.span {(m : R)}) := by
  let G := zmodMulGrp.{u} d m
  let B := MonoidAlgebra R G
  let Q := R ⧸ Ideal.span {(m : R)}
  let mkQ : R →+* Q := Ideal.Quotient.mk (Ideal.span {(m : R)})
  let I := TauCeti.Bialgebra.AugmentationIdeal R B
  let v : G → (Fin d → Q) := fun g i ↦ mkQ ((Multiplicative.toAdd g.down i).val : R)
  have hv_one : v 1 = 0 := by
    funext i
    change mkQ (((0 : ZMod m).val : ℕ) : R) = 0
    rw [ZMod.val_zero, Nat.cast_zero, map_zero]
  have hv_mul : ∀ g h : G, v (g * h) = v g + v h := fun g h ↦ by
    funext i
    change mkQ (((Multiplicative.toAdd g.down i + Multiplicative.toAdd h.down i).val : ℕ) : R) =
      mkQ ((Multiplicative.toAdd g.down i).val : R) +
        mkQ ((Multiplicative.toAdd h.down i).val : R)
    exact mk_zmod_val_add _ _
  let φ : B →ₗ[R] (Fin d → Q) := (MonoidAlgebra.basis G R).constr R v
  have hφ_single : ∀ (g : G) (r : R), φ (MonoidAlgebra.single g r) = r • v g := fun g r ↦ by
    have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.basis G R g := by
      rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, Module.Basis.constr_basis]
  have hφ_one : φ 1 = 0 := by
    change φ (MonoidAlgebra.single 1 1) = 0
    rw [hφ_single, one_smul, hv_one]
  have hφ_mul : ∀ x y : B,
      φ (x * y) = Coalgebra.counit (R := R) x • φ y + Coalgebra.counit (R := R) y • φ x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => intro y; simp
    | add x₁ x₂ ih₁ ih₂ =>
      intro y
      rw [add_mul, map_add, map_add, add_smul, map_add, smul_add, ih₁ y, ih₂ y]
      abel
    | single g r =>
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, smul_add, map_add, add_smul, ih₁, ih₂]
        abel
      | single h s =>
        rw [MonoidAlgebra.single_mul_single, hφ_single, hφ_single, hφ_single,
          counit_single_monoidAlgebra, counit_single_monoidAlgebra, hv_mul, smul_add,
          mul_smul, mul_smul, add_comm, smul_comm s r (v g)]
  let fwd : I.Cotangent →ₗ[R] (Fin d → Q) :=
    Ideal.Cotangent.lift (φ.comp (I.restrictScalars R).subtype) fun a b ↦ by
      change φ (a.1 * b.1) = 0
      have ha : Coalgebra.counit (R := R) a.1 = 0 := a.2
      have hb : Coalgebra.counit (R := R) b.1 = 0 := b.2
      rw [hφ_mul, ha, hb, zero_smul, zero_smul, add_zero]
  have hfwd_cot : ∀ a : B, fwd (TauCeti.Bialgebra.cotangentMap R B a) = φ a := fun a ↦ by
    rw [TauCeti.Bialgebra.cotangentMap_apply, Ideal.Cotangent.lift_toCotangent]
    change φ (a - algebraMap R B (Coalgebra.counit (R := R) a)) = φ a
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hφ_one, smul_zero, sub_zero]
  let e : Fin d → G := fun i ↦
    ULift.up (Multiplicative.ofAdd (Pi.single i (1 : ZMod m) : Fin d → ZMod m))
  let w : Fin d → I.Cotangent := fun i ↦
    TauCeti.Bialgebra.cotangentMap R B (MonoidAlgebra.single (e i) 1)
  have hm_w : ∀ i : Fin d, (m : R) • w i = 0 := fun i ↦ by
    rw [Nat.cast_smul_eq_nsmul, ← cotangentMap_single_pow]
    have hpow : e i ^ m = 1 := by
      apply ULift.ext; apply Multiplicative.toAdd.injective; funext j
      change m • (Pi.single i (1 : ZMod m) : Fin d → ZMod m) j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hpow]
    exact TauCeti.Bialgebra.cotangentMap_one R B
  let bwdCoord : Fin d → (Q →ₗ[R] I.Cotangent) := fun i ↦
    Submodule.liftQ (Ideal.span {(m : R)}) (LinearMap.toSpanSingleton R I.Cotangent (w i)) (by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hm_w i)
  let bwd : (Fin d → Q) →ₗ[R] I.Cotangent :=
    ∑ i : Fin d, (bwdCoord i).comp (LinearMap.proj i)
  have hbwd_mk : ∀ r : Fin d → R,
      bwd (fun i ↦ mkQ (r i)) = ∑ i : Fin d, r i • w i := fun r ↦ by
    simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Submodule.liftQ_apply _ _ (r i)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro f
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (f i)
    have hf : f = fun i ↦ mkQ (r i) := funext fun i ↦ (hr i).symm
    rw [hf, LinearMap.comp_apply, LinearMap.id_apply, hbwd_mk, map_sum]
    funext j
    rw [Finset.sum_apply]
    have hterm : ∀ i : Fin d, fwd (r i • w i) j = if j = i then mkQ (r i) else 0 := fun i ↦ by
      rw [map_smul, Pi.smul_apply, hfwd_cot, hφ_single, one_smul]
      change r i • mkQ (((Pi.single i (1 : ZMod m) : Fin d → ZMod m) j).val : R) = _
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same, mk_zmod_val_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        change mkQ (r j) * 1 = mkQ (r j)
        rw [mul_one]
      · rw [Pi.single_eq_of_ne hji, ZMod.val_zero, Nat.cast_zero, map_zero, smul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · apply LinearMap.ext; intro x
    obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R B x
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ih₁ ih₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | single g r =>
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hsr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsr, map_smul, map_smul, map_smul]
      congr 1
      rw [hfwd_cot, hφ_single, one_smul]
      have hdecomp : g = ∏ i : Fin d, e i ^ (Multiplicative.toAdd g.down i).val := by
        apply ULift.ext; apply Multiplicative.toAdd.injective; funext j
        have hprod : Multiplicative.toAdd
            (∏ i : Fin d, e i ^ (Multiplicative.toAdd g.down i).val).down j =
            ∑ i : Fin d, (Multiplicative.toAdd g.down i).val •
              (Pi.single i (1 : ZMod m) : Fin d → ZMod m) j := by
          let downHom : G →* Multiplicative (Fin d → ZMod m) :=
            { toFun := ULift.down
              map_one' := rfl
              map_mul' := fun _ _ ↦ rfl }
          change Multiplicative.toAdd
              (downHom (∏ i : Fin d, e i ^ (Multiplicative.toAdd g.down i).val)) j = _
          rw [map_prod, toAdd_prod, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_pow, toAdd_pow]
          change ((Multiplicative.toAdd g.down i).val •
              (Pi.single i (1 : ZMod m) : Fin d → ZMod m)) j = _
          rw [Pi.smul_apply]
        rw [hprod]
        have hterm : ∀ i : Fin d,
            (Multiplicative.toAdd g.down i).val •
              (Pi.single i (1 : ZMod m) : Fin d → ZMod m) j =
              if j = i then Multiplicative.toAdd g.down j else 0 := fun i ↦ by
          by_cases hji : j = i
          · subst hji
            rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [Pi.single_eq_of_ne hji, smul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hv_eq : v g = fun i ↦ mkQ (((Multiplicative.toAdd g.down i).val : ℕ) : R) := rfl
      rw [hv_eq, hbwd_mk]
      conv_rhs => rw [hdecomp]
      rw [cotangentMap_single_prod]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cotangentMap_single_pow, Nat.cast_smul_eq_nsmul]

private lemma bijective_of_surjective_fin_fun {S : Type u} [CommRing S] {d : ℕ}
    (f : (Fin d → S) →ₗ[S] (Fin d → S)) (hf : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨?_, hf⟩
  choose g hg using fun j : Fin d ↦ hf (Pi.single j 1)
  let s : (Fin d → S) →ₗ[S] (Fin d → S) :=
    ∑ j : Fin d, (LinearMap.proj j).smulRight (g j)
  have hfs : f.comp s = LinearMap.id := by
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    simp only [s, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
      map_smul, hg]
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  let A : Matrix (Fin d) (Fin d) S := LinearMap.toMatrix' f
  let B : Matrix (Fin d) (Fin d) S := LinearMap.toMatrix' s
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, hfs, LinearMap.toMatrix'_id]
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  intro x y hxy
  have hmul : A.mulVec x = A.mulVec y := by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hxy]
  have h1 := congrArg A⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

private lemma surjective_endo_fin_quot_bijective {I : Ideal R} {d : ℕ}
    (f : (Fin d → R ⧸ I) →ₗ[R] (Fin d → R ⧸ I)) (hf : Function.Surjective f) :
    Function.Bijective f := by
  let S := R ⧸ I
  let fS : (Fin d → S) →ₗ[S] (Fin d → S) :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun s v ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        have hr : (Ideal.Quotient.mk I r) • v = r • v := rfl
        have hr' : (Ideal.Quotient.mk I r) • f v = r • f v := rfl
        rw [RingHom.id_apply, hr, hr', f.map_smul] }
  exact bijective_of_surjective_fin_fun fS hf

private noncomputable def bialgCotangentEquivOfHopfIso
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : A ≅ B) :
    TauCeti.Bialgebra.CotangentSpace R A ≃ₗ[R] TauCeti.Bialgebra.CotangentSpace R B :=
  LinearEquiv.ofLinearMap
    (TauCeti.Bialgebra.cotangentSpaceMap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom))
    (TauCeti.Bialgebra.cotangentSpaceMap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv))
    (by
      apply LinearMap.ext; intro y
      obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R B y
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap]
      have hcomp : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv b) = b := by
        rw [← BialgHom.comp_apply, ← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
          e.inv_hom_id, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.id_apply]
      rw [hcomp])
    (by
      apply LinearMap.ext; intro x
      obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap]
      have hcomp : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom a) = a := by
        rw [← BialgHom.comp_apply, ← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
          e.hom_inv_id, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.id_apply]
      rw [hcomp])

private noncomputable def rawCotangentSpaceMultiplicativeEquiv {p : ℕ} [Fact p.Prime] (d n : ℕ) :
    cotangentSpace ((multiplicativeBT R p d).level n) ≃ₗ[R]
      (Fin d → R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have : Group.FG (zmodMulGrp.{u} d (p ^ n)) := Monoid.fg_of_finite
  let A : FGCommGrpCat.{u} := FGCommGrpCat.of (zmodMulGrp.{u} d (p ^ n))
  let flf :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R A)
  let eLevel : (multiplicativeBT R p d).level n ≅
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R A :=
    eqToIso (multiplicativeBT_level_eq R p d n)
  let eDiag : flf.functor.obj (op H) ≅ DiagonalizableGroup.finiteLocallyFreeGroupScheme R A :=
    DiagonalizableGroup.finiteLocallyFreeGroupSchemeIso R A
  let eGrp : flf.functor.obj (op H) ≅ (multiplicativeBT R p d).level n :=
    eDiag ≪≫ eLevel.symm
  let eHopf : coordinateHopfAlgebra R ((multiplicativeBT R p d).level n) ≅ H :=
    (flf.unitIso.app (op H) ≪≫ flf.inverse.mapIso eGrp).unop
  exact (bialgCotangentEquivOfHopfIso eHopf).trans
    (cotangentSpaceMonoidAlgebraEquiv d (p ^ n))

private lemma pow_succ_le_comap_id (p n : ℕ) :
    Ideal.span {((p ^ (n + 1) : ℕ) : R)} ≤
      (Ideal.span {((p ^ n : ℕ) : R)}).comap (RingHom.id R) := by
  rw [Ideal.comap_id, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨(p : R), by rw [pow_succ, Nat.cast_mul]⟩

private noncomputable def liftCotangentSpaceEquiv {p : ℕ} [Fact p.Prime] (d n : ℕ)
    (hn : 1 ≤ n)
    (ePrev : cotangentSpace ((multiplicativeBT R p d).level n) ≃ₗ[R]
      (Fin d → R ⧸ Ideal.span {((p ^ n : ℕ) : R)})) :
    { eNext : cotangentSpace ((multiplicativeBT R p d).level (n + 1)) ≃ₗ[R]
        (Fin d → R ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : R)}) //
      ∀ (x : cotangentSpace ((multiplicativeBT R p d).level (n + 1))) (i : Fin d),
        ePrev (cotangentSpaceMap ((multiplicativeBT R p d).incl n) x) i =
          Ideal.quotientMap (Ideal.span {((p ^ n : ℕ) : R)}) (RingHom.id R)
            (pow_succ_le_comap_id (R := R) p n) (eNext x i) } := by
  let G := multiplicativeBT R p d
  let M0 := cotangentSpace (G.level n)
  let M1 := cotangentSpace (G.level (n + 1))
  let t : M1 →ₗ[R] M0 := cotangentSpaceMap (G.incl n)
  let I0 : Ideal R := Ideal.span {((p ^ n : ℕ) : R)}
  let I1 : Ideal R := Ideal.span {((p ^ (n + 1) : ℕ) : R)}
  let Q0 := R ⧸ I0
  let Q1 := R ⧸ I1
  let red : Q1 →+* Q0 := Ideal.quotientMap I0 (RingHom.id R) (pow_succ_le_comap_id (R := R) p n)
  have htsurj : Function.Surjective t := by
    have hs := cotangentSpaceMap_inclAdd_surjective G n 1
    change Function.Surjective (cotangentSpaceMap (inclAdd G.incl n 1)) at hs
    rwa [inclAdd_one] at hs
  have htker : LinearMap.ker t = I0 • (⊤ : Submodule R M1) := by
    have hk := ker_cotangentSpaceMap_inclAdd G n 1
    change LinearMap.ker (cotangentSpaceMap (inclAdd G.incl n 1)) = _ at hk
    rwa [inclAdd_one] at hk
  let raw1 : M1 ≃ₗ[R] (Fin d → Q1) :=
    rawCotangentSpaceMultiplicativeEquiv (R := R) (p := p) d (n + 1)
  have hkill1 : ∀ x : M1, ((p ^ (n + 1) : ℕ) : R) • x = 0 := fun x ↦ by
    apply raw1.injective
    rw [map_smul, map_zero]
    funext i
    rw [Pi.smul_apply, Pi.zero_apply]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (raw1 x i)
    rw [← hr]
    change Ideal.Quotient.mk I1 (((p ^ (n + 1) : ℕ) : R) * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r I1 (Ideal.subset_span rfl)
  let b0 : Fin d → M0 := fun i ↦ ePrev.symm (Pi.single i 1)
  choose b1 hb1 using fun i : Fin d ↦ htsurj (b0 i)
  let ψCoord : Fin d → (Q1 →ₗ[R] M1) := fun i ↦
    Submodule.liftQ I1 (LinearMap.toSpanSingleton R M1 (b1 i)) (by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hkill1 (b1 i))
  let ψ : (Fin d → Q1) →ₗ[R] M1 := ∑ i : Fin d, (ψCoord i).comp (LinearMap.proj i)
  have hψ_mk : ∀ r : Fin d → R, ψ (fun i ↦ Ideal.Quotient.mk I1 (r i)) = ∑ i : Fin d, r i • b1 i :=
    fun r ↦ by
      simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Submodule.liftQ_apply _ _ (r i)
  have htψ : ∀ v : Fin d → Q1, ePrev (t (ψ v)) = fun i ↦ red (v i) := fun v ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (v i)
    have hv : v = fun i ↦ Ideal.Quotient.mk I1 (r i) := funext fun i ↦ (hr i).symm
    rw [hv, hψ_mk, map_sum, map_sum]
    funext j
    rw [Finset.sum_apply]
    have hterm : ∀ i : Fin d, ePrev (t (r i • b1 i)) j =
        if j = i then Ideal.Quotient.mk I0 (r i) else 0 := fun i ↦ by
      rw [map_smul, map_smul, hb1 i, LinearEquiv.apply_symm_apply, Pi.smul_apply]
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        change Ideal.Quotient.mk I0 (r j) * 1 = Ideal.Quotient.mk I0 (r j)
        rw [mul_one]
      · rw [Pi.single_eq_of_ne hji, smul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (Ideal.quotientMap_mk (H := pow_succ_le_comap_id (R := R) p n)).symm
  have hstep : ∀ x : M1, ∃ (v : Fin d → Q1) (z : M1),
      x - ψ v = ((p ^ n : ℕ) : R) • z := fun x ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (ePrev (t x) i)
    let v : Fin d → Q1 := fun i ↦ Ideal.Quotient.mk I1 (r i)
    have hker : x - ψ v ∈ LinearMap.ker t := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply ePrev.injective
      rw [htψ v]
      funext i
      rw [Ideal.quotientMap_mk, RingHom.id_apply, hr i]
    rw [htker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hker
    obtain ⟨z, -, hz⟩ := hker
    exact ⟨v, z, hz.symm⟩
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    obtain ⟨v0, z, hz⟩ := hstep x
    obtain ⟨v1, w, hw⟩ := hstep z
    refine ⟨v0 + ((p ^ n : ℕ) : R) • v1, ?_⟩
    apply eq_of_sub_eq_zero
    have hcalc : ψ (v0 + ((p ^ n : ℕ) : R) • v1) - x =
        -(((p ^ n : ℕ) : R) • (z - ψ v1)) := by
      calc ψ (v0 + ((p ^ n : ℕ) : R) • v1) - x
          = -(x - ψ v0) + ((p ^ n : ℕ) : R) • ψ v1 := by rw [map_add, map_smul]; abel
        _ = -(((p ^ n : ℕ) : R) • z) + ((p ^ n : ℕ) : R) • ψ v1 := by rw [hz]
        _ = -(((p ^ n : ℕ) : R) • (z - ψ v1)) := by rw [smul_sub]; abel
    rw [hcalc, hw, smul_smul, ← Nat.cast_mul, ← pow_add]
    have hle : n + 1 ≤ n + n := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, mul_comm, Nat.cast_mul, mul_smul, hkill1 w, smul_zero, neg_zero]
  have hcomp_bij : Function.Bijective (raw1.toLinearMap.comp ψ) :=
    surjective_endo_fin_quot_bijective (raw1.toLinearMap.comp ψ)
      (raw1.surjective.comp hψ_surj)
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun a b hab ↦ hcomp_bij.1 (by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hab]),
      hψ_surj⟩
  let eNext : M1 ≃ₗ[R] (Fin d → Q1) := (LinearEquiv.ofBijective ψ hψ_bij).symm
  refine ⟨eNext, fun x i ↦ ?_⟩
  have hsymm : ψ (eNext x) = x := by
    rw [← LinearEquiv.ofBijective_apply ψ (hf := hψ_bij) (eNext x)]
    exact (LinearEquiv.ofBijective ψ hψ_bij).apply_symm_apply x
  have h1 := congrFun (htψ (eNext x)) i
  rwa [hsymm] at h1

private noncomputable def cotangentSpaceMultiplicativeTower {p : ℕ} [Fact p.Prime] (d : ℕ) :
    ∀ n : ℕ, cotangentSpace ((multiplicativeBT R p d).level n) ≃ₗ[R]
      (Fin d → R ⧸ Ideal.span {((p ^ n : ℕ) : R)})
  | 0 => rawCotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 0
  | 1 => rawCotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1
  | n + 2 =>
    (liftCotangentSpaceEquiv (R := R) (p := p) d (n + 1) (Nat.succ_pos n)
      (cotangentSpaceMultiplicativeTower d (n + 1))).1

/-- For any commutative ring `R`, prime `p`, and `d, n : ℕ`, the cotangent space of the `n`-th
level `μ_{p^n}^d` of `multiplicativeBT R p d` is canonically `R`-linearly isomorphic to
`(R / p^n R)^d`, compatibly with the transition inclusions `μ_{p^n}^d ↪ μ_{p^{n+1}}^d`. -/
noncomputable def cotangentSpaceMultiplicativeEquiv {p : ℕ} [Fact p.Prime] (d n : ℕ) :
    cotangentSpace ((multiplicativeBT R p d).level n) ≃ₗ[R]
      (Fin d → R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) :=
  cotangentSpaceMultiplicativeTower (R := R) (p := p) d n

/-- Under `cotangentSpaceMultiplicativeEquiv`, the transition map
`cotangentSpaceMap ((multiplicativeBT R p d).incl n)` corresponds to coordinatewise quotient
reduction `R ⧸ (p^{n+1}) → R ⧸ (p^n)`. -/
theorem cotangentSpaceMultiplicativeEquiv_incl {p : ℕ} [Fact p.Prime] (d n : ℕ)
    (x : cotangentSpace ((multiplicativeBT R p d).level (n + 1))) (i : Fin d) :
    cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n
        (cotangentSpaceMap ((multiplicativeBT R p d).incl n) x) i =
      Ideal.quotientMap (Ideal.span {((p ^ n : ℕ) : R)}) (RingHom.id R)
        (by
          rw [Ideal.comap_id, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨(p : R), by rw [pow_succ, Nat.cast_mul]⟩)
        (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d (n + 1) x i) := by
  cases n with
  | zero =>
    have htop : Ideal.span {((p ^ 0 : ℕ) : R)} = ⊤ := by
      rw [pow_zero, Nat.cast_one, Ideal.span_singleton_one]
    have : Subsingleton (R ⧸ Ideal.span {((p ^ 0 : ℕ) : R)}) := by
      rw [htop]; infer_instance
    exact Subsingleton.elim _ _
  | succ k =>
    exact (liftCotangentSpaceEquiv (R := R) (p := p) d (k + 1) (Nat.succ_pos k)
      (cotangentSpaceMultiplicativeTower (R := R) (p := p) d (k + 1))).2 x i

end CotangentMultiplicative

/-! ## Section 3: Formal Cotangent Space and Formal Lie Algebra of `μ_{p^∞}^d` -/

section FormalMultiplicative

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma span_p_pow_smul_top (n : ℕ) :
    ((Ideal.span {(p : R)}) ^ n • (⊤ : Submodule R R) : Submodule R R) =
      Ideal.span {((p ^ n : ℕ) : R)} := by
  rw [smul_top_eq_self, Ideal.span_singleton_pow, Nat.cast_pow]

omit [Fact p.Prime] in
private noncomputable def quotSpanPowEquivAdic (n : ℕ) :
    (R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) ≃ₗ[R]
      (R ⧸ ((Ideal.span {(p : R)}) ^ n • (⊤ : Submodule R R) : Submodule R R)) :=
  Submodule.quotEquivOfEq _ _ (span_p_pow_smul_top (R := R) (p := p) n).symm

omit [Fact p.Prime] in
private lemma transitionMap_quotSpanPowEquivAdic (n : ℕ)
    (q : R ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : R)}) :
    AdicCompletion.transitionMap (Ideal.span {(p : R)}) R (Nat.le_succ n)
        (quotSpanPowEquivAdic (R := R) (p := p) (n + 1) q) =
      quotSpanPowEquivAdic (R := R) (p := p) n
        (Ideal.quotientMap (Ideal.span {((p ^ n : ℕ) : R)}) (RingHom.id R)
          (pow_succ_le_comap_id (R := R) p n) q) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientMap_mk, RingHom.id_apply]
  rfl

private lemma transitionMap_compat_of_succ {I : Ideal R}
    (f : ∀ n : ℕ, R ⧸ (I ^ n • (⊤ : Submodule R R) : Submodule R R))
    (hstep : ∀ n : ℕ, AdicCompletion.transitionMap I R (Nat.le_succ n) (f (n + 1)) = f n)
    {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (f n) = f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero =>
    change Submodule.factorPow I R (le_refl m) (f m) = f m
    simp [Submodule.factorPow]
  | succ k ih =>
    have hcomp : AdicCompletion.transitionMap I R (Nat.le_add_right m (k + 1)) =
        (AdicCompletion.transitionMap I R (Nat.le_add_right m k)).comp
          (AdicCompletion.transitionMap I R (Nat.le_succ (m + k))) := by
      apply LinearMap.ext; intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl
    rw [hcomp, LinearMap.comp_apply]
    change AdicCompletion.transitionMap I R (Nat.le_add_right m k)
        (AdicCompletion.transitionMap I R (Nat.le_succ (m + k)) (f ((m + k) + 1))) = f m
    rw [hstep (m + k)]
    exact ih (Nat.le_add_right m k)

private noncomputable def dualFinFunEquiv (d : ℕ) :
    Module.Dual R (Fin d → R) ≃ₗ[R] (Fin d → R) where
  toFun f i := f (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ∑ i : Fin d, (LinearMap.proj i).smulRight (v i)
  left_inv f := by
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : R) := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_smul,
      smul_eq_mul]
  right_inv v := by
    funext j
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

private noncomputable def formalCotangentToAdic (d : ℕ) (i : Fin d) :
    formalCotangent (multiplicativeBT R p d) →ₗ[R]
      AdicCompletion (Ideal.span {(p : R)}) R where
  toFun x :=
    ⟨fun n ↦ quotSpanPowEquivAdic (R := R) (p := p) n
        (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n (x.1 n) i),
      fun {m n} hmn ↦ transitionMap_compat_of_succ
        (fun k ↦ quotSpanPowEquivAdic (R := R) (p := p) k
          (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d k (x.1 k) i))
        (fun k ↦ by
          rw [transitionMap_quotSpanPowEquivAdic, ← cotangentSpaceMultiplicativeEquiv_incl,
            formalCotangent_compat x k])
        hmn⟩
  map_add' x y := by
    ext n
    change quotSpanPowEquivAdic (R := R) (p := p) n
      (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n (x.1 n + y.1 n) i) = _
    rw [map_add, Pi.add_apply, map_add]
    rfl
  map_smul' r x := by
    ext n
    change quotSpanPowEquivAdic (R := R) (p := p) n
      (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n (r • x.1 n) i) = _
    rw [map_smul, Pi.smul_apply, map_smul]
    rfl

private noncomputable def formalCotangentMultToFun (d : ℕ) :
    formalCotangent (multiplicativeBT R p d) →ₗ[R] (Fin d → R) :=
  LinearMap.pi fun i ↦
    (AdicCompletion.ofLinearEquiv (Ideal.span {(p : R)}) R).symm.toLinearMap.comp
      (formalCotangentToAdic (R := R) (p := p) d i)

private lemma mk_formalCotangentMultToFun (d : ℕ)
    (x : formalCotangent (multiplicativeBT R p d)) (n : ℕ) (i : Fin d) :
    Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)})
        (formalCotangentMultToFun (R := R) (p := p) d x i) =
      cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n (x.1 n) i := by
  apply (quotSpanPowEquivAdic (R := R) (p := p) n).injective
  have hof := congrArg (fun u : AdicCompletion (Ideal.span {(p : R)}) R ↦ u.val n)
    (AdicCompletion.of_ofLinearEquiv_symm (I := Ideal.span {(p : R)})
      (formalCotangentToAdic (R := R) (p := p) d i x))
  exact hof

private lemma formalCotangentMultToFun_bijective (d : ℕ) :
    Function.Bijective (formalCotangentMultToFun (R := R) (p := p) d) := by
  let G := multiplicativeBT R p d
  let f := formalCotangentMultToFun (R := R) (p := p) d
  constructor
  · intro x y hxy
    apply formalCotangent_ext; intro n
    apply (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n).injective
    funext i
    rw [← mk_formalCotangentMultToFun (R := R) (p := p) d x n i,
      ← mk_formalCotangentMultToFun (R := R) (p := p) d y n i, hxy]
  · intro v
    choose u hu using fun i : Fin d ↦
      formalCotangentProj_surjective G 1
        ((cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1).symm (Pi.single i 1))
    let g : (Fin d → R) →ₗ[R] formalCotangent G :=
      ∑ i : Fin d, (LinearMap.proj i).smulRight (u i)
    let h : (Fin d → R) →ₗ[R] (Fin d → R) := f.comp g
    let A : Matrix (Fin d) (Fin d) R := LinearMap.toMatrix' h
    let I1 : Ideal R := Ideal.span {((p ^ 1 : ℕ) : R)}
    let mk1 : R →+* R ⧸ I1 := Ideal.Quotient.mk I1
    have hA_mod : mk1.mapMatrix A = 1 := by
      ext j i
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      dsimp only [A]
      rw [LinearMap.toMatrix'_apply]
      have hg_single : g (Pi.single i 1) = u i := by
        simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
          Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [LinearMap.comp_apply, hg_single]
      have hmk := mk_formalCotangentMultToFun (R := R) (p := p) d (u i) 1 j
      have hu1 : (u i).1 1 =
          (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1).symm (Pi.single i 1) :=
        (formalCotangentProj_apply G 1 (u i)).symm.trans (hu i)
      rw [hu1, LinearEquiv.apply_symm_apply] at hmk
      change mk1 (f (u i) j) = _
      rw [hmk, Pi.single_apply]
    have hdet_mod : mk1 A.det = mk1 1 := by
      rw [RingHom.map_det, hA_mod, Matrix.det_one, map_one]
    have hsub_mem : A.det - 1 ∈ Ideal.span {(p : R)} := by
      have h1 : A.det - 1 ∈ I1 := Ideal.Quotient.eq.mp hdet_mod
      simpa [I1] using h1
    have hsub_jac : A.det - 1 ∈ Ring.jacobson R :=
      (IsAdicComplete.le_jacobson (I := Ideal.span {(p : R)})) hsub_mem
    have hdet_unit : IsUnit A.det := by
      have h := (Ring.mem_jacobson_iff.mp hsub_jac) 1
      simpa using h
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet_unit
    refine ⟨g (A⁻¹.mulVec v), ?_⟩
    change h (A⁻¹.mulVec v) = v
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]

/-- Over any `p`-adically complete commutative ring `R`, the formal cotangent space of the
multiplicative Barsotti-Tate group `μ_{p^∞}^d` is canonically `R`-linearly isomorphic to `R^d`. -/
noncomputable def formalCotangentMultiplicativeEquiv (d : ℕ) :
    formalCotangent (multiplicativeBT R p d) ≃ₗ[R] (Fin d → R) :=
  LinearEquiv.ofBijective (formalCotangentMultToFun (R := R) (p := p) d)
    (formalCotangentMultToFun_bijective (R := R) (p := p) d)

/-- Compatibility of `formalCotangentMultiplicativeEquiv` with the level-`n` projection. -/
theorem mk_formalCotangentMultiplicativeEquiv (d : ℕ)
    (x : formalCotangent (multiplicativeBT R p d)) (n : ℕ) (i : Fin d) :
    Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)})
        (formalCotangentMultiplicativeEquiv (R := R) (p := p) d x i) =
      cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n (x.1 n) i := by
  have h : formalCotangentMultiplicativeEquiv (R := R) (p := p) d x =
      formalCotangentMultToFun (R := R) (p := p) d x :=
    LinearEquiv.ofBijective_apply (formalCotangentMultToFun (R := R) (p := p) d) x
  rw [h]
  exact mk_formalCotangentMultToFun (R := R) (p := p) d x n i

/-- Evaluation of `(formalCotangentMultiplicativeEquiv d).symm` at level `n`. -/
@[simp] theorem formalCotangentMultiplicativeEquiv_symm_level (d : ℕ) (v : Fin d → R) (n : ℕ) :
    ((formalCotangentMultiplicativeEquiv (R := R) (p := p) d).symm v).1 n =
      (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n).symm
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)}) (v i)) := by
  apply (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [← mk_formalCotangentMultiplicativeEquiv (R := R) (p := p) d _ n i,
    LinearEquiv.apply_symm_apply]

/-- Over any `p`-adically complete commutative ring `R`, the formal Lie algebra of the
multiplicative Barsotti-Tate group `μ_{p^∞}^d` is canonically `R`-linearly isomorphic to `R^d`. -/
noncomputable def formalLieAlgebraMultiplicativeEquiv (d : ℕ) :
    formalLieAlgebra (multiplicativeBT R p d) ≃ₗ[R] (Fin d → R) :=
  (formalCotangentMultiplicativeEquiv (R := R) (p := p) d).symm.dualMap.trans
    (dualFinFunEquiv (R := R) d)

/-- Coordinate formula for `formalLieAlgebraMultiplicativeEquiv`. -/
@[simp] theorem formalLieAlgebraMultiplicativeEquiv_apply (d : ℕ)
    (D : formalLieAlgebra (multiplicativeBT R p d)) (i : Fin d) :
    formalLieAlgebraMultiplicativeEquiv (R := R) (p := p) d D i =
      D ((formalCotangentMultiplicativeEquiv (R := R) (p := p) d).symm (Pi.single i 1)) := by
  simp [formalLieAlgebraMultiplicativeEquiv, dualFinFunEquiv]

/-- Over a `p`-adically complete commutative ring `R`, `formalCotangent (multiplicativeBT R p d)`
is a free `R`-module. -/
theorem formalCotangent_free_multiplicativeBT (d : ℕ) :
    Module.Free R (formalCotangent (multiplicativeBT R p d)) :=
  Module.Free.of_equiv (formalCotangentMultiplicativeEquiv (R := R) (p := p) d).symm

/-- Over a nontrivial `p`-adically complete commutative ring `R`,
`formalCotangent (multiplicativeBT R p d)` has rank `d`. -/
theorem formalCotangent_finrank_multiplicativeBT [Nontrivial R] (d : ℕ) :
    Module.finrank R (formalCotangent (multiplicativeBT R p d)) = d := by
  rw [(formalCotangentMultiplicativeEquiv (R := R) (p := p) d).finrank_eq, Module.finrank_fin_fun]

/-- Over a `p`-adically complete commutative ring `R`, `formalLieAlgebra (multiplicativeBT R p d)`
is a free `R`-module. -/
theorem formalLieAlgebra_free_multiplicativeBT (d : ℕ) :
    Module.Free R (formalLieAlgebra (multiplicativeBT R p d)) :=
  Module.Free.of_equiv (formalLieAlgebraMultiplicativeEquiv (R := R) (p := p) d).symm

/-- Over a `p`-adically complete commutative ring `R`, `formalLieAlgebra (multiplicativeBT R p d)`
is a projective `R`-module. -/
theorem formalLieAlgebra_projective_multiplicativeBT (d : ℕ) :
    Module.Projective R (formalLieAlgebra (multiplicativeBT R p d)) := by
  have := formalLieAlgebra_free_multiplicativeBT (R := R) (p := p) d
  exact inferInstance

/-- Over a nontrivial `p`-adically complete commutative ring `R`,
`formalLieAlgebra (multiplicativeBT R p d)` has rank `d`. -/
theorem formalLieAlgebra_finrank_multiplicativeBT [Nontrivial R] (d : ℕ) :
    Module.finrank R (formalLieAlgebra (multiplicativeBT R p d)) = d := by
  rw [(formalLieAlgebraMultiplicativeEquiv (R := R) (p := p) d).finrank_eq, Module.finrank_fin_fun]

/-- Any Barsotti-Tate group isomorphic to `μ_{p^∞}^d` over a `p`-adically complete ring has a free
formal Lie algebra. -/
theorem formalLieAlgebra_free_of_iso_multiplicativeBT {h d : ℕ} {G : BarsottiTateGroup R p h}
    (e : BarsottiTateIso G (multiplicativeBT R p d)) :
    Module.Free R (formalLieAlgebra G) := by
  have := formalLieAlgebra_free_multiplicativeBT (R := R) (p := p) d
  exact Module.Free.of_equiv (formalLieAlgebraIso e).symm

/-- Any Barsotti-Tate group isomorphic to `μ_{p^∞}^d` over a `p`-adically complete ring has a
projective formal Lie algebra. -/
theorem formalLieAlgebra_projective_of_iso_multiplicativeBT {h d : ℕ} {G : BarsottiTateGroup R p h}
    (e : BarsottiTateIso G (multiplicativeBT R p d)) :
    Module.Projective R (formalLieAlgebra G) := by
  have := formalLieAlgebra_free_of_iso_multiplicativeBT e
  exact inferInstance

/-- Any Barsotti-Tate group isomorphic to `μ_{p^∞}^d` over a nontrivial `p`-adically complete ring
has formal Lie algebra of rank `d`. -/
theorem formalLieAlgebra_finrank_of_iso_multiplicativeBT [Nontrivial R] {h d : ℕ}
    {G : BarsottiTateGroup R p h} (e : BarsottiTateIso G (multiplicativeBT R p d)) :
    Module.finrank R (formalLieAlgebra G) = d := by
  rw [(formalLieAlgebraIso e).finrank_eq,
    formalLieAlgebra_finrank_multiplicativeBT (R := R) (p := p) d]

end FormalMultiplicative

/-! ## Section 4: Formal Cotangent Space and Formal Lie Algebra of Etale Barsotti-Tate Groups -/

section FormalEtale

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h : ℕ}

/-- The formal cotangent space of an étale Barsotti-Tate group vanishes over any commutative ring
`R`. -/
theorem subsingleton_formalCotangent_of_isEtale {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) :
    Subsingleton (formalCotangent G) := by
  refine ⟨fun x y ↦ formalCotangent_ext fun n ↦ ?_⟩
  have : AlgebraicGeometry.Etale (G.level n).obj.obj.X.hom := (G.isEtale_def).mp hEt n
  have : Subsingleton (cotangentSpace (G.level n)) :=
    subsingleton_cotangentSpace_of_etale (G.level n)
  exact Subsingleton.elim _ _

/-- The formal Lie algebra of an étale Barsotti-Tate group vanishes over any commutative ring
`R`. -/
theorem subsingleton_formalLieAlgebra_of_isEtale {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) :
    Subsingleton (formalLieAlgebra G) := by
  have : Subsingleton (formalCotangent G) := subsingleton_formalCotangent_of_isEtale hEt
  refine ⟨fun f g ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The formal Lie algebra of an étale Barsotti-Tate group is a free `R`-module (of rank `0`). -/
theorem formalLieAlgebra_free_of_isEtale {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) :
    Module.Free R (formalLieAlgebra G) := by
  have : Subsingleton (formalLieAlgebra G) := subsingleton_formalLieAlgebra_of_isEtale hEt
  exact Module.Free.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → R) (formalLieAlgebra G))

/-- The formal Lie algebra of an étale Barsotti-Tate group is a projective `R`-module. -/
theorem formalLieAlgebra_projective_of_isEtale {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) :
    Module.Projective R (formalLieAlgebra G) := by
  have := formalLieAlgebra_free_of_isEtale hEt
  exact inferInstance

/-- The formal Lie algebra of an étale Barsotti-Tate group has rank `0` over any nontrivial
commutative ring `R`. -/
theorem formalLieAlgebra_finrank_of_isEtale [Nontrivial R] {G : BarsottiTateGroup R p h}
    (hEt : G.IsEtale) :
    Module.finrank R (formalLieAlgebra G) = 0 := by
  have : Subsingleton (formalLieAlgebra G) := subsingleton_formalLieAlgebra_of_isEtale hEt
  exact Module.finrank_zero_of_subsingleton

end FormalEtale

end PaperLib.BarsottiTate
