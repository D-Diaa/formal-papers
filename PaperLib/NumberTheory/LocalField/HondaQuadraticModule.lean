module

public import PaperLib.Algebra.Module.FormalGroupsModules.CartierCurve.FunctionalEquation
public import PaperLib.Algebra.Module.FormalGroupsModules.Endomorphism
public import PaperLib.RingTheory.FormalGroup.Honda
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.RingTheory.FormalGroup.FunctionalEquation
public import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality

import PaperLib.NumberTheory.LocalField.BoundedDegree
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Unramified Quadratic Extension and Height-2 Honda Formal Module

This module develops the arithmetic of the unramified quadratic extension $F = \mathbb{Q}_{p^2}$
of $\mathbb{Q}_p$ and the formal $\mathcal{O}_F$-module structure on Honda's height-$2$ formal
group law:

1. **Unramified quadratic extension (`LubinTate.unramifiedQuadExt`)**: the unique unramified
   quadratic subextension $F = \mathbb{Q}_{p^2}$ of $\overline{\mathbb{Q}}_p / \mathbb{Q}_p$, its
   local-field and Galois instances, algebraic closure isomorphism
   $\overline{F} \simeq_F \overline{\mathbb{Q}}_p$, isometric embeddings into $\mathbb{C}_p$ and
   $\mathcal{O}_{\mathbb{C}_p}$, the arithmetic Frobenius automorphism
   $\sigma \in \mathrm{Gal}(F / \mathbb{Q}_p)$ with $\sigma^2 = 1$ and $\sigma \ne 1$, the field
   norm identity $N_{F / \mathbb{Q}_p}(x) = x \cdot \sigma(x)$, and irreducibility of $p$ in
   $\mathcal{O}_F$.
2. **Height-2 Honda formal group and formal $\mathcal{O}_F$-module
   (`LubinTate.hondaQuadFormalGroup`, `LubinTate.hondaQuadEndo`)**: Honda's canonical height-$2$
   formal group law $F_{p, 2}$ over commutative rings, construction of its ring homomorphism of
   formal $\mathcal{O}_F$-endomorphisms via Hazewinkel's functional equation lemma, and the
   resulting $\mathcal{O}_F$-module structure on
   $\mathrm{Hom}_{\mathcal{O}_{\mathbb{C}_p}}(F_{p, 2}, \widehat{\mathbb{G}}_m)$.

## Main declarations

* `LubinTate.unramifiedQuadExt`, `LubinTate.unramifiedQuadExtAlgClosureEquiv`,
  `LubinTate.unramifiedQuadExtToPadicComplex`, `LubinTate.unramifiedQuadExtIntToPadicComplexInt`,
  `LubinTate.unramifiedQuadExtFrob`, `LubinTate.norm_unramifiedQuadExt_eq_mul_frob`,
  `LubinTate.irreducible_natCast_unramifiedQuadExtInt`
* `LubinTate.hondaQuadFormalGroup`, `LubinTate.coeff_ofCoeffOne_hondaQuad_mem`,
  `LubinTate.hondaQuadEndo`, `LubinTate.hondaQuadEndoRingHom`,
  `LubinTate.instModuleUnramifiedQuadExtIntFormalGroupHom`
-/

public section

open scoped ValuativeRel PaperLib.FormalGroupHom

namespace LubinTate

/-! ### 1. Unramified quadratic extension of `ℚ_[p]` -/

section UnramifiedQuadExt

variable (p : ℕ) [Fact p.Prime]

/-- The unramified quadratic extension of `ℚ_[p]` inside `PadicAlgCl p`. -/
@[expose] noncomputable def unramifiedQuadExt : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2

/-- Definitional unfolding of `LubinTate.unramifiedQuadExt`. -/
theorem unramifiedQuadExt_def :
    unramifiedQuadExt p = TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2 := rfl

/-- The degree of `unramifiedQuadExt p` over `ℚ_[p]` is `2`. -/
theorem finrank_unramifiedQuadExt : Module.finrank ℚ_[p] (unramifiedQuadExt p) = 2 :=
  TauCeti.finrank_unramifiedExtension (by decide)

/-- `unramifiedQuadExt p` is finite-dimensional over `ℚ_[p]`. -/
instance instFiniteDimensionalUnramifiedQuadExt : FiniteDimensional ℚ_[p] (unramifiedQuadExt p) :=
  TauCeti.finiteDimensional_unramifiedExtension ℚ_[p] (PadicAlgCl p) 2

/-- Canonical valuative relation on `unramifiedQuadExt p` extending `ℚ_[p]`. -/
@[implicit_reducible]
noncomputable instance instValuativeRelUnramifiedQuadExt : ValuativeRel (unramifiedQuadExt p) :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) (unramifiedQuadExt p)

/-- Canonical topology on `unramifiedQuadExt p` induced by its spectral norm. -/
@[implicit_reducible]
noncomputable instance instTopologicalSpaceUnramifiedQuadExt :
    TopologicalSpace (unramifiedQuadExt p) :=
  TauCeti.finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) (unramifiedQuadExt p)

/-- The valuative relation on `unramifiedQuadExt p` extends that of `ℚ_[p]`. -/
instance instValuativeExtensionUnramifiedQuadExt : ValuativeExtension ℚ_[p] (unramifiedQuadExt p) :=
  TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (PadicAlgCl p) (unramifiedQuadExt p)

/-- `unramifiedQuadExt p` is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalFieldUnramifiedQuadExt :
    IsNonarchimedeanLocalField (unramifiedQuadExt p) :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p)
    (unramifiedQuadExt p)

/-- `unramifiedQuadExt p / ℚ_[p]` is a Galois extension. -/
instance instIsGaloisUnramifiedQuadExt : IsGalois ℚ_[p] (unramifiedQuadExt p) :=
  TauCeti.isGalois_unramifiedExtension ℚ_[p] (PadicAlgCl p) 2

/-- `unramifiedQuadExt p / ℚ_[p]` is unramified. -/
instance instIsUnramifiedUnramifiedQuadExt : TauCeti.IsUnramified ℚ_[p] (unramifiedQuadExt p) := by
  let _ : ValuativeRel (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2) :=
    instValuativeRelUnramifiedQuadExt p
  let _ : TopologicalSpace (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2) :=
    instTopologicalSpaceUnramifiedQuadExt p
  have _ : IsNonarchimedeanLocalField (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2) :=
    instIsNonarchimedeanLocalFieldUnramifiedQuadExt p
  have _ : ValuativeExtension ℚ_[p] (TauCeti.unramifiedExtension ℚ_[p] (PadicAlgCl p) 2) :=
    instValuativeExtensionUnramifiedQuadExt p
  exact TauCeti.isUnramified_unramifiedExtension (K := ℚ_[p]) (Ω := PadicAlgCl p) (f := 2)

/-- `unramifiedQuadExt p` has characteristic zero. -/
instance instCharZeroUnramifiedQuadExt : CharZero (unramifiedQuadExt p) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] (unramifiedQuadExt p)).injective

/-- Scalar multiplication by `unramifiedQuadExt p` on `PadicAlgCl p` is uniformly continuous. -/
instance instUniformContinuousConstSMulUnramifiedQuadExt :
    UniformContinuousConstSMul (unramifiedQuadExt p) (PadicAlgCl p) :=
  uniformContinuousConstSMul_of_continuousConstSMul (unramifiedQuadExt p) (PadicAlgCl p)

/-- `ℚ_[p] → unramifiedQuadExt p → ℂ_[p]` forms a scalar tower. -/
instance instIsScalarTowerPadicUnramifiedQuadExtPadicComplex :
    IsScalarTower ℚ_[p] (unramifiedQuadExt p) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `PadicAlgCl p` is an algebraic closure of `unramifiedQuadExt p`. -/
instance instIsAlgClosureUnramifiedQuadExtPadicAlgCl :
    IsAlgClosure (unramifiedQuadExt p) (PadicAlgCl p) where
  isAlgClosed := inferInstance
  isAlgebraic := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (unramifiedQuadExt p)

/-- Canonical `unramifiedQuadExt p`-algebra isomorphism between
`AlgebraicClosure (unramifiedQuadExt p)` and `PadicAlgCl p`. -/
noncomputable def unramifiedQuadExtAlgClosureEquiv :
    AlgebraicClosure (unramifiedQuadExt p) ≃ₐ[unramifiedQuadExt p] PadicAlgCl p :=
  IsAlgClosure.equiv (unramifiedQuadExt p)
    (AlgebraicClosure (unramifiedQuadExt p)) (PadicAlgCl p)

/-- The canonical embedding of `unramifiedQuadExt p` into `ℂ_[p]`. -/
@[expose] noncomputable def unramifiedQuadExtToPadicComplex : unramifiedQuadExt p →+* ℂ_[p] :=
  (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]).comp
    (unramifiedQuadExt p).val.toRingHom

/-- Definitional unfolding of `LubinTate.unramifiedQuadExtToPadicComplex`. -/
theorem unramifiedQuadExtToPadicComplex_def :
    unramifiedQuadExtToPadicComplex p =
      (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]).comp
        (unramifiedQuadExt p).val.toRingHom := rfl

/-- Applying `unramifiedQuadExtToPadicComplex p` coerces via `PadicAlgCl p` to `ℂ_[p]`. -/
@[simp, grind =]
theorem unramifiedQuadExtToPadicComplex_apply (x : unramifiedQuadExt p) :
    unramifiedQuadExtToPadicComplex p x = ((x : PadicAlgCl p) : ℂ_[p]) := rfl

/-- `unramifiedQuadExtToPadicComplex p` agrees with `algebraMap (unramifiedQuadExt p) ℂ_[p]`. -/
theorem unramifiedQuadExtToPadicComplex_eq_algebraMap :
    unramifiedQuadExtToPadicComplex p = algebraMap (unramifiedQuadExt p) ℂ_[p] := rfl

/-- The embedding `unramifiedQuadExt p →+* ℂ_[p]` is injective. -/
theorem unramifiedQuadExtToPadicComplex_injective :
    Function.Injective (unramifiedQuadExtToPadicComplex p) :=
  (UniformSpace.Completion.coe_injective (PadicAlgCl p)).comp Subtype.val_injective

/-- The embedding `unramifiedQuadExt p →+* ℂ_[p]` preserves the spectral norm. -/
@[grind =]
theorem norm_unramifiedQuadExtToPadicComplex (x : unramifiedQuadExt p) :
    ‖unramifiedQuadExtToPadicComplex p x‖ = ‖(x : PadicAlgCl p)‖ :=
  PadicComplex.norm_extends p (x : PadicAlgCl p)

/-- The canonical ring homomorphism from `𝒪[unramifiedQuadExt p]` to `𝓞_ℂ_[p]`. -/
@[expose] noncomputable def unramifiedQuadExtIntToPadicComplexInt :
    𝒪[unramifiedQuadExt p] →+* 𝓞_ℂ_[p] :=
  ((unramifiedQuadExtToPadicComplex p).comp 𝒪[unramifiedQuadExt p].subtype).codRestrict _
    fun x ↦ by
      rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
        PadicComplex.valuation_coe]
      change ‖unramifiedQuadExtToPadicComplex p (x : unramifiedQuadExt p)‖ ≤ 1
      rw [norm_unramifiedQuadExtToPadicComplex]
      exact (TauCeti.coe_mem_integerRing_iff_norm_le_one (unramifiedQuadExt p)
        (x : unramifiedQuadExt p)).mp x.2

/-- Coercing `unramifiedQuadExtIntToPadicComplexInt p x` to `ℂ_[p]` gives
`unramifiedQuadExtToPadicComplex p (x : unramifiedQuadExt p)`. -/
@[simp, grind =]
theorem coe_unramifiedQuadExtIntToPadicComplexInt (x : 𝒪[unramifiedQuadExt p]) :
    (unramifiedQuadExtIntToPadicComplexInt p x : ℂ_[p]) =
      unramifiedQuadExtToPadicComplex p (x : unramifiedQuadExt p) := rfl

/-- The embedding `𝒪[unramifiedQuadExt p] →+* 𝓞_ℂ_[p]` is injective. -/
theorem unramifiedQuadExtIntToPadicComplexInt_injective :
    Function.Injective (unramifiedQuadExtIntToPadicComplexInt p) :=
  fun _ _ h ↦ Subtype.ext (unramifiedQuadExtToPadicComplex_injective p (congrArg Subtype.val h))

/-- The arithmetic Frobenius automorphism of `unramifiedQuadExt p / ℚ_[p]`. -/
@[expose] noncomputable def unramifiedQuadExtFrob : Gal(unramifiedQuadExt p / ℚ_[p]) :=
  TauCeti.frobeniusAlgEquiv

/-- Definitional unfolding of `LubinTate.unramifiedQuadExtFrob`. -/
theorem unramifiedQuadExtFrob_def : unramifiedQuadExtFrob p = TauCeti.frobeniusAlgEquiv := rfl

/-- The arithmetic Frobenius of `unramifiedQuadExt p / ℚ_[p]` has order `2`. -/
@[simp]
theorem orderOf_unramifiedQuadExtFrob : orderOf (unramifiedQuadExtFrob p) = 2 := by
  rw [unramifiedQuadExtFrob_def, TauCeti.orderOf_frobeniusAlgEquiv,
    TauCeti.IsUnramified.inertiaDegree_eq_finrank, finrank_unramifiedQuadExt]

/-- The square of `unramifiedQuadExtFrob p` is `1`. -/
@[simp, grind =]
theorem unramifiedQuadExtFrob_sq : unramifiedQuadExtFrob p ^ 2 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_unramifiedQuadExtFrob])

/-- Applying `unramifiedQuadExtFrob p` twice is the identity. -/
@[simp]
theorem unramifiedQuadExtFrob_apply_apply (x : unramifiedQuadExt p) :
    unramifiedQuadExtFrob p (unramifiedQuadExtFrob p x) = x := by
  simpa [sq] using AlgEquiv.congr_fun (unramifiedQuadExtFrob_sq p) x

/-- `unramifiedQuadExtFrob p` is nontrivial. -/
theorem unramifiedQuadExtFrob_ne_one : unramifiedQuadExtFrob p ≠ 1 := by
  intro h; have ho := orderOf_unramifiedQuadExtFrob p; rw [h, orderOf_one] at ho
  exact absurd ho (by decide)

/-- The field norm down to `ℚ_[p]` of `x : unramifiedQuadExt p` satisfies
`algebraMap ℚ_[p] (unramifiedQuadExt p) (Algebra.norm ℚ_[p] x) = x * unramifiedQuadExtFrob p x`. -/
theorem norm_unramifiedQuadExt_eq_mul_frob (x : unramifiedQuadExt p) :
    algebraMap ℚ_[p] (unramifiedQuadExt p) (Algebra.norm ℚ_[p] x) =
      x * unramifiedQuadExtFrob p x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms]
  have hcard : Fintype.card Gal(unramifiedQuadExt p / ℚ_[p]) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_unramifiedQuadExt]
  let s : Finset Gal(unramifiedQuadExt p / ℚ_[p]) := {1, unramifiedQuadExtFrob p}
  have hs_card : s.card = 2 := Finset.card_pair (unramifiedQuadExtFrob_ne_one p).symm
  have huniv : (Finset.univ : Finset Gal(unramifiedQuadExt p / ℚ_[p])) = s :=
    (Finset.eq_univ_of_card s (hs_card.trans hcard.symm)).symm
  rw [huniv, Finset.prod_pair (unramifiedQuadExtFrob_ne_one p).symm, AlgEquiv.one_apply]

/-- The rational prime `p` is irreducible in the ring of integers `𝒪[unramifiedQuadExt p]`. -/
theorem irreducible_natCast_unramifiedQuadExtInt :
    Irreducible (p : 𝒪[unramifiedQuadExt p]) := by
  have h0 : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
  simpa only [map_natCast] using
    TauCeti.IsUnramified.irreducible_algebraMap (K := ℚ_[p]) (L := unramifiedQuadExt p) h0

end UnramifiedQuadExt

/-! ### 2. Height-2 Honda formal group and formal `𝒪[unramifiedQuadExt p]`-module structure -/

section HondaQuadFormalGroup

/-- Honda's canonical height-`2` formal group law `F_{p, 2, R}` over a commutative ring `R`. -/
@[expose] noncomputable def hondaQuadFormalGroup (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    FormalGroup R := FormalGroup.hondaFormalGroup p ⟨2, by decide⟩ R

/-- Definitional unfolding of `LubinTate.hondaQuadFormalGroup`. -/
theorem hondaQuadFormalGroup_def (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    hondaQuadFormalGroup p R = FormalGroup.hondaFormalGroup p ⟨2, by decide⟩ R := rfl

/-- `hondaQuadFormalGroup p R` is commutative over every commutative ring `R`. -/
instance instIsCommHondaQuadFormalGroup (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (hondaQuadFormalGroup p R).IsComm := FormalGroup.instIsCommHondaFormalGroup p ⟨2, by decide⟩ R

/-- Base change of `hondaQuadFormalGroup p R` along `ψ : R →+* S` is `hondaQuadFormalGroup p S`. -/
@[simp, grind =]
theorem map_hondaQuadFormalGroup {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
    (ψ : R →+* S) : (hondaQuadFormalGroup p R).map ψ = hondaQuadFormalGroup p S :=
  FormalGroup.map_hondaFormalGroup p ⟨2, by decide⟩ ψ

/-- For every `k : ℕ`, the degree-`p ^ (2 * k)` coefficient of `(hondaQuadFormalGroup p K).log`
is `algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)`. -/
@[simp, grind =]
theorem coeff_log_hondaQuadFormalGroup_pow_mul (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [Algebra ℚ K] (k : ℕ) :
    PowerSeries.coeff (p ^ (2 * k)) (hondaQuadFormalGroup p K).log =
      algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) := by
  simpa [hondaQuadFormalGroup_def, mul_comm] using
    FormalGroup.coeff_log_hondaFormalGroup_pow_mul p ⟨2, by decide⟩ k (K := K)

/-- Every coefficient of `(hondaQuadFormalGroup p K).log` in a degree `m` outside
`{p ^ (2 * k) | k : ℕ}` vanishes. -/
theorem coeff_log_hondaQuadFormalGroup_eq_zero (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [Algebra ℚ K] {m : ℕ} (hm : ∀ k : ℕ, p ^ (2 * k) ≠ m) :
    PowerSeries.coeff m (hondaQuadFormalGroup p K).log = 0 :=
  FormalGroup.coeff_log_hondaFormalGroup_eq_zero p ⟨2, by decide⟩
    (fun k hk ↦ hm k (mul_comm k 2 ▸ hk))

/-- Functional equation `L(X) - p⁻¹ • L(X ^ (p ^ 2)) = X` for the logarithm `L` of
`hondaQuadFormalGroup p K`. -/
theorem log_hondaQuadFormalGroup_sub_inv_smul_expand (p : ℕ) [Fact p.Prime] (K : Type*)
    [CommRing K] [Algebra ℚ K] :
    (hondaQuadFormalGroup p K).log - (p : ℚ)⁻¹ • PowerSeries.expand (p ^ 2)
      (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero) (hondaQuadFormalGroup p K).log =
      PowerSeries.X :=
  FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand p ⟨2, by decide⟩

section HondaQuadEndo

variable (p : ℕ) [Fact p.Prime]

private lemma frobenius_mapsTo_integerRing :
    Set.MapsTo (unramifiedQuadExtFrob p).toRingHom
      (𝒪[unramifiedQuadExt p] : Set (unramifiedQuadExt p))
      (𝒪[unramifiedQuadExt p] : Set (unramifiedQuadExt p)) := fun x hx ↦ by
  have h := ((unramifiedQuadExtFrob p).integerRingEquiv ⟨x, hx⟩).2
  rwa [AlgEquiv.integerRingEquiv_apply, AlgEquiv.coe_smul_integerRing] at h

private lemma frobenius_sub_pow_mem_p_mul :
    ∀ x ∈ (𝒪[unramifiedQuadExt p] : Set (unramifiedQuadExt p)),
      ∃ b ∈ (𝒪[unramifiedQuadExt p] : Set (unramifiedQuadExt p)),
        (unramifiedQuadExtFrob p).toRingHom x - x ^ p = (p : unramifiedQuadExt p) * b := by
  intro x hx; let y : 𝒪[unramifiedQuadExt p] := ⟨x, hx⟩
  have hval := TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := ℚ_[p]) y
  rw [Padic.natCard_residueField p] at hval
  let z : 𝒪[unramifiedQuadExt p] := (unramifiedQuadExtFrob p).integerRingEquiv y - y ^ p
  have hz_coe : (z : unramifiedQuadExt p) = (unramifiedQuadExtFrob p).toRingHom x - x ^ p := by
    simp [z, y]
  have hz_mem : z ∈ IsLocalRing.maximalIdeal 𝒪[unramifiedQuadExt p] :=
    (Valuation.mem_maximalIdeal_iff (v := ValuativeRel.valuation (unramifiedQuadExt p))).2
      (hz_coe ▸ hval)
  rw [(irreducible_natCast_unramifiedQuadExtInt p).maximalIdeal_eq,
    Ideal.mem_span_singleton] at hz_mem
  obtain ⟨b, hb⟩ := hz_mem
  exact ⟨(b : unramifiedQuadExt p), b.2, by rw [← hz_coe, hb, MulMemClass.coe_mul]; rfl⟩

private lemma p_mul_quadParam_mem (i : ℕ) :
    (p : unramifiedQuadExt p) * (if i = 2 then (p : unramifiedQuadExt p)⁻¹ else 0) ∈
      (𝒪[unramifiedQuadExt p] : Set (unramifiedQuadExt p)) := by
  by_cases hi : i = 2
  · rw [ite_eq_left hi, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
    exact one_mem _
  · rw [ite_eq_right hi, mul_zero]; exact zero_mem _

private lemma functionalEquationSum_hondaQuadLog :
    (TauCeti.functionalEquationSum p (unramifiedQuadExtFrob p).toRingHom
        (fun i ↦ if i = 2 then (p : unramifiedQuadExt p)⁻¹ else 0)
        (hondaQuadFormalGroup p (unramifiedQuadExt p)).log :
      PowerSeries (unramifiedQuadExt p)) =
      (p : ℚ)⁻¹ • PowerSeries.expand (p ^ 2)
        (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
        (hondaQuadFormalGroup p (unramifiedQuadExt p)).log := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [TauCeti.powerSeries_coeff_functionalEquationSum, PowerSeries.coeff_smul]
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 (Fact.out : p.Prime).ne_zero
  by_cases hn2 : 2 ≤ n
  · rw [Finset.sum_eq_single 2 (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_Icc.2 ⟨by decide, hn2⟩) h), ite_eq_left rfl]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      have hfrob : ((unramifiedQuadExtFrob p).toRingHom ^ 2)
          (PowerSeries.coeff (p ^ 2 * k / p ^ 2)
            (hondaQuadFormalGroup p (unramifiedQuadExt p)).log) =
          PowerSeries.coeff k (hondaQuadFormalGroup p (unramifiedQuadExt p)).log := by
        rw [Nat.mul_div_cancel_left k (pow_pos (Fact.out : p.Prime).pos 2)]
        by_cases hk : ∃ j : ℕ, p ^ (2 * j) = k
        · obtain ⟨j, rfl⟩ := hk
          rw [coeff_log_hondaQuadFormalGroup_pow_mul]; exact map_ratCast _ _
        · push Not at hk
          rw [coeff_log_hondaQuadFormalGroup_eq_zero p (unramifiedQuadExt p) hk, map_zero]
      rw [hfrob, PowerSeries.coeff_expand_mul _ hp2_ne, Algebra.smul_def, eq_ratCast, Rat.cast_inv,
        Rat.cast_natCast]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ hp2_ne _ hdvd, smul_zero, mul_zero]
  · have hn_lt : n < 2 := Nat.lt_of_not_le hn2
    have hsum : ∑ i ∈ Finset.Icc 1 n, (if i = 2 then (p : unramifiedQuadExt p)⁻¹ else 0) *
        (if p ^ i ∣ n then ((unramifiedQuadExtFrob p).toRingHom ^ i) (PowerSeries.coeff (n / p ^ i)
          (hondaQuadFormalGroup p (unramifiedQuadExt p)).log) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi2 : i ≠ 2 := by rw [Finset.mem_Icc] at hi; omega
        simp [hi2]
    rw [hsum]; rcases Nat.lt_succ_iff_lt_or_eq.1 hn_lt with hn0 | rfl
    · obtain rfl : n = 0 := Nat.lt_one_iff.1 hn0; simp
    · have hndvd : ¬ (p ^ 2 ∣ 1) := by
        rw [Nat.dvd_one]; exact (Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt).ne'
      rw [PowerSeries.coeff_expand_of_not_dvd _ hp2_ne _ hndvd, smul_zero]

private lemma functionalEquationSum_smul_quad
    (c : unramifiedQuadExt p) (h : PowerSeries (unramifiedQuadExt p)) :
    (TauCeti.functionalEquationSum p (unramifiedQuadExtFrob p).toRingHom
        (fun i ↦ if i = 2 then (p : unramifiedQuadExt p)⁻¹ else 0) (c • h) :
      PowerSeries (unramifiedQuadExt p)) =
      c • (TauCeti.functionalEquationSum p (unramifiedQuadExtFrob p).toRingHom
        (fun i ↦ if i = 2 then (p : unramifiedQuadExt p)⁻¹ else 0) h :
        PowerSeries (unramifiedQuadExt p)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [TauCeti.powerSeries_coeff_functionalEquationSum, PowerSeries.coeff_smul,
    TauCeti.powerSeries_coeff_functionalEquationSum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 2
  · subst hi; simp only [↓reduceIte]
    have hc : ((unramifiedQuadExtFrob p).toRingHom ^ 2) c = c := by simp [sq]
    split_ifs <;> simp [map_mul, mul_left_comm]
  · simp [hi]

/-- Integrality of the power series coefficients of the candidate endomorphism `[a]` on
`hondaQuadFormalGroup p (unramifiedQuadExt p)` via Hazewinkel's functional equation lemma. -/
theorem coeff_ofCoeffOne_hondaQuad_mem (a : 𝒪[unramifiedQuadExt p]) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.FormalGroupHom.ofCoeffOne
      (hondaQuadFormalGroup p (unramifiedQuadExt p))
      (hondaQuadFormalGroup p (unramifiedQuadExt p)) (a : unramifiedQuadExt p)).toPowerSeries ∈
      𝒪[unramifiedQuadExt p] := by
  set F := unramifiedQuadExt p; set G := hondaQuadFormalGroup p F
  set ψ := TauCeti.FormalGroupHom.ofCoeffOne G G (a : F)
  have hlog_fe : TauCeti.SatisfiesFunctionalEquation p (unramifiedQuadExtFrob p).toRingHom
      (fun i ↦ if i = 2 then (p : F)⁻¹ else 0) (𝒪[F] : Subring F) (G.log : PowerSeries F) := by
    rw [TauCeti.powerSeries_satisfiesFunctionalEquation_iff]; intro m
    have hsub : G.log - (TauCeti.functionalEquationSum p (unramifiedQuadExtFrob p).toRingHom
        (fun i ↦ if i = 2 then (p : F)⁻¹ else 0) G.log : PowerSeries F) = PowerSeries.X := by
      rw [functionalEquationSum_hondaQuadLog, log_hondaQuadFormalGroup_sub_inv_smul_expand]
    rw [hsub, PowerSeries.coeff_X]; split_ifs <;> [exact one_mem _; exact zero_mem _]
  suffices hmv : ∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d ψ.toPowerSeries ∈ (𝒪[F] : Subring F) from
    hmv (Finsupp.single () n)
  rw [← TauCeti.satisfiesFunctionalEquation_subst_iff (frobenius_mapsTo_integerRing p)
    (frobenius_sub_pow_mem_p_mul p) (p_mul_quadParam_mem p) G.constantCoeff_log
    ⟨1, one_mem _, by simp⟩ hlog_fe ψ.zero_constantCoeff,
    TauCeti.FormalGroupHom.subst_log ψ, TauCeti.FormalGroupHom.coeff_one_ofCoeffOne,
    TauCeti.powerSeries_satisfiesFunctionalEquation_iff]
  intro m
  have hsub : ((a : F) • G.log) -
      (TauCeti.functionalEquationSum p (unramifiedQuadExtFrob p).toRingHom
        (fun i ↦ if i = 2 then (p : F)⁻¹ else 0) ((a : F) • G.log) : PowerSeries F) =
      (a : F) • PowerSeries.X := by
    rw [functionalEquationSum_smul_quad, ← smul_sub, functionalEquationSum_hondaQuadLog,
      log_hondaQuadFormalGroup_sub_inv_smul_expand]
  rw [hsub, PowerSeries.coeff_smul, PowerSeries.coeff_X]
  split_ifs
  · rw [smul_eq_mul, mul_one]; exact a.2
  · rw [smul_zero]; exact zero_mem _

/-- The formal `𝒪[unramifiedQuadExt p]`-endomorphism `[a]` of
`hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]` with tangent scalar `a`. -/
noncomputable def hondaQuadEndo (a : 𝒪[unramifiedQuadExt p]) :
    TauCeti.FormalGroupHom (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p])
      (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]) :=
  let ψ := TauCeti.FormalGroupHom.ofCoeffOne (hondaQuadFormalGroup p (unramifiedQuadExt p))
    (hondaQuadFormalGroup p (unramifiedQuadExt p)) (a : unramifiedQuadExt p)
  let g : PowerSeries 𝒪[unramifiedQuadExt p] := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n ψ.toPowerSeries, coeff_ofCoeffOne_hondaQuad_mem p a n⟩
  have htp := congrArg FormalGroup.toPowerSeries
    (map_hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p].subtype)
  let f : TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map 𝒪[unramifiedQuadExt p].subtype)
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map 𝒪[unramifiedQuadExt p].subtype) :=
    { toPowerSeries := ψ.toPowerSeries, zero_constantCoeff := ψ.zero_constantCoeff,
      hom := by rw [htp]; exact ψ.hom }
  PaperLib.FormalGroupHom.ofMap 𝒪[unramifiedQuadExt p].subtype
    𝒪[unramifiedQuadExt p].subtype_injective g f (PowerSeries.ext fun n ↦ by simp [g, f])

/-- Base change of `(hondaQuadEndo p a).toPowerSeries` to `unramifiedQuadExt p` equals
`exp_F(a · log_F(X))`. -/
theorem hondaQuadEndo_toPowerSeries_map (a : 𝒪[unramifiedQuadExt p]) :
    (hondaQuadEndo p a).toPowerSeries.map 𝒪[unramifiedQuadExt p].subtype =
      PowerSeries.subst ((a : unramifiedQuadExt p) •
        (hondaQuadFormalGroup p (unramifiedQuadExt p)).log)
        (hondaQuadFormalGroup p (unramifiedQuadExt p)).exp := by
  dsimp only [hondaQuadEndo]; rw [PaperLib.FormalGroupHom.ofMap_toPowerSeries]
  refine PowerSeries.ext fun n ↦ ?_; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact congrArg (PowerSeries.coeff n) (TauCeti.FormalGroupHom.ofCoeffOne_toPowerSeries
    (F := hondaQuadFormalGroup p (unramifiedQuadExt p))
    (G := hondaQuadFormalGroup p (unramifiedQuadExt p)) (a : unramifiedQuadExt p))

/-- The linear coefficient of `hondaQuadEndo p a` is `a`. -/
@[simp, grind =]
theorem hondaQuadEndo_coeff_one (a : 𝒪[unramifiedQuadExt p]) :
    PowerSeries.coeff 1 (hondaQuadEndo p a).toPowerSeries = a := by
  apply 𝒪[unramifiedQuadExt p].subtype_injective
  have h1 := congrArg (PowerSeries.coeff 1) (hondaQuadEndo_toPowerSeries_map p a)
  rw [PowerSeries.coeff_map] at h1
  rw [h1, ← TauCeti.FormalGroupHom.ofCoeffOne_toPowerSeries
    (F := hondaQuadFormalGroup p (unramifiedQuadExt p))
    (G := hondaQuadFormalGroup p (unramifiedQuadExt p)) (a : unramifiedQuadExt p),
    TauCeti.FormalGroupHom.coeff_one_ofCoeffOne]; rfl

/-- `hondaQuadEndo p 0 = 0`. -/
@[simp, grind =]
theorem hondaQuadEndo_zero : hondaQuadEndo p 0 = 0 := by
  refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
  apply 𝒪[unramifiedQuadExt p].subtype_injective
  have h := congrArg (PowerSeries.coeff n) (hondaQuadEndo_toPowerSeries_map p 0)
  rw [PowerSeries.coeff_map, Subring.coe_zero, zero_smul,
    PowerSeries.subst_zero_of_constantCoeff_zero
      (hondaQuadFormalGroup p (unramifiedQuadExt p)).constantCoeff_exp] at h
  simpa using h

/-- `hondaQuadEndo p 1 = 1`. -/
@[simp, grind =]
theorem hondaQuadEndo_one : hondaQuadEndo p 1 = 1 := by
  refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
  apply 𝒪[unramifiedQuadExt p].subtype_injective
  have h := congrArg (PowerSeries.coeff n) (hondaQuadEndo_toPowerSeries_map p 1)
  rw [PowerSeries.coeff_map, OneMemClass.coe_one, one_smul, FormalGroup.subst_log_exp] at h
  rw [h, PaperLib.FormalGroupHom.one_def, TauCeti.FormalGroupHom.id_toPowerSeries]
  simp only [PowerSeries.coeff_X]; split_ifs <;> simp

private theorem hondaQuadEndo_ext {f g : TauCeti.FormalGroupHom
    (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p])
    (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p])}
    (h1 : PowerSeries.coeff 1 f.toPowerSeries = PowerSeries.coeff 1 g.toPowerSeries) :
    f = g := by
  refine TauCeti.FormalGroupHom.ext (PowerSeries.ext fun n ↦ ?_)
  apply 𝒪[unramifiedQuadExt p].subtype_injective
  have htp := congrArg FormalGroup.toPowerSeries
    (map_hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p].subtype)
  let lift : TauCeti.FormalGroupHom (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p])
      (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]) →
      TauCeti.FormalGroupHom (hondaQuadFormalGroup p (unramifiedQuadExt p))
        (hondaQuadFormalGroup p (unramifiedQuadExt p)) := fun φ ↦
    { toPowerSeries := (φ.map 𝒪[unramifiedQuadExt p].subtype).toPowerSeries,
      zero_constantCoeff := (φ.map 𝒪[unramifiedQuadExt p].subtype).zero_constantCoeff,
      hom := by rw [← htp]; exact (φ.map 𝒪[unramifiedQuadExt p].subtype).hom }
  have hfg : lift f = lift g := by
    apply TauCeti.FormalGroupHom.coeff_one_injective; dsimp only [lift]
    rw [TauCeti.FormalGroupHom.map_toPowerSeries, TauCeti.FormalGroupHom.map_toPowerSeries,
      PowerSeries.coeff_map, PowerSeries.coeff_map, h1]
  have hn := congrArg (fun φ ↦ PowerSeries.coeff n φ.toPowerSeries) hfg; dsimp only [lift] at hn
  rwa [TauCeti.FormalGroupHom.map_toPowerSeries, TauCeti.FormalGroupHom.map_toPowerSeries,
    PowerSeries.coeff_map, PowerSeries.coeff_map] at hn

/-- `hondaQuadEndo p` preserves addition. -/
@[simp, grind =]
theorem hondaQuadEndo_add (a b : 𝒪[unramifiedQuadExt p]) :
    hondaQuadEndo p (a + b) = hondaQuadEndo p a + hondaQuadEndo p b := by
  apply hondaQuadEndo_ext p
  rw [hondaQuadEndo_coeff_one, ← PaperLib.FormalGroupHom.tangent_def,
    PaperLib.FormalGroupHom.tangent_add, PaperLib.FormalGroupHom.tangent_def,
    PaperLib.FormalGroupHom.tangent_def, hondaQuadEndo_coeff_one, hondaQuadEndo_coeff_one]

/-- `hondaQuadEndo p` preserves multiplication. -/
@[simp, grind =]
theorem hondaQuadEndo_mul (a b : 𝒪[unramifiedQuadExt p]) :
    hondaQuadEndo p (a * b) = hondaQuadEndo p a * hondaQuadEndo p b := by
  apply hondaQuadEndo_ext p
  rw [hondaQuadEndo_coeff_one, ← PaperLib.FormalGroupHom.tangent_def,
    PaperLib.FormalGroupHom.tangent_mul, PaperLib.FormalGroupHom.tangent_def,
    PaperLib.FormalGroupHom.tangent_def, hondaQuadEndo_coeff_one, hondaQuadEndo_coeff_one]

/-- `hondaQuadEndo p` bundled as a ring homomorphism into formal endomorphisms. -/
noncomputable def hondaQuadEndoRingHom :
    𝒪[unramifiedQuadExt p] →+*
      TauCeti.FormalGroupHom (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p])
        (hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]) where
  toFun := hondaQuadEndo p; map_zero' := hondaQuadEndo_zero p; map_one' := hondaQuadEndo_one p
  map_add' := hondaQuadEndo_add p; map_mul' := hondaQuadEndo_mul p

/-- `𝒪[unramifiedQuadExt p]`-module structure on
`FormalGroupHom ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map _) (𝔾ₘ (R := 𝓞_ℂ_[p]))`
by precomposition with `(hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p)`. -/
noncomputable instance instModuleUnramifiedQuadExtIntFormalGroupHom :
    Module 𝒪[unramifiedQuadExt p]
      (TauCeti.FormalGroupHom
        ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
          (unramifiedQuadExtIntToPadicComplexInt p))
        (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p]))) where
  smul a h := h.comp ((hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p))
  one_smul h := by
    change h.comp ((hondaQuadEndo p 1).map _) = h
    rw [hondaQuadEndo_one, PaperLib.FormalGroupHom.one_def,
      TauCeti.FormalGroupHom.map_id, TauCeti.FormalGroupHom.comp_id]
  mul_smul a b h := by
    change h.comp ((hondaQuadEndo p (a * b)).map _) =
      (h.comp ((hondaQuadEndo p b).map _)).comp ((hondaQuadEndo p a).map _)
    rw [mul_comm a b, hondaQuadEndo_mul, PaperLib.FormalGroupHom.mul_def,
      TauCeti.FormalGroupHom.map_comp, TauCeti.FormalGroupHom.comp_assoc]
  smul_zero _ := PaperLib.FormalGroupHom.zero_comp _
  smul_add _ h₁ h₂ := PaperLib.FormalGroupHom.add_comp h₁ h₂ _
  add_smul a b h := by
    change h.comp ((hondaQuadEndo p (a + b)).map _) =
      h.comp ((hondaQuadEndo p a).map _) + h.comp ((hondaQuadEndo p b).map _)
    rw [hondaQuadEndo_add, PaperLib.FormalGroupHom.map_add, PaperLib.FormalGroupHom.comp_add]
  zero_smul h := by
    change h.comp ((hondaQuadEndo p 0).map _) = 0
    rw [hondaQuadEndo_zero, PaperLib.FormalGroupHom.map_zero, PaperLib.FormalGroupHom.comp_zero]

/-- Definitional unfolding of scalar multiplication on `FormalGroupHom` into `𝔾ₘ`. -/
theorem smul_formalGroupHom_def (a : 𝒪[unramifiedQuadExt p])
    (h : TauCeti.FormalGroupHom
      ((hondaQuadFormalGroup p 𝒪[unramifiedQuadExt p]).map
        (unramifiedQuadExtIntToPadicComplexInt p))
      (FormalGroup.𝔾ₘ (R := 𝓞_ℂ_[p]))) :
    a • h = h.comp ((hondaQuadEndo p a).map (unramifiedQuadExtIntToPadicComplexInt p)) := rfl

end HondaQuadEndo

end HondaQuadFormalGroup

end LubinTate
