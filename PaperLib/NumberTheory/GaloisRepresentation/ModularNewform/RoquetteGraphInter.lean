module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteCorrespondences
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler

import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Graph Places, Differential Quotients, and Local/Global Graph Intersections

Over an algebraically closed field `Ω` and one-variable algebraic function fields `M / Ω`, `F / Ω`,
this module develops the graph places `Γ_f` and intersection multiplicities for finite morphisms
`f : F →ₐ[Ω] M`:

1. **Graph places and evaluation**: `graphPlace hM hF f` (`Γ_f`), `evalAtGraph hM hF f`,
   separating uniformizer property `(Γ_f).ord (1 ⊗ t - f t ⊗ 1) = 1`, uniformizer rigidity for
   algebra maps, and the differential quotient identity
   `evalAtGraph f ((1 ⊗ t - f t ⊗ 1) / (1 ⊗ u - f u ⊗ 1)) = f (dt / du)`.
2. **Local and global graph intersection**: `primePlaceInter`, `localGraphInter`, and
   `graphInter hM hF f : Divisor M (DoubleField Ω M F) →+ ℤ`, with self-intersection
   `graphInter f (ofPoint Γ_f) = algFinrank f * (2 - 2 * genus Ω F)`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField Polynomial TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

/-! ### 1. Graph Places, Residue Evaluation, and Differential Quotients -/

section GraphPlace

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

omit [IsAlgClosed Ω] in
/-- Functoriality of `placeRestrictAlgHom` under composition of `Ω`-algebra homomorphisms. -/
theorem placeRestrictAlgHom_comp {K₁ K₂ K₃ : Type u} [Field K₁] [Field K₂] [Field K₃]
    [Algebra Ω K₁] [Algebra Ω K₂] [Algebra Ω K₃]
    (h₁ : IsFunctionField Ω K₁) (h₂ : IsFunctionField Ω K₂) (h₃ : IsFunctionField Ω K₃)
    (α : K₁ →ₐ[Ω] K₂) (β : K₂ →ₐ[Ω] K₃) (w : Place Ω K₃) :
    placeRestrictAlgHom h₁ h₃ (β.comp α) w =
      placeRestrictAlgHom h₁ h₂ α (placeRestrictAlgHom h₂ h₃ β w) := by
  let _ := α.toRingHom.toAlgebra
  let _ := β.toRingHom.toAlgebra
  let _ := (β.comp α).toRingHom.toAlgebra
  have _ : IsScalarTower Ω K₁ K₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ : IsScalarTower Ω K₂ K₃ := IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
  have _ : IsScalarTower Ω K₁ K₃ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((β.comp α).commutes c).symm
  have _ : IsScalarTower K₁ K₂ K₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField h₁ h₂ α
  have _ := finiteDimensional_of_isFunctionField h₂ h₃ β
  have _ := finiteDimensional_of_isFunctionField h₁ h₃ (β.comp α)
  exact (Place.restrict_restrict (k₀ := Ω) (k₁ := Ω) (k₂ := Ω) (F₀ := K₁) (F₁ := K₂) w).symm

/-- The graph place `Γ_f : NonConstPlace Ω M F` of a morphism `f : F →ₐ[Ω] M`. -/
@[expose] noncomputable def graphPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) : NonConstPlace Ω M F :=
  spanPlace hM hF hM (AlgHom.id Ω M) f

/-- Canonical `M`-algebra equivalence `PrimeCorrField (graphPlace hM hF f) ≃ₐ[M] M`. -/
noncomputable def graphResidueEquiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) :
    PrimeCorrField (graphPlace hM hF f) ≃ₐ[M] M := by
  let g := spanEmbed hM hF hM (AlgHom.id Ω M) f
  have hL : ∀ m : M, g (algebraMap M (PrimeCorrField (graphPlace hM hF f)) m) = m := fun m ↦
    AlgHom.congr_fun (spanEmbed_leftHom hM hF hM (AlgHom.id Ω M) f) m
  exact AlgEquiv.ofBijective { toRingHom := g.toRingHom, commutes' := hL }
    ⟨g.injective, fun m ↦ ⟨algebraMap M _ m, hL m⟩⟩

theorem graphPlace_degree (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) :
    (graphPlace hM hF f).1.degree = 1 := by
  rw [Place.degree_eq_finrank]
  exact (graphResidueEquiv hM hF f).toLinearEquiv.finrank_eq.trans (Module.finrank_self M)

/-- Evaluation `M`-algebra homomorphism `(graphPlace hM hF f).1.integers →ₐ[M] M`. -/
noncomputable def evalAtGraph (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) :
    (graphPlace hM hF f).1.integers →ₐ[M] M :=
  (graphResidueEquiv hM hF f).toAlgHom.comp
    { toRingHom := IsLocalRing.residue (graphPlace hM hF f).1.integers
      commutes' := fun _ ↦ rfl }

theorem evalAtGraph_algebraMap_tmul (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (m : M) (y : F) :
    evalAtGraph hM hF f ⟨algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (m ⊗ₜ[Ω] y),
      (graphPlace hM hF f).2 (m ⊗ₜ[Ω] y)⟩ = m * f y := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  have hres : (IsLocalRing.residue (graphPlace hM hF f).1.integers
      ⟨algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (m ⊗ₜ[Ω] y),
        (graphPlace hM hF f).2 (m ⊗ₜ[Ω] y)⟩ : PrimeCorrField (graphPlace hM hF f)) =
      (graphPlace hM hF f).1.quotientRingEquivResidueField (graphPlace hM hF f).2
        (Ideal.Quotient.mk _ (m ⊗ₜ[Ω] y)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply]
  change spanEmbed hM hF hM (AlgHom.id Ω M) f
    (IsLocalRing.residue (graphPlace hM hF f).1.integers _) = m * f y
  rw [hres]
  exact (spanEmbed_apply_mk hM hF hM (AlgHom.id Ω M) f (m ⊗ₜ[Ω] y)).trans
    (by rw [Algebra.TensorProduct.lift_tmul]; rfl)

theorem evalAtGraph_includeLeft (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (m : M) :
    evalAtGraph hM hF f ⟨includeLeftDF Ω M F m,
      (graphPlace hM hF f).1.algebraMap_mem_integers m⟩ = m := by
  have h := evalAtGraph_algebraMap_tmul hM hF f m 1
  rw [map_one, mul_one] at h
  convert h using 2; ext; simp [algebraMap_tmul_eq]

theorem evalAtGraph_includeRight (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (y : F) :
    evalAtGraph hM hF f ⟨includeRightDF Ω M F y, by
      have := (graphPlace hM hF f).2 ((1 : M) ⊗ₜ[Ω] y)
      rwa [algebraMap_tmul_eq, map_one, one_mul] at this⟩ = f y := by
  have h := evalAtGraph_algebraMap_tmul hM hF f 1 y
  rw [one_mul] at h
  convert h using 2; ext; simp [algebraMap_tmul_eq]

theorem evalAtGraph_eq_zero_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (z : (graphPlace hM hF f).1.integers) :
    evalAtGraph hM hF f z = 0 ↔
      (graphPlace hM hF f).1.valuation (z : DoubleField Ω M F) < 1 :=
  (map_eq_zero_iff (graphResidueEquiv hM hF f) (graphResidueEquiv hM hF f).injective).trans
    ((IsLocalRing.residue_eq_zero_iff (R := (graphPlace hM hF f).1.integers) z).trans
      (graphPlace hM hF f).1.mem_maximalIdeal_iff_valuation_lt_one)

theorem graphPlace_valuation_eq_one_of_evalAtGraph_ne_zero (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M)
    (z : (graphPlace hM hF f).1.integers) (hz : evalAtGraph hM hF f z ≠ 0) :
    (graphPlace hM hF f).1.valuation (z : DoubleField Ω M F) = 1 :=
  le_antisymm ((graphPlace hM hF f).1.mem_integers_iff.mp z.2)
    (not_lt.mp ((evalAtGraph_eq_zero_iff hM hF f z).not.mp hz))

theorem graphPlace_eq_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (v : NonConstPlace Ω M F) :
    v = graphPlace hM hF f ↔ PrimeCorrField.rightHom v = (PrimeCorrField.leftHom v).comp f := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  constructor
  · rintro rfl
    ext y
    apply (graphResidueEquiv hM hF f).injective
    have h1 := AlgHom.congr_fun (spanEmbed_rightHom hM hF hM (AlgHom.id Ω M) f) y
    have h2 := AlgHom.congr_fun (spanEmbed_leftHom hM hF hM (AlgHom.id Ω M) f) (f y)
    exact h1.trans h2.symm
  · intro hEq
    apply (nonConstPlaceEquivPrime hF).injective
    apply IsDedekindDomain.HeightOneSpectrum.ext
    have hL : (nonConstPlaceEquivPrime hF v).asIdeal = (v.1.center v.2).asIdeal :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (Place.heightOneSpectrumEquiv_apply M (DoubleField Ω M F) v)
    have hR : (nonConstPlaceEquivPrime hF (graphPlace hM hF f)).asIdeal =
        RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id Ω M) f
          (fun _ _ ↦ Commute.all _ _)).toRingHom := by
      dsimp only [graphPlace]; rw [nonConstPlaceEquivPrime_spanPlace]; rfl
    rw [hL, hR]
    have hval : ∀ r : M ⊗[Ω] F, (v.1.residueRingHom v.2 r : PrimeCorrField v) =
        PrimeCorrField.leftHom v
          (Algebra.TensorProduct.lift (AlgHom.id Ω M) f (fun _ _ ↦ Commute.all _ _) r) := by
      intro r
      induction r using TensorProduct.inductionOn with
      | tmul m y =>
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_mul,
          show (m ⊗ₜ[Ω] y : M ⊗[Ω] F) = (m ⊗ₜ[Ω] (1 : F)) * ((1 : M) ⊗ₜ[Ω] y) by simp, map_mul]
        congr 1
        · rw [Place.residueRingHom_apply, ← Place.residueHom_apply]
          exact (v.1.residueHom v.2).commutes m
        · rw [Place.residueRingHom_apply, ← Place.residueHom_apply,
            ← PrimeCorrField.rightHom_apply, hEq, AlgHom.comp_apply]
      | add x y h₁ h₂ =>
        have hadd : (v.1.residueRingHom v.2 (x + y) : PrimeCorrField v) =
            (v.1.residueRingHom v.2 x : PrimeCorrField v) +
              (v.1.residueRingHom v.2 y : PrimeCorrField v) :=
          map_add (v.1.residueRingHom v.2) x y
        rw [hadd, map_add, map_add, h₁, h₂]; rfl
    ext r
    have hres_iff : r ∈ (v.1.center v.2).asIdeal ↔
        (v.1.residueRingHom v.2 r : PrimeCorrField v) = 0 := by
      rw [← Place.quotientRingEquivResidueField_mk v.1 v.2 r,
        map_eq_zero_iff _ (v.1.quotientRingEquivResidueField v.2).injective,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [hres_iff, RingHom.mem_ker, hval r]
    exact map_eq_zero_iff (PrimeCorrField.leftHom v) (PrimeCorrField.leftHom v).injective

/-- **Uniformizer rigidity**: two `Ω`-algebra embeddings `F →ₐ[Ω] E` that pull back a place `w`
to the same place `Q` and agree on a uniformizer `u` of `Q` are identical. -/
theorem algHom_eq_of_restrict_eq_of_uniformizer {E : Type u} [Field E] [Algebra Ω E]
    (hF : IsFunctionField Ω F) (hE : IsFunctionField Ω E) (α β : F →ₐ[Ω] E) (w : Place Ω E)
    {Q : Place Ω F} (hα : placeRestrictAlgHom hF hE α w = Q)
    (hβ : placeRestrictAlgHom hF hE β w = Q) {u : F} (hu : Q.ord u = 1) (hEq : α u = β u) :
    α = β := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at hu; omega
  have hwα : ∀ x : F, x ∈ Q.integers → α x ∈ w.integers := fun x hx ↦ by
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE α
    have h1 : w.restrict Ω F = Q := hα
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) w x).mp (h1 ▸ hx)
  have hwβ : ∀ x : F, x ∈ Q.integers → β x ∈ w.integers := fun x hx ↦ by
    let _ := β.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE β
    have h1 : w.restrict Ω F = Q := hβ
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) w x).mp (h1 ▸ hx)
  have hwu : w.valuation (α u) ≤ WithZero.exp (-1 : ℤ) := by
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE α
    have hord : w.ord (α u) = (Place.ramificationIdx F w : ℤ) * Q.ord u := by
      have h1 : w.restrict Ω F = Q := hα
      rw [← h1]; exact Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := w) u
    have hpos : 1 ≤ w.ord (α u) := by
      rw [hord, hu, mul_one]; exact_mod_cast Place.ramificationIdx_pos F w
    rw [w.valuation_eq_exp_neg_ord ((map_ne_zero α).mpr hu0), WithZero.exp_le_exp]; omega
  have hbound : ∀ n : ℕ, ∀ x : F, x ∈ Q.integers →
      w.valuation (α x - β x) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n; induction n with
    | zero =>
      intro x hx; simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact w.mem_integers_iff.mp (sub_mem (hwα x hx) (hwβ x hx))
    | succ n ih =>
      intro x hx
      let c : Ω := evalAtPlace hF Q ⟨x, hx⟩
      have hsub_lt : Q.valuation (x - algebraMap Ω F c) < 1 :=
        (evalAtPlace_eq_zero_iff hF Q ⟨x - algebraMap Ω F c,
          sub_mem hx (Q.algebraMap_mem_integers c)⟩).mp (by
          rw [show (⟨x - algebraMap Ω F c, _⟩ : Q.integers) =
            ⟨x, hx⟩ - algebraMap Ω Q.integers c from Subtype.ext rfl, map_sub,
            evalAtPlace_algebraMap, sub_self])
      let g : F := (x - algebraMap Ω F c) / u
      have hg : g ∈ Q.integers := by
        rw [Q.mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (x - algebraMap Ω F c) 0 with h0 | hne
        · simp [g, h0]
        · have hpos : 0 < Q.ord (x - algebraMap Ω F c) :=
            (Q.valuation_lt_one_iff_ord_pos hne).mp hsub_lt
          rw [Q.ord_div hne hu0, hu]; omega
      have hdecomp : α x - β x = (α g - β g) * α u := by
        have hx_eq : x = algebraMap Ω F c + g * u := by simp [g, div_mul_cancel₀ _ hu0]
        conv_lhs => rw [hx_eq]
        rw [map_add, map_add, map_mul, map_mul, α.commutes, β.commutes, hEq]; ring
      rw [hdecomp, map_mul]
      calc w.valuation (α g - β g) * w.valuation (α u)
          ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (-1 : ℤ) :=
            mul_le_mul' (ih g hg) hwu
        _ = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; push_cast; ring
  have hInt : ∀ x : F, x ∈ Q.integers → α x = β x := fun x hx ↦ by
    by_contra hne
    have hsub : α x - β x ≠ 0 := sub_ne_zero.mpr hne
    let k : ℕ := (w.ord (α x - β x)).toNat + 1
    have hle := hbound k x hx
    rw [w.valuation_eq_exp_neg_ord hsub, WithZero.exp_le_exp] at hle
    have : 0 ≤ w.ord (α x - β x) :=
      w.mem_integers_iff_ord_nonneg.mp (sub_mem (hwα x hx) (hwβ x hx))
    omega
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Q.integers) x
  simp only [map_div₀]
  exact congrArg₂ (· / ·) (hInt a a.2) (hInt b b.2)

/-- Over `RatFunc Ω`, the graph place `Γ_f` corresponds to the monic linear polynomial
`X - C (f X)` under `doubleFieldRatFuncEquiv`. -/
theorem graphPlace_ratFunc_eq (hM : IsFunctionField Ω M) [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : RatFunc Ω →ₐ[Ω] M) :
    (graphPlace hM (IsFunctionField.ratFunc Ω) f).1 =
      Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (f RatFunc.X))) := by
  let hRF := IsFunctionField.ratFunc Ω
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let p : M[X] := Polynomial.X - Polynomial.C (f RatFunc.X)
  have hp : Irreducible p := Polynomial.irreducible_X_sub_C (f RatFunc.X)
  let w : Place M (DoubleField Ω M (RatFunc Ω)) :=
    Place.mapEquiv e.symm (Place.adicOfIrreducible hp)
  have hw_ord : w.ord (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
      includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) = 1 := by
    rw [show w = (Place.adicOfIrreducible hp).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, map_sub, doubleFieldRatFuncEquiv_includeRight_X,
      show e (includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) = RatFunc.C (f RatFunc.X) from
        e.commutes (f RatFunc.X),
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hp hp, ite_eq_left Associated.rfl]
  have hw_nc : w ∉ Set.range (constPlace M hRF) := by
    rintro ⟨Q, hQ⟩
    have h1 : w.valuation (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
        includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) < 1 :=
      (w.valuation_lt_one_iff_ord_pos (fun h0 ↦ by rw [h0, w.ord_zero] at hw_ord; omega)).mpr
        (by omega)
    have hX : w.valuation (includeRightDF Ω M (RatFunc Ω) RatFunc.X) ≤ 1 := by
      have hL : w.valuation (includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) ≤ 1 :=
        w.mem_integers_iff.mp (w.algebraMap_mem_integers _)
      have htri := w.valuation.map_add_le_max'
        (includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X))
        (includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X))
      rw [sub_add_cancel] at htri; exact htri.trans (max_le h1.le hL)
    have hQX : (RatFunc.X : RatFunc Ω) ∈ Q.integers := by
      rw [Q.mem_integers_iff, ← constPlace_valuation_includeRight (K := M) hRF Q, hQ]; exact hX
    let c : Ω := evalAtPlace hRF Q ⟨RatFunc.X, hQX⟩
    have hXc : w.valuation (includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c)) < 1 := by
      rw [← hQ, constPlace_valuation_includeRight]
      exact (evalAtPlace_eq_zero_iff hRF Q ⟨RatFunc.X - RatFunc.C c,
        sub_mem hQX (Q.algebraMap_mem_integers c)⟩).mp (by
        rw [show (⟨RatFunc.X - RatFunc.C c, _⟩ : Q.integers) =
          ⟨RatFunc.X, hQX⟩ - algebraMap Ω Q.integers c from Subtype.ext rfl, map_sub,
          evalAtPlace_algebraMap, sub_self])
    have hdiff : includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X - algebraMap Ω M c) =
        includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c) -
          (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
            includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) := by
      rw [map_sub, map_sub, show includeRightDF Ω M (RatFunc Ω) (RatFunc.C c) =
        includeLeftDF Ω M (RatFunc Ω) (algebraMap Ω M c) from
        ((includeRightDF Ω M (RatFunc Ω)).commutes c).trans
          ((includeLeftDF Ω M (RatFunc Ω)).commutes c).symm]; ring
    have hlt : w.valuation
        (includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X - algebraMap Ω M c)) < 1 := by
      rw [hdiff]; exact w.valuation.map_sub_lt hXc h1
    have hzero : f RatFunc.X - algebraMap Ω M c = 0 := by
      by_contra hne; exact hlt.ne (w.isTrivialOn.1 _ hne)
    have htr : Transcendental Ω (f RatFunc.X) := by
      let _ := f.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (RatFunc Ω) M :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
      exact (transcendental_algebraMap_iff f.injective).mpr (RatFunc.transcendental_X (K := Ω))
    exact htr (by rw [sub_eq_zero.mp hzero]; exact isAlgebraic_algebraMap c)
  let wnc : NonConstPlace Ω M (RatFunc Ω) := ⟨w, (mem_nonConstPlace_iff hRF w).mpr hw_nc⟩
  have hEq : wnc = graphPlace hM hRF f := by
    rw [graphPlace_eq_iff]
    have hXeq : PrimeCorrField.rightHom wnc RatFunc.X =
        PrimeCorrField.leftHom wnc (f RatFunc.X) := by
      rw [← sub_eq_zero]
      have h1 : w.valuation (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
          includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X)) < 1 :=
        (w.valuation_lt_one_iff_ord_pos (fun h0 ↦ by rw [h0, w.ord_zero] at hw_ord; omega)).mpr
          (by omega)
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := w.integers)
        ⟨includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X),
          w.mem_integers_iff.mpr h1.le⟩).mpr (w.mem_maximalIdeal_iff_valuation_lt_one.mpr h1)
      have hmem : includeRightDF Ω M (RatFunc Ω) RatFunc.X -
          includeLeftDF Ω M (RatFunc Ω) (f RatFunc.X) =
          algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ[Ω] RatFunc.X - f RatFunc.X ⊗ₜ[Ω] 1) := by
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      have h3 : (w.residueHom wnc.2) (1 ⊗ₜ[Ω] RatFunc.X - f RatFunc.X ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]
        convert h2 using 2; exact Subtype.ext hmem.symm
      rw [map_sub] at h3
      have hR : (w.residueHom wnc.2) (1 ⊗ₜ[Ω] RatFunc.X) =
          PrimeCorrField.rightHom wnc RatFunc.X := rfl
      have hL : (w.residueHom wnc.2) (f RatFunc.X ⊗ₜ[Ω] 1) =
          PrimeCorrField.leftHom wnc (f RatFunc.X) := (w.residueHom wnc.2).commutes (f RatFunc.X)
      rw [hR, hL] at h3
      exact h3
    ext x
    have hpoly : ∀ q : Polynomial Ω,
        PrimeCorrField.rightHom wnc (algebraMap (Polynomial Ω) (RatFunc Ω) q) =
          PrimeCorrField.leftHom wnc (f (algebraMap (Polynomial Ω) (RatFunc Ω) q)) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hXeq,
          show PrimeCorrField.rightHom wnc (RatFunc.C r) = algebraMap Ω _ r from
            (PrimeCorrField.rightHom wnc).commutes r,
          show f (RatFunc.C r) = algebraMap Ω M r from f.commutes r,
          (PrimeCorrField.leftHom wnc).commutes r]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) x
    simp only [AlgHom.comp_apply, map_div₀, hpoly a, hpoly b]
  exact congrArg Subtype.val hEq.symm

/-- For every separating element `t ∈ F`, `1 ⊗ t - f t ⊗ 1` is a uniformizer at `Γ_f`. -/
theorem graphPlace_ord_sub_eq_one (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {t : F} (ht : Transcendental Ω t)
    [Algebra.IsSeparable Ω⟮t⟯ F] :
    (graphPlace hM hF f).1.ord
      (includeRightDF Ω M F t - includeLeftDF Ω M F (f t)) = 1 := by
  have _ : IsDomain (M ⊗[Ω] RatFunc Ω) :=
    isDomain_tensorProduct_of_isAlgClosed (K := M) (IsFunctionField.ratFunc Ω)
  let hRF := IsFunctionField.ratFunc Ω
  let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval t)
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp ht))
  have hιX : ι RatFunc.X = t := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = t
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let f₀ : RatFunc Ω →ₐ[Ω] M := f.comp ι
  let α : DoubleField Ω M (RatFunc Ω) →ₐ[M] DoubleField Ω M F := doubleMapRight (M := M) ι
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := M) hRF)
    (isFunctionField_doubleField (K := M) hF) α
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hRF hF ι
  have hsep_ι : Algebra.IsSeparable (RatFunc Ω) F := by
    have hfr : ι.fieldRange = Ω⟮t⟯ := by
      apply le_antisymm
      · intro z hz
        obtain ⟨q, rfl⟩ := hz
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) q
        rw [map_div₀]
        have hp : ∀ r : Polynomial Ω, ι (algebraMap (Polynomial Ω) (RatFunc Ω) r) ∈ Ω⟮t⟯ :=
          fun r ↦ by
            change IsFractionRing.liftAlgHom _ _ ∈ _
            rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
            induction r using Polynomial.induction_on' with
            | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
              simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
                Polynomial.aeval_X]
              exact mul_mem (IntermediateField.algebraMap_mem _ c)
                (pow_mem (IntermediateField.mem_adjoin_simple_self _ t) n)
        exact div_mem (hp a) (hp b)
      · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨RatFunc.X, hιX⟩
    let eRF : RatFunc Ω ≃ₐ[Ω] Ω⟮t⟯ :=
      (AlgEquiv.ofInjectiveField ι).trans (IntermediateField.equivOfEq hfr)
    exact Algebra.IsSeparable.of_equiv_equiv eRF.symm.toRingEquiv (RingEquiv.refl F)
      (RingHom.ext fun z ↦ by
        obtain ⟨q, rfl⟩ := eRF.surjective z
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
          AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
        rfl)
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc Ω) F
  have hgen : (DoubleField Ω M (RatFunc Ω))⟮includeRightDF Ω M F y⟯ = ⊤ := by
    let Ky := (DoubleField Ω M (RatFunc Ω))⟮includeRightDF Ω M F y⟯
    have hright : ∀ x : F, includeRightDF Ω M F x ∈ Ky := by
      let L : IntermediateField (RatFunc Ω) F :=
        { carrier := {x : F | includeRightDF Ω M F x ∈ Ky}
          add_mem' := fun hx₁ hx₂ ↦ by simp only [Set.mem_ofPred_eq, map_add]; exact add_mem hx₁ hx₂
          zero_mem' := by simp
          mul_mem' := fun hx₁ hx₂ ↦ by simp only [Set.mem_ofPred_eq, map_mul]; exact mul_mem hx₁ hx₂
          one_mem' := by simp
          inv_mem' := fun _ hx ↦ by simp only [Set.mem_ofPred_eq, map_inv₀]; exact inv_mem hx
          algebraMap_mem' := fun q ↦ by
            change includeRightDF Ω M F (ι q) ∈ Ky
            rw [← doubleMapRight_includeRight (M := M) ι q]
            exact IntermediateField.algebraMap_mem Ky (includeRightDF Ω M (RatFunc Ω) q) }
      have hle : (RatFunc Ω)⟮y⟯ ≤ L := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl
        exact IntermediateField.mem_adjoin_simple_self _ _
      exact fun x ↦ hle (hy ▸ trivial)
    rw [eq_top_iff]; intro z _
    have hsub : ∀ r : M ⊗[Ω] F, algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) r ∈ Ky := fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul m x =>
        rw [algebraMap_tmul_eq]
        have hm : algebraMap M (DoubleField Ω M F) m ∈ Ky := by
          rw [← α.commutes m]
          exact IntermediateField.algebraMap_mem _ (algebraMap M (DoubleField Ω M (RatFunc Ω)) m)
        exact mul_mem hm (hright x)
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := M ⊗[Ω] F) z
    exact div_mem (hsub a) (hsub b)
  have hsep_α : Algebra.IsSeparable (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) := by
    have hmin : Polynomial.Separable (minpoly (RatFunc Ω) y) := Algebra.IsSeparable.isSeparable _ y
    have hy_sep : IsSeparable (DoubleField Ω M (RatFunc Ω)) (includeRightDF Ω M F y) :=
      (hmin.map (f := (includeRightDF Ω M (RatFunc Ω)).toRingHom)).of_dvd <| minpoly.dvd _ _ <| by
        have h1 := congrArg (includeRightDF Ω M F) (minpoly.aeval (RatFunc Ω) y)
        rw [map_zero] at h1
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h1]
        have hcomm : α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom =
            (includeRightDF Ω M F).toRingHom.comp (algebraMap (RatFunc Ω) F) :=
          RingHom.ext fun q ↦ doubleMapRight_includeRight (M := M) ι q
        change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom)
          (includeRightDF Ω M F y) (minpoly (RatFunc Ω) y) = _
        rw [hcomm]
        exact (Polynomial.hom_eval₂ (minpoly (RatFunc Ω) y) (algebraMap (RatFunc Ω) F)
          (includeRightDF Ω M F).toRingHom y).symm
    rw [← separableClosure.eq_top_iff, eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ rfl; exact hy_sep
  have hres : (graphPlace hM hF f).1.restrict M (DoubleField Ω M (RatFunc Ω)) =
      (graphPlace hM hRF f₀).1 := by
    let v0 := (graphPlace hM hF f).1.restrict M (DoubleField Ω M (RatFunc Ω))
    have hv0_nc : v0 ∉ Set.range (constPlace M hRF) := by
      rintro ⟨Q, hQ⟩
      have h1 : ∀ r : M ⊗[Ω] RatFunc Ω,
          algebraMap (M ⊗[Ω] RatFunc Ω) _ r ∈ v0.integers := fun r ↦ by
        rw [Place.mem_integers_restrict_iff]
        change α (algebraMap (M ⊗[Ω] RatFunc Ω) _ r) ∈ (graphPlace hM hF f).1.integers
        induction r using TensorProduct.inductionOn with
        | tmul m q => rw [doubleMapRight_algebraMap_tmul]; exact (graphPlace hM hF f).2 _
        | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      exact ((mem_nonConstPlace_iff hRF v0).mp h1) ⟨Q, hQ⟩
    let v0nc : NonConstPlace Ω M (RatFunc Ω) := ⟨v0, (mem_nonConstPlace_iff hRF v0).mpr hv0_nc⟩
    have hEq : v0nc = graphPlace hM hRF f₀ := by
      rw [graphPlace_eq_iff]
      ext q
      have h1 : v0.valuation (includeRightDF Ω M (RatFunc Ω) q -
          includeLeftDF Ω M (RatFunc Ω) (f₀ q)) < 1 := by
        have hlt_up : (graphPlace hM hF f).1.valuation
            (α (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))) < 1 := by
          rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
          have hRmem : includeRightDF Ω M F (ι q) ∈ (graphPlace hM hF f).1.integers := by
            have := (graphPlace hM hF f).2 ((1 : M) ⊗ₜ[Ω] ι q)
            rwa [algebraMap_tmul_eq, map_one, one_mul] at this
          have hLmem := (graphPlace hM hF f).1.algebraMap_mem_integers (f₀ q)
          exact (evalAtGraph_eq_zero_iff hM hF f ⟨_, sub_mem hRmem hLmem⟩).mp (by
            have hsub : (⟨includeRightDF Ω M F (ι q) - algebraMap M _ (f₀ q),
                sub_mem hRmem hLmem⟩ : (graphPlace hM hF f).1.integers) =
              ⟨includeRightDF Ω M F (ι q), hRmem⟩ - ⟨includeLeftDF Ω M F (f₀ q), hLmem⟩ :=
              Subtype.ext rfl
            rw [hsub, map_sub, evalAtGraph_includeRight, evalAtGraph_includeLeft]; exact sub_self _)
        have hval := Place.valuation_algebraMap_restrict (k := M)
          (F := DoubleField Ω M (RatFunc Ω)) (P' := (graphPlace hM hF f).1)
          (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))
        change (graphPlace hM hF f).1.valuation (α _) = v0.valuation _ ^ _ at hval
        rw [hval] at hlt_up
        by_contra hge; push Not at hge
        exact hlt_up.not_ge (one_le_pow₀ hge)
      rw [← sub_eq_zero]
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := v0.integers)
        ⟨includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q),
          v0.mem_integers_iff.mpr h1.le⟩).mpr (v0.mem_maximalIdeal_iff_valuation_lt_one.mpr h1)
      have h3 : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]
        convert h2 using 2; apply Subtype.ext
        change algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = _
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      rw [map_sub] at h3
      have hR : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] q) = PrimeCorrField.rightHom v0nc q := rfl
      have hL : (v0.residueHom v0nc.2) (f₀ q ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v0nc (f₀ q) :=
        (v0.residueHom v0nc.2).commutes (f₀ q)
      rw [hR, hL] at h3
      exact h3
    exact congrArg Subtype.val hEq
  have hram1 : Place.ramificationIdx (DoubleField Ω M (RatFunc Ω)) (graphPlace hM hF f).1 = 1 := by
    let p : (RatFunc Ω)[X] := minpoly (RatFunc Ω) y
    let pE : (DoubleField Ω M (RatFunc Ω))[X] := p.map (includeRightDF Ω M (RatFunc Ω)).toRingHom
    have hcoeff : ∀ i, pE.coeff i ∈
        ((graphPlace hM hF f).1.restrict M (DoubleField Ω M (RatFunc Ω))).integers := fun i ↦ by
      rw [hres, Polynomial.coeff_map]
      have := (graphPlace hM hRF f₀).2 ((1 : M) ⊗ₜ[Ω] p.coeff i)
      rwa [algebraMap_tmul_eq, map_one, one_mul] at this
    have hcomm : α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom =
        (includeRightDF Ω M F).toRingHom.comp (algebraMap (RatFunc Ω) F) :=
      RingHom.ext fun q ↦ doubleMapRight_includeRight (M := M) ι q
    have hpE_aeval : Polynomial.aeval (includeRightDF Ω M F y) pE = 0 := by
      have h1 := congrArg (includeRightDF Ω M F) (minpoly.aeval (RatFunc Ω) y)
      rw [map_zero] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h1]
      change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom) _ _ = _
      rw [hcomm]
      exact (Polynomial.hom_eval₂ p (algebraMap (RatFunc Ω) F)
        (includeRightDF Ω M F).toRingHom y).symm
    have hp'_ne : Polynomial.aeval y (Polynomial.derivative p) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable (RatFunc Ω) y).aeval_derivative_ne_zero (minpoly.aeval _ _)
    have hpE'_eq : Polynomial.aeval (includeRightDF Ω M F y) (Polynomial.derivative pE) =
        includeRightDF Ω M F (Polynomial.aeval y (Polynomial.derivative p)) := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom) _ _ = _
      rw [hcomm]
      exact (Polynomial.hom_eval₂ (Polynomial.derivative p) (algebraMap (RatFunc Ω) F)
        (includeRightDF Ω M F).toRingHom y).symm
    have hval1 : (graphPlace hM hF f).1.valuation
        (Polynomial.aeval (includeRightDF Ω M F y) (Polynomial.derivative pE)) = 1 := by
      rw [hpE'_eq]
      exact graphPlace_valuation_eq_one_of_evalAtGraph_ne_zero hM hF f
        ⟨includeRightDF Ω M F (Polynomial.aeval y (Polynomial.derivative p)), by
          have := (graphPlace hM hF f).2
            ((1 : M) ⊗ₜ[Ω] Polynomial.aeval y (Polynomial.derivative p))
          rwa [algebraMap_tmul_eq, map_one, one_mul] at this⟩
        (by rw [evalAtGraph_includeRight]; exact (map_ne_zero f).mpr hp'_ne)
    have hdiff0 := Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one
      (k := M) (F := DoubleField Ω M (RatFunc Ω)) (P' := (graphPlace hM hF f).1)
      hgen ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := RatFunc Ω) y)).map _)
      hcoeff hpE_aeval hval1
    have hle := Place.ramificationIdx_le_differentExponent_add_one
      M (DoubleField Ω M (RatFunc Ω)) (graphPlace hM hF f).1
    have hpos := Place.ramificationIdx_pos (DoubleField Ω M (RatFunc Ω)) (graphPlace hM hF f).1
    omega
  have hord_base : (graphPlace hM hRF f₀).1.ord
      (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
        includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) = 1 := by
    rw [graphPlace_ratFunc_eq hM f₀]
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let p : M[X] := Polynomial.X - Polynomial.C (f₀ RatFunc.X)
    have hp : Irreducible p := Polynomial.irreducible_X_sub_C (f₀ RatFunc.X)
    rw [show Place.mapEquiv e.symm (Place.adicOfIrreducible hp) =
      (Place.adicOfIrreducible hp).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, map_sub, doubleFieldRatFuncEquiv_includeRight_X,
      show e (includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) = RatFunc.C (f₀ RatFunc.X) from
        e.commutes (f₀ RatFunc.X),
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hp hp, ite_eq_left Associated.rfl]
  have hord_up := Place.ord_algebraMap_restrict (k := M) (F := DoubleField Ω M (RatFunc Ω))
    (P' := (graphPlace hM hF f).1)
    (includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X))
  rw [hres, hram1, Nat.cast_one, one_mul, hord_base] at hord_up
  have hmap_eq : algebraMap (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F)
      (includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) =
      includeRightDF Ω M F t - includeLeftDF Ω M F (f t) := by
    change α _ = _
    rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
    simp only [f₀, AlgHom.comp_apply, hιX, includeLeftDF_apply]
  rwa [hmap_eq] at hord_up

/-- **Differential quotient on the graph**: for separating elements `u, t ∈ F`,
`(1 ⊗ t - f t ⊗ 1) / (1 ⊗ u - f u ⊗ 1)` is regular at `Γ_f` and evaluates to `f (dt / du)`. -/
theorem evalAtGraph_div_sub_eq_derivative (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {u : F} (hu : Transcendental Ω u)
    [Algebra.IsSeparable Ω⟮u⟯ F] (t : F) :
    let uΓ := includeRightDF Ω M F u - includeLeftDF Ω M F (f u)
    let tΓ := includeRightDF Ω M F t - includeLeftDF Ω M F (f t)
    ∃ hmem : tΓ / uΓ ∈ (graphPlace hM hF f).1.integers,
      evalAtGraph hM hF f ⟨tΓ / uΓ, hmem⟩ = f (derivativeOfSeparating hu t) := by
  let Γ := graphPlace hM hF f
  let uΓ := includeRightDF Ω M F u - includeLeftDF Ω M F (f u)
  have hu_ord : Γ.1.ord uΓ = 1 := graphPlace_ord_sub_eq_one hM hF f hu
  have hu0 : uΓ ≠ 0 := fun h0 ↦ by rw [h0, Γ.1.ord_zero] at hu_ord; omega
  have hmem_fn : ∀ y : F, (includeRightDF Ω M F y - includeLeftDF Ω M F (f y)) / uΓ ∈
      Γ.1.integers := fun y ↦ by
    rcases eq_or_ne (includeRightDF Ω M F y - includeLeftDF Ω M F (f y)) 0 with h0 | hne
    · rw [h0, zero_div]; exact zero_mem _
    · have hyR : includeRightDF Ω M F y ∈ Γ.1.integers := by
        have := Γ.2 ((1 : M) ⊗ₜ[Ω] y); rwa [algebraMap_tmul_eq, map_one, one_mul] at this
      have hyL : includeLeftDF Ω M F (f y) ∈ Γ.1.integers := Γ.1.algebraMap_mem_integers (f y)
      have hlt : Γ.1.valuation (includeRightDF Ω M F y - includeLeftDF Ω M F (f y)) < 1 :=
        (evalAtGraph_eq_zero_iff hM hF f ⟨_, sub_mem hyR hyL⟩).mp (by
          have hsub : (⟨includeRightDF Ω M F y - includeLeftDF Ω M F (f y),
              sub_mem hyR hyL⟩ : Γ.1.integers) =
            ⟨includeRightDF Ω M F y, hyR⟩ - ⟨includeLeftDF Ω M F (f y), hyL⟩ := Subtype.ext rfl
          rw [hsub, map_sub, evalAtGraph_includeRight, evalAtGraph_includeLeft, sub_self])
      have hpos := (Γ.1.valuation_lt_one_iff_ord_pos hne).mp hlt
      rw [Γ.1.mem_integers_iff_ord_nonneg, Γ.1.ord_div hne hu0, hu_ord]; omega
  let _ : Algebra F M := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let δ : Derivation Ω F M :=
    { toFun := fun y ↦ evalAtGraph hM hF f ⟨(includeRightDF Ω M F y -
        includeLeftDF Ω M F (f y)) / uΓ, hmem_fn y⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change (includeRightDF Ω M F (y₁ + y₂) - includeLeftDF Ω M F (f (y₁ + y₂))) / uΓ =
          (includeRightDF Ω M F y₁ - includeLeftDF Ω M F (f y₁)) / uΓ +
          (includeRightDF Ω M F y₂ - includeLeftDF Ω M F (f y₂)) / uΓ
        simp only [map_add]; ring
      map_smul' := fun c y ↦ by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        have hc : algebraMap Ω M c = evalAtGraph hM hF f
            ⟨includeLeftDF Ω M F (algebraMap Ω M c),
              (graphPlace hM hF f).1.algebraMap_mem_integers _⟩ :=
          (evalAtGraph_includeLeft hM hF f (algebraMap Ω M c)).symm
        rw [hc, ← map_mul]; congr 1; apply Subtype.ext
        change (includeRightDF Ω M F (algebraMap Ω F c * y) -
            includeLeftDF Ω M F (f (algebraMap Ω F c * y))) / uΓ =
          includeLeftDF Ω M F (algebraMap Ω M c) *
            ((includeRightDF Ω M F y - includeLeftDF Ω M F (f y)) / uΓ)
        simp only [map_mul, f.commutes]
        rw [show includeRightDF Ω M F (algebraMap Ω F c) =
          includeLeftDF Ω M F (algebraMap Ω M c) from
          ((includeRightDF Ω M F).commutes c).trans ((includeLeftDF Ω M F).commutes c).symm]; ring
      map_one_eq_zero' := by
        change evalAtGraph hM hF f
          ⟨(includeRightDF Ω M F 1 - includeLeftDF Ω M F (f 1)) / uΓ, hmem_fn 1⟩ = 0
        rw [show (⟨(includeRightDF Ω M F 1 - includeLeftDF Ω M F (f 1)) / uΓ, hmem_fn 1⟩ :
          (graphPlace hM hF f).1.integers) = 0 from Subtype.ext (by simp), map_zero]
      leibniz' := fun y₁ y₂ ↦ by
        change evalAtGraph hM hF f
            ⟨(includeRightDF Ω M F (y₁ * y₂) - includeLeftDF Ω M F (f (y₁ * y₂))) / uΓ,
              hmem_fn (y₁ * y₂)⟩ =
          f y₁ * evalAtGraph hM hF f
              ⟨(includeRightDF Ω M F y₂ - includeLeftDF Ω M F (f y₂)) / uΓ, hmem_fn y₂⟩ +
            f y₂ * evalAtGraph hM hF f
              ⟨(includeRightDF Ω M F y₁ - includeLeftDF Ω M F (f y₁)) / uΓ, hmem_fn y₁⟩
        have hy₁R : includeRightDF Ω M F y₁ ∈ (graphPlace hM hF f).1.integers := by
          have := (graphPlace hM hF f).2 ((1 : M) ⊗ₜ[Ω] y₁)
          rwa [algebraMap_tmul_eq, map_one, one_mul] at this
        have hy₂L : includeLeftDF Ω M F (f y₂) ∈ (graphPlace hM hF f).1.integers :=
          (graphPlace hM hF f).1.algebraMap_mem_integers (f y₂)
        have hid : (⟨(includeRightDF Ω M F (y₁ * y₂) - includeLeftDF Ω M F (f (y₁ * y₂))) / uΓ,
            hmem_fn (y₁ * y₂)⟩ : (graphPlace hM hF f).1.integers) =
          ⟨includeRightDF Ω M F y₁, hy₁R⟩ * ⟨_, hmem_fn y₂⟩ +
            ⟨includeLeftDF Ω M F (f y₂), hy₂L⟩ * ⟨_, hmem_fn y₁⟩ := by
          apply Subtype.ext
          change (includeRightDF Ω M F (y₁ * y₂) - includeLeftDF Ω M F (f (y₁ * y₂))) / uΓ =
            includeRightDF Ω M F y₁ *
              ((includeRightDF Ω M F y₂ - includeLeftDF Ω M F (f y₂)) / uΓ) +
            includeLeftDF Ω M F (f y₂) *
              ((includeRightDF Ω M F y₁ - includeLeftDF Ω M F (f y₁)) / uΓ)
          simp only [map_mul]; ring
        rw [hid, map_add, map_mul, map_mul, evalAtGraph_includeRight, evalAtGraph_includeLeft] }
  refine ⟨hmem_fn t, ?_⟩
  have hdu : δ u = 1 := by
    change evalAtGraph hM hF f ⟨uΓ / uΓ, hmem_fn u⟩ = 1
    rw [show (⟨uΓ / uΓ, hmem_fn u⟩ : Γ.1.integers) = 1 from Subtype.ext (div_self hu0), map_one]
  have hch := δ.apply_eq_derivativeOfSeparating_smul hu t
  rw [hdu, Algebra.smul_def, mul_one] at hch
  exact hch

end GraphPlace

/-! ### 2. Local and Global Graph Intersections -/

section GraphIntersection

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

/-- Local order of `α u - β u` is independent of the uniformizer `u` of `Q` and bounds
`w.ord (α x - β x)` for all `x ∈ Q.integers`. -/
theorem ord_sub_uniformizer_le_and_eq {E : Type u} [Field E] [Algebra Ω E]
    (hF : IsFunctionField Ω F) (hE : IsFunctionField Ω E) (α β : F →ₐ[Ω] E) (w : Place Ω E)
    {Q : Place Ω F} (hα : placeRestrictAlgHom hF hE α w = Q)
    (hβ : placeRestrictAlgHom hF hE β w = Q) (hαβ : α ≠ β) {u : F} (hu : Q.ord u = 1) :
    α u - β u ≠ 0 ∧ 0 < w.ord (α u - β u) ∧
      ∀ x : F, x ∈ Q.integers → w.valuation (α x - β x) ≤ w.valuation (α u - β u) := by
  have hne : α u - β u ≠ 0 := sub_ne_zero.mpr fun h ↦
    hαβ (algHom_eq_of_restrict_eq_of_uniformizer hF hE α β w hα hβ hu h)
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at hu; omega
  have hwα : ∀ x : F, x ∈ Q.integers → α x ∈ w.integers := fun x hx ↦ by
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE α
    have h1 : w.restrict Ω F = Q := hα
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) w x).mp (h1 ▸ hx)
  have hwβ : ∀ x : F, x ∈ Q.integers → β x ∈ w.integers := fun x hx ↦ by
    let _ := β.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE β
    have h1 : w.restrict Ω F = Q := hβ
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) w x).mp (h1 ▸ hx)
  have hwuα : w.valuation (α u) < 1 := by
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE α
    have hord : w.ord (α u) = (Place.ramificationIdx F w : ℤ) * Q.ord u := by
      have h1 : w.restrict Ω F = Q := hα
      rw [← h1]; exact Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := w) u
    exact (w.valuation_lt_one_iff_ord_pos ((map_ne_zero α).mpr hu0)).mpr
      (by rw [hord, hu, mul_one]; exact_mod_cast Place.ramificationIdx_pos F w)
  have hwuβ : w.valuation (β u) < 1 := by
    let _ := β.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E := IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE β
    have hord : w.ord (β u) = (Place.ramificationIdx F w : ℤ) * Q.ord u := by
      have h1 : w.restrict Ω F = Q := hβ
      rw [← h1]; exact Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := w) u
    exact (w.valuation_lt_one_iff_ord_pos ((map_ne_zero β).mpr hu0)).mpr
      (by rw [hord, hu, mul_one]; exact_mod_cast Place.ramificationIdx_pos F w)
  have hpos : 0 < w.ord (α u - β u) :=
    (w.valuation_lt_one_iff_ord_pos hne).mp (w.valuation.map_sub_lt hwuα hwuβ)
  refine ⟨hne, hpos, fun x hx ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hstep : ∀ y : F, y ∈ Q.integers → w.valuation (α u - β u) < w.valuation (α y - β y) →
      ∃ g : F, g ∈ Q.integers ∧ w.valuation (α y - β y) < w.valuation (α g - β g) := by
    intro y hy hlt
    let c : Ω := evalAtPlace hF Q ⟨y, hy⟩
    have hsub_lt : Q.valuation (y - algebraMap Ω F c) < 1 :=
      (evalAtPlace_eq_zero_iff hF Q ⟨y - algebraMap Ω F c,
        sub_mem hy (Q.algebraMap_mem_integers c)⟩).mp (by
        rw [show (⟨y - algebraMap Ω F c, _⟩ : Q.integers) =
          ⟨y, hy⟩ - algebraMap Ω Q.integers c from Subtype.ext rfl, map_sub,
          evalAtPlace_algebraMap, sub_self])
    let g : F := (y - algebraMap Ω F c) / u
    have hg : g ∈ Q.integers := by
      rw [Q.mem_integers_iff_ord_nonneg]
      rcases eq_or_ne (y - algebraMap Ω F c) 0 with h0 | hyne
      · simp [g, h0]
      · have := (Q.valuation_lt_one_iff_ord_pos hyne).mp hsub_lt
        rw [Q.ord_div hyne hu0, hu]; omega
    have hdecomp : α y - β y = α g * (α u - β u) + (α g - β g) * β u := by
      have hy_eq : y = algebraMap Ω F c + g * u := by simp [g, div_mul_cancel₀ _ hu0]
      conv_lhs => rw [hy_eq]
      rw [map_add, map_add, map_mul, map_mul, α.commutes, β.commutes]; ring
    have ht1 : w.valuation (α g * (α u - β u)) < w.valuation (α y - β y) := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' (w.mem_integers_iff.mp (hwα g hg))).trans_lt hlt
    have ht2 : w.valuation ((α g - β g) * β u) = w.valuation (α y - β y) := by
      have hle := w.valuation.map_add_le_max' (α g * (α u - β u)) ((α g - β g) * β u)
      rw [← hdecomp] at hle
      have hge : w.valuation (α y - β y) ≤ w.valuation ((α g - β g) * β u) := by
        rcases le_max_iff.mp hle with h | h
        · exact (ht1.not_ge h).elim
        · exact h
      have hle2 : w.valuation ((α g - β g) * β u) ≤ w.valuation (α y - β y) := by
        have hsub : (α g - β g) * β u = (α y - β y) - α g * (α u - β u) := by rw [hdecomp]; ring
        rw [hsub]; exact w.valuation.map_sub_le le_rfl ht1.le
      exact le_antisymm hle2 hge
    refine ⟨g, hg, ?_⟩
    rw [map_mul] at ht2
    have hne_g : w.valuation (α g - β g) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at ht2
      exact (lt_of_le_of_lt zero_le hlt).ne ht2
    rw [← ht2]
    exact (mul_lt_mul_of_pos_left hwuβ (zero_lt_iff.mpr hne_g)).trans_eq (mul_one _)
  have hord_le : ∀ n : ℕ, ∃ y : F, y ∈ Q.integers ∧
      w.valuation (α u - β u) < w.valuation (α y - β y) ∧
      w.ord (α y - β y) + (n : ℤ) ≤ w.ord (α x - β x) := by
    intro n; induction n with
    | zero => exact ⟨x, hx, hgt, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hlt, hord⟩ := ih
      obtain ⟨g, hg, hlt'⟩ := hstep y hy hlt
      have hlt_u : w.valuation (α u - β u) < w.valuation (α g - β g) := hlt.trans hlt'
      have hyne : α y - β y ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hlt; exact zero_le.not_gt hlt
      have hgne : α g - β g ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hlt_u; exact zero_le.not_gt hlt_u
      rw [w.valuation_eq_exp_neg_ord hyne, w.valuation_eq_exp_neg_ord hgne,
        WithZero.exp_lt_exp] at hlt'
      exact ⟨g, hg, hlt_u, by push_cast; omega⟩
  obtain ⟨y, hy, _, hord⟩ := hord_le ((w.ord (α x - β x)).toNat + 1)
  have hy0 : 0 ≤ w.ord (α y - β y) :=
    w.mem_integers_iff_ord_nonneg.mp (sub_mem (hwα y hy) (hwβ y hy))
  have hx0 : 0 ≤ w.ord (α x - β x) :=
    w.mem_integers_iff_ord_nonneg.mp (sub_mem (hwα x hx) (hwβ x hx))
  omega

/-- Local intersection multiplicity `μ(f, v, w)` of `Γ_f` with a non-constant place `v ≠ Γ_f`
at a place `w : Place Ω (PrimeCorrField v)`. -/
noncomputable def primePlaceInter (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (v : NonConstPlace Ω M F)
    (w : Place Ω (PrimeCorrField v)) : ℤ := by
  classical
  let hE := PrimeCorrField.isFunctionField v hM hF
  let P := placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w
  let Q := placeRestrictAlgHom hF hM f P
  let Q' := placeRestrictAlgHom hF hE (PrimeCorrField.rightHom v) w
  exact if _ : v ≠ graphPlace hM hF f ∧ Q' = Q then
    let u := (Place.exists_isUniformizer Q).choose
    w.ord (PrimeCorrField.rightHom v u - PrimeCorrField.leftHom v (f u))
  else 0

theorem primePlaceInter_eq_of_uniformizer (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {v : NonConstPlace Ω M F} (hv : v ≠ graphPlace hM hF f)
    (w : Place Ω (PrimeCorrField v))
    (hQ : placeRestrictAlgHom hF (PrimeCorrField.isFunctionField v hM hF)
        (PrimeCorrField.rightHom v) w =
      placeRestrictAlgHom hF hM f
        (placeRestrictAlgHom hM (PrimeCorrField.isFunctionField v hM hF)
          (PrimeCorrField.leftHom v) w))
    {u : F} (hu : (placeRestrictAlgHom hF hM f
      (placeRestrictAlgHom hM (PrimeCorrField.isFunctionField v hM hF)
        (PrimeCorrField.leftHom v) w)).ord u = 1) :
    primePlaceInter hM hF f v w =
      w.ord (PrimeCorrField.rightHom v u - PrimeCorrField.leftHom v (f u)) := by
  classical
  let hE := PrimeCorrField.isFunctionField v hM hF
  let P := placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w
  let Q := placeRestrictAlgHom hF hM f P
  have hu' : Q.ord u = 1 := hu
  have hαβ : PrimeCorrField.rightHom v ≠ (PrimeCorrField.leftHom v).comp f :=
    (graphPlace_eq_iff hM hF f v).not.mp hv
  have hβ : placeRestrictAlgHom hF hE ((PrimeCorrField.leftHom v).comp f) w = Q :=
    placeRestrictAlgHom_comp hF hM hE f (PrimeCorrField.leftHom v) w
  let u₀ := (Place.exists_isUniformizer Q).choose
  have hu₀ : Q.ord u₀ = 1 := (Q.isUniformizer_iff_ord_eq_one).mp
    (Place.exists_isUniformizer Q).choose_spec
  have h1 := ord_sub_uniformizer_le_and_eq hF hE (PrimeCorrField.rightHom v)
    ((PrimeCorrField.leftHom v).comp f) w hQ hβ hαβ hu₀
  have h2 := ord_sub_uniformizer_le_and_eq hF hE (PrimeCorrField.rightHom v)
    ((PrimeCorrField.leftHom v).comp f) w hQ hβ hαβ hu'
  have hval_eq : w.valuation (PrimeCorrField.rightHom v u₀ - PrimeCorrField.leftHom v (f u₀)) =
      w.valuation (PrimeCorrField.rightHom v u - PrimeCorrField.leftHom v (f u)) :=
    le_antisymm (h2.2.2 u₀ (Q.mem_integers_iff_ord_nonneg.mpr (by omega)))
      (h1.2.2 u (Q.mem_integers_iff_ord_nonneg.mpr (by omega)))
  have h1' : PrimeCorrField.rightHom v u₀ - PrimeCorrField.leftHom v (f u₀) ≠ 0 := h1.1
  have h2' : PrimeCorrField.rightHom v u - PrimeCorrField.leftHom v (f u) ≠ 0 := h2.1
  rw [w.valuation_eq_exp_neg_ord h1', w.valuation_eq_exp_neg_ord h2',
    WithZero.exp_inj] at hval_eq
  rw [primePlaceInter, dite_eq_left ⟨hv, hQ⟩]
  change w.ord (PrimeCorrField.rightHom v u₀ - PrimeCorrField.leftHom v (f u₀)) = _
  omega

theorem primePlaceInter_eq_zero_of_ne (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (v : NonConstPlace Ω M F)
    (w : Place Ω (PrimeCorrField v))
    (hne : placeRestrictAlgHom hF (PrimeCorrField.isFunctionField v hM hF)
        (PrimeCorrField.rightHom v) w ≠
      placeRestrictAlgHom hF hM f
        (placeRestrictAlgHom hM (PrimeCorrField.isFunctionField v hM hF)
          (PrimeCorrField.leftHom v) w)) :
    primePlaceInter hM hF f v w = 0 := by
  classical rw [primePlaceInter, dite_eq_right (fun h ↦ hne h.2)]

theorem primePlaceInter_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (v : NonConstPlace Ω M F)
    (w : Place Ω (PrimeCorrField v)) : 0 ≤ primePlaceInter hM hF f v w := by
  classical
  let hE := PrimeCorrField.isFunctionField v hM hF
  by_cases h : v ≠ graphPlace hM hF f ∧
      placeRestrictAlgHom hF hE (PrimeCorrField.rightHom v) w =
      placeRestrictAlgHom hF hM f (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w)
  · let Q := placeRestrictAlgHom hF hM f (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w)
    obtain ⟨u, hu⟩ := Place.exists_isUniformizer Q
    have hu1 : Q.ord u = 1 := (Q.isUniformizer_iff_ord_eq_one).mp hu
    rw [primePlaceInter_eq_of_uniformizer hM hF f h.1 w h.2 hu1]
    have hαβ : PrimeCorrField.rightHom v ≠ (PrimeCorrField.leftHom v).comp f :=
      (graphPlace_eq_iff hM hF f v).not.mp h.1
    have hβ := placeRestrictAlgHom_comp hF hM hE f (PrimeCorrField.leftHom v) w
    exact (ord_sub_uniformizer_le_and_eq hF hE (PrimeCorrField.rightHom v)
      ((PrimeCorrField.leftHom v).comp f) w h.2 hβ hαβ hu1).2.1.le
  · rw [primePlaceInter, dite_eq_right h]

theorem primePlaceInter_pos_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {v : NonConstPlace Ω M F} (hv : v ≠ graphPlace hM hF f)
    (w : Place Ω (PrimeCorrField v)) :
    0 < primePlaceInter hM hF f v w ↔
      placeRestrictAlgHom hF (PrimeCorrField.isFunctionField v hM hF)
        (PrimeCorrField.rightHom v) w =
      placeRestrictAlgHom hF hM f
        (placeRestrictAlgHom hM (PrimeCorrField.isFunctionField v hM hF)
          (PrimeCorrField.leftHom v) w) := by
  let hE := PrimeCorrField.isFunctionField v hM hF
  constructor
  · intro hpos; by_contra hne
    rw [primePlaceInter_eq_zero_of_ne hM hF f v w hne] at hpos; omega
  · intro hQ
    let Q := placeRestrictAlgHom hF hM f (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w)
    obtain ⟨u, hu⟩ := Place.exists_isUniformizer Q
    have hu1 : Q.ord u = 1 := (Q.isUniformizer_iff_ord_eq_one).mp hu
    rw [primePlaceInter_eq_of_uniformizer hM hF f hv w hQ hu1]
    have hαβ : PrimeCorrField.rightHom v ≠ (PrimeCorrField.leftHom v).comp f :=
      (graphPlace_eq_iff hM hF f v).not.mp hv
    have hβ := placeRestrictAlgHom_comp hF hM hE f (PrimeCorrField.leftHom v) w
    exact (ord_sub_uniformizer_le_and_eq hF hE (PrimeCorrField.rightHom v)
      ((PrimeCorrField.leftHom v).comp f) w hQ hβ hαβ hu1).2.1

/-- Only finitely many places `w` of `PrimeCorrField v` have `primePlaceInter hM hF f v w ≠ 0`. -/
theorem finite_support_primePlaceInter (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (v : NonConstPlace Ω M F) :
    {w : Place Ω (PrimeCorrField v) | primePlaceInter hM hF f v w ≠ 0}.Finite := by
  by_cases hv : v = graphPlace hM hF f
  · subst hv
    have h0 : {w : Place Ω (PrimeCorrField (graphPlace hM hF f)) |
        primePlaceInter hM hF f (graphPlace hM hF f) w ≠ 0} = ∅ := by
      ext w; simp [primePlaceInter]
    rw [h0]; exact Set.finite_empty
  · have hαβ : PrimeCorrField.rightHom v ≠ (PrimeCorrField.leftHom v).comp f :=
      (graphPlace_eq_iff hM hF f v).not.mp hv
    obtain ⟨x, hx⟩ : ∃ x : F, PrimeCorrField.rightHom v x ≠ PrimeCorrField.leftHom v (f x) := by
      by_contra hall; push Not at hall; exact hαβ (AlgHom.ext hall)
    let hE := PrimeCorrField.isFunctionField v hM hF
    let δ : PrimeCorrField v := PrimeCorrField.rightHom v x - PrimeCorrField.leftHom v (f x)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hx
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    have _ : IsScalarTower Ω F (PrimeCorrField v) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE (PrimeCorrField.rightHom v)
    have hfin1 : {w : Place Ω (PrimeCorrField v) | w.ord δ ≠ 0}.Finite :=
      Place.finite_setOf_ord_ne_zero hE δ
    have hfin2 : {w : Place Ω (PrimeCorrField v) |
        (w.restrict Ω F).ord x < 0}.Finite :=
      ((Place.finite_setOf_ord_ne_zero hF x).biUnion fun Q _ ↦
        Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField v) Ω F Q).subset fun w hw ↦
          Set.mem_biUnion (ne_of_lt hw) rfl
    refine (hfin1.union hfin2).subset fun w hw ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff, not_lt] at hnot
    have hpos : 0 < primePlaceInter hM hF f v w :=
      lt_of_le_of_ne (primePlaceInter_nonneg hM hF f v w) (Ne.symm hw)
    have hQ := (primePlaceInter_pos_iff hM hF f hv w).mp hpos
    let Q := placeRestrictAlgHom hF hM f (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w)
    obtain ⟨u, hu⟩ := Place.exists_isUniformizer Q
    have hu1 : Q.ord u = 1 := (Q.isUniformizer_iff_ord_eq_one).mp hu
    have hβ := placeRestrictAlgHom_comp hF hM hE f (PrimeCorrField.leftHom v) w
    have hle := ord_sub_uniformizer_le_and_eq hF hE (PrimeCorrField.rightHom v)
      ((PrimeCorrField.leftHom v).comp f) w hQ hβ hαβ hu1
    have hQeq : Q = w.restrict Ω F := hQ.symm
    have hxQ : x ∈ Q.integers := by
      rw [Q.mem_integers_iff_ord_nonneg, hQeq]; exact hnot.2
    have hval : w.valuation δ ≤
        w.valuation (PrimeCorrField.rightHom v u - ((PrimeCorrField.leftHom v).comp f) u) :=
      hle.2.2 x hxQ
    rw [w.valuation_eq_exp_neg_ord hδ, w.valuation_eq_exp_neg_ord hle.1,
      WithZero.exp_le_exp, hnot.1] at hval
    omega

/-- Local intersection multiplicity of a divisor `D` with `Γ_f` at `P : Place Ω M`
(evaluating to `0` on `ofPoint Γ_f.1`). -/
noncomputable def localGraphInter (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) :
    Divisor M (DoubleField Ω M F) →+ ℤ := by
  classical
  exact Finsupp.liftAddHom fun v : Place M (DoubleField Ω M F) ↦
    if hv : v ∈ Set.range (constPlace M hF) then
      let Q := hv.choose
      if placeRestrictAlgHom hF hM f P = Q then
        let _ := f.toRingHom.toAlgebra
        have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
        have _ := finiteDimensional_of_isFunctionField hF hM f
        { toFun := fun n ↦ n * (Place.ramificationIdx F P : ℤ)
          map_zero' := zero_mul _, map_add' := fun _ _ ↦ add_mul _ _ _ }
      else 0
    else
      let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      let hE := PrimeCorrField.isFunctionField vnc hM hF
      let _ := (PrimeCorrField.leftHom vnc).toRingHom.toAlgebra
      have _ : IsScalarTower Ω M (PrimeCorrField vnc) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom vnc).commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hM hE (PrimeCorrField.leftHom vnc)
      let S := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField vnc) Ω M P).toFinset
      { toFun := fun n ↦ n * ∑ w ∈ S, primePlaceInter hM hF f vnc w
        map_zero' := zero_mul _, map_add' := fun _ _ ↦ add_mul _ _ _ }

@[simp]
theorem localGraphInter_ofPoint_constPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) (Q : Place Ω F) :
    localGraphInter hM hF f P (WeilDivisor.ofPoint (constPlace M hF Q)) =
      (algConormDiv hF hM f (WeilDivisor.ofPoint Q)).coeff P := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint, localGraphInter,
    Finsupp.liftAddHom_apply_single, dite_eq_left ⟨Q, rfl⟩]
  have hch : (⟨Q, rfl⟩ : ∃ Q', constPlace M hF Q' = constPlace M hF Q).choose = Q :=
    constPlace_injective hF (⟨Q, rfl⟩ : ∃ Q', constPlace M hF Q' = constPlace M hF Q).choose_spec
  rw [hch]
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM f
  change (if P.restrict Ω F = Q then _ else (0 : ℤ →+ ℤ)) 1 =
    (Divisor.conorm Ω M (WeilDivisor.ofPoint Q)).coeff P
  rw [Divisor.coeff_conorm]
  split_ifs with hPQ
  · rw [hPQ, WeilDivisor.coeff_ofPoint_self, mul_one]; simp
  · rw [WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]; rfl

@[simp]
theorem localGraphInter_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) (C : Divisor Ω F) :
    localGraphInter hM hF f P (constConorm M hF C) = (algConormDiv hF hM f C).coeff P := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
      constConorm_ofPoint, localGraphInter_ofPoint_constPlace, WeilDivisor.coeff_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]

theorem localGraphInter_ofPoint_nonConst (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) (v : NonConstPlace Ω M F) :
    localGraphInter hM hF f P (WeilDivisor.ofPoint v.1) =
      ∑ᶠ w : {w : Place Ω (PrimeCorrField v) //
          placeRestrictAlgHom hM (PrimeCorrField.isFunctionField v hM hF)
            (PrimeCorrField.leftHom v) w = P},
        primePlaceInter hM hF f v w.1 := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint v.1), ← WeilDivisor.single_eq_zsmul_ofPoint, localGraphInter,
    Finsupp.liftAddHom_apply_single, dite_eq_right ((mem_nonConstPlace_iff hF v.1).mp v.2)]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul]
  let hE := PrimeCorrField.isFunctionField v hM hF
  let _ := (PrimeCorrField.leftHom v).toRingHom.toAlgebra
  have _ : IsScalarTower Ω M (PrimeCorrField v) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom v).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hE (PrimeCorrField.leftHom v)
  let _S := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField v) Ω M P).toFinset
  have hfin : Finite {w : Place Ω (PrimeCorrField v) //
      placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w = P} :=
    Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField v) Ω M P
  let _ : Fintype {w : Place Ω (PrimeCorrField v) //
      placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w = P} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun w hw ↦ ⟨w, (Set.Finite.mem_toFinset _).mp hw⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w _ ↦ ⟨w.1, (Set.Finite.mem_toFinset _).mpr w.2, rfl⟩) (fun _ _ ↦ rfl)

@[simp]
theorem localGraphInter_ofPoint_graphPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) :
    localGraphInter hM hF f P (WeilDivisor.ofPoint (graphPlace hM hF f).1) = 0 := by
  rw [localGraphInter_ofPoint_nonConst]
  exact finsum_eq_zero_of_forall_eq_zero fun w ↦ by simp [primePlaceInter]

theorem localGraphInter_nonneg (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M)
    {D : Divisor M (DoubleField Ω M F)} (hD : 0 ≤ D) :
    0 ≤ localGraphInter hM hF f P D := by
  classical
  rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D, map_sum]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul]
  refine mul_nonneg (WeilDivisor.coeff_nonneg hD v) ?_
  by_cases hv : v ∈ Set.range (constPlace M hF)
  · rcases hv with ⟨Q, rfl⟩
    rw [localGraphInter_ofPoint_constPlace]
    exact WeilDivisor.coeff_nonneg (algConormDiv_nonneg hF hM f (WeilDivisor.ofPoint_nonneg Q)) P
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
    change 0 ≤ localGraphInter hM hF f P (WeilDivisor.ofPoint vnc.1)
    rw [localGraphInter_ofPoint_nonConst]
    exact finsum_nonneg fun w ↦ primePlaceInter_nonneg hM hF f vnc w.1

/-- Only finitely many places `P : Place Ω M` have `localGraphInter hM hF f P D ≠ 0`. -/
theorem finite_support_localGraphInter (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (D : Divisor M (DoubleField Ω M F)) :
    {P : Place Ω M | localGraphInter hM hF f P D ≠ 0}.Finite := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add A B hA hB =>
    refine (hA.union hB).subset fun P hP ↦ ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, map_add] at hP ⊢
    by_contra h; push Not at h; exact hP (by rw [h.1, h.2, add_zero])
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint]
    have hpt : {P : Place Ω M | localGraphInter hM hF f P (WeilDivisor.ofPoint v) ≠ 0}.Finite := by
      by_cases hv : v ∈ Set.range (constPlace M hF)
      · rcases hv with ⟨Q, rfl⟩
        refine (algConormDiv hF hM f (WeilDivisor.ofPoint Q)).support.finite_toSet.subset
          fun P hP ↦ ?_
        rw [Set.mem_ofPred_eq, localGraphInter_ofPoint_constPlace] at hP
        exact Finsupp.mem_support_iff.mpr hP
      · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
        let hE := PrimeCorrField.isFunctionField vnc hM hF
        refine ((finite_support_primePlaceInter hM hF f vnc).image
          (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom vnc))).subset fun P hP ↦ ?_
        rw [Set.mem_ofPred_eq] at hP
        change localGraphInter hM hF f P (WeilDivisor.ofPoint vnc.1) ≠ 0 at hP
        rw [localGraphInter_ofPoint_nonConst] at hP
        by_contra hnot
        refine hP (finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_)
        by_contra hne; exact hnot ⟨w.1, hne, w.2⟩
    refine hpt.subset fun P hP ↦ ?_
    rw [Set.mem_ofPred_eq, map_zsmul, zsmul_eq_mul] at hP
    exact right_ne_zero_of_mul hP

/-- Global intersection number `graphInter hM hF f D = (Γ_f · D)` on `DoubleField Ω M F`,
with self-intersection `Γ_f · Γ_f = algFinrank f * (2 - 2 * genus Ω F)`. -/
noncomputable def graphInter (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) : Divisor M (DoubleField Ω M F) →+ ℤ where
  toFun D :=
    (∑ᶠ P : Place Ω M, localGraphInter hM hF f P D) +
      D.coeff (graphPlace hM hF f).1 * ((algFinrank f : ℤ) * (2 - 2 * (genus Ω F : ℤ)))
  map_zero' := by simp
  map_add' A B := by
    have hsum : ∑ᶠ P : Place Ω M, localGraphInter hM hF f P (A + B) =
        (∑ᶠ P : Place Ω M, localGraphInter hM hF f P A) +
        (∑ᶠ P : Place Ω M, localGraphInter hM hF f P B) := by
      simp_rw [map_add]
      exact finsum_add_distrib (finite_support_localGraphInter hM hF f A)
        (finite_support_localGraphInter hM hF f B)
    rw [hsum, WeilDivisor.coeff_add]; ring

theorem graphInter_eq_finsum_of_coeff_eq_zero (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {D : Divisor M (DoubleField Ω M F)}
    (hD : D.coeff (graphPlace hM hF f).1 = 0) :
    graphInter hM hF f D = ∑ᶠ P : Place Ω M, localGraphInter hM hF f P D := by
  change _ + D.coeff _ * _ = _; rw [hD, zero_mul, add_zero]

@[simp]
theorem graphInter_ofPoint_graphPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) :
    graphInter hM hF f (WeilDivisor.ofPoint (graphPlace hM hF f).1) =
      (algFinrank f : ℤ) * (2 - 2 * (genus Ω F : ℤ)) := by
  change (∑ᶠ P : Place Ω M, localGraphInter hM hF f P (WeilDivisor.ofPoint _)) + _ = _
  simp [localGraphInter_ofPoint_graphPlace]

@[simp]
theorem graphInter_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (C : Divisor Ω F) :
    graphInter hM hF f (constConorm M hF C) = (algFinrank f : ℤ) * Divisor.degree C := by
  have h0 : (constConorm M hF C).coeff (graphPlace hM hF f).1 = 0 :=
    coeff_constConorm_of_not_mem_range hF C ((mem_nonConstPlace_iff hF _).mp (graphPlace hM hF f).2)
  rw [graphInter_eq_finsum_of_coeff_eq_zero hM hF f h0]
  simp_rw [localGraphInter_constConorm]
  have hdeg : Divisor.degree (algConormDiv hF hM f C) =
      ∑ᶠ P : Place Ω M, (algConormDiv hF hM f C).coeff P := by
    rw [finsum_eq_sum_of_support_subset (fun P ↦ (algConormDiv hF hM f C).coeff P)
      (s := (algConormDiv hF hM f C).support) (fun P hP ↦ Finsupp.mem_support_iff.mpr hP)]
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint (algConormDiv hF hM f C)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, place_degree_eq_one hM P,
        Nat.cast_one, mul_one]
  rw [← hdeg, degree_algConormDiv]

theorem graphInter_ofPoint_nonConst_ne (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {v : NonConstPlace Ω M F} (hv : v ≠ graphPlace hM hF f) :
    graphInter hM hF f (WeilDivisor.ofPoint v.1) =
      ∑ᶠ w : Place Ω (PrimeCorrField v), primePlaceInter hM hF f v w := by
  classical
  have h0 : (WeilDivisor.ofPoint v.1).coeff (graphPlace hM hF f).1 = 0 :=
    WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hv (Subtype.ext h.symm))
  rw [graphInter_eq_finsum_of_coeff_eq_zero hM hF f h0]
  let hE := PrimeCorrField.isFunctionField v hM hF
  let S := (finite_support_primePlaceInter hM hF f v).toFinset
  let T := S.image (placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v))
  rw [finsum_eq_sum_of_support_subset _ (s := T) (fun P hP ↦ by
    rw [Function.mem_support, localGraphInter_ofPoint_nonConst] at hP
    by_contra hnot; refine hP (finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_)
    by_contra hne
    exact hnot (Finset.mem_image.mpr ⟨w.1, (Set.Finite.mem_toFinset _).mpr hne, w.2⟩)),
    finsum_eq_sum_of_support_subset _ (s := S) (fun w hw ↦ (Set.Finite.mem_toFinset _).mpr hw)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v))
    (fun w hw ↦ Finset.mem_image_of_mem _ hw)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [localGraphInter_ofPoint_nonConst]
  let SP := S.filter fun w ↦ placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w = P
  let liftFn : {x : Place Ω (PrimeCorrField v) // x ∈ SP} →
      {w : Place Ω (PrimeCorrField v) //
        placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w = P} :=
    fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
  rw [finsum_eq_sum_of_support_subset _ (s := SP.attach.image liftFn) (fun w hw ↦ by
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨w.1, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw, w.2⟩⟩,
      Finset.mem_attach _ _, rfl⟩)]
  have hlift_inj : ∀ a ∈ SP.attach, ∀ b ∈ SP.attach, liftFn a = liftFn b → a = b :=
    fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [Finset.sum_image (g := liftFn) hlift_inj]
  exact Finset.sum_attach SP (fun w ↦ primePlaceInter hM hF f v w)

theorem graphInter_nonneg_of_coeff_eq_zero (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) {D : Divisor M (DoubleField Ω M F)} (hD : 0 ≤ D)
    (h0 : D.coeff (graphPlace hM hF f).1 = 0) : 0 ≤ graphInter hM hF f D := by
  rw [graphInter_eq_finsum_of_coeff_eq_zero hM hF f h0]
  exact finsum_nonneg fun P ↦ localGraphInter_nonneg hM hF f P hD

end GraphIntersection

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
