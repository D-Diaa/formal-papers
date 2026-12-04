module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Ideal.Cotangent
public import PaperLib.NumberTheory.LocalField.MessingCrystal.ExponentialLog
public import PaperLib.NumberTheory.LocalField.MessingCrystal.CyclicVectorExtension
public import PaperLib.NumberTheory.LocalField.MessingCrystal.MessingHodgeFiltration

/-!
# Grothendieck–Messing Deformation Theory and Ordinary Kodaira–Spencer Coordinates

This module establishes the foundational Grothendieck–Messing deformation theorems connecting
Hopf vector extensions, divided-power exponential/logarithm torsion on `μ_{p^n}`, filtered
Messing crystals, and the classification of admissible Hodge filtration lifts over arbitrary
nilpotent divided-power thickenings.

## Main declarations

* `MessingCrystal.vectorGroupCotangentEquiv`: canonical `R`-linear isomorphism
  `CotangentSpace R (VectorGroupHopf R M) ≃ₗ[R] M`.
* `MessingCrystal.HopfVectorExtension.cotangentMap_proj_comp_incl`,
  `MessingCrystal.HopfVectorExtension.cotangentMap_splits`: exactness and splitting of the
  cotangent sequence of a Hopf vector extension.
* `MessingCrystal.isPrimitive_monoidAlgebra_eq_zero`,
  `MessingCrystal.bialgHom_symm_to_monoidAlgebra_trivial`:
  vanishing of primitive elements in group algebras `R[G]` and rigidity
  `Hom(Spec(R[G]), V(M)) = 0`.
* `MessingCrystal.pow_mem_oneAddSubgroup_iff_nsmul_pdLog`,
  `MessingCrystal.one_add_pow_of_isFirstOrder`,
  `MessingCrystal.pdExpElem_of_filtration_two_eq_bot`: PD logarithm characterization of
  `p^n`-torsion in `ker(𝔾_m(S) → 𝔾_m(S₀))` and first-order specialization.
* `MessingCrystal.FilteredPDCrystal`, `MessingCrystal.FilteredPDCrystalHom`,
  `MessingCrystal.admissibleFiltrationEquiv`: category of filtered crystals and the
  Grothendieck–Messing bijection classifying admissible Hodge filtration lifts as linear maps
  `Fil¹_T →ₗ[T.S] T.I • C₁` over any nilpotent PD thickening.
* `MessingCrystal.ordinary_grothendieck_messing_witness`: explicit first-order deformation
  witness for `ordinaryCrystal` over `dualNumberFixedBasePDThickening (ZMod p)`.

## References

* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. IV–V.
-/

public section

noncomputable section

open CategoryTheory
open TauCeti
open scoped TensorProduct

namespace MessingCrystal

universe u v w

/-! ### 1. Vector Group Cotangent Sequence and Multiplicative Rigidity -/

section VectorCotangentAndRigidity

/-- Canonical `R`-linear identification `CotangentSpace R (Sym_R(M)) ≃ₗ[R] M`. -/
def vectorGroupCotangentEquiv (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] :
    TauCeti.Bialgebra.CotangentSpace R (VectorGroupHopf R M) ≃ₗ[R] M := by
  let _ : Module Rᵐᵒᵖ M :=
    { smul := fun r m ↦ r.unop • m
      one_smul := fun m ↦ one_smul R m
      mul_smul := fun x y m ↦ by
        change (y.unop * x.unop) • m = x.unop • (y.unop • m)
        rw [mul_comm, mul_smul]
      smul_zero := fun r ↦ smul_zero r.unop
      smul_add := fun r ↦ smul_add r.unop
      add_smul := fun r s m ↦ add_smul r.unop s.unop m
      zero_smul := fun m ↦ zero_smul R m }
  let _ : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  let A := VectorGroupHopf R M
  let ψ : A →ₐ[R] TrivSqZeroExt R M := SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R M)
  have hfst : (TrivSqZeroExt.fstHom R R M).comp ψ = Bialgebra.counitAlgHom R A := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    simp [A, ψ, SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι]
  have hψ_aug : ∀ a : TauCeti.Bialgebra.AugmentationIdeal R A,
      ψ (a : A) = TrivSqZeroExt.inr (TrivSqZeroExt.snd (ψ (a : A))) := by
    intro a
    ext
    · have ha : Bialgebra.counitAlgHom R A (a : A) = 0 := a.2
      have h := AlgHom.congr_fun hfst (a : A)
      rw [AlgHom.comp_apply, ha] at h
      simpa using h
    · rfl
  let fAux : TauCeti.Bialgebra.AugmentationIdeal R A →ₗ[R] M :=
    (TrivSqZeroExt.sndHom R M).comp
      (ψ.toLinearMap.comp
        ((TauCeti.Bialgebra.AugmentationIdeal R A).subtype.restrictScalars R))
  have hfAux_mul : ∀ x y : TauCeti.Bialgebra.AugmentationIdeal R A, fAux (x * y) = 0 := by
    intro x y
    change TrivSqZeroExt.snd (ψ ((x : A) * (y : A))) = 0
    rw [map_mul, hψ_aug x, hψ_aug y, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.snd_zero]
  let fwd : TauCeti.Bialgebra.CotangentSpace R A →ₗ[R] M :=
    Ideal.Cotangent.lift fAux hfAux_mul
  let bwd : M →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A :=
    (TauCeti.Bialgebra.cotangentMap R A).comp (SymmetricAlgebra.ι R M)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro m
    change fwd (TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m)) = m
    have hε : Coalgebra.counit (R := R) (SymmetricAlgebra.ι R M m) = 0 := by
      change Bialgebra.counitAlgHom R A (SymmetricAlgebra.ι R M m) = 0
      simp [A, SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι]
    have hcot : TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m) =
        (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent
          ⟨SymmetricAlgebra.ι R M m, by simp [hε]⟩ := by
      rw [TauCeti.Bialgebra.cotangentMap_apply]
      congr 1
      ext
      simp [hε]
    rw [hcot]
    change Ideal.Cotangent.lift fAux hfAux_mul
      ((TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent
        ⟨SymmetricAlgebra.ι R M m, by simp [hε]⟩) = m
    rw [Ideal.Cotangent.lift_toCotangent]
    change TrivSqZeroExt.snd (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R M)
      (SymmetricAlgebra.ι R M m)) = m
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  · apply LinearMap.ext; intro w
    obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A w
    induction a using SymmetricAlgebra.induction with
    | algebraMap r =>
      have halg : (algebraMap R A r : A) = r • (1 : A) := Algebra.algebraMap_eq_smul_one r
      rw [halg, map_smul, TauCeti.Bialgebra.cotangentMap_one, smul_zero, map_zero, map_zero]
    | ι m =>
      have hε : Coalgebra.counit (R := R) (SymmetricAlgebra.ι R M m) = 0 := by
        change Bialgebra.counitAlgHom R A (SymmetricAlgebra.ι R M m) = 0
        simp [A, SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι]
      have hcot : TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m) =
          (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent
            ⟨SymmetricAlgebra.ι R M m, by simp [hε]⟩ := by
        rw [TauCeti.Bialgebra.cotangentMap_apply]
        congr 1
        ext
        simp [hε]
      change bwd (fwd (TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m))) =
        TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m)
      rw [hcot]
      change bwd (Ideal.Cotangent.lift fAux hfAux_mul
        ((TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent
          ⟨SymmetricAlgebra.ι R M m, by simp [hε]⟩)) = _
      rw [Ideal.Cotangent.lift_toCotangent]
      have hf : fAux ⟨SymmetricAlgebra.ι R M m, by simp [hε]⟩ = m := by
        change TrivSqZeroExt.snd (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R M)
          (SymmetricAlgebra.ι R M m)) = m
        rw [SymmetricAlgebra.lift_ι_apply]
        rfl
      rw [hf]
      exact hcot
    | mul x y hx hy =>
      rw [TauCeti.Bialgebra.cotangentMap_mul, map_add, map_add, map_smul, map_smul,
        map_smul, map_smul, hx, hy]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]

@[simp]
theorem vectorGroupCotangentEquiv_apply_ι {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (m : M) :
    vectorGroupCotangentEquiv R M
      (TauCeti.Bialgebra.cotangentMap R (VectorGroupHopf R M) (SymmetricAlgebra.ι R M m)) = m := by
  let A := VectorGroupHopf R M
  have heq : (vectorGroupCotangentEquiv R M).symm m =
      TauCeti.Bialgebra.cotangentMap R A (SymmetricAlgebra.ι R M m) := rfl
  rw [← heq, LinearEquiv.apply_symm_apply]

theorem HopfVectorExtension.cotangentMap_proj_comp_incl {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) :
    (TauCeti.Bialgebra.cotangentSpaceMap E.proj).comp
      (TauCeti.Bialgebra.cotangentSpaceMap E.incl) = 0 := by
  apply LinearMap.ext; intro w
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A w
  simp only [LinearMap.comp_apply, TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
    LinearMap.zero_apply]
  have hpi : E.proj (E.incl a) =
      algebraMap R (VectorGroupHopf R M) (Bialgebra.counitAlgHom R A a) :=
    AlgHom.congr_fun E.proj_comp_incl a
  rw [hpi, Algebra.algebraMap_eq_smul_one, map_smul, TauCeti.Bialgebra.cotangentMap_one, smul_zero]

theorem HopfVectorExtension.cotangentMap_proj_surjective {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) :
    Function.Surjective (TauCeti.Bialgebra.cotangentSpaceMap E.proj) := by
  intro w
  obtain ⟨y, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R (VectorGroupHopf R M) w
  obtain ⟨h, rfl⟩ := E.proj_surjective y
  exact ⟨TauCeti.Bialgebra.cotangentMap R E.H h,
    TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap E.proj h⟩

theorem HopfVectorExtension.cotangentMap_splits {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    {E : HopfVectorExtension R A M} (hE : E.Splits) :
    ∃ σ : TauCeti.Bialgebra.CotangentSpace R E.H →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A,
      σ.comp (TauCeti.Bialgebra.cotangentSpaceMap E.incl) = LinearMap.id := by
  rw [HopfVectorExtension.splits_iff] at hE
  obtain ⟨s, hs⟩ := hE
  refine ⟨TauCeti.Bialgebra.cotangentSpaceMap s, ?_⟩
  apply LinearMap.ext; intro w
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A w
  simp only [LinearMap.comp_apply, TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
    LinearMap.id_apply]
  change TauCeti.Bialgebra.cotangentMap R A ((s.comp E.incl) a) = _
  rw [hs]; rfl

/-- Over any commutative ring `R` and commutative group `G`, the group algebra `R[G]` has no
nonzero primitive elements. -/
theorem isPrimitive_monoidAlgebra_eq_zero (R : Type u) [CommRing R] {G : Type*} [CommGroup G]
    (x : MonoidAlgebra R G)
    (hx : Bialgebra.comulAlgHom R (MonoidAlgebra R G) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    x = 0 := by
  classical
  apply (MonoidAlgebra.coeffLinearEquiv R).injective
  ext g
  let evalCoeff (k : G) : MonoidAlgebra R G →ₗ[R] R :=
    (Finsupp.lapply k).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hev_eq : ∀ z : MonoidAlgebra R G, evalCoeff g z = (MonoidAlgebra.coeffLinearEquiv R z) g :=
    fun _ ↦ rfl
  have hev_single : ∀ (k : G) (c : R),
      evalCoeff g (MonoidAlgebra.single k c) = if k = g then c else 0 := by
    intro k c
    rw [hev_eq]
    have hc : (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single k c) =
        Finsupp.single k c := by
      ext a; simp [MonoidAlgebra.coeff_single]
    rw [hc, Finsupp.single_apply]
  let φ : (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G) →ₗ[R] R :=
    (Algebra.TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (evalCoeff g) (evalCoeff g))
  have hcomul : ∀ y : MonoidAlgebra R G,
      φ (Bialgebra.comulAlgHom R (MonoidAlgebra R G) y) = evalCoeff g y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [map_zero]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | single h r =>
      have hco : Bialgebra.comulAlgHom R (MonoidAlgebra R G) (MonoidAlgebra.single h r) =
          MonoidAlgebra.single h r ⊗ₜ[R] MonoidAlgebra.single h (1 : R) := by
        have h1 : r • MonoidAlgebra.single h (1 : R) = MonoidAlgebra.single h r := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [← h1, map_smul]
        change r • (Coalgebra.comul (R := R) (MonoidAlgebra.single h (1 : R))) = _
        rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul]
        change r • (MonoidAlgebra.single h (1 : R) ⊗ₜ[R] MonoidAlgebra.single h (1 : R)) = _
        rw [TensorProduct.smul_tmul', h1]
      rw [hco]
      change (evalCoeff g (MonoidAlgebra.single h r)) •
          (evalCoeff g (MonoidAlgebra.single h (1 : R))) = evalCoeff g (MonoidAlgebra.single h r)
      rw [hev_single, hev_single, smul_eq_mul]
      split_ifs with hhg
      · simp
      · simp
  have hev := congrArg φ hx
  rw [hcomul x, map_add] at hev
  change evalCoeff g x = (evalCoeff g x) • (evalCoeff g (1 : MonoidAlgebra R G)) +
    (evalCoeff g (1 : MonoidAlgebra R G)) • (evalCoeff g x) at hev
  rw [smul_eq_mul, smul_eq_mul, MonoidAlgebra.one_def, hev_single] at hev
  change (MonoidAlgebra.coeffLinearEquiv R x) g = _ at hev
  change (MonoidAlgebra.coeffLinearEquiv R x) g =
    (MonoidAlgebra.coeffLinearEquiv R (0 : MonoidAlgebra R G)) g
  rw [map_zero, Finsupp.zero_apply]
  by_cases hg1 : g = 1
  · subst hg1
    split_ifs at hev with h11
    · rw [mul_one, one_mul] at hev
      change (MonoidAlgebra.coeffLinearEquiv R x) 1 =
        (MonoidAlgebra.coeffLinearEquiv R x) 1 + (MonoidAlgebra.coeffLinearEquiv R x) 1 at hev
      linear_combination -hev
    · exact absurd rfl h11
  · split_ifs at hev with h1g
    · exact absurd h1g.symm hg1
    · rw [mul_zero, zero_mul, add_zero] at hev
      exact hev

/-- Every bialgebra homomorphism `Sym_R(M) →ₐc[R] R[G]` (dual to `Spec(R[G]) → V(M)`) factors
trivially through the unit and counit over any commutative ring `R`. -/
theorem bialgHom_symm_to_monoidAlgebra_trivial (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] {G : Type w} [CommGroup G]
    (f : VectorGroupHopf R M →ₐc[R] MonoidAlgebra R G) :
    f = (Bialgebra.unitBialgHom R (MonoidAlgebra R G)).comp
      (Bialgebra.counitBialgHom R (VectorGroupHopf R M)) := by
  apply BialgHom.coe_toAlgHom_injective
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext; intro m
  have hprim : Bialgebra.comulAlgHom R (MonoidAlgebra R G) (f (SymmetricAlgebra.ι R M m)) =
      f (SymmetricAlgebra.ι R M m) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] f (SymmetricAlgebra.ι R M m) := by
    have hf := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) (SymmetricAlgebra.ι R M m)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one] at hf
    exact hf.symm
  have h0 := isPrimitive_monoidAlgebra_eq_zero R (f (SymmetricAlgebra.ι R M m)) hprim
  change f (SymmetricAlgebra.ι R M m) =
    Bialgebra.unitBialgHom R _ (Bialgebra.counitAlgHom R (VectorGroupHopf R M)
      (SymmetricAlgebra.ι R M m))
  rw [SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι, map_zero, h0]

end VectorCotangentAndRigidity

/-! ### 2. PD Logarithm Torsion and First-Order Exponential Identities -/

section PDTorsion

theorem pdExpEquiv_pow {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
    (T : NilpotentPDThickening.{u, v, w} A hJ) (hpd : T.IsPDNilpotent)
    (x : Multiplicative T.I) (k : ℕ) :
    pdExpEquiv T hpd (x ^ k) = (pdExpEquiv T hpd x) ^ k :=
  map_pow (pdExpEquiv T hpd) x k

theorem pow_mem_oneAddSubgroup_iff_nsmul_pdLog {A : Type u} [CommRing A] {J : Ideal A}
    {hJ : DividedPowers J} (T : NilpotentPDThickening.{u, v, w} A hJ) (hpd : T.IsPDNilpotent)
    (u : T.oneAddSubgroup) (k : ℕ) :
    u ^ k = 1 ↔ k • pdLog T hpd u = 0 := by
  have hsymm : Multiplicative.toAdd ((pdExpEquiv T hpd).symm u) = pdLog T hpd u := by
    ext; simp [pdExpEquiv_symm_apply, coe_pdLog]
  have hk_eq : k • pdLog T hpd u = Multiplicative.toAdd ((pdExpEquiv T hpd).symm (u ^ k)) := by
    rw [map_pow, toAdd_pow, hsymm]
  constructor
  · intro hu
    rw [hk_eq, hu, map_one, toAdd_one]
  · intro hk
    rw [hk_eq, ← toAdd_one] at hk
    exact (pdExpEquiv T hpd).symm.injective
      ((Multiplicative.toAdd.injective hk).trans (map_one _).symm)

theorem one_add_pow_of_isFirstOrder {A : Type u} [CommRing A] {J : Ideal A}
    {hJ : DividedPowers J} (T : NilpotentPDThickening.{u, v, w} A hJ) (h1 : T.IsFirstOrder)
    {x : T.S} (hx : x ∈ T.I) (k : ℕ) :
    (1 + x) ^ k = 1 + (k : T.S) * x := by
  have hx2 : x ^ 2 = 0 := by
    have hmem : x ^ 2 ∈ T.I ^ 2 := Ideal.pow_mem_pow hx 2
    rw [(NilpotentPDThickening.isFirstOrder_iff).mp h1] at hmem
    exact hmem
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, one_mul, mul_one, mul_assoc, ← sq, hx2,
      mul_zero, add_zero, add_assoc]
    push_cast
    ring

theorem pdExpElem_of_filtration_two_eq_bot {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) [PaperLib.DividedPowers.IsNilpotent hI]
    (h2 : PaperLib.DividedPowers.filtration hI 2 = ⊥) {x : S} (hx : x ∈ I) :
    pdExpElem hI x = 1 + x := by
  rw [pdExpElem_eq_trunc hI h2 hx, pdExpTrunc_def]
  simp [Finset.sum_range_succ, hI.dpow_zero hx, hI.dpow_one hx]

theorem pdLogElem_of_filtration_two_eq_bot {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) [PaperLib.DividedPowers.IsNilpotent hI]
    (h2 : PaperLib.DividedPowers.filtration hI 2 = ⊥) {y : S} (hy : y ∈ I) :
    pdLogElem hI y = y := by
  rw [pdLogElem_eq_trunc hI h2 hy, pdLogTrunc_def]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp [hI.dpow_one hy]

end PDTorsion

/-! ### 3. Filtered Messing Crystals and Grothendieck–Messing Classification -/

section FilteredCrystals

variable {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
  (S₀ : Type w) [CommRing S₀] [Algebra A S₀]

/-- A filtered Messing crystal at a fixed-base nilpotent PD thickening `T`: a Messing crystal `𝒟`
together with a Hodge filtration on `𝒟.baseEval T` and an admissible lift to `𝒟.eval T`. -/
structure FilteredPDCrystal (T : FixedBasePDThickening.{u, v, w} hJ S₀) where
  /-- Underlying Messing crystal. -/
  crystal : PDCrystal.{u, v, w} hJ S₀
  /-- Hodge filtration on `crystal.baseEval T`. -/
  baseFil : CrystalHodgeFiltration crystal T
  /-- Admissible lift of `baseFil` to `crystal.eval T`. -/
  liftedFil : AdmissibleFiltration crystal T baseFil

/-- A morphism of filtered Messing crystals over `T`: a crystal morphism preserving the lifted
admissible filtration. -/
@[ext]
structure FilteredPDCrystalHom {T : FixedBasePDThickening.{u, v, w} hJ S₀}
    (ℱ₁ ℱ₂ : FilteredPDCrystal.{u, v, w} hJ S₀ T) extends
    PDCrystalHom ℱ₁.crystal ℱ₂.crystal where
  /-- Preservation of the admissible Hodge filtration at `T`. -/
  map_filT : ℱ₁.liftedFil.filT.map (app T) ≤ ℱ₂.liftedFil.filT

instance instCategoryFilteredPDCrystal (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    Category (FilteredPDCrystal.{u, v, w} hJ S₀ T) :=
  let cs : CategoryStruct (FilteredPDCrystal.{u, v, w} hJ S₀ T) :=
    { Hom := FilteredPDCrystalHom hJ S₀
      id := fun ℱ ↦
        { app := fun _ ↦ LinearMap.id
          naturality := fun _ _ ↦ rfl
          map_filT := fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hx }
      comp := fun {ℱ₁ ℱ₂ ℱ₃} (f : FilteredPDCrystalHom hJ S₀ ℱ₁ ℱ₂)
          (g : FilteredPDCrystalHom hJ S₀ ℱ₂ ℱ₃) ↦
        { app := fun T' ↦ (g.app T').comp (f.app T')
          naturality := fun {T₁ T₂} u x ↦ by
            simp only [LinearMap.comp_apply, f.naturality, g.naturality]
          map_filT := fun _ hz ↦ by
            obtain ⟨x, hx, rfl⟩ := hz
            exact g.map_filT ⟨f.app T x, f.map_filT ⟨x, hx, rfl⟩, rfl⟩ } }
  { toCategoryStruct := cs
    id_comp := fun _ ↦ by
      apply FilteredPDCrystalHom.ext; funext T'; exact LinearMap.ext fun _ ↦ rfl
    comp_id := fun _ ↦ by
      apply FilteredPDCrystalHom.ext; funext T'; exact LinearMap.ext fun _ ↦ rfl
    assoc := fun _ _ _ ↦ by
      apply FilteredPDCrystalHom.ext; funext T'; exact LinearMap.ext fun _ ↦ rfl }

variable {hJ S₀}

/-- Graph submodule `{ v + δ v | v ∈ F }` of `F ⊕ C = M` attached to `δ : F →ₗ[R] C`. -/
def graphSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F C : Submodule R M) (δ : F →ₗ[R] C) : Submodule R M :=
  LinearMap.range (F.subtype + C.subtype.comp δ)

@[simp]
theorem mem_graphSubmodule_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F C : Submodule R M) (δ : F →ₗ[R] C) (x : M) :
    x ∈ graphSubmodule F C δ ↔ ∃ v : F, (v : M) + (δ v : M) = x :=
  Iff.rfl

theorem isCompl_graphSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F C : Submodule R M} (hFC : IsCompl F C) (δ : F →ₗ[R] C) :
    IsCompl (graphSubmodule F C δ) C := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨v, hv⟩, hxC⟩
    change (v : M) + (δ v : M) = x at hv
    have hvC : (v : M) ∈ C := by
      have h1 : (v : M) = x - (δ v : M) := by rw [← hv]; abel
      rw [h1]
      exact C.sub_mem hxC (δ v).2
    have hv0 : (v : M) = 0 := Submodule.disjoint_def.mp hFC.disjoint (v : M) v.2 hvC
    have hv' : v = 0 := Subtype.ext hv0
    rw [Submodule.mem_bot, ← hv, hv', ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero,
      add_zero]
  · rw [eq_top_iff]
    intro x _
    have htop : F ⊔ C = ⊤ := hFC.codisjoint.eq_top
    have hx : x ∈ F ⊔ C := htop ▸ Submodule.mem_top
    obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    have hsum : f + c = (f + (δ ⟨f, hf⟩ : M)) + (c - (δ ⟨f, hf⟩ : M)) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup ⟨⟨f, hf⟩, rfl⟩ (C.sub_mem hc (δ ⟨f, hf⟩).2)

private lemma baseEvalMap_smul_eq_zero {T : FixedBasePDThickening.{u, v, w} hJ S₀}
    {𝒟 : PDCrystal.{u, v, w} hJ S₀} {a : T.S} (ha : a ∈ T.I) (x : 𝒟.eval T) :
    𝒟.baseEvalMap T (a • x) = 0 := by
  rw [(𝒟.baseEvalMap T).map_smulₛₗ]
  have ha0 : T.q.toRingHom a = 0 := RingHom.mem_ker.mp (T.ker_q.symm ▸ ha)
  rw [ha0, zero_smul]

private lemma baseEvalMap_eq_zero_of_mem_smul {T : FixedBasePDThickening.{u, v, w} hJ S₀}
    {𝒟 : PDCrystal.{u, v, w} hJ S₀} {x : 𝒟.eval T} (hx : x ∈ T.I • (⊤ : Submodule T.S (𝒟.eval T))) :
    𝒟.baseEvalMap T x = 0 := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    exact baseEvalMap_smul_eq_zero ha y
  · intro u v hu hv
    rw [map_add, hu, hv, add_zero]

private lemma span_baseEvalMap_eq_image {T : FixedBasePDThickening.{u, v, w} hJ S₀}
    {𝒟 : PDCrystal.{u, v, w} hJ S₀} (F : Submodule T.S (𝒟.eval T)) (y : 𝒟.baseEval T) :
    y ∈ Submodule.span S₀ ((𝒟.baseEvalMap T) '' (F : Set (𝒟.eval T))) ↔
      ∃ x ∈ F, 𝒟.baseEvalMap T x = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, rfl⟩
    | zero => exact ⟨0, F.zero_mem, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨x₁, hx₁, rfl⟩ := hu
      obtain ⟨x₂, hx₂, rfl⟩ := hv
      exact ⟨x₁ + x₂, F.add_mem hx₁ hx₂, map_add (𝒟.baseEvalMap T) x₁ x₂⟩
    | smul s u _ hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨t, rfl⟩ := T.q_surjective s
      exact ⟨t • x, F.smul_mem t hx, (𝒟.baseEvalMap T).map_smulₛₗ t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, hx, rfl⟩

private lemma ker_le_ideal_smul_of_isBaseChangeAlong
    {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {φ : R →+* S} (hφ : Function.Surjective φ)
    {α : M →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α) {x : M} (hx : α x = 0) :
    x ∈ RingHom.ker φ • (⊤ : Submodule R M) := by
  let _ : Algebra R S := φ.toAlgebra
  let I := RingHom.ker φ
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  have hwell : ∀ {r₁ r₂ : R} (hr : φ r₁ = φ r₂) (m : M),
      (I • (⊤ : Submodule R M)).mkQ (r₁ • m) = (I • (⊤ : Submodule R M)).mkQ (r₂ • m) := by
    intro r₁ r₂ hr m
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem : r₁ - r₂ ∈ I := by simp [I, RingHom.mem_ker, hr]
    rw [← sub_smul]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  let ψ : S →ₗ[R] (M →ₗ[R] Q) :=
    { toFun := fun s ↦ (I • (⊤ : Submodule R M)).mkQ.comp
        (LinearMap.lsmul R M (Function.surjInv hφ s))
      map_add' := fun s₁ s₂ ↦ by
        ext m
        change (I • (⊤ : Submodule R M)).mkQ ((Function.surjInv hφ (s₁ + s₂)) • m) =
          (I • (⊤ : Submodule R M)).mkQ ((Function.surjInv hφ s₁) • m) +
            (I • (⊤ : Submodule R M)).mkQ ((Function.surjInv hφ s₂) • m)
        rw [← map_add, ← add_smul]
        apply hwell
        simp [Function.surjInv_eq hφ]
      map_smul' := fun r s ↦ by
        ext m
        change (I • (⊤ : Submodule R M)).mkQ ((Function.surjInv hφ (r • s)) • m) =
          r • (I • (⊤ : Submodule R M)).mkQ ((Function.surjInv hφ s) • m)
        rw [← map_smul, ← mul_smul]
        apply hwell
        rw [map_mul, Function.surjInv_eq hφ, Function.surjInv_eq hφ]
        rfl }
  have hten : (1 : S) ⊗ₜ[R] x = 0 := by
    apply hα.equiv.injective
    rw [hα.equiv_tmul, hx, smul_zero, map_zero]
  have hmk : (I • (⊤ : Submodule R M)).mkQ x = 0 := by
    have h0 := congrArg (TensorProduct.lift ψ) hten
    rw [map_zero, TensorProduct.lift.tmul] at h0
    have h1 : ψ 1 x = (I • (⊤ : Submodule R M)).mkQ x := by
      have hx1 : (I • (⊤ : Submodule R M)).mkQ ((1 : R) • x) =
          (I • (⊤ : Submodule R M)).mkQ x := by rw [one_smul]
      exact (hwell (by rw [Function.surjInv_eq hφ, map_one]) x).trans hx1
    exact h1.symm.trans h0
  simpa [I] using (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R M))).mp hmk

/-- Grothendieck–Messing bijection: over any nilpotent fixed-base PD thickening `T` (`T.I^n = ⊥`,
`1 ≤ n`), the set of admissible lifts of `F₀` to `𝒟.eval T` is in canonical bijection with
`T.S`-linear maps `F₁.filT →ₗ[T.S] (T.I • C₁)`, sending `δ` to the graph `{v + δ v | v ∈ F₁}`. -/
def admissibleFiltrationEquiv {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) {n : ℕ} (_hn1 : 1 ≤ n) (hn : T.I ^ n = ⊥)
    {F₀ : CrystalHodgeFiltration 𝒟 T} (F₁ : AdmissibleFiltration 𝒟 T F₀)
    {C₁ : Submodule T.S (𝒟.eval T)} (hFC : IsCompl F₁.filT C₁) :
    AdmissibleFiltration 𝒟 T F₀ ≃ (F₁.filT →ₗ[T.S] ↥(T.I • C₁)) := by
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  let _ : Module T.S (𝒟.baseEval T) := Module.compHom (𝒟.baseEval T) T.q.toRingHom
  have hsmul_le : T.I • C₁ ≤ C₁ := Submodule.smul_le.mpr fun a _ c hc ↦ C₁.smul_mem a hc
  let r₁ : 𝒟.eval T →ₗ[T.S] F₁.filT :=
    (LinearMap.fst T.S F₁.filT C₁).comp (F₁.filT.prodEquivOfIsCompl C₁ hFC).symm.toLinearMap
  let rC : 𝒟.eval T →ₗ[T.S] C₁ :=
    (LinearMap.snd T.S F₁.filT C₁).comp (F₁.filT.prodEquivOfIsCompl C₁ hFC).symm.toLinearMap
  have hr₁_left : ∀ v : F₁.filT, r₁ (v : 𝒟.eval T) = v := fun v ↦ by
    change ((F₁.filT.prodEquivOfIsCompl C₁ hFC).symm (v : 𝒟.eval T)).1 = v
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  have hr₁_right : ∀ c : C₁, r₁ (c : 𝒟.eval T) = 0 := fun c ↦ by
    change ((F₁.filT.prodEquivOfIsCompl C₁ hFC).symm (c : 𝒟.eval T)).1 = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  have hrC_left : ∀ v : F₁.filT, rC (v : 𝒟.eval T) = 0 := fun v ↦ by
    change ((F₁.filT.prodEquivOfIsCompl C₁ hFC).symm (v : 𝒟.eval T)).2 = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  have hrC_right : ∀ c : C₁, rC (c : 𝒟.eval T) = c := fun c ↦ by
    change ((F₁.filT.prodEquivOfIsCompl C₁ hFC).symm (c : 𝒟.eval T)).2 = c
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  have hdecomp : ∀ x : 𝒟.eval T, x = (r₁ x : 𝒟.eval T) + (rC x : 𝒟.eval T) := fun x ↦ by
    simpa [r₁, rC, Submodule.coe_prodEquivOfIsCompl'] using
      ((F₁.filT.prodEquivOfIsCompl C₁ hFC).apply_symm_apply x).symm
  let C₀ : Submodule S₀ (𝒟.baseEval T) :=
    Submodule.span S₀ ((𝒟.baseEvalMap T) '' (C₁ : Set (𝒟.eval T)))
  have hdisj : Disjoint F₀.fil C₀ := by
    let p₁ : 𝒟.eval T →ₗ[T.S] 𝒟.eval T := F₁.filT.subtype.comp r₁
    have hp₁_left : ∀ v : F₁.filT, p₁ (v : 𝒟.eval T) = v :=
      fun v ↦ congrArg Subtype.val (hr₁_left v)
    have hp₁_right : ∀ c : C₁, p₁ (c : 𝒟.eval T) = 0 := fun c ↦ congrArg Subtype.val (hr₁_right c)
    let _ : IsScalarTower T.S S₀ (𝒟.baseEval T) := ⟨fun r s z ↦ by
      change (T.q r * s) • z = T.q r • (s • z); rw [mul_smul]⟩
    let α' : 𝒟.eval T →ₗ[T.S] 𝒟.baseEval T :=
      { toFun := 𝒟.baseEvalMap T
        map_add' := (𝒟.baseEvalMap T).map_add'
        map_smul' := (𝒟.baseEvalMap T).map_smul' }
    have hbc := 𝒟.isBaseChangeAlong_baseEvalMap T
    rw [isBaseChangeAlong_def] at hbc
    have ibc : IsBaseChange S₀ α' := hbc
    let p₀ : 𝒟.baseEval T →ₗ[S₀] 𝒟.baseEval T := ibc.lift (α'.comp p₁)
    have hp₀ : ∀ x : 𝒟.eval T, p₀ (𝒟.baseEvalMap T x) = 𝒟.baseEvalMap T (p₁ x) := fun x ↦
      LinearMap.congr_fun (ibc.lift_comp (α'.comp p₁)) x
    have hp₀_F : ∀ y ∈ F₀.fil, p₀ y = y := by
      intro y hy
      rw [← F₁.baseChange_eq] at hy
      obtain ⟨v, hv, rfl⟩ := (span_baseEvalMap_eq_image F₁.filT y).mp hy
      rw [hp₀, hp₁_left ⟨v, hv⟩]
    have hp₀_C : ∀ y ∈ C₀, p₀ y = 0 := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := (span_baseEvalMap_eq_image C₁ y).mp hy
      rw [hp₀, hp₁_right ⟨c, hc⟩, map_zero]
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hyF, hyC⟩
    rw [Submodule.mem_bot, ← hp₀_F y hyF, hp₀_C y hyC]
  let hmk : ∀ F₂ : AdmissibleFiltration 𝒟 T F₀,
      F₂.filT ≃ₗ[T.S] F₁.filT := fun F₂ ↦ by
    let u : F₂.filT →ₗ[T.S] F₁.filT := r₁.comp F₂.filT.subtype
    have hu_surj : Function.Surjective u := by
      have hstep : (⊤ : Submodule T.S F₁.filT) ≤ LinearMap.range u ⊔ (T.I • ⊤) := by
        intro v _
        have hv0 : 𝒟.baseEvalMap T (v : 𝒟.eval T) ∈ F₀.fil := by
          rw [← F₁.baseChange_eq]
          exact Submodule.subset_span ⟨(v : 𝒟.eval T), v.2, rfl⟩
        rw [← F₂.baseChange_eq] at hv0
        obtain ⟨w, hw, hw_eq⟩ := (span_baseEvalMap_eq_image F₂.filT _).mp hv0
        have hdiff : (v : 𝒟.eval T) - w ∈ T.I • (⊤ : Submodule T.S (𝒟.eval T)) := by
          have hker : RingHom.ker T.q.toRingHom = T.I := T.ker_q
          rw [← hker]
          exact ker_le_ideal_smul_of_isBaseChangeAlong T.q_surjective
            (𝒟.isBaseChangeAlong_baseEvalMap T) (by rw [map_sub, hw_eq, sub_self])
        have hr_diff : v - u ⟨w, hw⟩ ∈ T.I • (⊤ : Submodule T.S F₁.filT) := by
          have hsub : r₁ ((v : 𝒟.eval T) - w) = v - u ⟨w, hw⟩ := by
            rw [map_sub, hr₁_left v]; rfl
          rw [← hsub]
          refine Submodule.smul_induction_on hdiff ?_ ?_
          · intro a ha y _
            rw [map_smul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          · intro a b ha hb
            rw [map_add]
            exact Submodule.add_mem _ ha hb
        have heq : v = u ⟨w, hw⟩ + (v - u ⟨w, hw⟩) := by abel
        rw [heq]
        exact Submodule.add_mem_sup ⟨⟨w, hw⟩, rfl⟩ hr_diff
      have hpow : ∀ k : ℕ, (⊤ : Submodule T.S F₁.filT) ≤ LinearMap.range u ⊔ (T.I ^ k • ⊤) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
          exact le_sup_of_le_right le_rfl
        | succ k ih =>
          intro v hv
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih hv)
          have hb_step : ∀ y ∈ T.I ^ k • (⊤ : Submodule T.S F₁.filT),
              y ∈ LinearMap.range u ⊔ (T.I ^ (k + 1) • ⊤) := by
            intro y hy
            refine Submodule.smul_induction_on hy ?_ ?_
            · intro r hr z _
              obtain ⟨a₁, ha₁, b₁, hb₁, hzb⟩ :=
                Submodule.mem_sup.mp (hstep (x := z) Submodule.mem_top)
              rw [← hzb, smul_add]
              refine Submodule.add_mem_sup ((LinearMap.range u).smul_mem r ha₁) ?_
              rw [pow_succ]
              refine Submodule.smul_induction_on hb₁ ?_ ?_
              · intro t ht q _
                rw [smul_smul]
                exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr ht) Submodule.mem_top
              · intro u₁ v₁ hu₁ hv₁
                rw [smul_add]
                exact Submodule.add_mem _ hu₁ hv₁
            · intro x₁ x₂ hx₁ hx₂
              exact Submodule.add_mem _ hx₁ hx₂
          obtain ⟨a₂, ha₂, b₂, hb₂, hbb⟩ := Submodule.mem_sup.mp (hb_step b hb)
          rw [← hbb, ← add_assoc]
          exact Submodule.add_mem_sup ((LinearMap.range u).add_mem ha ha₂) hb₂
      intro v
      have hv := hpow n (x := v) Submodule.mem_top
      rw [hn, Submodule.bot_smul, sup_bot_eq] at hv
      exact hv
    have hu_inj : Function.Injective u := by
      have _ : Module.Projective T.S F₁.filT := F₁.isDirectSummand.projective_submodule
      obtain ⟨s, hs⟩ := Module.projective_lifting_property u LinearMap.id hu_surj
      have hker_le : ∀ w : F₂.filT, u w = 0 →
          w ∈ T.I • (⊤ : Submodule T.S F₂.filT) := by
        intro w hw
        have hwC : (w : 𝒟.eval T) ∈ C₁ := by
          rw [hdecomp (w : 𝒟.eval T)]
          have h0 : r₁ (w : 𝒟.eval T) = 0 := hw
          rw [h0, ZeroMemClass.coe_zero, zero_add]
          exact (rC (w : 𝒟.eval T)).2
        have hw0_base : 𝒟.baseEvalMap T (w : 𝒟.eval T) = 0 := by
          have hmemF : 𝒟.baseEvalMap T (w : 𝒟.eval T) ∈ F₀.fil := by
            rw [← F₂.baseChange_eq]
            exact Submodule.subset_span ⟨(w : 𝒟.eval T), w.2, rfl⟩
          have hmemC : 𝒟.baseEvalMap T (w : 𝒟.eval T) ∈ C₀ :=
            Submodule.subset_span ⟨(w : 𝒟.eval T), hwC, rfl⟩
          exact Submodule.disjoint_def.mp hdisj _ hmemF hmemC
        have hwI : (w : 𝒟.eval T) ∈ T.I • (⊤ : Submodule T.S (𝒟.eval T)) := by
          have hker : RingHom.ker T.q.toRingHom = T.I := T.ker_q
          rw [← hker]
          exact ker_le_ideal_smul_of_isBaseChangeAlong T.q_surjective
            (𝒟.isBaseChangeAlong_baseEvalMap T) hw0_base
        obtain ⟨r₂, hr₂⟩ := (isDirectSummand_iff_exists_retraction F₂.filT).mp F₂.isDirectSummand
        have hr₂w : r₂ (w : 𝒟.eval T) = w := LinearMap.congr_fun hr₂ w
        rw [← hr₂w]
        refine Submodule.smul_induction_on hwI ?_ ?_
        · intro a ha y _
          rw [map_smul]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · intro a b ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      have hker_pow : ∀ k : ℕ, LinearMap.ker u ≤ T.I ^ k • LinearMap.ker u := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        | succ k ih =>
          intro w hw
          have hw_k := ih hw
          refine Submodule.smul_induction_on hw_k ?_ ?_
          · intro a ha x hx
            have hxI := hker_le x hx
            have hx_decomp : x ∈ T.I • LinearMap.ker u := by
              have hproj : ∀ z : F₂.filT, z - s (u z) ∈ LinearMap.ker u := fun z ↦ by
                rw [LinearMap.mem_ker, map_sub]
                have hsu := LinearMap.congr_fun hs (u z)
                change u z - (u.comp s) (u z) = 0
                rw [hsu, LinearMap.id_apply, sub_self]
              have hdiff_s : x = x - s (u x) := by
                have hux : u x = 0 := hx
                rw [hux, map_zero, sub_zero]
              rw [hdiff_s]
              refine Submodule.smul_induction_on hxI ?_ ?_
              · intro t ht y _
                rw [map_smul, map_smul, ← smul_sub]
                exact Submodule.smul_mem_smul ht (hproj y)
              · intro u₁ v₁ hu₁ hv₁
                rw [map_add, map_add, add_sub_add_comm]
                exact Submodule.add_mem _ hu₁ hv₁
            rw [pow_succ]
            refine Submodule.smul_induction_on hx_decomp ?_ ?_
            · intro t ht k₀ hk₀
              rw [smul_smul]
              exact Submodule.smul_mem_smul (Ideal.mul_mem_mul ha ht) hk₀
            · intro u₁ v₁ hu₁ hv₁
              rw [smul_add]
              exact Submodule.add_mem _ hu₁ hv₁
          · intro u₁ v₁ hu₁ hv₁
            exact Submodule.add_mem _ hu₁ hv₁
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      have hbot := hker_pow n
      rw [hn, Submodule.bot_smul] at hbot
      exact hbot
    exact LinearEquiv.ofBijective u ⟨hu_inj, hu_surj⟩
  let toFun : AdmissibleFiltration 𝒟 T F₀ → (F₁.filT →ₗ[T.S] ↥(T.I • C₁)) := fun F₂ ↦
    let e := hmk F₂
    { toFun := fun v ↦
        ⟨(e.symm v : 𝒟.eval T) - (v : 𝒟.eval T), by
          have hC : (e.symm v : 𝒟.eval T) - (v : 𝒟.eval T) ∈ C₁ := by
            rw [hdecomp ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T))]
            have h0 : r₁ ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T)) = 0 := by
              rw [map_sub, hr₁_left v]
              change e (e.symm v) - v = 0
              rw [e.apply_symm_apply, sub_self]
            rw [h0, ZeroMemClass.coe_zero, zero_add]
            exact (rC _).2
          have hbase : 𝒟.baseEvalMap T ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T)) = 0 := by
            rw [map_sub]
            have hm1 : 𝒟.baseEvalMap T (e.symm v : 𝒟.eval T) ∈ F₀.fil := by
              rw [← F₂.baseChange_eq]
              exact Submodule.subset_span ⟨(e.symm v : 𝒟.eval T), (e.symm v).2, rfl⟩
            have hm2 : 𝒟.baseEvalMap T (v : 𝒟.eval T) ∈ F₀.fil := by
              rw [← F₁.baseChange_eq]
              exact Submodule.subset_span ⟨(v : 𝒟.eval T), v.2, rfl⟩
            have hmC : 𝒟.baseEvalMap T ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T)) ∈ C₀ :=
              Submodule.subset_span ⟨_, hC, rfl⟩
            rw [map_sub] at hmC
            exact Submodule.disjoint_def.mp hdisj _ (F₀.fil.sub_mem hm1 hm2) hmC
          have hI : (e.symm v : 𝒟.eval T) - (v : 𝒟.eval T) ∈
              T.I • (⊤ : Submodule T.S (𝒟.eval T)) := by
            have hker : RingHom.ker T.q.toRingHom = T.I := T.ker_q
            rw [← hker]
            exact ker_le_ideal_smul_of_isBaseChangeAlong T.q_surjective
              (𝒟.isBaseChangeAlong_baseEvalMap T) hbase
          have hrC_eq : (rC ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T)) : 𝒟.eval T) =
              (e.symm v : 𝒟.eval T) - (v : 𝒟.eval T) :=
            congrArg Subtype.val (hrC_right ⟨_, hC⟩)
          rw [← hrC_eq]
          refine Submodule.smul_induction_on hI ?_ ?_
          · intro a ha y _
            rw [map_smul, Submodule.coe_smul]
            exact Submodule.smul_mem_smul ha (rC y).2
          · intro a b ha hb
            rw [map_add, Submodule.coe_add]
            exact Submodule.add_mem _ ha hb⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun r v ↦ Subtype.ext (by simp [smul_sub]) }
  let invFun : (F₁.filT →ₗ[T.S] ↥(T.I • C₁)) → AdmissibleFiltration 𝒟 T F₀ := fun δ ↦
    let δC : F₁.filT →ₗ[T.S] C₁ := (Submodule.inclusion hsmul_le).comp δ
    let filG := graphSubmodule F₁.filT C₁ δC
    { filT := filG
      isDirectSummand := ⟨C₁, isCompl_graphSubmodule hFC δC⟩
      baseChange_eq := by
        have hsmul_top : ∀ w ∈ T.I • C₁, w ∈ T.I • (⊤ : Submodule T.S (𝒟.eval T)) := fun w hw ↦
          Submodule.smul_induction_on hw
            (fun a ha y _ ↦ Submodule.smul_mem_smul ha Submodule.mem_top)
            (fun u v hu hv ↦ Submodule.add_mem _ hu hv)
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨x, ⟨v, rfl⟩, rfl⟩
          change 𝒟.baseEvalMap T ((v : 𝒟.eval T) + ((δ v : ↥(T.I • C₁)) : 𝒟.eval T)) ∈ F₀.fil
          have h0 : 𝒟.baseEvalMap T ((δ v : ↥(T.I • C₁)) : 𝒟.eval T) = 0 :=
            baseEvalMap_eq_zero_of_mem_smul (hsmul_top _ (δ v).2)
          rw [map_add, h0, add_zero, ← F₁.baseChange_eq]
          exact Submodule.subset_span ⟨(v : 𝒟.eval T), v.2, rfl⟩
        · rw [← F₁.baseChange_eq, Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          have h0 : 𝒟.baseEvalMap T ((δ ⟨x, hx⟩ : ↥(T.I • C₁)) : 𝒟.eval T) = 0 :=
            baseEvalMap_eq_zero_of_mem_smul (hsmul_top _ (δ ⟨x, hx⟩).2)
          have hmem : 𝒟.baseEvalMap T x =
              𝒟.baseEvalMap T ((⟨x, hx⟩ : F₁.filT) + ((δ ⟨x, hx⟩ : ↥(T.I • C₁)) : 𝒟.eval T)) := by
            rw [map_add, h0, add_zero]
          rw [hmem]
          exact Submodule.subset_span ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩ }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun F₂ ↦ ?_
      right_inv := fun δ ↦ ?_ }
  · ext x
    simp only [invFun, mem_graphSubmodule_iff]
    let e := hmk F₂
    constructor
    · rintro ⟨v, rfl⟩
      change (v : 𝒟.eval T) + ((e.symm v : 𝒟.eval T) - (v : 𝒟.eval T)) ∈ F₂.filT
      rw [add_sub_cancel]
      exact (e.symm v).2
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      change (e ⟨x, hx⟩ : 𝒟.eval T) + ((e.symm (e ⟨x, hx⟩) : 𝒟.eval T) -
        (e ⟨x, hx⟩ : 𝒟.eval T)) = x
      rw [e.symm_apply_apply]
      abel
  · ext v
    let F₂ := invFun δ
    let e := hmk F₂
    have he_inv : (e.symm v : 𝒟.eval T) = (v : 𝒟.eval T) + ((δ v : ↥(T.I • C₁)) : 𝒟.eval T) := by
      have hv_mem : (v : 𝒟.eval T) + ((δ v : ↥(T.I • C₁)) : 𝒟.eval T) ∈ F₂.filT := ⟨v, rfl⟩
      have he_apply : e ⟨(v : 𝒟.eval T) + ((δ v : ↥(T.I • C₁)) : 𝒟.eval T), hv_mem⟩ = v := by
        change r₁ ((v : 𝒟.eval T) + ((δ v : ↥(T.I • C₁)) : 𝒟.eval T)) = v
        rw [map_add, hr₁_left v, hr₁_right ⟨_, hsmul_le (δ v).2⟩, add_zero]
      have hsym := congrArg e.symm he_apply
      rw [e.symm_apply_apply] at hsym
      exact congrArg Subtype.val hsym.symm
    change (e.symm v : 𝒟.eval T) - (v : 𝒟.eval T) = ((δ v : ↥(T.I • C₁)) : 𝒟.eval T)
    rw [he_inv]
    abel

theorem admissibleFiltrationEquiv_symm_filT {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) {n : ℕ} (hn1 : 1 ≤ n) (hn : T.I ^ n = ⊥)
    {F₀ : CrystalHodgeFiltration 𝒟 T} (F₁ : AdmissibleFiltration 𝒟 T F₀)
    {C₁ : Submodule T.S (𝒟.eval T)} (hFC : IsCompl F₁.filT C₁)
    (δ : F₁.filT →ₗ[T.S] ↥(T.I • C₁)) :
    ((admissibleFiltrationEquiv T hn1 hn F₁ hFC).symm δ).filT =
      graphSubmodule F₁.filT C₁
        ((Submodule.inclusion (Submodule.smul_le.mpr fun a _ _ hc ↦ C₁.smul_mem a hc)).comp δ) := by
  dsimp [admissibleFiltrationEquiv]

/-- Uniqueness of admissible lifts when `T.I = ⊥` (trivial thickening). -/
theorem unique_admissibleFiltration_of_ideal_eq_bot {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) (hI : T.I = ⊥)
    (F₀ : CrystalHodgeFiltration 𝒟 T) :
    Nonempty (Unique (AdmissibleFiltration 𝒟 T F₀)) := by
  have h1 : Nonempty (AdmissibleFiltration 𝒟 T F₀) :=
    exists_admissibleFiltration T (le_refl 1) (by simp [hI]) F₀
  obtain ⟨F₁⟩ := h1
  obtain ⟨C₁, hFC⟩ := F₁.isDirectSummand
  have e := admissibleFiltrationEquiv T (le_refl 1) (by simp [hI]) F₁ hFC
  have hsub : Subsingleton ↥(T.I • C₁) := by
    rw [hI, Submodule.bot_smul]
    exact inferInstance
  have hsubF : Subsingleton (F₁.filT →ₗ[T.S] ↥(T.I • C₁)) := inferInstance
  exact ⟨⟨⟨F₁⟩, fun F₂ ↦ e.injective (Subsingleton.elim _ _)⟩⟩

/-- Explicit non-vacuity witness for Grothendieck–Messing deformations of `ordinaryCrystal`
over `dualNumberFixedBasePDThickening (ZMod p)`: admissible lifts of the ordinary Hodge
filtration are in bijection with `(ZMod p)[ε]`-linear maps
`(Fin c → DualNumber (ZMod p)) →ₗ[DualNumber (ZMod p)] ↥(kerIdeal • (⊤ × ⊥))`,
while `zmodVecExt (ZMod p) p` fails to split. -/
theorem ordinary_grothendieck_messing_witness (p : ℕ) [Fact p.Prime] (d c : ℕ) :
    Nonempty (AdmissibleFiltration
      (PDCrystal.ordinaryCrystal (dividedPowersBot (ZMod p)) (ZMod p) d c)
      (dualNumberFixedBasePDThickening (ZMod p))
      (ordinaryHodgeFiltration (dividedPowersBot (ZMod p)) (ZMod p) d c
        (dualNumberFixedBasePDThickening (ZMod p))) ≃
      ((Fin c → DualNumber (ZMod p)) →ₗ[DualNumber (ZMod p)]
        ↥((TrivSqZeroExt.kerIdeal (ZMod p) (ZMod p)) •
          ((⊤ : Submodule (DualNumber (ZMod p)) (Fin d → DualNumber (ZMod p))).prod
            (⊥ : Submodule (DualNumber (ZMod p)) (Fin c → DualNumber (ZMod p))))))) ∧
    ¬ (zmodVecExt (ZMod p) p).Splits := by
  let T : FixedBasePDThickening (dividedPowersBot (ZMod p)) (ZMod p) :=
    dualNumberFixedBasePDThickening (ZMod p)
  let 𝒟 := PDCrystal.ordinaryCrystal (dividedPowersBot (ZMod p)) (ZMod p) d c
  let eEval := PDCrystal.ordinaryCrystalEvalEquiv (dividedPowersBot (ZMod p)) (ZMod p) d c T
  let F₀ := ordinaryHodgeFiltration (dividedPowersBot (ZMod p)) (ZMod p) d c T
  let F₁T : Submodule T.S (𝒟.eval T) :=
    ((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S))).comap
      eEval.toLinearMap
  let C₁T : Submodule T.S (𝒟.eval T) :=
    ((⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))).comap
      eEval.toLinearMap
  have hcompl : IsCompl F₁T C₁T := by
    have hbase : IsCompl
        ((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S)))
        ((⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))) := by
      rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · ext ⟨x, y⟩; simp
      · rw [eq_top_iff]; rintro ⟨x, y⟩ _
        rw [show (x, y) = (0, y) + (x, 0) from by simp]
        exact Submodule.add_mem_sup ⟨rfl, trivial⟩ ⟨trivial, rfl⟩
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]; intro x ⟨hxF, hxC⟩
      apply eEval.injective
      rw [map_zero]
      exact Submodule.disjoint_def.mp hbase.1 (eEval x) hxF hxC
    · rw [eq_top_iff]; intro x _
      have hsup :
          ((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S))) ⊔
          ((⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))) = ⊤ :=
        codisjoint_iff.mp hbase.2
      have hx : eEval x ∈
          ((⊥ : Submodule T.S (Fin d → T.S)).prod (⊤ : Submodule T.S (Fin c → T.S))) ⊔
          ((⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))) :=
        hsup ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr
        ⟨eEval.symm a, by simpa [F₁T] using ha, eEval.symm b, by simpa [C₁T] using hb, ?_⟩
      apply eEval.injective
      simp [hab]
  have hbase_eq :
      Submodule.span (ZMod p) ((𝒟.baseEvalMap T) '' (F₁T : Set (𝒟.eval T))) = F₀.fil := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [F₀, 𝒟]
      rw [SetLike.mem_coe, mem_ordinaryHodgeFiltration_iff, ordinaryBaseEvalEquiv_baseEvalMap]
      have hx1 : (eEval x).1 = 0 := hx.1
      rw [hx1]
      ext i
      simp
    · intro z hz
      let y := ordinaryBaseEvalEquiv (dividedPowersBot (ZMod p)) (ZMod p) d c T z
      have hy1 : y.1 = 0 := (mem_ordinaryHodgeFiltration_iff _ _ d c T z).mp hz
      have hz_eq : z = (ordinaryBaseEvalEquiv _ _ d c T).symm (0, y.2) := by
        apply (ordinaryBaseEvalEquiv _ _ d c T).injective
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext hy1 rfl
      let wT : (Fin d → T.S) × (Fin c → T.S) :=
        (0, fun j ↦ Function.surjInv T.q_surjective (y.2 j))
      let w : 𝒟.eval T := eEval.symm wT
      have hw : w ∈ F₁T := by
        change (eEval w).1 = 0 ∧ (eEval w).2 ∈ ⊤
        simp [w, wT]
      have hbw : 𝒟.baseEvalMap T w = z := by
        rw [hz_eq]
        apply (ordinaryBaseEvalEquiv _ _ d c T).injective
        rw [LinearEquiv.apply_symm_apply, ordinaryBaseEvalEquiv_baseEvalMap]
        change (fun i ↦ T.q ((eEval w).1 i), fun j ↦ T.q ((eEval w).2 j)) = (0, y.2)
        simp only [w, LinearEquiv.apply_symm_apply, wT, Pi.zero_apply, map_zero]
        exact Prod.ext (by ext i; simp) (by ext j; simp [Function.surjInv_eq T.q_surjective])
      rw [← hbw]
      exact Submodule.subset_span ⟨w, hw, rfl⟩
  let F₁ : AdmissibleFiltration 𝒟 T F₀ := ⟨F₁T, ⟨C₁T, hcompl⟩, hbase_eq⟩
  have h1 : T.I ^ 2 = ⊥ := isFirstOrder_dualNumberFixedBasePDThickening (ZMod p)
  let eqv₁ := admissibleFiltrationEquiv T (n := 2) (by decide) h1 F₁ hcompl
  let eF : F₁.filT ≃ₗ[T.S] (Fin c → T.S) :=
    { toFun := fun v ↦ (eEval v.1).2
      invFun := fun y ↦ ⟨eEval.symm (0, y), by simp [F₁, F₁T]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        apply eEval.injective
        simp only [LinearEquiv.apply_symm_apply]
        exact Prod.ext v.2.1.symm rfl
      right_inv := fun y ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let V_T : Submodule T.S ((Fin d → T.S) × (Fin c → T.S)) :=
    (⊤ : Submodule T.S (Fin d → T.S)).prod (⊥ : Submodule T.S (Fin c → T.S))
  let eIC : ↥(T.I • C₁T) ≃ₗ[T.S] ↥(T.I • V_T) :=
    { toFun := fun x ↦ ⟨eEval x.1, by
        refine Submodule.smul_induction_on x.2 ?_ ?_
        · intro a ha y hy
          rw [map_smul]
          exact Submodule.smul_mem_smul ha (by simpa [C₁T, V_T] using hy)
        · intro u v hu hv
          rw [map_add]
          exact Submodule.add_mem _ hu hv⟩
      invFun := fun x ↦ ⟨eEval.symm x.1, by
        refine Submodule.smul_induction_on x.2 ?_ ?_
        · intro a ha y hy
          rw [map_smul]
          exact Submodule.smul_mem_smul ha (by simpa [C₁T, V_T] using hy)
        · intro u v hu hv
          rw [map_add]
          exact Submodule.add_mem _ hu hv⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let V_dn : Submodule (DualNumber (ZMod p))
      ((Fin d → DualNumber (ZMod p)) × (Fin c → DualNumber (ZMod p))) :=
    (⊤ : Submodule (DualNumber (ZMod p)) (Fin d → DualNumber (ZMod p))).prod
      (⊥ : Submodule (DualNumber (ZMod p)) (Fin c → DualNumber (ZMod p)))
  let eqv₂ : (F₁.filT →ₗ[T.S] ↥(T.I • C₁T)) ≃ ((Fin c → T.S) →ₗ[T.S] ↥(T.I • V_T)) :=
    { toFun := fun φ ↦ eIC.toLinearMap.comp (φ.comp eF.symm.toLinearMap)
      invFun := fun ψ ↦ eIC.symm.toLinearMap.comp (ψ.comp eF.toLinearMap)
      left_inv := fun φ ↦ LinearMap.ext fun x ↦ by simp
      right_inv := fun ψ ↦ LinearMap.ext fun y ↦ by simp }
  let eqv₃ : ((Fin c → T.S) →ₗ[T.S] ↥(T.I • V_T)) ≃
      ((Fin c → DualNumber (ZMod p)) →ₗ[DualNumber (ZMod p)]
        ↥((TrivSqZeroExt.kerIdeal (ZMod p) (ZMod p)) • V_dn)) := by
    rw [dualNumberFixedBasePDThickening_I]
    exact Equiv.refl _
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hnot : ¬ (zmodVecExt (ZMod p) p).Splits :=
    not_splits_zmodVecExt (ZMod p) p hp1 (ZMod.natCast_self p)
  exact ⟨⟨eqv₁.trans (eqv₂.trans eqv₃)⟩, hnot⟩

end FilteredCrystals

end MessingCrystal
