module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.LineFibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.SolvableSubgroup
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.Derived.Series
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Normal Closed Subgroups Containing a Borel Subgroup

Proves under standard Lean axioms that over an algebraically closed field, any normal closed
subgroup of a smooth
connected finite-type affine algebraic group that contains a Borel subgroup coincides with the
entire ambient group:

1. **Closed projective-orbit coinvariants (`TauCeti.HopfIdeal`)**: combines fpqc descent for global
   sections on a closed projective orbit with rigidity of global functions on reduced connected
   proper varieties over an algebraically closed field to show that the line-stabilizer coinvariants
   are trivial (`⊥`), and lifts coinvariance from the reduced closure `vanishingIdeal (D(k))` to `D`
   via a Frobenius power in positive characteristic.
2. **Main theorem (`eq_bot_of_isNormal_of_le_isBorelOverAlgClosed`)**: proves by strong induction
   on the Lie-algebra dimension that every normal Hopf ideal `N ≤ B` of a smooth geometrically
   connected finite-type affine group `H` over an algebraically closed field equals `⊥`.
3. **Active `[Nontrivial]` witness and disconnected counterexample**: instantiates the theorem on
   `GL₂` over `AlgebraicClosure ℚ` with the upper-triangular Borel `B ≠ ⊥`, and shows that the
   connectedness hypothesis is sharp via `N = B = augmentation` on `ConstantGroup (ZMod 2)`.

## Main declarations

- `TauCeti.HopfIdeal.eq_bot_of_isNormal_of_le_isBorelOverAlgClosed`
- `TauCeti.HopfIdeal.exists_gl2_forall_isNormal_le_isBorel_eq_bot`
- `TauCeti.HopfIdeal.exists_disconnected_isNormal_le_isBorel_ne_bot`
-/

@[expose] public section

universe u

namespace TauCeti.HopfIdeal

open CategoryTheory WithConv _root_.AlgebraicGeometry Opposite
open scoped TensorProduct

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-! ### 1. Closed Projective-Orbit Coinvariants and Descent Helpers -/

section NormalLeBorel

variable {k : Type u} [Field k] [IsAlgClosed k]

private lemma isSheaf_Γ_forget :
    Presieve.IsSheaf Scheme.fpqcTopology.{u} (Scheme.Γ ⋙ forget CommRingCat) := by
  let R₀ : CommRingCat.{u} := CommRingCat.of (Polynomial (ULift.{u} ℤ))
  have e : Scheme.Γ ⋙ coyoneda.obj (op R₀) ≅ Scheme.Γ ⋙ forget CommRingCat :=
    NatIso.ofComponents
      (fun Z ↦ Equiv.toIso
        { toFun := fun φ ↦ φ.hom Polynomial.X
          invFun := fun s ↦ CommRingCat.ofHom (R := R₀) (S := Scheme.Γ.obj Z)
            (Polynomial.eval₂RingHom ((Int.castRingHom (Scheme.Γ.obj Z)).comp
              ULift.ringEquiv.toRingHom) s)
          left_inv := fun φ ↦ by
            apply CommRingCat.hom_ext
            apply Polynomial.ringHom_ext
            · intro n
              change Polynomial.eval₂RingHom ((Int.castRingHom (Scheme.Γ.obj Z)).comp
                  ULift.ringEquiv.toRingHom) (φ.hom Polynomial.X) (Polynomial.C n) =
                φ.hom (Polynomial.C n)
              rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
              have hn : Polynomial.C n = (n.down : Polynomial (ULift.{u} ℤ)) := by
                rw [← map_intCast (Polynomial.C (R := ULift.{u} ℤ))]
                congr 1
              rw [hn, map_intCast]
              rfl
            · change Polynomial.eval₂RingHom ((Int.castRingHom (Scheme.Γ.obj Z)).comp
                  ULift.ringEquiv.toRingHom) (φ.hom Polynomial.X) Polynomial.X =
                φ.hom Polynomial.X
              rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          right_inv := fun s ↦ by
            change (Polynomial.eval₂RingHom ((Int.castRingHom (Scheme.Γ.obj Z)).comp
                ULift.ringEquiv.toRingHom) s) Polynomial.X = s
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] })
      (fun _ ↦ rfl)
  exact Presieve.isSheaf_iso Scheme.fpqcTopology e (Scheme.fpqcTopology.isSheaf_Γ R₀)

private lemma isSeparatedFor_Γ_affineCover (Z : Scheme.{u}) :
    Presieve.IsSeparatedFor (Scheme.Γ ⋙ forget CommRingCat)
      (Presieve.ofArrows Z.affineCover.X Z.affineCover.f) := by
  have hmem : Sieve.ofArrows Z.affineCover.X Z.affineCover.f ∈ Scheme.fpqcTopology Z :=
    Scheme.zariskiTopology_le_fpqcTopology Z Z.affineCover.mem_grothendieckTopology
  rw [Sieve.ofArrows] at hmem
  exact ((Presieve.isSheafFor_iff_generate _).mpr (isSheaf_Γ_forget _ hmem)).isSeparatedFor

private theorem coinvariants_stabilizerHopfIdeal_eq_bot_of_isClosed
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hsm : Algebra.Smooth k H)
    (hc : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    ((k ∙ m).stabilizerHopfIdeal H).coinvariants = ⊥ := by
  let D := (k ∙ m).stabilizerHopfIdeal H
  let _ : _root_.IsReduced H := isReduced_of_smooth k H
  let O := Comodule.projectiveOrbitScheme (H := H) m hm
  let f : Spec (.of H) ⟶ O := Comodule.toProjectiveOrbit (H := H) m hm
  let _ : IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm) :=
    Comodule.isProper_projectiveOrbitToSpec_of_isClosed M m hm hclosed
  let _ : IsSeparated (Comodule.projectiveOrbitToSpec (H := H) m hm) := inferInstance
  let _ : QuasiSeparatedSpace O :=
    quasiSeparatedSpace_of_quasiSeparated (Comodule.projectiveOrbitToSpec (H := H) m hm)
  let _ : CompactSpace (Spec (.of H)) := inferInstance
  have _ : QuasiCompact f := inferInstance
  have _ : Flat f := Comodule.instFlatToProjectiveOrbit m hm
  have _ : Surjective f := Comodule.instSurjectiveToProjectiveOrbit m hm
  have hf_sheaf : Presieve.IsSheafFor (Scheme.Γ ⋙ forget CommRingCat) (Presieve.singleton f) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact isSheaf_Γ_forget _
      (Precoverage.generate_mem_toGrothendieck
        (Scheme.Hom.singleton_mem_propQCPrecoverage (P := @Flat) inferInstance))
  refine eq_bot_iff.mpr fun y hy ↦ ?_
  let y₀ : Γ(Spec (.of H), ⊤) := (Scheme.ΓSpecIso (.of H)).inv y
  let s : Presieve.FamilyOfElements (Scheme.Γ ⋙ forget CommRingCat) (Presieve.singleton f) :=
    fun _ _ hg ↦ hg.casesOn y₀
  have hs_compat : s.Compatible := by
    intro Y₁ Y₂ Z u₁ u₂ g₁ g₂ hg₁ hg₂ hu
    cases hg₁
    cases hg₂
    change u₁.appTop y₀ = u₂.appTop y₀
    apply (isSeparatedFor_Γ_affineCover Z).ext
    rintro W _ ⟨i⟩
    let v := Z.affineCover.f i
    change v.appTop (u₁.appTop y₀) = v.appTop (u₂.appTop y₀)
    have hpull₁ : v.appTop (u₁.appTop y₀) = (v ≫ u₁).appTop y₀ := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    have hpull₂ : v.appTop (u₂.appTop y₀) = (v ≫ u₂).appTop y₀ := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [hpull₁, hpull₂]
    let eW : Spec (.of Γ(Z.affineCover.X i, ⊤)) ≅ Z.affineCover.X i :=
      (Z.affineCover.X i).isoSpec.symm
    let R := CommRingCat.of Γ(Z.affineCover.X i, ⊤)
    let φ₁ : CommRingCat.of H ⟶ R := (Scheme.Spec.preimage (eW.hom ≫ v ≫ u₁)).unop
    let φ₂ : CommRingCat.of H ⟶ R := (Scheme.Spec.preimage (eW.hom ≫ v ≫ u₂)).unop
    have hφ₁ : Spec.map φ₁ = eW.hom ≫ v ≫ u₁ := Scheme.Spec.map_preimage _
    have hφ₂ : Spec.map φ₂ = eW.hom ≫ v ≫ u₂ := Scheme.Spec.map_preimage _
    have hcomp_base :
        CommRingCat.ofHom (algebraMap k H) ≫ φ₁ = CommRingCat.ofHom (algebraMap k H) ≫ φ₂ := by
      apply Quiver.Hom.op_inj
      apply Scheme.Spec.map_injective
      change Spec.map (CommRingCat.ofHom (algebraMap k H) ≫ φ₁) =
        Spec.map (CommRingCat.ofHom (algebraMap k H) ≫ φ₂)
      rw [Spec.map_comp, Spec.map_comp, hφ₁, hφ₂,
        ← Comodule.toProjectiveOrbit_projectiveOrbitToSpec (H := H) m hm]
      change (eW.hom ≫ v ≫ u₁) ≫ f ≫ Comodule.projectiveOrbitToSpec (H := H) m hm =
        (eW.hom ≫ v ≫ u₂) ≫ f ≫ Comodule.projectiveOrbitToSpec (H := H) m hm
      simp only [Category.assoc, reassoc_of% hu]
    let _ : Algebra k R := (CommRingCat.ofHom (algebraMap k H) ≫ φ₁).hom.toAlgebra
    let ψ₁ : H →ₐ[k] R := { φ₁.hom with commutes' := fun _ ↦ rfl }
    let ψ₂ : H →ₐ[k] R :=
      { φ₂.hom with commutes' := fun r ↦ (ConcreteCategory.congr_hom hcomp_base r).symm }
    have horb : Spec.map (CommRingCat.ofHom ψ₁.toRingHom) ≫ Comodule.projectiveOrbitMap m hm =
        Spec.map (CommRingCat.ofHom ψ₂.toRingHom) ≫ Comodule.projectiveOrbitMap m hm := by
      rw [← Comodule.toProjectiveOrbit_projectiveOrbitι (H := H) m hm]
      change Spec.map φ₁ ≫ f ≫ Comodule.projectiveOrbitι m hm =
        Spec.map φ₂ ≫ f ≫ Comodule.projectiveOrbitι m hm
      rw [hφ₁, hφ₂]
      simp only [Category.assoc, reassoc_of% hu]
    have hmat := (Comodule.projectiveOrbitMap_SpecMap_eq_iff_exists_units_matrixCoefficient
      m hm ψ₁ ψ₂).mp horb
    have hcoset :
        (QuotientGroup.mk (toConv ψ₁) :
          HopfAlgebra.points (R := k) (H := H.obj) (CommAlgCat.of k R) ⧸
            CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k R)) =
          QuotientGroup.mk (toConv ψ₂) := by
      refine (coset_eq_iff_exists_units_matrixCoefficient D m hm (CommAlgCat.of k R)
        (fun a ↦ ?_) (toConv ψ₁) (toConv ψ₂)).mpr hmat
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, ← Submodule.stabilizerHopfIdeal_le_ker_iff]
      exact ⟨fun ha x hx ↦ ha x hx, fun ha x hx ↦ ha hx⟩
    have hinv_mem : (toConv ψ₁)⁻¹ * toConv ψ₂ ∈
        CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k R) := by
      simpa [QuotientGroup.eq] using hcoset
    have heval : ψ₁ y = ψ₂ y := by
      simpa using (ofConv_mul_apply_of_mem_coinvariants hy (toConv ψ₁) hinv_mem).symm
    have heW_app : eW.hom.appTop ((v ≫ u₁).appTop y₀) = eW.hom.appTop ((v ≫ u₂).appTop y₀) := by
      have h1 : eW.hom.appTop ((v ≫ u₁).appTop y₀) = (Spec.map φ₁).appTop y₀ := by
        rw [hφ₁, Scheme.Hom.comp_appTop]
        rfl
      have h2 : eW.hom.appTop ((v ≫ u₂).appTop y₀) = (Spec.map φ₂).appTop y₀ := by
        rw [hφ₂, Scheme.Hom.comp_appTop]
        rfl
      rw [h1, h2]
      have hn₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ₁) y
      have hn₂ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ₂) y
      change ((Scheme.ΓSpecIso (.of H)).inv ≫ (Spec.map φ₁).appTop) y =
        ((Scheme.ΓSpecIso (.of H)).inv ≫ (Spec.map φ₂).appTop) y
      rw [← hn₁, ← hn₂]
      exact congrArg (Scheme.ΓSpecIso R).inv heval
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Γ.map eW.hom.op)).1 heW_app
  obtain ⟨sO, hsO, _⟩ := hf_sheaf s hs_compat
  have hf_app : f.appTop sO = y₀ := hsO f Presieve.singleton.mk
  let _ : O.Over (Spec (.of k)) := ⟨Comodule.projectiveOrbitToSpec (H := H) m hm⟩
  have _ : UniversallyClosed (O ↘ Spec (.of k)) :=
    inferInstanceAs (UniversallyClosed (Comodule.projectiveOrbitToSpec (H := H) m hm))
  let _ : _root_.AlgebraicGeometry.IsReduced O := Comodule.instIsReducedProjectiveOrbitScheme m hm
  let _ : ConnectedSpace (PrimeSpectrum H) := hc.connectedSpace
  let _ : ConnectedSpace (Spec (.of H)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum H))
  let _ : ConnectedSpace O :=
    Function.Surjective.connectedSpace f.surjective f.base.hom.continuous
  obtain ⟨c, hcO⟩ :=
    (O.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k).2 sO
  have hy₀ : y₀ = (Spec.map (CommRingCat.ofHom (algebraMap k H))).appTop c := by
    rw [← hf_app, ← hcO, ← Comodule.toProjectiveOrbit_projectiveOrbitToSpec (H := H) m hm,
      Scheme.Hom.comp_appTop]
    rfl
  have hy_eq : y = algebraMap k H ((Scheme.ΓSpecIso (.of k)).hom c) := by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k H))) c
    have hy' : (Scheme.ΓSpecIso (.of H)).hom y₀ = y := by simp [y₀]
    rw [← hy', hy₀]
    exact hnat
  rw [hy_eq]
  exact Algebra.mem_bot.mpr ⟨_, rfl⟩

omit [IsAlgClosed k] in
private lemma toConv_comp_mkₐ_mem_quotientPointsSubgroup
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (D : HopfIdeal k H) (φ : H ⧸ D.toIdeal →ₐ[k] k) :
    toConv (φ.comp (Ideal.Quotient.mkₐ k D.toIdeal)) ∈
      CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro a ha
  change φ (Ideal.Quotient.mkₐ k D.toIdeal a) = 0
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr ha), map_zero]

private theorem exists_pow_mem_coinvariants_of_mem_vanishingIdeal
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (D : HopfIdeal k H) {c : H}
    (hc : c ∈ (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup H.obj D
      (CommAlgCat.of k k))).coinvariants) :
    ∃ n : ℕ, 0 < n ∧ c ^ n ∈ D.coinvariants := by
  let S := CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)
  let D_red := vanishingIdeal S
  have hDD : D ≤ D_red := (le_vanishingIdeal_iff S D).mpr le_rfl
  by_cases hcz : CharZero k
  · let _ : _root_.IsReduced (H ⧸ D.toIdeal) :=
      HopfAlgebra.isReduced_of_charZero k (H ⧸ D.toIdeal)
    have hle : D_red ≤ D := by
      intro x hx
      rw [← mem_toIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
      apply eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro φ
      simpa using ((mem_vanishingIdeal S x).mp hx)
        ⟨toConv (φ.comp (Ideal.Quotient.mkₐ k D.toIdeal)),
          toConv_comp_mkₐ_mem_quotientPointsSubgroup D φ⟩
    exact ⟨1, one_pos, by simpa using coinvariants_mono hle hc⟩
  · obtain ⟨p, hp⟩ := CharP.exists k
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right fun hp0 ↦ by
      subst hp0
      exact hcz (CharP.charP_to_charZero k)
    let _ : Fact p.Prime := ⟨hp_prime⟩
    let _ : IsNoetherianRing (H ⧸ D.toIdeal) := Algebra.FiniteType.isNoetherianRing k _
    obtain ⟨m, hm_nil⟩ := IsNoetherianRing.isNilpotent_nilradical (H ⧸ D.toIdeal)
    refine ⟨p ^ m, pow_pos hp_prime.pos m, ?_⟩
    let Q := H ⧸ D.toIdeal
    let A := H ⊗[k] Q
    by_cases hsub : Subsingleton A
    · rw [mem_coinvariants_iff]
      exact Subsingleton.elim _ _
    have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    have _ : CharP A p := charP_of_injective_ringHom (RingHom.injective (algebraMap k A)) p
    have _ : ExpChar A p := ExpChar.prime hp_prime
    let q : Q →ₐ[k] H ⧸ D_red.toIdeal := Ideal.Quotient.factorₐ k (toIdeal_le_toIdeal.mpr hDD)
    let z : A := Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k D.toIdeal)
      (Coalgebra.comul (R := k) c) - c ⊗ₜ[k] (1 : Q)
    have hq_nil : RingHom.ker q.toRingHom ≤ nilradical Q := by
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx : x ∈ D_red := by rw [← mem_toIdeal, ← Ideal.Quotient.eq_zero_iff_mem]; exact hy
      rw [mem_nilradical, ← forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := k)]
      intro φ
      exact (mem_vanishingIdeal S x).mp hx
        ⟨toConv (φ.comp (Ideal.Quotient.mkₐ k D.toIdeal)),
          toConv_comp_mkₐ_mem_quotientPointsSubgroup D φ⟩
    have hz_ker : z ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k H) q) := by
      rw [RingHom.mem_ker, map_sub, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
        ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
        Ideal.Quotient.factorₐ_comp_mk, mem_coinvariants_iff.mp hc, sub_self]
    rw [Algebra.TensorProduct.lTensor_ker_of_flat] at hz_ker
    have hz_nil : z ∈ Ideal.map (Algebra.TensorProduct.includeRight : Q →ₐ[k] A) (nilradical Q) :=
      Ideal.map_mono hq_nil hz_ker
    have hz_pow : z ^ p ^ m = 0 := by
      have hmem : z ^ p ^ m ∈ Ideal.map (Algebra.TensorProduct.includeRight : Q →ₐ[k] A)
          (nilradical Q ^ p ^ m) := by
        rw [Ideal.map_pow]
        exact Ideal.pow_mem_pow hz_nil (p ^ m)
      have hpow_le : nilradical Q ^ p ^ m ≤ nilradical Q ^ m :=
        Ideal.pow_le_pow_right (Nat.le_of_lt (Nat.lt_pow_self hp_prime.one_lt))
      have hbot : Ideal.map (Algebra.TensorProduct.includeRight : Q →ₐ[k] A)
          (nilradical Q ^ p ^ m) = ⊥ :=
        le_bot_iff.mp ((Ideal.map_mono hpow_le).trans (by rw [hm_nil]; simp))
      rwa [hbot, Ideal.mem_bot] at hmem
    have hsub_pow : z ^ p ^ m =
        (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k D.toIdeal)
          (Coalgebra.comul (R := k) c)) ^ p ^ m - (c ⊗ₜ[k] (1 : Q)) ^ p ^ m :=
      sub_pow_expChar_pow _ _ m
    rw [hz_pow, eq_comm, sub_eq_zero] at hsub_pow
    rw [mem_coinvariants_iff, Bialgebra.comul_pow, map_pow]
    simpa [Algebra.TensorProduct.tmul_pow] using hsub_pow

private theorem mem_coinvariants_vanishingIdeal_of_forall_rightTranslationAlgHom
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (D : HopfIdeal k H) {c : H}
    (hc : ∀ d ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k),
      HopfAlgebra.rightTranslationAlgHom d c = c) :
    c ∈ (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup H.obj D
      (CommAlgCat.of k k))).coinvariants := by
  let S := CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)
  let D_red := vanishingIdeal S
  let Q := H ⧸ D_red.toIdeal
  let _ : _root_.IsReduced Q := isReduced_quotient_vanishingIdeal S
  let _ : Algebra.FiniteType k Q := inferInstance
  rw [mem_coinvariants_iff]
  let u : H ⊗[k] Q :=
    Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k D_red.toIdeal)
      (Coalgebra.comul (R := k) c) - c ⊗ₜ[k] (1 : Q)
  rw [← sub_eq_zero]
  change u = 0
  apply (TensorProduct.comm k H Q).injective
  rw [map_zero]
  apply tensor_eq_zero_of_forall_rTensor_eq_zero (fun φ : Q →ₐ[k] k ↦ φ.toLinearMap)
    (fun q hq ↦ eq_of_forall_algHom_apply_eq (k := k) (K := k) fun φ ↦ by simpa using hq φ)
  intro φ
  let d : WithConv (H →ₐ[k] k) := toConv (φ.comp (Ideal.Quotient.mkₐ k D_red.toIdeal))
  have hd : d ∈ S := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro a ha
    have ha_red : a ∈ D_red := (le_vanishingIdeal_iff S D).mpr le_rfl ha
    change φ (Ideal.Quotient.mkₐ k D_red.toIdeal a) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr ha_red),
      map_zero]
  have heq := hc d hd
  rw [HopfAlgebra.rightTranslationAlgHom_apply] at heq
  apply (TensorProduct.lid k H).injective
  rw [map_zero]
  have hterm : ∀ w : H ⊗[k] H,
      (TensorProduct.lid k H) (φ.toLinearMap.rTensor H
        (TensorProduct.comm k H Q
          (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k D_red.toIdeal) w))) =
        TensorProduct.rid k H (TensorProduct.map LinearMap.id d.ofConv.toLinearMap w) := by
    intro w
    refine TensorProduct.inductionOn w (fun a b ↦ ?_) (fun x y hx hy ↦ by
      simp [map_add, hx, hy])
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul, d,
      AlgHom.comp_apply, Algebra.smul_def, mul_comm]
  have hstep : (TensorProduct.lid k H) (φ.toLinearMap.rTensor H (TensorProduct.comm k H Q u)) =
      TensorProduct.rid k H
        (TensorProduct.map LinearMap.id d.ofConv.toLinearMap (Coalgebra.comul (R := k) c)) - c := by
    dsimp only [u]
    rw [map_sub, map_sub, map_sub, hterm]
    simp [Algebra.smul_def]
  rw [hstep, heq, sub_self]

private theorem mem_bot_of_monic_eval_zero {H : Type u} [CommRing H] [Algebra k H] [IsDomain H]
    (P : Polynomial k) (hP : P.Monic) {x : H} (hx : (P.map (algebraMap k H)).eval x = 0) :
    x ∈ (⊥ : Subalgebra k H) := by
  obtain ⟨s, hs⟩ := (Polynomial.splits_iff_exists_multiset).mp (IsAlgClosed.splits P)
  have hP' : P = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simpa [hP.leadingCoeff] using hs
  have hmap : P.map (algebraMap k H) =
      (s.map fun a ↦ Polynomial.X - Polynomial.C (algebraMap k H a)).prod := by
    rw [hP', Polynomial.map_multiset_prod]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hx
  rcases Multiset.mem_map.mp hx with ⟨q, hq, hqx⟩
  rcases Multiset.mem_map.mp hq with ⟨a, _, rfl⟩
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hqx
  exact Algebra.mem_bot.mpr ⟨a, hqx.symm⟩

private theorem coinvariants_eq_bot_of_le_identityComponent_stabilizer
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsDomain H]
    (hsm : Algebra.Smooth k H)
    (hc : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)))
    {N : HopfIdeal k H}
    (hNP : N ≤ (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup H.obj
      ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k))).identityComponent) :
    N.coinvariants = ⊥ := by
  let D := (k ∙ m).stabilizerHopfIdeal H
  let S := CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)
  let D_red := vanishingIdeal S
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H D_red) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k _)
  let P := D_red.identityComponent
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  let QD := FiniteTypeCommHopfAlgCat.quotient H D_red
  let _ : _root_.IsReduced QD := isReduced_of_smooth k QD
  let fS : S → QD.obj →ₐ[k] k := fun d ↦
    Ideal.Quotient.liftₐ D_red.toIdeal d.1.ofConv fun a ha ↦
      ((mem_vanishingIdeal S a).mp (mem_toIdeal.mp ha)) d
  let toComp : S → FiniteTypeCommHopfAlgCat.componentGroupPoints QD := fun d ↦
    FiniteTypeCommHopfAlgCat.componentGroupPointsMk QD (toConv (fS d))
  let Tset : Set H := Set.range (fun d : S ↦ HopfAlgebra.rightTranslationAlgHom d.1 f)
  have hTfin : Tset.Finite := by
    classical
    let _ : Group QD.componentGroupPoints := QD.componentGroupPoints.str
    have _ : Finite QD.componentGroupPoints :=
      FiniteTypeCommHopfAlgCat.instFiniteComponentGroupPoints QD
    have hfP : f ∈ P.coinvariants := coinvariants_mono hNP hf
    let im := fun q : FiniteTypeCommHopfAlgCat.componentGroupPoints QD ↦
      if hq : ∃ d : S, toComp d = q then
        HopfAlgebra.rightTranslationAlgHom hq.choose.1 f else f
    refine (Set.finite_range im).subset ?_
    rintro _ ⟨d, rfl⟩
    refine ⟨toComp d, ?_⟩
    have hex : ∃ d' : S, toComp d' = toComp d := ⟨d, rfl⟩
    dsimp only [im]
    rw [dite_eq_left hex]
    let d₀ := hex.choose
    have hd₀ : toComp d₀ = toComp d := hex.choose_spec
    have hrel : (toConv (fS d₀))⁻¹ * toConv (fS d) ∈
        CommHopfAlgCat.quotientPointsSubgroup QD.obj
          (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := QD))
          (CommAlgCat.of k k) := by
      have hmk : FiniteTypeCommHopfAlgCat.componentGroupPointsMk QD
          ((toConv (fS d₀))⁻¹ * toConv (fS d)) = 1 := by
        rw [map_mul, map_inv]
        change (toComp d₀)⁻¹ * toComp d = 1
        rw [hd₀, inv_mul_cancel]
      exact (FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff QD _).mp hmk
    have hp_mem : d₀.1⁻¹ * d.1 ∈
        CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro a ha
      let q := (_root_.CommHopfAlgCat.mkQuotient H.obj D_red).hom
      have h0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hrel
        (q a) ((mem_identityComponent D_red a).mp ha)
      have hmap : ∀ s : S, BialgHom.mapDomain q (toConv (fS s)) = s.1 := fun s ↦ by
        apply WithConv.ofConv_injective
        apply AlgHom.ext
        intro x
        rw [BialgHom.mapDomain_apply]
        rfl
      have hconv : ((toConv (fS d₀))⁻¹ * toConv (fS d)).ofConv (q a) =
          (d₀.1⁻¹ * d.1).ofConv a := by
        have hm : q.mapDomain ((toConv (fS d₀))⁻¹ * toConv (fS d)) = d₀.1⁻¹ * d.1 := by
          rw [map_mul, map_inv, hmap d₀, hmap d]
        have hval := DFunLike.congr_fun (congrArg WithConv.ofConv hm) a
        rw [BialgHom.mapDomain_apply] at hval
        exact hval
      rwa [hconv] at h0
    have htrans_eq : HopfAlgebra.rightTranslationAlgHom (d₀.1⁻¹ * d.1) f = f := by
      apply eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro q
      let gq : HopfAlgebra.points (R := k) (H := H.obj) (CommAlgCat.of k k) := toConv q
      change gq.ofConv (HopfAlgebra.rightTranslationAlgHom (d₀.1⁻¹ * d.1) f) = gq.ofConv f
      rw [HopfAlgebra.ofConv_rightTranslationAlgHom]
      exact ofConv_mul_apply_of_mem_coinvariants (H := H.obj) (A := CommAlgCat.of k k) (I := P)
        hfP gq hp_mem
    have hmul_eq := DFunLike.congr_fun
      (HopfAlgebra.rightTranslationAlgHom_mul d₀.1 (d₀.1⁻¹ * d.1)) f
    rw [mul_inv_cancel_left] at hmul_eq
    rw [hmul_eq, AlgHom.comp_apply, htrans_eq]
  let Tf := hTfin.toFinset
  have hf_mem_Tf : f ∈ Tf := hTfin.mem_toFinset.mpr ⟨⟨1, S.one_mem⟩, by simp⟩
  let F : Polynomial H := ∏ u ∈ Tf, (Polynomial.X - Polynomial.C u)
  have hF_monic : F.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_X_sub_C _
  have hF_eval : F.eval f = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hf_mem_Tf (by simp)
  have hF_coeff : ∀ i : ℕ, F.coeff i ∈ (⊥ : Subalgebra k H) := by
    intro i
    have hfixed : ∀ d ∈ S, HopfAlgebra.rightTranslationAlgHom d (F.coeff i) = F.coeff i := by
      intro d hd
      have hFmap : F.map (HopfAlgebra.rightTranslationAlgHom d).toRingHom = F := by
        dsimp only [F]
        rw [Polynomial.map_prod]
        refine Finset.prod_bij (fun u _ ↦ HopfAlgebra.rightTranslationAlgHom d u)
          (fun u hu ↦ ?_) (fun u₁ _ u₂ _ hu ↦ ?_) (fun v hv ↦ ?_) (fun u _ ↦ ?_)
        · rcases hTfin.mem_toFinset.mp hu with ⟨⟨d', hd'⟩, rfl⟩
          rw [← AlgHom.comp_apply, ← HopfAlgebra.rightTranslationAlgHom_mul]
          exact hTfin.mem_toFinset.mpr ⟨⟨d * d', S.mul_mem hd hd'⟩, rfl⟩
        · exact (HopfAlgebra.rightTranslationAlgEquiv d).injective
            (by simpa only [← AlgEquiv.toAlgHom_apply,
              HopfAlgebra.rightTranslationAlgEquiv_toAlgHom] using hu)
        · rcases hTfin.mem_toFinset.mp hv with ⟨⟨d', hd'⟩, rfl⟩
          refine ⟨HopfAlgebra.rightTranslationAlgHom (d⁻¹ * d') f,
            hTfin.mem_toFinset.mpr ⟨⟨d⁻¹ * d', S.mul_mem (S.inv_mem hd) hd'⟩, rfl⟩, ?_⟩
          rw [← AlgHom.comp_apply, ← HopfAlgebra.rightTranslationAlgHom_mul, mul_inv_cancel_left]
        · simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simpa [Polynomial.coeff_map] using congrArg (fun P : Polynomial H ↦ P.coeff i) hFmap
    obtain ⟨m₀, hm₀_pos, hm₀_coinv⟩ := exists_pow_mem_coinvariants_of_mem_vanishingIdeal D
      (mem_coinvariants_vanishingIdeal_of_forall_rightTranslationAlgHom D hfixed)
    have hm₀_bot : (F.coeff i) ^ m₀ ∈ (⊥ : Subalgebra k H) := by
      rw [← coinvariants_stabilizerHopfIdeal_eq_bot_of_isClosed hsm hc m hm hclosed]
      exact hm₀_coinv
    obtain ⟨c₀, hc₀⟩ := Algebra.mem_bot.mp hm₀_bot
    refine mem_bot_of_monic_eval_zero (Polynomial.X ^ m₀ - Polynomial.C c₀)
      (Polynomial.monic_X_pow_sub_C c₀ hm₀_pos.ne') ?_
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hc₀]
  let a : ℕ → k := fun i ↦ (Algebra.mem_bot.mp (hF_coeff i)).choose
  have ha : ∀ i, algebraMap k H (a i) = F.coeff i := fun i ↦
    (Algebra.mem_bot.mp (hF_coeff i)).choose_spec
  let Fk : Polynomial k :=
    ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.C (a i) * Polynomial.X ^ i
  have hFk_map : Fk.map (algebraMap k H) = F := by
    ext i
    rw [Polynomial.coeff_map]
    change (algebraMap k H) (Polynomial.lcoeff k i Fk) = F.coeff i
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · exact ha i
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.le_of_not_lt (by omega))).symm
  have hFk_monic : Fk.Monic :=
    (Polynomial.monic_map_iff (f := algebraMap k H) (p := Fk)).mp (hFk_map ▸ hF_monic)
  exact mem_bot_of_monic_eval_zero Fk hFk_monic (by rwa [hFk_map])

/-! ### 2. Normal Closed Subgroups Containing a Borel Subgroup -/

/-- **Normal closed subgroups containing a Borel subgroup equal the whole group.**
Over an algebraically closed field, if `N` is a normal Hopf ideal of a smooth geometrically
connected finite-type affine group `H` and `N ≤ B` for some Borel Hopf ideal `B` (corresponding
to `B ⊆ N` as closed subgroups), then `N = ⊥`. -/
theorem eq_bot_of_isNormal_of_le_isBorelOverAlgClosed
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hsm : smoothCommHopfAlgProperty k H.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {N B : HopfIdeal k H} (hN : N.IsNormal) (hB : IsBorelOverAlgClosed k H B) (hNB : N ≤ B) :
    N = ⊥ := by
  suffices key : ∀ n : ℕ, ∀ {H : FiniteTypeCommHopfAlgCat.{u, u} k},
      smoothCommHopfAlgProperty k H.obj →
      geometricallyConnectedCommHopfAlgProperty k H.obj →
      Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) ≤ n →
      ∀ {N B : HopfIdeal k H},
        N.IsNormal → IsBorelOverAlgClosed k H B → N ≤ B → N = ⊥ from
    key _ hsm hc le_rfl hN hB hNB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hsm hc hdim N B hN hB hNB
    let _ : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp hsm
    let _ : _root_.IsReduced H := isReduced_of_smooth k H
    have hirr : IrreducibleSpace (PrimeSpectrum H) := hc.irreducibleSpace k H.obj
    have hprime : (⊥ : Ideal H).IsPrime := by
      simpa using (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr)
    let _ : IsDomain H := IsDomain.of_bot_isPrime H
    by_cases hsolv : Group.IsSolvable (WithConv (H →ₐ[k] k))
    · open _root_.TauCeti.geometricallySolvablePointsCommHopfAlgProperty _root_.CommHopfAlgCat in
      have hgeo : geometricallySolvablePointsCommHopfAlgProperty k H.obj :=
        (iff_exists_derivedSeriesDefiningIdeal_eq_augmentation H.obj).mpr
          ((isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation H.obj).mp hsolv)
      have hbot : IsBorelCandidate k H ⊥ :=
        ((isSolvableRadicalCandidate_bot_iff H).mpr ⟨hc, ‹_›, hgeo⟩).isBorelCandidate
      have hBbot : B = ⊥ := le_bot_iff.mp
        (((isBorelOverAlgClosed_iff _ _ _).mp hB).2.le_of_le hbot bot_le)
      exact le_bot_iff.mp (hBbot ▸ hNB)
    · have hnot_all : ¬ ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
          [Module.Finite k M] (m : M) (hm : Module.IsUnimodular k m),
          IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)) →
            (k ∙ m).stabilizerHopfIdeal H = ⊥ := fun hall ↦
        hsolv (Comodule.isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed
          hall k)
      push Not at hnot_all
      rcases hnot_all with ⟨M, _, _, _, _, m, hm, hclosed, hD_ne⟩
      let D := (k ∙ m).stabilizerHopfIdeal H
      obtain ⟨g, hg⟩ := ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop.exists_conjugate_le
        fun I _ _ _ ↦ exists_conjugate_le_of_isClosed_projectiveOrbit (H := H) D I m hm hclosed
          (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm)
      let B' := B.conjugate g⁻¹
      have hB' : IsBorelOverAlgClosed k H B' := hB.conjugate g⁻¹
      have hDB' : D ≤ B' := by simpa [B'] using conjugate_mono g⁻¹ hg
      have hNB' : N ≤ B' := (hN.le_conjugate g⁻¹).trans (conjugate_mono g⁻¹ hNB)
      let S := CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k)
      let D_red := vanishingIdeal S
      have hDD : D ≤ D_red := (le_vanishingIdeal_iff S D).mpr le_rfl
      let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H D_red) :=
        (smoothCommHopfAlgProperty_iff _).mp
          (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k _)
      let P := D_red.identityComponent
      let _ : Algebra.Smooth k (H ⧸ P.toIdeal) := D_red.smooth_identityComponent
      have hP_ne : P ≠ ⊥ := fun hP ↦
        hD_ne (le_bot_iff.mp (hP ▸ hDD.trans D_red.le_identityComponent))
      have hPsm_prop : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H P).obj :=
        (smoothCommHopfAlgProperty_iff _).mpr D_red.smooth_identityComponent
      have hPc : geometricallyConnectedCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient H P).obj :=
        D_red.geometricallyConnected_identityComponent
      have hlt := (P.finrank_quotientLie_lt hc hP_ne).trans_le hdim
      let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H B') :=
        (smoothCommHopfAlgProperty_iff _).mp
          ((isBorelOverAlgClosed_iff _ _ _).mp hB').2.prop.smooth
      let _ : _root_.IsReduced (FiniteTypeCommHopfAlgCat.quotient H B') :=
        isReduced_of_smooth k _
      have hD_red_B' : D_red ≤ B' :=
        le_of_quotientPointsSubgroup_le (K := k)
          ((CommHopfAlgCat.quotientPointsSubgroup_antitone H.obj (CommAlgCat.of k k) hDB').trans
            ((le_vanishingIdeal_iff S D_red).mp le_rfl))
      have hPB' : P ≤ B' := identityComponent_le_of_le hD_red_B'
        ((isBorelOverAlgClosed_iff _ _ _).mp hB').2.prop.geometricallyConnected
      let πP := Bialgebra.Quotient.mkBialgHom (R := k) (A := H.obj) P.toIdeal
      have hNP_bot : N.map πP = ⊥ :=
        ih _ hlt hPsm_prop hPc le_rfl (hN.map πP) (hB'.map_of_le hPB') (map_mono πP hNB')
      have hNP : N ≤ P := fun x hx ↦ by
        have hmx : πP x ∈ N.map πP := by
          rw [← mem_toIdeal, map_toIdeal]
          exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr hx)
        rw [hNP_bot, mem_bot] at hmx
        exact mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmx)
      have hcoinv_bot : N.coinvariants = ⊥ :=
        coinvariants_eq_bot_of_le_identityComponent_stabilizer ‹_› hc m hm hclosed hNP
      let C := CommHopfAlgCat.coinvariants (H := H.obj) hN
      let _ : HopfAlgebra k C := C.hopfAlgebra
      rw [← CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq (H := H.obj) hN,
        CommHopfAlgCat.kernelHopfIdeal_def]
      refine le_bot_iff.mp (toIdeal_le_toIdeal.mp ?_)
      rw [map_toIdeal, Ideal.map_le_iff_le_comap]
      intro y hy
      have hval : (CommHopfAlgCat.coinvariantsι (H := H.obj) hN).hom y = (y : H) :=
        CommHopfAlgCat.hopfSubalgebraι_apply hN.isHopfSubalgebra_coinvariants y
      have hy' : (y : H) ∈ (⊥ : Subalgebra k H) := hcoinv_bot ▸ y.2
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hy'
      have hc0 : Coalgebra.counit (R := k) ((y : H)) = 0 := by
        rw [← hval, CoalgHomClass.counit_comp_apply]
        exact (mem_augmentation k C).mp (mem_toIdeal.mp hy)
      rw [← hr, Bialgebra.counit_algebraMap] at hc0
      rw [Ideal.mem_comap, mem_toIdeal, mem_bot]
      change (CommHopfAlgCat.coinvariantsι (H := H.obj) hN).hom y = 0
      rw [hval, ← hr, hc0, map_zero]

end NormalLeBorel

/-! ### 3. Active `[Nontrivial]` Witness and Disconnected Counterexample -/

section WitnessesAndCounterexamples

private lemma gl2_upperTriangular_ne_bot (K : Type) [Field K] :
    (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2 :
      HopfIdeal K (FiniteTypeCommHopfAlgCat.of K
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2))) ≠ ⊥ := by
  intro hbot
  let x : TauCeti.GeneralLinear.coordinateHopfAlgebra K 2 :=
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K 2
      (TauCeti.GeneralLinear.coordinateRingMap K 2 (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))))
  have hx_mem : x ∈ TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2 := by
    rw [← mem_toIdeal, TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
    apply Ideal.subset_span
    rw [TauCeti.GeneralLinear.UpperTriangular.mem_definingRelationSet_iff]
    exact ⟨1, 0, by decide, rfl⟩
  rw [hbot] at hx_mem
  have hx_zero : x = 0 := hx_mem
  let sMat : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![1, 0]]
  have hdet : IsUnit sMat.det := by
    have hd : sMat.det = -1 := by rw [Matrix.det_fin_two]; norm_num [sMat]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let sGL : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' sMat hdet
  let g := (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) 2).symm sGL
  have hval := congrArg (fun z ↦ g.ofConv z) hx_zero
  rw [map_zero] at hval
  have hentry : g.ofConv x = (sGL : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    have hg := TauCeti.GeneralLinear.pointsMulEquiv_apply 2 g
    have hmat : ((TauCeti.GeneralLinear.pointToGeneralLinear 2 g : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 = (sGL : Matrix (Fin 2) (Fin 2) K) 1 0 := by
      rw [← hg, MulEquiv.apply_symm_apply]
    simpa [x, TauCeti.GeneralLinear.pointToGeneralLinear_apply] using hmat
  have h1 : (sMat 1 0 : K) = 1 := by simp [sMat]
  have h1' : ((sGL : Matrix (Fin 2) (Fin 2) K) 1 0) = 1 := by simpa [sGL] using h1
  rw [hentry, h1'] at hval
  exact one_ne_zero hval

/-- Positive `[Nontrivial]` witness for `eq_bot_of_isNormal_of_le_isBorelOverAlgClosed`: over
`AlgebraicClosure ℚ`, `GL₂` has the upper-triangular Borel subgroup `B ≠ ⊥`, and every normal
Hopf ideal `N ≤ B` is `⊥`. -/
theorem exists_gl2_forall_isNormal_le_isBorel_eq_bot :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (H : FiniteTypeCommHopfAlgCat.{0, 0} K)
      (B : HopfIdeal K H),
      smoothCommHopfAlgProperty K H.obj ∧
        geometricallyConnectedCommHopfAlgProperty K H.obj ∧
        IsBorelOverAlgClosed K H B ∧
        B ≠ ⊥ ∧
        ∀ N : HopfIdeal K H, N.IsNormal → N ≤ B → N = ⊥ := by
  let K := AlgebraicClosure ℚ
  let H : FiniteTypeCommHopfAlgCat.{0, 0} K :=
    FiniteTypeCommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2)
  let B : HopfIdeal K H := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2
  have hsm : smoothCommHopfAlgProperty K H.obj :=
    (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  have hc : geometricallyConnectedCommHopfAlgProperty K H.obj :=
    TauCeti.GeneralLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra K 2
  have hB : IsBorelOverAlgClosed K H B :=
    TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal K 2
  exact ⟨K, inferInstance, inferInstance, H, B, hsm, hc, hB, gl2_upperTriangular_ne_bot K,
    fun N hN hNB ↦ eq_bot_of_isNormal_of_le_isBorelOverAlgClosed hsm hc hN hB hNB⟩

private lemma not_geometricallyConnected_constantMul2 (k : Type) [Field k] :
    ¬ geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k
        (TauCeti.ConstantGroup.coordinateRing k (Multiplicative (ZMod 2)))).obj := by
  intro hc
  let G := Multiplicative (ZMod 2)
  let H : FiniteTypeCommHopfAlgCat.{0, 0} k :=
    FiniteTypeCommHopfAlgCat.of k (TauCeti.ConstantGroup.coordinateRing k G)
  let e := TauCeti.ConstantGroup.functionAlgEquiv k G
  have htriv := TauCeti.ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected G
    hc.connectedSpace (BialgHom.id k H.obj)
  let g := e.symm (fun i : G ↦ if i = 1 then (1 : k) else 0)
  have hcounit : Coalgebra.counit (R := k) g = 1 := by
    rw [TauCeti.ConstantGroup.counit_apply, e.apply_symm_apply]
    simp
  have h0 := BialgHom.congr_fun htriv g
  have hval : ((Bialgebra.unitBialgHom k H.obj).comp (Bialgebra.counitBialgHom k H.obj)) g =
      algebraMap k H.obj 1 := by
    change algebraMap k H.obj (Coalgebra.counit (R := k) g) = _
    rw [hcounit]
  rw [BialgHom.id_apply, hval, map_one] at h0
  have h1 := congrArg (fun z : H.obj ↦ e z (Multiplicative.ofAdd (1 : ZMod 2))) h0
  have hne : (Multiplicative.ofAdd (1 : ZMod 2) : G) ≠ 1 := by decide
  rw [e.apply_symm_apply] at h1
  simp [hne] at h1

private lemma constantMul2_isBorelOverAlgClosed_augmentation
    (K : Type) [Field K] [IsAlgClosed K] :
    let H : FiniteTypeCommHopfAlgCat.{0, 0} K :=
      FiniteTypeCommHopfAlgCat.of K
        (TauCeti.ConstantGroup.coordinateRing K (Multiplicative (ZMod 2)))
    IsBorelOverAlgClosed K H (augmentation K H) := by
  intro H
  rw [isBorelOverAlgClosed_iff]
  refine ⟨inferInstance, isBorelCandidate_augmentation H, fun J hJ _ ↦ ?_⟩
  let f : H.obj ⟶ CommHopfAlgCat.quotient H.obj J := CommHopfAlgCat.mkQuotient H.obj J
  have hconn : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H.obj J)) :=
    hJ.geometricallyConnected.connectedSpace
  have hf := TauCeti.ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected
    (Multiplicative (ZMod 2)) hconn f.hom
  intro x hx
  have hfx : f.hom x = 0 := by
    have hfx' : f.hom x = algebraMap K _ (Coalgebra.counit (R := K) x) :=
      BialgHom.congr_fun hf x
    rw [hfx', (mem_augmentation K H.obj).mp hx, map_zero]
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj J x).mp hfx

/-- Sharpness counterexample for `eq_bot_of_isNormal_of_le_isBorelOverAlgClosed`: over
`AlgebraicClosure ℚ`, the disconnected finite constant group `Multiplicative (ZMod 2)` admits
`N = B = augmentation`, which is normal and contained in a Borel subgroup, yet `N ≠ ⊥`. -/
theorem exists_disconnected_isNormal_le_isBorel_ne_bot :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (H : FiniteTypeCommHopfAlgCat.{0, 0} K)
      (N B : HopfIdeal K H),
      smoothCommHopfAlgProperty K H.obj ∧
        ¬ geometricallyConnectedCommHopfAlgProperty K H.obj ∧
        N.IsNormal ∧ IsBorelOverAlgClosed K H B ∧ N ≤ B ∧ N ≠ ⊥ := by
  let K := AlgebraicClosure ℚ
  let G := Multiplicative (ZMod 2)
  let H : FiniteTypeCommHopfAlgCat.{0, 0} K :=
    FiniteTypeCommHopfAlgCat.of K (TauCeti.ConstantGroup.coordinateRing K G)
  let A := augmentation K H
  have hsm : smoothCommHopfAlgProperty K H.obj := smoothCommHopfAlgProperty_of_charZero K H.obj
  have hnorm : A.IsNormal := by
    rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
    intro R
    have hbot : CommHopfAlgCat.quotientPointsSubgroup H.obj A R = ⊥ := by
      ext pt
      exact CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff H.obj R pt
    rw [hbot]
    exact Subgroup.normal_bot
  have hne : A ≠ ⊥ := by
    intro hbot
    let e := TauCeti.ConstantGroup.functionAlgEquiv K G
    let g := e.symm (fun i : G ↦ if i = Multiplicative.ofAdd (1 : ZMod 2) then (1 : K) else 0)
    have h1ne : (1 : G) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
    have hg_aug : g ∈ A := by
      rw [mem_augmentation, TauCeti.ConstantGroup.counit_apply, e.apply_symm_apply]
      simp [h1ne]
    rw [hbot, mem_bot] at hg_aug
    have h1 := congrArg (fun z : H.obj ↦ e z (Multiplicative.ofAdd (1 : ZMod 2))) hg_aug
    rw [e.apply_symm_apply] at h1
    simp at h1
  exact ⟨K, inferInstance, inferInstance, H, A, A, hsm,
    not_geometricallyConnected_constantMul2 K, hnorm,
    constantMul2_isBorelOverAlgClosed_augmentation K, le_rfl, hne⟩

end WitnessesAndCounterexamples

end TauCeti.HopfIdeal
