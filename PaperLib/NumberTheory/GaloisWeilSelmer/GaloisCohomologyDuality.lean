module

public import PaperLib.NumberTheory.GaloisWeilSelmer.AbsoluteGaloisFrobenius
public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama
public import TauCeti.RepresentationTheory.Homological.TateCohomology.FiniteGeneration
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension

import Mathlib.GroupTheory.Sylow
import TauCeti.Algebra.Module.ZMod.Extend
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.CohomFp
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Coordinate
import TauCeti.NumberTheory.LocalField.Unramified.Kummer
import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Unramified Local Duality and Tate–Nakayama Torus Duality

Arithmetic Galois cohomology and local–global duality over nonarchimedean local fields and number
fields, formalized under standard Lean axioms:
1. Continuous `H¹` of `zHat` via Frobenius coinvariants (`H¹(zHat, M) ≃+ M ⧸ (gen - 1)M`).
2. Unramified local cohomology `H¹_ur(G_F, A)`, inflation from `G_F / I_F`, Frobenius-coinvariant
   cardinality `#H¹_ur(G_F, A) = #H⁰(G_F, A)`, Tate–Milne mutual orthogonality when `n ∈ 𝒪[F]ˣ`,
   and the dyadic sharpness witness over `ℚ_[2]` at `n = 2`.
3. Contragredient integral lattices `X^*`, Pontryagin duality `CharacterModule (Ĥ⁻¹(G, X)) ≃+
   H¹(G, X^*)`, class-formation cup-product bijectivity, local and global Tate–Nakayama torus
   isomorphisms, and local torus `H¹` Pontryagin duality.

## Main declarations
* `NumberTheory.GaloisDuality.evalGenZ1Equiv`, `NumberTheory.GaloisDuality.frobDiffHom`,
  `NumberTheory.GaloisDuality.h1QuotientFrobDiffEquiv`,
  `NumberTheory.GaloisDuality.natCard_h1_eq_natCard_h0`.
* `NumberTheory.GaloisDuality.IsUnramifiedGalRep`, `NumberTheory.GaloisDuality.unramifiedLocalH1`,
  `NumberTheory.GaloisDuality.unramifiedLocalH1InflEquiv`,
  `NumberTheory.GaloisDuality.unramifiedLocalH1_frobenius_coinvariants`,
  `NumberTheory.GaloisDuality.natCard_unramifiedLocalH1_eq_h0`,
  `NumberTheory.GaloisDuality.mem_unramifiedLocalH1_tateDual_iff_forall_pairing_eq_zero`,
  `NumberTheory.GaloisDuality.mem_unramifiedLocalH1_iff_forall_pairing_eq_zero`,
  `NumberTheory.GaloisDuality.unramifiedLocalH1_ne_orthogonal_padic_two`.
* `NumberTheory.GaloisDuality.contragredientLattice`,
  `NumberTheory.GaloisDuality.characterModuleHNegOneEquivH1Contragredient`,
  `NumberTheory.GaloisDuality.cup_bijective_of_classFormation_equiv`,
  `NumberTheory.GaloisDuality.localFundamentalClass`,
  `NumberTheory.GaloisDuality.localTateNakayamaEquiv`,
  `NumberTheory.GaloisDuality.globalFundamentalClass`,
  `NumberTheory.GaloisDuality.globalTateNakayamaEquiv`,
  `NumberTheory.GaloisDuality.localTorusH1PontryaginEquiv`,
  `NumberTheory.GaloisDuality.natCard_localTorusH1_eq_contragredient`.
-/

public section
noncomputable section

namespace NumberTheory.GaloisDuality

open CategoryTheory CategoryTheory.MonoidalCategory IntermediateField IsDedekindDomain
open NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory TauCeti.TateCohomology
open NumberTheory.Galois
open scoped NumberField RestrictedProduct

/-! ### 1. Unramified local cohomology, Frobenius coinvariants, and Tate–Milne duality -/

section FiniteDiscreteModule

universe u
variable (M : Type u)

private structure Semidirect where
  fst : M
  snd : zHat.{u}

private def semidirectEquivProd : Semidirect M ≃ M × zHat.{u} where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

section TopOnly
variable [TopologicalSpace M]

private instance instTopologicalSpaceSemidirect : TopologicalSpace (Semidirect M) :=
  TopologicalSpace.induced (semidirectEquivProd M) inferInstance

private def semidirectHomeo : Semidirect M ≃ₜ M × zHat.{u} where
  toEquiv := semidirectEquivProd M
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instCompactSpaceSemidirect [Finite M] : CompactSpace (Semidirect M) :=
  (semidirectHomeo M).symm.compactSpace

private instance instT2SpaceSemidirect [T2Space M] : T2Space (Semidirect M) :=
  (semidirectHomeo M).symm.t2Space

private instance instTotallyDisconnectedSpaceSemidirect [TotallyDisconnectedSpace M] :
    TotallyDisconnectedSpace (Semidirect M) :=
  (semidirectHomeo M).symm.totallyDisconnectedSpace

end TopOnly

variable [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction zHat.{u} M] [ContinuousSMul zHat.{u} M]

private instance instGroupSemidirect : Group (Semidirect M) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.fst + a.snd • b.fst, a.snd * b.snd⟩
  inv a := ⟨-(a.snd⁻¹ • a.fst), a.snd⁻¹⟩
  mul_assoc a b c := by
    change Semidirect.mk ((a.fst + a.snd • b.fst) + (a.snd * b.snd) • c.fst)
      (a.snd * b.snd * c.snd) =
      Semidirect.mk (a.fst + a.snd • (b.fst + b.snd • c.fst)) (a.snd * (b.snd * c.snd))
    simp [add_assoc, smul_add, mul_smul, mul_assoc]
  one_mul a := by change Semidirect.mk (0 + (1 : zHat.{u}) • a.fst) (1 * a.snd) = a; simp
  mul_one a := by change Semidirect.mk (a.fst + a.snd • 0) (a.snd * 1) = a; simp
  inv_mul_cancel a := by
    change Semidirect.mk (-(a.snd⁻¹ • a.fst) + a.snd⁻¹ • a.fst) (a.snd⁻¹ * a.snd) = ⟨0, 1⟩
    simp

private instance instIsTopologicalGroupSemidirect : IsTopologicalGroup (Semidirect M) where
  continuous_mul := by
    rw [(semidirectHomeo M).isInducing.continuous_iff]
    have hfst : Continuous (Semidirect.fst (M := M)) :=
      continuous_fst.comp (semidirectHomeo M).continuous
    have hsnd : Continuous (Semidirect.snd (M := M)) :=
      continuous_snd.comp (semidirectHomeo M).continuous
    exact Continuous.prodMk
      ((hfst.comp continuous_fst).add ((hsnd.comp continuous_fst).smul (hfst.comp continuous_snd)))
      ((hsnd.comp continuous_fst).mul (hsnd.comp continuous_snd))
  continuous_inv := by
    rw [(semidirectHomeo M).isInducing.continuous_iff]
    have hfst : Continuous (Semidirect.fst (M := M)) :=
      continuous_fst.comp (semidirectHomeo M).continuous
    have hsnd : Continuous (Semidirect.snd (M := M)) :=
      continuous_snd.comp (semidirectHomeo M).continuous
    exact Continuous.prodMk ((hsnd.inv.smul hfst).neg) hsnd.inv

private def sndContinuousHom : Semidirect M →ₜ* zHat.{u} where
  toFun := Semidirect.snd
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_snd.comp (semidirectHomeo M).continuous

private def cocycleToSection (c : Z1 zHat.{u} M) : zHat.{u} →ₜ* Semidirect M where
  toFun x := ⟨(c : zHat.{u} → M) x, x⟩
  map_one' := by
    have h1 := ((mem_Z1_iff.1 c.2).2 1 1).symm
    have h0 : (c : zHat.{u} → M) 1 = 0 := by simpa using h1
    change Semidirect.mk ((c : zHat.{u} → M) 1) 1 = ⟨0, 1⟩; rw [h0]
  map_mul' x y := by
    have hm := ((mem_Z1_iff.1 c.2).2 x y).trans (add_comm _ _)
    change Semidirect.mk ((c : zHat.{u} → M) (x * y)) (x * y) =
      ⟨(c : zHat.{u} → M) x + x • (c : zHat.{u} → M) y, x * y⟩
    rw [hm]
  continuous_toFun := by
    rw [(semidirectHomeo M).isInducing.continuous_iff]
    exact (mem_Z1_iff.1 c.2).1.prodMk continuous_id

omit [ContinuousSMul zHat.{u} M] in
/-- Continuous `1`-cocycles on `zHat` with values in `M` are uniquely determined at `zHat.gen`. -/
theorem z1_ext_gen {c₁ c₂ : Z1 zHat.{u} M}
    (h : (c₁ : zHat.{u} → M) zHat.gen = (c₂ : zHat.{u} → M) zHat.gen) : c₁ = c₂ := by
  have hsec : cocycleToSection M c₁ = cocycleToSection M c₂ := zHat.hom_ext <| by
    change Semidirect.mk ((c₁ : zHat.{u} → M) zHat.gen) zHat.gen =
      Semidirect.mk ((c₂ : zHat.{u} → M) zHat.gen) zHat.gen
    rw [h]
  ext x; exact congrArg Semidirect.fst (DFunLike.congr_fun hsec x)

/-- Evaluation of continuous `1`-cocycles on `zHat` at `zHat.gen` as an additive equivalence. -/
def evalGenZ1Equiv [Finite M] : Z1 zHat.{u} M ≃+ M :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun c : Z1 zHat.{u} M ↦ (c : zHat.{u} → M) zHat.gen) fun _ _ ↦ rfl)
    ⟨fun _ _ h ↦ z1_ext_gen M h, fun a ↦ by
      let s : zHat.{u} →ₜ* Semidirect M := zHat.lift (⟨a, zHat.gen⟩ : Semidirect M)
      have hsnd : (sndContinuousHom M).comp s = ContinuousMonoidHom.id zHat.{u} :=
        zHat.hom_ext (by
          change (s zHat.gen).snd = zHat.gen
          simp [s])
      have hsnd_apply (x : zHat.{u}) : (s x).snd = x := DFunLike.congr_fun hsnd x
      have hfst : Continuous fun x : zHat.{u} ↦ (s x).fst :=
        (continuous_fst.comp (semidirectHomeo M).continuous).comp s.continuous
      refine ⟨⟨fun x ↦ (s x).fst, mem_Z1_iff.mpr ⟨hfst, fun x y ↦ ?_⟩⟩,
        by change (s zHat.gen).fst = a; simp [s]⟩
      have hm := congrArg Semidirect.fst (s.map_mul x y)
      change (s (x * y)).fst = (s x).fst + (s x).snd • (s y).fst at hm
      rw [hsnd_apply, add_comm] at hm
      exact hm⟩

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul zHat.{u} M] in
/-- The endomorphism `m ↦ zHat.gen • m - m` on a `zHat`-module `M`. -/
def frobDiffHom : M →+ M :=
  AddMonoidHom.mk' (fun m ↦ zHat.gen • m - m) fun x y ↦ by rw [smul_add]; abel

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul zHat.{u} M] in
/-- Definitional evaluation of `frobDiffHom`. -/
@[simp] theorem frobDiffHom_apply (m : M) : frobDiffHom M m = zHat.gen • m - m := (rfl)

/-- An element of a discrete `zHat`-module is fixed by `zHat` iff it is fixed by `zHat.gen`. -/
theorem mem_h0_iff_gen_smul_eq (m : M) : m ∈ H0 zHat.{u} M ↔ zHat.gen • m = m := by
  rw [FixedPoints.mem_addSubgroup]
  refine ⟨fun h ↦ h zHat.gen, fun h ↦ ?_⟩
  have hzpow : ∀ k : ℤ, (zHat.gen ^ k) • m = m := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, mul_smul, h, ih]
    | pred i ih =>
      rw [zpow_sub_one, mul_smul]
      calc (zHat.gen ^ (-i : ℤ)) • (zHat.gen⁻¹ • m)
          = (zHat.gen ^ (-i : ℤ)) • (zHat.gen⁻¹ • (zHat.gen • m)) := by rw [h]
        _ = m := by rw [inv_smul_smul, ih]
  have heq := zHat.denseRange_ofInt.equalizer (g := fun g : zHat.{u} ↦ g • m)
    (h := fun _ : zHat.{u} ↦ m) (continuous_id.smul continuous_const) continuous_const
    (funext fun k ↦ by
      change (zHat.ofInt : Multiplicative ℤ →* zHat.{u}) k • m = m
      rw [← ofAdd_toAdd k, zHat.ofInt_ofAdd]
      exact hzpow (Multiplicative.toAdd k))
  exact fun x ↦ congrFun heq x

/-- The kernel of `frobDiffHom M` equals `H0 zHat M`. -/
theorem ker_frobDiffHom : (frobDiffHom M).ker = H0 zHat.{u} M := by
  ext m; rw [AddMonoidHom.mem_ker, frobDiffHom_apply, sub_eq_zero, mem_h0_iff_gen_smul_eq]

/-- Evaluation at `zHat.gen` identifies `H1 zHat M` with `M ⧸ (frobDiffHom M).range`. -/
def h1QuotientFrobDiffEquiv [Finite M] : H1 zHat.{u} M ≃+ M ⧸ (frobDiffHom M).range := by
  let φ : Z1 zHat.{u} M →+ M ⧸ (frobDiffHom M).range :=
    (QuotientAddGroup.mk' (frobDiffHom M).range).comp (evalGenZ1Equiv M).toAddMonoidHom
  have hsurj : Function.Surjective φ :=
    (QuotientAddGroup.mk'_surjective _).comp (evalGenZ1Equiv M).surjective
  refine QuotientAddGroup.liftEquiv _ hsurj ?_
  ext c
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, mem_B1_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm zHat.gen⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  have hgen_eq : (c : zHat.{u} → M) zHat.gen =
      ((⟨d0 zHat.{u} M m, B1_le_Z1 zHat.{u} M (d0_mem_B1 m)⟩ : Z1 zHat.{u} M) :
        zHat.{u} → M) zHat.gen := by
    change evalGenZ1Equiv M c = d0 zHat.{u} M m zHat.gen
    rw [d0_apply]; exact hm.symm
  have heq : c = ⟨d0 zHat.{u} M m, B1_le_Z1 zHat.{u} M (d0_mem_B1 m)⟩ := z1_ext_gen M hgen_eq
  intro x
  have hx := congrFun (congrArg Subtype.val heq) x
  change (c : zHat.{u} → M) x = d0 zHat.{u} M m x at hx
  rw [hx, d0_apply]

/-- For any finite discrete `zHat`-module `M`, `#H¹(zHat, M) = #H⁰(zHat, M)`. -/
theorem natCard_h1_eq_natCard_h0 [Finite M] :
    Nat.card (H1 zHat.{u} M) = Nat.card (H0 zHat.{u} M) := by
  have h1 := AddSubgroup.index_mul_card (frobDiffHom M).range
  have h2 := AddSubgroup.card_ker_mul_card_range (frobDiffHom M)
  rw [AddSubgroup.index] at h1
  rw [Nat.card_congr (h1QuotientFrobDiffEquiv M).toEquiv, ← ker_frobDiffHom M]
  exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)

end FiniteDiscreteModule

section UnramifiedLocalCohomology

attribute [local instance] TopRep.distribMulAction

universe u

variable {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A local Galois representation `A : GalRep n F` is **unramified** if `inertiaSubgroup F` acts
trivially on `A`. -/
def IsUnramifiedGalRep (A : GalRep n F) : Prop :=
  ∀ σ ∈ inertiaSubgroup F, ∀ a : A.V, A.ρ σ a = a

/-- Definitional expansion of `IsUnramifiedGalRep`. -/
theorem isUnramifiedGalRep_def (A : GalRep n F) :
    IsUnramifiedGalRep A ↔ ∀ σ ∈ inertiaSubgroup F, ∀ a : A.V, A.ρ σ a = a := Iff.rfl

/-- Characterization of `IsUnramifiedGalRep A`. -/
@[simp, grind =] theorem isUnramifiedGalRep_iff {A : GalRep n F} :
    IsUnramifiedGalRep A ↔ ∀ σ ∈ inertiaSubgroup F, ∀ a : A.V, A.ρ σ a = a := Iff.rfl

/-- Restriction homomorphism `H¹(G_F, A) →+ H¹(I_F, A)` to the inertia subgroup. -/
def resInertiaH1 (A : GalRep n F) [DiscreteTopology A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V] :
    continuousCohomology 1 A →+ H1 (inertiaSubgroup F) A.V :=
  (explicitRes1 (Field.absoluteGaloisGroup F) A.V (inertiaSubgroup F)).comp
    A.explicitH1AddEquivContinuousCohomologyOfDiscrete.symm.toAddMonoidHom

/-- The **unramified local first cohomology submodule** `ker(res : H¹(G_F, A) → H¹(I_F, A))`. -/
def unramifiedLocalH1 (A : GalRep n F) [DiscreteTopology A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V] :
    Submodule (ZMod n) (continuousCohomology 1 A) :=
  (resInertiaH1 A).ker.toZModSubmodule n

/-- Definitional characterization of `unramifiedLocalH1 A`. -/
theorem unramifiedLocalH1_def (A : GalRep n F) [DiscreteTopology A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V] :
    (unramifiedLocalH1 A).toAddSubgroup = (resInertiaH1 A).ker := by
  ext x; rw [Submodule.mem_toAddSubgroup, unramifiedLocalH1, AddSubgroup.mem_toZModSubmodule]

/-- Membership in `unramifiedLocalH1 A` is vanishing of `resInertiaH1 A`. -/
@[simp, grind =] theorem mem_unramifiedLocalH1_iff (A : GalRep n F) [DiscreteTopology A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V] {x : continuousCohomology 1 A} :
    x ∈ unramifiedLocalH1 A ↔ resInertiaH1 A x = 0 := by
  rw [unramifiedLocalH1, AddSubgroup.mem_toZModSubmodule, AddMonoidHom.mem_ker]

/-- **Inflation isomorphism onto `H¹_ur(G_F, A)`.** -/
def unramifiedLocalH1InflEquiv (A : GalRep n F) [DiscreteTopology A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V] :
    H1 (unramifiedQuotient F) (FixedPoints.addSubgroup (inertiaSubgroup F) A.V) ≃+
      unramifiedLocalH1 A := by
  have : ContinuousSMul (unramifiedQuotient F)
      (FixedPoints.addSubgroup (inertiaSubgroup F) A.V) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul (Field.absoluteGaloisGroup F) A.V
      (inertiaSubgroup F)
  let infl := explicitInfl1 (Field.absoluteGaloisGroup F) A.V (inertiaSubgroup F)
  let eRange : H1 (unramifiedQuotient F) (FixedPoints.addSubgroup (inertiaSubgroup F) A.V) ≃+
      (explicitRes1 (Field.absoluteGaloisGroup F) A.V (inertiaSubgroup F)).ker :=
    (AddEquiv.ofBijective infl.rangeRestrict
      ⟨fun a b h ↦ explicitInfl1_injective _ _ _ (congrArg Subtype.val h),
        fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩).trans
      (AddEquiv.addSubgroupCongr (explicitInfRes_exact _ _ _))
  refine eRange.trans
    { toFun := fun y ↦ ⟨A.explicitH1AddEquivContinuousCohomologyOfDiscrete y.1, ?_⟩
      invFun := fun z ↦ ⟨A.explicitH1AddEquivContinuousCohomologyOfDiscrete.symm z.1,
        (mem_unramifiedLocalH1_iff A).mp z.2⟩
      left_inv := fun y ↦ Subtype.ext (AddEquiv.symm_apply_apply _ y.1)
      right_inv := fun z ↦ Subtype.ext (AddEquiv.apply_symm_apply _ z.1)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  rw [mem_unramifiedLocalH1_iff, resInertiaH1, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  exact y.2

variable (F) in
private def unramifiedQuotientEquivZHat : unramifiedQuotient F ≃ₜ* zHat.{u} :=
  let eGal : unramifiedQuotient F ≃* Gal(maximalUnramifiedExtension F (AlgebraicClosure F)/F) :=
    QuotientGroup.liftEquiv (inertiaSubgroup F) (restrictMaximalUnramifiedHom_surjective F)
      (ker_restrictMaximalUnramifiedHom F).symm
  let eZ : unramifiedQuotient F ≃* zHat.{u} :=
    eGal.trans (maximalUnramifiedGaloisGroupEquivZHat F (AlgebraicClosure F)).toMulEquiv
  let hcont : Continuous eZ :=
    (maximalUnramifiedGaloisGroupEquivZHat F (AlgebraicClosure F)).continuous.comp
      (Continuous.quotient_lift (continuous_restrictMaximalUnramifiedHom F) _)
  have : CompactSpace (unramifiedQuotient F) := Quotient.compactSpace
  { eZ with
    continuous_toFun := hcont
    continuous_invFun := (hcont.homeoOfEquivCompactToT2 (f := eZ.toEquiv)).symm.continuous }

private theorem unramifiedQuotientEquivZHat_mk_of_isArithFrobeniusLift
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) :
    unramifiedQuotientEquivZHat F (QuotientGroup.mk σ) = zHat.gen := by
  change maximalUnramifiedGaloisGroupEquivZHat F (AlgebraicClosure F)
    (restrictMaximalUnramifiedHom F σ) = zHat.gen
  rw [← unramifiedCoordinate_mk]
  exact (unramifiedCoordinate_mk_eq_gen_iff σ).mpr hσ

/-- Frobenius difference homomorphism `m ↦ σ • m - m` on `A^{I_F}` for an arithmetic Frobenius
lift `σ ∈ G_F`. -/
def inertiaFrobeniusDiff (A : GalRep n F) {σ : Field.absoluteGaloisGroup F}
    (_hσ : IsArithFrobeniusLift F σ) :
    FixedPoints.addSubgroup (inertiaSubgroup F) A.V →+
      FixedPoints.addSubgroup (inertiaSubgroup F) A.V :=
  AddMonoidHom.mk' (fun m ↦ (QuotientGroup.mk σ : unramifiedQuotient F) • m - m)
    fun x y ↦ by rw [smul_add]; abel

/-- Definitional evaluation of `inertiaFrobeniusDiff` in `A.V`. -/
@[simp] theorem coe_inertiaFrobeniusDiff_apply (A : GalRep n F) {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobeniusLift F σ) (m : FixedPoints.addSubgroup (inertiaSubgroup F) A.V) :
    (inertiaFrobeniusDiff A hσ m : A.V) = A.ρ σ m.1 - m.1 := (rfl)

/-- **Frobenius coinvariant presentation of `H¹_ur(G_F, A)`.** -/
theorem unramifiedLocalH1_frobenius_coinvariants (A : GalRep n F) [DiscreteTopology A.V]
    [Finite A.V] [hA : Fact (IsSmoothDiscrete (ZMod n) A)]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    ((inertiaFrobeniusDiff A hσ).ker.map (FixedPoints.addSubgroup (inertiaSubgroup F) A.V).subtype =
        FixedPoints.addSubgroup (Field.absoluteGaloisGroup F) A.V) ∧
      Nonempty ((FixedPoints.addSubgroup (inertiaSubgroup F) A.V ⧸
        (inertiaFrobeniusDiff A hσ).range) ≃+ unramifiedLocalH1 A) := by
  intro _
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  set M := FixedPoints.addSubgroup (inertiaSubgroup F) A.V
  have : ContinuousSMul (unramifiedQuotient F) M :=
    continuousSMulQuotientFixedPointsOfContinuousSMul (Field.absoluteGaloisGroup F) A.V
      (inertiaSubgroup F)
  let eZ := unramifiedQuotientEquivZHat F
  let _ : DistribMulAction zHat.{u} M :=
    DistribMulAction.compHom M eZ.symm.toMulEquiv.toMonoidHom
  have : ContinuousSMul zHat.{u} M := MulAction.continuousSMul_compHom eZ.symm.continuous
  have hfrob_eq : inertiaFrobeniusDiff A hσ = frobDiffHom M := by
    ext m
    change ((QuotientGroup.mk σ : unramifiedQuotient F) • m - m).1 = (eZ.symm zHat.gen • m - m).1
    rw [← unramifiedQuotientEquivZHat_mk_of_isArithFrobeniusLift hσ, eZ.symm_apply_apply]
  constructor
  · ext x
    rw [AddSubgroup.mem_map, hfrob_eq, ker_frobDiffHom, FixedPoints.mem_addSubgroup]
    refine ⟨?_, fun hx ↦ ⟨⟨x, fun τ ↦ hx τ⟩, ?_, rfl⟩⟩
    · rintro ⟨m, hm, rfl⟩ g
      have hq : eZ (QuotientGroup.mk g) • m = m :=
        (FixedPoints.mem_addSubgroup zHat.{u} M m).mp hm (eZ (QuotientGroup.mk g))
      change (eZ.symm (eZ (QuotientGroup.mk g)) • m : M) = m at hq
      rw [eZ.symm_apply_apply] at hq
      exact congrArg Subtype.val hq
    · rw [FixedPoints.mem_addSubgroup]
      intro z; refine Subtype.ext ?_
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eZ.symm z)
      change (eZ.symm z • (⟨x, _⟩ : M)).1 = x
      rw [← hg]; exact hx g
  · let eH1 : H1 zHat.{u} M ≃+ H1 (unramifiedQuotient F) M :=
      explicitMap1Equiv zHat.{u} M (unramifiedQuotient F) M eZ (AddEquiv.refl M)
        continuous_id continuous_id fun u m ↦ by
          change eZ.symm (eZ u) • m = u • m; rw [eZ.symm_apply_apply]
    rw [hfrob_eq]
    exact ⟨(h1QuotientFrobDiffEquiv M).symm.trans (eH1.trans (unramifiedLocalH1InflEquiv A))⟩

/-- **Frobenius-coinvariant cardinality identity:** `#H¹_ur(G_F, A) = #H⁰(G_F, A)`. -/
theorem natCard_unramifiedLocalH1_eq_h0 (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [hA : Fact (IsSmoothDiscrete (ZMod n) A)] :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    Nat.card (unramifiedLocalH1 A) = Nat.card (continuousCohomology 0 A) := by
  intro _
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift F
  obtain ⟨hker, ⟨eQuot⟩⟩ := unramifiedLocalH1_frobenius_coinvariants A hσ
  set M := FixedPoints.addSubgroup (inertiaSubgroup F) A.V
  have h1 := AddSubgroup.index_mul_card (inertiaFrobeniusDiff A hσ).range
  have h2 := AddSubgroup.card_ker_mul_card_range (inertiaFrobeniusDiff A hσ)
  rw [AddSubgroup.index] at h1
  have hquot_eq := Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  have hker_card : Nat.card (inertiaFrobeniusDiff A hσ).ker =
      Nat.card (FixedPoints.addSubgroup (Field.absoluteGaloisGroup F) A.V) :=
    Nat.card_congr
      { toFun := fun k ↦ ⟨k.1.1, by rw [← hker, AddSubgroup.mem_map]; exact ⟨k.1, k.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, fun τ ↦ y.2 τ.1⟩, by
          obtain ⟨m, hm, hm_eq⟩ : y.1 ∈ (inertiaFrobeniusDiff A hσ).ker.map M.subtype :=
            hker.symm ▸ y.2
          have hm' : (⟨y.1, fun τ ↦ y.2 τ.1⟩ : M) = m := Subtype.ext hm_eq.symm
          exact hm' ▸ hm⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hH0 : Nat.card (continuousCohomology 0 A) =
      Nat.card (FixedPoints.addSubgroup (Field.absoluteGaloisGroup F) A.V) :=
    Nat.card_congr ((ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl))
  rw [← Nat.card_congr eQuot.toEquiv, hquot_eq, hker_card, hH0]

/-- When `n` is a unit of `𝒪[F]`, `muNRep n F` is unramified. -/
theorem isUnramifiedGalRep_muNRep_of_isUnit (hn : IsUnit (n : 𝒪[F])) :
    IsUnramifiedGalRep (muNRep n F) := by
  intro σ hσ a
  have hp : ¬ ringChar 𝓀[F] ∣ n := by
    rintro ⟨k, rfl⟩
    have hu : IsUnit ((ringChar 𝓀[F] * k : ℕ) : 𝓀[F]) :=
      by simpa using hn.map (IsLocalRing.residue 𝒪[F])
    rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul] at hu; exact not_isUnit_zero hu
  have hm : n.Coprime (ringChar 𝓀[F]) :=
    ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.2 hp).symm
  obtain ⟨x, rfl⟩ := (kummerCoeffEquivMuNRep n F).surjective a
  rw [← kummerCoeffEquivMuNRep_smul]; congr 1
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  have hx : (((x.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) : AlgebraicClosure F) ^ n =
      1 := by
    simpa using congrArg (fun u : (SeparableClosure F)ˣ ↦ ((u : SeparableClosure F) :
      AlgebraicClosure F)) ((mem_rootsOfUnity _ _).1 x.toMul.2)
  have h := apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm hx
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact Subtype.ext ((coe_absoluteGaloisGroupRestrictEquiv_apply F σ _).trans h)

/-- When `n ∈ 𝒪[F]ˣ` and `A` is unramified, `tateDual A` is also unramified. -/
theorem isUnramifiedGalRep_tateDual (hn : IsUnit (n : 𝒪[F])) {A : GalRep n F}
    (hA : IsUnramifiedGalRep A) : IsUnramifiedGalRep (tateDual A) := by
  have hmu := isUnramifiedGalRep_muNRep_of_isUnit hn
  intro σ hσ φ
  refine (tateDualEquiv A).injective (AddMonoidHom.ext fun a ↦ ?_)
  rw [tateDualEquiv_ρ_apply, hA σ⁻¹ ((inertiaSubgroup F).inv_mem hσ) a, hmu σ hσ]

/-- **Unramified mutual orthogonality.** Unramified classes in `H¹_ur(G_F, A')` and `H¹_ur(G_F, A)`
annihilate each other under the degree-`(1, 1)` local Tate pairing. -/
theorem tateDualityPairing_unramifiedLocalH1_eq_zero [NeZero n] (A : GalRep n F)
    [DiscreteTopology A.V] [Finite A.V] [hA : Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
      (isSmoothDiscrete_tateDual A hA.out).continuousSMul
    ∀ {x : continuousCohomology 1 (tateDual A)}, x ∈ unramifiedLocalH1 (tateDual A) →
      ∀ {y : continuousCohomology 1 A}, y ∈ unramifiedLocalH1 A →
        tateDualityPairing A tr 1 1 rfl x y = 0 := by
  intro _ _ x hx y hy
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
    (isSmoothDiscrete_tateDual A hA.out).continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (muNRep n F).V :=
    (isSmoothDiscrete_muNRep n F).continuousSMul
  let G := Field.absoluteGaloisGroup F
  let I := inertiaSubgroup F
  have : ContinuousSMul (G ⧸ I) (FixedPoints.addSubgroup I (tateDual A).V) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul G (tateDual A).V I
  have : ContinuousSMul (G ⧸ I) (FixedPoints.addSubgroup I A.V) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul G A.V I
  have : ContinuousSMul (G ⧸ I) (FixedPoints.addSubgroup I (muNRep n F).V) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul G (muNRep n F).V I
  obtain ⟨u, hu⟩ := (unramifiedLocalH1InflEquiv (tateDual A)).surjective ⟨x, hx⟩
  obtain ⟨v, hv⟩ := (unramifiedLocalH1InflEquiv A).surjective ⟨y, hy⟩
  have hx₀ : x = (tateDual A).explicitH1AddEquivContinuousCohomologyOfDiscrete
      (explicitInfl1 G (tateDual A).V I u) := (congrArg Subtype.val hu).symm
  have hy₀ : y = A.explicitH1AddEquivContinuousCohomologyOfDiscrete (explicitInfl1 G A.V I v) :=
    (congrArg Subtype.val hv).symm
  subst hx₀ hy₀
  have hμ : ∀ (φ : (tateDual A).V) (a : A.V),
      (tateDualEquiv A).toAddMonoidHom φ a = (tateEvaluationPairing A).bil φ a := fun φ a ↦
    (tateEvaluationPairing_bil A φ a).symm
  simp only [tateDualityPairing_def,
    TopPairing.cup_one_one_explicitH1AddEquivContinuousCohomologyOfDiscrete _ _ hμ]
  rw [← explicitInfl2_explicitCup11 G (tateDual A).V A.V (muNRep n F).V I
    (tateDualEquiv A).toAddMonoidHom continuous_of_discreteTopology
    (TopPairing.equivariant_of_eq (tateEvaluationPairing A) _ hμ) u v]
  let P := FixedPoints.addSubgroup I (muNRep n F).V
  have : Finite (muNRep n F).V :=
    Finite.of_equiv (KummerCoeff F n) (kummerCoeffEquivMuNRep n F).toEquiv
  let eZ := unramifiedQuotientEquivZHat F
  let _ : DistribMulAction zHat.{u} P :=
    DistribMulAction.compHom P eZ.symm.toMulEquiv.toMonoidHom
  have : ContinuousSMul zHat.{u} P := MulAction.continuousSMul_compHom eZ.symm.continuous
  have : Subsingleton (H2 zHat.{u} P) := zHat.subsingleton_H2_additive
  let eH2 : H2 zHat.{u} P ≃+ H2 (G ⧸ I) P :=
    explicitMap2Equiv zHat.{u} P (G ⧸ I) P eZ (AddEquiv.refl P)
      continuous_id continuous_id fun w m ↦ by
        change eZ.symm (eZ w) • m = w • m; rw [eZ.symm_apply_apply]
  have : Subsingleton (H2 (G ⧸ I) P) := eH2.symm.toEquiv.subsingleton
  rw [Subsingleton.elim (explicitCup11 (G ⧸ I) _ _ P _ _ _ u v) 0, map_zero, map_zero, map_zero]

end UnramifiedLocalCohomology

section UnramifiedLocalDuality

attribute [local instance] TopRep.distribMulAction

-- Universe-0 `Type` is required by upstream `TauCeti.ClassFieldTheory.eulerCharacteristic_mixed`
-- and `TauCeti.ClassFieldTheory.tateDualityPairing_perfect`.
variable {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma padicValNat_card_eq_zero_of_isUnit_integer [NeZero n] (hn : IsUnit (n : 𝒪[F]))
    {M : Type*} [AddCommGroup M] [Module (ZMod n) M] [Finite M] :
    padicValNat (residueChar F) (Nat.card M) = 0 := by
  set p := residueChar F
  let _ : Fact p.Prime := fact_prime_residueChar F
  have hnot_dvd_n : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have hu : IsUnit ((p * k : ℕ) : 𝓀[F]) := by simpa using hn.map (IsLocalRing.residue 𝒪[F])
    rw [Nat.cast_mul, CharP.cast_eq_zero (R := 𝓀[F]) (p := p), zero_mul] at hu
    exact not_isUnit_zero hu
  have hnot_dvd_M : ¬ p ∣ Nat.card M := fun hdvd ↦ hnot_dvd_n <| by
    let _ : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
    exact hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (ZModModule.char_nsmul_eq_zero n x)
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnot_dvd_M

private lemma natCard_eq_of_perfect_zmod [NeZero n] {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Module (ZMod n) Y]
    (B : X → Y → ZMod n) (haddL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hperf : (∀ x, (∀ y, B x y = 0) → x = 0) ∧ ∀ φ : Y →+ ZMod n, ∃ x, ∀ y, B x y = φ y) :
    Nat.card X = Nat.card Y := by
  let Φ : X →+ Y →+ ZMod n :=
    AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (B x) (haddR x))
      fun x₁ x₂ ↦ AddMonoidHom.ext (haddL x₁ x₂)
  have hbij : Function.Bijective Φ :=
    ⟨(injective_iff_map_eq_zero Φ).2 fun x hx ↦ hperf.1 x fun y ↦ DFunLike.congr_fun hx y,
      fun ψ ↦ let ⟨x, hx⟩ := hperf.2 ψ; ⟨x, AddMonoidHom.ext hx⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective Φ hbij),
    TauCeti.natCard_addMonoidHom_zmod (fun y : Y ↦ ZModModule.char_nsmul_eq_zero n y)]

private lemma isotropic_eq_annihilator_of_card_mul [NeZero n] {X Y : Type*} [AddCommGroup X]
    [Finite X] [AddCommGroup Y] [Module (ZMod n) Y] [Finite Y]
    (B : X → Y → ZMod n) (haddL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hrep : ∀ φ : Y →+ ZMod n, ∃ x, ∀ y, B x y = φ y)
    (U : AddSubgroup X) (V : AddSubgroup Y)
    (hiso : ∀ x ∈ U, ∀ y ∈ V, B x y = 0)
    (hcard : Nat.card X = Nat.card U * Nat.card V) (x : X) :
    x ∈ U ↔ ∀ y ∈ V, B x y = 0 := by
  let resPair : X →+ (V →+ ZMod n) :=
    AddMonoidHom.mk' (fun z ↦ AddMonoidHom.mk' (fun y : V ↦ B z y.1) fun y₁ y₂ ↦ haddR z y₁.1 y₂.1)
      fun z₁ z₂ ↦ AddMonoidHom.ext fun y ↦ haddL z₁ z₂ y.1
  have hle : U ≤ resPair.ker := fun z hz ↦ AddMonoidHom.ext fun y ↦ hiso z hz y.1 y.2
  have hsurj : Function.Surjective resPair := fun ψ ↦ by
    obtain ⟨φ, hφ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_baer (Module.Baer.zmod_self n)
      (fun u : Y ↦ ZModModule.char_nsmul_eq_zero n u) V.subtype_injective ψ
    obtain ⟨z, hz⟩ := hrep φ
    exact ⟨z, AddMonoidHom.ext fun y ↦ (hz y.1).trans (DFunLike.congr_fun hφ y)⟩
  have hcard_range : Nat.card resPair.range = Nat.card V := by
    rw [AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
      TauCeti.natCard_addMonoidHom_zmod (fun y : V ↦ ZModModule.char_nsmul_eq_zero n y)]
  have hker_mul := AddSubgroup.card_ker_mul_card_range resPair
  rw [hcard_range, hcard] at hker_mul
  have heq : U = resPair.ker :=
    AddSubgroup.eq_of_le_of_card_ge hle (Nat.mul_right_cancel Nat.card_pos hker_mul).le
  rw [heq, AddMonoidHom.mem_ker]
  exact ⟨fun hx y hy ↦ DFunLike.congr_fun hx ⟨y, hy⟩,
    fun hx ↦ AddMonoidHom.ext fun y ↦ hx y.1 y.2⟩

private lemma natCard_continuousCohomology_one_tateDual_eq_mul_unramified [CharZero F] [NeZero n]
    (hn : IsUnit (n : 𝒪[F])) (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [hA : Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
      (isSmoothDiscrete_tateDual A hA.out).continuousSMul
    Nat.card (continuousCohomology 1 (tateDual A)) =
      Nat.card (unramifiedLocalH1 (tateDual A)) * Nat.card (unramifiedLocalH1 A) := by
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
    (isSmoothDiscrete_tateDual A hA.out).continuousSMul
  have hnF : IsUnit (n : F) := by simpa using hn.map (𝒪[F]).subtype
  have : Finite (continuousCohomology 2 (tateDual A)) :=
    finite_H hnF.ne_zero (tateDual A) Fact.out le_rfl
  let p := residueChar F
  let _ : Fact p.Prime := fact_prime_residueChar F
  let _ : FinitePadicExtension F p := finitePadicExtensionOfCharZero F p
  have hec := eulerCharacteristic_mixed p F n (NeZero.ne n) (tateDual A) inferInstance
  have h20 : Nat.card (continuousCohomology 0 A) =
      Nat.card (continuousCohomology 2 (tateDual A)) :=
    natCard_eq_of_perfect_zmod (fun y x ↦ tateDualityPairing A tr 2 0 rfl x y)
      (fun y₁ y₂ x ↦ tateDualityPairing_add_right A tr 2 0 rfl x y₁ y₂)
      (fun y x₁ x₂ ↦ tateDualityPairing_add_left A tr 2 0 rfl x₁ x₂ y)
      (tateDualityPairing_flip_perfect hnF A tr 2 0 rfl)
  rw [padicValNat_card_eq_zero_of_isUnit_integer hn, mul_zero, pow_zero, mul_one, ← h20,
    ← natCard_unramifiedLocalH1_eq_h0 (tateDual A),
    ← natCard_unramifiedLocalH1_eq_h0 A] at hec
  exact hec

/-- **Tate–Milne unramified local Lagrangian duality (dual side).** -/
theorem mem_unramifiedLocalH1_tateDual_iff_forall_pairing_eq_zero [CharZero F] [NeZero n]
    (hn : IsUnit (n : 𝒪[F])) (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [hA : Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
      (isSmoothDiscrete_tateDual A hA.out).continuousSMul
    ∀ x : continuousCohomology 1 (tateDual A),
      x ∈ unramifiedLocalH1 (tateDual A) ↔
        ∀ y ∈ unramifiedLocalH1 A, tateDualityPairing A tr 1 1 rfl x y = 0 := by
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
    (isSmoothDiscrete_tateDual A hA.out).continuousSMul
  have hnF : IsUnit (n : F) := by simpa using hn.map (𝒪[F]).subtype
  have : Finite (continuousCohomology 1 A) := finite_H hnF.ne_zero A Fact.out (by omega)
  have : Finite (continuousCohomology 1 (tateDual A)) :=
    finite_H hnF.ne_zero (tateDual A) Fact.out (by omega)
  exact isotropic_eq_annihilator_of_card_mul (tateDualityPairing A tr 1 1 rfl)
    (tateDualityPairing_add_left A tr 1 1 rfl) (tateDualityPairing_add_right A tr 1 1 rfl)
    (tateDualityPairing_perfect hnF A tr 1 1 rfl).2
    (unramifiedLocalH1 (tateDual A)).toAddSubgroup (unramifiedLocalH1 A).toAddSubgroup
    (fun _ hx _ hy ↦ tateDualityPairing_unramifiedLocalH1_eq_zero A tr hx hy)
    (natCard_continuousCohomology_one_tateDual_eq_mul_unramified hn A tr)

/-- **Tate–Milne unramified local Lagrangian duality (primal side).** -/
theorem mem_unramifiedLocalH1_iff_forall_pairing_eq_zero [CharZero F] [NeZero n]
    (hn : IsUnit (n : 𝒪[F])) (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [hA : Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
    let _ : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
      (isSmoothDiscrete_tateDual A hA.out).continuousSMul
    ∀ y : continuousCohomology 1 A,
      y ∈ unramifiedLocalH1 A ↔
        ∀ x ∈ unramifiedLocalH1 (tateDual A), tateDualityPairing A tr 1 1 rfl x y = 0 := by
  have : ContinuousSMul (Field.absoluteGaloisGroup F) A.V := hA.out.continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup F) (tateDual A).V :=
    (isSmoothDiscrete_tateDual A hA.out).continuousSMul
  have hnF : IsUnit (n : F) := by simpa using hn.map (𝒪[F]).subtype
  have : Finite (continuousCohomology 1 A) := finite_H hnF.ne_zero A Fact.out (by omega)
  have : Finite (continuousCohomology 1 (tateDual A)) :=
    finite_H hnF.ne_zero (tateDual A) Fact.out (by omega)
  have hcard1 : Nat.card (continuousCohomology 1 A) =
      Nat.card (unramifiedLocalH1 A) * Nat.card (unramifiedLocalH1 (tateDual A)) :=
    (natCard_eq_of_perfect_zmod (fun b a ↦ tateDualityPairing A tr 1 1 rfl a b)
      (fun b₁ b₂ a ↦ tateDualityPairing_add_right A tr 1 1 rfl a b₁ b₂)
      (fun b a₁ a₂ ↦ tateDualityPairing_add_left A tr 1 1 rfl a₁ a₂ b)
      (tateDualityPairing_flip_perfect hnF A tr 1 1 rfl)).trans
      ((natCard_continuousCohomology_one_tateDual_eq_mul_unramified hn A tr).trans (mul_comm _ _))
  exact isotropic_eq_annihilator_of_card_mul (fun y x ↦ tateDualityPairing A tr 1 1 rfl x y)
    (fun y₁ y₂ x ↦ tateDualityPairing_add_right A tr 1 1 rfl x y₁ y₂)
    (fun y x₁ x₂ ↦ tateDualityPairing_add_left A tr 1 1 rfl x₁ x₂ y)
    (tateDualityPairing_flip_perfect hnF A tr 1 1 rfl).2
    (unramifiedLocalH1 A).toAddSubgroup (unramifiedLocalH1 (tateDual A)).toAddSubgroup
    (fun _ hy _ hx ↦ tateDualityPairing_unramifiedLocalH1_eq_zero A tr hx hy) hcard1

end UnramifiedLocalDuality

section DyadicSharpness

open ContCohomology IsNonarchimedeanLocalField

local instance instFactPrimeTwoGaloisDuality : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactOneLtTwoGaloisDuality : Fact (1 < 2) := ⟨one_lt_two⟩

/-- **Dyadic sharpness of `n ∈ 𝒪[F]ˣ` in Tate–Milne unramified duality.** Over `F = ℚ_[2]` with
`n = 2` and `A = trivialFp 2 (Field.absoluteGaloisGroup ℚ_[2])`, `n` is not a unit in `𝒪[ℚ_[2]]`,
`A` is unramified, and there exists a ramified class in `H¹(G_{ℚ_[2]}, A')` annihilating all of
`H¹_ur(G_{ℚ_[2]}, A)`. -/
theorem unramifiedLocalH1_ne_orthogonal_padic_two
    (tr : continuousCohomology 2 (muNRep 2 ℚ_[2]) ≃+ ZMod 2) :
    let A : GalRep 2 ℚ_[2] := trivialFp 2 (Field.absoluteGaloisGroup ℚ_[2])
    let hsm : IsSmoothDiscrete (ZMod 2) A :=
      isSmoothDiscrete_trivialFp 2 (Field.absoluteGaloisGroup ℚ_[2])
    let _ : Fact (IsSmoothDiscrete (ZMod 2) A) := ⟨hsm⟩
    let _ : DistribMulAction (Field.absoluteGaloisGroup ℚ_[2]) A.V := A.distribMulAction
    let _ : DistribMulAction (Field.absoluteGaloisGroup ℚ_[2]) (tateDual A).V :=
      (tateDual A).distribMulAction
    let _ : ContinuousSMul (Field.absoluteGaloisGroup ℚ_[2]) A.V := hsm.continuousSMul
    let _ : ContinuousSMul (Field.absoluteGaloisGroup ℚ_[2]) (tateDual A).V :=
      (isSmoothDiscrete_tateDual A hsm).continuousSMul
    ¬ IsUnit ((2 : ℕ) : 𝒪[ℚ_[2]]) ∧
      IsUnramifiedGalRep A ∧
      ∃ x : continuousCohomology 1 (tateDual A),
        (∀ y ∈ unramifiedLocalH1 A, tateDualityPairing A tr 1 1 rfl x y = 0) ∧
        x ∉ unramifiedLocalH1 (tateDual A) := by
  intro A hsm _ _ _ _ _
  have : Fact (IsSmoothDiscrete (ZMod 2) A) := ⟨hsm⟩
  let _ : DistribMulAction (Field.absoluteGaloisGroup ℚ_[2]) A.V := A.distribMulAction
  let _ : DistribMulAction (Field.absoluteGaloisGroup ℚ_[2]) (tateDual A).V :=
    (tateDual A).distribMulAction
  have : ContinuousSMul (Field.absoluteGaloisGroup ℚ_[2]) A.V := hsm.continuousSMul
  have : ContinuousSMul (Field.absoluteGaloisGroup ℚ_[2]) (tateDual A).V :=
    (isSmoothDiscrete_tateDual A hsm).continuousSMul
  refine ⟨?_, fun _ _ _ ↦ trivialFp_ρ_apply_apply _ _ _ _, ?_⟩
  · intro hu
    have hmem : ((2 : ℕ) : 𝒪[ℚ_[2]]) ∈ 𝓂[ℚ_[2]] := by
      have : CharP 𝓀[ℚ_[2]] 2 := charP_residueField ℚ_[2] 2
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu
  · by_contra hall
    push Not at hall
    have : Nontrivial ℚ_[2] := DivisionRing.toNontrivial
    have h2ne0_nat : (2 : ℕ) ≠ 0 := by decide
    have hzeta : IsPrimitiveRoot (-1 : ℚ_[2]) 2 := IsPrimitiveRoot.neg_one 0 h2ne0_nat.symm
    have h2ne0 : ((2 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr h2ne0_nat
    have h2F : IsUnit ((2 : ℕ) : ℚ_[2]) := Ne.isUnit h2ne0
    have : Finite (continuousCohomology 1 A) := finite_H h2ne0 A Fact.out (by omega)
    have : Finite (continuousCohomology 1 (tateDual A)) :=
      finite_H h2ne0 (tateDual A) Fact.out (by omega)
    have : Finite (continuousCohomology 2 A) := finite_H h2ne0 A Fact.out le_rfl
    have hcard0A : Nat.card (continuousCohomology 0 A) = 2 := by
      let eInv : A.ρ.invariants ≃ ZMod 2 :=
        { toFun := fun x ↦ trivialFpEquiv 2 (Field.absoluteGaloisGroup ℚ_[2]) x.1
          invFun := fun z ↦ ⟨(trivialFpEquiv 2 (Field.absoluteGaloisGroup ℚ_[2])).symm z,
            fun g ↦ trivialFp_ρ_apply_apply _ _ g _⟩
          left_inv := fun x ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ x.1)
          right_inv := fun z ↦ LinearEquiv.apply_symm_apply _ z }
      rw [Nat.card_congr ((ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.toEquiv.trans
        eInv)]
      exact Nat.card_zmod 2
    have hcard2A : Nat.card (continuousCohomology 2 A) = 2 := by
      let _ : Module.Finite (ZMod 2) (cohomFp 2 (Field.absoluteGaloisGroup ℚ_[2]) 2) :=
        Module.Finite.of_finite
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := cohomFp 2 (Field.absoluteGaloisGroup ℚ_[2]) 2),
        finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot hzeta, Nat.card_zmod, pow_one]
    have hcard1A : Nat.card (continuousCohomology 1 A) = 8 := by
      let _ : Module.Finite (ZMod 2) (cohomFp 2 (Field.absoluteGaloisGroup ℚ_[2]) 1) :=
        Module.Finite.of_finite
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := cohomFp 2 (Field.absoluteGaloisGroup ℚ_[2]) 1),
        finrank_cohomFp_one_absoluteGaloisGroup_of_exists_isPrimitiveRoot 2 ℚ_[2] ⟨-1, hzeta⟩,
        CommSemiring.finrank_self, Nat.card_zmod]
      norm_num
    have hcard1Dual : Nat.card (continuousCohomology 1 (tateDual A)) = 8 :=
      (natCard_eq_of_perfect_zmod (fun a b ↦ tateDualityPairing A tr 1 1 rfl a b)
        (fun a₁ a₂ b ↦ tateDualityPairing_add_left A tr 1 1 rfl a₁ a₂ b)
        (fun a b₁ b₂ ↦ tateDualityPairing_add_right A tr 1 1 rfl a b₁ b₂)
        (tateDualityPairing_perfect h2F A tr 1 1 rfl)).trans hcard1A
    have hurA : Nat.card (unramifiedLocalH1 A) = 2 :=
      (natCard_unramifiedLocalH1_eq_h0 A).trans hcard0A
    have hurDual : Nat.card (unramifiedLocalH1 (tateDual A)) = 2 :=
      (natCard_unramifiedLocalH1_eq_h0 (tateDual A)).trans
        ((natCard_continuousCohomology_two_eq_zero_tateDual h2F A).symm.trans hcard2A)
    let resPair : continuousCohomology 1 (tateDual A) →+ (unramifiedLocalH1 A →+ ZMod 2) :=
      AddMonoidHom.mk' (fun z ↦ AddMonoidHom.mk'
        (fun y : unramifiedLocalH1 A ↦ tateDualityPairing A tr 1 1 rfl z y.1)
        fun y₁ y₂ ↦ tateDualityPairing_add_right A tr 1 1 rfl z y₁.1 y₂.1)
        fun z₁ z₂ ↦ AddMonoidHom.ext fun y ↦ tateDualityPairing_add_left A tr 1 1 rfl z₁ z₂ y.1
    have hker_le : resPair.ker ≤ (unramifiedLocalH1 (tateDual A)).toAddSubgroup := fun z hz ↦ by
      rw [Submodule.mem_toAddSubgroup]
      exact hall z fun y hy ↦ DFunLike.congr_fun hz ⟨y, hy⟩
    have hker_card : Nat.card resPair.ker ≤ 2 :=
      (Nat.card_mono (Set.toFinite _) hker_le).trans_eq hurDual
    have hrange_card : Nat.card resPair.range ≤ 2 := by
      have hcod : Nat.card (unramifiedLocalH1 A →+ ZMod 2) = 2 :=
        (TauCeti.natCard_addMonoidHom_zmod
          (fun y : unramifiedLocalH1 A ↦ ZModModule.char_nsmul_eq_zero 2 y)).trans hurA
      have : Finite (unramifiedLocalH1 A →+ ZMod 2) := Nat.finite_of_card_ne_zero (by omega)
      exact (Nat.card_mono (Set.toFinite _) (Set.subset_univ (resPair.range : Set _))).trans_eq
        (Nat.card_univ.trans hcod)
    have hmul := AddSubgroup.card_ker_mul_card_range resPair
    have hle4 : Nat.card resPair.ker * Nat.card resPair.range ≤ 2 * 2 :=
      Nat.mul_le_mul hker_card hrange_card
    omega

end DyadicSharpness

/-! ### 2. Local and global Tate–Nakayama theorem for algebraic tori & Pontryagin duality -/

section ContragredientPontryagin

private lemma exists_character_extension {A : Type*} [AddCommGroup A] (S : AddSubgroup A)
    (θ : CharacterModule S) : ∃ χ : CharacterModule A, ∀ y : S, χ y.1 = θ y := by
  let i : S →ₗ[ℤ] A := S.subtype.toIntLinearMap
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective i S.subtype_injective θ
  exact ⟨χ, fun y ↦ DFunLike.congr_fun hχ y⟩

private def addEquivOfModuleIso {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  map_add' x y := map_add e.hom.hom x y

/-- The **contragredient integral lattice** `X^* = Hom_ℤ(X_*, ℤ)` of a `ℤ[G]`-module `X_*`, with
contragredient `G`-action `(g • φ)(x) = φ(g⁻¹ • x)`. -/
@[expose] def contragredientLattice {G : Type*} [Group G] (X : Rep ℤ G) : Rep ℤ G :=
  Rep.of
    { toFun := fun g ↦
        { toFun := fun φ : X.V →ₗ[ℤ] ℤ ↦ φ.comp (X.ρ g⁻¹)
          map_add' := fun φ ψ ↦ LinearMap.ext fun x ↦ by
            change (φ + ψ) (X.ρ g⁻¹ x) = φ (X.ρ g⁻¹ x) + ψ (X.ρ g⁻¹ x); rfl
          map_smul' := fun r φ ↦ LinearMap.ext fun x ↦ by
            change (r • φ) (X.ρ g⁻¹ x) = r • φ (X.ρ g⁻¹ x); rfl }
      map_one' := LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
        change φ (X.ρ 1⁻¹ x) = φ x; simp
      map_mul' := fun g h ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
        change φ (X.ρ (g * h)⁻¹ x) = φ (X.ρ h⁻¹ (X.ρ g⁻¹ x))
        rw [mul_inv_rev, map_mul]; rfl }

-- Universe-0 `Type` and `[Fintype G]` are required by upstream `TauCeti.TateCohomology` and
-- `TauCeti.ClassFieldTheory` class-formation APIs below.
variable {G : Type} [Group G] [Fintype G]
private lemma map_int_smul_of_add {M N : Type*} [AddCommGroup M] {mM : Module ℤ M} [AddCommGroup N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (r : ℤ) (x : M) :
    f (@HSMul.hSMul ℤ M M (@instHSMul ℤ M mM.toSMul) r x) = r • f x :=
  (congrArg f (@int_smul_eq_zsmul M _ mM r x)).trans (map_zsmul f r x)

private def intLinearOfRat {V : Type*} [AddCommGroup V] [Module ℤ V] (q : V →ₗ[ℤ] ℚ)
    (hq : ∀ x, ∃ m : ℤ, (m : ℚ) = q x) : V →ₗ[ℤ] ℤ where
  toFun x := (hq x).choose
  map_add' x y := Int.cast_injective (α := ℚ) <| by
    simp only [Int.cast_add]
    rw [(hq (x + y)).choose_spec, (hq x).choose_spec, (hq y).choose_spec, map_add]
  map_smul' r x := Int.cast_injective (α := ℚ) <| by
    simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul]
    rw [(hq _).choose_spec, (hq x).choose_spec, q.map_smul, zsmul_eq_mul]

/-- Pontryagin duality `CharacterModule (Ĥ⁻¹(G, X)) ≃+ H¹(G, X^*)` for a finitely generated free
`ℤ[G]`-lattice `X`. -/
def characterModuleHNegOneEquivH1Contragredient (X : Rep ℤ G) [Module.Free ℤ X.V]
    [Module.Finite ℤ X.V] :
    CharacterModule (tateCohomology X (-1)) ≃+ groupCohomology (contragredientLattice X) 1 := by
  have hcardG_ne : (Fintype.card G : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  let K := LinearMap.ker X.ρ.norm
  let I := Representation.Coinvariants.ker X.ρ
  have hnorm_smul (g : G) (x : X.V) : X.ρ.norm (X.ρ g x) = X.ρ.norm x :=
    X.ρ.norm_self_apply g x
  have hIK : I ≤ K := Submodule.span_le.mpr <| by
    rintro _ ⟨⟨g, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hnorm_smul, sub_self]
  let Q := K ⧸ I.submoduleOf K
  let evalCoc (c : groupCohomology.cocycles₁ (contragredientLattice X)) (h : G) : X.V →ₗ[ℤ] ℤ :=
    c.1 h
  let qAvg (c : groupCohomology.cocycles₁ (contragredientLattice X)) : X.V →ₗ[ℤ] ℚ :=
    { toFun := fun x ↦ (Fintype.card G : ℚ)⁻¹ * ∑ h : G, (evalCoc c h (X.ρ h x) : ℚ)
      map_add' := fun x y ↦ by simp only [map_add, Int.cast_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, zsmul_eq_mul, mul_left_comm]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [map_int_smul_of_add (mM := X.hV2) (X.ρ h) r x,
          map_int_smul_of_add (mM := AddCommGroup.toIntModule _) (evalCoc c h) r _,
          zsmul_eq_mul, Int.cast_mul, Int.cast_id] }
  have hqAvg_diff (c : groupCohomology.cocycles₁ (contragredientLattice X)) (g : G) (x : X.V) :
      qAvg c (X.ρ g⁻¹ x) - qAvg c x = (evalCoc c g x : ℚ) := by
    have hc := (groupCohomology.mem_cocycles₁_iff c.1).mp c.2
    have hsum : ∑ h : G, (evalCoc c h (X.ρ h (X.ρ g⁻¹ x)) : ℚ) =
        ∑ u : G, ((evalCoc c u (X.ρ u x) : ℚ) + (evalCoc c g x : ℚ)) := by
      refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h ↦ ?_
      have hmul := LinearMap.congr_fun (hc (h * g⁻¹) g) (X.ρ h (X.ρ g⁻¹ x))
      change evalCoc c (h * g⁻¹ * g) (X.ρ h (X.ρ g⁻¹ x)) =
        evalCoc c g (X.ρ (h * g⁻¹)⁻¹ (X.ρ h (X.ρ g⁻¹ x))) +
          evalCoc c (h * g⁻¹) (X.ρ h (X.ρ g⁻¹ x)) at hmul
      have hcancel : X.ρ (h * g⁻¹)⁻¹ (X.ρ h (X.ρ g⁻¹ x)) = x := by
        have hg1 : (h * g⁻¹)⁻¹ * (h * g⁻¹) = 1 := inv_mul_cancel (h * g⁻¹)
        calc X.ρ (h * g⁻¹)⁻¹ (X.ρ h (X.ρ g⁻¹ x))
            = (X.ρ ((h * g⁻¹)⁻¹ * (h * g⁻¹))) x := by rw [map_mul, map_mul]; rfl
          _ = x := by rw [hg1, map_one]; rfl
      have hrhs_eq : X.ρ (h * g⁻¹) x = X.ρ h (X.ρ g⁻¹ x) := by rw [map_mul]; rfl
      rw [inv_mul_cancel_right, hcancel, ← hrhs_eq, add_comm] at hmul
      change (evalCoc c h (X.ρ h (X.ρ g⁻¹ x)) : ℚ) =
        (evalCoc c (h * g⁻¹) (X.ρ (h * g⁻¹) x) : ℚ) + (evalCoc c g x : ℚ)
      rw [hrhs_eq] at hmul ⊢
      exact_mod_cast hmul
    change (Fintype.card G : ℚ)⁻¹ * ∑ h : G, (evalCoc c h (X.ρ h (X.ρ g⁻¹ x)) : ℚ) -
      (Fintype.card G : ℚ)⁻¹ * ∑ h : G, (evalCoc c h (X.ρ h x) : ℚ) = _
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcardG_ne]; ring
  let qPi : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  have hqPi_zero {r : ℚ} : qPi r = 0 ↔ ∃ m : ℤ, (m : ℚ) = r := by
    change QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℚ)) r = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    simp
  let cocycleToCharQ : groupCohomology.cocycles₁ (contragredientLattice X) →+ CharacterModule Q :=
    { toFun := fun c ↦ QuotientAddGroup.lift (I.submoduleOf K).toAddSubgroup
        (qPi.comp ((qAvg c).toAddMonoidHom.comp K.subtype.toAddMonoidHom))
        fun y hy ↦ by
          have hyI : (y : X.V) ∈ I := hy
          refine Submodule.span_induction (p := fun z _ ↦ qPi (qAvg c z) = 0)
            (fun z hz ↦ ?_) (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
            (fun n z _ hz ↦ by
              rw [map_int_smul_of_add (mM := X.hV2) (qAvg c) n z, map_zsmul, hz, zsmul_zero]) hyI
          obtain ⟨⟨g, x⟩, rfl⟩ := hz
          have hd := hqAvg_diff c g⁻¹ x
          rw [inv_inv] at hd
          rw [map_sub, hd]
          exact hqPi_zero.mpr ⟨evalCoc c g⁻¹ x, rfl⟩
      map_zero' := AddMonoidHom.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        have h0 : qAvg 0 y.1 = 0 := by
          change (Fintype.card G : ℚ)⁻¹ * ∑ h : G, (((0 : X.V →ₗ[ℤ] ℤ) (X.ρ h y.1) : ℤ) : ℚ) = 0
          simp
        change qPi (qAvg 0 y.1) = 0
        rw [h0, map_zero]
      map_add' := fun c₁ c₂ ↦ AddMonoidHom.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        change qPi (qAvg (c₁ + c₂) y.1) = qPi (qAvg c₁ y.1) + qPi (qAvg c₂ y.1)
        rw [← map_add]; congr 1
        change (Fintype.card G : ℚ)⁻¹ *
          ∑ h : G, (((evalCoc c₁ h + evalCoc c₂ h) (X.ρ h y.1) : ℤ) : ℚ) = _
        simp only [LinearMap.add_apply, Int.cast_add, Finset.sum_add_distrib, mul_add]; rfl }
  let b := Module.Free.chooseBasis ℤ X.V
  have hlift (χ : CharacterModule X.V) : ∃ f : X.V →ₗ[ℤ] ℚ, ∀ x : X.V, qPi (f x) = χ x := by
    have hqPi_surj : Function.Surjective qPi := QuotientAddGroup.mk'_surjective _
    choose q hq using fun i ↦ hqPi_surj (χ (b i))
    refine ⟨b.constr ℤ q, fun x ↦ ?_⟩
    rw [← b.linearCombination_repr x]
    refine Finsupp.induction_linear (b.repr x) (by simp)
      (fun u v hu hv ↦ by rw [map_add, map_add, map_add, map_add, hu, hv]) fun i a ↦ ?_
    rw [Finsupp.linearCombination_single, map_int_smul_of_add (mM := X.hV2) (b.constr ℤ q) a (b i),
      b.constr_basis, map_zsmul, hq i, map_int_smul_of_add (mM := X.hV2) χ a (b i)]
  have hsurj : Function.Surjective cocycleToCharQ := fun θ ↦ by
    obtain ⟨χ, hχK⟩ := exists_character_extension K.toAddSubgroup
      (θ.comp (QuotientAddGroup.mk' (I.submoduleOf K).toAddSubgroup))
    have hχ_inv (g : G) (x : X.V) : χ (X.ρ g⁻¹ x) = χ x := by
      have hmemI : X.ρ g⁻¹ x - x ∈ I := Representation.Coinvariants.sub_mem_ker g⁻¹ x
      have hq := hχK ⟨X.ρ g⁻¹ x - x, hIK hmemI⟩
      change _ = θ (QuotientAddGroup.mk (s := (I.submoduleOf K).toAddSubgroup)
        ⟨X.ρ g⁻¹ x - x, hIK hmemI⟩) at hq
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hmemI] at hq
      change χ (X.ρ g⁻¹ x - x) = θ 0 at hq
      rw [map_zero] at hq
      exact sub_eq_zero.mp ((map_sub χ _ _).symm.trans hq)
    obtain ⟨f, hf⟩ := hlift χ
    have hint (g : G) (x : X.V) : ∃ m : ℤ, (m : ℚ) = (f.comp (X.ρ g⁻¹) - f) x :=
      hqPi_zero.mp (by rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hf, hf, hχ_inv,
        sub_self])
    let cLin : G → (X.V →ₗ[ℤ] ℤ) := fun g ↦ intLinearOfRat (f.comp (X.ρ g⁻¹) - f) (hint g)
    let cFun : G → (contragredientLattice X).V := cLin
    have hc_spec (g : G) (x : X.V) : ((cLin g x : ℤ) : ℚ) = f (X.ρ g⁻¹ x) - f x :=
      (hint g x).choose_spec
    have hc : cFun ∈ groupCohomology.cocycles₁ (contragredientLattice X) := by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g h; refine LinearMap.ext fun x ↦ Int.cast_injective (α := ℚ) ?_
      change ((cLin (g * h) x : ℤ) : ℚ) = ((cLin h (X.ρ g⁻¹ x) + cLin g x : ℤ) : ℚ)
      rw [Int.cast_add, hc_spec, hc_spec, hc_spec]
      have hmul : X.ρ (g * h)⁻¹ x = X.ρ h⁻¹ (X.ρ g⁻¹ x) := by rw [mul_inv_rev, map_mul]; rfl
      rw [hmul]; ring
    refine ⟨⟨cFun, hc⟩, AddMonoidHom.ext fun q₀ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₀
    have hyθ : θ (QuotientAddGroup.mk y) = χ y.1 := (hχK y).symm
    change qPi (qAvg ⟨cFun, hc⟩ y.1) = θ (QuotientAddGroup.mk y)
    rw [hyθ, ← hf y.1]
    congr 1
    have hnorm0 : ∑ h : G, f (X.ρ h y.1) = 0 := by
      have hy0 : X.ρ.norm y.1 = 0 := y.2
      simpa [Representation.norm, map_sum] using congrArg f hy0
    have hc_inv (h : G) : f (X.ρ h⁻¹ (X.ρ h y.1)) = f y.1 := by
      congr 1; calc X.ρ h⁻¹ (X.ρ h y.1) = X.ρ (h⁻¹ * h) y.1 := by rw [map_mul]; rfl
        _ = y.1 := by rw [inv_mul_cancel, map_one]; rfl
    simp only [qAvg, evalCoc, LinearMap.coe_mk, AddHom.coe_mk, cFun, hc_spec, hc_inv,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnorm0, sub_zero]
    field_simp [hcardG_ne]
  let h1Pi : groupCohomology.cocycles₁ (contragredientLattice X) →+
      groupCohomology (contragredientLattice X) 1 :=
    (groupCohomology.H1π (contragredientLattice X)).hom.toAddMonoidHom
  have hker : cocycleToCharQ.ker = h1Pi.ker := by
    ext c
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    change cocycleToCharQ c = 0 ↔ groupCohomology.H1π (contragredientLattice X) c = 0
    rw [groupCohomology.H1π_eq_zero_iff]
    constructor
    · intro h0
      have hvan (y : K) : qPi (qAvg c y.1) = 0 :=
        DFunLike.congr_fun h0 (QuotientAddGroup.mk y)
      let normAdd : X.V →+ (LinearMap.range X.ρ.norm).toAddSubgroup :=
        AddMonoidHom.codRestrict X.ρ.norm.toAddMonoidHom _ fun x ↦ LinearMap.mem_range_self _ x
      have hsurj_norm : Function.Surjective normAdd := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
      have hker_norm : K.toAddSubgroup = normAdd.ker := by
        ext x
        rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, AddMonoidHom.mem_ker, Subtype.ext_iff]
        rfl
      let eRange : (X.V ⧸ K.toAddSubgroup) ≃+ (LinearMap.range X.ρ.norm).toAddSubgroup :=
        QuotientAddGroup.liftEquiv K.toAddSubgroup hsurj_norm hker_norm
      let θQ : CharacterModule (X.V ⧸ K.toAddSubgroup) :=
        QuotientAddGroup.lift K.toAddSubgroup (qPi.comp (qAvg c).toAddMonoidHom)
          fun x hx ↦ hvan ⟨x, hx⟩
      obtain ⟨ψ, hψ⟩ := exists_character_extension (LinearMap.range X.ρ.norm).toAddSubgroup
        (θQ.comp eRange.symm.toAddMonoidHom)
      obtain ⟨h, hh⟩ := hlift ψ
      let qLin : X.V →ₗ[ℤ] ℚ := qAvg c - h.comp X.ρ.norm
      have hq_int (x : X.V) : ∃ m : ℤ, (m : ℚ) = qLin x := by
        have hx := hψ ⟨X.ρ.norm x, LinearMap.mem_range_self _ x⟩
        have he : eRange.symm ⟨X.ρ.norm x, LinearMap.mem_range_self _ x⟩ =
            QuotientAddGroup.mk x := by
          apply eRange.injective
          rw [eRange.apply_symm_apply]
          exact (QuotientAddGroup.liftEquiv_mk K.toAddSubgroup hsurj_norm hker_norm x).symm
        change ψ (X.ρ.norm x) = θQ (eRange.symm ⟨X.ρ.norm x, _⟩) at hx
        rw [he] at hx
        have hθx : θQ (QuotientAddGroup.mk x) = qPi (qAvg c x) := rfl
        rw [hθx] at hx
        exact hqPi_zero.mp (by rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
          hh (X.ρ.norm x), hx, sub_self])
      let φLin : X.V →ₗ[ℤ] ℤ := intLinearOfRat qLin hq_int
      let φ : (contragredientLattice X).V := φLin
      have hφ (x : X.V) : ((φLin x : ℤ) : ℚ) = qAvg c x - h (X.ρ.norm x) := (hq_int x).choose_spec
      refine ⟨φ, funext fun g ↦ LinearMap.ext fun x ↦ Int.cast_injective (α := ℚ) ?_⟩
      let dφ : X.V →ₗ[ℤ] ℤ := (groupCohomology.d₀₁ (contragredientLattice X)).hom φ g
      change (dφ x : ℚ) = (evalCoc c g x : ℚ)
      have hdφ : dφ = φLin.comp (X.ρ g⁻¹) - φLin := by
        change (groupCohomology.d₀₁ (contragredientLattice X)).hom φ g = _
        rw [groupCohomology.d₀₁_hom_apply]; rfl
      rw [hdφ, LinearMap.sub_apply, LinearMap.comp_apply, Int.cast_sub, hφ, hφ, hnorm_smul,
        sub_sub_sub_cancel_right]
      exact hqAvg_diff c g x
    · rintro ⟨φ₀, hφ⟩
      let φ : X.V →ₗ[ℤ] ℤ := φ₀
      refine AddMonoidHom.ext fun q₀ ↦ ?_
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₀
      change qPi (qAvg c y.1) = 0
      have hcφ (h : G) : evalCoc c h (X.ρ h y.1) = φ y.1 - φ (X.ρ h y.1) := by
        have hd : ((groupCohomology.d₀₁ (contragredientLattice X)).hom φ₀ h : X.V →ₗ[ℤ] ℤ) =
            evalCoc c h := congrFun hφ h
        have hd' := LinearMap.congr_fun hd (X.ρ h y.1)
        have hinv : X.ρ h⁻¹ (X.ρ h y.1) = y.1 := by
          calc X.ρ h⁻¹ (X.ρ h y.1) = X.ρ (h⁻¹ * h) y.1 := by rw [map_mul]; rfl
            _ = y.1 := by rw [inv_mul_cancel, map_one]; rfl
        rw [← hd', groupCohomology.d₀₁_hom_apply]
        change φ (X.ρ h⁻¹ (X.ρ h y.1)) - φ (X.ρ h y.1) = φ y.1 - φ (X.ρ h y.1)
        rw [hinv]
      have hnorm0 : ∑ h : G, (φ (X.ρ h y.1) : ℚ) = 0 := by
        have hy0 : X.ρ.norm y.1 = 0 := y.2
        simpa [Representation.norm, map_sum] using congrArg (fun m : ℤ ↦ (m : ℚ)) (congrArg φ hy0)
      have hq : qAvg c y.1 = (φ y.1 : ℚ) := by
        simp only [qAvg, LinearMap.coe_mk, AddHom.coe_mk, hcφ, Int.cast_sub,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hnorm0, sub_zero]
        field_simp [hcardG_ne]
      rw [hq]
      exact hqPi_zero.mpr ⟨φ y.1, rfl⟩
  let eH1 := QuotientAddGroup.liftEquiv h1Pi.ker
    (fun z ↦ groupCohomology.H1_induction_on z fun c ↦ ⟨c, rfl⟩) rfl
  let eChar := QuotientAddGroup.liftEquiv h1Pi.ker hsurj hker.symm
  let eQ : tateCohomology X (-1) ≃+ Q := addEquivOfModuleIso (HNegOneIsoNormKernelQuotient X)
  exact (AddEquiv.addMonoidHomCongrLeft eQ).trans (eChar.symm.trans eH1)

end ContragredientPontryagin

section TateNakayamaTori

section GeneralClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F) (L : NormalLayer G)

private def layerSubIso (H : Subgroup L.Gal) (k : ℕ) :
    (L.subgroupLayer H).H F k ≅ groupCohomology (Rep.res H.subtype (L.rep F)) k :=
  groupCohomology.mapIso (L.subgroupGalEquiv H)
    (Representation.equivOfIso ((L.subgroupRestriction H).repIso F)).toLinearEquiv
    (fun γ ↦ LinearMap.ext fun x ↦
      (L.isIntertwiningMap_repIso_subgroupLayer F H).isIntertwining γ x) k

private lemma subgroupRes_layerSubIso_fundamentalClass (S : Subgroup L.Gal) :
    (layerSubIso L S 2).hom
      ((L.subgroupRestriction S).cohomologyRes F 2 (cf.fundamentalClass L)) =
      groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (L.rep F))) 2
        (cf.fundamentalClass L) := by
  let eC := (Representation.equivOfIso ((L.subgroupRestriction S).repIso F)).toLinearEquiv
  let fHom : Rep.res (L.subgroupGalEquiv S).symm.toMonoidHom ((L.subgroupLayer S).rep F) ⟶
      Rep.res S.subtype (L.rep F) :=
    Rep.ofHom ⟨eC.toLinearMap, fun h ↦ LinearMap.ext fun x ↦ by
      have hi := (L.isIntertwiningMap_repIso_subgroupLayer F S).isIntertwining
        ((L.subgroupGalEquiv S).symm h) x
      change eC (((L.subgroupLayer S).rep F).ρ ((L.subgroupGalEquiv S).symm h) x) =
        (L.rep F).ρ (S.subtype h) (eC x)
      have hhi : eC (((L.subgroupLayer S).rep F).ρ ((L.subgroupGalEquiv S).symm h) x) =
          (L.rep F).ρ (S.subtype (L.subgroupGalEquiv S ((L.subgroupGalEquiv S).symm h))) (eC x) :=
        hi
      have heq : L.subgroupGalEquiv S ((L.subgroupGalEquiv S).symm h) = h :=
        (L.subgroupGalEquiv S).apply_symm_apply h
      rwa [heq] at hhi⟩
  have h1 : (layerSubIso L S 2).hom =
      groupCohomology.map (L.subgroupGalEquiv S).symm.toMonoidHom fHom 2 :=
    groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2
  rw [h1, LayerRestriction.cohomologyRes_def]
  have hcomp := ConcreteCategory.congr_hom
    (groupCohomology.map_comp (L.subgroupRestriction S).galHom
      (L.subgroupGalEquiv S).symm.toMonoidHom ((L.subgroupRestriction S).repIso F).inv fHom 2)
    (cf.fundamentalClass L)
  refine hcomp.symm.trans ?_
  have hgal : (L.subgroupRestriction S).galHom.comp (L.subgroupGalEquiv S).symm.toMonoidHom =
      S.subtype := by
    ext h
    rw [MonoidHom.comp_apply, L.galHom_subgroupRestriction, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    exact congrArg Subtype.val ((L.subgroupGalEquiv S).apply_symm_apply h)
  exact ConcreteCategory.congr_hom (groupCohomology.map_congr hgal (LinearMap.ext fun x ↦ by
    change eC (((L.subgroupRestriction S).repIso F).inv.hom x) = x
    exact ((L.subgroupRestriction S).repIso F).inv_hom_id_apply x) 2) (cf.fundamentalClass L)

/-- **Class-formation Tate–Nakayama theorem along a group-and-coefficient identification.** -/
theorem cup_bijective_of_classFormation_equiv {Γ : Type} [Group Γ] [Fintype Γ]
    (e : L.Gal ≃* Γ) (C : Rep ℤ Γ) (eC : (L.rep F).V ≃ₗ[ℤ] C.V)
    (heC : ∀ γ x, eC ((L.rep F).ρ γ x) = C.ρ (e γ) (eC x))
    (uC : groupCohomology C 2)
    (huC : uC = (groupCohomology.mapIso e eC (fun γ ↦ LinearMap.ext (heC γ)) 2).hom
      (cf.fundamentalClass L))
    (X : Rep ℤ Γ) [Module.Free ℤ X.V] (r r' : ℤ) (hr : r + 2 = r') :
    Function.Bijective fun x : tateCohomology X r ↦
      TauCeti.TateCohomology.cup X C r 2 r' hr x
        (((_root_.TateCohomology.isoGroupCohomology 2).app C).inv uC) := by
  let subEquiv (S : Subgroup Γ) : (S.comap e.toMonoidHom) ≃* S :=
    { toFun := fun g ↦ ⟨e g.1, g.2⟩
      invFun := fun s ↦ ⟨e.symm s.1, by simp [Subgroup.mem_comap]⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e a.1 b.1) }
  let subMapIso (S : Subgroup Γ) (k : ℕ) :
      groupCohomology (Rep.res (S.comap e.toMonoidHom).subtype (L.rep F)) k ≅
        groupCohomology (Rep.res S.subtype C) k :=
    groupCohomology.mapIso (subEquiv S) eC (fun g ↦ LinearMap.ext fun x ↦ heC g.1 x) k
  have hres_uC (S : Subgroup Γ) :
      groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype C)) 2 uC =
        (subMapIso S 2).hom
          ((layerSubIso L (S.comap e.toMonoidHom) 2).hom
            ((L.subgroupRestriction (S.comap e.toMonoidHom)).cohomologyRes F 2
              (cf.fundamentalClass L))) := by
    rw [huC, subgroupRes_layerSubIso_fundamentalClass cf L (S.comap e.toMonoidHom)]
    let fTop : Rep.res e.symm.toMonoidHom (L.rep F) ⟶ C :=
      Rep.ofHom ⟨eC.toLinearMap, fun h ↦ LinearMap.ext fun x ↦ by simpa using heC (e.symm h) x⟩
    let fSub : Rep.res (subEquiv S).symm.toMonoidHom
        (Rep.res (S.comap e.toMonoidHom).subtype (L.rep F)) ⟶ Rep.res S.subtype C :=
      Rep.ofHom ⟨eC.toLinearMap, fun s ↦ LinearMap.ext fun x ↦ by
        change eC ((L.rep F).ρ (e.symm s.1) x) = C.ρ s.1 (eC x); simpa using heC (e.symm s.1) x⟩
    have huTop : (groupCohomology.mapIso e eC (fun γ ↦ LinearMap.ext (heC γ)) 2).hom
        (cf.fundamentalClass L) =
        groupCohomology.map e.symm.toMonoidHom fTop 2 (cf.fundamentalClass L) :=
      ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2) _
    have hSub : (subMapIso S 2).hom =
        groupCohomology.map (subEquiv S).symm.toMonoidHom fSub 2 :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2
    rw [huTop, hSub]
    have hL := ConcreteCategory.congr_hom (groupCohomology.map_comp e.symm.toMonoidHom S.subtype
      fTop (𝟙 (Rep.res S.subtype C)) 2) (cf.fundamentalClass L)
    have hR := ConcreteCategory.congr_hom
      (groupCohomology.map_comp (S.comap e.toMonoidHom).subtype
        (subEquiv S).symm.toMonoidHom (𝟙 _) fSub 2) (cf.fundamentalClass L)
    exact hL.symm.trans ((ConcreteCategory.congr_hom
      (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2)
      (cf.fundamentalClass L)).trans hR)
  refine TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup_of_lTensor_injective X C uC
    (fun p _ S _ ↦ ?_) (fun p _ S _ x ↦ ?_) (fun p _ S _ ↦ ?_)
    (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := X.V) f hf) r r' hr
  · have : Subsingleton ((L.subgroupLayer (S.comap e.toMonoidHom)).H F 1) :=
      cf.h1_subgroupLayer L (S.comap e.toMonoidHom)
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      ((layerSubIso L (S.comap e.toMonoidHom) 1 ≪≫ subMapIso S 1).symm)
  · let iso2 := layerSubIso L (S.comap e.toMonoidHom) 2 ≪≫ subMapIso S 2
    obtain ⟨m, hm⟩ := cf.fundamentalClass_restrict_generates L (S.comap e.toMonoidHom) (iso2.inv x)
    refine ⟨m, ?_⟩
    rw [hres_uC S]; change m • iso2.hom _ = x; rw [← map_zsmul, ← hm, Iso.inv_hom_id_apply]
  · let iso2 := layerSubIso L (S.comap e.toMonoidHom) 2 ≪≫ subMapIso S 2
    rw [← Nat.card_congr iso2.toLinearEquiv.toEquiv,
      cf.card_H2_subgroupLayer L (S.comap e.toMonoidHom), Nat.card_congr (subEquiv S).toEquiv]

end GeneralClassFormation

section LocalAndGlobalTori

/-- Concrete local fundamental class `u_{L/K} ∈ H²(Gal(L/K), Lˣ)`. -/
def localFundamentalClass (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2 :=
  layerCohomologyEquiv (K := K) (L := L) ι 2
    ((localClassFormation K).fundamentalClass
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)))

private lemma mapIso_hom_eq_map {Γ Δ : Type} [Group Γ] [Group Δ] (e : Γ ≃* Δ)
    {A : Rep ℤ Γ} {B : Rep ℤ Δ} (eV : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g, eV.toLinearMap ∘ₗ A.ρ g = B.ρ (e g) ∘ₗ eV.toLinearMap)
    (f : Rep.res e.symm.toMonoidHom A ⟶ B) (hf : ∀ x, f.hom x = eV x)
    (k : ℕ) (u : groupCohomology A k) :
    (groupCohomology.mapIso e eV he k).hom u = groupCohomology.map e.symm.toMonoidHom f k u :=
  ConcreteCategory.congr_hom
    (groupCohomology.map_congr rfl (LinearMap.ext fun x ↦ (hf x).symm) k) u

private lemma localTateNakayama_bijective (K L : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    Function.Bijective fun x : tateCohomology X r ↦
      TauCeti.TateCohomology.cup X (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (localFundamentalClass K L ι)) := by
  refine cup_bijective_of_classFormation_equiv (localClassFormation K)
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
    (layerGalEquiv (K := K) (L := L) ι) (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)
    (layerCoefficientEquiv (K := K) (L := L) ι)
    (layerCoefficientEquiv_ρ (K := K) (L := L) ι) (localFundamentalClass K L ι) ?_ X r (r + 2) rfl
  rw [localFundamentalClass, layerCohomologyEquiv_apply (K := K) (L := L) ι 2]
  exact (mapIso_hom_eq_map (layerGalEquiv (K := K) (L := L) ι)
    (layerCoefficientEquiv (K := K) (L := L) ι)
    (fun γ ↦ LinearMap.ext (layerCoefficientEquiv_ρ (K := K) (L := L) ι γ))
    (layerCoefficientHom (K := K) (L := L) ι)
    (layerCoefficientHom_apply (K := K) (L := L) ι) 2 _).symm

/-- **Local Tate–Nakayama theorem for algebraic tori.** Cup product with `localFundamentalClass`
identifies `Ĥʳ(Gal(L/K), X_*)` with `Ĥʳ⁺²(Gal(L/K), X_* ⊗ Lˣ)` in every degree `r : ℤ`. -/
def localTateNakayamaEquiv (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    tateCohomology X r ≃+
      tateCohomology (X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ) (r + 2) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun x ↦ (TauCeti.TateCohomology.cup X (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) r 2
        (r + 2) rfl x)
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (localFundamentalClass K L ι)))
      fun x y ↦ by rw [map_add, LinearMap.add_apply])
    (localTateNakayama_bijective K L ι X r)

/-- Definitional evaluation of `localTateNakayamaEquiv`. -/
@[simp] theorem localTateNakayamaEquiv_apply (K L : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) (x : tateCohomology X r) :
    localTateNakayamaEquiv K L ι X r x =
      TauCeti.TateCohomology.cup X (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (localFundamentalClass K L ι)) := (rfl)

/-- Concrete global fundamental class `u_{L/K}^glob ∈ H²(Gal(L/K), C_L)`. -/
def globalFundamentalClass (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) :
    groupCohomology (ideleClassRep K L) 2 :=
  globalLayerCohomologyEquiv (K := K) (L := L) ι 2
    ((globalClassFormation K).fundamentalClass
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)))

private lemma globalTateNakayama_bijective_aux {K L M : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field M] [NumberField M] [Algebra K M]
    (N : NormalLayer (AbsoluteGaloisGroup K))
    (eGal₁ : N.Gal ≃* Gal(M/K))
    (eC₁ : (N.rep (globalFormation K)).V ≃ₗ[ℤ] (ideleClassRep K M).V)
    (heC₁ : ∀ γ x, eC₁ ((N.rep (globalFormation K)).ρ γ x) =
      (ideleClassRep K M).ρ (eGal₁ γ) (eC₁ x))
    (eIso : M ≃ₐ[K] L) (uL : groupCohomology (ideleClassRep K L) 2)
    (huL : uL = ideleClassCohomologyCongr eIso 2
      ((groupCohomology.mapIso eGal₁ eC₁ (fun γ ↦ LinearMap.ext (heC₁ γ)) 2).hom
        ((globalClassFormation K).fundamentalClass N)))
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    Function.Bijective fun x : tateCohomology X r ↦
      TauCeti.TateCohomology.cup X (ideleClassRep K L) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv uL) := by
  let eC₂ : (ideleClassRep K M).V ≃ₗ[ℤ] (ideleClassRep K L).V :=
    (GlobalNumberFields.ideleClassEquiv (eIso : M ≃+* L)).toAdditive.toIntLinearEquiv
  have heC₂ (σ : Gal(M/K)) (c : (ideleClassRep K M).V) :
      eC₂ ((ideleClassRep K M).ρ σ c) = (ideleClassRep K L).ρ (eIso.autCongr σ) (eC₂ c) :=
    congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_smul eIso σ (Additive.toMul c))
  let eGal := eGal₁.trans eIso.autCongr
  let eC := eC₁.trans eC₂
  have heC (γ : N.Gal) (x : (N.rep (globalFormation K)).V) :
      eC ((N.rep (globalFormation K)).ρ γ x) = (ideleClassRep K L).ρ (eGal γ) (eC x) := by
    change eC₂ (eC₁ ((N.rep (globalFormation K)).ρ γ x)) =
      (ideleClassRep K L).ρ (eIso.autCongr (eGal₁ γ)) (eC₂ (eC₁ x))
    rw [heC₁, heC₂]
  refine cup_bijective_of_classFormation_equiv (globalClassFormation K) N
    eGal (ideleClassRep K L) eC heC uL ?_ X r (r + 2) rfl
  let f₁ : Rep.res eGal₁.symm.toMonoidHom (N.rep (globalFormation K)) ⟶ ideleClassRep K M :=
    Rep.ofHom ⟨eC₁.toLinearMap, fun h ↦ LinearMap.ext fun x ↦ by
      have hp := heC₁ (eGal₁.symm h) x; rwa [MulEquiv.apply_symm_apply] at hp⟩
  let f₂ : Rep.res eIso.autCongr.symm.toMonoidHom (ideleClassRep K M) ⟶ ideleClassRep K L :=
    Rep.ofHom ⟨eC₂.toLinearMap, fun h ↦ LinearMap.ext fun x ↦ by
      have hp := heC₂ (eIso.autCongr.symm h) x; rwa [MulEquiv.apply_symm_apply] at hp⟩
  let f₁₂ : Rep.res eGal.symm.toMonoidHom (N.rep (globalFormation K)) ⟶ ideleClassRep K L :=
    Rep.ofHom ⟨eC.toLinearMap, fun h ↦ LinearMap.ext fun x ↦ by
      have hp := heC (eGal.symm h) x; rwa [MulEquiv.apply_symm_apply] at hp⟩
  have hL := mapIso_hom_eq_map eGal eC (fun γ ↦ LinearMap.ext (heC γ)) f₁₂ (fun _ ↦ rfl) 2
    ((globalClassFormation K).fundamentalClass N)
  rw [hL, huL, ideleClassCohomologyCongr_apply]
  have hA1 := mapIso_hom_eq_map eGal₁ eC₁ (fun γ ↦ LinearMap.ext (heC₁ γ)) f₁ (fun _ ↦ rfl) 2
    ((globalClassFormation K).fundamentalClass N)
  have hA2 := mapIso_hom_eq_map eIso.autCongr eC₂ (fun σ ↦ LinearMap.ext (heC₂ σ)) f₂
    (fun _ ↦ rfl) 2 (groupCohomology.map eGal₁.symm.toMonoidHom f₁ 2
      ((globalClassFormation K).fundamentalClass N))
  rw [hA1]
  refine hA2.trans ?_
  have h12 := ConcreteCategory.congr_hom (groupCohomology.map_comp eGal₁.symm.toMonoidHom
    eIso.autCongr.symm.toMonoidHom f₁ f₂ 2) ((globalClassFormation K).fundamentalClass N)
  refine h12.symm.trans ?_
  exact ConcreteCategory.congr_hom
    (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2) _

private lemma globalTateNakayama_bijective_on_layer {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (N : NormalLayer (AbsoluteGaloisGroup K))
    (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    (hE : IntermediateField.fixedField N.top.toSubgroup = E)
    (eGal₁ : N.Gal ≃* Gal(E/K))
    (heGal₁ : ∀ (u : N.ground) (x : E),
      ((eGal₁ (QuotientGroup.mk u) x : E) : SeparableClosure K) =
        (u : AbsoluteGaloisGroup K) x)
    (eIso : E ≃ₐ[K] L)
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    Function.Bijective fun x : tateCohomology X r ↦
      TauCeti.TateCohomology.cup X (ideleClassRep K L) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app (ideleClassRep K L)).inv
          (ideleClassCohomologyCongr eIso 2
            (N.ideleClassCohomologyEquiv (K := K) hE heGal₁ 2
              ((globalClassFormation K).fundamentalClass N)))) := by
  let eC₁ : (N.rep (globalFormation K)).V ≃ₗ[ℤ] (ideleClassRep K E).V :=
    (ideleClassLevelEquiv (K := K) hE).symm.toIntLinearEquiv
  have heC₁ (γ : N.Gal) (x : (N.rep (globalFormation K)).V) :
      eC₁ ((N.rep (globalFormation K)).ρ γ x) =
        (ideleClassRep K E).ρ (eGal₁ γ) (eC₁ x) := by
    obtain ⟨c, rfl⟩ := (ideleClassLevelEquiv (K := K) hE).surjective x
    have hρ := N.ideleClassLevelEquiv_ρ (K := K) hE heGal₁ (eGal₁ γ) c
    rw [MulEquiv.symm_apply_apply] at hρ
    exact (ideleClassLevelEquiv (K := K) hE).injective <| by
      have h1 : ideleClassLevelEquiv (K := K) hE (eC₁ ((N.rep (globalFormation K)).ρ γ
          (ideleClassLevelEquiv (K := K) hE c))) =
          (N.rep (globalFormation K)).ρ γ (ideleClassLevelEquiv (K := K) hE c) :=
        AddEquiv.apply_symm_apply _ _
      have h2 : eC₁ (ideleClassLevelEquiv (K := K) hE c) = c :=
        AddEquiv.symm_apply_apply _ _
      rw [h1, h2, hρ]
  refine globalTateNakayama_bijective_aux N eGal₁ eC₁ heC₁ eIso _ ?_ X r
  refine congrArg (ideleClassCohomologyCongr eIso 2) ?_
  apply (N.ideleClassCohomologyEquiv (K := K) hE heGal₁ 2).symm.injective
  rw [AddEquiv.symm_apply_apply, N.ideleClassCohomologyEquiv_symm_apply (K := K) hE heGal₁ 2]
  let isoInv :
      groupCohomology (ideleClassRep K E) 2 ≅ groupCohomology (N.rep (globalFormation K)) 2 :=
    groupCohomology.mapIso eGal₁.symm
      (ideleClassLevelEquiv (K := K) hE).toIntLinearEquiv
      (fun τ ↦ LinearMap.ext (N.ideleClassLevelEquiv_ρ (K := K) hE heGal₁ τ)) 2
  have hinv : (groupCohomology.mapIso eGal₁ eC₁ (fun γ ↦ LinearMap.ext (heC₁ γ)) 2).hom =
      isoInv.inv :=
    groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) 2
  rw [hinv]
  exact (ConcreteCategory.congr_hom isoInv.inv_hom_id
    ((globalClassFormation K).fundamentalClass N)).symm

private lemma globalTateNakayama_bijective (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    Function.Bijective fun x : tateCohomology X r ↦
      TauCeti.TateCohomology.cup X (ideleClassRep K L) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app (ideleClassRep K L)).inv
          (globalFundamentalClass K L ι)) := by
  have : NumberField ι.fieldRange :=
    have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
    .of_module_finite K _
  rw [globalFundamentalClass, globalLayerCohomologyEquiv_apply (K := K) (L := L) ι 2]
  exact globalTateNakayama_bijective_on_layer
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)) ι.fieldRange
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup (K := K) (L := L) ι)
    ((layerGalEquiv (K := K) (L := L) ι).trans ι.equivFieldRange.autCongr)
    (coe_autCongr_layerGalEquiv_mk_apply (K := K) (L := L) ι)
    ι.equivFieldRange.symm X r

/-- **Global Tate–Nakayama theorem for algebraic tori.** Cup product with `globalFundamentalClass`
identifies `Ĥʳ(Gal(L/K), X_*)` with `Ĥʳ⁺²(Gal(L/K), X_* ⊗ C_L)` in every degree `r : ℤ`. -/
def globalTateNakayamaEquiv (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) :
    tateCohomology X r ≃+ tateCohomology (X ⊗ ideleClassRep K L) (r + 2) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun x ↦ (TauCeti.TateCohomology.cup X (ideleClassRep K L) r 2 (r + 2) rfl x)
        (((_root_.TateCohomology.isoGroupCohomology 2).app (ideleClassRep K L)).inv
          (globalFundamentalClass K L ι)))
      fun x y ↦ by rw [map_add, LinearMap.add_apply])
    (globalTateNakayama_bijective K L ι X r)

/-- Definitional evaluation of `globalTateNakayamaEquiv`. -/
@[simp] theorem globalTateNakayamaEquiv_apply (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] (r : ℤ) (x : tateCohomology X r) :
    globalTateNakayamaEquiv K L ι X r x =
      TauCeti.TateCohomology.cup X (ideleClassRep K L) r 2 (r + 2) rfl x
        (((_root_.TateCohomology.isoGroupCohomology 2).app (ideleClassRep K L)).inv
          (globalFundamentalClass K L ι)) := (rfl)

/-- Finiteness of `H¹(Gal(L/K), X_* ⊗ Lˣ)` for a finitely generated free lattice `X_*`. -/
theorem finite_localTorusH1 (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V] [Module.Finite ℤ X.V] :
    Finite (groupCohomology (X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 1) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : Finite (tateCohomology X (-1)) := finite_tateCohomology_negOne_of_moduleFinite X
  let M := X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ
  let eDeg : tateCohomology M ((-1 : ℤ) + 2) ≃+ tateCohomology M 1 :=
    (eqToIso (congrArg (tateCohomology M)
      (by norm_num : (-1 : ℤ) + 2 = 1))).toLinearEquiv.toAddEquiv
  let e := ((localTateNakayamaEquiv K L ι X (-1)).trans eDeg).trans
    ((_root_.TateCohomology.isoGroupCohomology 1).app M).toLinearEquiv.toAddEquiv
  exact Finite.of_equiv _ e.toEquiv

/-- Finiteness of `H¹(Γ, X^*)` for a finitely generated free lattice `X_*` over a finite group. -/
theorem finite_contragredientH1 {Γ : Type} [Group Γ] [Finite Γ] (X : Rep ℤ Γ)
    [Module.Free ℤ X.V] [Module.Finite ℤ X.V] :
    Finite (groupCohomology (contragredientLattice X) 1) := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have : Finite (tateCohomology X (-1)) := finite_tateCohomology_negOne_of_moduleFinite X
  exact Finite.of_equiv _ (characterModuleHNegOneEquivH1Contragredient X).toEquiv

/-- **Local torus first-cohomology Pontryagin duality.** -/
def localTorusH1PontryaginEquiv (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V]
    [Module.Finite ℤ X.V] :
    groupCohomology (X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 1 ≃+
      CharacterModule (groupCohomology (contragredientLattice X) 1) := by
  have : Finite (tateCohomology X (-1)) := finite_tateCohomology_negOne_of_moduleFinite X
  let evHom : tateCohomology X (-1) →+
      CharacterModule (CharacterModule (tateCohomology X (-1))) := AddMonoidHom.eval
  have hbidual : Function.Bijective evHom := (Nat.bijective_iff_injective_and_card evHom).mpr
    ⟨TauCeti.CharacterModule.eval_injective _, by
      rw [TauCeti.natCard_characterModule, TauCeti.natCard_characterModule]⟩
  let M := X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ
  let eDeg : tateCohomology M ((-1 : ℤ) + 2) ≃+ tateCohomology M 1 :=
    (eqToIso (congrArg (tateCohomology M) (by norm_num))).toLinearEquiv.toAddEquiv
  let eTN : tateCohomology X (-1) ≃+ groupCohomology M 1 :=
    ((localTateNakayamaEquiv K L ι X (-1)).trans eDeg).trans
      ((_root_.TateCohomology.isoGroupCohomology 1).app M).toLinearEquiv.toAddEquiv
  exact eTN.symm.trans ((AddEquiv.ofBijective evHom hbidual).trans
    (AddEquiv.addMonoidHomCongrLeft (characterModuleHNegOneEquivH1Contragredient X)))

/-- **Cardinality form of local torus Pontryagin duality:**
`#H¹(Gal(L/K), X_* ⊗ Lˣ) = #H¹(Gal(L/K), X^*)`. -/
theorem natCard_localTorusH1_eq_contragredient (K L : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (X : Rep ℤ Gal(L/K)) [Module.Free ℤ X.V]
    [Module.Finite ℤ X.V] :
    Nat.card (groupCohomology (X ⊗ Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 1) =
      Nat.card (groupCohomology (contragredientLattice X) 1) :=
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  (Nat.card_congr (localTorusH1PontryaginEquiv K L ι X).toEquiv).trans
    (TauCeti.natCard_characterModule _)
end LocalAndGlobalTori
end TateNakayamaTori
end NumberTheory.GaloisDuality
