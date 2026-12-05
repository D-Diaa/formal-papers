module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.FieldTheory.GaloisCohomology.Steinberg
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Mod-$m$ Tate Twists, Galois Cup Rings, and Kummer / $\mathrm{GL}_n$ First Chern Classes

This module develops the mod-$m$ Galois and $\mathrm{GL}_n$ first Chern class foundations for
Soulé's étale Chern character under standard Lean axioms, building on `Mathlib` and `TauCeti`:

1. **Nominal mod-$m$ Tate twists and graded Galois cohomology ring**:
   `ModMTateTwist F m n` ($\mu_m^{\otimes n}$ over $\mathbb{Z}/m\mathbb{Z}$), `modMTateTwistRep`,
   `modMTateTwistZeroAddEquiv`, `modMTateTwistOneAddEquiv`, `modMTateTwistOneIso`,
   `modMTateTwistMulPairing`, and `ModMGaloisCohomologyRing F m` (`DirectSum.GRing`).
2. **Kummer and general-linear first Chern classes**:
   `kummerFirstChern`, exact Kummer isomorphism `kummerFirstChernEquiv`
   (`kummerFirstChern_eq_one_iff`, `kummerFirstChern_surjective`), Tate's Steinberg relation
   `kummerFirstChern_cup_steinberg_zero` and `kummerFirstChern_steinberg_one_sub`, and
   `glFirstChern` (`glFirstChern_scalar`, `glFirstChern_stabilizeGL`, `glFirstChern_diagGL`).
3. **Non-vacuity and characteristic-$p$ sharpness witnesses** over $\mathbb{Q}$ and
   $\mathbb{F}_p(t)$.
-/

public section

open CategoryTheory
open TauCeti (AbsoluteGaloisGroup)
open scoped DirectSum TensorProduct Polynomial

universe u v

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-- The absolute Galois group of any field with the Krull topology is locally compact. -/
theorem locallyCompact_absoluteGaloisGroup (K : Type*) [Field K] :
    LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-! ### 1. Mod-$m$ Tate Twists and Graded Galois Cohomology Ring -/

section ModMTateTwist

variable (F : Type u) [Field F]

/-- The $n$-th mod-$m$ **Tate twist** $\mu_m^{\otimes n} = \bigotimes_{\mathbb{Z}/m\mathbb{Z}}^n
\mu_m(F^{\mathrm{s}})$ of the roots-of-unity Galois module of a field $F$, wrapped in a dedicated
nominal structure to isolate its Galois-module and topological instances. -/
@[ext] structure ModMTateTwist (m n : ℕ) : Type u where
  /-- Underlying tensor-power element in $\bigotimes_{\mathbb{Z}/m\mathbb{Z}}^n
  \mu_m(F^{\mathrm{s}})$. -/
  toTensor : TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)

namespace ModMTateTwist

variable {F}

noncomputable instance instZero (m n : ℕ) : Zero (ModMTateTwist F m n) := ⟨⟨0⟩⟩

noncomputable instance instAdd (m n : ℕ) : Add (ModMTateTwist F m n) :=
  ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

noncomputable instance instNeg (m n : ℕ) : Neg (ModMTateTwist F m n) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

noncomputable instance instSub (m n : ℕ) : Sub (ModMTateTwist F m n) :=
  ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

noncomputable instance instSMulNat (m n : ℕ) : SMul ℕ (ModMTateTwist F m n) :=
  ⟨fun k x ↦ ⟨k • x.toTensor⟩⟩

noncomputable instance instSMulInt (m n : ℕ) : SMul ℤ (ModMTateTwist F m n) :=
  ⟨fun k x ↦ ⟨k • x.toTensor⟩⟩

noncomputable instance instSMulZMod (m n : ℕ) : SMul (ZMod m) (ModMTateTwist F m n) :=
  ⟨fun r x ↦ ⟨r • x.toTensor⟩⟩

@[simp, grind =] theorem toTensor_zero (m n : ℕ) : (0 : ModMTateTwist F m n).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add {m n : ℕ} (x y : ModMTateTwist F m n) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] theorem toTensor_neg {m n : ℕ} (x : ModMTateTwist F m n) :
    (-x).toTensor = -x.toTensor := rfl

@[simp, grind =] theorem toTensor_sub {m n : ℕ} (x y : ModMTateTwist F m n) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp, grind =] theorem toTensor_nsmul {m n : ℕ} (k : ℕ) (x : ModMTateTwist F m n) :
    (k • x).toTensor = k • x.toTensor := rfl

@[simp, grind =] theorem toTensor_zsmul {m n : ℕ} (k : ℤ) (x : ModMTateTwist F m n) :
    (k • x).toTensor = k • x.toTensor := rfl

@[simp, grind =] theorem toTensor_smul {m n : ℕ} (r : ZMod m) (x : ModMTateTwist F m n) :
    (r • x).toTensor = r • x.toTensor := rfl

noncomputable instance instAddCommGroup (m n : ℕ) : AddCommGroup (ModMTateTwist F m n) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ c x := by ext; exact succ_nsmul x.toTensor c
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' c x := by ext; exact SubNegMonoid.zsmul_succ' c x.toTensor
  zsmul_neg' c x := by
    ext; change (Int.negSucc c) • x.toTensor = -(((c + 1 : ℕ) : ℤ) • x.toTensor)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

noncomputable instance instModuleZMod (m n : ℕ) : Module (ZMod m) (ModMTateTwist F m n) where
  one_smul _ := by ext; exact one_smul (ZMod m) _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul (ZMod m) _

variable (F) in
/-- Pure tensor constructor in `ModMTateTwist F m n`. -/
@[expose] noncomputable def tprod {m n : ℕ} (f : Fin n → TauCeti.KummerCoeff F m) :
    ModMTateTwist F m n :=
  ⟨PiTensorProduct.tprod (ZMod m) f⟩

@[simp, grind =] theorem toTensor_tprod {m n : ℕ} (f : Fin n → TauCeti.KummerCoeff F m) :
    (tprod F f).toTensor = PiTensorProduct.tprod (ZMod m) f := rfl

/-- Induction principle on `ModMTateTwist F m n` mirroring `PiTensorProduct.induction_on`. -/
theorem induction_on {m n : ℕ} {P : ModMTateTwist F m n → Prop} (x : ModMTateTwist F m n)
    (smul_tprod : ∀ (r : ZMod m) (f : Fin n → TauCeti.KummerCoeff F m), P (r • tprod F f))
    (add : ∀ x y : ModMTateTwist F m n, P x → P y → P (x + y)) : P x := by
  rcases x with ⟨t⟩
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f => exact smul_tprod r f
  | add x y hx hy => exact add ⟨x⟩ ⟨y⟩ hx hy

variable (F) in
/-- $\mathbb{Z}/m\mathbb{Z}$-linear equivalence identifying `ModMTateTwist F m n` with
`TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)`. -/
@[expose] def toTensorLinearEquiv (m n : ℕ) :
    ModMTateTwist F m n ≃ₗ[ZMod m] TensorPower (ZMod m) n (TauCeti.KummerCoeff F m) where
  toFun := toTensor
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem toTensorLinearEquiv_apply {m n : ℕ} (x : ModMTateTwist F m n) :
    toTensorLinearEquiv F m n x = x.toTensor := rfl

@[simp, grind =] theorem toTensorLinearEquiv_symm_apply {m n : ℕ}
    (t : TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) :
    (toTensorLinearEquiv F m n).symm t = ⟨t⟩ := rfl

end ModMTateTwist

/-- Discrete topology on the Tate-twisted Galois module $\mu_m^{\otimes n}$. -/
instance instTopologicalSpaceModMTateTwist (m n : ℕ) :
    TopologicalSpace (ModMTateTwist F m n) := ⊥

/-- Discreteness witness for `ModMTateTwist F m n`. -/
instance instDiscreteTopologyModMTateTwist (m n : ℕ) :
    DiscreteTopology (ModMTateTwist F m n) := ⟨rfl⟩

/-- The diagonal $G_F$-action on $\mu_m^{\otimes n}$ acting on pure tensors componentwise. -/
noncomputable instance instDistribMulActionModMTateTwist (m n : ℕ) :
    DistribMulAction (AbsoluteGaloisGroup F) (ModMTateTwist F m n) :=
  let act (g : AbsoluteGaloisGroup F) :
      TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m :=
    ({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
      TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap (n := m)
  let hom : AbsoluteGaloisGroup F →*
      (TensorPower (ZMod m) n (TauCeti.KummerCoeff F m) →ₗ[ZMod m]
        TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) :=
    { toFun g := PiTensorProduct.map (fun _ : Fin n ↦ act g)
      map_one' := by
        have h1 : act 1 = 1 := LinearMap.ext (one_smul (AbsoluteGaloisGroup F))
        simp only [h1]; exact PiTensorProduct.map_one
      map_mul' g h := by
        have hm : act (g * h) = act g * act h := LinearMap.ext (mul_smul g h)
        simp only [hm]; exact PiTensorProduct.map_mul _ _ }
  { smul g x := ⟨hom g x.toTensor⟩
    one_smul x := by ext; change hom 1 x.toTensor = x.toTensor; rw [map_one]; rfl
    mul_smul g h x := by ext; change hom (g * h) x.toTensor = _; rw [map_mul]; rfl
    smul_zero g := by ext; exact map_zero (hom g)
    smul_add g x y := by ext; exact map_add (hom g) x.toTensor y.toTensor }

/-- The diagonal $G_F$-action commutes with $\mathbb{Z}/m\mathbb{Z}$-scalar multiplication. -/
instance instSMulCommClassModMTateTwistZMod (m n : ℕ) :
    SMulCommClass (AbsoluteGaloisGroup F) (ZMod m) (ModMTateTwist F m n) :=
  ⟨fun g r x ↦ by
    ext
    exact map_smul (PiTensorProduct.map (fun _ : Fin n ↦
      ({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
        TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap (n := m)))
      r x.toTensor⟩

/-- Componentwise Galois action on a pure tensor in $\mu_m^{\otimes n}$. -/
@[simp, grind =] theorem modMTateTwist_smul_tprod {m n : ℕ} (g : AbsoluteGaloisGroup F)
    (f : Fin n → TauCeti.KummerCoeff F m) :
    g • ModMTateTwist.tprod F f = ModMTateTwist.tprod F (fun i ↦ g • f i) := by
  ext; exact PiTensorProduct.map_tprod _ f

/-- Every element of $\mu_m^{\otimes n}$ is killed by $m$. -/
@[simp, grind =] theorem nsmul_modMTateTwist_eq_zero (m n : ℕ) (x : ModMTateTwist F m n) :
    m • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

/-- The diagonal $G_F$-action on the discrete module $\mu_m^{\otimes n}$ is continuous. -/
instance instContinuousSMulModMTateTwist (m n : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup F) (ModMTateTwist F m n) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    induction x using ModMTateTwist.induction_on with
    | smul_tprod r f =>
      let H : Subgroup (AbsoluteGaloisGroup F) :=
        ⨅ i : Fin n, MulAction.stabilizer (AbsoluteGaloisGroup F) (f i)
      have hH : IsOpen (H : Set (AbsoluteGaloisGroup F)) := by
        have hcoe : (H : Set (AbsoluteGaloisGroup F)) =
            ⋂ i : Fin n, (MulAction.stabilizer (AbsoluteGaloisGroup F) (f i) : Set _) := by
          ext g; simp [H]
        rw [hcoe]; exact isOpen_iInter_of_finite fun i ↦
          continuousSMul_iff_stabilizer_isOpen.mp inferInstance (f i)
      refine Subgroup.isOpen_mono (H₁ := H) (fun g hg ↦ ?_) hH
      simp only [H, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [smul_comm, modMTateTwist_smul_tprod]; congr 3; exact funext hg
    | add x y hx hy =>
      refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y) (fun g hg ↦ ?_) (hx.inter hy)
      simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [smul_add, hg.1, hg.2]

/-- The smooth discrete topological $G_F$-representation attached to $\mu_m^{\otimes n}$. -/
noncomputable abbrev modMTateTwistRep (m n : ℕ) : TopRep ℤ (AbsoluteGaloisGroup F) :=
  TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (ModMTateTwist F m n)

/-- The Galois action on $\mu_m^{\otimes 0}$ is trivial. -/
@[simp, grind =] theorem modMTateTwist_zero_smul (m : ℕ) (g : AbsoluteGaloisGroup F)
    (x : ModMTateTwist F m 0) : g • x = x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    rw [smul_comm, modMTateTwist_smul_tprod]; congr 3; exact Subsingleton.elim _ _
  | add x y hx hy =>
    exact ((instDistribMulActionModMTateTwist F m 0).smul_add g x y).trans (by rw [hx, hy])

/-- Canonical additive equivalence $\mu_m^{\otimes 0} \simeq_+ \mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def modMTateTwistZeroAddEquiv (m : ℕ) : ModMTateTwist F m 0 ≃+ ZMod m :=
  (ModMTateTwist.toTensorLinearEquiv F m 0).toAddEquiv.trans
    (PiTensorProduct.isEmptyEquiv (Fin 0)).toAddEquiv

@[simp, grind =] theorem modMTateTwistZeroAddEquiv_tprod (m : ℕ)
    (f : Fin 0 → TauCeti.KummerCoeff F m) :
    modMTateTwistZeroAddEquiv F m (ModMTateTwist.tprod F f) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod _ f

@[simp, grind =] theorem modMTateTwistZeroAddEquiv_smul (m : ℕ) (r : ZMod m)
    (x : ModMTateTwist F m 0) :
    modMTateTwistZeroAddEquiv F m (r • x) = r * modMTateTwistZeroAddEquiv F m x :=
  map_smul ((ModMTateTwist.toTensorLinearEquiv F m 0).trans
    (PiTensorProduct.isEmptyEquiv (Fin 0))) r x

@[simp, grind =] theorem modMTateTwistZeroAddEquiv_symm_apply (m : ℕ) (r : ZMod m) :
    (modMTateTwistZeroAddEquiv F m).symm r = r • ModMTateTwist.tprod F Fin.elim0 := by
  apply (ModMTateTwist.toTensorLinearEquiv F m 0).injective
  change (PiTensorProduct.isEmptyEquiv (Fin 0)).symm r = _
  rw [PiTensorProduct.isEmptyEquiv_symm_apply]; rfl

/-- Canonical additive equivalence $\mu_m^{\otimes 1} \simeq_+ \mu_m(F^{\mathrm{s}})$. -/
noncomputable def modMTateTwistOneAddEquiv (m : ℕ) :
    ModMTateTwist F m 1 ≃+ TauCeti.KummerCoeff F m :=
  (ModMTateTwist.toTensorLinearEquiv F m 1).toAddEquiv.trans
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toAddEquiv

@[simp, grind =] theorem modMTateTwistOneAddEquiv_tprod (m : ℕ)
    (f : Fin 1 → TauCeti.KummerCoeff F m) :
    modMTateTwistOneAddEquiv F m (ModMTateTwist.tprod F f) = f 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod _ f

@[simp, grind =] theorem modMTateTwistOneAddEquiv_symm_apply (m : ℕ)
    (x : TauCeti.KummerCoeff F m) :
    (modMTateTwistOneAddEquiv F m).symm x = ModMTateTwist.tprod F (fun _ ↦ x) := by
  apply (ModMTateTwist.toTensorLinearEquiv F m 1).injective
  exact PiTensorProduct.subsingletonEquiv_symm_apply' (0 : Fin 1) x

@[simp, grind =] theorem modMTateTwistOneAddEquiv_smul_zmod (m : ℕ) (c : ZMod m)
    (x : ModMTateTwist F m 1) :
    modMTateTwistOneAddEquiv F m (c • x) = c • modMTateTwistOneAddEquiv F m x :=
  map_smul ((ModMTateTwist.toTensorLinearEquiv F m 1).trans
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1))) c x

@[grind =] theorem modMTateTwistOneAddEquiv_symm_smul_zmod (m : ℕ) (c : ZMod m)
    (y : TauCeti.KummerCoeff F m) :
    (modMTateTwistOneAddEquiv F m).symm (c • y) =
      c • (modMTateTwistOneAddEquiv F m).symm y :=
  (modMTateTwistOneAddEquiv F m).injective (by
    rw [AddEquiv.apply_symm_apply, modMTateTwistOneAddEquiv_smul_zmod, AddEquiv.apply_symm_apply])

/-- `modMTateTwistOneAddEquiv F m` is $G_F$-equivariant. -/
theorem modMTateTwistOneAddEquiv_smul (m : ℕ) (g : AbsoluteGaloisGroup F)
    (x : ModMTateTwist F m 1) :
    modMTateTwistOneAddEquiv F m (g • x) = g • modMTateTwistOneAddEquiv F m x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    rw [smul_comm g r, modMTateTwist_smul_tprod, modMTateTwistOneAddEquiv_smul_zmod,
      modMTateTwistOneAddEquiv_smul_zmod, modMTateTwistOneAddEquiv_tprod,
      modMTateTwistOneAddEquiv_tprod]
    exact (({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
      TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap
        (n := m).map_smul r (f 0)).symm
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Canonical isomorphism `modMTateTwistRep F m 1 ≅ ofDiscreteModule ℤ G_F (KummerCoeff F m)`. -/
noncomputable def modMTateTwistOneIso (m : ℕ) :
    modMTateTwistRep F m 1 ≅
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  TauCeti.ofDiscreteModuleIso (modMTateTwistOneAddEquiv F m).toIntLinearEquiv
    (modMTateTwistOneAddEquiv_smul F m)

@[simp, grind =] theorem modMTateTwistOneIso_hom_hom_apply (m : ℕ) (x : ModMTateTwist F m 1) :
    (modMTateTwistOneIso F m).hom.hom x = modMTateTwistOneAddEquiv F m x := by
  have h := TauCeti.ofDiscreteModuleIso_hom (modMTateTwistOneAddEquiv F m).toIntLinearEquiv
    (modMTateTwistOneAddEquiv_smul F m)
  exact (congrArg (fun f ↦ f.hom x) h).trans (TauCeti.ofDiscreteModuleMap_hom_apply _ _ x)

@[simp, grind =] theorem modMTateTwistOneIso_inv_hom_apply (m : ℕ)
    (x : TauCeti.KummerCoeff F m) :
    (modMTateTwistOneIso F m).inv.hom x = (modMTateTwistOneAddEquiv F m).symm x :=
  TauCeti.ofDiscreteModuleIso_inv_hom_apply _ _ x

private noncomputable def modMTateTwistMulLin (m a b : ℕ) :
    ModMTateTwist F m a →ₗ[ZMod m] ModMTateTwist F m b →ₗ[ZMod m] ModMTateTwist F m (a + b) :=
  let tensorLin :
      TensorPower (ZMod m) a (TauCeti.KummerCoeff F m) →ₗ[ZMod m]
        TensorPower (ZMod m) b (TauCeti.KummerCoeff F m) →ₗ[ZMod m]
          TensorPower (ZMod m) (a + b) (TauCeti.KummerCoeff F m) :=
    (TensorProduct.mk (ZMod m) _ _).compr₂
      (TensorPower.mulEquiv : _ ≃ₗ[ZMod m]
        TensorPower (ZMod m) (a + b) (TauCeti.KummerCoeff F m)).toLinearMap
  { toFun x :=
      (ModMTateTwist.toTensorLinearEquiv F m (a + b)).symm.toLinearMap.comp
        ((tensorLin x.toTensor).comp (ModMTateTwist.toTensorLinearEquiv F m b).toLinearMap)
    map_add' _ _ := by ext y; simp [ModMTateTwist.toTensor_add]
    map_smul' _ _ := by ext y; simp [ModMTateTwist.toTensor_smul] }

/-- Underlying biadditive multiplication map $\mu_m^{\otimes a} \to_+ \mu_m^{\otimes b} \to_+
\mu_m^{\otimes (a+b)}$ for `modMTateTwistMulPairing`. -/
noncomputable def modMTateTwistMulBiadd (m a b : ℕ) :
    ModMTateTwist F m a →+ ModMTateTwist F m b →+ ModMTateTwist F m (a + b) where
  toFun x := (modMTateTwistMulLin F m a b x).toAddMonoidHom
  map_zero' := by ext y; simp [modMTateTwistMulLin]
  map_add' _ _ := by ext y; simp [modMTateTwistMulLin]

private theorem modMTateTwistMulBiadd_smul_bil (m a b : ℕ) (c d : ZMod m)
    (u : ModMTateTwist F m a) (v : ModMTateTwist F m b) :
    modMTateTwistMulBiadd F m a b (c • u) (d • v) =
      (c * d) • modMTateTwistMulBiadd F m a b u v := by
  change modMTateTwistMulLin F m a b (c • u) (d • v) =
    (c * d) • modMTateTwistMulLin F m a b u v
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

private theorem modMTateTwistMulBiadd_tprod (m a b : ℕ)
    (p : Fin a → TauCeti.KummerCoeff F m) (q : Fin b → TauCeti.KummerCoeff F m) :
    modMTateTwistMulBiadd F m a b (ModMTateTwist.tprod F p) (ModMTateTwist.tprod F q) =
      ModMTateTwist.tprod F (Fin.append p q) := by
  ext; exact TensorPower.tprod_mul_tprod (ZMod m) p q

/-- $G_F$-equivariance of `modMTateTwistMulBiadd`. -/
theorem modMTateTwistMulBiadd_smul (m a b : ℕ) (g : AbsoluteGaloisGroup F)
    (x : ModMTateTwist F m a) (y : ModMTateTwist F m b) :
    modMTateTwistMulBiadd F m a b (g • x) (g • y) = g • modMTateTwistMulBiadd F m a b x y := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r f =>
    induction y using ModMTateTwist.induction_on with
    | smul_tprod s h =>
      rw [smul_comm g r, smul_comm g s, modMTateTwistMulBiadd_smul_bil,
        modMTateTwistMulBiadd_smul_bil, smul_comm g (r * s), modMTateTwist_smul_tprod,
        modMTateTwist_smul_tprod, modMTateTwistMulBiadd_tprod, modMTateTwistMulBiadd_tprod,
        modMTateTwist_smul_tprod]
      congr 3; funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    | add y₁ y₂ hy₁ hy₂ => rw [smul_add, map_add, map_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [smul_add, map_add, AddMonoidHom.add_apply, map_add, AddMonoidHom.add_apply, smul_add,
      hx₁, hx₂]

/-- The $G_F$-equivariant multiplication pairing $\mu_m^{\otimes a} \times \mu_m^{\otimes b} \to
\mu_m^{\otimes (a+b)}$ as a `TauCeti.TopPairing`. -/
noncomputable def modMTateTwistMulPairing (m a b : ℕ) :
    TauCeti.TopPairing (modMTateTwistRep F m a) (modMTateTwistRep F m b)
      (modMTateTwistRep F m (a + b)) :=
  TauCeti.ofDiscreteModulePairing (modMTateTwistMulBiadd F m a b)
    (modMTateTwistMulBiadd_smul F m a b)

/-- Definitional identification of `modMTateTwistMulPairing` with `TauCeti.ofDiscreteModulePairing`.
-/
theorem modMTateTwistMulPairing_eq (m a b : ℕ) :
    modMTateTwistMulPairing F m a b =
      TauCeti.ofDiscreteModulePairing (modMTateTwistMulBiadd F m a b)
        (modMTateTwistMulBiadd_smul F m a b) := by rfl

@[simp, grind =] theorem modMTateTwistMulBiadd_apply (m a b : ℕ)
    (x : ModMTateTwist F m a) (y : ModMTateTwist F m b) :
    modMTateTwistMulBiadd F m a b x y = (modMTateTwistMulPairing F m a b).bil x y :=
  (TauCeti.ofDiscreteModulePairing_bil_apply _ _ x y).symm

@[simp, grind =] theorem modMTateTwistMulPairing_bil_toTensor (m a b : ℕ)
    (x : ModMTateTwist F m a) (y : ModMTateTwist F m b) :
    ((modMTateTwistMulPairing F m a b).bil x y).toTensor =
      GradedMonoid.GMul.mul (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
        x.toTensor y.toTensor :=
  congrArg ModMTateTwist.toTensor (TauCeti.ofDiscreteModulePairing_bil_apply _ _ x y)

@[simp, grind =] theorem modMTateTwistMulPairing_bil_tprod (m a b : ℕ)
    (p : Fin a → TauCeti.KummerCoeff F m) (q : Fin b → TauCeti.KummerCoeff F m) :
    (modMTateTwistMulPairing F m a b).bil (ModMTateTwist.tprod F p) (ModMTateTwist.tprod F q) =
      ModMTateTwist.tprod F (Fin.append p q) := by
  apply ModMTateTwist.ext; rw [modMTateTwistMulPairing_bil_toTensor]
  exact TensorPower.tprod_mul_tprod (ZMod m) p q

@[simp, grind =] theorem modMTateTwistMulPairing_bil_smul_tprod (m a b : ℕ) (c d : ZMod m)
    (p : Fin a → TauCeti.KummerCoeff F m) (q : Fin b → TauCeti.KummerCoeff F m) :
    (modMTateTwistMulPairing F m a b).bil (c • ModMTateTwist.tprod F p)
        (d • ModMTateTwist.tprod F q) =
      (c * d) • ModMTateTwist.tprod F (Fin.append p q) := by
  rw [← modMTateTwistMulBiadd_apply, modMTateTwistMulBiadd_smul_bil,
    modMTateTwistMulBiadd_tprod]

/-- Every class in $H_{\mathrm{cont}}^k(G_F, \mu_m^{\otimes n})$ is killed by $m$. -/
@[simp, grind =] theorem nsmul_continuousCohomology_modMTateTwist_eq_zero (m n k : ℕ)
    (c : continuousCohomology k (modMTateTwistRep F m n)) : m • c = 0 :=
  TauCeti.ContinuousCohomology.nsmul_continuousCohomology_eq_zero
    (nsmul_modMTateTwist_eq_zero F m n) k c

/-- The **graded mod-$m$ Galois cohomology ring**
$\bigoplus_{n \in \mathbb{N}} H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ of a field $F$. -/
abbrev ModMGaloisCohomologyRing (m : ℕ) : Type u :=
  ⨁ n : ℕ, continuousCohomology n (modMTateTwistRep F m n)

private theorem eqToHom_modMTateTwistRep_toTensor (m : ℕ) {i j : ℕ} (h : i = j)
    (x : ModMTateTwist F m i) :
    ((eqToHom (congrArg (modMTateTwistRep F m) h)).hom x).toTensor =
      TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) h x.toTensor := by
  subst h; simp; rfl

private theorem coeffMap_eqToHom_heq (m : ℕ) {i j k : ℕ} (h : i = j)
    (x : continuousCohomology k (modMTateTwistRep F m i)) :
    TauCeti.ContinuousCohomology.coeffMap
        (eqToHom (congrArg (modMTateTwistRep F m) h)) k x ≍ x := by
  subst h; simp

private noncomputable def postcompPairing {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] {X Y Z Z' : TopRep.{u} R G}
    (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z') : TauCeti.TopPairing X Y Z' where
  bil := P.bil.compr₂ e.hom.toContinuousLinearMap.toLinearMap
  cont := e.hom.continuous.comp P.cont
  equivariant g x y := by
    simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, P.equivariant]
    exact e.hom.isIntertwining g (P.bil x y)

private theorem coeffMap_cup_eq_postcomp {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z Z' : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z')
    (a b : ℕ) (x : continuousCohomology a X) (y : continuousCohomology b Y) :
    TauCeti.ContinuousCohomology.coeffMap e (a + b) (P.cup a b x y) =
      (postcompPairing P e).cup a b x y := by
  have h := P.cup_coeffMap (postcompPairing P e) (𝟙 X) (𝟙 Y) e
    (fun x y ↦ by simp [postcompPairing, ContIntertwiningMap.id_apply]; rfl) a b x y
  simpa using h

/-- The graded ring structure on $n \mapsto H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ induced
by the cup product along `modMTateTwistMulPairing`. -/
noncomputable instance instGRingContinuousCohomologyModMTateTwist (m : ℕ) :
    DirectSum.GRing (fun n ↦ continuousCohomology n (modMTateTwistRep F m n)) :=
  let gmul : GradedMonoid.GMul (fun n ↦ continuousCohomology n (modMTateTwistRep F m n)) :=
    ⟨fun {a b} x y ↦ (modMTateTwistMulPairing F m a b).cup a b x y⟩
  let u₀ : ModMTateTwist F m 0 := ModMTateTwist.tprod F Fin.elim0
  let hu₀ : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u₀ = u₀ :=
    fun g ↦ modMTateTwist_zero_smul F m g u₀
  let gone : GradedMonoid.GOne (fun n ↦ continuousCohomology n (modMTateTwistRep F m n)) :=
    ⟨TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) u₀ hu₀⟩
  { __ := gmul
    __ := gone
    one_mul := fun ⟨n, x⟩ ↦ Sigma.ext (Nat.zero_add n) <| by
      let e : modMTateTwistRep F m (0 + n) ⟶ modMTateTwistRep F m n :=
        eqToHom (congrArg (modMTateTwistRep F m) (Nat.zero_add n))
      have hleft : ∀ v : ModMTateTwist F m n,
          (postcompPairing (modMTateTwistMulPairing F m 0 n) e).bil u₀ v = v := fun v ↦ by
        apply ModMTateTwist.ext
        exact (eqToHom_modMTateTwistRep_toTensor F m (Nat.zero_add n) _).trans
          ((congrArg (TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) (Nat.zero_add n))
            (modMTateTwistMulPairing_bil_toTensor F m 0 n u₀ v)).trans
            (TensorPower.one_mul v.toTensor))
      have h2 : TauCeti.ContinuousCohomology.coeffMap e (0 + n)
          ((modMTateTwistMulPairing F m 0 n).cup 0 n gone.one x) =
          (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m n)
            (Nat.zero_add n).symm).hom x := by
        rw [coeffMap_cup_eq_postcomp]
        exact (postcompPairing (modMTateTwistMulPairing F m 0 n) e).cup_one_left u₀ hleft hu₀ n x
      exact (coeffMap_eqToHom_heq F m (Nat.zero_add n) _).symm.trans ((heq_of_eq h2).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq (Nat.zero_add n).symm x))
    mul_one := fun ⟨n, x⟩ ↦ Sigma.ext (Nat.add_zero n) <| by
      have hright : ∀ v : ModMTateTwist F m n,
          (modMTateTwistMulPairing F m n 0).bil v u₀ = v := fun v ↦ by
        apply ModMTateTwist.ext; rw [modMTateTwistMulPairing_bil_toTensor]
        have hm1 := TensorPower.mul_one v.toTensor
        rw [TensorPower.cast_refl, LinearEquiv.refl_apply] at hm1; exact hm1
      exact heq_of_eq ((modMTateTwistMulPairing F m n 0).cup_one_right u₀ hright hu₀ n x)
    mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ Sigma.ext (Nat.add_assoc a b c) <| by
      let h : a + b + c = a + (b + c) := Nat.add_assoc a b c
      let e : modMTateTwistRep F m (a + b + c) ⟶ modMTateTwistRep F m (a + (b + c)) :=
        eqToHom (congrArg (modMTateTwistRep F m) h)
      have hcoeff : ∀ (u : ModMTateTwist F m a) (v : ModMTateTwist F m b)
          (w : ModMTateTwist F m c),
          (postcompPairing (modMTateTwistMulPairing F m (a + b) c) e).bil
              ((modMTateTwistMulPairing F m a b).bil u v) w =
            (modMTateTwistMulPairing F m a (b + c)).bil u
              ((modMTateTwistMulPairing F m b c).bil v w) := fun u v w ↦ by
        apply ModMTateTwist.ext
        have he1 := eqToHom_modMTateTwistRep_toTensor F m h
          ((modMTateTwistMulPairing F m (a + b) c).bil
            ((modMTateTwistMulPairing F m a b).bil u v) w)
        have he2 : (((modMTateTwistMulPairing F m (a + b) c).bil
            ((modMTateTwistMulPairing F m a b).bil u v) w)).toTensor =
            GradedMonoid.GMul.mul
              (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
              (GradedMonoid.GMul.mul
                (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
                u.toTensor v.toTensor) w.toTensor :=
          (modMTateTwistMulPairing_bil_toTensor F m (a + b) c _ w).trans
            (congrArg (fun t ↦ GradedMonoid.GMul.mul
                (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) t w.toTensor)
              (modMTateTwistMulPairing_bil_toTensor F m a b u v))
        have he3 : (((modMTateTwistMulPairing F m a (b + c)).bil u
            ((modMTateTwistMulPairing F m b c).bil v w))).toTensor =
            GradedMonoid.GMul.mul
              (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
              u.toTensor
              (GradedMonoid.GMul.mul
                (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
                v.toTensor w.toTensor) :=
          (modMTateTwistMulPairing_bil_toTensor F m a (b + c) u _).trans
            (congrArg (GradedMonoid.GMul.mul
                (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) u.toTensor)
              (modMTateTwistMulPairing_bil_toTensor F m b c v w))
        exact he1.trans ((congrArg (TensorPower.cast _ _ h) he2).trans
          ((TensorPower.mul_assoc u.toTensor v.toTensor w.toTensor).trans he3.symm))
      have h2 : TauCeti.ContinuousCohomology.coeffMap e (a + b + c)
          ((modMTateTwistMulPairing F m (a + b) c).cup (a + b) c
            ((modMTateTwistMulPairing F m a b).cup a b x y) z) =
          (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (a + (b + c))) h.symm).hom
            ((modMTateTwistMulPairing F m a (b + c)).cup a (b + c) x
              ((modMTateTwistMulPairing F m b c).cup b c y z)) := by
        rw [coeffMap_cup_eq_postcomp]
        exact (modMTateTwistMulPairing F m a b).cup_assoc
          (postcompPairing (modMTateTwistMulPairing F m (a + b) c) e)
          (modMTateTwistMulPairing F m b c) (modMTateTwistMulPairing F m a (b + c))
          hcoeff a b c x y z
      exact (coeffMap_eqToHom_heq F m h _).symm.trans ((heq_of_eq h2).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq h.symm _))
    mul_zero := fun {i j} x ↦ ((modMTateTwistMulPairing F m i j).cup i j x).map_zero
    zero_mul := fun {i j} y ↦
      (AddMonoidHom.mk' (fun a ↦ (modMTateTwistMulPairing F m i j).cup i j a y) (fun a b ↦
        congrArg (fun f ↦ f y) (((modMTateTwistMulPairing F m i j).cup i j).map_add' a b))).map_zero
    mul_add := fun {i j} x y z ↦ ((modMTateTwistMulPairing F m i j).cup i j x).map_add y z
    add_mul := fun {i j} x y z ↦
      congrArg (fun f ↦ f z) (((modMTateTwistMulPairing F m i j).cup i j).map_add' x y)
    natCast := fun k ↦ k • gone.one
    natCast_zero := zero_nsmul _
    natCast_succ := fun k ↦ succ_nsmul _ k
    intCast := fun k ↦ k • gone.one
    intCast_ofNat := fun k ↦ natCast_zsmul _ k
    intCast_negSucc_ofNat := fun k ↦ negSucc_zsmul _ k }

end ModMTateTwist

/-! ### 2. Kummer, Scheme Étale, and General-Linear First Chern Classes -/

section FirstChernAndGL

variable (F : Type u) [Field F]

/-- The **mod-$m$ Kummer first Chern class** $c_1^{\mathrm{ét}} : F^\times \to_*
\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1}))$, obtained by transporting
`TauCeti.kummerMapCanonical` to $\mu_m^{\otimes 1}$. -/
@[expose] noncomputable def kummerFirstChern (m : ℕ) (hm : IsUnit (m : F)) :
    Fˣ →* Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  (TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F m).inv
    1).hom.toLinearMap.toAddMonoidHom.toMultiplicative.comp (TauCeti.kummerMapCanonical F m hm)

theorem kummerFirstChern_def (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    Multiplicative.toAdd (kummerFirstChern F m hm u) =
      TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F m).inv 1
        (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm u)) := rfl

@[grind =] theorem kummerFirstChern_mul (m : ℕ) (hm : IsUnit (m : F)) (u v : Fˣ) :
    Multiplicative.toAdd (kummerFirstChern F m hm (u * v)) =
      Multiplicative.toAdd (kummerFirstChern F m hm u) +
        Multiplicative.toAdd (kummerFirstChern F m hm v) := by
  rw [map_mul, toAdd_mul]

@[grind =] theorem kummerFirstChern_pow_eq_zero (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    Multiplicative.toAdd (kummerFirstChern F m hm (u ^ m)) = 0 := by
  rw [map_pow, toAdd_pow, nsmul_continuousCohomology_modMTateTwist_eq_zero]

/-- **Tate's Steinberg relation for the Kummer first Chern class**: whenever $u + v = 1$ in $F$,
$c_1^{\mathrm{ét}}(u) \smile c_1^{\mathrm{ét}}(v) = 0$ in
$H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2})$. -/
theorem kummerFirstChern_cup_steinberg_zero (m : ℕ) (hm : IsUnit (m : F))
    {u v : Fˣ} (huv : (u : F) + (v : F) = 1) :
    (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm u))
        (Multiplicative.toAdd (kummerFirstChern F m hm v)) = 0 := by
  have := locallyCompact_absoluteGaloisGroup F
  let μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ ModMTateTwist F m 2 :=
    { toFun x := (modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm x)).comp
        (modMTateTwistOneAddEquiv F m).symm.toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun _ ↦ by
        change modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm 0) _ = 0
        rw [map_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' x₁ x₂ := AddMonoidHom.ext fun _ ↦ by
        change modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm (x₁ + x₂)) _ = _
        rw [map_add, map_add, AddMonoidHom.add_apply]; rfl }
  have hsymm_smul : ∀ (g : AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F m),
      (modMTateTwistOneAddEquiv F m).symm (g • x) =
        g • (modMTateTwistOneAddEquiv F m).symm x := fun g x ↦
    (modMTateTwistOneAddEquiv F m).injective (by
      rw [AddEquiv.apply_symm_apply, modMTateTwistOneAddEquiv_smul, AddEquiv.apply_symm_apply])
  have hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y := fun g x y ↦ by
    change modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm (g • x))
        ((modMTateTwistOneAddEquiv F m).symm (g • y)) =
      g • modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm x)
        ((modMTateTwistOneAddEquiv F m).symm y)
    rw [hsymm_smul, hsymm_smul, modMTateTwistMulBiadd_smul]
  have hcompat : ∀ (x y : TauCeti.KummerCoeff F m),
      (𝟙 (modMTateTwistRep F m 2)) ((TauCeti.ofDiscreteModulePairing μ hμ).bil x y) =
        (modMTateTwistMulPairing F m 1 1).bil
          ((modMTateTwistOneIso F m).inv x) ((modMTateTwistOneIso F m).inv y) := fun x y ↦ by
    have h1 := (TopRep.id_apply (modMTateTwistRep F m 2)
      ((TauCeti.ofDiscreteModulePairing μ hμ).bil x y)).trans
      (TauCeti.ofDiscreteModulePairing_bil_apply μ hμ x y)
    have h2 : (modMTateTwistMulPairing F m 1 1).bil
        ((modMTateTwistOneIso F m).inv.hom x) ((modMTateTwistOneIso F m).inv.hom y) =
        modMTateTwistMulBiadd F m 1 1 ((modMTateTwistOneAddEquiv F m).symm x)
          ((modMTateTwistOneAddEquiv F m).symm y) := by
      rw [modMTateTwistOneIso_inv_hom_apply, modMTateTwistOneIso_inv_hom_apply]
      exact TauCeti.ofDiscreteModulePairing_bil_apply _ _ _ _
    exact h1.trans h2.symm
  have hcup := (TauCeti.ofDiscreteModulePairing μ hμ).cup_coeffMap (modMTateTwistMulPairing F m 1 1)
    (modMTateTwistOneIso F m).inv (modMTateTwistOneIso F m).inv (𝟙 (modMTateTwistRep F m 2))
    hcompat 1 1 (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm u))
    (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm v))
  rw [TauCeti.ContinuousCohomology.coeffMap_id, CategoryTheory.id_apply] at hcup
  rw [kummerFirstChern_def, kummerFirstChern_def, ← hcup, TauCeti.explicitIso_kummerMap,
    TauCeti.explicitIso_kummerMap, TauCeti.ContCohomology.explicitAddEquiv_cup11,
    TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ hm huv]
  exact (TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
    (AbsoluteGaloisGroup F) (ModMTateTwist F m 2)).map_zero

/-- Explicit $(a, 1 - a)$ form of Tate's Steinberg relation for $a \in F \setminus \{0, 1\}$:
$\delta_m(a) \smile \delta_m(1 - a) = 0$ in $H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2})$. -/
theorem kummerFirstChern_steinberg_one_sub (m : ℕ) (hm : IsUnit (m : F))
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm (Units.mk0 a ha0)))
        (Multiplicative.toAdd
          (kummerFirstChern F m hm (Units.mk0 (1 - a) (sub_ne_zero.mpr ha1.symm)))) = 0 :=
  kummerFirstChern_cup_steinberg_zero F m hm (by simp)

/-- The **general-linear first Chern class** $c_1^{\mathrm{ét}} : \mathrm{GL}_n(F) \to_*
\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1}))$, defined by composing
$\det : \mathrm{GL}_n(F) \to F^\times$ with `kummerFirstChern F m hm`. -/
@[expose] noncomputable def glFirstChern (m n : ℕ) (hm : IsUnit (m : F)) :
    GL (Fin n) F →* Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  (kummerFirstChern F m hm).comp Matrix.GeneralLinearGroup.det

theorem glFirstChern_def (m n : ℕ) (hm : IsUnit (m : F)) (A : GL (Fin n) F) :
    glFirstChern F m n hm A = kummerFirstChern F m hm (Matrix.GeneralLinearGroup.det A) := rfl

/-- On $1 \times 1$ scalar matrices `Matrix.GeneralLinearGroup.scalar (Fin 1) u`, `glFirstChern`
recovers `kummerFirstChern`. -/
@[simp, grind =] theorem glFirstChern_scalar (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    glFirstChern F m 1 hm (Matrix.GeneralLinearGroup.scalar (Fin 1) u) =
      kummerFirstChern F m hm u := by
  rw [glFirstChern_def, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]

/-- `glFirstChern` is invariant under matrix stabilization `TauCeti.stabilizeGL`. -/
@[simp, grind =] theorem glFirstChern_stabilizeGL {m r s : ℕ} (hm : IsUnit (m : F))
    (h : r ≤ s) (A : GL (Fin r) F) :
    glFirstChern F m s hm (TauCeti.stabilizeGL F h A) = glFirstChern F m r hm A := by
  rw [glFirstChern_def, TauCeti.det_stabilizeGL, glFirstChern_def]

/-- Splitting principle on diagonal torus matrices `TauCeti.diagGL`: the general-linear first
Chern class of a split diagonal matrix equals the product of the line-bundle classes. -/
@[simp, grind =] theorem glFirstChern_diagGL (m n : ℕ) (hm : IsUnit (m : F))
    (t : Fin n → Fˣ) :
    glFirstChern F m n hm (TauCeti.diagGL t) = ∏ i : Fin n, kummerFirstChern F m hm (t i) := by
  rw [glFirstChern_def, TauCeti.det_diagGL, map_prod]

private noncomputable def kummerModMTateIso (m : ℕ) :
    Multiplicative (TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) ≃*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  let e1 := TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
    (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
  let hIso := (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ
    (AbsoluteGaloisGroup F) 1).mapIso (modMTateTwistOneIso F m).symm
  let e2 : _ ≃+ continuousCohomology 1 (modMTateTwistRep F m 1) :=
    { toFun x := hIso.hom x
      invFun y := hIso.inv y
      map_add' x y := hIso.hom.hom.toLinearMap.map_add x y
      left_inv x := by
        change (hIso.hom ≫ hIso.inv) x = x
        rw [hIso.hom_inv_id]; rfl
      right_inv y := by
        change (hIso.inv ≫ hIso.hom) y = y
        rw [hIso.inv_hom_id]; rfl }
  (e1.trans e2).toMultiplicative

private theorem kummerModMTateIso_kummerMap (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    kummerModMTateIso F m (TauCeti.kummerMap F m hm u) = kummerFirstChern F m hm u := by
  apply Multiplicative.toAdd.injective
  rw [kummerFirstChern_def, TauCeti.explicitIso_kummerMap]
  rfl

/-- **Exact Kummer kernel**: $c_1^{\mathrm{ét}}(u) = 1$ in
$H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1})$ if and only if $u \in (F^\times)^m$. -/
theorem kummerFirstChern_eq_one_iff (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    kummerFirstChern F m hm u = 1 ↔ ∃ v : Fˣ, v ^ m = u := by
  rw [← kummerModMTateIso_kummerMap F m hm u,
    (kummerModMTateIso F m).map_eq_one_iff, TauCeti.kummerMap_eq_one_iff]

/-- **Exact Kummer surjectivity**: every class in $H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1})$
is $c_1^{\mathrm{ét}}(u)$ for some $u \in F^\times$. -/
theorem kummerFirstChern_surjective (m : ℕ) (hm : IsUnit (m : F)) :
    Function.Surjective (kummerFirstChern F m hm) := fun c ↦ by
  obtain ⟨u, hu⟩ := TauCeti.kummerMap_surjective hm ((kummerModMTateIso F m).symm c)
  refine ⟨u, ?_⟩
  rw [← kummerModMTateIso_kummerMap F m hm u, hu, MulEquiv.apply_symm_apply]

/-- **Exact mod-$m$ Kummer isomorphism**: $F^\times / (F^\times)^m \simeq_*
\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1}))$. -/
noncomputable def kummerFirstChernEquiv (m : ℕ) (hm : IsUnit (m : F)) :
    TauCeti.powerClassQuotient Fˣ m ≃*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  (TauCeti.kummerIso F m hm).trans (kummerModMTateIso F m)

@[simp, grind =] theorem kummerFirstChernEquiv_mk (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    kummerFirstChernEquiv F m hm (QuotientGroup.mk u) = kummerFirstChern F m hm u := by
  rw [kummerFirstChernEquiv, MulEquiv.trans_apply, TauCeti.kummerIso_mk,
    kummerModMTateIso_kummerMap]

end FirstChernAndGL

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over $\mathbb{Q}$ with $m = 2$, the matrix $\mathrm{diag}(-1)$ has nontrivial mod-$2$ étale
first Chern class `glFirstChern ℚ 2 1 hm (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1)) ≠ 1`. -/
theorem glFirstChern_spec_rat_nontrivial :
    let hm : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    glFirstChern ℚ 2 1 hm (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1)) ≠ 1 := by
  intro hm h1
  rw [glFirstChern_scalar, kummerFirstChern_eq_one_iff] at h1
  obtain ⟨v, hv⟩ := h1
  have hv2 : (v : ℚ) ^ 2 = -1 := by simpa using congrArg Units.val hv
  linarith [sq_nonneg (v : ℚ)]

/-- Non-vacuity witness for Tate's Steinberg relation over $\mathbb{Q}$ at $m = 2$, $a = 2$:
$c_1^{\mathrm{ét}}(2) \ne 1$ and $c_1^{\mathrm{ét}}(-1) \ne 1$, yet
$c_1^{\mathrm{ét}}(2) \smile c_1^{\mathrm{ét}}(-1) = 0$ in
$H_{\mathrm{cont}}^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$. -/
theorem kummerFirstChern_steinberg_rat_witness :
    let hm : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    kummerFirstChern ℚ 2 hm (Units.mk0 (2 : ℚ) (by norm_num)) ≠ 1 ∧
      kummerFirstChern ℚ 2 hm (Units.mk0 (1 - 2 : ℚ) (by norm_num)) ≠ 1 ∧
      (modMTateTwistMulPairing ℚ 2 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern ℚ 2 hm (Units.mk0 (2 : ℚ) (by norm_num))))
        (Multiplicative.toAdd
          (kummerFirstChern ℚ 2 hm (Units.mk0 (1 - 2 : ℚ) (by norm_num)))) = 0 := by
  intro hm
  have hneg : Units.mk0 (1 - 2 : ℚ) (by norm_num) = (-1 : ℚˣ) := Units.ext (by norm_num)
  refine ⟨?_, ?_, kummerFirstChern_steinberg_one_sub ℚ 2 hm (by norm_num) (by norm_num)⟩
  · intro h1
    rw [kummerFirstChern_eq_one_iff] at h1
    obtain ⟨v, hv⟩ := h1
    have hvq : ((v : ℚ) ^ 2) = 2 := by simpa using congrArg Units.val hv
    have hcop := (v : ℚ).reduced
    have hnum_sq : (v : ℚ).num.natAbs ^ 2 = 2 * (v : ℚ).den ^ 2 := by
      have hrat := congrArg (fun q : ℚ ↦ q * ((v : ℚ).den : ℚ) ^ 2) hvq
      have hnum : (v : ℚ) * ((v : ℚ).den : ℚ) = ((v : ℚ).num : ℚ) := Rat.mul_den_eq_num (v : ℚ)
      have hmul : ((v : ℚ).num : ℚ) ^ 2 = 2 * ((v : ℚ).den : ℚ) ^ 2 := by
        calc ((v : ℚ).num : ℚ) ^ 2 = ((v : ℚ) * ((v : ℚ).den : ℚ)) ^ 2 := by rw [hnum]
          _ = (v : ℚ) ^ 2 * ((v : ℚ).den : ℚ) ^ 2 := by ring
          _ = 2 * ((v : ℚ).den : ℚ) ^ 2 := hrat
      have hz : (v : ℚ).num ^ 2 = 2 * ((v : ℚ).den : ℤ) ^ 2 := by exact_mod_cast hmul
      zify; simpa [sq_abs] using hz
    have h2num : 2 ∣ (v : ℚ).num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨(v : ℚ).den ^ 2, hnum_sq⟩
    obtain ⟨k, hk2⟩ := h2num
    have hden_sq : (v : ℚ).den ^ 2 = 2 * k ^ 2 := by
      rw [hk2, mul_pow] at hnum_sq
      linarith
    have h2den : 2 ∣ (v : ℚ).den :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_sq⟩
    have hg : 2 ∣ Nat.gcd (v : ℚ).num.natAbs (v : ℚ).den := Nat.dvd_gcd ⟨k, hk2⟩ h2den
    rw [hcop] at hg
    exact (by decide : ¬ (2 : ℕ) ∣ 1) hg
  · rw [hneg]
    simpa [glFirstChern_scalar] using glFirstChern_spec_rat_nontrivial

/-- Sharpness witness in characteristic $p$: over $\mathbb{F}_p(t)$, $p$ is not invertible and
$H_{\mathrm{cont}}^1(G_{\mathbb{F}_p(t)}, \mu_p^{\otimes 1})$ collapses to `Subsingleton`. -/
theorem subsingleton_modMTateTwistCohomology_charP (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : RatFunc (ZMod p)) ∧
      Subsingleton (continuousCohomology 1 (modMTateTwistRep (RatFunc (ZMod p)) p 1)) := by
  have hchar : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  refine ⟨by rw [CharP.cast_eq_zero (RatFunc (ZMod p)) p]; exact not_isUnit_zero, ?_⟩
  have hsubK : Subsingleton (TauCeti.KummerCoeff (RatFunc (ZMod p)) p) :=
    TauCeti.subsingleton_kummerCoeff_of_charP
  have hsubT : Subsingleton (ModMTateTwist (RatFunc (ZMod p)) p 1) :=
    (modMTateTwistOneAddEquiv (RatFunc (ZMod p)) p).toEquiv.subsingleton
  exact
    TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (ModMTateTwist (RatFunc (ZMod p)) p 1) 1

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
