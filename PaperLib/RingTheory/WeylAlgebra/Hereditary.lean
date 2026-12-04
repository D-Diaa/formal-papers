module

public import PaperLib.RingTheory.WeylAlgebra.SkewField
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Characteristic Dichotomy for Heredity of the First Weyl Algebra

This module establishes positive-characteristic non-heredity and characteristic-zero heredity of
the first Weyl algebra $A_1(k)$.

## Main declarations

* `WeylAlgebra.not_isRightHereditaryRing_unit_of_charP`,
  `WeylAlgebra.not_isRightHereditaryRing_unit_charP`,
  `WeylAlgebra.not_isHereditary_unit_of_charP`, `WeylAlgebra.not_isHereditary_unit_charP`,
  `WeylAlgebra.not_isHNPRing_unit_charP`: failure of heredity for $A_1(k)$ in positive
  characteristic.
* `WeylAlgebra.isHereditary_unit`, `WeylAlgebra.isRightHereditaryRing_unit`,
  `WeylAlgebra.isHNPRing_unit`: left and right heredity and HNP property of $A_1(k)$ in
  characteristic zero via the Spencer resolution and torsion duality.
-/

public section

open scoped Polynomial TensorProduct nonZeroDivisors

namespace WeylAlgebra

/-! ### Positive-characteristic failure of heredity for $A_1(k)$ -/

section CharPNonHeredity

/-- Over any nontrivial commutative ring `k` of nonzero characteristic `p`, the two-generator
right ideal $X^p A_1(k) + D^p A_1(k)$ is not projective, so `WeylAlgebra k Unit` is not right
hereditary. -/
theorem not_isRightHereditaryRing_unit_of_charP {k : Type*} [CommRing k] [Nontrivial k]
    (p : ℕ) [CharP k p] (hp : p ≠ 0) : ¬ IsRightHereditaryRing (WeylAlgebra k Unit) := by
  intro hHer
  let A₁ := WeylAlgebra k Unit; let x : A₁ := X k () ^ p; let y : A₁ := D k () ^ p
  have hx_comm : ∀ w : A₁, x * w = w * x :=
    fun w ↦ (Subalgebra.mem_center_iff.mp (X_pow_char_mem_center k p ()) w).symm
  have hy_comm : ∀ w : A₁, y * w = w * y :=
    fun w ↦ (Subalgebra.mem_center_iff.mp (D_pow_char_mem_center k p ()) w).symm
  let π : (A₁ × A₁) →ₗ[A₁ᵐᵒᵖ] A₁ :=
    { toFun := fun ab ↦ x * ab.1 + y * ab.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := fun r ab ↦ by
        induction r using MulOpposite.rec' with | h r =>
        change x * (ab.1 * r) + y * (ab.2 * r) = (x * ab.1 + y * ab.2) * r
        rw [add_mul, mul_assoc, mul_assoc] }
  let I : Submodule A₁ᵐᵒᵖ A₁ := LinearMap.range π
  have _ : Module.Projective A₁ᵐᵒᵖ I := isRightHereditaryRing_iff.mp hHer I
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π.rangeRestrict LinearMap.id
    π.surjective_rangeRestrict
  let ix : I := ⟨x, ⟨(1, 0), by simp [π]⟩⟩; let iy : I := ⟨y, ⟨(0, 1), by simp [π]⟩⟩
  have hs_rel : y * (s ix).1 = x * (s iy).1 := by
    have h1 := congrArg (fun z : I ↦ (s z).1)
      (Subtype.ext (hx_comm y) : MulOpposite.op y • ix = MulOpposite.op x • iy)
    simp only [map_smul] at h1; change (s ix).1 * y = (s iy).1 * x at h1
    rwa [← hy_comm, ← hx_comm] at h1
  have hs_id : x * (s ix).1 + y * (s ix).2 = x := by
    simpa [π, ix] using congrArg Subtype.val (LinearMap.congr_fun hs ix)
  have hx_eq : x = X k () ^ (p * 1) * D k () ^ (p * 0) := by simp [x]
  have hy_eq : y = X k () ^ (p * 0) * D k () ^ (p * 1) := by simp [y]
  have hp_not_le : ¬ p ≤ 0 := by omega
  have hu00 : pbwCoeff (s ix).1 0 0 = 1 := by
    have hc := congrArg (fun w ↦ pbwCoeff w p 0) hs_id
    rw [pbwCoeff_add, hx_eq, hy_eq, pbwCoeff_center_monomial_mul, pbwCoeff_center_monomial_mul,
      pbwCoeff_X_pow_mul_D_pow] at hc
    simpa [hp_not_le] using hc
  have hc := congrArg (fun w ↦ pbwCoeff w 0 p) hs_rel
  rw [hx_eq, hy_eq, pbwCoeff_center_monomial_mul, pbwCoeff_center_monomial_mul] at hc
  simp [hp_not_le, hu00] at hc

/-- Over any field `k` of prime characteristic `p > 0`, `WeylAlgebra k Unit` is not right
hereditary. -/
theorem not_isRightHereditaryRing_unit_charP {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : ¬ IsRightHereditaryRing (WeylAlgebra k Unit) :=
  not_isRightHereditaryRing_unit_of_charP p (Fact.out : p.Prime).ne_zero

/-- Over any nontrivial commutative ring `k` of nonzero characteristic `p`, `WeylAlgebra k Unit`
is not left hereditary. -/
theorem not_isHereditary_unit_of_charP {k : Type*} [CommRing k] [Nontrivial k]
    (p : ℕ) [CharP k p] (hp : p ≠ 0) : ¬ Ring.IsHereditary (WeylAlgebra k Unit) := fun hHer ↦
  not_isRightHereditaryRing_unit_of_charP p hp
    (isRightHereditaryRing_iff_isHereditary_mulOpposite.mpr
      ((transposeAlgEquiv k Unit).toRingEquiv.isHereditary_iff.mp hHer))

/-- Over any field `k` of prime characteristic `p > 0`, `WeylAlgebra k Unit` is not left
hereditary. -/
theorem not_isHereditary_unit_charP {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ Ring.IsHereditary (WeylAlgebra k Unit) :=
  not_isHereditary_unit_of_charP p (Fact.out : p.Prime).ne_zero

/-- Over any field `k` of prime characteristic `p > 0`, `WeylAlgebra k Unit` is not an HNP ring.
-/
theorem not_isHNPRing_unit_charP {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ IsHNPRing (WeylAlgebra k Unit) :=
  fun h ↦ not_isRightHereditaryRing_unit_charP p h.isRightHereditaryRing

end CharPNonHeredity

/-! ### Characteristic-zero heredity of $A_1(k)$ -/

section CharZeroHeredity

@[ext] private structure LeftPolyXMod (k M : Type*) where raw : M

private noncomputable instance instAddCommGroupLeftPolyXMod {k M : Type*} [AddCommGroup M] :
    AddCommGroup (LeftPolyXMod k M) :=
  (Equiv.mk LeftPolyXMod.raw LeftPolyXMod.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

private noncomputable instance instModuleBaseLeftPolyXMod {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] : Module k (LeftPolyXMod k M) :=
  (AddEquiv.mk (Equiv.mk LeftPolyXMod.raw LeftPolyXMod.mk (fun _ ↦ rfl) (fun _ ↦ rfl))
    fun _ _ ↦ rfl).module k

private noncomputable instance instSMulPolyLeftPolyXMod {k M : Type*} [CommRing k]
    [SMul (WeylAlgebra k Unit) M] : SMul k[X] (LeftPolyXMod k M) :=
  ⟨fun p m ↦ ⟨ofPolynomialX k p • m.raw⟩⟩

private noncomputable instance instModulePolyLeftPolyXMod {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module (WeylAlgebra k Unit) M] : Module k[X] (LeftPolyXMod k M) where
  one_smul m := LeftPolyXMod.ext (by change ofPolynomialX k 1 • m.raw = m.raw; simp)
  mul_smul p q m := LeftPolyXMod.ext (by
    change ofPolynomialX k (p * q) • m.raw = ofPolynomialX k p • (ofPolynomialX k q • m.raw)
    rw [map_mul, mul_smul])
  smul_zero p := LeftPolyXMod.ext (smul_zero (ofPolynomialX k p))
  smul_add p a b := LeftPolyXMod.ext (smul_add (ofPolynomialX k p) a.raw b.raw)
  add_smul p q m := LeftPolyXMod.ext (by
    change ofPolynomialX k (p + q) • m.raw = ofPolynomialX k p • m.raw + ofPolynomialX k q • m.raw
    rw [map_add, add_smul])
  zero_smul m := LeftPolyXMod.ext (by change ofPolynomialX k 0 • m.raw = 0; simp)

private instance instIsScalarTowerLeftPolyXMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [Module (WeylAlgebra k Unit) M] [IsScalarTower k (WeylAlgebra k Unit) M] :
    IsScalarTower k k[X] (LeftPolyXMod k M) :=
  ⟨fun c p m ↦ LeftPolyXMod.ext (by
    change ofPolynomialX k (c • p) • m.raw = c • (ofPolynomialX k p • m.raw)
    rw [map_smul, smul_assoc])⟩

private theorem projective_leftPolyXMod_ideal {k : Type*} [Field k]
    (I : Ideal (WeylAlgebra k Unit)) : Module.Projective k[X] (LeftPolyXMod k I) := by
  let e := oreExtensionAlgEquiv k
  let lce :=
    TauCeti.OreExtension.leftCoeffLinearEquiv (σ := AlgHom.id k k[X]) (δ := polyDerivSigma k)
  let eFree : LeftPolyXMod k (WeylAlgebra k Unit) ≃ₗ[k[X]] (ℕ →₀ k[X]) :=
    { toFun := fun m ↦ lce (e m.raw), invFun := fun f ↦ ⟨e.symm (lce.symm f)⟩
      left_inv := fun m ↦ LeftPolyXMod.ext (by
        change e.symm (lce.symm (lce (e m.raw))) = m.raw
        rw [lce.symm_apply_apply, e.symm_apply_apply])
      right_inv := fun f ↦ by
        change lce (e (e.symm (lce.symm f))) = f; rw [e.apply_symm_apply, lce.apply_symm_apply]
      map_add' := fun a b ↦ by
        change lce (e (a.raw + b.raw)) = lce (e a.raw) + lce (e b.raw); rw [map_add, map_add]
      map_smul' := fun p m ↦ Finsupp.ext fun n ↦ by
        change (lce (e (ofPolynomialX k p * m.raw))) n = p * (lce (e m.raw)) n
        rw [TauCeti.OreExtension.leftCoeffLinearEquiv_apply,
          TauCeti.OreExtension.leftCoeffLinearEquiv_apply]
        have hp : e (ofPolynomialX k p) = TauCeti.OreExtension.C p := by
          rw [← ofOreExtensionAlgHom_C, ← oreExtensionAlgEquiv_symm_apply]
          exact e.apply_symm_apply _
        rw [← TauCeti.OreExtension.coeff_def, ← TauCeti.OreExtension.coeff_def, map_mul, hp,
          TauCeti.OreExtension.coeff_C_mul] }
  let _ : Module.Projective k[X] (LeftPolyXMod k (WeylAlgebra k Unit)) :=
    Module.Projective.of_equiv eFree.symm
  let _ : Ring.IsHereditary k[X] := IsPrincipalIdealRing.isHereditary
  let j : LeftPolyXMod k I →ₗ[k[X]] LeftPolyXMod k (WeylAlgebra k Unit) :=
    { toFun := fun x ↦ ⟨x.raw.1⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hj : Function.Injective j := fun _ _ h ↦
    LeftPolyXMod.ext (Subtype.ext (congrArg LeftPolyXMod.raw h))
  let _ : Module.Projective k[X] (LinearMap.range j) :=
    Ring.IsHereditary.projective_of_submodule' (LinearMap.range j)
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective j hj).symm

@[ext] private structure SpencerMod (k N : Type*) [AddCommGroup N] where toFinsupp : ℕ →₀ N

private noncomputable instance instAddCommGroupSpencerMod {k N : Type*} [AddCommGroup N] :
    AddCommGroup (SpencerMod k N) :=
  (Equiv.mk SpencerMod.toFinsupp SpencerMod.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

private noncomputable instance instModuleBaseSpencerMod {k N : Type*} [Field k] [AddCommGroup N]
    [Module k N] : Module k (SpencerMod k N) :=
  (AddEquiv.mk (Equiv.mk SpencerMod.toFinsupp SpencerMod.mk (fun _ ↦ rfl) (fun _ ↦ rfl))
    fun _ _ ↦ rfl).module k

private noncomputable def spencerEndAlgHom (k N : Type*) [Field k] [AddCommGroup N] [Module k N]
    [Module k[X] N] [IsScalarTower k k[X] N] : WeylAlgebra k Unit →ₐ[k] Module.End k (ℕ →₀ N) :=
  let mulX : N →ₗ[k] N := (Algebra.lsmul k k N (Polynomial.X : k[X])).restrictScalars k
  let xOp : (ℕ →₀ N) →ₗ[k] (ℕ →₀ N) := Finsupp.lsum k fun j : ℕ ↦
    (Finsupp.lsingle j).comp mulX - (j : k) • Finsupp.lsingle (j - 1)
  let dOp : (ℕ →₀ N) →ₗ[k] (ℕ →₀ N) := Finsupp.lmapDomain N k Nat.succ
  lift k ⟨(fun _ ↦ xOp, fun _ ↦ dOp), ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim,
    fun _ ↦ Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      cases j
      · simp [xOp, dOp, mulX, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      · simp [xOp, dOp, mulX, Finsupp.lmapDomain_apply, map_sub, map_add,
          Finsupp.mapDomain_single, add_smul, Nat.add_comm]; abel⟩⟩

private theorem spencerEndAlgHom_X {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    [Module k[X] N] [IsScalarTower k k[X] N] (j : ℕ) (y : N) :
    spencerEndAlgHom k N (X k ()) (Finsupp.single j y) =
      Finsupp.single j ((Polynomial.X : k[X]) • y) - (j : k) • Finsupp.single (j - 1) y := by
  change (lift k _ (X k ()) : Module.End k (ℕ →₀ N)) (Finsupp.single j y) = _
  rw [lift_X]; simp [Algebra.lsmul_coe]

private theorem spencerEndAlgHom_D {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    [Module k[X] N] [IsScalarTower k k[X] N] (j : ℕ) (y : N) :
    spencerEndAlgHom k N (D k ()) (Finsupp.single j y) = Finsupp.single (j + 1) y := by
  change (lift k _ (D k ()) : Module.End k (ℕ →₀ N)) (Finsupp.single j y) = _
  rw [lift_D]; simp [Finsupp.lmapDomain_apply]

private noncomputable instance instSMulSpencerMod {k N : Type*} [Field k] [AddCommGroup N]
    [Module k N] [Module k[X] N] [IsScalarTower k k[X] N] :
    SMul (WeylAlgebra k Unit) (SpencerMod k N) :=
  ⟨fun w v ↦ ⟨spencerEndAlgHom k N w v.toFinsupp⟩⟩

private noncomputable instance instModuleSpencerMod {k N : Type*} [Field k] [AddCommGroup N]
    [Module k N] [Module k[X] N] [IsScalarTower k k[X] N] :
    Module (WeylAlgebra k Unit) (SpencerMod k N) where
  one_smul v := SpencerMod.ext (by change spencerEndAlgHom k N 1 v.toFinsupp = _; rw [map_one]; rfl)
  mul_smul a b v := SpencerMod.ext (by
    change spencerEndAlgHom k N (a * b) v.toFinsupp = _; rw [map_mul]; rfl)
  smul_zero w := SpencerMod.ext (map_zero (spencerEndAlgHom k N w))
  smul_add w a b := SpencerMod.ext (map_add (spencerEndAlgHom k N w) a.toFinsupp b.toFinsupp)
  add_smul a b v := SpencerMod.ext (by
    change spencerEndAlgHom k N (a + b) v.toFinsupp = _; rw [map_add]; rfl)
  zero_smul v := SpencerMod.ext (by
    change spencerEndAlgHom k N 0 v.toFinsupp = _; rw [map_zero]; rfl)

private instance instIsScalarTowerSpencerMod {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    [Module k[X] N] [IsScalarTower k k[X] N] :
    IsScalarTower k (WeylAlgebra k Unit) (SpencerMod k N) :=
  IsScalarTower.of_algebraMap_smul fun c v ↦ SpencerMod.ext (by
    change spencerEndAlgHom k N (algebraMap k _ c) v.toFinsupp = c • v.toFinsupp
    rw [AlgHom.commutes]; rfl)

private theorem weyl_linearMap_comm {k M₁ M₂ : Type*} [Field k] [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂] (ρ₁ : WeylAlgebra k Unit →ₐ[k] Module.End k M₁)
    (ρ₂ : WeylAlgebra k Unit →ₐ[k] Module.End k M₂) (F : M₁ →ₗ[k] M₂)
    (hX : F.comp (ρ₁ (X k ())) = (ρ₂ (X k ())).comp F)
    (hD : F.comp (ρ₁ (D k ())) = (ρ₂ (D k ())).comp F) (w : WeylAlgebra k Unit) :
    F.comp (ρ₁ w) = (ρ₂ w).comp F := by
  induction w using WeylAlgebra.induction_on with
  | halg c => ext v; simp [AlgHom.commutes]
  | hX _ => exact hX
  | hD _ => exact hD
  | hadd a b ha hb =>
    ext v; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
    have h1 := LinearMap.congr_fun ha v; have h2 := LinearMap.congr_fun hb v
    simp only [LinearMap.comp_apply] at h1 h2; rw [h1, h2]
  | hmul a b ha hb =>
    ext v; simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp]
    have h1 := LinearMap.congr_fun hb v; have h2 := LinearMap.congr_fun ha (ρ₁ b v)
    simp only [LinearMap.comp_apply] at h1 h2; rw [h2, h1]

private noncomputable def spencerMap {k N₁ N₂ : Type*} [Field k] [AddCommGroup N₁] [Module k N₁]
    [Module k[X] N₁] [IsScalarTower k k[X] N₁] [AddCommGroup N₂] [Module k N₂] [Module k[X] N₂]
    [IsScalarTower k k[X] N₂] (f : N₁ →ₗ[k[X]] N₂) :
    SpencerMod k N₁ →ₗ[WeylAlgebra k Unit] SpencerMod k N₂ :=
  let F₀ : (ℕ →₀ N₁) →ₗ[k] (ℕ →₀ N₂) := Finsupp.mapRange.linearMap (f.restrictScalars k)
  have hcomm := weyl_linearMap_comm (spencerEndAlgHom k N₁) (spencerEndAlgHom k N₂) F₀
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      simp [F₀, spencerEndAlgHom_X, map_sub, f.map_smul])
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by simp [F₀, spencerEndAlgHom_D])
  { toFun := fun v ↦ ⟨F₀ v.toFinsupp⟩
    map_add' := fun a b ↦ SpencerMod.ext (map_add F₀ a.toFinsupp b.toFinsupp)
    map_smul' := fun w v ↦ SpencerMod.ext (LinearMap.congr_fun (hcomm w) v.toFinsupp) }

private theorem spencerMap_comp {k M₁ M₂ M₃ : Type*} [Field k] [AddCommGroup M₁] [Module k M₁]
    [Module k[X] M₁] [IsScalarTower k k[X] M₁] [AddCommGroup M₂] [Module k M₂] [Module k[X] M₂]
    [IsScalarTower k k[X] M₂] [AddCommGroup M₃] [Module k M₃] [Module k[X] M₃]
    [IsScalarTower k k[X] M₃] (g : M₂ →ₗ[k[X]] M₃) (f : M₁ →ₗ[k[X]] M₂) (v : SpencerMod k M₁) :
    spencerMap g (spencerMap f v) = spencerMap (g.comp f) v :=
  SpencerMod.ext (Finsupp.ext fun _ ↦ rfl)

private theorem spencerMod_projective_ideal {k : Type*} [Field k]
    (I : Ideal (WeylAlgebra k Unit)) :
    Module.Projective (WeylAlgebra k Unit) (SpencerMod k (LeftPolyXMod k I)) := by
  classical
  let A₁ := WeylAlgebra k Unit; let N := LeftPolyXMod k I
  let _ : Module.Projective k[X] N := projective_leftPolyXMod_ideal I
  obtain ⟨sB, hsB⟩ := Module.projective_def'.mp ‹Module.Projective k[X] N›
  have hunit_smul : ∀ (j : ℕ) (p : k[X]),
      ((D k () ^ j * ofPolynomialX k p) •
        (⟨Finsupp.single 0 (1 : k[X])⟩ : SpencerMod k k[X])) =
        ⟨Finsupp.single j p⟩ := fun j p ↦ by
    have hp0 : ofPolynomialX k p • (⟨Finsupp.single 0 (1 : k[X])⟩ : SpencerMod k k[X]) =
        ⟨Finsupp.single 0 p⟩ := by
      have hcomp : ∀ q r : k[X], ofPolynomialX k q • (⟨Finsupp.single 0 r⟩ : SpencerMod k k[X]) =
          ⟨Finsupp.single 0 (q * r)⟩ := fun q r ↦ by
        induction q using Polynomial.induction_on' generalizing r with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, add_smul, ih₁, ih₂, add_mul]
          exact SpencerMod.ext (Finsupp.single_add 0 _ _).symm
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ofPolynomialX_X, mul_smul]
          have hpow : ∀ n : ℕ, (X k () ^ n) • (⟨Finsupp.single 0 r⟩ : SpencerMod k k[X]) =
              ⟨Finsupp.single 0 (Polynomial.X ^ n * r)⟩ := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', mul_smul, ih]; apply SpencerMod.ext
              change spencerEndAlgHom k k[X] (X k ()) (Finsupp.single 0 _) = _
              rw [spencerEndAlgHom_X]; simp [smul_eq_mul, ← mul_assoc, ← pow_succ']
          rw [hpow, show ofPolynomialX k (Polynomial.C c) = algebraMap k A₁ c by
              rw [← Polynomial.algebraMap_eq, AlgHom.commutes], algebraMap_smul]
          apply SpencerMod.ext; change c • Finsupp.single 0 (Polynomial.X ^ m * r) = _
          rw [Finsupp.smul_single, Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc]
      simpa using hcomp p 1
    rw [mul_smul, hp0]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, ih]; apply SpencerMod.ext
      change spencerEndAlgHom k k[X] (D k ()) (Finsupp.single j p) = _; rw [spencerEndAlgHom_D]
  let ψ : A₁ →ₗ[k] (ℕ →₀ k[X]) :=
    { toFun := fun w ↦ (w • (⟨Finsupp.single 0 (1 : k[X])⟩ : SpencerMod k k[X])).toFinsupp
      map_add' := fun a b ↦ by
        change ((a + b) • _ : SpencerMod k k[X]).toFinsupp = _; rw [add_smul]; rfl
      map_smul' := fun c w ↦ by
        change ((c • w) • _ : SpencerMod k k[X]).toFinsupp = _; rw [smul_assoc]; rfl }
  let bwd₁ : (ℕ →₀ k[X]) →ₗ[k] A₁ := Finsupp.lsum k fun j : ℕ ↦
    (LinearMap.mulLeft k (D k () ^ j)).comp (ofPolynomialX k).toLinearMap
  have hψ_bwd : ψ.comp bwd₁ = LinearMap.id := Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun p ↦ by
    change (bwd₁ (Finsupp.single j p) • _ : SpencerMod k k[X]).toFinsupp = Finsupp.single j p
    simp only [bwd₁, Finsupp.lsum_single, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply]
    exact congrArg SpencerMod.toFinsupp (hunit_smul j p)
  have hbwd_surj : Function.Surjective bwd₁ := by
    have hclosed : ∀ w : A₁, ∀ v ∈ LinearMap.range bwd₁, w * v ∈ LinearMap.range bwd₁ :=
      fun w ↦ by
      induction w using WeylAlgebra.induction_on with
      | halg c =>
        intro v hv; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact (LinearMap.range bwd₁).smul_mem c hv
      | hX _ =>
        rintro _ ⟨g, rfl⟩
        refine Finsupp.induction g ⟨0, by simp⟩ fun j p g' _ _ ihg ↦ ?_
        rw [map_add, mul_add]; refine (LinearMap.range bwd₁).add_mem ?_ ihg
        have hXD : X k () * D k () ^ j = D k () ^ j * X k () - j • D k () ^ (j - 1) := by
          rw [D_pow_mul_X_self () j, add_sub_cancel_right]
        refine ⟨Finsupp.single j (Polynomial.X * p) - (j : k) • Finsupp.single (j - 1) p, ?_⟩
        simp only [bwd₁, map_sub, map_smul, Finsupp.lsum_single, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
        rw [← mul_assoc (X k ()), hXD, sub_mul, mul_assoc, ← ofPolynomialX_X, ← map_mul,
          ← Nat.cast_smul_eq_nsmul k, smul_mul_assoc, Algebra.smul_def]
      | hD _ =>
        rintro _ ⟨g, rfl⟩
        refine Finsupp.induction g ⟨0, by simp⟩ fun j p g' _ _ ihg ↦ ?_
        rw [map_add, mul_add]
        exact (LinearMap.range bwd₁).add_mem ⟨Finsupp.single (j + 1) p, by simp [bwd₁, pow_succ']⟩
          ihg
      | hadd _ _ h1 h2 =>
        intro v hv; rw [add_mul]; exact (LinearMap.range bwd₁).add_mem (h1 v hv) (h2 v hv)
      | hmul _ _ ha hb => intro v hv; rw [mul_assoc]; exact ha _ (hb v hv)
    exact fun w ↦ by simpa using hclosed w 1 ⟨Finsupp.single 0 1, by simp [bwd₁]⟩
  have hbwd_ψ : ∀ w : A₁, bwd₁ (ψ w) = w := fun w ↦ by
    obtain ⟨g, rfl⟩ := hbwd_surj w; exact congrArg bwd₁ (LinearMap.congr_fun hψ_bwd g)
  let Ψ : (N →₀ A₁) →ₗ[A₁] SpencerMod k (N →₀ k[X]) :=
    Finsupp.linearCombination A₁ fun y ↦ ⟨Finsupp.single 0 (Finsupp.single y 1)⟩
  have hΨ_single : ∀ (y : N) (w : A₁),
      Ψ (Finsupp.single y w) = spencerMap (Finsupp.lsingle y) ⟨ψ w⟩ := fun y w ↦ by
    rw [Finsupp.linearCombination_single]
    have h0 : (⟨Finsupp.single 0 (Finsupp.single y (1 : k[X]))⟩ : SpencerMod k (N →₀ k[X])) =
        spencerMap (Finsupp.lsingle y) ⟨Finsupp.single 0 1⟩ :=
      SpencerMod.ext (by simp [spencerMap])
    rw [h0, ← LinearMap.map_smul]; rfl
  have hΨ_coord : ∀ (f : N →₀ A₁) (y : N),
      spencerMap (Finsupp.lapply y) (Ψ f) = ⟨ψ (f y)⟩ := fun f y ↦ by
    have hsp : ∀ (g : k[X] →ₗ[k[X]] k[X]) (v : SpencerMod k k[X]) (j : ℕ),
        (spencerMap g v).toFinsupp j = g (v.toFinsupp j) := fun _ _ _ ↦ rfl
    refine Finsupp.induction f (by simp [ψ]) fun y' w f' hy' _ ih ↦ ?_
    rw [map_add, map_add, hΨ_single, spencerMap_comp, ih, Finsupp.add_apply, map_add]
    by_cases hy : y' = y
    · subst hy
      have hid : ((Finsupp.lapply y').comp (Finsupp.lsingle y') : k[X] →ₗ[k[X]] k[X]) =
          LinearMap.id := LinearMap.ext fun p ↦ by simp
      rw [hid, Finsupp.single_eq_same]
      have hid_sp : spencerMap LinearMap.id ⟨ψ w⟩ = ⟨ψ w⟩ :=
        SpencerMod.ext (Finsupp.ext fun j ↦ by rw [hsp]; rfl)
      rw [hid_sp]; rfl
    · have hzero : ((Finsupp.lapply y).comp (Finsupp.lsingle y') : k[X] →ₗ[k[X]] k[X]) = 0 :=
        LinearMap.ext fun p ↦ by simp [hy]
      rw [hzero, Finsupp.single_eq_of_ne (Ne.symm hy), map_zero]
      have hzero_sp : spencerMap (0 : k[X] →ₗ[k[X]] k[X]) ⟨ψ w⟩ = 0 :=
        SpencerMod.ext (Finsupp.ext fun j ↦ by rw [hsp]; rfl)
      rw [hzero_sp, zero_add, zero_add]
  have hΨ_inj : Function.Injective Ψ := fun f₁ f₂ h ↦ Finsupp.ext fun y ↦ by
    rw [← hbwd_ψ (f₁ y), ← hbwd_ψ (f₂ y)]
    exact congrArg bwd₁
      (congrArg SpencerMod.toFinsupp ((hΨ_coord f₁ y).symm.trans (by rw [h, hΨ_coord])))
  have hΨ_surj : Function.Surjective Ψ := fun ⟨g⟩ ↦ by
    refine Finsupp.induction g ⟨0, SpencerMod.ext (by rw [map_zero]; rfl)⟩
      fun j h g' _ _ ⟨f', hf'⟩ ↦ ?_
    have hh : ∃ fh : N →₀ A₁, Ψ fh = ⟨Finsupp.single j h⟩ := by
      refine Finsupp.induction h ⟨0, SpencerMod.ext (by rw [map_zero, Finsupp.single_zero]; rfl)⟩
        fun y p h' _ _ ⟨fh', hfh'⟩ ↦ ?_
      refine ⟨Finsupp.single y (D k () ^ j * ofPolynomialX k p) + fh', ?_⟩
      rw [map_add, hΨ_single, hfh']; apply SpencerMod.ext
      change (spencerMap (Finsupp.lsingle y) ⟨ψ (D k () ^ j * ofPolynomialX k p)⟩).toFinsupp +
        Finsupp.single j h' = Finsupp.single j (Finsupp.single y p + h')
      have hjp : (⟨ψ (D k () ^ j * ofPolynomialX k p)⟩ : SpencerMod k k[X]) =
          ⟨Finsupp.single j p⟩ := hunit_smul j p
      rw [hjp, Finsupp.single_add]; simp [spencerMap]
    obtain ⟨fh, hfh⟩ := hh; exact ⟨fh + f', by rw [map_add, hfh, hf']; exact SpencerMod.ext rfl⟩
  let _ : Module.Projective A₁ (SpencerMod k (N →₀ k[X])) :=
    Module.Projective.of_equiv (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩)
  refine Module.Projective.of_split (spencerMap sB)
    (spencerMap (Finsupp.linearCombination k[X] id)) (LinearMap.ext fun v ↦ ?_)
  rw [LinearMap.comp_apply, spencerMap_comp, hsB]; exact SpencerMod.ext (by simp [spencerMap])

private theorem projective_ker_of_ideal {k : Type*} [Field k] {r : ℕ}
    {I : Ideal (WeylAlgebra k Unit)} (π : (Fin r → WeylAlgebra k Unit) →ₗ[WeylAlgebra k Unit] I)
    (hπ : Function.Surjective π) : Module.Projective (WeylAlgebra k Unit) (LinearMap.ker π) := by
  let A₁ := WeylAlgebra k Unit; let N := LeftPolyXMod k I; let P₁ := SpencerMod k N
  let _ : Module.Projective A₁ P₁ := spencerMod_projective_ideal I
  let μ_step : ℕ → N →ₗ[k] I := fun j ↦
    { toFun := fun y ↦ (D k () ^ j) • y.raw, map_add' := fun a b ↦ smul_add _ a.raw b.raw
      map_smul' := fun c y ↦ Subtype.ext (by
        change (D k () ^ j) * (c • y.raw.1) = c • ((D k () ^ j) * y.raw.1); rw [mul_smul_comm]) }
  let μ₀ : (ℕ →₀ N) →ₗ[k] I := Finsupp.lsum k μ_step
  let ρI := (Algebra.lsmul k k I : A₁ →ₐ[k] Module.End k I)
  have hμ_comm := weyl_linearMap_comm (spencerEndAlgHom k N) ρI μ₀
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, spencerEndAlgHom_X, map_sub,
        map_smul, μ₀, Finsupp.lsum_single, ρI, Algebra.lsmul_apply]
      have hXD : X k () * D k () ^ j = D k () ^ j * X k () - j • D k () ^ (j - 1) := by
        rw [D_pow_mul_X_self () j, add_sub_cancel_right]
      have hyX : ((Polynomial.X : k[X]) • y).raw = X k () • y.raw := by
        change ofPolynomialX k Polynomial.X • y.raw = _; rw [ofPolynomialX_X]
      dsimp only [μ_step, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hyX, ← mul_smul, ← mul_smul, hXD, sub_smul, ← Nat.cast_smul_eq_nsmul k, smul_assoc])
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, spencerEndAlgHom_D, μ₀,
        Finsupp.lsum_single, ρI, Algebra.lsmul_apply]
      dsimp only [μ_step, LinearMap.coe_mk, AddHom.coe_mk]; rw [pow_succ', mul_smul])
  let μ : P₁ →ₗ[A₁] I :=
    { toFun := fun v ↦ μ₀ v.toFinsupp, map_add' := fun a b ↦ map_add μ₀ a.toFinsupp b.toFinsupp
      map_smul' := fun w v ↦ LinearMap.congr_fun (hμ_comm w) v.toFinsupp }
  have hμ_surj : Function.Surjective μ := fun x ↦ ⟨⟨Finsupp.single 0 ⟨x⟩⟩, Subtype.ext (by
    change (μ₀ (Finsupp.single 0 ⟨x⟩)).1 = x.1; rw [Finsupp.lsum_single]; simp [μ_step])⟩
  let dN : N →ₗ[k] N :=
    { toFun := fun y ↦ ⟨D k () • y.raw⟩
      map_add' := fun a b ↦ LeftPolyXMod.ext (smul_add _ a.raw b.raw)
      map_smul' := fun c y ↦ LeftPolyXMod.ext (Subtype.ext (by
        change D k () * (c • y.raw.1) = c • (D k () * y.raw.1); rw [mul_smul_comm])) }
  let α₀ : (ℕ →₀ N) →ₗ[k] (ℕ →₀ N) :=
    Finsupp.lsum k fun j : ℕ ↦ Finsupp.lsingle (j + 1) - (Finsupp.lsingle j).comp dN
  have hα_comm := weyl_linearMap_comm (spencerEndAlgHom k N) (spencerEndAlgHom k N) α₀
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      have hDX : dN ((Polynomial.X : k[X]) • y) = (Polynomial.X : k[X]) • dN y + y :=
        LeftPolyXMod.ext (by
          change D k () • (ofPolynomialX k Polynomial.X • y.raw) =
            ofPolynomialX k Polynomial.X • (D k () • y.raw) + y.raw
          rw [ofPolynomialX_X, ← mul_smul, D_mul_X_self, add_smul, one_smul, mul_smul])
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, spencerEndAlgHom_X, map_sub,
        map_smul, α₀, Finsupp.lsum_single, LinearMap.sub_apply, hDX, Finsupp.single_add]
      cases j with
      | zero => simp [sub_eq_add_neg]; abel
      | succ n =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
          Finsupp.smul_single, sub_eq_add_neg, smul_add, smul_neg]; abel)
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by simp [α₀, spencerEndAlgHom_D, map_sub])
  let α' : P₁ →ₗ[A₁] P₁ :=
    { toFun := fun v ↦ ⟨α₀ v.toFinsupp⟩
      map_add' := fun a b ↦ SpencerMod.ext (map_add α₀ a.toFinsupp b.toFinsupp)
      map_smul' := fun w v ↦ SpencerMod.ext (LinearMap.congr_fun (hα_comm w) v.toFinsupp) }
  have hμα : μ.comp α' = 0 := LinearMap.ext fun v ↦ by
    change μ₀ (α₀ v.toFinsupp) = 0
    have h0 : μ₀.comp α₀ = 0 := Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun y ↦ by
      change μ₀ (α₀ (Finsupp.single j y)) = 0
      simp only [α₀, Finsupp.lsum_single, LinearMap.sub_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply, map_sub, μ₀, μ_step, dN]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [← mul_smul, pow_succ, sub_self]
    exact LinearMap.congr_fun h0 v.toFinsupp
  have hα_inj : Function.Injective α' := fun u v huv ↦ by
    by_contra hne
    have hg : (u - v).toFinsupp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (SpencerMod.ext h0))
    set g := (u - v).toFinsupp; let m := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    have hm_mem : m ∈ g.support := Finset.max'_mem _ _
    have hαg : α₀ g = 0 := by
      have := congrArg SpencerMod.toFinsupp (sub_eq_zero.mpr huv); rwa [← map_sub] at this
    have hcoeff : (α₀ g) (m + 1) = g m := by
      change (g.sum fun j y ↦ Finsupp.single (j + 1) y - Finsupp.single j (dN y)) (m + 1) = g m
      rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single m (fun j hj hjm ↦ by
          have hlt : j < m := lt_of_le_of_ne (Finset.le_max' _ j hj) hjm
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (by omega),
            Finsupp.single_eq_of_ne (by omega), sub_zero]) (fun h ↦ (h hm_mem).elim)]
      simp
    exact (Finsupp.mem_support_iff.mp hm_mem) (by rw [← hcoeff, hαg, Finsupp.zero_apply])
  have h_exact : LinearMap.ker μ ≤ LinearMap.range α' := by
    suffices hbound : ∀ (M : ℕ) (v : P₁), (∀ i ∈ v.toFinsupp.support, i < M) →
        μ v = 0 → v ∈ LinearMap.range α' from fun v hv ↦
      hbound (v.toFinsupp.support.sup id + 1) v
        (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hv
    intro M; induction M with
    | zero =>
      intro v hv _
      exact (SpencerMod.ext (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem
        fun i hi ↦ by have := hv i hi; omega)) : v = 0) ▸ ⟨0, map_zero α'⟩
    | succ m ih =>
      intro v hv hμv; rcases m with _ | k₀
      · have hsupp : ∀ i ∈ v.toFinsupp.support, i = 0 := fun i hi ↦ by have := hv i hi; omega
        have hv_eq : v.toFinsupp = Finsupp.single 0 (v.toFinsupp 0) := by
          ext i; rcases eq_or_ne i 0 with rfl | hi
          · simp
          · simp [hi, Finsupp.notMem_support_iff.mp fun hmem ↦ hi (hsupp i hmem)]
        have hy0 : v.toFinsupp 0 = 0 := LeftPolyXMod.ext <| Subtype.ext <| by
          have h0 : (μ₀ v.toFinsupp).1 = 0 := congrArg Subtype.val hμv
          rw [hv_eq, show μ₀ (Finsupp.single 0 (v.toFinsupp 0)) = μ_step 0 (v.toFinsupp 0) from
            Finsupp.lsum_single _ _ _ _, show (μ_step 0 (v.toFinsupp 0)).1 =
            (v.toFinsupp 0).raw.1 by simp [μ_step]] at h0
          exact h0
        exact (SpencerMod.ext (by
          change v.toFinsupp = (0 : ℕ →₀ N); rw [hv_eq, hy0, Finsupp.single_zero]) : v = 0) ▸
          ⟨0, map_zero α'⟩
      · let u : P₁ := ⟨Finsupp.single k₀ (v.toFinsupp (k₀ + 1))⟩; let v' : P₁ := v - α' u
        have hv'_supp : ∀ i ∈ v'.toFinsupp.support, i < k₀ + 1 := fun i hi ↦ by
          by_contra hge; rcases eq_or_ne i (k₀ + 1) with rfl | hne
          · apply Finsupp.mem_support_iff.mp hi
            change v.toFinsupp (k₀ + 1) - (α₀ u.toFinsupp) (k₀ + 1) = 0; simp [u, α₀]
          · apply Finsupp.mem_support_iff.mp hi
            have hv_i : v.toFinsupp i = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ by
              have := hv i hmem; omega
            change v.toFinsupp i - (α₀ u.toFinsupp) i = 0
            simp [hv_i, u, α₀, show k₀ + 1 ≠ i by omega, show k₀ ≠ i by omega]
        have hμv' : μ v' = 0 := by
          rw [map_sub, hμv, zero_sub, neg_eq_zero]; exact LinearMap.congr_fun hμα u
        obtain ⟨w, hw⟩ := ih v' hv'_supp hμv'; exact ⟨w + u, by rw [map_add, hw, sub_add_cancel]⟩
  let _ : Module.Projective A₁ (LinearMap.ker μ) := Module.Projective.of_equiv
    ((LinearEquiv.ofInjective α' hα_inj).trans (LinearEquiv.ofEq _ _
      (le_antisymm (fun _ ⟨u, hu⟩ ↦ hu ▸ LinearMap.congr_fun hμα u) h_exact)))
  exact LinearMap.projective_ker_of_projective_ker π hπ μ hμ_surj

private theorem exists_right_polyX_extension_ker {k : Type*} [Field k] [CharZero k] {r : ℕ}
    {I : Ideal (WeylAlgebra k Unit)} (π : (Fin r → WeylAlgebra k Unit) →ₗ[WeylAlgebra k Unit] I)
    (φ : LinearMap.ker π →ₗ[WeylAlgebra k Unit] WeylAlgebra k Unit) :
    ∃ (p : k[X]), p ≠ 0 ∧ ∃ b : Fin r → WeylAlgebra k Unit,
      ∀ x : LinearMap.ker π, φ x * ofPolynomialX k p = ∑ j, x.1 j * b j := by
  classical
  let A₁ := WeylAlgebra k Unit; let R := ratFuncOre k k; let f₀ := ofPolySkewRatFunc k k
  let e : A₁ ≃ₐ[k] TauCeti.OreExtension (AlgHom.id k k[X]) (polyDerivOver k k) :=
    (Algebra.TensorProduct.lid k A₁).symm.trans (tensorWeylUnitAlgEquiv k k)
  let η : A₁ →ₐ[k] R := (polyOreToRatFuncOre k k).comp e.toAlgHom
  have hη_inj : Function.Injective η := ringHom_injective_of_charZero k Unit R η.toRingHom
  have he_X : e (X k ()) = TauCeti.OreExtension.C Polynomial.X := by
    change tensorWeylUnitAlgEquiv k k (1 ⊗ₜ[k] X k ()) = _
    exact tensorWeylUnitAlgEquiv_one_tmul_X k k
  have he_D : e (D k ()) = TauCeti.OreExtension.X := by
    change tensorWeylUnitAlgEquiv k k (1 ⊗ₜ[k] D k ()) = _
    exact tensorWeylUnitAlgEquiv_one_tmul_D k k
  have he_poly : ∀ p : k[X], e (ofPolynomialX k p) = TauCeti.OreExtension.C p := fun p ↦ by
    have hc : e.toAlgHom.comp (ofPolynomialX k) = TauCeti.OreExtension.CAlgHom :=
      Polynomial.algHom_ext <| by
        change e (ofPolynomialX k Polynomial.X) = TauCeti.OreExtension.CAlgHom Polynomial.X
        rw [ofPolynomialX_X, he_X, TauCeti.OreExtension.CAlgHom_eq_C]
    rw [← TauCeti.OreExtension.CAlgHom_eq_C]; exact AlgHom.congr_fun hc p
  have hη_poly : ∀ p : k[X], η (ofPolynomialX k p) = TauCeti.OreExtension.C (f₀ p) := fun p ↦ by
    change polyOreToRatFuncOre k k (e (ofPolynomialX k p)) = _
    rw [he_poly p, polyOreToRatFuncOre_C]
  have hη_D : η (D k ()) = TauCeti.OreExtension.X := by
    change polyOreToRatFuncOre k k (e (D k ())) = _; rw [he_D, polyOreToRatFuncOre_X]
  have hleft_clear : ∀ {ι : Type} [Finite ι] (v : ι → R), ∃ (d : k[X]), d ≠ 0 ∧ ∃ a : ι → A₁,
      ∀ i, η (ofPolynomialX k d) * v i = η (a i) := fun {ι} _ v ↦ by
    obtain ⟨u, G, hG⟩ := exists_clear_left_denom_ratFuncOre v
    exact ⟨u, nonZeroDivisors.coe_ne_zero u, fun i ↦ e.symm (G i), fun i ↦ by
      rw [hη_poly, hG i]; exact congrArg (polyOreToRatFuncOre k k) (e.apply_symm_apply (G i)).symm⟩
  let piR : (Fin r → R) →ₗ[R] R :=
    { toFun := fun v ↦ ∑ i, v i * η (π (Pi.single i 1)).1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]; rfl }
  let _ : Ring.IsHereditary R := IsPrincipalIdealRing.isHereditary
  let _ : Module.Projective R (LinearMap.range piR) :=
    Ring.IsHereditary.projective_of_submodule' (LinearMap.range piR)
  obtain ⟨sR, hsR⟩ :=
    Module.projective_lifting_property piR.rangeRestrict LinearMap.id piR.surjective_rangeRestrict
  let retR : (Fin r → R) →ₗ[R] LinearMap.ker piR :=
    { toFun := fun v ↦ ⟨v - sR (piR.rangeRestrict v), LinearMap.mem_ker.mpr <| by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val
          (LinearMap.congr_fun hsR (piR.rangeRestrict v)).symm)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
  have hret_ker : ∀ v ∈ LinearMap.ker piR, (retR v).1 = v := fun v hv ↦ by
    change v - sR (piR.rangeRestrict v) = v
    rw [(Subtype.ext hv : piR.rangeRestrict v = 0), map_zero, sub_zero]
  obtain ⟨d, hd_ne, u₀, hu₀⟩ :=
    hleft_clear (fun ji : Fin r × Fin r ↦ (retR (Pi.single ji.1 1)).1 ji.2)
  have hπ_sum : ∀ u : Fin r → A₁, (π u).1 = ∑ i, u i * (π (Pi.single i 1)).1 := fun u ↦ by
    have hu_eq : u = ∑ i, u i • Pi.single i (1 : A₁) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_eq, map_sum]
    rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; rfl
  let u : Fin r → LinearMap.ker π := fun j ↦ ⟨fun i ↦ u₀ (j, i), Subtype.ext <| hη_inj <| by
    rw [ZeroMemClass.coe_zero, map_zero, hπ_sum, map_sum]
    simp_rw [map_mul, ← hu₀ (j, _), mul_assoc, ← Finset.mul_sum]
    have hker : ∑ i, (retR (Pi.single j 1)).1 i * η ↑(π (Pi.single i 1)) = 0 :=
      (retR (Pi.single j 1)).2
    rw [hker, mul_zero]⟩
  have hXpow : ∀ (m k₀ : ℕ), m ≤ k₀ → ∃ w : A₁, (TauCeti.OreExtension.X : R) ^ m *
      η (ofPolynomialX k (d ^ k₀)) = η (ofPolynomialX k (d ^ (k₀ - m))) * η w := by
    intro m; induction m with
    | zero => intro k₀ _; exact ⟨1, by simp⟩
    | succ m ih =>
      intro k₀ hmk; obtain ⟨w, hw⟩ := ih k₀ (by omega); let s := k₀ - (m + 1)
      have hderiv : Polynomial.derivative (d ^ (s + 1)) =
          d ^ s * (Polynomial.C ((s + 1 : ℕ) : k) * Polynomial.derivative d) := by
        rw [Polynomial.derivative_pow]; simp only [Nat.add_sub_cancel]; ring
      let stepA : A₁ := ofPolynomialX k d * D k () +
        ofPolynomialX k (Polynomial.C ((s + 1 : ℕ) : k) * Polynomial.derivative d)
      refine ⟨stepA * w, ?_⟩
      have hstep : (TauCeti.OreExtension.X : R) * η (ofPolynomialX k (d ^ (s + 1))) =
          η (ofPolynomialX k (d ^ s)) * η stepA := by
        have hr : η (ofPolynomialX k (d ^ s)) * η stepA = TauCeti.OreExtension.C (f₀ (d ^ s)) *
            (TauCeti.OreExtension.C (f₀ d) * TauCeti.OreExtension.X + TauCeti.OreExtension.C
              (f₀ (Polynomial.C ((s + 1 : ℕ) : k) * Polynomial.derivative d))) := by
          dsimp only [stepA]
          rw [map_add η, map_mul η, hη_poly (d ^ s), hη_poly d, hη_D, hη_poly]
        rw [hr, hη_poly (d ^ (s + 1)), TauCeti.OreExtension.X_mul_C_id,
          skewRatFuncDeriv_ofPolySkewRatFunc, hderiv, pow_succ d s, map_mul f₀ (d ^ s) d,
          map_mul f₀ (d ^ s), TauCeti.OreExtension.C_mul,
          mul_assoc (TauCeti.OreExtension.C (f₀ (d ^ s))), TauCeti.OreExtension.C_mul, ← mul_add]
      calc (TauCeti.OreExtension.X : R) ^ (m + 1) * η (ofPolynomialX k (d ^ k₀))
          = (TauCeti.OreExtension.X : R) *
              ((TauCeti.OreExtension.X : R) ^ m * η (ofPolynomialX k (d ^ k₀))) := by
              rw [pow_succ', mul_assoc]
        _ = (TauCeti.OreExtension.X : R) * (η (ofPolynomialX k (d ^ (s + 1))) * η w) := by
              rw [hw, show k₀ - m = s + 1 by omega]
        _ = η (ofPolynomialX k (d ^ (k₀ - (m + 1)))) * η (stepA * w) := by
              rw [← mul_assoc, hstep, map_mul η stepA w, mul_assoc]
  let M_deg := Finset.univ.sup fun j : Fin r ↦ (oreExtensionAlgEquiv k (φ (u j))).natDegree
  let p : k[X] := d ^ (M_deg + 1); have hp_ne : p ≠ 0 := pow_ne_zero (M_deg + 1) hd_ne
  have hb_ex : ∀ j : Fin r, ∃ bj : A₁, φ (u j) * ofPolynomialX k p = ofPolynomialX k d * bj :=
    fun j ↦ by
    let P := oreExtensionAlgEquiv k (φ (u j))
    have hP_deg : P.natDegree < M_deg + 1 := Nat.lt_succ_of_le (Finset.le_sup
      (f := fun j ↦ (oreExtensionAlgEquiv k (φ (u j))).natDegree) (Finset.mem_univ j))
    have hP_sum : P = ∑ m : Fin (M_deg + 1),
        TauCeti.OreExtension.monomial m.1 (TauCeti.OreExtension.coeff P m.1) := by
      refine TauCeti.OreExtension.ext fun n ↦ ?_; rw [TauCeti.OreExtension.finsetSum_coeff]
      by_cases hn : n < M_deg + 1
      · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm ↦ by
          simp [TauCeti.OreExtension.coeff_monomial, show m.1 ≠ n from fun h ↦ hm (Fin.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
      · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega),
          Finset.sum_eq_zero fun m _ ↦ by
            simp [TauCeti.OreExtension.coeff_monomial, show m.1 ≠ n by omega]]
    choose wm hwm using fun m : Fin (M_deg + 1) ↦ hXpow m.1 (M_deg + 1) (by omega)
    refine ⟨∑ m : Fin (M_deg + 1),
      ofPolynomialX k (TauCeti.OreExtension.coeff P m.1 * d ^ (M_deg - m.1)) * wm m, hη_inj ?_⟩
    have hη_φ : η (φ (u j)) = ∑ m : Fin (M_deg + 1),
        η (ofPolynomialX k (TauCeti.OreExtension.coeff P m.1)) *
          (TauCeti.OreExtension.X : R) ^ m.1 := by
      rw [show φ (u j) = (oreExtensionAlgEquiv k).symm P from
        ((oreExtensionAlgEquiv k).symm_apply_apply _).symm]
      conv_lhs => rw [hP_sum]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      simp only [oreExtensionAlgEquiv_symm_apply, ofOreExtensionAlgHom_C,
        ofOreExtensionAlgHom_X, hη_D]
    rw [map_mul, hη_φ, Finset.sum_mul, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpoly_comm : ofPolynomialX k (TauCeti.OreExtension.coeff P m.1) *
          ofPolynomialX k (d ^ (M_deg + 1 - m.1)) =
        ofPolynomialX k d *
          ofPolynomialX k (TauCeti.OreExtension.coeff P m.1 * d ^ (M_deg - m.1)) := by
      rw [← map_mul, ← map_mul, show M_deg + 1 - m.1 = 1 + (M_deg - m.1) by omega,
        pow_add, pow_one]; ring_nf
    rw [mul_assoc, hwm m, ← mul_assoc, ← map_mul η, hpoly_comm, map_mul η, mul_assoc,
      ← map_mul η]
  choose b hb using hb_ex; refine ⟨p, hp_ne, b, fun x ↦ ?_⟩
  have hfd_ne : f₀ d ≠ 0 := (map_ne_zero_iff f₀ (ofPolySkewRatFunc_injective k k)).mpr hd_ne
  obtain ⟨dx, hdx_ne, c, hc⟩ :=
    hleft_clear (fun j : Fin r ↦ η (x.1 j) * TauCeti.OreExtension.C (f₀ d)⁻¹)
  have hcx : ∀ j : Fin r, ofPolynomialX k dx * x.1 j = c j * ofPolynomialX k d :=
    fun j ↦ hη_inj <| by
    simpa [mul_assoc, ← TauCeti.OreExtension.C_mul, inv_mul_cancel₀ hfd_ne, hη_poly, map_mul]
      using congrArg (· * TauCeti.OreExtension.C (f₀ d)) (hc j)
  have hx_ker : (fun i ↦ η (x.1 i)) ∈ LinearMap.ker piR := by
    change ∑ i, η (x.1 i) * η (π (Pi.single i 1)).1 = 0
    have hs : ∑ i, η (x.1 i) * η (π (Pi.single i 1)).1 = η (π x.1).1 := by
      rw [hπ_sum x.1, map_sum]; simp [map_mul]
    rw [hs, x.2, ZeroMemClass.coe_zero, map_zero]
  have hdx_x : ofPolynomialX k dx • x = ∑ j : Fin r, c j • u j :=
    Subtype.ext <| funext fun i ↦ hη_inj <| by
    change η (ofPolynomialX k dx * x.1 i) = η ((∑ j, c j • u j).1 i)
    rw [Submodule.coe_sum, Finset.sum_apply, map_sum, map_mul]
    have hret_x : (retR (fun j ↦ η (x.1 j))).1 = fun j ↦ η (x.1 j) := hret_ker _ hx_ker
    have hexp_x : (fun j : Fin r ↦ η (x.1 j)) = ∑ j, η (x.1 j) • Pi.single j (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hi_eq := congrFun hret_x i; conv_lhs at hi_eq => rw [hexp_x, map_sum]
    rw [Submodule.coe_sum, Finset.sum_apply] at hi_eq; rw [← hi_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [retR.map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, hcx j, map_mul, mul_assoc, hu₀ (j, i),
      ← map_mul]
  have hdx_poly_ne : ofPolynomialX k dx ≠ 0 := fun h0 ↦ hdx_ne <| by
    have := congrArg (fun w ↦ TauCeti.OreExtension.coeff (oreExtensionAlgEquiv k w) 0) h0
    have hp : oreExtensionAlgEquiv k (ofPolynomialX k dx) = TauCeti.OreExtension.C dx := by
      rw [← ofOreExtensionAlgHom_C, ← oreExtensionAlgEquiv_symm_apply]
      exact (oreExtensionAlgEquiv k).apply_symm_apply _
    rw [hp, map_zero] at this; simpa using this
  apply mul_left_cancel₀ hdx_poly_ne
  have h1 := congrArg (fun y : LinearMap.ker π ↦ φ y * ofPolynomialX k p) hdx_x
  rw [map_smul, smul_eq_mul, mul_assoc, map_sum, Finset.sum_mul] at h1; rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_assoc, hb j, ← mul_assoc, ← hcx j, mul_assoc]

private theorem exists_right_polyD_extension_ker {k : Type*} [Field k] [CharZero k] {r : ℕ}
    {I : Ideal (WeylAlgebra k Unit)} (π : (Fin r → WeylAlgebra k Unit) →ₗ[WeylAlgebra k Unit] I)
    (φ : LinearMap.ker π →ₗ[WeylAlgebra k Unit] WeylAlgebra k Unit) :
    ∃ (q : k[X]), q ≠ 0 ∧ ∃ b : Fin r → WeylAlgebra k Unit,
      ∀ x : LinearMap.ker π, φ x * Polynomial.aeval (D k ()) q = ∑ j, x.1 j * b j := by
  let A₁ := WeylAlgebra k Unit; let F := fourierAlgEquiv k Unit; let I' := Ideal.map F.toRingHom I
  let π' : (Fin r → A₁) →ₗ[A₁] I' :=
    { toFun := fun v ↦ ⟨F (π (fun i ↦ F.symm (v i))).1, Ideal.mem_map_of_mem _ (π _).2⟩
      map_add' := fun u v ↦ Subtype.ext (by
        have h : (fun i ↦ F.symm ((u + v) i)) =
            (fun i ↦ F.symm (u i)) + (fun i ↦ F.symm (v i)) := by ext i; simp
        change F (π _).1 = F (π _).1 + F (π _).1; rw [h, map_add, Submodule.coe_add, map_add])
      map_smul' := fun a v ↦ Subtype.ext (by
        have h : (fun i ↦ F.symm ((a • v) i)) = F.symm a • (fun i ↦ F.symm (v i)) := by
          ext i; simp [smul_eq_mul]
        change F (π _).1 = a * F (π _).1; rw [h, map_smul]
        change F (F.symm a * (π _).1) = a * F (π _).1; rw [map_mul, F.apply_symm_apply]) }
  let toKer : LinearMap.ker π' → LinearMap.ker π := fun y ↦
    ⟨fun i ↦ F.symm (y.1 i), Subtype.ext <| F.injective <| by
      rw [ZeroMemClass.coe_zero, map_zero]; exact congrArg Subtype.val y.2⟩
  let φ' : LinearMap.ker π' →ₗ[A₁] A₁ :=
    { toFun := fun y ↦ F (φ (toKer y))
      map_add' := fun x y ↦ by
        rw [show toKer (x + y) = toKer x + toKer y from Subtype.ext (by ext i; simp [toKer]),
          map_add, map_add]
      map_smul' := fun a y ↦ by
        have h : toKer (a • y) = F.symm a • toKer y :=
          Subtype.ext (by ext i; simp [toKer, smul_eq_mul])
        change F (φ (toKer (a • y))) = a * F (φ (toKer y))
        rw [h, map_smul, smul_eq_mul, map_mul, F.apply_symm_apply] }
  obtain ⟨q, hq_ne, b', hb'⟩ := exists_right_polyX_extension_ker π' φ'
  have hF_poly : F.symm (ofPolynomialX k q) = Polynomial.aeval (D k ()) q :=
    AlgHom.congr_fun (Polynomial.algHom_ext (by
      change F.symm (ofPolynomialX k Polynomial.X) = Polynomial.aeval (D k ()) Polynomial.X
      rw [ofPolynomialX_X, Polynomial.aeval_X]; exact fourierAlgEquiv_symm_X ()) :
      F.symm.toAlgHom.comp (ofPolynomialX k) = Polynomial.aeval (D k ())) q
  refine ⟨q, hq_ne, fun j ↦ F.symm (b' j), fun x ↦ ?_⟩
  let y : LinearMap.ker π' := ⟨fun i ↦ F (x.1 i), Subtype.ext <| by
    change F (π (fun i ↦ F.symm (F (x.1 i)))).1 = 0
    simp only [F.symm_apply_apply]; rw [x.2, ZeroMemClass.coe_zero, map_zero]⟩
  simpa [φ', (Subtype.ext (by ext i; simp [toKer, y]) : toKer y = x), y, map_mul, map_sum,
    hF_poly] using congrArg F.symm (hb' y)

@[ext] private structure DualMod (k M : Type*) [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] where hom : M →ₗ[WeylAlgebra k Unit] WeylAlgebra k Unit

private noncomputable instance instAddCommGroupDualMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] : AddCommGroup (DualMod k M) :=
  (Equiv.mk DualMod.hom DualMod.mk (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

private noncomputable instance instSMulDualMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] : SMul (WeylAlgebra k Unit) (DualMod k M) :=
  ⟨fun a f ↦ ⟨{ toFun := fun m ↦ f.hom m * (transposeAlgEquiv k Unit a).unop
                map_add' := fun _ _ ↦ by rw [map_add, add_mul]
                map_smul' := fun b x ↦ by
                  change f.hom (b • x) * _ = b * (f.hom x * _)
                  rw [map_smul, smul_eq_mul, mul_assoc] }⟩⟩

private noncomputable instance instModuleDualMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] : Module (WeylAlgebra k Unit) (DualMod k M) where
  one_smul f := DualMod.ext <| LinearMap.ext fun m ↦ by
    change f.hom m * (transposeAlgEquiv k Unit 1).unop = _; simp
  mul_smul a b f := DualMod.ext <| LinearMap.ext fun m ↦ by
    change f.hom m * (transposeAlgEquiv k Unit (a * b)).unop =
      f.hom m * (transposeAlgEquiv k Unit b).unop * (transposeAlgEquiv k Unit a).unop
    rw [map_mul, MulOpposite.unop_mul, mul_assoc]
  smul_zero _ := DualMod.ext <| LinearMap.ext fun _ ↦ zero_mul _
  smul_add _ f g := DualMod.ext <| LinearMap.ext fun m ↦ add_mul (f.hom m) (g.hom m) _
  add_smul a b f := DualMod.ext <| LinearMap.ext fun m ↦ by
    change f.hom m * (transposeAlgEquiv k Unit (a + b)).unop =
      f.hom m * (transposeAlgEquiv k Unit a).unop + f.hom m * (transposeAlgEquiv k Unit b).unop
    rw [map_add, MulOpposite.unop_add, mul_add]
  zero_smul f := DualMod.ext <| LinearMap.ext fun m ↦ by
    change f.hom m * (transposeAlgEquiv k Unit 0).unop = 0; simp

private noncomputable instance instModuleBaseDualMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] : Module k (DualMod k M) :=
  Module.compHom (DualMod k M) (algebraMap k (WeylAlgebra k Unit))

private instance instIsScalarTowerDualMod {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (WeylAlgebra k Unit) M] : IsScalarTower k (WeylAlgebra k Unit) (DualMod k M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private theorem mem_span_pow_of_aeval_smul_eq_zero {k C : Type*} [Field k] [AddCommGroup C]
    [Module (WeylAlgebra k Unit) C] [Module k C] [IsScalarTower k (WeylAlgebra k Unit) C]
    (a : WeylAlgebra k Unit) {p : k[X]} (hp : p ≠ 0) {z : C} (hz : Polynomial.aeval a p • z = 0)
    (n : ℕ) :
    (a ^ n) • z ∈ Submodule.span k ((fun i : Fin (p.natDegree + 1) ↦ (a ^ i.1) • z) '' Set.univ)
    := by
  classical
  let S := Submodule.span k ((fun i : Fin (p.natDegree + 1) ↦ (a ^ i.1) • z) '' Set.univ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let d := p.natDegree
    by_cases hnd : n ≤ d
    · exact Submodule.subset_span ⟨⟨n, by omega⟩, Set.mem_univ _, rfl⟩
    · let c := p.leadingCoeff; have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      let r : k[X] := p - Polynomial.monomial d c
      have hr_supp : ∀ j ∈ r.support, j < d := fun j hj ↦ by
        by_contra hge; rcases eq_or_ne j d with rfl | hne
        · exact (Polynomial.mem_support_iff.mp hj) (by simp [r, c, d])
        · apply Polynomial.mem_support_iff.mp hj
          rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne, sub_zero]
      have had : c • ((a ^ n) • z) = -((a ^ (n - d) * Polynomial.aeval a r) • z) := by
        have h1 : (a ^ (n - d) * Polynomial.aeval a (Polynomial.monomial d c)) • z =
            (a ^ (n - d) * Polynomial.aeval a (p - r)) • z := by
          rw [show Polynomial.monomial d c = p - r by simp [r]]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, ← pow_add, show n - d + d = n by omega, smul_assoc] at h1
        rw [h1, map_sub, mul_sub, sub_smul, mul_smul, hz, smul_zero, zero_sub]
      rw [show (a ^ n) • z = c⁻¹ • -((a ^ (n - d) * Polynomial.aeval a r) • z) by
        rw [← inv_smul_smul₀ hc ((a ^ n) • z), had]]
      refine S.smul_mem c⁻¹ (S.neg_mem ?_)
      have hr_aeval : Polynomial.aeval a r = ∑ j ∈ r.support, r.coeff j • (a ^ j) := by
        conv_lhs => rw [r.as_sum_support_C_mul_X_pow, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
      rw [hr_aeval, Finset.mul_sum, Finset.sum_smul]
      refine S.sum_mem fun j hj ↦ ?_; rw [mul_smul_comm, ← pow_add, smul_assoc]
      exact S.smul_mem (r.coeff j) (ih (n - d + j) (by have := hr_supp j hj; omega))

/-- Over any field `k` of characteristic zero, the first Weyl algebra `WeylAlgebra k Unit` is left
hereditary. -/
theorem isHereditary_unit {k : Type*} [Field k] [CharZero k] :
    Ring.IsHereditary (WeylAlgebra k Unit) := by
  classical
  let A₁ := WeylAlgebra k Unit; rw [Ring.isHereditary_iff_forall_ideal_projective]; intro I
  obtain ⟨r, s_gen, hs_gen⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  let π₀ := Fintype.linearCombination A₁ s_gen
  let π : (Fin r → A₁) →ₗ[A₁] I := π₀.codRestrict I fun v ↦ by
    rw [← hs_gen, ← Fintype.range_linearCombination]; exact ⟨v, rfl⟩
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨v, hv⟩ := (by rw [Fintype.range_linearCombination, hs_gen]; exact x.2 :
      (x : A₁) ∈ LinearMap.range π₀)
    exact ⟨v, Subtype.ext hv⟩
  let K := LinearMap.ker π; let _ : Module.Projective A₁ K := projective_ker_of_ideal π hπ
  obtain ⟨s, k_gen, hk_gen⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian K)
  let σ₀ := Fintype.linearCombination A₁ k_gen
  let σ : (Fin s → A₁) →ₗ[A₁] K := σ₀.codRestrict K fun v ↦ by
    rw [← hk_gen, ← Fintype.range_linearCombination]; exact ⟨v, rfl⟩
  have hσ : Function.Surjective σ := fun x ↦ by
    obtain ⟨v, hv⟩ := (by rw [Fintype.range_linearCombination, hk_gen]; exact x.2 :
      (x : Fin r → A₁) ∈ LinearMap.range σ₀)
    exact ⟨v, Subtype.ext hv⟩
  let ιStar : DualMod k (Fin r → A₁) →ₗ[A₁] DualMod k K :=
    { toFun := fun ψ ↦ ⟨ψ.hom.comp K.subtype⟩
      map_add' := fun _ _ ↦ DualMod.ext rfl, map_smul' := fun _ _ ↦ DualMod.ext rfl }
  let C := DualMod k K ⧸ LinearMap.range ιStar
  let embDual : DualMod k K →ₗ[A₁] (Fin s → A₁) :=
    { toFun := fun f m ↦
        (transposeAlgEquiv k Unit).symm (MulOpposite.op (f.hom (σ (Pi.single m 1))))
      map_add' := fun f g ↦ funext fun m ↦ by
        change (transposeAlgEquiv k Unit).symm (MulOpposite.op (f.hom _ + g.hom _)) = _
        simp [map_add]
      map_smul' := fun a f ↦ funext fun m ↦ by
        change (transposeAlgEquiv k Unit).symm
          (MulOpposite.op (f.hom (σ (Pi.single m 1)) * (transposeAlgEquiv k Unit a).unop)) = _
        rw [MulOpposite.op_mul, MulOpposite.op_unop, map_mul, AlgEquiv.symm_apply_apply]; rfl }
  have hemb_inj : Function.Injective embDual := fun f g hfg ↦ DualMod.ext <| LinearMap.ext fun x ↦
    by
    obtain ⟨v, rfl⟩ := hσ x
    have hv : v = ∑ m, v m • Pi.single m (1 : A₁) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, map_smul]; congr 1
    exact MulOpposite.op_injective ((transposeAlgEquiv k Unit).symm.injective (congrFun hfg m))
  let _ : IsNoetherian A₁ (LinearMap.range embDual) := inferInstance
  let _ : Module.Finite A₁ (LinearMap.range embDual) := Module.IsNoetherian.finite A₁ _
  let _ : Module.Finite A₁ (DualMod k K) :=
    Module.Finite.equiv (LinearEquiv.ofInjective embDual hemb_inj).symm
  let _ : Module.Finite A₁ C :=
    Module.Finite.of_surjective (Submodule.mkQ (LinearMap.range ιStar)) (Submodule.mkQ_surjective _)
  have htor_quot : ∀ (a : A₁) (q₀ : k[X]) (f : DualMod k K) (b : Fin r → A₁),
      (∀ x : K, f.hom x * (transposeAlgEquiv k Unit (Polynomial.aeval a q₀)).unop =
        ∑ j, x.1 j * b j) →
      Polynomial.aeval a q₀ • (Submodule.mkQ (LinearMap.range ιStar) f : C) = 0 :=
    fun a q₀ f b hb ↦ by
    let ψ_b : DualMod k (Fin r → A₁) :=
      ⟨{ toFun := fun v ↦ ∑ j, v j * b j
         map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
         map_smul' := fun _ _ ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]; rfl }⟩
    change Submodule.Quotient.mk (Polynomial.aeval a q₀ • f) = 0; rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨ψ_b, DualMod.ext <| LinearMap.ext fun x ↦ (hb x).symm⟩
  have hC_torX : ∀ z : C, ∃ p : k[X], p ≠ 0 ∧ Polynomial.aeval (X k ()) p • z = 0 := fun z ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨p, hp, b, hb⟩ := exists_right_polyX_extension_ker π f.hom
    refine ⟨p, hp, htor_quot (X k ()) p f b fun x ↦ ?_⟩
    have htr :
        (transposeAlgEquiv k Unit (Polynomial.aeval (X k ()) p)).unop = ofPolynomialX k p := by
      rw [(Polynomial.algHom_ext (by simp [ofPolynomialX_X]) :
        Polynomial.aeval (X k ()) = ofPolynomialX k)]
      apply MulOpposite.op_injective; rw [MulOpposite.op_unop]
      have hpX : ∀ r : k[X],
          transposeAlgEquiv k Unit (ofPolynomialX k r) = MulOpposite.op (ofPolynomialX k r) :=
        fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add _ _ h1 h2 => rw [map_add, map_add, h1, h2, MulOpposite.op_add]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ofPolynomialX_X,
            show ofPolynomialX k (Polynomial.C c) = algebraMap k A₁ c by
              rw [← Polynomial.algebraMap_eq, AlgHom.commutes],
            map_mul, (transposeAlgEquiv k Unit).commutes, map_pow, transposeAlgEquiv_X,
            ← MulOpposite.op_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            ← MulOpposite.op_smul, Algebra.smul_def]
      exact hpX p
    rw [htr, hb x]
  have hC_torD : ∀ z : C, ∃ q : k[X], q ≠ 0 ∧ Polynomial.aeval (D k ()) q • z = 0 := fun z ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨q₀, hq₀, b, hb⟩ := exists_right_polyD_extension_ker π f.hom
    let q : k[X] := q₀.comp (-Polynomial.X)
    have hq_ne : q ≠ 0 := fun h0 ↦ hq₀ <| by
      simpa [q, Polynomial.comp_assoc] using congrArg (·.comp (-Polynomial.X)) h0
    refine ⟨q, hq_ne, htor_quot (D k ()) q f b fun x ↦ ?_⟩
    have htr : (transposeAlgEquiv k Unit (Polynomial.aeval (D k ()) q)).unop =
        Polynomial.aeval (D k ()) q₀ := by
      apply MulOpposite.op_injective; rw [MulOpposite.op_unop]
      have htr_D : ∀ r : k[X],
          transposeAlgEquiv k Unit (Polynomial.aeval (D k ()) (r.comp (-Polynomial.X))) =
            MulOpposite.op (Polynomial.aeval (D k ()) r) := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add _ _ h1 h2 =>
          rw [Polynomial.add_comp, map_add, map_add, h1, h2, map_add, MulOpposite.op_add]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_neg, Polynomial.aeval_X, map_mul, (transposeAlgEquiv k Unit).commutes,
            map_pow, map_neg, transposeAlgEquiv_D, neg_neg, ← MulOpposite.op_pow, map_mul,
            map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, ← MulOpposite.op_smul, Algebra.smul_def]
      exact htr_D q₀
    rw [htr, hb x]
  have hC_fin_k : Module.Finite k C := by
    obtain ⟨t, c_gen, hc_gen⟩ := ‹Module.Finite A₁ C›.exists_fin
    have h_cyc : ∀ z : C, ∃ S : Finset C, ∀ w : A₁, w • z ∈ Submodule.span k (S : Set C) :=
      fun z ↦ by
      obtain ⟨q, hq, hqz⟩ := hC_torD z
      let zD : Fin (q.natDegree + 1) → C := fun j ↦ (D k () ^ j.1) • z
      choose pX hpX hpXz using fun j ↦ hC_torX (zD j)
      let M_X := (Finset.univ.sup fun j ↦ (pX j).natDegree) + 1
      let S : Finset C :=
        Finset.univ.image fun ij : Fin M_X × Fin (q.natDegree + 1) ↦ (X k () ^ ij.1.1) • zD ij.2
      refine ⟨S, fun w ↦ ?_⟩; rw [← sum_pbwCoeff_eq w, Finset.sum_smul]
      refine Submodule.sum_mem _ fun ab _ ↦ ?_; rw [smul_assoc, mul_smul]
      refine Submodule.smul_mem _ (pbwCoeff w ab.1 ab.2) ?_
      change (D k () ^ ab.2) • z ∈
        (Submodule.span k (S : Set C)).comap (DistribSMul.toLinearMap k C (X k () ^ ab.1))
      have hDmem := mem_span_pow_of_aeval_smul_eq_zero (D k ()) hq hqz ab.2
      refine Submodule.span_le.mpr ?_ hDmem
      rintro _ ⟨j, _, rfl⟩
      have hXmem := mem_span_pow_of_aeval_smul_eq_zero (X k ()) (hpX j) (hpXz j) ab.1
      change (X k () ^ ab.1) • zD j ∈ Submodule.span k (S : Set C)
      refine Submodule.span_le.mpr ?_ hXmem
      rintro _ ⟨i, _, rfl⟩
      exact Submodule.subset_span (Finset.mem_image.mpr
        ⟨(⟨i.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ i.2)
          (Finset.le_sup (f := fun j ↦ (pX j).natDegree) (Finset.mem_univ j)))⟩, j),
          Finset.mem_univ _, rfl⟩)
    choose Sc hSc using fun m : Fin t ↦ h_cyc (c_gen m)
    refine ⟨⟨Finset.univ.biUnion Sc, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
    obtain ⟨v, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hc_gen ▸ Submodule.mem_top : z ∈ Submodule.span A₁ _)
    exact Submodule.sum_mem (Submodule.span k _) fun m _ ↦ Submodule.span_mono
      (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hy⟩))
      (hSc m (v m))
  have hC_sub : Subsingleton C := by
    by_contra hns; let _ : Nontrivial C := not_subsingleton_iff_nontrivial.mp hns
    let _ : Module.Finite k C := hC_fin_k
    exact (isEmpty_algHom_end_of_charZero k C Unit).false (Algebra.lsmul k k C)
  obtain ⟨jK, hjK⟩ := Module.projective_lifting_property σ LinearMap.id hσ
  have h_ext : ∀ m : Fin s, ∃ ψ_m : (Fin r → A₁) →ₗ[A₁] A₁,
      ψ_m.comp K.subtype = (LinearMap.proj (R := A₁) m).comp jK := fun m ↦ by
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim
      (Submodule.Quotient.mk (p := LinearMap.range ιStar) ⟨(LinearMap.proj (R := A₁) m).comp jK⟩)
      0)
    exact ⟨ψ.hom, congrArg DualMod.hom hψ⟩
  choose ψ_ext hψ_ext using h_ext
  let retK : (Fin r → A₁) →ₗ[A₁] K := σ.comp (LinearMap.pi ψ_ext)
  have hretK : retK.comp K.subtype = LinearMap.id := by
    have hpi : (LinearMap.pi ψ_ext).comp K.subtype = jK := by
      ext x m; exact LinearMap.congr_fun (hψ_ext m) x
    rw [show retK.comp K.subtype = σ.comp ((LinearMap.pi ψ_ext).comp K.subtype) from rfl, hpi, hjK]
  let proj := LinearMap.id - K.subtype.comp retK
  have hπ_proj : π.comp proj = π := LinearMap.ext fun u ↦ Subtype.ext <| by
    change (π (u - (retK u).1)).1 = (π u).1
    rw [map_sub, Submodule.coe_sub, (retK u).2, ZeroMemClass.coe_zero, sub_zero]
  have hker_proj : ∀ u ∈ LinearMap.ker π, proj u = 0 := fun u hu ↦ by
    change u - ((retK.comp K.subtype) ⟨u, hu⟩).1 = 0
    rw [LinearMap.congr_fun hretK ⟨u, hu⟩]; exact sub_self u
  let sI : I →ₗ[A₁] (Fin r → A₁) :=
    { toFun := fun x ↦ proj (Function.surjInv hπ x)
      map_add' := fun x y ↦ sub_eq_zero.mp (by
        rw [← map_add, ← map_sub]; exact hker_proj _ (by
          change π _ = 0
          rw [map_sub, map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ,
            Function.surjInv_eq hπ, sub_self]))
      map_smul' := fun a x ↦ sub_eq_zero.mp (by
        rw [← map_smul, ← map_sub]; exact hker_proj _ (by
          change π _ = 0
          simp only [map_sub, map_smul, Function.surjInv_eq hπ, RingHom.id_apply, sub_self])) }
  exact Module.Projective.of_split sI π (LinearMap.ext fun x ↦ by
    change (π.comp proj) (Function.surjInv hπ x) = x; rw [hπ_proj]; exact Function.surjInv_eq hπ x)

/-- Over any field `k` of characteristic zero, `WeylAlgebra k Unit` is right hereditary. -/
theorem isRightHereditaryRing_unit {k : Type*} [Field k] [CharZero k] :
    IsRightHereditaryRing (WeylAlgebra k Unit) :=
  isRightHereditaryRing_iff_isHereditary_mulOpposite.mpr
    ((transposeAlgEquiv k Unit).toRingEquiv.isHereditary_iff.mp isHereditary_unit)

/-- Over any field `k` of characteristic zero, `WeylAlgebra k Unit` is a hereditary Noetherian
prime (HNP) ring. -/
theorem isHNPRing_unit {k : Type*} [Field k] [CharZero k] :
    IsHNPRing (WeylAlgebra k Unit) :=
  isHNPRing_iff.mpr ⟨isRightHereditaryRing_unit,
    isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr isNoetherianRing_mulOpposite_unit,
    isPrimeRing_of_isDomain⟩

end CharZeroHeredity

end WeylAlgebra
