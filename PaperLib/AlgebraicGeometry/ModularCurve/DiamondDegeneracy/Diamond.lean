module

public import Mathlib.Data.ZMod.Units
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero
public import TauCeti.Data.ZMod.MulCastHom

import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.Data.ZMod.FinEquiv

/-!
# Diamond Automorphisms, Torsion-Scaling Embeddings, and `[Γ₀(1)]` Triviality

Over the fibered category `Ell/B` of elliptic curves over `B`-schemes, the unit group `(ℤ/Nℤ)ˣ`
acts on the right on both naive `[Γ₁(N)]_naive` (`ModuliProblem.gammaOneNaive`) and integral
Drinfeld `[Γ₁(N)]` (`ModuliProblem.gammaOne`) structures by scaling `P ↦ u • P`. For any `S`-point
`P` killed by `N`, scaling by `u ∈ (ℤ/Nℤ)ˣ` permutes residue classes modulo `N` and preserves the
multiples divisor `D_N(u • P) = D_N(P)` (`EllipticCurveGeom.multiplesDivisor_pow_unit`), hence
preserves and reflects Drinfeld exact order `N` (`EllipticCurveGeom.isOfExactOrder_pow_unit_iff`)
and leaves `[Γ₁(N)] ⟶ [Γ₀(N)]` (`ModuliProblem.gammaOneToGammaZero`) invariant. Over nonempty
bases the naive diamond action is free, and where `N` is invertible on `B` the comparison
`[Γ₁(N)] ⟶ [Γ₁(N)]_naive` is `(ℤ/Nℤ)ˣ`-equivariant so the integral diamond action is likewise
free. At level `1`, every elliptic curve has a unique cyclic subgroup scheme of rank `1` cut out by
`E.zero.ker` (`EllipticCurveGeom.isCyclicSubgroup_one_iff`), giving `[Γ₀(1)] ≅ 𝟙_`
(`ModuliProblem.gammaZeroOneIso`).

This file also provides the torsion-scaling embeddings `ZMod.scaleAddMonoidHom` (`ℤ/Mℤ ↪ ℤ/Nℤ`
across `M ∣ N`) and residue-field invertibility descent
(`AlgebraicGeometry.Scheme.natCast_residueField_ne_zero_of_dvd`) used to build the naive and
Drinfeld degeneracy towers in
`PaperLib.AlgebraicGeometry.ModularCurve.DiamondDegeneracy.Degeneracy`.

## Main declarations

* `TauCeti.zmodUnitsMulAutEquiv`: `(ZMod N)ˣ ≃* MulAut (Multiplicative (ZMod N))`.
* `ZMod.scaleAddMonoidHom`: torsion-scaling embedding `ZMod M →+ ZMod N` across `M ∣ N`, with
  injectivity, functoriality, and unit/`GL₂` equivariance.
* `AlgebraicGeometry.Scheme.natCast_residueField_ne_zero_of_dvd`: descent of invertibility of `N`
  in residue fields of `B` along `M ∣ N`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor_pow_unit`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pow_unit`, and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_pow_unit_iff`: divisor and exact-order
  invariance under `(ZMod N)ˣ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveDiamondAction` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondAction`: right diamond actions on
  `[Γ₁(N)]_naive` and `[Γ₁(N)]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isCyclicSubgroup_one_iff` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroOneIso`: triviality of `[Γ₀(1)]`.
-/

public section

open scoped MatrixGroups

universe u

/-! ### Unit automorphisms and torsion-scaling embeddings of `ℤ/Nℤ` -/

namespace TauCeti

/-- **The units of `ℤ/Nℤ` are the group automorphisms of `Multiplicative (ZMod N)`.** A unit
`u : (ZMod N)ˣ` acts by `x ↦ u * x` (`zmodUnitsMulAutEquiv_apply`), with inverse sending `σ` to
`(σ 1).toAdd` (`zmodUnitsMulAutEquiv_symm_apply_coe`). -/
def zmodUnitsMulAutEquiv (N : ℕ) : (ZMod N)ˣ ≃* MulAut (Multiplicative (ZMod N)) where
  toFun u :=
    { toFun x := .ofAdd ((u : ZMod N) * x.toAdd)
      invFun x := .ofAdd ((↑u⁻¹ : ZMod N) * x.toAdd)
      left_inv x := by simp
      right_inv x := by simp
      map_mul' x y := by simp [mul_add] }
  invFun σ := Additive.toMul ((ZMod.AddAutEquivUnits N) (AddEquiv.toMultiplicative.symm σ))
  left_inv u := by ext; simp [ZMod.AddAutEquivUnits_apply]
  right_inv σ := MulEquiv.ext fun x ↦ by
    have h (a : ZMod N) :
        (AddEquiv.toMultiplicative.symm σ) 1 * a = (AddEquiv.toMultiplicative.symm σ) a := by
      rw [mul_comm, ← a.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]
    exact Multiplicative.toAdd.injective (by simpa [ZMod.AddAutEquivUnits_apply] using h x.toAdd)
  map_mul' u v := MulEquiv.ext fun x ↦
    Multiplicative.toAdd.injective (mul_assoc (u : ZMod N) (v : ZMod N) x.toAdd)

/-- Definitional formula for `zmodUnitsMulAutEquiv N u x`. -/
theorem zmodUnitsMulAutEquiv_def (N : ℕ) (u : (ZMod N)ˣ) (x : Multiplicative (ZMod N)) :
    zmodUnitsMulAutEquiv N u x = .ofAdd ((u : ZMod N) * x.toAdd) := by rfl

/-- Action of `zmodUnitsMulAutEquiv N u` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
theorem zmodUnitsMulAutEquiv_apply (N : ℕ) (u : (ZMod N)ˣ) (x : ZMod N) :
    zmodUnitsMulAutEquiv N u (.ofAdd x) = .ofAdd ((u : ZMod N) * x) := by rfl

/-- Underlying residue class of `(zmodUnitsMulAutEquiv N).symm σ` in `ZMod N`. -/
@[simp, grind =]
theorem zmodUnitsMulAutEquiv_symm_apply_coe (N : ℕ) (σ : MulAut (Multiplicative (ZMod N))) :
    (((zmodUnitsMulAutEquiv N).symm σ : (ZMod N)ˣ) : ZMod N) = (σ (.ofAdd 1)).toAdd := by rfl

/-- Action of `(zmodUnitsMulAutEquiv N u).symm` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
theorem zmodUnitsMulAutEquiv_apply_symm_apply (N : ℕ) (u : (ZMod N)ˣ) (x : ZMod N) :
    (zmodUnitsMulAutEquiv N u).symm (.ofAdd x) = .ofAdd ((↑u⁻¹ : ZMod N) * x) := by rfl

end TauCeti

namespace ZMod

section ScaleUnconditional

variable {M N : ℕ}

/-- **The torsion-scaling embedding `ℤ/Mℤ ↪ ℤ/Nℤ` across `M ∣ N`**, sending `a mod M` to
`(N / M) * a mod N` (`scaleAddMonoidHom_apply`). -/
def scaleAddMonoidHom (h : M ∣ N) : ZMod M →+ ZMod N :=
  ZMod.mulCastHom (N / M) (Nat.mul_div_cancel' h)

/-- Definitional formula for `scaleAddMonoidHom h` in terms of `ZMod.mulCastHom`. -/
theorem scaleAddMonoidHom_def (h : M ∣ N) :
    scaleAddMonoidHom h = ZMod.mulCastHom (N / M) (Nat.mul_div_cancel' h) := by rfl

/-- Evaluation of `scaleAddMonoidHom` on integer casts into `ZMod M`. -/
theorem scaleAddMonoidHom_intCast (h : M ∣ N) (a : ℤ) :
    scaleAddMonoidHom h (a : ZMod M) = (N / M : ZMod N) * (a : ZMod N) := by
  rw [scaleAddMonoidHom, ZMod.mulCastHom_intCast, mul_comm]

/-- Evaluation of `scaleAddMonoidHom` on natural-number casts into `ZMod M`. -/
theorem scaleAddMonoidHom_natCast (h : M ∣ N) (a : ℕ) :
    scaleAddMonoidHom h (a : ZMod M) = (N / M : ZMod N) * (a : ZMod N) := by
  simpa using scaleAddMonoidHom_intCast h a

/-- Evaluation of `scaleAddMonoidHom` at `1 : ZMod M`. -/
theorem scaleAddMonoidHom_one (h : M ∣ N) : scaleAddMonoidHom h 1 = (N / M : ZMod N) := by
  simpa using scaleAddMonoidHom_intCast h 1

/-- `scaleAddMonoidHom` is semilinear with respect to `ZMod.castHom`. -/
theorem mul_scaleAddMonoidHom (h : M ∣ N) (b : ZMod N) (a : ZMod M) :
    b * scaleAddMonoidHom h a = scaleAddMonoidHom h (ZMod.castHom h (ZMod M) b * a) :=
  (ZMod.mulCastHom_castHom_mul (N / M) (Nat.mul_div_cancel' h) b a).symm

/-- **Equivariance of `scaleAddMonoidHom` with unit reduction `ZMod.unitsMap`.** -/
theorem units_mul_scaleAddMonoidHom (h : M ∣ N) (u : (ZMod N)ˣ) (a : ZMod M) :
    (u : ZMod N) * scaleAddMonoidHom h a = scaleAddMonoidHom h ((ZMod.unitsMap h u : ZMod M) * a) :=
  mul_scaleAddMonoidHom h (u : ZMod N) a

/-- **Equivariance of `(ℤ/Mℤ)² ↪ (ℤ/Nℤ)²` with `GL₂` modulo-`M` reduction.** -/
theorem zmodProdMulAutEquiv_comp_scaleAddMonoidHom_prodMap (h : M ∣ N) (g : GL (Fin 2) (ZMod N)) :
    (TauCeti.zmodProdMulAutEquiv N g).toMonoidHom.comp
        (AddMonoidHom.toMultiplicative ((scaleAddMonoidHom h).prodMap (scaleAddMonoidHom h))) =
      (AddMonoidHom.toMultiplicative ((scaleAddMonoidHom h).prodMap (scaleAddMonoidHom h))).comp
        (TauCeti.zmodProdMulAutEquiv M
          (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) g)).toMonoidHom := by
  refine MonoidHom.ext fun z ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : ZMod M × ZMod M, z = Multiplicative.ofAdd p :=
    ⟨Multiplicative.toAdd z, rfl⟩
  exact Multiplicative.toAdd.injective (by simp [mul_scaleAddMonoidHom])

/-- Equivariance of `AddMonoidHom.toMultiplicative (scaleAddMonoidHom h)` with unit reduction. -/
theorem zmodUnitsMulAutEquiv_comp_scaleAddMonoidHom (h : M ∣ N) (u : (ZMod N)ˣ) :
    (TauCeti.zmodUnitsMulAutEquiv N u).toMonoidHom.comp
        (AddMonoidHom.toMultiplicative (scaleAddMonoidHom h)) =
      (AddMonoidHom.toMultiplicative (scaleAddMonoidHom h)).comp
        (TauCeti.zmodUnitsMulAutEquiv M (ZMod.unitsMap h u)).toMonoidHom :=
  MonoidHom.ext fun x ↦
    Multiplicative.toAdd.injective (units_mul_scaleAddMonoidHom h u (Multiplicative.toAdd x))

end ScaleUnconditional

section ScaleVal

variable {M N : ℕ} [NeZero M]

/-- `scaleAddMonoidHom h` sends `a : ZMod M` to `(N / M : ZMod N) * (a.val : ZMod N)`. -/
@[simp, grind =]
theorem scaleAddMonoidHom_apply (h : M ∣ N) (a : ZMod M) :
    scaleAddMonoidHom h a = (N / M : ZMod N) * (a.val : ZMod N) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast a.val]
  rw [scaleAddMonoidHom_intCast, Int.cast_natCast]

/-- The canonical representative of `scaleAddMonoidHom h a` in `{0, …, N - 1}` is
`(N / M) * a.val`. -/
theorem val_scaleAddMonoidHom (h : M ∣ N) (a : ZMod M) :
    (scaleAddMonoidHom h a).val = N / M * a.val := by
  rw [scaleAddMonoidHom_apply, ← Nat.cast_mul]
  exact ZMod.val_natCast_mul_val (Nat.mul_div_cancel' h).symm a

end ScaleVal

section ScaleInjective

variable {M N : ℕ} [NeZero N]

/-- **Injectivity of the torsion-scaling embedding** for `N ≠ 0` and `M ∣ N`. -/
theorem scaleAddMonoidHom_injective (h : M ∣ N) : Function.Injective (scaleAddMonoidHom h) := by
  refine ZMod.mulCastHom_injective (N / M) (Nat.mul_div_cancel' h) fun h0 ↦ ?_
  have hN := Nat.mul_div_cancel' h
  rw [h0, mul_zero] at hN
  exact NeZero.ne N hN.symm

/-- At equal levels `N ∣ N`, `scaleAddMonoidHom` is the identity on `ZMod N`. -/
@[simp, grind =]
theorem scaleAddMonoidHom_self (h : N ∣ N := dvd_rfl) :
    scaleAddMonoidHom h = AddMonoidHom.id (ZMod N) := by
  ext a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [scaleAddMonoidHom_intCast, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.cast_one,
    one_mul, AddMonoidHom.id_apply]

end ScaleInjective

section ScaleComp

variable {L M N : ℕ} [NeZero L]

/-- **Functoriality of torsion-scaling embeddings** across `L ∣ M` and `M ∣ N`. -/
@[simp, grind =]
theorem scaleAddMonoidHom_comp (hLM : L ∣ M) (hMN : M ∣ N) :
    (scaleAddMonoidHom hMN).comp (scaleAddMonoidHom hLM) = scaleAddMonoidHom (hLM.trans hMN) := by
  refine AddMonoidHom.ext fun a ↦ ?_
  have hdiv : M / L * (N / M) = N / L := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (NeZero.ne L)) (by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hLM, Nat.mul_div_cancel' hMN,
        Nat.mul_div_cancel' (hLM.trans hMN)])
  rw [AddMonoidHom.comp_apply, scaleAddMonoidHom, scaleAddMonoidHom, scaleAddMonoidHom,
    ZMod.mulCastHom_mulCastHom (M / L) (Nat.mul_div_cancel' hLM) (N / M)
      (Nat.mul_div_cancel' hMN) (by rw [hdiv]; exact Nat.mul_div_cancel' (hLM.trans hMN)) a]
  congr!

end ScaleComp

end ZMod

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

namespace AlgebraicGeometry.Scheme

/-- **If `N` is invertible in every residue field of `B` and `M ∣ N`, then `M` is also invertible
in every residue field of `B`.** -/
theorem natCast_residueField_ne_zero_of_dvd {B : Scheme.{u}} {M N : ℕ} (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (b : B) : (M : B.residueField b) ≠ 0 := by
  obtain ⟨d, rfl⟩ := h
  exact fun hM ↦ hN b (by rw [Nat.cast_mul, hM, zero_mul])

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

/-! ### Divisor invariance under unit scaling and triviality of cyclic subgroups of order `1` -/

namespace EllipticCurveGeom

section PowMod

private theorem pow_eq_pow_mod {S : Scheme.{u}} {E : EllipticCurveGeom S} {N : ℕ}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : P ^ N = 1) (m : ℕ) : P ^ m = P ^ (m % N) := by
  conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hP, one_pow, _root_.one_mul]

private theorem pow_val_one_eq_self {S : Scheme.{u}} {E : EllipticCurveGeom S} {N : ℕ}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : P ^ N = 1) : P ^ (1 : ZMod N).val = P := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod hP 1, pow_one]

/-- Scaling an `N`-torsion point successively by `u, v : (ZMod N)ˣ` scales by `u * v`. -/
theorem pow_unit_pow_unit {S : Scheme.{u}} {E : EllipticCurveGeom S} {N : ℕ} [NeZero N]
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : P ^ N = 1) (u v : (ZMod N)ˣ) :
    (P ^ u.val.val) ^ v.val.val = P ^ (u * v).val.val := by
  rw [← pow_mul, pow_eq_pow_mod hP]
  have hmod : (u.val.val * v.val.val) % N = (u * v).val.val % N := by
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]; simp
  rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]

end PowMod

section DiamondDivisor

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {N : ℕ} [NeZero N]

/-- **Scaling an `N`-torsion section by a unit in `(ℤ/Nℤ)ˣ` preserves its multiples divisor.** -/
theorem multiplesDivisor_pow_unit {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : P ^ N = 1)
    (u : (ZMod N)ˣ) : E.multiplesDivisor (P ^ u.val.val) N = E.multiplesDivisor P N := by
  have hPu : (P ^ u.val.val) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hP, one_pow]
  have hdiv (Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (hQ : Q ^ N = 1) :
      E.multiplesDivisor Q N = E.pointsDivisor ((zmodMonoidHomEquiv N _).symm ⟨Q, hQ⟩) := by
    rw [multiplesDivisor_eq_pointsDivisor]
    let e := ((ZMod.finEquiv N).toEquiv.trans (Equiv.addRight 1)).trans Multiplicative.ofAdd
    have he (a : Fin N) : Q ^ (a.val + 1) = (zmodMonoidHomEquiv N _).symm ⟨Q, hQ⟩ (e a) := by
      have h1 : (zmodMonoidHomEquiv N _).symm ⟨Q, hQ⟩ (.ofAdd 1) = Q :=
        zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨Q, hQ⟩
      conv_lhs => rw [← h1, ← map_pow]
      exact congrArg _ (Multiplicative.toAdd.injective (by simp [e, nsmul_eq_mul]))
    simp_rw [he]
    exact E.pointsDivisor_comp_equiv _ e
  rw [hdiv _ hPu, hdiv _ hP]
  let eu : Multiplicative (ZMod N) ≃ Multiplicative (ZMod N) :=
    Multiplicative.toAdd.trans ((Units.mulLeft u).trans Multiplicative.ofAdd)
  have hcomp : ((zmodMonoidHomEquiv N _).symm ⟨P ^ u.val.val, hPu⟩ : Multiplicative (ZMod N) → _) =
      ((zmodMonoidHomEquiv N _).symm ⟨P, hP⟩) ∘ eu := by
    funext x
    let a : ZMod N := Multiplicative.toAdd x
    have hx : x = .ofAdd a := rfl
    rw [hx]
    simp only [Function.comp_apply, eu, Equiv.trans_apply, toAdd_ofAdd, Units.mulLeft_apply,
      zmodMonoidHomEquiv_symm_apply]
    rw [← pow_mul, pow_eq_pow_mod hP]
    have hmod : (u.val * a).val % N = u.val.val * a.val % N := by
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]; simp
    rw [← hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [hcomp]
  exact E.pointsDivisor_comp_equiv _ eu

variable {E}

/-- **Points of Drinfeld exact order `N` are preserved under scaling by units in `(ℤ/Nℤ)ˣ`.** -/
theorem IsOfExactOrder.pow_unit {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : E.IsOfExactOrder P N) (u : (ZMod N)ˣ) : E.IsOfExactOrder (P ^ u.val.val) N := by
  have hD := E.multiplesDivisor_pow_unit hP.pow_eq_one u
  let H (I : E.carrier.IdealSheafData) : Prop :=
    ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)
  exact isOfExactOrder_def.mpr ((congrArg H hD.symm).mp (isOfExactOrder_def.mp hP))

/-- **For an `N`-torsion point `P` (`P ^ N = 1`), scaling by a unit `u : (ZMod N)ˣ` preserves and
reflects Drinfeld exact order `N`.** -/
@[simp, grind =]
theorem isOfExactOrder_pow_unit_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : P ^ N = 1)
    (u : (ZMod N)ˣ) : E.IsOfExactOrder (P ^ u.val.val) N ↔ E.IsOfExactOrder P N := by
  refine ⟨fun hPu ↦ ?_, fun h ↦ h.pow_unit u⟩
  have hinv := hPu.pow_unit u⁻¹
  rwa [pow_unit_pow_unit hP, mul_inv_cancel, Units.val_one, pow_val_one_eq_self hP] at hinv

end DiamondDivisor

section CyclicOne

/-- **Cyclic subgroup schemes of order `1` on an elliptic curve.** An ideal sheaf `I` on `E` cuts
out a cyclic subgroup scheme of rank `1` if and only if `I = E.zero.ker`. -/
@[simp, grind =]
theorem isCyclicSubgroup_one_iff {S : Scheme.{u}} (E : EllipticCurveGeom S)
    (I : E.carrier.IdealSheafData) : E.IsCyclicSubgroup I 1 ↔ I = E.zero.ker := by
  constructor
  · intro h
    obtain ⟨grp, hi⟩ := h.exists_grpObj_isMonHom
    let _ := grp; let _ := hi
    let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
      Over.homMk I.subschemeι
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    have he : I ≤ E.zero.ker := by
      have h1 := (TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_le i).mp ⟨grp, hi⟩
      simpa only [i, Over.homMk_left, Scheme.IdealSheafData.ker_subschemeι,
        EllipticCurveGeom.one_left] using h1.1
    have := h.isFinite; have := h.flat
    have : IsClosedImmersion E.zero := E.zero.isClosedImmersion_of_comp_eq_id E.zero_comp
    have := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (f := E.structureMap) E.zero E.zero_comp).flat
    exact Scheme.IdealSheafData.eq_of_le_of_finrank_eq he E.structureMap (by
      rw [Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id E.zero E.zero_comp]
      exact funext h.finrank_eq)
  · rintro rfl
    have hD : E.multiplesDivisor 1 1 = E.zero.ker := by
      rw [multiplesDivisor_succ, multiplesDivisor_zero, ← Scheme.IdealSheafData.one_eq_top,
        _root_.one_mul, zero_add, pow_one, hom_one_left, Over.tensorUnit_hom]
      exact congrArg Scheme.Hom.ker (Category.id_comp E.zero)
    rw [← hD]
    exact (isOfExactOrder_one_iff.mpr rfl).isCyclicSubgroup_multiplesDivisor

end CyclicOne

end EllipticCurveGeom

/-! ### Diamond automorphisms on `[Γ₁(N)]_naive` and `[Γ₁(N)]`, and `[Γ₀(1)]` triviality -/

namespace ModuliProblem

section NaiveDiamond

variable (B : Scheme.{u}) (N : ℕ)

/-- **The right diamond action of `(ℤ/Nℤ)ˣ` on `[Γ₁(N)]_naive`.** -/
noncomputable def gammaOneNaiveDiamondAction : (ZMod N)ˣᵐᵒᵖ →* Aut (gammaOneNaive B N) :=
  (naiveLevelAction B (Multiplicative (ZMod N))).comp
    (MonoidHom.op (zmodUnitsMulAutEquiv N).toMonoidHom)

/-- Definitional formula for `gammaOneNaiveDiamondAction B N` via `naiveLevelAction`. -/
theorem gammaOneNaiveDiamondAction_def :
    gammaOneNaiveDiamondAction B N =
      (naiveLevelAction B (Multiplicative (ZMod N))).comp
        (MonoidHom.op (zmodUnitsMulAutEquiv N).toMonoidHom) := by rfl

variable {B N}

/-- Evaluation of the naive diamond action `⟨u⟩_naive` on underlying group homomorphisms. -/
@[simp]
theorem naiveLevelEquiv_gammaOneNaiveDiamondAction_hom_app (u : (ZMod N)ˣᵐᵒᵖ) (X : EllObj B)
    (α : (gammaOneNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneNaiveDiamondAction B N u).asIso.hom.app (op X) α)).1 =
      (naiveLevelEquiv X α).1.comp (zmodUnitsMulAutEquiv N u.unop).toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_hom_app _ X α

/-- Evaluation of the inverse naive diamond action on underlying group homomorphisms. -/
@[simp]
theorem naiveLevelEquiv_gammaOneNaiveDiamondAction_inv_app (u : (ZMod N)ˣᵐᵒᵖ) (X : EllObj B)
    (α : (gammaOneNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneNaiveDiamondAction B N u).asIso.inv.app (op X) α)).1 =
      (naiveLevelEquiv X α).1.comp (zmodUnitsMulAutEquiv N u.unop).symm.toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_inv_app _ X α

/-- **Freeness of the naive diamond action over a nonempty base.** -/
theorem eq_one_of_gammaOneNaiveDiamondAction_hom_app_eq_self {X : EllObj B} [Nonempty X.base]
    {u : (ZMod N)ˣᵐᵒᵖ} {α : (gammaOneNaive B N).obj (op X)}
    (h : (gammaOneNaiveDiamondAction B N u).asIso.hom.app (op X) α = α) : u = 1 := by
  simpa [gammaOneNaiveDiamondAction] using eq_one_of_naiveLevelAction_hom_app_eq_self h

/-- **Compatibility of `[Γ(N)]_naive ⟶ [Γ₁(N)]_naive` with upper-triangular matrices in
`GL₂(ℤ/Nℤ)`.** -/
@[reassoc]
theorem gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive_of_upperTriangular
    {g : GL (Fin 2) (ZMod N)} {u : (ZMod N)ˣ} (hu : (u : ZMod N) = g 0 0) (h₁₀ : g 1 0 = 0) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveToGammaOneNaive B N =
      gammaNaiveToGammaOneNaive B N ≫ (gammaOneNaiveDiamondAction B N (.op u)).asIso.hom := by
  ext X α z; simp [hu, h₁₀]

section Points

variable [NeZero N]

/-- On `S`-points of `E[N]`, `⟨u⟩_naive` scales `P` to `P ^ u.unop.val.val`. -/
theorem gammaOneNaiveEquiv_gammaOneNaiveDiamondAction_hom_app_torsionι (u : (ZMod N)ˣᵐᵒᵖ)
    (X : EllObj B) (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneNaiveEquiv X
        ((gammaOneNaiveDiamondAction B N u).asIso.hom.app (op X) α)).1 ≫ X.curve.torsionι N =
      ((gammaOneNaiveEquiv X α).1 ≫ X.curve.torsionι N) ^ u.unop.val.val := by
  rw [← naiveLevelEquiv_gammaOneNaiveEquiv_symm_apply, Equiv.symm_apply_apply]; simp

/-- On `S`-points of `E[N]`, the inverse naive diamond operator scales `P` to
`P ^ (u.unop⁻¹).val.val`. -/
theorem gammaOneNaiveEquiv_gammaOneNaiveDiamondAction_inv_app_torsionι (u : (ZMod N)ˣᵐᵒᵖ)
    (X : EllObj B) (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneNaiveEquiv X
        ((gammaOneNaiveDiamondAction B N u).asIso.inv.app (op X) α)).1 ≫ X.curve.torsionι N =
      ((gammaOneNaiveEquiv X α).1 ≫ X.curve.torsionι N) ^ (u.unop⁻¹).val.val := by
  rw [← naiveLevelEquiv_gammaOneNaiveEquiv_symm_apply, Equiv.symm_apply_apply]; simp

end Points

end NaiveDiamond

section IntegralDiamond

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

private noncomputable def gammaOneDiamondEnd (u : (ZMod N)ˣ) : gammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom fun α ↦ (gammaOneEquiv X.unop).symm
    ⟨(gammaOneEquiv X.unop α).1 ^ u.val.val, (gammaOneEquiv X.unop α).2.pow_unit u⟩
  naturality X Y φ := by
    ext α
    refine (gammaOneEquiv Y.unop).injective (Subtype.ext ?_)
    simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop φ, gammaOneEquiv_map, gammaOneEquiv_map, Equiv.apply_symm_apply,
      map_pow]

private theorem gammaOneEquiv_gammaOneDiamondEnd_app (u : (ZMod N)ˣ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondEnd B N u).app (op X) α)).1 =
      (gammaOneEquiv X α).1 ^ u.val.val := by simp [gammaOneDiamondEnd]

private theorem gammaOneDiamondEnd_comp (u v : (ZMod N)ˣ) :
    gammaOneDiamondEnd B N u ≫ gammaOneDiamondEnd B N v = gammaOneDiamondEnd B N (u * v) := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  induction X with | op X =>
  ext α
  refine (gammaOneEquiv X).injective (Subtype.ext ?_)
  have hP := (gammaOneEquiv X α).2.pow_eq_one
  change (gammaOneEquiv X ((gammaOneDiamondEnd B N v).app (op X)
      ((gammaOneDiamondEnd B N u).app (op X) α))).1 =
    (gammaOneEquiv X ((gammaOneDiamondEnd B N (u * v)).app (op X) α)).1
  rw [gammaOneEquiv_gammaOneDiamondEnd_app, gammaOneEquiv_gammaOneDiamondEnd_app,
    gammaOneEquiv_gammaOneDiamondEnd_app, EllipticCurveGeom.pow_unit_pow_unit hP]

private theorem gammaOneDiamondEnd_one : gammaOneDiamondEnd B N 1 = 𝟙 (gammaOne B N) := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  induction X with | op X =>
  ext α
  refine (gammaOneEquiv X).injective (Subtype.ext ?_)
  have hP := (gammaOneEquiv X α).2.pow_eq_one
  change (gammaOneEquiv X ((gammaOneDiamondEnd B N 1).app (op X) α)).1 = (gammaOneEquiv X α).1
  rw [gammaOneEquiv_gammaOneDiamondEnd_app, Units.val_one,
    EllipticCurveGeom.pow_val_one_eq_self hP]

/-- **The right diamond action of `(ℤ/Nℤ)ˣ` on the integral Drinfeld moduli problem `[Γ₁(N)]`.**
For `N ≠ 0`, `u ∈ (ℤ/Nℤ)ˣ` sends `P` to `P ^ u.val.val`
(`gammaOneEquiv_gammaOneDiamondAction_hom_app`). -/
noncomputable def gammaOneDiamondAction : (ZMod N)ˣᵐᵒᵖ →* Aut (gammaOne B N) where
  toFun u := Aut.of
    { hom := gammaOneDiamondEnd B N u.unop
      inv := gammaOneDiamondEnd B N u.unop⁻¹
      hom_inv_id := by rw [gammaOneDiamondEnd_comp, mul_inv_cancel, gammaOneDiamondEnd_one]
      inv_hom_id := by rw [gammaOneDiamondEnd_comp, inv_mul_cancel, gammaOneDiamondEnd_one] }
  map_one' := Aut.ext (by rw [Aut.one_asIso]; exact Iso.ext (gammaOneDiamondEnd_one B N))
  map_mul' u v := Aut.ext (by
    rw [Aut.mul_asIso]; exact Iso.ext (gammaOneDiamondEnd_comp B N v.unop u.unop).symm)

variable {B N}

/-- Evaluation of the Drinfeld diamond action `⟨u⟩` on `S`-points of exact order `N`. -/
@[simp, grind =]
theorem gammaOneEquiv_gammaOneDiamondAction_hom_app (u : (ZMod N)ˣᵐᵒᵖ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondAction B N u).asIso.hom.app (op X) α)).1 =
      (gammaOneEquiv X α).1 ^ u.unop.val.val :=
  gammaOneEquiv_gammaOneDiamondEnd_app B N u.unop X α

/-- Evaluation of the inverse Drinfeld diamond action on `S`-points of exact order `N`. -/
@[simp, grind =]
theorem gammaOneEquiv_gammaOneDiamondAction_inv_app (u : (ZMod N)ˣᵐᵒᵖ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondAction B N u).asIso.inv.app (op X) α)).1 =
      (gammaOneEquiv X α).1 ^ (u.unop⁻¹).val.val :=
  gammaOneEquiv_gammaOneDiamondEnd_app B N u.unop⁻¹ X α

variable (B N) in
/-- **Strict diamond invariance of `[Γ₁(N)] ⟶ [Γ₀(N)]`.** -/
@[reassoc (attr := simp)]
theorem gammaOneDiamondAction_hom_comp_gammaOneToGammaZero (u : (ZMod N)ˣᵐᵒᵖ) :
    (gammaOneDiamondAction B N u).asIso.hom ≫ gammaOneToGammaZero B N =
      gammaOneToGammaZero B N := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  induction X with | op X =>
  ext α
  refine (gammaZeroEquiv X).injective (Subtype.ext ?_)
  change (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X)
      (((gammaOneDiamondAction B N u).asIso.hom).app (op X) α))).1 =
    (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X) α)).1
  rw [gammaZeroEquiv_gammaOneToGammaZero_app, gammaZeroEquiv_gammaOneToGammaZero_app,
    gammaOneEquiv_gammaOneDiamondAction_hom_app]
  exact X.curve.multiplesDivisor_pow_unit (gammaOneEquiv X α).2.pow_eq_one u.unop

/-- **Equivariance of `[Γ₁(N)] ⟶ [Γ₁(N)]_naive` under `(ℤ/Nℤ)ˣ` where `N` is invertible on `B`.** -/
@[reassoc (attr := simp)]
theorem gammaOneDiamondAction_hom_comp_gammaOneToGammaOneNaive
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (u : (ZMod N)ˣᵐᵒᵖ) :
    (gammaOneDiamondAction B N u).asIso.hom ≫ gammaOneToGammaOneNaive B N hN =
      gammaOneToGammaOneNaive B N hN ≫ (gammaOneNaiveDiamondAction B N u).asIso.hom := by
  refine naiveLevel_hom_ext fun X α ↦ (zmodMonoidHomEquiv N _).injective (Subtype.ext ?_)
  rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply]
  change (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app (op X)
      (((gammaOneDiamondAction B N u).asIso.hom).app (op X) α))).1 (.ofAdd 1) =
    (naiveLevelEquiv X (((gammaOneNaiveDiamondAction B N u).asIso.hom).app (op X)
      ((gammaOneToGammaOneNaive B N hN).app (op X) α))).1 (.ofAdd 1)
  rw [naiveLevelEquiv_gammaOneToGammaOneNaive_app_one, gammaOneEquiv_gammaOneDiamondAction_hom_app,
    naiveLevelEquiv_gammaOneNaiveDiamondAction_hom_app, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, zmodUnitsMulAutEquiv_apply, _root_.mul_one,
    naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply]

/-- **Freeness of the integral Drinfeld diamond action over nonempty bases where `N` is invertible
on `B`.** -/
theorem eq_one_of_gammaOneDiamondAction_hom_app_eq_self {X : EllObj B} [Nonempty X.base]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {u : (ZMod N)ˣᵐᵒᵖ} {α : (gammaOne B N).obj (op X)}
    (h : (gammaOneDiamondAction B N u).asIso.hom.app (op X) α = α) : u = 1 := by
  apply eq_one_of_gammaOneNaiveDiamondAction_hom_app_eq_self
    (α := (gammaOneToGammaOneNaive B N hN).app (op X) α)
  have hcomp := congrArg (fun f : gammaOne B N ⟶ gammaOneNaive B N ↦ f.app (op X) α)
    (gammaOneDiamondAction_hom_comp_gammaOneToGammaOneNaive hN u)
  exact hcomp.symm.trans (congrArg ((gammaOneToGammaOneNaive B N hN).app (op X)) h)

end IntegralDiamond

section GammaZeroOne

variable {B : Scheme.{u}}

/-- Every object of `Ell/B` possesses a unique `[Γ₀(1)]`-structure, cut out by `E.zero.ker`. -/
noncomputable instance instUniqueGammaZeroOneObj (X : (EllObj B)ᵒᵖ) :
    Unique ((gammaZero B 1).obj X) where
  default := (gammaZeroEquiv X.unop).symm
    ⟨X.unop.curve.zero.ker, (X.unop.curve.isCyclicSubgroup_one_iff _).mpr rfl⟩
  uniq α := (gammaZeroEquiv X.unop).injective <| Subtype.ext <| by
    rw [Equiv.apply_symm_apply]
    exact (X.unop.curve.isCyclicSubgroup_one_iff _).mp (gammaZeroEquiv X.unop α).2

variable (B) in
/-- **`[Γ₀(1)]` is canonically isomorphic to the terminal moduli problem `[Γ(1)]`.** -/
noncomputable def gammaZeroOneIso : gammaZero B 1 ≅ 𝟙_ (ModuliProblem B) := isoTensorUnitOfUnique _

variable (B) in
/-- Compatibility of `[Γ₁(1)] ⟶ [Γ₀(1)]` with the canonical trivializations to `𝟙_`. -/
@[reassoc (attr := simp)]
theorem gammaOneToGammaZero_comp_gammaZeroOneIso_hom :
    gammaOneToGammaZero B 1 ≫ (gammaZeroOneIso B).hom = (gammaOneOneIso B).hom := toUnit_unique _ _

end GammaZeroOne

end ModuliProblem

end TauCeti.AlgebraicGeometry
