module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Polynomial.RingDivision
public import PaperLib.NumberTheory.AlgebraicKTheory.TwistedHurwitzElement
public import PaperLib.RingTheory.FittingIdeal.Exact
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Iwasawa Tate-Twist Duality and Higher Stickelberger Annihilation of Étale Cohomology

Building on `PaperLib.NumberTheory.AlgebraicKTheory.HurwitzBernoulliCongruence` and
`PaperLib.NumberTheory.AlgebraicKTheory.TwistedHurwitzElement`, this module establishes Iwasawa
Tate-twist, Kummer duality, complex-conjugation parity reversal, cyclotomic tower descent, and
Bayer–Neukirch–Kurihara Fitting-ideal functoriality proving higher Stickelberger annihilation of
$H^2_{\mathrm{et}}(\mathcal{O}_F[1/p], \mathbb{Z}_p(m))$ ($m \ge 2$, $p \neq 2$):

* J. Coates and W. Sinnott (1974), *An analogue of Stickelberger's theorem for the higher
  K-groups*, *Inventiones Mathematicae* **24**, 149–161 (§2–§6).
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften **323**, Springer, Ch. VIII and Ch. XI.
-/

@[expose] public noncomputable section

open scoped BigOperators Padic Polynomial TensorProduct

namespace Stickelberger

/-! ### 1. Character Twists, Contragredient Antipodes, Tate Twists, and Kummer Duals -/

section CharacterTwistsAndKummerDuals

private lemma single_eq_smul_single_one {R G : Type*} [CommRing R] [CommGroup G]
    (g : G) (r : R) :
    MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Underlying ring endomorphism of the $k$-th character twist on $R[G]$. -/
def charTwistRingHom {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) : MonoidAlgebra R G →+* MonoidAlgebra R G :=
  MonoidAlgebra.liftNCRingHom MonoidAlgebra.singleOneRingHom
    { toFun := fun g ↦ MonoidAlgebra.single g (((χ g ^ k : Rˣ) : R))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h ↦ by
        rw [MonoidAlgebra.single_mul_single, map_mul, mul_zpow, Units.val_mul] }
    (fun _ _ ↦ Commute.all _ _)

/-- Action of `charTwistRingHom` on `MonoidAlgebra.single`. -/
@[scoped simp]
theorem charTwistRingHom_single {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (g : G) (r : R) :
    charTwistRingHom χ k (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * ((χ g ^ k : Rˣ) : R)) := by
  simp [charTwistRingHom, MonoidAlgebra.liftNCRingHom_single]

/-- Composition law $\mathrm{tw}_{\chi, k} \circ \mathrm{tw}_{\chi, \ell} =
\mathrm{tw}_{\chi, k + \ell}$. -/
theorem charTwistRingHom_comp {R G : Type*} [CommRing R] [CommGroup G] (χ : G →* Rˣ) (k ℓ : ℤ) :
    (charTwistRingHom χ k).comp (charTwistRingHom χ ℓ) = charTwistRingHom χ (k + ℓ) := by
  refine RingHom.ext fun ξ ↦ ?_
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r =>
    simp only [RingHom.comp_apply, charTwistRingHom_single, zpow_add, Units.val_mul]
    congr 1
    ring

/-- At exponent $0$, `charTwistRingHom` is the identity on $R[G]$. -/
@[scoped simp]
theorem charTwistRingHom_zero {R G : Type*} [CommRing R] [CommGroup G] (χ : G →* Rˣ) :
    charTwistRingHom χ 0 = RingHom.id (MonoidAlgebra R G) := by
  refine RingHom.ext fun ξ ↦ ?_
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [charTwistRingHom_single]

/-- Inverse-pair certificate for `charTwistRingHom χ k` and `charTwistRingHom χ (-k)`. -/
theorem charTwistRingHom_invPair {R G : Type*} [CommRing R] [CommGroup G] (χ : G →* Rˣ) (k : ℤ) :
    RingHomInvPair (charTwistRingHom χ k) (charTwistRingHom χ (-k)) :=
  ⟨by rw [charTwistRingHom_comp, neg_add_cancel, charTwistRingHom_zero],
   by rw [charTwistRingHom_comp, add_neg_cancel, charTwistRingHom_zero]⟩

/-- Symmetric inverse-pair certificate for `charTwistRingHom χ (-k)` and `charTwistRingHom χ k`. -/
theorem charTwistRingHom_invPair_symm {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) : RingHomInvPair (charTwistRingHom χ (-k)) (charTwistRingHom χ k) :=
  ⟨by rw [charTwistRingHom_comp, add_neg_cancel, charTwistRingHom_zero],
   by rw [charTwistRingHom_comp, neg_add_cancel, charTwistRingHom_zero]⟩

/-- $R$-algebra automorphism $\mathrm{tw}_{\chi, k} : R[G] \xrightarrow{\sim} R[G]$ sending
$[g] \mapsto \chi(g)^k [g]$, with inverse $\mathrm{tw}_{\chi, -k}$. -/
def charTwistAlgEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G where
  toFun := charTwistRingHom χ k
  invFun := charTwistRingHom χ (-k)
  left_inv ξ := by
    simpa [charTwistRingHom_zero] using RingHom.congr_fun (charTwistRingHom_comp χ (-k) k) ξ
  right_inv ξ := by
    simpa [charTwistRingHom_zero] using RingHom.congr_fun (charTwistRingHom_comp χ k (-k)) ξ
  map_mul' := (charTwistRingHom χ k).map_mul
  map_add' := (charTwistRingHom χ k).map_add
  commutes' r := by
    change charTwistRingHom χ k (MonoidAlgebra.single 1 r) = MonoidAlgebra.single 1 r
    simp [charTwistRingHom_single]

/-- Action of `charTwistAlgEquiv` on `MonoidAlgebra.single`. -/
@[scoped simp]
theorem charTwistAlgEquiv_single {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (g : G) (r : R) :
    charTwistAlgEquiv χ k (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * ((χ g ^ k : Rˣ) : R)) := charTwistRingHom_single χ k g r

/-- Inverse of `charTwistAlgEquiv χ k` is `charTwistAlgEquiv χ (-k)`. -/
@[scoped simp]
theorem charTwistAlgEquiv_symm {R G : Type*} [CommRing R] [CommGroup G] (χ : G →* Rˣ) (k : ℤ) :
    (charTwistAlgEquiv χ k).symm = charTwistAlgEquiv χ (-k) := AlgEquiv.ext fun _ ↦ rfl

/-- Applying `charTwistAlgEquiv χ (-k)` followed by `charTwistAlgEquiv χ k` is the identity. -/
@[scoped simp]
theorem charTwistAlgEquiv_apply_neg {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (ξ : MonoidAlgebra R G) :
    charTwistAlgEquiv χ k (charTwistAlgEquiv χ (-k) ξ) = ξ :=
  (charTwistAlgEquiv χ k).apply_symm_apply ξ

/-- Applying `charTwistAlgEquiv χ k` followed by `charTwistAlgEquiv χ (-k)` is the identity. -/
@[scoped simp]
theorem charTwistAlgEquiv_neg_apply {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (ξ : MonoidAlgebra R G) :
    charTwistAlgEquiv χ (-k) (charTwistAlgEquiv χ k ξ) = ξ :=
  (charTwistAlgEquiv χ k).symm_apply_apply ξ

/-- Underlying ring endomorphism of the Galois contragredient antipode $\iota_{R, G}$. -/
def groupRingAntipodeRingHom (R G : Type*) [CommRing R] [CommGroup G] :
    MonoidAlgebra R G →+* MonoidAlgebra R G :=
  MonoidAlgebra.liftNCRingHom MonoidAlgebra.singleOneRingHom
    { toFun := fun g ↦ MonoidAlgebra.single g⁻¹ 1,
      map_one' := by simp [MonoidAlgebra.one_def],
      map_mul' := fun g h ↦ by
        rw [MonoidAlgebra.single_mul_single, mul_one, mul_inv_rev, mul_comm] }
    (fun _ _ ↦ Commute.all _ _)

/-- Involutivity of `groupRingAntipodeRingHom`. -/
theorem groupRingAntipodeRingHom_involutive (R G : Type*) [CommRing R] [CommGroup G]
    (ξ : MonoidAlgebra R G) :
    groupRingAntipodeRingHom R G (groupRingAntipodeRingHom R G ξ) = ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [groupRingAntipodeRingHom, MonoidAlgebra.liftNCRingHom_single]

/-- Galois contragredient antipode $\iota_{R, G} : R[G] \xrightarrow{\sim} R[G]$ sending
$[g] \mapsto [g^{-1}]$. -/
def groupRingAntipode (R G : Type*) [CommRing R] [CommGroup G] :
    MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G where
  toFun := groupRingAntipodeRingHom R G
  invFun := groupRingAntipodeRingHom R G
  left_inv := groupRingAntipodeRingHom_involutive R G
  right_inv := groupRingAntipodeRingHom_involutive R G
  map_mul' := (groupRingAntipodeRingHom R G).map_mul
  map_add' := (groupRingAntipodeRingHom R G).map_add
  commutes' r := by
    change groupRingAntipodeRingHom R G (MonoidAlgebra.single 1 r) = MonoidAlgebra.single 1 r
    simp [groupRingAntipodeRingHom, MonoidAlgebra.liftNCRingHom_single]

/-- Action of `groupRingAntipode` on `MonoidAlgebra.single`. -/
@[scoped simp]
theorem groupRingAntipode_single (R G : Type*) [CommRing R] [CommGroup G] (g : G) (r : R) :
    groupRingAntipode R G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  simp [groupRingAntipode, groupRingAntipodeRingHom, MonoidAlgebra.liftNCRingHom_single]

/-- Involutivity $\iota_{R, G}(\iota_{R, G}(\xi)) = \xi$. -/
@[scoped simp]
theorem groupRingAntipode_involutive (R G : Type*) [CommRing R] [CommGroup G]
    (ξ : MonoidAlgebra R G) :
    groupRingAntipode R G (groupRingAntipode R G ξ) = ξ :=
  groupRingAntipodeRingHom_involutive R G ξ

/-- Commutation $\iota_{R, G}(\mathrm{tw}_{\chi, k}(\xi)) =
\mathrm{tw}_{\chi, -k}(\iota_{R, G}(\xi))$. -/
theorem groupRingAntipode_charTwistAlgEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (ξ : MonoidAlgebra R G) :
    groupRingAntipode R G (charTwistAlgEquiv χ k ξ) =
      charTwistAlgEquiv χ (-k) (groupRingAntipode R G ξ) := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r =>
    simp only [charTwistAlgEquiv_single, groupRingAntipode_single, map_inv, inv_zpow', zpow_neg,
      inv_inv]

/-- Covariant $k$-fold Tate twist $M(\chi^k)$ of an $R[G]$-module $M$ along $\chi : G \to R^\times$,
with twisted $R[G]$-action $\xi \bullet_k x = \mathrm{tw}_{\chi, k}(\xi) \cdot x$. -/
@[ext]
structure TateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) where
  /-- Underlying element of $M$. -/
  ofTateTwist : M

/-- Canonical equivalence between `TateTwist χ k M` and `M`. -/
def tateTwistEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) : TateTwist χ k M ≃ M :=
  ⟨TateTwist.ofTateTwist, (⟨·⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `TateTwist` inherits `Inhabited` from `M`. -/
scoped instance instInhabitedTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [Inhabited M] : Inhabited (TateTwist χ k M) :=
  ⟨⟨default⟩⟩

/-- `TateTwist` inherits `Subsingleton` from `M`. -/
scoped instance instSubsingletonTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [Subsingleton M] : Subsingleton (TateTwist χ k M) :=
  (tateTwistEquiv χ k M).injective.subsingleton

/-- `TateTwist` inherits `Nontrivial` from `M`. -/
scoped instance instNontrivialTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [Nontrivial M] : Nontrivial (TateTwist χ k M) :=
  (tateTwistEquiv χ k M).symm.injective.nontrivial

/-- `TateTwist` inherits `Finite` from `M`. -/
scoped instance instFiniteTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [Finite M] : Finite (TateTwist χ k M) :=
  Finite.of_injective TateTwist.ofTateTwist (tateTwistEquiv χ k M).injective

/-- Additive commutative group structure on `TateTwist χ k M` inherited from `M`. -/
scoped instance instAddCommGroupTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] : AddCommGroup (TateTwist χ k M) :=
  (tateTwistEquiv χ k M).addCommGroup

/-- Base $R$-module structure on `TateTwist χ k M` inherited untwisted from `M`. -/
scoped instance instModuleBaseTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module R M] :
    Module R (TateTwist χ k M) :=
  (tateTwistEquiv χ k M).addEquiv.module R

/-- Twisted $R[G]$-module structure on `TateTwist χ k M` via `charTwistAlgEquiv χ k`. -/
scoped instance instModuleGroupRingTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    Module (MonoidAlgebra R G) (TateTwist χ k M) where
  smul ξ x := ⟨charTwistAlgEquiv χ k ξ • x.ofTateTwist⟩
  one_smul x := TateTwist.ext (by
    change charTwistAlgEquiv χ k 1 • x.ofTateTwist = x.ofTateTwist
    rw [map_one, one_smul])
  mul_smul ξ η x := TateTwist.ext (by
    change charTwistAlgEquiv χ k (ξ * η) • x.ofTateTwist =
      charTwistAlgEquiv χ k ξ • (charTwistAlgEquiv χ k η • x.ofTateTwist)
    rw [map_mul, mul_smul])
  smul_zero ξ := TateTwist.ext (smul_zero (charTwistAlgEquiv χ k ξ))
  smul_add ξ x y := TateTwist.ext (smul_add (charTwistAlgEquiv χ k ξ) _ _)
  add_smul ξ η x := TateTwist.ext (by
    change charTwistAlgEquiv χ k (ξ + η) • x.ofTateTwist =
      charTwistAlgEquiv χ k ξ • x.ofTateTwist + charTwistAlgEquiv χ k η • x.ofTateTwist
    rw [map_add, add_smul])
  zero_smul x := TateTwist.ext (by
    change charTwistAlgEquiv χ k 0 • x.ofTateTwist = 0
    rw [map_zero, zero_smul])

/-- Scalar tower compatibility between $R$ and $R[G]$ on `TateTwist χ k M`. -/
scoped instance instIsScalarTowerTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M] :
    IsScalarTower R (MonoidAlgebra R G) (TateTwist χ k M) where
  smul_assoc r ξ x := TateTwist.ext (by
    change charTwistAlgEquiv χ k (r • ξ) • x.ofTateTwist =
      r • (charTwistAlgEquiv χ k ξ • x.ofTateTwist)
    rw [map_smul (charTwistAlgEquiv χ k), smul_assoc])

/-- Canonical $R$-linear equivalence $M \simeq_R M(\chi^k)$ on underlying $R$-modules. -/
def toTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M : Type*} [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] TateTwist χ k M :=
  ((tateTwistEquiv χ k M).addEquiv.linearEquiv R).symm

/-- Unwrapping `ξ • x` in `TateTwist χ k M`. -/
@[scoped simp]
theorem ofTateTwist_smul {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (ξ : MonoidAlgebra R G) (x : TateTwist χ k M) :
    (ξ • x).ofTateTwist = charTwistAlgEquiv χ k ξ • x.ofTateTwist :=
  rfl

/-- Group-element action $[g] \bullet_k x = \chi(g)^k ([g] \cdot x)$ on `TateTwist χ k M`. -/
theorem single_smul_tateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    (g : G) (x : TateTwist χ k M) :
    MonoidAlgebra.single g (1 : R) • x =
      ((χ g ^ k : Rˣ) : R) • ⟨MonoidAlgebra.single g (1 : R) • x.ofTateTwist⟩ := by
  ext
  change charTwistAlgEquiv χ k (MonoidAlgebra.single g 1) • x.ofTateTwist =
    ((χ g ^ k : Rˣ) : R) • (MonoidAlgebra.single g (1 : R) • x.ofTateTwist)
  rw [charTwistAlgEquiv_single, one_mul, single_eq_smul_single_one, smul_assoc]

/-- Semilinear equivalence $M(\chi^k) \simeq_{\mathrm{tw}_{\chi, k}} M$ over $R[G]$. -/
def ofTateTwistSemilinearEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    @LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _
      (charTwistRingHom χ k) (charTwistRingHom χ (-k))
      (charTwistRingHom_invPair χ k) (charTwistRingHom_invPair_symm χ k)
      (TateTwist χ k M) M _ _ _ _ := by
  have : RingHomInvPair (charTwistRingHom χ k) (charTwistRingHom χ (-k)) :=
    charTwistRingHom_invPair χ k
  have : RingHomInvPair (charTwistRingHom χ (-k)) (charTwistRingHom χ k) :=
    charTwistRingHom_invPair_symm χ k
  exact { toFun := TateTwist.ofTateTwist, invFun := (⟨·⟩), left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Inverse semilinear equivalence $M \simeq_{\mathrm{tw}_{\chi, -k}} M(\chi^k)$ over $R[G]$. -/
def toTateTwistSemilinearEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    @LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _
      (charTwistRingHom χ (-k)) (charTwistRingHom χ k)
      (charTwistRingHom_invPair_symm χ k) (charTwistRingHom_invPair χ k)
      M (TateTwist χ k M) _ _ _ _ := by
  have : RingHomInvPair (charTwistRingHom χ (-k)) (charTwistRingHom χ k) :=
    charTwistRingHom_invPair_symm χ k
  have : RingHomInvPair (charTwistRingHom χ k) (charTwistRingHom χ (-k)) :=
    charTwistRingHom_invPair χ k
  refine { toFun := (⟨·⟩), invFun := TateTwist.ofTateTwist, left_inv := fun _ ↦ rfl,
           right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun ξ m ↦ ?_ }
  ext
  change ξ • m = charTwistAlgEquiv χ k (charTwistAlgEquiv χ (-k) ξ) • m
  rw [charTwistAlgEquiv_apply_neg]

/-- `TateTwist χ k M` inherits finite generation over $R[G]$ from $M$. -/
scoped instance instModuleFiniteGroupRingTateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    [Module.Finite (MonoidAlgebra R G) M] :
    Module.Finite (MonoidAlgebra R G) (TateTwist χ k M) := by
  have : RingHomInvPair (charTwistRingHom χ (-k)) (charTwistRingHom χ k) :=
    charTwistRingHom_invPair_symm χ k
  have : RingHomInvPair (charTwistRingHom χ k) (charTwistRingHom χ (-k)) :=
    charTwistRingHom_invPair χ k
  exact Module.Finite.of_surjective (toTateTwistSemilinearEquiv χ k M).toLinearMap
    (toTateTwistSemilinearEquiv χ k M).surjective

/-- Annihilator transport $\mathrm{Ann}_{R[G]}(M(\chi^k)) =
\mathrm{tw}_{\chi, -k}(\mathrm{Ann}_{R[G]}(M))$. -/
theorem annihilator_tateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    Module.annihilator (MonoidAlgebra R G) (TateTwist χ k M) =
      (Module.annihilator (MonoidAlgebra R G) M).map (charTwistRingHom χ (-k)) := by
  ext ξ
  have hsurj : Function.Surjective (charTwistRingHom χ (-k)) :=
    (charTwistAlgEquiv χ (-k)).surjective
  rw [Module.mem_annihilator, Ideal.mem_map_iff_of_surjective _ hsurj]
  have hmem : (∃ η ∈ Module.annihilator (MonoidAlgebra R G) M, charTwistRingHom χ (-k) η = ξ) ↔
      charTwistAlgEquiv χ k ξ ∈ Module.annihilator (MonoidAlgebra R G) M := by
    refine ⟨?_, fun hξ ↦ ⟨charTwistAlgEquiv χ k ξ, hξ, charTwistAlgEquiv_neg_apply χ k ξ⟩⟩
    rintro ⟨η, hη, rfl⟩
    change charTwistAlgEquiv χ k (charTwistAlgEquiv χ (-k) η) ∈ _
    rwa [charTwistAlgEquiv_apply_neg]
  rw [hmem, Module.mem_annihilator]
  exact ⟨fun h m ↦ congrArg TateTwist.ofTateTwist (h ⟨m⟩),
    fun h x ↦ TateTwist.ext (h x.ofTateTwist)⟩

/-- If $\eta$ annihilates $M$, then $\mathrm{tw}_{\chi, -k}(\eta)$ annihilates $M(\chi^k)$. -/
theorem smul_eq_zero_tateTwist_of_mem_annihilator {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    {η : MonoidAlgebra R G} (hη : η ∈ Module.annihilator (MonoidAlgebra R G) M)
    (x : TateTwist χ k M) :
    charTwistAlgEquiv χ (-k) η • x = 0 := by
  ext
  change charTwistAlgEquiv χ k (charTwistAlgEquiv χ (-k) η) • x.ofTateTwist = 0
  rw [charTwistAlgEquiv_apply_neg]
  exact Module.mem_annihilator.mp hη x.ofTateTwist

/-- The $k$-twisted Kummer dual $\mathrm{Hom}_R(M, B_0(\chi^k))$ with contragredient twisted
$R[G]$-action $([g] \cdot \varphi)(x) = \chi(g)^k \varphi([g^{-1}] \cdot x)$. -/
@[ext]
structure KummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup B₀] [Module R B₀] where
  /-- Underlying $R$-linear functional $M \to_R B_0$. -/
  toLinearMap : M →ₗ[R] B₀

/-- Canonical equivalence between `KummerDual χ k M B₀` and `M →ₗ[R] B₀`. -/
def kummerDualEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup B₀] [Module R B₀] : KummerDual χ k M B₀ ≃ (M →ₗ[R] B₀) :=
  ⟨KummerDual.toLinearMap, (⟨·⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `KummerDual` inherits `Inhabited`. -/
scoped instance instInhabitedKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup B₀] [Module R B₀] : Inhabited (KummerDual χ k M B₀) :=
  ⟨⟨0⟩⟩

/-- Additive commutative group structure on `KummerDual χ k M B₀`. -/
scoped instance instAddCommGroupKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup B₀] [Module R B₀] : AddCommGroup (KummerDual χ k M B₀) :=
  (kummerDualEquiv χ k M B₀).addCommGroup

/-- Base $R$-module structure on `KummerDual χ k M B₀`. -/
scoped instance instModuleBaseKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup B₀] [Module R B₀] : Module R (KummerDual χ k M B₀) :=
  (kummerDualEquiv χ k M B₀).addEquiv.module R

/-- Contragredient twisted $R[G]$-module structure on `KummerDual χ k M B₀`:
$(\xi \cdot \varphi)(m) = \varphi(\iota_{R, G}(\mathrm{tw}_{\chi, k}(\xi)) \cdot m)$. -/
scoped instance instModuleGroupRingKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀] :
    Module (MonoidAlgebra R G) (KummerDual χ k M B₀) where
  smul ξ φ :=
    ⟨{ toFun := fun m ↦ φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k ξ) • m)
       map_add' := fun _ _ ↦ by rw [smul_add, map_add]
       map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, smul_comm, LinearMap.map_smul] }⟩
  one_smul φ := KummerDual.ext (LinearMap.ext fun m ↦ by
    change φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k 1) • m) = φ.toLinearMap m
    rw [map_one, map_one, one_smul])
  mul_smul ξ η φ := KummerDual.ext (LinearMap.ext fun m ↦ by
    change φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k (ξ * η)) • m) =
      φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k η) •
        (groupRingAntipode R G (charTwistAlgEquiv χ k ξ) • m))
    rw [map_mul, map_mul, mul_comm, mul_smul])
  smul_zero _ := KummerDual.ext (LinearMap.ext fun _ ↦ rfl)
  smul_add _ _ _ := KummerDual.ext (LinearMap.ext fun _ ↦ rfl)
  add_smul ξ η φ := KummerDual.ext (LinearMap.ext fun m ↦ by
    change φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k (ξ + η)) • m) =
      φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k ξ) • m) +
        φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k η) • m)
    rw [map_add, map_add, add_smul, map_add])
  zero_smul φ := KummerDual.ext (LinearMap.ext fun m ↦ by
    change φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k 0) • m) = 0
    rw [map_zero, map_zero, zero_smul, map_zero])

/-- Scalar tower compatibility between $R$ and $R[G]$ on `KummerDual χ k M B₀`. -/
scoped instance instIsScalarTowerKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀] :
    IsScalarTower R (MonoidAlgebra R G) (KummerDual χ k M B₀) where
  smul_assoc r ξ φ := KummerDual.ext (LinearMap.ext fun m ↦ by
    change φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k (r • ξ)) • m) =
      r • φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ k ξ) • m)
    rw [map_smul (charTwistAlgEquiv χ k), map_smul (groupRingAntipode R G), smul_assoc,
      φ.toLinearMap.map_smul])

/-- Explicit group-element action $([g] \cdot \varphi)(m) = \chi(g)^k \varphi([g^{-1}] \cdot m)$
on `KummerDual χ k M B₀`. -/
theorem single_smul_kummerDual_apply {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M B₀ : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀] (g : G) (φ : KummerDual χ k M B₀) (m : M) :
    (MonoidAlgebra.single g (1 : R) • φ).toLinearMap m =
      ((χ g ^ k : Rˣ) : R) • φ.toLinearMap (MonoidAlgebra.single g⁻¹ (1 : R) • m) := by
  change φ.toLinearMap
      (groupRingAntipode R G (charTwistAlgEquiv χ k (MonoidAlgebra.single g 1)) • m) = _
  rw [charTwistAlgEquiv_single, one_mul, groupRingAntipode_single, single_eq_smul_single_one,
    smul_assoc, φ.toLinearMap.map_smul]

/-- Adjoint identity $((\iota_{R, G}(\mathrm{tw}_{\chi, k}(\eta))) \cdot \varphi)(m) =
\varphi(\eta \cdot m)$ on `KummerDual`. -/
theorem antipode_charTwist_smul_kummerDual_apply {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M B₀ : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀] (η : MonoidAlgebra R G) (φ : KummerDual χ k M B₀) (m : M) :
    (groupRingAntipode R G (charTwistAlgEquiv χ k η) • φ).toLinearMap m =
      φ.toLinearMap (η • m) := by
  change φ.toLinearMap
      (groupRingAntipode R G
        (charTwistAlgEquiv χ k (groupRingAntipode R G (charTwistAlgEquiv χ k η))) • m) = _
  rw [groupRingAntipode_charTwistAlgEquiv, groupRingAntipode_involutive,
    charTwistAlgEquiv_neg_apply]

/-- **Kummer Dual Annihilator Transport**: if $\eta \in \mathrm{Ann}_{R[G]}(M)$, then
$\iota_{R, G}(\mathrm{tw}_{\chi, k}(\eta))$ annihilates $\mathrm{Hom}_R(M, B_0(\chi^k))$. -/
theorem smul_eq_zero_kummerDual_of_annihilator {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) {M B₀ : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀]
    {η : MonoidAlgebra R G} (hη : η ∈ Module.annihilator (MonoidAlgebra R G) M)
    (φ : KummerDual χ k M B₀) :
    groupRingAntipode R G (charTwistAlgEquiv χ k η) • φ = 0 := by
  ext m
  rw [antipode_charTwist_smul_kummerDual_apply, Module.mem_annihilator.mp hη m, map_zero]
  rfl

/-- Canonical $R[G]$-linear double-Kummer evaluation map
$M(\chi^{m - 1}) \to \mathrm{Hom}_R(\mathrm{Hom}_R(M, B_0(\chi^{1 - m})), B_0)$. -/
def evalDoubleKummerDual {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (m : ℤ) (M B₀ : Type*) [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀] :
    TateTwist χ (m - 1) M →ₗ[MonoidAlgebra R G]
      KummerDual χ 0 (KummerDual χ (1 - m) M B₀) B₀ where
  toFun x := ⟨⟨⟨fun φ ↦ φ.toLinearMap x.ofTateTwist, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩⟩
  map_add' _ _ := KummerDual.ext (LinearMap.ext fun φ ↦ map_add φ.toLinearMap _ _)
  map_smul' ξ x := KummerDual.ext (LinearMap.ext fun φ ↦ by
    rw [RingHom.id_apply]
    have h0 : charTwistAlgEquiv χ 0 ξ = ξ := by
      change charTwistRingHom χ 0 ξ = ξ
      rw [charTwistRingHom_zero, RingHom.id_apply]
    change φ.toLinearMap (charTwistAlgEquiv χ (m - 1) ξ • x.ofTateTwist) =
      (groupRingAntipode R G (charTwistAlgEquiv χ 0 ξ) • φ).toLinearMap x.ofTateTwist
    rw [h0]
    change φ.toLinearMap (charTwistAlgEquiv χ (m - 1) ξ • x.ofTateTwist) =
      φ.toLinearMap (groupRingAntipode R G (charTwistAlgEquiv χ (1 - m) (groupRingAntipode R G ξ)) •
        x.ofTateTwist)
    rw [groupRingAntipode_charTwistAlgEquiv, groupRingAntipode_involutive,
      show -(1 - m) = m - 1 by ring])

/-- **Double Kummer Dual Annihilation**: if $\eta \in \mathrm{Ann}_{R[G]}(M)$, then
$\mathrm{tw}_{\chi, 1 - m}(\eta)$ annihilates
$\mathrm{Hom}_R(\mathrm{Hom}_R(M, B_0(\chi^{1 - m})), B_0)$. -/
theorem smul_eq_zero_doubleKummerDual_of_annihilator {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (m : ℤ) {M B₀ : Type*} [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup B₀] [Module R B₀]
    {η : MonoidAlgebra R G} (hη : η ∈ Module.annihilator (MonoidAlgebra R G) M)
    (Ψ : KummerDual χ 0 (KummerDual χ (1 - m) M B₀) B₀) :
    charTwistAlgEquiv χ (1 - m) η • Ψ = 0 := by
  have h1 : groupRingAntipode R G (charTwistAlgEquiv χ (1 - m) η) ∈
      Module.annihilator (MonoidAlgebra R G) (KummerDual χ (1 - m) M B₀) :=
    Module.mem_annihilator.mpr (smul_eq_zero_kummerDual_of_annihilator χ (1 - m) hη)
  have h2 := smul_eq_zero_kummerDual_of_annihilator χ 0 h1 Ψ
  have h0 : charTwistAlgEquiv χ 0 (groupRingAntipode R G (charTwistAlgEquiv χ (1 - m) η)) =
      groupRingAntipode R G (charTwistAlgEquiv χ (1 - m) η) := by
    change charTwistRingHom χ 0 _ = _
    rw [charTwistRingHom_zero, RingHom.id_apply]
  rwa [h0, groupRingAntipode_involutive] at h2

end CharacterTwistsAndKummerDuals

/-! ### 2. Minus-Part Idempotents and Parity Reversal under Tate Twists -/

section MinusIdempotentsAndParity

/-- Plus $R[G]$-submodule $M^+ = \{x \in M : [j] \cdot x = x\}$ for $j \in G$. -/
def plusSubmodule (R : Type*) [CommRing R] {G : Type*} [CommGroup G] (j : G)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    Submodule (MonoidAlgebra R G) M where
  carrier := { x : M | MonoidAlgebra.single j (1 : R) • x = x }
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy :=
    (smul_add (MonoidAlgebra.single j (1 : R)) x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' ξ {x} hx := by
    change MonoidAlgebra.single j (1 : R) • (ξ • x) = ξ • x
    rw [← mul_smul, mul_comm, mul_smul, hx]

/-- Membership criterion for `plusSubmodule`. -/
@[scoped simp]
theorem mem_plusSubmodule_iff {R G : Type*} [CommRing R] [CommGroup G] {j : G}
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M] {x : M} :
    x ∈ plusSubmodule R j M ↔ MonoidAlgebra.single j (1 : R) • x = x := Iff.rfl

/-- Minus $R[G]$-submodule $M^- = \{x \in M : [j] \cdot x = -x\}$ for $j \in G$. -/
def minusSubmodule (R : Type*) [CommRing R] {G : Type*} [CommGroup G] (j : G)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M] :
    Submodule (MonoidAlgebra R G) M where
  carrier := { x : M | MonoidAlgebra.single j (1 : R) • x = -x }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change MonoidAlgebra.single j (1 : R) • (x + y) = -(x + y)
    rw [smul_add, hx, hy, neg_add_rev, add_comm]
  smul_mem' ξ {x} hx := by
    change MonoidAlgebra.single j (1 : R) • (ξ • x) = -(ξ • x)
    rw [← mul_smul, mul_comm, mul_smul, hx, smul_neg]

/-- Membership criterion for `minusSubmodule`. -/
@[scoped simp]
theorem mem_minusSubmodule_iff {R G : Type*} [CommRing R] [CommGroup G] {j : G}
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M] {x : M} :
    x ∈ minusSubmodule R j M ↔ MonoidAlgebra.single j (1 : R) • x = -x := Iff.rfl

/-- Plus idempotent $e^+ = 2^{-1}(1 + [j]) \in R[G]$. -/
def plusIdempotent (R : Type*) [CommRing R] {G : Type*} [CommGroup G] (j : G) : MonoidAlgebra R G :=
  Ring.inverse (2 : R) • (1 + MonoidAlgebra.single j 1)

/-- Minus idempotent $e^- = 2^{-1}(1 - [j]) \in R[G]$. -/
def minusIdempotent (R : Type*) [CommRing R] {G : Type*} [CommGroup G] (j : G) :
    MonoidAlgebra R G := Ring.inverse (2 : R) • (1 - MonoidAlgebra.single j 1)

/-- Partition of unity $e^+ + e^- = 1$ when $2 \in R^\times$. -/
theorem plusIdempotent_add_minusIdempotent {R G : Type*} [CommRing R] [CommGroup G]
    (h2 : IsUnit (2 : R)) (j : G) : plusIdempotent R j + minusIdempotent R j = 1 := by
  have hadd : (1 + MonoidAlgebra.single j (1 : R)) + (1 - MonoidAlgebra.single j 1) =
      (2 : R) • (1 : MonoidAlgebra R G) := by
    rw [two_smul]
    abel
  rw [plusIdempotent, minusIdempotent, ← smul_add, hadd, smul_smul, Ring.inverse_mul_cancel _ h2,
    one_smul]

/-- Orthogonality and idempotence of $e^+$ and $e^-$ when $j^2 = 1$ and $2 \in R^\times$. -/
theorem idempotent_relations {R G : Type*} [CommRing R] [CommGroup G]
    (h2 : IsUnit (2 : R)) {j : G} (hj : j ^ 2 = 1) :
    plusIdempotent R j * plusIdempotent R j = plusIdempotent R j ∧
      minusIdempotent R j * minusIdempotent R j = minusIdempotent R j ∧
      plusIdempotent R j * minusIdempotent R j = 0 := by
  let sj : MonoidAlgebra R G := MonoidAlgebra.single j 1
  have hjsq : sj * sj = 1 := by
    dsimp only [sj]
    rw [MonoidAlgebra.single_mul_single, mul_one, ← sq, hj, MonoidAlgebra.one_def]
  have hp : (1 + sj) * (1 + sj) = (2 : R) • (1 + sj) := by
    rw [two_smul, show (1 + sj) * (1 + sj) = 1 + sj * sj + (sj + sj) by ring, hjsq]
    abel
  have hm : (1 - sj) * (1 - sj) = (2 : R) • (1 - sj) := by
    rw [two_smul, show (1 - sj) * (1 - sj) = 1 + sj * sj - (sj + sj) by ring, hjsq]
    abel
  have hpm : (1 + sj) * (1 - sj) = 0 := by
    rw [show (1 + sj) * (1 - sj) = 1 - sj * sj by ring, hjsq, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [plusIdempotent, smul_mul_smul_comm, hp, mul_smul,
      smul_smul (Ring.inverse (2 : R)) (2 : R), Ring.inverse_mul_cancel _ h2, one_smul]
  · rw [minusIdempotent, smul_mul_smul_comm, hm, mul_smul,
      smul_smul (Ring.inverse (2 : R)) (2 : R), Ring.inverse_mul_cancel _ h2, one_smul]
  · rw [plusIdempotent, minusIdempotent, smul_mul_smul_comm, hpm, smul_zero]

/-- Acting by `plusIdempotent` lands in `plusSubmodule` when $j^2 = 1$. -/
theorem plusIdempotent_smul_mem {R G : Type*} [CommRing R] [CommGroup G] {j : G} (hj : j ^ 2 = 1)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M] (x : M) :
    plusIdempotent R j • x ∈ plusSubmodule R j M := by
  rw [mem_plusSubmodule_iff, plusIdempotent, ← mul_smul, mul_smul_comm, mul_add, mul_one,
    MonoidAlgebra.single_mul_single, mul_one, ← sq, hj, ← MonoidAlgebra.one_def, add_comm]

/-- Acting by `minusIdempotent` lands in `minusSubmodule` when $j^2 = 1$. -/
theorem minusIdempotent_smul_mem {R G : Type*} [CommRing R] [CommGroup G] {j : G} (hj : j ^ 2 = 1)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M] (x : M) :
    minusIdempotent R j • x ∈ minusSubmodule R j M := by
  rw [mem_minusSubmodule_iff, minusIdempotent, ← mul_smul, mul_smul_comm, mul_sub, mul_one,
    MonoidAlgebra.single_mul_single, mul_one, ← sq, hj, ← MonoidAlgebra.one_def,
    show MonoidAlgebra.single j (1 : R) - 1 = -(1 - MonoidAlgebra.single j 1) by abel,
    smul_neg, neg_smul]

/-- Disjointness $M^+ \cap M^- = \{0\}$ when $2 \in R^\times$. -/
theorem disjoint_plusSubmodule_minusSubmodule {R G : Type*} [CommRing R] [CommGroup G]
    (h2 : IsUnit (2 : R)) (j : G) (M : Type*) [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] :
    Disjoint (plusSubmodule R j M) (minusSubmodule R j M) := by
  rw [Submodule.disjoint_def]
  intro x hx_plus hx_minus
  have h2x : (2 : R) • x = 0 := by
    rw [two_smul]
    calc x + x = x + MonoidAlgebra.single j (1 : R) • x := by rw [mem_plusSubmodule_iff.mp hx_plus]
      _ = x + -x := by rw [mem_minusSubmodule_iff.mp hx_minus]
      _ = 0 := add_neg_cancel x
  calc x = (Ring.inverse (2 : R) * 2) • x := by rw [Ring.inverse_mul_cancel _ h2, one_smul]
    _ = Ring.inverse (2 : R) • ((2 : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h2x, smul_zero]

/-- Direct-sum decomposition $M \simeq_{R[G]} M^+ \times M^-$ when $j^2 = 1$ and
$2 \in R^\times$. -/
def plusMinusEquiv {R G : Type*} [CommRing R] [CommGroup G]
    (h2 : IsUnit (2 : R)) {j : G} (hj : j ^ 2 = 1)
    (M : Type*) [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M] :
    M ≃ₗ[MonoidAlgebra R G] plusSubmodule R j M × minusSubmodule R j M where
  toFun x := ⟨⟨plusIdempotent R j • x, plusIdempotent_smul_mem hj x⟩,
    ⟨minusIdempotent R j • x, minusIdempotent_smul_mem hj x⟩⟩
  invFun p := p.1.1 + p.2.1
  left_inv x := by
    change plusIdempotent R j • x + minusIdempotent R j • x = x
    rw [← add_smul, plusIdempotent_add_minusIdempotent h2 j, one_smul]
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx_p : plusIdempotent R j • x = x := by
      rw [plusIdempotent, smul_assoc, add_smul, one_smul, mem_plusSubmodule_iff.mp hx,
        ← two_smul R x, smul_smul, Ring.inverse_mul_cancel _ h2, one_smul]
    have hy_p : plusIdempotent R j • y = 0 := by
      rw [plusIdempotent, smul_assoc, add_smul, one_smul, mem_minusSubmodule_iff.mp hy,
        add_neg_cancel, smul_zero]
    have hx_m : minusIdempotent R j • x = 0 := by
      rw [minusIdempotent, smul_assoc, sub_smul, one_smul, mem_plusSubmodule_iff.mp hx,
        sub_self, smul_zero]
    have hy_m : minusIdempotent R j • y = y := by
      rw [minusIdempotent, smul_assoc, sub_smul, one_smul, mem_minusSubmodule_iff.mp hy,
        sub_neg_eq_add, ← two_smul R y, smul_smul, Ring.inverse_mul_cancel _ h2, one_smul]
    ext
    · change plusIdempotent R j • (x + y) = x
      rw [smul_add, hx_p, hy_p, add_zero]
    · change minusIdempotent R j • (x + y) = y
      rw [smul_add, hx_m, hy_m, zero_add]
  map_add' x y := Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y))
  map_smul' ξ x := Prod.ext
    (Subtype.ext (by
      change plusIdempotent R j • (ξ • x) = ξ • (plusIdempotent R j • x)
      rw [← mul_smul, mul_comm, mul_smul]))
    (Subtype.ext (by
      change minusIdempotent R j • (ξ • x) = ξ • (minusIdempotent R j • x)
      rw [← mul_smul, mul_comm, mul_smul]))

/-- **Parity Action on `TateTwist`**: if $\chi(j) = -1$ and $x \in M^-$, then
$[j] \bullet_k x = (-1)^{k + 1} x$ in $M(\chi^k)$. -/
theorem single_j_smul_tateTwist_of_mem_minusSubmodule {R G : Type*} [CommRing R] [CommGroup G]
    {χ : G →* Rˣ} {j : G} (hχj : χ j = -1) (k : ℤ)
    {M : Type*} [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M] {x : M} (hx : x ∈ minusSubmodule R j M) :
    MonoidAlgebra.single j (1 : R) • (⟨x⟩ : TateTwist χ k M) =
      (((-1 : Rˣ) ^ (k + 1) : Rˣ) : R) • (⟨x⟩ : TateTwist χ k M) := by
  ext
  change charTwistAlgEquiv χ k (MonoidAlgebra.single j 1) • x =
    (((-1 : Rˣ) ^ (k + 1) : Rˣ) : R) • x
  rw [charTwistAlgEquiv_single, one_mul, hχj, single_eq_smul_single_one, smul_assoc,
    mem_minusSubmodule_iff.mp hx, zpow_add, zpow_one, Units.val_mul, Units.val_neg, Units.val_one]
  simp

/-- **Even-Weight Parity Reversal**: when $\chi(j) = -1$ and $m$ is even, $x \in M^-$ if and
only if $\langle x \rangle \in (M(\chi^{m - 1}))^+$. -/
theorem mem_plusSubmodule_tateTwist_iff_of_even {R G : Type*} [CommRing R] [CommGroup G]
    {χ : G →* Rˣ} {j : G} (hχj : χ j = -1) {m : ℕ} (heven : Even m)
    {M : Type*} [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M] (x : M) :
    (⟨x⟩ : TateTwist χ ((m : ℤ) - 1) M) ∈
        plusSubmodule R j (TateTwist χ ((m : ℤ) - 1) M) ↔
      x ∈ minusSubmodule R j M := by
  obtain ⟨r, rfl⟩ := heven
  have hpow : ((-1 : Rˣ) ^ (((r + r : ℕ) : ℤ) - 1) : Rˣ) = -1 := by
    rw [show (((r + r : ℕ) : ℤ) - 1) = 2 * (r : ℤ) + (-1) by omega, zpow_add, zpow_mul]
    simp
  rw [mem_plusSubmodule_iff, mem_minusSubmodule_iff, TateTwist.ext_iff]
  change charTwistAlgEquiv χ (((r + r : ℕ) : ℤ) - 1) (MonoidAlgebra.single j 1) • x = x ↔ _
  rw [charTwistAlgEquiv_single, one_mul, hχj, hpow, Units.val_neg, Units.val_one,
    single_eq_smul_single_one, smul_assoc, neg_one_smul, neg_eq_iff_eq_neg]

/-- **Odd-Weight Parity Preservation**: when $\chi(j) = -1$ and $m$ is odd, $x \in M^-$ if and
only if $\langle x \rangle \in (M(\chi^{m - 1}))^-$. -/
theorem mem_minusSubmodule_tateTwist_iff_of_odd {R G : Type*} [CommRing R] [CommGroup G]
    {χ : G →* Rˣ} {j : G} (hχj : χ j = -1) {m : ℕ} (hodd : Odd m)
    {M : Type*} [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M] (x : M) :
    (⟨x⟩ : TateTwist χ ((m : ℤ) - 1) M) ∈
        minusSubmodule R j (TateTwist χ ((m : ℤ) - 1) M) ↔
      x ∈ minusSubmodule R j M := by
  obtain ⟨r, rfl⟩ := hodd
  have hpow : ((-1 : Rˣ) ^ (((2 * r + 1 : ℕ) : ℤ) - 1) : Rˣ) = 1 := by
    rw [show (((2 * r + 1 : ℕ) : ℤ) - 1) = 2 * (r : ℤ) by omega, zpow_mul]
    simp
  rw [mem_minusSubmodule_iff, mem_minusSubmodule_iff, TateTwist.ext_iff]
  change charTwistAlgEquiv χ (((2 * r + 1 : ℕ) : ℤ) - 1) (MonoidAlgebra.single j 1) • x = -x ↔ _
  rw [charTwistAlgEquiv_single, one_mul, hχj, hpow, Units.val_one, single_eq_smul_single_one,
    smul_assoc, one_smul]

end MinusIdempotentsAndParity

/-! ### 3. Cyclotomic Tower Descent and Coates–Sinnott–Kurihara Annihilation -/

section TowerAnnihilation

/-- The $\mathbb{Z}_p[G]$-submodule $p^n H$ of a $\mathbb{Z}_p[G]$-module $H$. -/
abbrev padicPowSubmodule (p n : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (H : Type*) [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H] :
    Submodule (MonoidAlgebra ℤ_[p] G) H :=
  LinearMap.range
    (LinearMap.lsmul (MonoidAlgebra ℤ_[p] G) H ((p : ℤ_[p]) ^ n • (1 : MonoidAlgebra ℤ_[p] G)))

/-- Étale Stickelberger descent tower for $(p, f, m, \alpha, H)$, encoding layer reciprocity,
weight-$1$ Stickelberger annihilation on $A_n^-$, surjective Kummer / Poitou–Tate descent
$A_n^-(\chi_n^{m - 1}) \twoheadrightarrow H / p^n H$, and $p$-adic separation. -/
structure EtaleStickelbergerTower (p : ℕ) [Fact p.Prime] (f m : ℕ) [NeZero f]
    {G : Type*} [CommGroup G] [Finite G] (α : (ZMod f)ˣ →* G)
    (H : Type*) [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H] where
  /-- Layer Galois group $G_n$ at cyclotomic level $n$. -/
  layerGroup : ℕ → Type*
  /-- Commutative group structure on $G_n$. -/
  instCommGroupLayer : ∀ n, CommGroup (layerGroup n)
  /-- Finiteness of $G_n$. -/
  instFiniteLayer : ∀ n, Finite (layerGroup n)
  /-- Layer Artin reciprocity map $\alpha_n : (\mathbb{Z}/(f p^n)\mathbb{Z})^\times \to G_n$. -/
  layerArtin : ∀ n : ℕ, (ZMod (f * p ^ n))ˣ →* layerGroup n
  /-- Galois restriction map $\pi_n : G_n \to G$. -/
  restriction : ∀ n : ℕ, layerGroup n →* G
  /-- Modulo-$p^n$ cyclotomic character $\chi_n : G_n \to (\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
  cyclotomicChar : ∀ n : ℕ, layerGroup n →* (ZMod (p ^ n))ˣ
  /-- Compatibility of layer Artin maps with Galois restriction to $G$. -/
  restriction_layerArtin : ∀ (n : ℕ) (u : (ZMod (f * p ^ n))ˣ),
    restriction n (layerArtin n u) = α (ZMod.unitsMap (dvd_mul_right f (p ^ n)) u)
  /-- Cyclotomic reciprocity $\chi_n(\alpha_n(u)) \equiv u \pmod{p^n}$ for $n \ge 1$. -/
  val_cyclotomicChar_layerArtin : ∀ (n : ℕ), 1 ≤ n → ∀ u : (ZMod (f * p ^ n))ˣ,
    ((cyclotomicChar n (layerArtin n u) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
      ((u : ZMod (f * p ^ n)).val : ZMod (p ^ n))
  /-- Layer $p$-primary class-group module $A_n$ at level $n$. -/
  classModule : ℕ → Type*
  /-- Additive group structure on $A_n$. -/
  instAddCommGroupClass : ∀ n, AddCommGroup (classModule n)
  /-- Base $(\mathbb{Z}/p^n\mathbb{Z})$-module structure on $A_n$. -/
  instModuleBaseClass : ∀ n, Module (ZMod (p ^ n)) (classModule n)
  /-- Group-ring $(\mathbb{Z}/p^n\mathbb{Z})[G_n]$-module structure on $A_n$. -/
  instModuleGroupRingClass : ∀ n,
    Module (MonoidAlgebra (ZMod (p ^ n)) (layerGroup n)) (classModule n)
  /-- Scalar tower compatibility on $A_n$. -/
  instIsScalarTowerClass : ∀ n,
    IsScalarTower (ZMod (p ^ n)) (MonoidAlgebra (ZMod (p ^ n)) (layerGroup n)) (classModule n)
  /-- Classical weight-$1$ Stickelberger theorem on the minus submodule $A_n^-$ for $n \ge 1$. -/
  weightOne_stickelberger_kills_minus :
    ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p))
      (z : minusSubmodule (ZMod (p ^ n)) (layerArtin n (-1)) (classModule n)),
      mapCoeffRingHom (PadicInt.toZModPow n)
          (twistedStickelbergerPadic p (le_refl 1) (layerArtin n) hc_pos
            (coprime_mul_pow_mul_prime n hc)) • (z : classModule n) = 0
  /-- Kummer / Poitou–Tate coinvariant descent map $A_n^-(\chi_n^{m - 1}) \to H / p^n H$. -/
  descentMap : ∀ n : ℕ,
    TateTwist (cyclotomicChar n) ((m : ℤ) - 1)
      (minusSubmodule (ZMod (p ^ n)) (layerArtin n (-1)) (classModule n)) →+
      (H ⧸ padicPowSubmodule p n G H)
  /-- Surjectivity of Kummer / Poitou–Tate descent at each layer $n \ge 1$. -/
  descentMap_surjective : ∀ n : ℕ, 1 ≤ n → Function.Surjective (descentMap n)
  /-- Galois equivariance of `descentMap` along $\pi_n : G_n \to G$. -/
  descentMap_smul_single :
    ∀ (n : ℕ), 1 ≤ n → ∀ (g : layerGroup n) (r : ℤ_[p])
      (w : TateTwist (cyclotomicChar n) ((m : ℤ) - 1)
        (minusSubmodule (ZMod (p ^ n)) (layerArtin n (-1)) (classModule n))),
      descentMap n (MonoidAlgebra.single g (PadicInt.toZModPow n r) • w) =
        MonoidAlgebra.single (restriction n g) r • descentMap n w
  /-- $p$-adic separation $\bigcap_{n \ge 1} p^n H = \{0\}$. -/
  padic_separated : ∀ x : H, (∀ n : ℕ, 1 ≤ n → x ∈ padicPowSubmodule p n G H) → x = 0

attribute [scoped instance]
  EtaleStickelbergerTower.instCommGroupLayer EtaleStickelbergerTower.instFiniteLayer
  EtaleStickelbergerTower.instAddCommGroupClass EtaleStickelbergerTower.instModuleBaseClass
  EtaleStickelbergerTower.instModuleGroupRingClass EtaleStickelbergerTower.instIsScalarTowerClass

/-- **Coates–Sinnott–Kurihara Higher Stickelberger Annihilation**: for every odd prime $p \neq 2$,
weight $m \ge 2$, étale Stickelberger tower $\mathcal{T}$ for $(p, f, m, \alpha, H)$, and integer
$c \ge 1$ with $\gcd(c, f p) = 1$, $\Theta_{m - 1, p}(f, \alpha, c)$ annihilates $H$. -/
theorem etaleStickelbergerTower_twistedStickelbergerPadic_smul_eq_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {f m : ℕ} [NeZero f] (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] {α : (ZMod f)ˣ →* G}
    {H : Type*} [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H]
    (T : EtaleStickelbergerTower p f m α H)
    {c : ℕ} (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) (x : H) :
    twistedStickelbergerPadic p (by omega : 1 ≤ m) α hc_pos hc • x = 0 := by
  have hm1 : 1 ≤ m := by omega
  let Θ : MonoidAlgebra ℤ_[p] G := twistedStickelbergerPadic p hm1 α hc_pos hc
  let E : MonoidAlgebra ℤ_[p] G := if h : p.Coprime f then eulerFactor ℤ_[p] m α p h else 1
  have hE_unit : IsUnit E := by
    dsimp only [E]
    split_ifs with hpf
    · exact isUnit_eulerFactor_padicInt p hm α hpf
    · exact isUnit_one
  obtain ⟨uE, huE⟩ := hE_unit
  apply T.padic_separated (Θ • x)
  intro n hn
  have hcn := coprime_mul_pow_mul_prime n hc
  have hEΘ_mem : (E * Θ) • x ∈ padicPowSubmodule p n G H := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (E * Θ) • (Submodule.Quotient.mk x : H ⧸ padicPowSubmodule p n G H) = 0
    have hlevel := (twistedStickelbergerPadic_mul_prime_pow p hm1 hn α hc_pos hc).symm
    have hhom_eq : α.comp (ZMod.unitsMap (dvd_mul_right f (p ^ n))) =
        (T.restriction n).comp (T.layerArtin n) :=
      MonoidHom.ext fun u ↦ (T.restriction_layerArtin n u).symm
    obtain ⟨w, hw⟩ := T.descentMap_surjective n hn (Submodule.Quotient.mk x)
    rw [hlevel, hhom_eq, ← hw]
    have hdesc_sum :
        twistedStickelbergerPadic p hm1 ((T.restriction n).comp (T.layerArtin n)) hc_pos hcn •
            T.descentMap n w =
          T.descentMap n (mapCoeffRingHom (PadicInt.toZModPow n)
            (twistedStickelbergerPadic p hm1 (T.layerArtin n) hc_pos hcn) • w) := by
      rw [twistedStickelbergerPadic_def, twistedStickelbergerPadic_def, map_sum, Finset.sum_smul,
        Finset.sum_smul, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mapCoeffRingHom_single, MonoidHom.comp_apply, ← map_inv,
        T.descentMap_smul_single n hn (T.layerArtin n u)⁻¹ _ w]
    have htwist_eq :
        mapCoeffRingHom (PadicInt.toZModPow n)
            (twistedStickelbergerPadic p hm1 (T.layerArtin n) hc_pos hcn) =
          charTwistAlgEquiv (T.cyclotomicChar n) (-((m : ℤ) - 1))
            (mapCoeffRingHom (PadicInt.toZModPow n)
              (twistedStickelbergerPadic p (le_refl 1) (T.layerArtin n) hc_pos hcn)) := by
      rw [mapModPow_twistedStickelbergerPadic_eq_twist_weight_one hp2 hm1 hn (T.layerArtin n)
          hc_pos hc,
        twistedStickelbergerPadic_def, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mapCoeffRingHom_single, charTwistAlgEquiv_single]
      congr 1
      have hexp :
          (((T.cyclotomicChar n (T.layerArtin n u)⁻¹ ^ (-((m : ℤ) - 1)) : (ZMod (p ^ n))ˣ) :
              ZMod (p ^ n))) =
            ((u : ZMod (f * p ^ n)).val : ZMod (p ^ n)) ^ (m - 1) := by
        rw [map_inv, show (-((m : ℤ) - 1)) = -(((m - 1 : ℕ) : ℤ)) by omega, zpow_neg, inv_zpow,
          inv_inv, zpow_natCast, Units.val_pow_eq_pow_val, T.val_cyclotomicChar_layerArtin n hn u]
      rw [hexp, mul_comm]
    have hkill_w :
        charTwistAlgEquiv (T.cyclotomicChar n) (-((m : ℤ) - 1))
            (mapCoeffRingHom (PadicInt.toZModPow n)
              (twistedStickelbergerPadic p (le_refl 1) (T.layerArtin n) hc_pos hcn)) • w = 0 := by
      ext
      change (charTwistAlgEquiv (T.cyclotomicChar n) ((m : ℤ) - 1)
          (charTwistAlgEquiv (T.cyclotomicChar n) (-((m : ℤ) - 1)) _) • w.ofTateTwist).1 = 0
      rw [charTwistAlgEquiv_apply_neg]
      exact T.weightOne_stickelberger_kills_minus n hn c hc_pos hc w.ofTateTwist
    rw [hdesc_sum, htwist_eq, hkill_w, map_zero]
  have huE_mem : (↑uE⁻¹ : MonoidAlgebra ℤ_[p] G) • ((E * Θ) • x) ∈ padicPowSubmodule p n G H :=
    Submodule.smul_mem _ _ hEΘ_mem
  rwa [← mul_smul, ← mul_assoc, ← huE, Units.inv_mul, one_mul] at huE_mem

/-- **Ideal-Level Higher Stickelberger Annihilation**: the entire $p$-adic higher Stickelberger
ideal $\mathcal{S}_{m - 1, p}(f, \alpha)$ is contained in $\mathrm{Ann}_{\mathbb{Z}_p[G]}(H)$. -/
theorem higherStickelbergerIdealPadic_le_annihilator
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {f m : ℕ} [NeZero f] (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] {α : (ZMod f)ˣ →* G}
    {H : Type*} [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H]
    (T : EtaleStickelbergerTower p f m α H) :
    higherStickelbergerIdealPadic p (by omega : 1 ≤ m) f α ≤
      Module.annihilator (MonoidAlgebra ℤ_[p] G) H := by
  rw [higherStickelbergerIdealPadic_def, Ideal.span_le]
  rintro ξ ⟨c, hc_pos, hc, rfl⟩
  rw [SetLike.mem_coe, Module.mem_annihilator]
  exact etaleStickelbergerTower_twistedStickelbergerPadic_smul_eq_zero hp2 hm T hc_pos hc

/-- **Global Integral Stickelberger Annihilation**: every global generator
$\Theta_{m - 1}^{\mathbb{Z}}(f, \alpha, c) \in \mathbb{Z}[G]$ with $\gcd(c, p \cdot D_{m, f}) = 1$
annihilates $H$ via $\mathbb{Z}[G] \to \mathbb{Z}_p[G]$. -/
theorem etaleStickelbergerTower_twistedStickelbergerInt_smul_eq_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {f m : ℕ} [NeZero f] (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] {α : (ZMod f)ˣ →* G}
    {H : Type*} [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H]
    (T : EtaleStickelbergerTower p f m α H)
    {c : ℕ} (hc : c.Coprime (p * bernoulliConductorDenom m f)) (x : H) :
    mapCoeffRingHom (Int.castRingHom ℤ_[p]) (twistedStickelbergerInt m f α c) • x = 0 := by
  have hmem :=
    mapCoeff_twistedStickelbergerInt_mem_higherStickelbergerIdealPadic p (by omega : 1 ≤ m) α hc
  exact Module.mem_annihilator.mp (higherStickelbergerIdealPadic_le_annihilator hp2 hm T hmem) x

/-- **Global Ideal Stickelberger Annihilation**: when $p \mid D_{m, f}$, the entire global
Stickelberger ideal $\mathcal{S}_{m - 1}(f, \alpha) \le \mathbb{Z}[G]$ maps into
$\mathrm{Ann}_{\mathbb{Z}_p[G]}(H)$. -/
theorem higherStickelbergerIdealInt_le_comap_annihilator_of_dvd
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {f m : ℕ} [NeZero f] (hm : 2 ≤ m)
    {G : Type*} [CommGroup G] [Finite G] {α : (ZMod f)ˣ →* G}
    {H : Type*} [AddCommGroup H] [Module (MonoidAlgebra ℤ_[p] G) H]
    (T : EtaleStickelbergerTower p f m α H) (hpD : p ∣ bernoulliConductorDenom m f) :
    higherStickelbergerIdealInt m f α ≤
      (Module.annihilator (MonoidAlgebra ℤ_[p] G) H).comap
        (mapCoeffRingHom (Int.castRingHom ℤ_[p])) := by
  rw [higherStickelbergerIdealInt_def, Ideal.span_le]
  rintro ξ ⟨c, hcD, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, Module.mem_annihilator]
  exact etaleStickelbergerTower_twistedStickelbergerInt_smul_eq_zero hp2 hm T
    (Nat.coprime_mul_iff_right.mpr ⟨hcD.coprime_dvd_right hpD, hcD⟩)

end TowerAnnihilation

/-! ### 4. Bayer–Neukirch–Kurihara Fitting-Ideal Functoriality -/

section FittingFunctoriality

/-- **Fitting-Ideal Tate-Twist Transport**:
$\mathrm{Fitt}_{R[G], r}(M(\chi^k)) = \mathrm{tw}_{\chi, -k}(\mathrm{Fitt}_{R[G], r}(M))$. -/
theorem fittingIdeal_tateTwist {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    [Module.Finite (MonoidAlgebra R G) M] (r : ℕ) :
    TauCeti.fittingIdeal (MonoidAlgebra R G) (TateTwist χ k M) r =
      (TauCeti.fittingIdeal (MonoidAlgebra R G) M r).map (charTwistRingHom χ (-k)) := by
  have := charTwistRingHom_invPair_symm χ k
  have := charTwistRingHom_invPair χ k
  exact (toTateTwistSemilinearEquiv χ k M).fittingIdeal_eq_map r

/-- Zeroth Fitting-ideal annihilation for $M(\chi^k)$. -/
theorem fittingIdeal_zero_tateTwist_le_annihilator {R G : Type*} [CommRing R] [CommGroup G]
    (χ : G →* Rˣ) (k : ℤ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    [Module.Finite (MonoidAlgebra R G) M] :
    (TauCeti.fittingIdeal (MonoidAlgebra R G) M 0).map (charTwistRingHom χ (-k)) ≤
      Module.annihilator (MonoidAlgebra R G) (TateTwist χ k M) :=
  (fittingIdeal_tateTwist χ k M 0).symm.trans_le TauCeti.fittingIdeal_zero_le_annihilator

/-- **Coinvariant Base-Change Specialization of Fitting Ideals**: for an ideal $I \le \Lambda$ and
finitely generated $\Lambda$-module $M$, $\mathrm{Fitt}_{\Lambda / I, r}((\Lambda / I)
\otimes_\Lambda M) = \pi_I(\mathrm{Fitt}_{\Lambda, r}(M))$. -/
theorem fittingIdeal_coinvariants_baseChange {Λ : Type*} [CommRing Λ] (I : Ideal Λ)
    (M : Type*) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M] (r : ℕ) :
    TauCeti.fittingIdeal (Λ ⧸ I) ((Λ ⧸ I) ⊗[Λ] M) r =
      (TauCeti.fittingIdeal Λ M r).map (Ideal.Quotient.mk I) :=
  TauCeti.fittingIdeal_baseChange (S := Λ ⧸ I) (M := M) r

/-- Zeroth Fitting ideal of a cyclic principal-ideal quotient $\Lambda / (f)$ is $(f)$. -/
theorem fittingIdeal_zero_quotient_span_singleton {Λ : Type*} [CommRing Λ] (f : Λ) :
    TauCeti.fittingIdeal Λ (Λ ⧸ Ideal.span {f}) 0 = Ideal.span {f} := by
  have hrange : LinearMap.range (LinearMap.mulLeft Λ f) = Ideal.span {f} := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Ideal.mem_span_singleton,
      dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  have hdet : LinearMap.det (LinearMap.mulLeft Λ f) = f := by simp
  have hcok := LinearMap.fittingIdeal_coker_zero_eq_span_det (LinearMap.mulLeft Λ f)
  rwa [hrange, hdet] at hcok

/-- Coinvariant specialization of a cyclic presentation $\Lambda / (f)$ modulo $I$:
$\mathrm{Fitt}_{\Lambda / I, 0}((\Lambda / I) \otimes_\Lambda (\Lambda / f \Lambda)) =
(\bar{f})$. -/
theorem fittingIdeal_zero_principal_quotient_coinvariants {Λ : Type*} [CommRing Λ]
    (I : Ideal Λ) (f : Λ) :
    TauCeti.fittingIdeal (Λ ⧸ I) ((Λ ⧸ I) ⊗[Λ] (Λ ⧸ Ideal.span {f})) 0 =
      Ideal.span {Ideal.Quotient.mk I f} := by
  rw [fittingIdeal_coinvariants_baseChange I (Λ ⧸ Ideal.span {f}) 0,
    fittingIdeal_zero_quotient_span_singleton f, Ideal.map_span, Set.image_singleton]

end FittingFunctoriality

/-! ### 5. Concrete Ground Producers and Hypothesis-Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Rank-one module over $R$ with $A$-action induced by $\varphi : A \to R$ over base $S$. -/
@[ext]
structure CharacterLine (S : Type*) {A R : Type*} [CommSemiring A] [CommRing R] (φ : A →+* R) where
  /-- Underlying coordinate in $R$. -/
  val : R

/-- Canonical equivalence between `CharacterLine S φ` and `R`. -/
def characterLineEquiv (S : Type*) {A R : Type*} [CommSemiring A] [CommRing R]
    (φ : A →+* R) : CharacterLine S φ ≃ R :=
  ⟨CharacterLine.val, (⟨·⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `CharacterLine` inherits `Inhabited`. -/
scoped instance instInhabitedCharacterLine (S : Type*) {A R : Type*} [CommSemiring A] [CommRing R]
    (φ : A →+* R) : Inhabited (CharacterLine S φ) := ⟨⟨0⟩⟩

/-- `CharacterLine` inherits `Nontrivial` from $R$. -/
scoped instance instNontrivialCharacterLine (S : Type*) {A R : Type*} [CommSemiring A] [CommRing R]
    [Nontrivial R] (φ : A →+* R) : Nontrivial (CharacterLine S φ) :=
  (characterLineEquiv S φ).symm.injective.nontrivial

/-- Additive commutative group structure on `CharacterLine S φ`. -/
scoped instance instAddCommGroupCharacterLine (S : Type*) {A R : Type*} [CommSemiring A]
    [CommRing R] (φ : A →+* R) : AddCommGroup (CharacterLine S φ) :=
  (characterLineEquiv S φ).addCommGroup

/-- $A$-module structure on `CharacterLine S φ` via $a \cdot x = \varphi(a) x$. -/
scoped instance instModuleCharacterLine (S : Type*) {A R : Type*} [CommSemiring A] [CommRing R]
    (φ : A →+* R) : Module A (CharacterLine S φ) where
  smul a x := ⟨φ a * x.val⟩
  one_smul x := CharacterLine.ext ((congrArg (· * x.val) (map_one φ)).trans (one_mul x.val))
  mul_smul a b x :=
    CharacterLine.ext ((congrArg (· * x.val) (map_mul φ a b)).trans (mul_assoc _ _ _))
  smul_zero _ := CharacterLine.ext (mul_zero _)
  smul_add _ _ _ := CharacterLine.ext (mul_add _ _ _)
  add_smul a b x := CharacterLine.ext ((congrArg (· * x.val) (map_add φ a b)).trans (add_mul _ _ _))
  zero_smul x := CharacterLine.ext ((congrArg (· * x.val) (map_zero φ)).trans (zero_mul x.val))

/-- Base $S$-module structure on `CharacterLine S φ` via `algebraMap S A`. -/
scoped instance instModuleBaseCharacterLine (S : Type*) [CommSemiring S] {A R : Type*}
    [CommSemiring A] [Algebra S A] [CommRing R] (φ : A →+* R) : Module S (CharacterLine S φ) :=
  Module.compHom (CharacterLine S φ) (algebraMap S A)

/-- Scalar tower compatibility on `CharacterLine S φ`. -/
scoped instance instIsScalarTowerCharacterLine (S : Type*) [CommSemiring S] {A R : Type*}
    [CommSemiring A] [Algebra S A] [CommRing R] (φ : A →+* R) :
    IsScalarTower S A (CharacterLine S φ) :=
  IsScalarTower.of_compHom S A (CharacterLine S φ)

/-- Concrete `0`-axiom producer 1 for `TateTwist`: trivial-group twist on `ZMod 3`. -/
def trivialModThreeTateTwist : TateTwist (1 : Multiplicative (ZMod 1) →* (ZMod 3)ˣ) 1 (ZMod 3) :=
  ⟨1⟩

/-- Sign character $(\mathbb{Z}/4\mathbb{Z})^\times \to (\mathbb{Z}/3\mathbb{Z})^\times$. -/
def modFourSignModThree : (ZMod 4)ˣ →* (ZMod 3)ˣ :=
  ⟨⟨fun u ↦ if (u : ZMod 4) = 1 then 1 else -1, by decide⟩, by decide⟩

/-- Concrete `0`-axiom producer 2 for `TateTwist`: odd-character twist on `ZMod 3`. -/
def oddModFourTateTwist : TateTwist modFourSignModThree 1 (ZMod 3) := ⟨1⟩

/-- Concrete `0`-axiom producer 1 for `KummerDual`: identity functional on `ZMod 3`. -/
def idModThreeKummerDual :
    KummerDual (1 : Multiplicative (ZMod 1) →* (ZMod 3)ˣ) 0 (ZMod 3) (ZMod 3) := ⟨LinearMap.id⟩

/-- Concrete `0`-axiom producer 2 for `KummerDual`: sign-twisted functional on `ZMod 3`. -/
def oddModFourKummerDual : KummerDual modFourSignModThree 1 (ZMod 3) (ZMod 3) := ⟨LinearMap.id⟩

private lemma val_unitsMap_dvd {a b : ℕ} [NeZero a] (h : b ∣ a) (u : (ZMod a)ˣ) :
    ((ZMod.unitsMap h u : (ZMod b)ˣ) : ZMod b) = ((u : ZMod a).val : ZMod b) := by
  calc ((ZMod.unitsMap h u : (ZMod b)ˣ) : ZMod b)
      = ZMod.castHom h (ZMod b) (u : ZMod a) := by simp [ZMod.unitsMap_def]
    _ = ZMod.castHom h (ZMod b) ((u : ZMod a).val : ZMod a) := by rw [ZMod.natCast_zmod_val]
    _ = ((u : ZMod a).val : ZMod b) := map_natCast _ _

/-- Ground producer 1 for `EtaleStickelbergerTower`: regular cyclotomic tower ($f = 1$). -/
def regularCyclotomicTower (p : ℕ) [Fact p.Prime] (m : ℕ) :
    EtaleStickelbergerTower p 1 m (cyclotomicArtinConductor 1).artinMap PUnit where
  layerGroup n := (ZMod (1 * p ^ n))ˣ
  instCommGroupLayer _ := inferInstance
  instFiniteLayer n := by
    have : NeZero (1 * p ^ n) := ⟨(Nat.mul_pos Nat.one_pos (pow_pos ‹Fact p.Prime›.out.pos n)).ne'⟩
    infer_instance
  layerArtin _ := MonoidHom.id _
  restriction n := ZMod.unitsMap (dvd_mul_right 1 (p ^ n))
  cyclotomicChar n := ZMod.unitsMap (dvd_mul_left (p ^ n) 1)
  restriction_layerArtin _ _ := rfl
  val_cyclotomicChar_layerArtin n _ u := by
    have : NeZero (1 * p ^ n) := ⟨(Nat.mul_pos Nat.one_pos (pow_pos ‹Fact p.Prime›.out.pos n)).ne'⟩
    exact val_unitsMap_dvd (dvd_mul_left (p ^ n) 1) u
  classModule _ := PUnit
  instAddCommGroupClass _ := inferInstance
  instModuleBaseClass _ := inferInstance
  instModuleGroupRingClass _ := inferInstance
  instIsScalarTowerClass _ := inferInstance
  weightOne_stickelberger_kills_minus _ _ _ _ _ _ := Subsingleton.elim _ _
  descentMap _ := 0
  descentMap_surjective _ _ q := ⟨0, Subsingleton.elim _ q⟩
  descentMap_smul_single _ _ _ _ _ := Subsingleton.elim _ _
  padic_separated _ _ := Subsingleton.elim _ _

/-- Odd character $\chi_{-8} : (\mathbb{Z}/8\mathbb{Z})^\times \to (\mathbb{Z}/3\mathbb{Z})^\times$
for $\mathbb{Q}(\sqrt{-2})/\mathbb{Q}$ ($1, 3 \mapsto 1$, $5, 7 \mapsto -1$, so $3$ splits). -/
def modEightSplitChar : (ZMod 8)ˣ →* (ZMod 3)ˣ :=
  ⟨⟨fun u ↦ if (u : ZMod 8).val ≤ 3 then 1 else -1, by decide⟩, by decide⟩

/-- Ring homomorphism $\mathbb{Z}_3[(\mathbb{Z}/8\mathbb{Z})^\times] \to \mathbb{Z}/3\mathbb{Z}$
combining mod-$3$ reduction with $\chi_{-8}$. -/
def modEightPadicAug : MonoidAlgebra ℤ_[3] (ZMod 8)ˣ →+* ZMod 3 :=
  MonoidAlgebra.liftNCRingHom ((ZMod.castHom (dvd_refl 3) (ZMod 3)).comp (PadicInt.toZModPow 1))
    ((Units.coeHom (ZMod 3)).comp modEightSplitChar) (fun _ _ ↦ Commute.all _ _)

/-- Concrete `0`-axiom producer 1 for `CharacterLine`: zero vector in the $\chi_{-8}$ target. -/
def modEightSplitZero : CharacterLine ℤ_[3] modEightPadicAug := ⟨0⟩

/-- Concrete `0`-axiom producer 2 for `CharacterLine`: unit generator in the $\chi_{-8}$ target. -/
def modEightSplitOne : CharacterLine ℤ_[3] modEightPadicAug := ⟨1⟩

/-- Unconditional layer homomorphism $(\mathbb{Z}/3^n\mathbb{Z})[G_n] \to
\mathbb{Z}/\gcd(3, 3^n)\mathbb{Z}$ for all $n \ge 0$. -/
def modEightLayerAug (n : ℕ) :
    MonoidAlgebra (ZMod (3 ^ n)) (ZMod (8 * 3 ^ n))ˣ →+* ZMod (Nat.gcd 3 (3 ^ n)) :=
  MonoidAlgebra.liftNCRingHom
    (ZMod.castHom (Nat.gcd_dvd_right 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n))))
    ((ZMod.castHom (Nat.gcd_dvd_left 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n)))).toMonoidHom.comp
      ((Units.coeHom (ZMod 3)).comp
        (modEightSplitChar.comp (ZMod.unitsMap (dvd_mul_right 8 (3 ^ n))))))
    (fun _ _ ↦ Commute.all _ _)

private def modEightBasePadicAug (n : ℕ) :
    MonoidAlgebra ℤ_[3] (ZMod 8)ˣ →+* ZMod (Nat.gcd 3 (3 ^ n)) :=
  MonoidAlgebra.liftNCRingHom
    ((ZMod.castHom (Nat.gcd_dvd_right 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n)))).comp
      (PadicInt.toZModPow n))
    ((ZMod.castHom (Nat.gcd_dvd_left 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n)))).toMonoidHom.comp
      ((Units.coeHom (ZMod 3)).comp modEightSplitChar))
    (fun _ _ ↦ Commute.all _ _)

private lemma padicPowSubmodule_modEight_eq_bot {n : ℕ} (hn : 1 ≤ n) :
    padicPowSubmodule 3 n (ZMod 8)ˣ (CharacterLine ℤ_[3] modEightPadicAug) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_bot]
  ext
  change modEightPadicAug ((3 : ℤ_[3]) ^ n • 1) * y.val = 0
  have h0 : modEightPadicAug ((3 : ℤ_[3]) ^ n • 1) = 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp only [modEightPadicAug, MonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply,
      map_one, mul_one, map_pow]
    rw [map_ofNat, map_ofNat, show (3 : ZMod 3) = 0 by decide, zero_pow (by omega)]
  rw [h0, zero_mul]

/-- Concrete `0`-axiom ground producer 2 for `EtaleStickelbergerTower`: nontrivial $3$-primary
imaginary-quadratic split tower ($p = 3$, $f = 8$, $m = 3$, $\mathbb{Q}(\sqrt{-2})/\mathbb{Q}$). -/
def imaginaryQuadraticModEightTower :
    EtaleStickelbergerTower 3 8 3 (MonoidHom.id (ZMod 8)ˣ)
      (CharacterLine ℤ_[3] modEightPadicAug) where
  layerGroup n := (ZMod (8 * 3 ^ n))ˣ
  instCommGroupLayer _ := inferInstance
  instFiniteLayer n := by
    have : NeZero (8 * 3 ^ n) := ⟨(Nat.mul_pos (by decide) (pow_pos (by decide) n)).ne'⟩
    infer_instance
  layerArtin _ := MonoidHom.id _
  restriction n := ZMod.unitsMap (dvd_mul_right 8 (3 ^ n))
  cyclotomicChar n := ZMod.unitsMap (dvd_mul_left (3 ^ n) 8)
  restriction_layerArtin _ _ := rfl
  val_cyclotomicChar_layerArtin n _ u := by
    have : NeZero (8 * 3 ^ n) := ⟨(Nat.mul_pos (by decide) (pow_pos (by decide) n)).ne'⟩
    exact val_unitsMap_dvd (dvd_mul_left (3 ^ n) 8) u
  classModule n := CharacterLine (ZMod (3 ^ n)) (modEightLayerAug n)
  instAddCommGroupClass _ := inferInstance
  instModuleBaseClass _ := inferInstance
  instModuleGroupRingClass _ := inferInstance
  instIsScalarTowerClass _ := inferInstance
  weightOne_stickelberger_kills_minus n hn c hc_pos hc z := by
    have : NeZero (8 * 3 ^ n) := ⟨(Nat.mul_pos (by decide) (pow_pos (by decide) n)).ne'⟩
    ext
    change modEightLayerAug n
        (mapCoeffRingHom (PadicInt.toZModPow n)
          (twistedStickelbergerPadic 3 (le_refl 1) (MonoidHom.id (ZMod (8 * 3 ^ n))ˣ) hc_pos
            (coprime_mul_pow_mul_prime n hc))) * z.1.val = 0
    have hpush : ∀ ξ : MonoidAlgebra ℤ_[3] (ZMod (8 * 3 ^ n))ˣ,
        modEightLayerAug n (mapCoeffRingHom (PadicInt.toZModPow n) ξ) =
          modEightBasePadicAug n
            (MonoidAlgebra.mapDomainRingHom ℤ_[3] (ZMod.unitsMap (dvd_mul_right 8 (3 ^ n))) ξ) := by
      intro ξ
      induction ξ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single g r =>
        simp [modEightLayerAug, modEightBasePadicAug, mapCoeffRingHom_single,
          MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
          MonoidAlgebra.mapDomain_single]
    have hdom :
        MonoidAlgebra.mapDomainRingHom ℤ_[3] (ZMod.unitsMap (dvd_mul_right 8 (3 ^ n)))
            (twistedStickelbergerPadic 3 (le_refl 1) (MonoidHom.id (ZMod (8 * 3 ^ n))ˣ) hc_pos
              (coprime_mul_pow_mul_prime n hc)) =
          twistedStickelbergerPadic 3 (le_refl 1)
            ((MonoidHom.id (ZMod 8)ˣ).comp (ZMod.unitsMap (dvd_mul_right 8 (3 ^ n)))) hc_pos
            (coprime_mul_pow_mul_prime n hc) := by
      rw [twistedStickelbergerPadic_def, map_sum, twistedStickelbergerPadic_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_inv,
        MonoidHom.id_apply, MonoidHom.id_comp]
    have hfac := twistedStickelbergerPadic_mul_prime_pow 3 (le_refl 1) hn
      (MonoidHom.id (ZMod 8)ˣ) hc_pos hc
    rw [dite_eq_left_of_eq_true (eq_true (by decide : (3 : ℕ).Coprime 8))] at hfac
    have heul : modEightBasePadicAug n (eulerFactor ℤ_[3] 1 (.id _) 3 (by decide)) = 0 := by
      rw [eulerFactor_def, Nat.sub_self, pow_zero, one_smul, map_sub, map_one]
      simp only [modEightBasePadicAug, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
        RingHom.toMonoidHom_eq_coe, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
        Units.coeHom_apply, MonoidHom.id_apply, map_inv]
      have hu3 : modEightSplitChar (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 8)) = 1 := by
        change (if ((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 8) : ZMod 8).val ≤ 3) then 1
          else -1) = 1
        rw [ZMod.coe_unitOfCoprime]
        decide
      rw [hu3, Units.val_one, inv_one, map_one, sub_self]
    rw [hpush, hdom, hfac, map_mul, heul, zero_mul, zero_mul]
  descentMap n :=
    if hn : 1 ≤ n then
      let e := ZMod.ringEquivCongr (Nat.gcd_eq_left (dvd_pow_self 3 (by omega) : 3 ∣ 3 ^ n))
      { toFun := fun w ↦ Submodule.Quotient.mk ⟨e w.ofTateTwist.1.val⟩
        map_zero' := by
          change Submodule.Quotient.mk (⟨e 0⟩ : CharacterLine ℤ_[3] modEightPadicAug) = 0
          rw [map_zero]
          rfl
        map_add' := fun x y ↦ by
          change Submodule.Quotient.mk
              (⟨e (x.ofTateTwist.1.val + y.ofTateTwist.1.val)⟩ :
                CharacterLine ℤ_[3] modEightPadicAug) = _
          rw [map_add, ← Submodule.Quotient.mk_add]
          rfl }
    else 0
  descentMap_surjective n hn q := by
    have : NeZero (8 * 3 ^ n) := ⟨(Nat.mul_pos (by decide) (pow_pos (by decide) n)).ne'⟩
    obtain ⟨⟨v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let e := ZMod.ringEquivCongr (Nat.gcd_eq_left (dvd_pow_self 3 (by omega) : 3 ∣ 3 ^ n))
    have hmem : (⟨e.symm v⟩ : CharacterLine (ZMod (3 ^ n)) (modEightLayerAug n)) ∈
        minusSubmodule (ZMod (3 ^ n)) ((MonoidHom.id (ZMod (8 * 3 ^ n))ˣ) (-1)) _ := by
      rw [mem_minusSubmodule_iff]
      ext
      change modEightLayerAug n (MonoidAlgebra.single (-1) 1) * e.symm v = -(e.symm v)
      simp only [modEightLayerAug, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
        RingHom.toMonoidHom_eq_coe, MonoidHom.comp_apply, MonoidHom.coe_ofClass, Units.coeHom_apply]
      have hneg1 : ZMod.unitsMap (dvd_mul_right 8 (3 ^ n)) (-1) = -1 :=
        Units.ext (by simp [ZMod.unitsMap_def])
      rw [hneg1, show (modEightSplitChar (-1) : ZMod 3) = -1 by decide, map_neg, map_one,
        neg_one_mul]
    refine ⟨⟨⟨⟨e.symm v⟩, hmem⟩⟩, ?_⟩
    simp only [hn, ↓reduceDIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    exact CharacterLine.ext (e.apply_symm_apply v)
  descentMap_smul_single n hn g r w := by
    let e := ZMod.ringEquivCongr (Nat.gcd_eq_left (dvd_pow_self 3 (by omega) : 3 ∣ 3 ^ n))
    simp only [hn, ↓reduceDIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    ext
    change e (modEightLayerAug n
        (charTwistAlgEquiv (ZMod.unitsMap (dvd_mul_left (3 ^ n) 8)) ((3 : ℤ) - 1)
          (MonoidAlgebra.single g (PadicInt.toZModPow n r))) * w.ofTateTwist.1.val) =
      modEightPadicAug (MonoidAlgebra.single (ZMod.unitsMap (dvd_mul_right 8 (3 ^ n)) g) r) *
        e w.ofTateTwist.1.val
    rw [charTwistAlgEquiv_single, show ((3 : ℤ) - 1) = (2 : ℕ) by omega, zpow_natCast, map_mul]
    simp only [modEightLayerAug, modEightPadicAug, MonoidAlgebra.liftNCRingHom_single,
      RingHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
      Units.coeHom_apply, map_mul, Units.val_pow_eq_pow_val, map_pow]
    have he_left : ∀ x : ZMod 3,
        e (ZMod.castHom (Nat.gcd_dvd_left 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n))) x) = x :=
      fun x ↦ RingHom.congr_fun
        (RingHom.ext_zmod (e.toRingHom.comp (ZMod.castHom (Nat.gcd_dvd_left 3 (3 ^ n)) _))
          (RingHom.id (ZMod 3))) x
    have he_right : ∀ y : ZMod (3 ^ n),
        e (ZMod.castHom (Nat.gcd_dvd_right 3 (3 ^ n)) (ZMod (Nat.gcd 3 (3 ^ n))) y) =
          ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) y :=
      fun y ↦ RingHom.congr_fun
        (RingHom.ext_zmod (e.toRingHom.comp (ZMod.castHom (Nat.gcd_dvd_right 3 (3 ^ n)) _))
          (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3))) y
    rw [he_left, he_right, he_right]
    have hunit_sq :
        (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3)
          ((ZMod.unitsMap (dvd_mul_left (3 ^ n) 8) g : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) ^ 2 =
          1 := by
      let u3 : (ZMod 3)ˣ :=
        ZMod.unitsMap (dvd_pow_self 3 (by omega)) (ZMod.unitsMap (dvd_mul_left (3 ^ n) 8) g)
      have hu3 : ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3)
          ((ZMod.unitsMap (dvd_mul_left (3 ^ n) 8) g : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) =
          (u3 : ZMod 3) := by simp [u3, ZMod.unitsMap_def]
      rw [hu3]
      exact (by decide : ∀ v : (ZMod 3)ˣ, (v : ZMod 3) ^ 2 = 1) u3
    have hpadic_mod :
        ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3) (PadicInt.toZModPow n r) =
          ZMod.castHom (dvd_refl 3) (ZMod 3) (PadicInt.toZModPow 1 r) := by
      have h1 := congrArg (ZMod.castHom (dvd_refl 3) (ZMod 3)) (PadicInt.cast_toZModPow 1 n hn r)
      have hhom := RingHom.ext_zmod (ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3))
        ((ZMod.castHom (dvd_refl 3) (ZMod 3)).comp (ZMod.castHom (pow_dvd_pow 3 hn) (ZMod (3 ^ 1))))
      exact (RingHom.congr_fun hhom (PadicInt.toZModPow n r)).trans h1
    rw [hunit_sq, mul_one, hpadic_mod]
  padic_separated x hx := by
    have h1 := hx 1 (le_refl 1)
    rwa [padicPowSubmodule_modEight_eq_bot (le_refl 1), Submodule.mem_bot] at h1

/-- Instantiated Coates–Sinnott–Kurihara annihilation on the nontrivial ground module
`CharacterLine ℤ_[3] modEightPadicAug`. -/
theorem imaginaryQuadraticModEightTower_annihilation {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : c.Coprime (8 * 3)) :
    Nontrivial (CharacterLine ℤ_[3] modEightPadicAug) ∧
      ∀ x : CharacterLine ℤ_[3] modEightPadicAug,
        twistedStickelbergerPadic 3 (by decide : 1 ≤ 3) (MonoidHom.id (ZMod 8)ˣ) hc_pos hc • x =
          0 :=
  ⟨inferInstance, etaleStickelbergerTower_twistedStickelbergerPadic_smul_eq_zero
    (by decide) (by decide) imaginaryQuadraticModEightTower hc_pos hc⟩

/-- Trivial mod-$3$ augmentation $\mathbb{Z}_3[(\mathbb{Z}/1\mathbb{Z})^\times] \to
\mathbb{Z}/3\mathbb{Z}$. -/
def trivialModThreePadicAug : MonoidAlgebra ℤ_[3] (ZMod 1)ˣ →+* ZMod 3 :=
  MonoidAlgebra.liftNCRingHom ((ZMod.castHom (dvd_refl 3) (ZMod 3)).comp (PadicInt.toZModPow 1))
    1 (fun _ _ ↦ Commute.all _ _)

/-- **Sharpness Counterexample 1 (Wrong-Parity Plus Eigenspace)**: on the nontrivial plus module
$H^+ = \mathbb{Z}/3\mathbb{Z}$ with trivial Galois action at $p = 3, f = 1, m = 2, c = 2$,
$\Theta_{1, 3}(1, \mathrm{id}, 2)$ fails to annihilate $H^+$. -/
theorem twistedStickelbergerPadic_not_kill_wrong_parity_plus :
    (⟨1⟩ : CharacterLine ℤ_[3] trivialModThreePadicAug) ∈
        plusSubmodule ℤ_[3] (-1 : (ZMod 1)ˣ) (CharacterLine ℤ_[3] trivialModThreePadicAug) ∧
      twistedStickelbergerPadic 3 (by decide : 1 ≤ 2) (MonoidHom.id (ZMod 1)ˣ)
          (by decide : 1 ≤ 2) (by decide : Nat.Coprime 2 (1 * 3)) •
        (⟨1⟩ : CharacterLine ℤ_[3] trivialModThreePadicAug) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_plusSubmodule_iff]
    ext
    change trivialModThreePadicAug (MonoidAlgebra.single (-1) 1) * 1 = 1
    simp [trivialModThreePadicAug, MonoidAlgebra.liftNCRingHom_single]
  · intro hzero
    have hv := congrArg CharacterLine.val hzero
    change trivialModThreePadicAug
        (twistedStickelbergerPadic 3 (by decide : 1 ≤ 2) (MonoidHom.id (ZMod 1)ˣ)
          (by decide : 1 ≤ 2) (by decide : Nat.Coprime 2 (1 * 3))) * 1 = 0 at hv
    have hu1 : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by decide
    rw [mul_one, twistedStickelbergerPadic_def, hu1, Finset.sum_singleton] at hv
    simp only [trivialModThreePadicAug, MonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply,
      MonoidHom.one_apply, Units.val_one, mul_one] at hv
    set liftQuarter : ℤ_[3] :=
      Padic.lift (regHurwitzDiff 2 1 2 ((1 : (ZMod 1)ˣ) : ZMod 1) : ℚ_[3])
        (norm_regHurwitzDiff_le_one (by decide) (by decide) (by decide) _)
    change ZMod.castHom (dvd_refl 3) (ZMod 3) (PadicInt.toZModPow 1 liftQuarter) = 0 at hv
    have h4 : (4 : ℤ_[3]) * liftQuarter = 1 := by
      apply Subtype.ext
      change (4 : ℚ_[3]) * (regHurwitzDiff 2 1 2 ((1 : (ZMod 1)ˣ) : ZMod 1) : ℚ_[3]) = 1
      rw [Subsingleton.elim ((1 : (ZMod 1)ˣ) : ZMod 1) 0, regHurwitzDiff_two_one_two_not_int.1]
      norm_num
    have hmod := congrArg (fun z : ℤ_[3] ↦ ZMod.castHom (dvd_refl 3) (ZMod 3)
      (PadicInt.toZModPow 1 z)) h4
    rw [map_mul, map_ofNat, map_mul, map_ofNat, hv, mul_zero, map_one, map_one] at hmod
    exact zero_ne_one hmod

/-- Trivial mod-$2$ augmentation $(\mathbb{Z}/2\mathbb{Z})[(\mathbb{Z}/4\mathbb{Z})^\times] \to
\mathbb{Z}/2\mathbb{Z}$. -/
def modFourModTwoAug : MonoidAlgebra (ZMod 2) (ZMod 4)ˣ →+* ZMod 2 :=
  MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod 2)) 1 (fun _ _ ↦ Commute.all _ _)

/-- **Sharpness Counterexample 2 ($p = 2$ Eigenspace Non-Disjointness)**: over
$\mathbb{Z}/2\mathbb{Z}$ ($2 \notin R^\times$), $M^+ \cap M^- \neq \{0\}$. -/
theorem not_disjoint_plusSubmodule_minusSubmodule_modTwo :
    ¬ Disjoint (plusSubmodule (ZMod 2) (-1 : (ZMod 4)ˣ) (CharacterLine (ZMod 2) modFourModTwoAug))
        (minusSubmodule (ZMod 2) (-1 : (ZMod 4)ˣ) (CharacterLine (ZMod 2) modFourModTwoAug)) := by
  intro hdisj
  have hp : (⟨1⟩ : CharacterLine (ZMod 2) modFourModTwoAug) ∈
      plusSubmodule (ZMod 2) (-1 : (ZMod 4)ˣ) _ :=
    CharacterLine.ext (by
      change modFourModTwoAug (MonoidAlgebra.single (-1) 1) * 1 = 1
      simp [modFourModTwoAug, MonoidAlgebra.liftNCRingHom_single])
  have hm : (⟨1⟩ : CharacterLine (ZMod 2) modFourModTwoAug) ∈
      minusSubmodule (ZMod 2) (-1 : (ZMod 4)ˣ) _ :=
    CharacterLine.ext (by
      change modFourModTwoAug (MonoidAlgebra.single (-1) 1) * 1 = -(1 : ZMod 2)
      simp only [modFourModTwoAug, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
        MonoidHom.one_apply, mul_one]
      decide)
  exact one_ne_zero (congrArg CharacterLine.val (Submodule.disjoint_def.mp hdisj ⟨1⟩ hp hm))

/-- **Sharpness Counterexample 3 (Coinvariant Fitting Collapse vs. Non-Annihilation)**: on
$M = (\mathbb{Z}/3\mathbb{Z})[X] / (X^2)$ with augmentation ideal $I = (X)$, coinvariant
specialization collapses $\mathrm{Fitt}_0(M_I) = 0$, while $X$ annihilates the nontrivial
$X$-invariants $M[X]$ without annihilating $M$. -/
theorem coinvariant_fitting_collapse_when_torsion_nontrivial :
    TauCeti.fittingIdeal ((ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X} : Set (ZMod 3)[X]))
        (((ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) ⊗[(ZMod 3)[X]]
          ((ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (ZMod 3)[X]))) 0 = ⊥ ∧
      (Submodule.Quotient.mk Polynomial.X :
          (ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (ZMod 3)[X])) ≠ 0 ∧
      (Polynomial.X : (ZMod 3)[X]) •
          (Submodule.Quotient.mk Polynomial.X :
            (ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (ZMod 3)[X])) = 0 ∧
      (Polynomial.X : (ZMod 3)[X]) ∉
        Module.annihilator (ZMod 3)[X]
          ((ZMod 3)[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (ZMod 3)[X])) := by
  have hX_not_mem :
      (Polynomial.X : (ZMod 3)[X]) ∉ Ideal.span ({Polynomial.X ^ 2} : Set (ZMod 3)[X]) := by
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have h1 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) hq
    simp [sq, mul_assoc] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fittingIdeal_zero_principal_quotient_coinvariants
        (Ideal.span ({Polynomial.X} : Set (ZMod 3)[X])) (Polynomial.X ^ 2),
      Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X, by ring⟩
  · intro h0
    exact hX_not_mem ((Submodule.Quotient.mk_eq_zero _).mp h0)
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← sq, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self _
  · intro hann
    have hkill := Module.mem_annihilator.mp hann (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hkill
    exact hX_not_mem hkill

end ConcreteProducersAndSharpness

end Stickelberger
