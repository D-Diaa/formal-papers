module

public import PaperLib.AlgebraicGeometry.FlagVarieties.FrobeniusSplitting
public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import PaperLib.RingTheory.FrobeniusSplitting.FPurity

/-!
# Frobenius Pushforwards, $F$-Purity, Cyclic $F$-Purity, and Permanence

This module develops `Ring.FrobeniusPushforward R p hp` ($F_* R$), the normalized linear retraction
equivalence `Ring.frobeniusSplittingEquivLinearRetraction`, Lazard–Hochster–Roberts
finite-presentation splitting, binary product / localization / fraction-root permanence,
regular-ring Frobenius purity and Frobenius-closure corollaries, and `[Nontrivial]` positive and
negative witnesses in every prime characteristic `p`, building on and re-exporting
`TauCeti.FrobeniusSplitting`, `TauCeti.IsRingFrobeniusSplit`
(`PaperLib.AlgebraicGeometry.FlagVarieties.FrobeniusSplitting`), and `Ring.IsFPure` /
`Ring.IsCyclicallyFPure` (`PaperLib.RingTheory.FrobeniusSplitting.{Basic,FPurity}`).

## Main declarations

- Local constructions and splitting/purity theorems: `Ring.FrobeniusPushforward`,
  `Ring.frobeniusSplittingEquivLinearRetraction`,
  `Algebra.IsPure.isLinearlySplit_of_finitePresentation`,
  `Ring.isRingFrobeniusSplit_iff_isFPure_of_finitePresentation`,
  `TauCeti.isRingFrobeniusSplit_prod_iff`, `Ring.isFPure_prod_iff`,
  `Ring.isCyclicallyFPure_prod_iff`, `IsLocalization.surj_pow_prime`,
  `Ring.localizePInvLinearMap`, `IsRegularRing.isCyclicallyFPure`,
  `IsRegularRing.isFrobeniusClosed`, `IsRegularRing.pow_dvd_pow_iff`.
- Local witnesses: `Polynomial.isFPure_zmod`, `Polynomial.isCyclicallyFPure_zmod`,
  `TauCeti.not_isCyclicallyFPure_trivSqZeroExt_zmod`,
  `TauCeti.not_isFPure_trivSqZeroExt_zmod`.
- Re-exported from `PaperLib.RingTheory.FrobeniusSplitting.{Basic,FPurity}`: `Ring.IsFPure`,
  `Ring.IsCyclicallyFPure`, `TauCeti.FrobeniusSplitting.localization`,
  `Ring.IsFPure.of_isLocalization`, `Ring.IsCyclicallyFPure.of_isLocalization`,
  `IsRegularRing.isFPure`.
-/
@[expose] public section
open scoped TensorProduct nonZeroDivisors
universe u v w
/-! ### 1. Frobenius pushforward, $F$-purity, cyclic $F$-purity, and linear retractions -/
namespace Ring
/-- The *Frobenius pushforward* $F_* R$ of a commutative ring `R` with `(p : R) = 0` at a prime `p`,
equipped with the ring structure of `R` and the `R`-algebra action `r • x = r ^ p * x`. -/
@[ext]
structure FrobeniusPushforward (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) : Type u where
  /-- Underlying element of `R` inside $F_* R$. -/
  val : R
namespace FrobeniusPushforward
section Basic
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {hp : (p : R) = 0}
/-- Commutative ring structure on `Ring.FrobeniusPushforward R p hp` inherited from `R`. -/
instance instCommRing : CommRing (FrobeniusPushforward R p hp) where
  zero := ⟨0⟩; one := ⟨1⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩; mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul z x := ⟨z • x.val⟩; npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩; intCast z := ⟨z⟩
  add_assoc a b c := FrobeniusPushforward.ext (add_assoc a.val b.val c.val)
  zero_add a := FrobeniusPushforward.ext (zero_add a.val)
  add_zero a := FrobeniusPushforward.ext (add_zero a.val)
  add_comm a b := FrobeniusPushforward.ext (add_comm a.val b.val)
  neg_add_cancel a := FrobeniusPushforward.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := FrobeniusPushforward.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := FrobeniusPushforward.ext (zero_smul ℕ a.val)
  nsmul_succ n a := FrobeniusPushforward.ext (succ_nsmul a.val n)
  zsmul_zero' a := FrobeniusPushforward.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := FrobeniusPushforward.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := FrobeniusPushforward.ext (SubNegMonoid.zsmul_neg' n a.val)
  mul_assoc a b c := FrobeniusPushforward.ext (mul_assoc a.val b.val c.val)
  one_mul a := FrobeniusPushforward.ext (one_mul a.val)
  mul_one a := FrobeniusPushforward.ext (mul_one a.val)
  mul_comm a b := FrobeniusPushforward.ext (mul_comm a.val b.val)
  left_distrib a b c := FrobeniusPushforward.ext (mul_add a.val b.val c.val)
  right_distrib a b c := FrobeniusPushforward.ext (add_mul a.val b.val c.val)
  zero_mul a := FrobeniusPushforward.ext (zero_mul a.val)
  mul_zero a := FrobeniusPushforward.ext (mul_zero a.val)
  npow_zero a := FrobeniusPushforward.ext (pow_zero a.val)
  npow_succ n a := FrobeniusPushforward.ext (pow_succ a.val n)
  natCast_zero := FrobeniusPushforward.ext Nat.cast_zero
  natCast_succ n := FrobeniusPushforward.ext (Nat.cast_succ n)
  intCast_ofNat n := FrobeniusPushforward.ext (Int.cast_natCast n)
  intCast_negSucc n := FrobeniusPushforward.ext (Int.cast_negSucc n)
section SimpAPI
variable (r : R) (x y : FrobeniusPushforward R p hp)
/-- Underlying element of `0` in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_zero : (0 : FrobeniusPushforward R p hp).val = 0 := rfl

/-- Underlying element of `1` in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_one : (1 : FrobeniusPushforward R p hp).val = 1 := rfl

/-- Underlying element of a sum in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_add : (x + y).val = x.val + y.val := rfl

/-- Underlying element of a negation in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_neg : (-x).val = -x.val := rfl

/-- Underlying element of a difference in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_sub : (x - y).val = x.val - y.val := rfl

/-- Underlying element of a product in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_mul : (x * y).val = x.val * y.val := rfl

/-- Underlying element of a natural power in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_pow (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

/-- Underlying element of a natural-number cast in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_natCast (n : ℕ) : (n : FrobeniusPushforward R p hp).val = n := rfl

/-- Underlying element of an integer cast in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_intCast (z : ℤ) : (z : FrobeniusPushforward R p hp).val = z := rfl
end SimpAPI
variable (R p hp) in
/-- Underlying ring isomorphism `R ≃+* FrobeniusPushforward R p hp` identifying `r` with `⟨r⟩`. -/
def ringEquiv : R ≃+* FrobeniusPushforward R p hp where
  toFun r := ⟨r⟩; invFun x := x.val
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Definitional formula for `Ring.FrobeniusPushforward.ringEquiv`. -/
theorem ringEquiv_def (r : R) : ringEquiv R p hp r = ⟨r⟩ := rfl

/-- Underlying value of `ringEquiv R p hp r`. -/
@[simp, grind =] theorem val_ringEquiv (r : R) : (ringEquiv R p hp r).val = r := rfl

variable (x : FrobeniusPushforward R p hp) in
/-- Inverse evaluation formula for `Ring.FrobeniusPushforward.ringEquiv`. -/
@[simp, grind =] theorem ringEquiv_symm_apply : (ringEquiv R p hp).symm x = x.val := rfl

variable (x : FrobeniusPushforward R p hp) in
/-- Applying `Ring.FrobeniusPushforward.ringEquiv` to `x.val` recovers `x`. -/
@[simp, grind =] theorem ringEquiv_val : ringEquiv R p hp x.val = x := rfl

/-- The `R`-algebra structure on $F_* R$ in which `r : R` acts by multiplication by `r ^ p`. -/
instance instAlgebra : Algebra R (FrobeniusPushforward R p hp) where
  smul r x := ⟨r ^ p * x.val⟩
  algebraMap := (ringEquiv R p hp).toRingHom.comp (TauCeti.powRingHom R p hp)
  commutes' _ x := FrobeniusPushforward.ext (mul_comm _ x.val)
  smul_def' r x := FrobeniusPushforward.ext (by
    change r ^ p * x.val = TauCeti.powRingHom R p hp r * x.val; rw [TauCeti.powRingHom_apply])

variable (r : R) (x : FrobeniusPushforward R p hp) in
/-- Underlying element of scalar multiplication `r • x` in `Ring.FrobeniusPushforward`. -/
@[simp, grind =] theorem val_smul : (r • x).val = r ^ p * x.val := rfl

/-- Evaluation formula for `algebraMap R (FrobeniusPushforward R p hp)`. -/
@[simp, grind =] theorem algebraMap_apply (r : R) :
    algebraMap R (FrobeniusPushforward R p hp) r = ringEquiv R p hp (r ^ p) := by
  change ringEquiv R p hp (TauCeti.powRingHom R p hp r) = _; rw [TauCeti.powRingHom_apply]

/-- Underlying value of `algebraMap R (FrobeniusPushforward R p hp) r`. -/
theorem val_algebraMap (r : R) :
    (algebraMap R (FrobeniusPushforward R p hp) r).val = r ^ p := by rw [algebraMap_apply]; rfl

/-- Factorization of `algebraMap R (FrobeniusPushforward R p hp)` through `TauCeti.powRingHom`. -/
theorem algebraMap_eq : algebraMap R (FrobeniusPushforward R p hp) =
    (ringEquiv R p hp).toRingHom.comp (TauCeti.powRingHom R p hp) := rfl

/-- `FrobeniusPushforward R p hp` is subsingleton whenever `R` is subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (FrobeniusPushforward R p hp) :=
  (ringEquiv R p hp).symm.injective.subsingleton

/-- `FrobeniusPushforward R p hp` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (FrobeniusPushforward R p hp) :=
  (ringEquiv R p hp).injective.nontrivial

/-- `FrobeniusPushforward R p hp` has characteristic `p` whenever `R` has characteristic `p`. -/
instance instCharP [CharP R p] : CharP (FrobeniusPushforward R p hp) p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff R p x]
    exact ⟨fun h ↦ congrArg val h, fun h ↦ FrobeniusPushforward.ext h⟩

/-- Module finiteness of $F_* R$ over `R` is equivalent to finiteness of `TauCeti.powRingHom`. -/
theorem finite_iff : Module.Finite R (FrobeniusPushforward R p hp) ↔ (TauCeti.powRingHom R p
    hp).Finite := by
  let alg : Algebra R R := (TauCeti.powRingHom R p hp).toAlgebra
  let e : @AlgEquiv R R (FrobeniusPushforward R p hp) _ _ _ alg _ :=
    { ringEquiv R p hp with
      commutes' := fun c ↦ by
        ext; change TauCeti.powRingHom R p hp c = _; rw [TauCeti.powRingHom_apply, val_algebraMap] }
  exact ⟨fun _ ↦ @Module.Finite.equiv R (FrobeniusPushforward R p hp) R _ _ _ _ alg.toModule _
    e.symm.toLinearEquiv, fun h ↦ @Module.Finite.equiv R R (FrobeniusPushforward R p hp) _ _
    alg.toModule _ _ h e.toLinearEquiv⟩

/-- Over a Noetherian ring `R`, finiteness of `powRingHom` gives finite presentation of $F_* R$. -/
theorem finitePresentation_of_noetherian [IsNoetherianRing R] (hfin : (TauCeti.powRingHom R p
    hp).Finite) : Module.FinitePresentation R (FrobeniusPushforward R p hp) :=
  have : Module.Finite R (FrobeniusPushforward R p hp) := finite_iff.mpr hfin
  Module.finitePresentation_of_finite R (FrobeniusPushforward R p hp)

/-- Over a Noetherian `CharP R p` ring, finiteness of `frobenius R p` finitely presents $F_* R$. -/
theorem finitePresentation_of_charP_of_finite [CharP R p] [IsNoetherianRing R] (hfin : (frobenius R
    p).Finite) : Module.FinitePresentation R (FrobeniusPushforward R p (CharP.cast_eq_zero R p)) :=
  finitePresentation_of_noetherian (by rwa [TauCeti.powRingHom_eq_frobenius])

/-- `φ : FrobeniusPushforward R p hp →ₗ[R] R` satisfies `φ 1 = 1` iff it retracts `algebraMap`. -/
theorem apply_one_eq_one_iff_comp_algebraLinearMap (φ : FrobeniusPushforward R p hp →ₗ[R] R) : φ 1
    = 1 ↔ φ.comp (Algebra.linearMap R (FrobeniusPushforward R p hp)) = LinearMap.id :=
  ⟨fun h1 ↦ LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, h1],
    fun hcomp ↦ by simpa using DFunLike.congr_fun hcomp 1⟩
end Basic
end FrobeniusPushforward
private noncomputable def frobeniusTensorMap {A B : Type*} [CommRing A] [CommRing B] {p : ℕ}
    [Fact p.Prime] (hpA : (p : A) = 0) (hpB : (p : B) = 0) {M N : Type*} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module B N] (f₀ : A → B) (f : A →+ B)
    (hf : ∀ a y : A, f (a ^ p * y) = f₀ a ^ p * f y) (g : M →+ N)
    (hg : ∀ (a : A) (m : M), g (a • m) = f₀ a • g m) :
    FrobeniusPushforward A p hpA ⊗[A] M →+ FrobeniusPushforward B p hpB ⊗[B] N :=
  TensorProduct.liftAddHom
    { toFun := fun y ↦
        { toFun := fun m ↦ (⟨f y.val⟩ : FrobeniusPushforward B p hpB) ⊗ₜ[B] g m,
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero],
          map_add' := fun x z ↦ by rw [map_add, TensorProduct.tmul_add] },
      map_zero' := by
        ext m; change (⟨f 0⟩ : FrobeniusPushforward B p hpB) ⊗ₜ[B] g m = 0
        rw [map_zero]; exact TensorProduct.zero_tmul _ (g m),
      map_add' := fun y₁ y₂ ↦ by
        ext m; exact (show (⟨f (y₁.val + y₂.val)⟩ : FrobeniusPushforward B p hpB) =
          ⟨f y₁.val⟩ + ⟨f y₂.val⟩ by ext; exact map_add f y₁.val y₂.val) ▸
          TensorProduct.add_tmul _ _ (g m) }
    fun a y m ↦ by
      change (⟨f (a ^ p * y.val)⟩ : FrobeniusPushforward B p hpB) ⊗ₜ[B] g m =
        (⟨f y.val⟩ : FrobeniusPushforward B p hpB) ⊗ₜ[B] g (a • m)
      rw [show (⟨f (a ^ p * y.val)⟩ : FrobeniusPushforward B p hpB) = f₀ a • ⟨f y.val⟩ by
        ext; exact hf a y.val, TensorProduct.smul_tmul, hg]
section Defs
section ExplicitRP
variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
/-- Equivalence between Frobenius splittings and normalized `R`-linear retractions `φ 1 = 1`. -/
def frobeniusSplittingEquivLinearRetraction (hp : (p : R) = 0) :
    TauCeti.FrobeniusSplitting R p ≃ {φ : FrobeniusPushforward R p hp →ₗ[R] R // φ 1 = 1} where
  toFun σ := ⟨{ toFun := fun x ↦ σ x.val, map_add' := fun x y ↦ map_add σ x.val y.val,
                map_smul' := fun r x ↦ σ.map_pow_mul r x.val }, map_one σ⟩
  invFun φ :=
    { char_eq_zero := hp
      toAddMonoidHom :=
        { toFun := fun r ↦ φ.1 (FrobeniusPushforward.ringEquiv R p hp r),
          map_zero' := map_zero φ.1, map_add' := fun _ _ ↦ map_add φ.1 _ _ },
      map_pow_mul' := fun a b ↦ φ.1.map_smul a (FrobeniusPushforward.ringEquiv R p hp b),
      map_one' := φ.2 }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
end ExplicitRP
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
/-- Given `(p : R) = 0`, `R` is $F$-pure at `p` iff `FrobeniusPushforward R p hp` is pure over `R`.
-/
theorem isFPure_iff_isPure (hp : (p : R) = 0) :
    IsFPure R p ↔ Algebra.IsPure R (FrobeniusPushforward R p hp) := by
  refine ⟨fun h ↦ ?_, fun hpure ↦ ?_⟩
  · have _ : Algebra.IsPure (PaperLib.FrobeniusBase R p hp) R := h.isPure_frobeniusBase_of_eq R p hp
    exact Algebra.IsPure.of_ringEquiv (PaperLib.toFrobeniusBase R p hp).symm
      (FrobeniusPushforward.ringEquiv R p hp) fun a ↦ by
        rw [FrobeniusPushforward.algebraMap_apply, PaperLib.algebraMap_frobeniusBase_self]
  · exact ⟨hp, @Algebra.IsPure.of_ringEquiv R (FrobeniusPushforward R p hp)
      (PaperLib.FrobeniusBase R p hp) R _ _ _ _ _ _
      (PaperLib.toFrobeniusBase R p hp) (FrobeniusPushforward.ringEquiv R p hp).symm
      (fun r ↦ by
        rw [PaperLib.algebraMap_frobeniusBase_self, FrobeniusPushforward.algebraMap_apply,
          RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]) hpure⟩

/-- Given `(p : R) = 0`, `R` is $F$-pure at `p` iff `m ↦ 1 ⊗ₜ m` into $F_* R \otimes_R M$ is
injective for every `R`-module `M`. -/
theorem isFPure_iff_tmul_one_injective (hp : (p : R) = 0) : IsFPure R p ↔ ∀ (M : Type u)
    [AddCommGroup M] [Module R M],
    Function.Injective (fun m : M ↦ (1 : FrobeniusPushforward R p hp) ⊗ₜ[R] m) := by
  rw [isFPure_iff_isPure hp, Algebra.isPure_iff]

variable (R p) in
/-- Under `[CharP R p]`, `R` is $F$-pure at `p` iff `FrobeniusPushforward R p _` is pure over `R`.
-/
theorem isFPure_iff_of_charP [CharP R p] :
    IsFPure R p ↔ Algebra.IsPure R (FrobeniusPushforward R p (CharP.cast_eq_zero R p)) :=
  isFPure_iff_isPure (CharP.cast_eq_zero R p)

/-- Universe-polymorphic base-change injectivity `M → F_* R ⊗[R] M` for an $F$-pure ring `R`. -/
theorem IsFPure.tmul_one_injective (h : IsFPure R p) (hp : (p : R) = 0) (M : Type w)
    [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ (1 : FrobeniusPushforward R p hp) ⊗ₜ[R] m) :=
  have : Algebra.IsPure R (FrobeniusPushforward R p hp) := (isFPure_iff_isPure hp).mp h
  Algebra.IsPure.tmul_one_injective R (FrobeniusPushforward R p hp) M

/-- Given `(p : R) = 0`, `R` is cyclically $F$-pure at `p` iff `TauCeti.powRingHom R p hp` is
cyclically pure. -/
theorem isCyclicallyFPure_iff_isCyclicallyPure (hp : (p : R) = 0) :
    IsCyclicallyFPure R p ↔ (TauCeti.powRingHom R p hp).IsCyclicallyPure :=
  ⟨fun h ↦ h.isCyclicallyPure_powRingHom_of_eq R p hp, fun h ↦ ⟨hp, h⟩⟩

/-- Ideal-contraction characterization of cyclic $F$-purity under `(p : R) = 0`. -/
theorem isCyclicallyFPure_iff_comap_map (hp : (p : R) = 0) : IsCyclicallyFPure R p ↔ ∀ I : Ideal R,
    (I.map (TauCeti.powRingHom R p hp)).comap (TauCeti.powRingHom R p hp) = I := by
  rw [isCyclicallyFPure_iff_isCyclicallyPure hp, RingHom.isCyclicallyPure_iff]

variable (R p) in
/-- Under `[CharP R p]`, `R` is cyclically $F$-pure at `p` iff `frobenius R p` is cyclically pure.
-/
theorem isCyclicallyFPure_iff_of_charP [CharP R p] :
    IsCyclicallyFPure R p ↔ (frobenius R p).IsCyclicallyPure := by
  rw [isCyclicallyFPure_iff_isCyclicallyPure (CharP.cast_eq_zero R p),
    TauCeti.powRingHom_eq_frobenius]

/-- Evaluation formula for `Ring.frobeniusSplittingEquivLinearRetraction`. -/
@[simp, grind =] theorem frobeniusSplittingEquivLinearRetraction_apply (hp : (p : R) = 0)
    (σ : TauCeti.FrobeniusSplitting R p) (x : FrobeniusPushforward R p hp) :
    (frobeniusSplittingEquivLinearRetraction R p hp σ).1 x = σ x.val := rfl

/-- Inverse evaluation formula for `Ring.frobeniusSplittingEquivLinearRetraction`. -/
@[simp, grind =] theorem frobeniusSplittingEquivLinearRetraction_symm_apply (hp : (p : R) = 0)
    (φ : {φ : FrobeniusPushforward R p hp →ₗ[R] R // φ 1 = 1}) (r : R) :
    (frobeniusSplittingEquivLinearRetraction R p hp).symm φ r =
      φ.1 (FrobeniusPushforward.ringEquiv R p hp r) := rfl

/-- Given `(p : R) = 0`, `R` is Frobenius split at `p` iff $F_* R$ is `R`-linearly split. -/
theorem isRingFrobeniusSplit_iff_isLinearlySplit (hp : (p : R) = 0) :
    TauCeti.IsRingFrobeniusSplit R p ↔ Algebra.IsLinearlySplit R (FrobeniusPushforward R p hp) := by
  rw [TauCeti.isRingFrobeniusSplit_iff, Algebra.isLinearlySplit_iff_exists_apply_one_eq_one,
    ← nonempty_subtype]
  exact (frobeniusSplittingEquivLinearRetraction R p hp).nonempty_congr

variable (R p) in
/-- `R` is Frobenius split at `p` iff `(p : R) = 0` and $F_* R$ is `R`-linearly split. -/
theorem isRingFrobeniusSplit_iff_exists_isLinearlySplit : TauCeti.IsRingFrobeniusSplit R p ↔
      ∃ hp : (p : R) = 0, Algebra.IsLinearlySplit R (FrobeniusPushforward R p hp) := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hsplit⟩ ↦ (isRingFrobeniusSplit_iff_isLinearlySplit hp).mpr hsplit⟩
  obtain ⟨σ⟩ := (TauCeti.isRingFrobeniusSplit_iff R p).mp h
  exact ⟨σ.char_eq_zero, (isRingFrobeniusSplit_iff_isLinearlySplit σ.char_eq_zero).mp h⟩
end Defs
end Ring
namespace TauCeti
/-- Every subsingleton commutative ring is Frobenius split at every prime `p`. -/
theorem IsRingFrobeniusSplit.of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] (p : ℕ)
    [Fact p.Prime] : IsRingFrobeniusSplit R p :=
  (isRingFrobeniusSplit_iff R p).mpr ⟨FrobeniusSplitting.ofSubsingleton R p⟩

/-! ### 2. Frobenius purity hierarchy, finite-presentation splitting, and permanence -/

/-- Every Frobenius-split ring at `p` is $F$-pure at `p`. -/
theorem IsRingFrobeniusSplit.isFPure {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
    (h : IsRingFrobeniusSplit R p) : Ring.IsFPure R p :=
  @Ring.IsFrobeniusSplit.isFPure R _ p _ ⟨(isRingFrobeniusSplit_iff R p).mp h⟩

/-- Every `p`-perfect commutative ring of characteristic `p` is Frobenius split at `p`. -/
theorem IsRingFrobeniusSplit.of_perfectRing (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP
    R p] [PerfectRing R p] : IsRingFrobeniusSplit R p :=
  (isRingFrobeniusSplit_iff R p).mpr ⟨FrobeniusSplitting.ofPerfect⟩
end TauCeti
namespace Ring
section Hierarchy
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
variable (p) in
/-- Under `[CharP R p]`, `R` is cyclically $F$-pure at `p` iff every ideal is Frobenius closed. -/
theorem isCyclicallyFPure_iff_forall_isFrobeniusClosed [CharP R p] :
    IsCyclicallyFPure R p ↔ ∀ I : Ideal R, I.IsFrobeniusClosed p := by
  rw [isCyclicallyFPure_iff_of_charP, Ideal.forall_isFrobeniusClosed_iff p,
    RingHom.isCyclicallyPure_iff]
  exact forall_congr' fun I ↦ by
    rw [Ideal.frobeniusContraction_def, Ideal.frobeniusBracketPow_def, iterateFrobenius_one]

/-- Under `[Nontrivial R]` and `(p : R) = 0`, cyclic $F$-purity iff ideals are Frobenius closed. -/
theorem isCyclicallyFPure_iff_forall_isFrobeniusClosed_of_nontrivial [Nontrivial R]
    (hp : (p : R) = 0) :
    have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
    IsCyclicallyFPure R p ↔ ∀ I : Ideal R, I.IsFrobeniusClosed p := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  exact isCyclicallyFPure_iff_forall_isFrobeniusClosed p

/-- Flatness of `frobenius R p` over `[CharP R p]` implies `Ring.IsFPure R p`. -/
theorem IsFPure.of_flat_frobenius [CharP R p] (hflat : (frobenius R p).Flat) : IsFPure R p := by
  have hp : (p : R) = 0 := CharP.cast_eq_zero R p
  have : ExpChar R p := .prime Fact.out
  have hff : (frobenius R p).FaithfullyFlat := by
    rwa [← iterateFrobenius_one (R := R) p, RingHom.faithfullyFlat_iterateFrobenius_iff_flat,
      iterateFrobenius_one]
  let alg : Algebra R R := (frobenius R p).toAlgebra
  have hpureR : @Algebra.IsPure R R _ _ alg := @Module.FaithfullyFlat.isPure R R _ _ alg hff
  let e : @AlgEquiv R R (FrobeniusPushforward R p hp) _ _ _ alg _ :=
    { FrobeniusPushforward.ringEquiv R p hp with
      commutes' := fun r ↦ by ext; change r ^ p = _; rw [FrobeniusPushforward.val_algebraMap] }
  exact (isFPure_iff_isPure hp).mpr ((AlgEquiv.isPure_iff e).mp hpureR)
end Hierarchy
end Ring
namespace Algebra
/-- **Lazard–Hochster–Roberts**: a finitely presented pure `R`-algebra `S` is `R`-linearly split. -/
theorem IsPure.isLinearlySplit_of_finitePresentation (R : Type u) (S : Type v) [CommRing R] [Ring
    S] [Algebra R S] [IsPure R S] [Module.FinitePresentation R S] : IsLinearlySplit R S := by
  classical
  obtain ⟨n, _, f₀, _, hf₀, _⟩ := Module.FinitePresentation.exists_fin' R S
  let π : (R × (Fin n → R)) →ₗ[R] S := (Algebra.linearMap R S).coprod f₀
  have hπ : Function.Surjective π := fun s ↦ let ⟨v, hv⟩ := hf₀ s; ⟨(0, v), by simp [π, hv]⟩
  obtain ⟨G, hG⟩ := Module.FinitePresentation.fg_ker π hπ; let a : ↥G → R := fun j ↦ -j.1.1
  let D : Fin n → ↥G → R := fun k j ↦ j.1.2 k; let b : Fin n → S := fun k ↦ f₀ (Pi.single k 1)
  have hrel : ∀ j : ↥G, algebraMap R S (a j) = ∑ k : Fin n, D k j • b k := fun j ↦ by
    have hj : π j.1 = 0 := LinearMap.mem_ker.mp (hG ▸ Submodule.subset_span j.2)
    have hv : j.1.2 = ∑ k : Fin n, D k j • Pi.single k (1 : R) := by
      ext k; simp [D, Pi.single_apply]
    have h1 : f₀ j.1.2 = ∑ k : Fin n, D k j • b k := by conv_lhs => rw [hv]; simp [map_sum, b]
    have h2 : algebraMap R S j.1.1 + ∑ k : Fin n, D k j • b k = 0 := by
      simpa only [π, LinearMap.coprod_apply, Algebra.linearMap_apply, h1] using hj
    simpa only [a, map_neg, neg_eq_iff_add_eq_zero, add_comm] using h2
  let g : (Fin n → R) →ₗ[R] (↥G → R) :=
    { toFun := fun c j ↦ ∑ k : Fin n, D k j * c k,
      map_add' := fun _ _ ↦ by ext j; simp [mul_add, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by ext j; simp [Finset.mul_sum, mul_left_comm] }
  let K : Submodule R (↥G → R) := LinearMap.range g; let q : (↥G → R) →ₗ[R] (↥G → R) ⧸ K := K.mkQ
  have htens : (1 : S) ⊗ₜ[R] q a = 0 := by
    have ha_sum : a = ∑ j : ↥G, a j • Pi.single j (1 : R) := by ext j; simp [Pi.single_apply]
    have hD_sum : ∀ k : Fin n, g (Pi.single k 1) = ∑ j : ↥G, D k j • Pi.single j (1 : R) :=
      fun k ↦ by ext j; simp [g, Pi.single_apply]
    calc (1 : S) ⊗ₜ[R] q a
        = ∑ j : ↥G, (algebraMap R S (a j)) ⊗ₜ[R] q (Pi.single j 1) := by
          conv_lhs => rw [ha_sum]
          rw [map_sum, TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      _ = ∑ j : ↥G, ∑ k : Fin n, b k ⊗ₜ[R] (D k j • q (Pi.single j 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hrel j, TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [TensorProduct.smul_tmul]
      _ = ∑ k : Fin n, b k ⊗ₜ[R] q (g (Pi.single k 1)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← TensorProduct.tmul_sum, hD_sum k, map_sum]
          exact congrArg (b k ⊗ₜ[R] ·) (Finset.sum_congr rfl fun j _ ↦ (map_smul q (D k j) _).symm)
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by
          have hqk : q (g (Pi.single k 1)) = 0 :=
            (Submodule.Quotient.mk_eq_zero K).mpr (LinearMap.mem_range_self g _)
          rw [hqk, TensorProduct.tmul_zero]
  have hqa0 : q a = 0 := IsPure.tmul_one_injective R S ((↥G → R) ⧸ K)
    (htens.trans (TensorProduct.tmul_zero ((↥G → R) ⧸ K) (1 : S)).symm)
  obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero K).mp hqa0
  let φ₀ : (R × (Fin n → R)) →ₗ[R] R :=
    { toFun := fun x ↦ x.1 + ∑ k : Fin n, c k * x.2 k,
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring,
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum, mul_left_comm] }
  have hker_le : LinearMap.ker π ≤ LinearMap.ker φ₀ := by
    rw [← hG, Submodule.span_le]; intro x hx; rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hcj : ∑ k : Fin n, D k ⟨x, hx⟩ * c k = -x.1 := congr_fun hc ⟨x, hx⟩
    change x.1 + ∑ k : Fin n, c k * D k ⟨x, hx⟩ = 0
    rw [show ∑ k : Fin n, c k * D k ⟨x, hx⟩ = ∑ k : Fin n, D k ⟨x, hx⟩ * c k from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hcj, add_neg_cancel]
  let φ : S →ₗ[R] R := ((LinearMap.ker π).liftQ φ₀ hker_le).comp
    (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap
  refine IsLinearlySplit.of_retraction_one φ ?_
  have hsymm1 : (LinearMap.quotKerEquivOfSurjective π hπ).symm 1 = Submodule.Quotient.mk (1, 0) :=
    (LinearMap.quotKerEquivOfSurjective π hπ).symm_apply_eq.mpr (by simp [π])
  simp [φ, hsymm1, φ₀]

/-- For finitely presented `S` over `R`, `IsLinearlySplit R S` iff `IsPure R S`. -/
theorem isLinearlySplit_iff_isPure_of_finitePresentation (R : Type u) (S : Type v) [CommRing R]
    [Ring S] [Algebra R S] [Module.FinitePresentation R S] : IsLinearlySplit R S ↔ IsPure R S :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ IsPure.isLinearlySplit_of_finitePresentation R S⟩
end Algebra
namespace Ring
section FinitePresentationSplitting
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
/-- When $F_* R$ is finitely presented over `R`, `IsRingFrobeniusSplit R p ↔ IsFPure R p`. -/
theorem isRingFrobeniusSplit_iff_isFPure_of_finitePresentation (hp : (p : R) = 0)
    [Module.FinitePresentation R (FrobeniusPushforward R p hp)] : TauCeti.IsRingFrobeniusSplit R p
    ↔ IsFPure R p := by
  rw [isRingFrobeniusSplit_iff_isLinearlySplit hp, isFPure_iff_isPure hp,
    Algebra.isLinearlySplit_iff_isPure_of_finitePresentation]

/-- Over a Noetherian ring with module-finite `powRingHom`, Frobenius split iff $F$-pure. -/
theorem isRingFrobeniusSplit_iff_isFPure_of_finite [IsNoetherianRing R] (hp : (p : R) = 0) (hfin :
    (TauCeti.powRingHom R p hp).Finite) : TauCeti.IsRingFrobeniusSplit R p ↔ IsFPure R p :=
  have := FrobeniusPushforward.finitePresentation_of_noetherian hfin
  isRingFrobeniusSplit_iff_isFPure_of_finitePresentation hp

/-- Over a Noetherian `CharP R p` ring with module-finite `frobenius`, split iff $F$-pure. -/
theorem isRingFrobeniusSplit_iff_isFPure_of_charP_of_finite [IsNoetherianRing R] [CharP R p] (hfin
    : (frobenius R p).Finite) : TauCeti.IsRingFrobeniusSplit R p ↔ IsFPure R p :=
  have := FrobeniusPushforward.finitePresentation_of_charP_of_finite hfin
  isRingFrobeniusSplit_iff_isFPure_of_finitePresentation (CharP.cast_eq_zero R p)
end FinitePresentationSplitting
end Ring
/-! ### 3. Binary product, localization, and fraction-root permanence -/
namespace TauCeti
/-- `R₁ × R₂` is Frobenius split at `p` iff both `R₁` and `R₂` are Frobenius split at `p`. -/
theorem isRingFrobeniusSplit_prod_iff {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂] (p :
    ℕ) [Fact p.Prime] : IsRingFrobeniusSplit (R₁ × R₂) p ↔ IsRingFrobeniusSplit R₁ p ∧
    IsRingFrobeniusSplit R₂ p := by
  rw [isRingFrobeniusSplit_iff, isRingFrobeniusSplit_iff, isRingFrobeniusSplit_iff]
  exact ⟨fun ⟨σ⟩ ↦ ⟨⟨σ.fst⟩, ⟨σ.snd⟩⟩, fun ⟨⟨σ₁⟩, ⟨σ₂⟩⟩ ↦ ⟨σ₁.prod σ₂⟩⟩
end TauCeti
namespace Ring
section ProdPermanence
variable {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂] {p : ℕ} [Fact p.Prime]
private lemma isFPure_fst_of_prod (h : IsFPure (R₁ × R₂) p) : IsFPure R₁ p := by
  have hp : (p : R₁ × R₂) = 0 := h.char_eq_zero; have hp₁ : (p : R₁) = 0 := congrArg Prod.fst hp
  refine (isFPure_iff_tmul_one_injective hp₁).mpr fun M₁ _ _ _ _ hm ↦ ?_
  let _ : Module (R₁ × R₂) M₁ := Module.compHom M₁ (RingHom.fst R₁ R₂)
  let ψ := frobeniusTensorMap hp₁ hp (fun r₁ ↦ (r₁, (0 : R₂))) (AddMonoidHom.inl R₁ R₂)
    (fun _ _ ↦ by dsimp; ext <;> simp [zero_pow (Fact.out : p.Prime).ne_zero])
    (AddMonoidHom.id M₁) (fun _ _ ↦ rfl)
  have hψ1 : ∀ n : M₁, ψ ((1 : FrobeniusPushforward R₁ p hp₁) ⊗ₜ[R₁] n) =
      (1 : FrobeniusPushforward (R₁ × R₂) p hp) ⊗ₜ[R₁ × R₂] n := fun n ↦ by
    change (⟨(1, 0)⟩ : FrobeniusPushforward (R₁ × R₂) p hp) ⊗ₜ[R₁ × R₂] n = _
    rw [show (⟨(1, 0)⟩ : FrobeniusPushforward (R₁ × R₂) p hp) = ((1 : R₁), (0 : R₂)) • 1 by
      ext <;> simp [zero_pow (Fact.out : p.Prime).ne_zero], TensorProduct.smul_tmul]
    exact congrArg _ (one_smul R₁ n)
  exact h.tmul_one_injective hp M₁ (by simpa only [hψ1] using congrArg ψ hm)

private lemma smul_idem_fst_eq_of_tmul_eq (h₁ : IsFPure R₁ p) (hp : (p : R₁ × R₂) = 0)
    {M : Type (max u v)} [AddCommGroup M] [Module (R₁ × R₂) M] {m m' : M}
    (hm : (1 : FrobeniusPushforward (R₁ × R₂) p hp) ⊗ₜ[R₁ × R₂] m =
      (1 : FrobeniusPushforward (R₁ × R₂) p hp) ⊗ₜ[R₁ × R₂] m') :
    ((1 : R₁), (0 : R₂)) • m = ((1 : R₁), (0 : R₂)) • m' := by
  have hp₁ : (p : R₁) = 0 := congrArg Prod.fst hp
  let _ : Algebra (R₁ × R₂) R₁ := (RingHom.fst R₁ R₂).toAlgebra
  let proj : M →+ R₁ ⊗[R₁ × R₂] M :=
    { toFun := fun x ↦ 1 ⊗ₜ[R₁ × R₂] x, map_zero' := TensorProduct.tmul_zero M 1,
      map_add' := TensorProduct.tmul_add 1 }
  have hπ := congrArg (frobeniusTensorMap hp hp₁ (RingHom.fst R₁ R₂)
    (RingHom.fst R₁ R₂).toAddMonoidHom (fun _ _ ↦ by simp [map_mul, map_pow]) proj fun r x ↦ by
      change (1 : R₁) ⊗ₜ[R₁ × R₂] (r • x) = r.1 • ((1 : R₁) ⊗ₜ[R₁ × R₂] x)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]; rfl) hm
  change (1 : FrobeniusPushforward R₁ p hp₁) ⊗ₜ[R₁] proj m =
    (1 : FrobeniusPushforward R₁ p hp₁) ⊗ₜ[R₁] proj m' at hπ
  let ret : R₁ ⊗[R₁ × R₂] M →+ M := TensorProduct.liftAddHom
    { toFun := fun r₁ ↦ { toFun := fun x ↦ (r₁, (0 : R₂)) • x, map_zero' := smul_zero _,
                          map_add' := smul_add _ },
      map_zero' := by ext x; exact zero_smul (R₁ × R₂) x,
      map_add' := fun a b ↦ by
        ext x; exact (show ((a + b : R₁), (0 : R₂)) = (a, 0) + (b, 0) by ext <;> simp) ▸
          add_smul _ _ x }
    fun r r₁ x ↦ by
      change ((r.1 * r₁ : R₁), (0 : R₂)) • x = (r₁, (0 : R₂)) • (r • x)
      rw [← mul_smul]; congr 1; ext <;> simp [mul_comm]
  exact congrArg ret (h₁.tmul_one_injective hp₁ (R₁ ⊗[R₁ × R₂] M) hπ)

variable (p) in
/-- A binary product `R₁ × R₂` is $F$-pure at `p` iff both `R₁` and `R₂` are $F$-pure at `p`. -/
theorem isFPure_prod_iff :
    IsFPure (R₁ × R₂) p ↔ IsFPure R₁ p ∧ IsFPure R₂ p := by
  refine ⟨fun h ↦ ⟨isFPure_fst_of_prod h,
      isFPure_fst_of_prod ((RingEquiv.prodComm (R := R₁) (S := R₂)).isFPure_iff.mp h)⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hp : (p : R₁ × R₂) = 0 := Prod.ext h₁.char_eq_zero h₂.char_eq_zero
  refine (isFPure_iff_tmul_one_injective hp).mpr fun M _ _ m m' hm ↦ ?_
  have heq₁ := smul_idem_fst_eq_of_tmul_eq h₁ hp hm
  let swap := RingEquiv.prodComm (R := R₂) (S := R₁)
  let _ : Module (R₂ × R₁) M := Module.compHom M swap.toRingHom
  have hp' : (p : R₂ × R₁) = 0 := Prod.ext h₂.char_eq_zero h₁.char_eq_zero
  have hΨ := congrArg (frobeniusTensorMap hp hp' swap.symm swap.symm.toRingHom.toAddMonoidHom
    (fun _ _ ↦ by simp [map_mul, map_pow]) (AddMonoidHom.id M)
    fun r x ↦ by change r • x = swap (swap.symm r) • x; simp) hm
  change (⟨swap.symm 1⟩ : FrobeniusPushforward (R₂ × R₁) p hp') ⊗ₜ[R₂ × R₁] m =
    (⟨swap.symm 1⟩ : FrobeniusPushforward (R₂ × R₁) p hp') ⊗ₜ[R₂ × R₁] m' at hΨ
  rw [map_one] at hΨ
  have heq₂ : ((0 : R₁), (1 : R₂)) • m = ((0 : R₁), (1 : R₂)) • m' :=
    smul_idem_fst_eq_of_tmul_eq h₂ hp' hΨ
  have hdecomp : ∀ x : M, x = ((1 : R₁), (0 : R₂)) • x + ((0 : R₁), (1 : R₂)) • x := fun x ↦ by
    rw [← add_smul, show ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = 1 by ext <;> simp, one_smul]
  rw [hdecomp m, hdecomp m', heq₁, heq₂]

private lemma isCyclicallyFPure_fst_of_prod (h : IsCyclicallyFPure (R₁ × R₂) p) : IsCyclicallyFPure
    R₁ p := by
  rcases h with ⟨hp, hcp⟩; have hp₁ : (p : R₁) = 0 := congrArg Prod.fst hp
  refine ⟨hp₁, RingHom.IsCyclicallyPure.iff_comap_map_le.mpr fun I₁ a₁ ha₁ ↦ ?_⟩
  rw [Ideal.mem_comap, TauCeti.powRingHom_apply] at ha₁
  let J : Ideal (R₁ × R₂) := I₁.comap (RingHom.fst R₁ R₂)
  have hmap : ∀ z ∈ I₁.map (TauCeti.powRingHom R₁ p hp₁),
      (z, (0 : R₂)) ∈ J.map (TauCeti.powRingHom (R₁ × R₂) p hp) := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨y, hy, rfl⟩; simpa [zero_pow (Fact.out : p.Prime).ne_zero] using
        Ideal.mem_map_of_mem (TauCeti.powRingHom (R₁ × R₂) p hp) (show (y, (0 : R₂)) ∈ J from hy)
    | zero => exact Submodule.zero_mem _
    | add u v _ _ ihu ihv =>
      exact (show (u + v, (0 : R₂)) = (u, 0) + (v, 0) by ext <;> simp) ▸ add_mem ihu ihv
    | smul r u _ ihu =>
      exact (show (r • u, (0 : R₂)) = (r, 0) * (u, 0) by ext <;> simp) ▸ Ideal.mul_mem_left _ _ ihu
  exact (hcp.mem_map_iff J (a₁, 0)).mp (by
    simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hmap (a₁ ^ p) ha₁)

variable (p) in
/-- `R₁ × R₂` is cyclically $F$-pure at `p` iff both `R₁` and `R₂` are cyclically $F$-pure. -/
theorem isCyclicallyFPure_prod_iff : IsCyclicallyFPure (R₁ × R₂) p ↔
    IsCyclicallyFPure R₁ p ∧ IsCyclicallyFPure R₂ p := by
  refine ⟨fun h ↦ ⟨isCyclicallyFPure_fst_of_prod h, isCyclicallyFPure_fst_of_prod
      ((RingEquiv.prodComm (R := R₁) (S := R₂)).isCyclicallyFPure_iff.mp h)⟩,
    fun ⟨⟨hp₁, hcp₁⟩, ⟨hp₂, hcp₂⟩⟩ ↦ ?_⟩
  have hp : (p : R₁ × R₂) = 0 := Prod.ext hp₁ hp₂
  refine ⟨hp, RingHom.IsCyclicallyPure.iff_comap_map_le.mpr fun I x hx ↦ ?_⟩
  rw [Ideal.mem_comap] at hx
  have hcomm₁ : (RingHom.fst R₁ R₂).comp (TauCeti.powRingHom (R₁ × R₂) p hp) =
      (TauCeti.powRingHom R₁ p hp₁).comp (RingHom.fst R₁ R₂) := by ext; simp
  have hcomm₂ : (RingHom.snd R₁ R₂).comp (TauCeti.powRingHom (R₁ × R₂) p hp) =
      (TauCeti.powRingHom R₂ p hp₂).comp (RingHom.snd R₁ R₂) := by ext; simp
  have hx₁ : x.1 ∈ I.map (RingHom.fst R₁ R₂) := by
    have h1 := Ideal.mem_map_of_mem (RingHom.fst R₁ R₂) hx
    have hfx : RingHom.fst R₁ R₂ (TauCeti.powRingHom (R₁ × R₂) p hp x) =
        TauCeti.powRingHom R₁ p hp₁ x.1 := RingHom.congr_fun hcomm₁ x
    rw [hfx, Ideal.map_map, hcomm₁, ← Ideal.map_map] at h1
    exact (hcp₁.mem_map_iff (I.map (RingHom.fst R₁ R₂)) x.1).mp h1
  have hx₂ : x.2 ∈ I.map (RingHom.snd R₁ R₂) := by
    have h2 := Ideal.mem_map_of_mem (RingHom.snd R₁ R₂) hx
    have hfx : RingHom.snd R₁ R₂ (TauCeti.powRingHom (R₁ × R₂) p hp x) =
        TauCeti.powRingHom R₂ p hp₂ x.2 := RingHom.congr_fun hcomm₂ x
    rw [hfx, Ideal.map_map, hcomm₂, ← Ideal.map_map] at h2
    exact (hcp₂.mem_map_iff (I.map (RingHom.snd R₁ R₂)) x.2).mp h2
  obtain ⟨y, hyI, hy₁⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.fst_surjective).mp hx₁
  obtain ⟨z, hzI, hz₂⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.snd_surjective).mp hx₂
  exact (Prod.ext (by simpa using hy₁.symm) (by simpa using hz₂.symm) :
    x = (1, 0) * y + (0, 1) * z) ▸ add_mem (Ideal.mul_mem_left I _ hyI) (Ideal.mul_mem_left I _ hzI)
end ProdPermanence
end Ring
section LocalizationPermanence
private lemma sec_mul_pow_prime {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (W : Submonoid R)
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization W S] (s : S) : s * algebraMap R S
    (((IsLocalization.sec W s).2 : R) ^ p) = algebraMap R S ((IsLocalization.sec W s).1 *
    ((IsLocalization.sec W s).2 : R) ^ (p - 1)) := by
  rw [show ((IsLocalization.sec W s).2 : R) ^ p = ((IsLocalization.sec W s).2 : R) *
    ((IsLocalization.sec W s).2 : R) ^ (p - 1) by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos],
    map_mul, ← mul_assoc, IsLocalization.sec_spec, ← map_mul]

/-- Every element of a localization `S` at `W : Submonoid R` can be written over a `p`-th power
denominator `(w : R) ^ p` (`w : W`). -/
theorem IsLocalization.surj_pow_prime {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (W : Submonoid R) {S : Type*} [CommRing S] [Algebra R S] [IsLocalization W S] (s : S) :
    ∃ (b : R) (w : W), s * algebraMap R S ((w : R) ^ p) = algebraMap R S b :=
  ⟨_, (IsLocalization.sec W s).2, sec_mul_pow_prime W s⟩

private lemma exists_pow_mul_eq {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (W : Submonoid R)
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization W S] {s : S} {a b : R} {u w : W} (hsa :
    s * algebraMap R S ((u : R) ^ p) = algebraMap R S a) (hsb : s * algebraMap R S ((w : R) ^ p) =
    algebraMap R S b) : ∃ c : W, ((c : R) * (w : R)) ^ p * a = ((c : R) * (u : R)) ^ p * b := by
  have halg : algebraMap R S (a * (w : R) ^ p) = algebraMap R S (b * (u : R) ^ p) := by
    rw [map_mul (algebraMap R S) a, map_mul (algebraMap R S) b, ← hsa, ← hsb]; ring
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists W S).mp halg
  have hc_pow : (c : R) ^ (p - 1) * (c : R) = (c : R) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  exact ⟨c, calc ((c : R) * (w : R)) ^ p * a
      = (c : R) ^ (p - 1) * ((c : R) * (a * (w : R) ^ p)) := by rw [mul_pow, ← hc_pow]; ring
    _ = (c : R) ^ (p - 1) * ((c : R) * (b * (u : R) ^ p)) := by rw [hc]
    _ = ((c : R) * (u : R)) ^ p * b := by rw [mul_pow, ← hc_pow]; ring⟩
namespace Ring
section LocalizeMap
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (W : Submonoid R) (S : Type*)
  [CommRing S] [Algebra R S] [IsLocalization W S] (ψ : R →+ R)
  (hψ : ∀ a b : R, ψ (a ^ p * b) = a * ψ b)
/-- Extend `p⁻¹`-linear `ψ : R →+ R` to any localization `S` via `b / w ^ p ↦ ψ b / w`. -/
noncomputable def localizePInvLinearMap : S →+ S :=
  let f : S → S := fun s ↦ IsLocalization.mk' S (ψ ((IsLocalization.sec W s).1 *
    ((IsLocalization.sec W s).2 : R) ^ (p - 1))) (IsLocalization.sec W s).2
  have hf_eq : ∀ (s : S) (b : R) (w : W), s * algebraMap R S ((w : R) ^ p) = algebraMap R S b →
      f s = IsLocalization.mk' S (ψ b) w := fun s b w hsb ↦ by
      obtain ⟨c, hc⟩ := exists_pow_mul_eq W (sec_mul_pow_prime (p := p) W s) hsb
      have hψ_eq := congrArg ψ hc; rw [hψ, hψ] at hψ_eq; exact IsLocalization.mk'_eq_iff_eq.mpr
        ((IsLocalization.eq_iff_exists W S).mpr ⟨c, by linear_combination hψ_eq⟩)
  { toFun := f,
    map_zero' := by rw [hf_eq 0 0 1 (by simp), map_zero, IsLocalization.mk'_zero],
    map_add' := fun s₁ s₂ ↦ by
      obtain ⟨b₁, w₁, h₁⟩ := IsLocalization.surj_pow_prime (p := p) W s₁
      obtain ⟨b₂, w₂, h₂⟩ := IsLocalization.surj_pow_prime (p := p) W s₂
      have hsum : (s₁ + s₂) * algebraMap R S (((w₁ * w₂ : W) : R) ^ p) =
          algebraMap R S ((w₂ : R) ^ p * b₁ + (w₁ : R) ^ p * b₂) := by
        rw [Submonoid.coe_mul, mul_pow, map_mul (algebraMap R S) ((w₁ : R) ^ p), add_mul,
          map_add, map_mul, map_mul]
        linear_combination algebraMap R S ((w₂ : R) ^ p) * h₁ + algebraMap R S ((w₁ : R) ^ p) * h₂
      rw [hf_eq s₁ b₁ w₁ h₁, hf_eq s₂ b₂ w₂ h₂, hf_eq (s₁ + s₂) _ (w₁ * w₂) hsum, map_add, hψ, hψ,
        mul_comm (w₂ : R) (ψ b₁), mul_comm (w₁ : R) (ψ b₂), IsLocalization.mk'_add] }

/-- Definitional formula for `Ring.localizePInvLinearMap`. -/
theorem localizePInvLinearMap_def (s : S) : localizePInvLinearMap W S ψ hψ s = IsLocalization.mk' S
    (ψ ((IsLocalization.sec W s).1 * ((IsLocalization.sec W s).2 : R) ^ (p - 1)))
    (IsLocalization.sec W s).2 := rfl

/-- Characterization of `Ring.localizePInvLinearMap` on fractions `b / w ^ p`. -/
theorem localizePInvLinearMap_eq (s : S) (b : R) (w : W) (hsb : s * algebraMap R S ((w : R) ^ p) =
    algebraMap R S b) : localizePInvLinearMap W S ψ hψ s = IsLocalization.mk' S (ψ b) w := by
  obtain ⟨c, hc⟩ := exists_pow_mul_eq W (sec_mul_pow_prime (p := p) W s) hsb
  have hψ_eq := congrArg ψ hc; rw [hψ, hψ] at hψ_eq; exact IsLocalization.mk'_eq_iff_eq.mpr
    ((IsLocalization.eq_iff_exists W S).mpr ⟨c, by linear_combination hψ_eq⟩)

/-- Evaluation of `Ring.localizePInvLinearMap` on `IsLocalization.mk' S b (w ^ p)`. -/
@[simp, grind =] theorem localizePInvLinearMap_mk'_pow (b : R) (w : W) : localizePInvLinearMap W S
    ψ hψ (IsLocalization.mk' S b (w ^ p)) = IsLocalization.mk' S (ψ b) w :=
  localizePInvLinearMap_eq W S ψ hψ _ b w
    (by rw [← SubmonoidClass.coe_pow, IsLocalization.mk'_spec])

/-- `p⁻¹`-linearity of `Ring.localizePInvLinearMap` on the localization `S`. -/
theorem localizePInvLinearMap_pow_mul (a s : S) : localizePInvLinearMap W S ψ hψ (a ^ p * s) = a *
    localizePInvLinearMap W S ψ hψ s := by
  obtain ⟨⟨r, u⟩, ha⟩ := IsLocalization.surj W a; dsimp only at ha
  obtain ⟨b, w, hs'⟩ := IsLocalization.surj_pow_prime (p := p) W s
  have has' : a ^ p * s * algebraMap R S (((u * w : W) : R) ^ p) = algebraMap R S (r ^ p * b) := by
    have ha_pow : a ^ p * algebraMap R S ((u : R) ^ p) = algebraMap R S (r ^ p) := by
      rw [map_pow, map_pow, ← mul_pow, ha]
    rw [Submonoid.coe_mul, mul_pow, map_mul (algebraMap R S) ((u : R) ^ p), map_mul]
    linear_combination (a ^ p * algebraMap R S ((u : R) ^ p)) * hs' + algebraMap R S b * ha_pow
  rw [localizePInvLinearMap_eq W S ψ hψ s b w hs',
    localizePInvLinearMap_eq W S ψ hψ (a ^ p * s) (r ^ p * b) (u * w) has',
    hψ, IsLocalization.eq_mk'_iff_mul_eq.mpr ha, IsLocalization.mk'_mul]
end LocalizeMap
end Ring
namespace TauCeti
/-- Localization preserves `TauCeti.IsRingFrobeniusSplit`. -/
theorem IsRingFrobeniusSplit.localization {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (W :
    Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] (h :
    IsRingFrobeniusSplit R p) : IsRingFrobeniusSplit S p :=
  let ⟨σ⟩ := (isRingFrobeniusSplit_iff R p).mp h
  (isRingFrobeniusSplit_iff S p).mpr ⟨σ.localization W S⟩
end TauCeti
namespace Ring
section CyclicAndRootClosure
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] (h : IsCyclicallyFPure R p)
include h
/-- In a cyclically $F$-pure ring `R` at `p`, `a ^ p ∣ b ^ p` implies `a ∣ b`. -/
theorem IsCyclicallyFPure.dvd_of_pow_dvd_pow {a b : R} (hdvd : a ^ p ∣ b ^ p) : a ∣ b := by
  rcases h with ⟨hp, hcp⟩
  refine Ideal.mem_span_singleton.mp ((hcp.mem_map_iff (Ideal.span {a}) b).mp ?_)
  rwa [Ideal.map_span, Set.image_singleton, TauCeti.powRingHom_apply, TauCeti.powRingHom_apply,
    Ideal.mem_span_singleton]

/-- In a cyclically $F$-pure ring `R` at `p`, `a ^ p ^ e ∣ b ^ p ^ e ↔ a ∣ b` for all `e : ℕ`. -/
theorem IsCyclicallyFPure.pow_dvd_pow_iff (e : ℕ) (a b : R) : a ^ p ^ e ∣ b ^ p ^ e ↔ a ∣ b := by
  induction e with | zero => simp | succ e ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact ⟨fun hd ↦ ih.mp (h.dvd_of_pow_dvd_pow hd), fun hd ↦ pow_dvd_pow_of_dvd (ih.mpr hd) p⟩

/-- A `p`-th root in the total fraction ring `Q` of a cyclically $F$-pure `R` lies in `R`. -/
theorem IsCyclicallyFPure.mem_range_algebraMap_of_pow_mem_range {Q : Type v} [CommRing Q] [Algebra
    R Q] [IsFractionRing R Q] {z : Q} (hz : z ^ p ∈ (algebraMap R Q).range) : z ∈ (algebraMap R
    Q).range := by
  obtain ⟨a, ha⟩ := hz; obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj R⁰ z; dsimp only at hs
  have hab : a * (s : R) ^ p = b ^ p := IsFractionRing.injective R Q
    (by simpa only [map_mul, map_pow, ha, mul_pow] using congrArg (· ^ p) hs)
  obtain ⟨c, hc⟩ := h.dvd_of_pow_dvd_pow ⟨a, by simpa only [mul_comm] using hab.symm⟩
  exact ⟨c, IsLocalization.eq_mk'_iff_mul_eq.mpr hs ▸ hc ▸ by
    apply (IsLocalization.map_units Q s).mul_right_inj.mp
    change algebraMap R Q s * algebraMap R Q c = algebraMap R Q s * IsLocalization.mk' Q _ s
    rw [← map_mul, IsLocalization.mk'_spec']⟩

/-- A cyclically $F$-pure `R` is `p ^ e`-th root closed in its total fraction ring `Q`. -/
theorem IsCyclicallyFPure.pow_mem_range_algebraMap_iff {Q : Type v} [CommRing Q] [Algebra R Q]
    [IsFractionRing R Q] (e : ℕ) (z : Q) : z ^ p ^ e ∈ (algebraMap R Q).range ↔ z ∈ (algebraMap R
    Q).range := by
  induction e with | zero => simp | succ e ih =>
    rw [pow_succ, pow_mul]; exact ⟨fun hz ↦ ih.mp (h.mem_range_algebraMap_of_pow_mem_range hz),
      fun hz ↦ (algebraMap R Q).range.pow_mem (ih.mpr hz) p⟩
end CyclicAndRootClosure
end Ring
end LocalizationPermanence
/-! ### 4. Regular-ring purity corollaries and `[Nontrivial]` witnesses -/
/-- Every regular commutative ring of characteristic `p` is cyclically $F$-pure at `p`. -/
theorem IsRegularRing.isCyclicallyFPure (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsRegularRing R] : Ring.IsCyclicallyFPure R p :=
  inferInstance

/-- Over any regular commutative ring of characteristic `p`, every ideal is Frobenius closed
(`I^F = I`). -/
theorem IsRegularRing.isFrobeniusClosed (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsRegularRing R] (I : Ideal R) : I.IsFrobeniusClosed p :=
  (Ring.isCyclicallyFPure_iff_forall_isFrobeniusClosed p).mp (IsRegularRing.isCyclicallyFPure R p) I

/-- In a regular commutative ring of characteristic `p` (`p` prime), `a ^ p ^ e ∣ b ^ p ^ e ↔ a ∣ b`
for all `e : ℕ` and `a b : R`. -/
theorem IsRegularRing.pow_dvd_pow_iff {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsRegularRing R] (e : ℕ) (a b : R) : a ^ p ^ e ∣ b ^ p ^ e ↔ a ∣ b :=
  (IsRegularRing.isCyclicallyFPure R p).pow_dvd_pow_iff e a b

/-- For every prime `p`, `(ZMod p)[X]` is `[Nontrivial]` and $F$-pure at `p`. -/
theorem Polynomial.isFPure_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p)) ∧ Ring.IsFPure (Polynomial (ZMod p)) p :=
  ⟨inferInstance, (Polynomial.isRingFrobeniusSplit_zmod p).2.isFPure⟩

/-- For every prime `p`, `(ZMod p)[X]` is `[Nontrivial]` and cyclically $F$-pure at `p`. -/
theorem Polynomial.isCyclicallyFPure_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p)) ∧ Ring.IsCyclicallyFPure (Polynomial (ZMod p)) p :=
  ⟨inferInstance,
    @Ring.IsFPure.isCyclicallyFPure (Polynomial (ZMod p)) _ p _ (Polynomial.isFPure_zmod p).2⟩
namespace TauCeti
/-- For every prime `p`, the nontrivial square-zero extension `TrivSqZeroExt (ZMod p) (ZMod p)` is
not cyclically $F$-pure at `p`. -/
theorem not_isCyclicallyFPure_trivSqZeroExt_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      ¬ Ring.IsCyclicallyFPure (TrivSqZeroExt (ZMod p) (ZMod p)) p :=
  ⟨inferInstance, fun hcp ↦ by
    have : IsReduced (TrivSqZeroExt (ZMod p) (ZMod p)) :=
      @Ring.IsCyclicallyFPure.isReduced (TrivSqZeroExt (ZMod p) (ZMod p)) _ p _ hcp
    have hnil : IsNilpotent (TrivSqZeroExt.inr (1 : ZMod p) : TrivSqZeroExt (ZMod p) (ZMod p)) :=
      ⟨2, by rw [sq, TrivSqZeroExt.inr_mul_inr]⟩
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hnil.eq_zero)⟩

/-- For every prime `p`, the nontrivial square-zero extension `TrivSqZeroExt (ZMod p) (ZMod p)` is
not $F$-pure at `p`. -/
theorem not_isFPure_trivSqZeroExt_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      ¬ Ring.IsFPure (TrivSqZeroExt (ZMod p) (ZMod p)) p :=
  ⟨inferInstance, fun hpure ↦
    (not_isCyclicallyFPure_trivSqZeroExt_zmod p).2
      (@Ring.IsFPure.isCyclicallyFPure (TrivSqZeroExt (ZMod p) (ZMod p)) _ p _ hpure)⟩
end TauCeti
end
