module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import PaperLib.NumberTheory.LocalField.MessingCrystal.VectorExtensionCrystal

/-!
# Cocycle-Twisted Vector Extension of `ℤ/mℤ`

This module constructs the explicit Hopf-algebraic vector extension `E(ℤ/mℤ)` over an arbitrary
commutative ring `R` via the symmetric `0/1` carry 2-cocycle `c(a, b) = ⌊(a.val + b.val)/m⌋`,
proving its cocommutative Hopf algebra structure and exactness, together with the sharp splitting
criterion: `E(ℤ/mℤ)` does **not** split when `1 < m`, `R` is nontrivial, and `(m : R) = 0`, and
splits whenever `m ∈ Rˣ`.

## Main declarations

* `MessingCrystal.zmodCarryCocycle`, `MessingCrystal.zmodCarryCocycle_cocycle`: the carry 2-cocycle
  on `ℤ/mℤ` and its 2-cocycle identity.
* `MessingCrystal.ZModVecExt`, `MessingCrystal.ZModVecExt.instBialgebra`,
  `MessingCrystal.ZModVecExt.instHopfAlgebra`: the cocycle-twisted Hopf algebra realizing
  `E(ℤ/mℤ)`.
* `MessingCrystal.zmodVecExt`: the exact `HopfVectorExtension` of `𝒪(ℤ/mℤ)` by `𝔾_a = V(R)`.
* `MessingCrystal.not_splits_zmodVecExt`, `MessingCrystal.splits_zmodVecExt_of_isUnit`:
  non-splitting when `(m : R) = 0` (`1 < m`, `[Nontrivial R]`) and splitting when `IsUnit (m : R)`.

## References

* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. I, §2–3.
-/

public section

noncomputable section

open TauCeti
open scoped TensorProduct

namespace MessingCrystal

universe u

/-! ### 1. Carry 2-Cocycle on `ℤ/mℤ` -/

section CarryCocycle

/-- Symmetric `0/1` carry cocycle `c(a, b) = ⌊(a.val + b.val) / m⌋` on `ℤ/mℤ` valued in `R`. -/
@[expose]
def zmodCarryCocycle (R : Type u) [CommRing R] (m : ℕ) (a b : ZMod m) : R :=
  (((a.val + b.val) / m : ℕ) : R)

@[simp]
theorem zmodCarryCocycle_zero_left (R : Type u) [CommRing R] {m : ℕ} [NeZero m] (b : ZMod m) :
    zmodCarryCocycle R m 0 b = 0 := by
  simp [zmodCarryCocycle, Nat.div_eq_of_lt (ZMod.val_lt b)]

@[simp]
theorem zmodCarryCocycle_zero_right (R : Type u) [CommRing R] {m : ℕ} [NeZero m] (a : ZMod m) :
    zmodCarryCocycle R m a 0 = 0 := by
  simp [zmodCarryCocycle, Nat.div_eq_of_lt (ZMod.val_lt a)]

theorem zmodCarryCocycle_comm (R : Type u) [CommRing R] (m : ℕ) (a b : ZMod m) :
    zmodCarryCocycle R m a b = zmodCarryCocycle R m b a := by
  simp [zmodCarryCocycle, Nat.add_comm]

theorem zmodCarryCocycle_eq_zero_or_one (R : Type u) [CommRing R] {m : ℕ} [NeZero m]
    (a b : ZMod m) :
    zmodCarryCocycle R m a b = if a.val + b.val < m then 0 else 1 := by
  unfold zmodCarryCocycle
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  split_ifs with hlt
  · simp [Nat.div_eq_of_lt hlt]
  · have hge : m ≤ a.val + b.val := Nat.le_of_not_lt hlt
    have hlt2 : a.val + b.val < 2 * m := by
      have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; omega
    have hdiv : (a.val + b.val) / m = 1 := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      · exact Nat.div_pos hge hm
    simp [hdiv]

theorem zmodCarryCocycle_cocycle (R : Type u) [CommRing R] {m : ℕ} [NeZero m]
    (a b c : ZMod m) :
    zmodCarryCocycle R m a b + zmodCarryCocycle R m (a + b) c =
      zmodCarryCocycle R m b c + zmodCarryCocycle R m a (b + c) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : (a + b).val + m * ((a.val + b.val) / m) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have h2 : (b + c).val + m * ((b.val + c.val) / m) = b.val + c.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have h3 : (a + b + c).val + m * (((a + b).val + c.val) / m) = (a + b).val + c.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have h4 : (a + (b + c)).val + m * ((a.val + (b + c).val) / m) = a.val + (b + c).val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have ha : (a + b + c).val = (a + (b + c)).val := congrArg ZMod.val (add_assoc a b c)
  have hsum : m * ((a.val + b.val) / m + ((a + b).val + c.val) / m) =
      m * ((b.val + c.val) / m + (a.val + (b + c).val) / m) := by
    rw [Nat.mul_add, Nat.mul_add]
    linarith
  have hnat : (a.val + b.val) / m + ((a + b).val + c.val) / m =
      (b.val + c.val) / m + (a.val + (b + c).val) / m :=
    Nat.mul_left_cancel hm hsum
  simpa [zmodCarryCocycle] using congrArg (Nat.cast (R := R)) hnat

theorem zmodCarryCocycle_neg_self (R : Type u) [CommRing R] {m : ℕ} [NeZero m] (a : ZMod m) :
    zmodCarryCocycle R m a (-a) = if a = 0 then 0 else 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha ((ZMod.val_eq_zero a).mp h))
    have hlt : a.val < m := ZMod.val_lt a
    have hneg : (-a).val = m - a.val := by simp [ZMod.neg_val, ha]
    rw [zmodCarryCocycle_eq_zero_or_one, hneg]
    have hsum : ¬ (a.val + (m - a.val) < m) := by omega
    simp [ha, hsum]

end CarryCocycle

/-! ### 2. Twisted Hopf Algebra `ZModVecExt` -/

private abbrev ZModGroup (m : ℕ) := Multiplicative (ZMod m)

private instance instFintypeZModGroup (m : ℕ) [NeZero m] : Fintype (ZModGroup m) :=
  Fintype.ofEquiv (ZMod m) Multiplicative.ofAdd

private instance instDecidableEqZModGroup (m : ℕ) : DecidableEq (ZModGroup m) :=
  Equiv.decidableEq Multiplicative.toAdd

private abbrev ZModCoord (R : Type u) (m : ℕ) [CommRing R] :=
  ConstantGroup.coordinateRing R (ZModGroup m)

private lemma zmodCoord_eq_sum_eval_delta {R : Type u} [CommRing R] {m : ℕ} [NeZero m]
    (a : ZModCoord R m) :
    a = ∑ g : ZModGroup m, ConstantGroup.eval R (ZModGroup m) g a •
      ConstantGroup.delta R (ZModGroup m) g := by
  apply (ConstantGroup.functionAlgEquiv R (ZModGroup m)).injective
  ext h
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, ConstantGroup.functionAlgEquiv_delta,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ConstantGroup.eval_apply]

private lemma zmodCoord_tensor_eq_sum {R : Type u} [CommRing R] {m : ℕ} [NeZero m]
    (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    z = ∑ g : ZModGroup m, ∑ h : ZModGroup m,
      (Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h) z) •
        (ConstantGroup.delta R (ZModGroup m) g ⊗ₜ[R] ConstantGroup.delta R (ZModGroup m) h) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    conv_lhs => rw [zmodCoord_eq_sum_eval_delta a, zmodCoord_eq_sum_eval_delta b]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Algebra.TensorProduct.productMap_apply_tmul,
      Finset.smul_sum, smul_smul]
    refine (Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_).trans
      Finset.sum_comm
    rw [mul_comm]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

private lemma zmodCoord_tensor_ext {R : Type u} [CommRing R] {m : ℕ} [NeZero m]
    {z₁ z₂ : ZModCoord R m ⊗[R] ZModCoord R m}
    (h : ∀ g h : ZModGroup m,
      Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h) z₁ =
      Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h) z₂) :
    z₁ = z₂ := by
  rw [zmodCoord_tensor_eq_sum z₁, zmodCoord_tensor_eq_sum z₂]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h g k]

private lemma zmodCoord_triple_eq_sum {R : Type u} [CommRing R] {m : ℕ} [NeZero m]
    (w : ZModCoord R m ⊗[R] (ZModCoord R m ⊗[R] ZModCoord R m)) :
    w = ∑ g : ZModGroup m, ∑ h : ZModGroup m, ∑ k : ZModGroup m,
      (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
          (ConstantGroup.eval R (ZModGroup m) k)) w) •
        (ConstantGroup.delta R (ZModGroup m) g ⊗ₜ[R]
          (ConstantGroup.delta R (ZModGroup m) h ⊗ₜ[R]
            ConstantGroup.delta R (ZModGroup m) k)) := by
  induction w using TensorProduct.inductionOn with
  | tmul a z =>
    conv_lhs => rw [zmodCoord_eq_sum_eval_delta a, zmodCoord_tensor_eq_sum z]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, Algebra.TensorProduct.productMap_apply_tmul,
      Finset.smul_sum, smul_smul, mul_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

private lemma zmodCoord_triple_ext {R : Type u} [CommRing R] {m : ℕ} [NeZero m]
    {w₁ w₂ : ZModCoord R m ⊗[R] (ZModCoord R m ⊗[R] ZModCoord R m)}
    (h : ∀ g h k : ZModGroup m,
      Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
          (ConstantGroup.eval R (ZModGroup m) k)) w₁ =
      Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
          (ConstantGroup.eval R (ZModGroup m) k)) w₂) :
    w₁ = w₂ := by
  rw [zmodCoord_triple_eq_sum w₁, zmodCoord_triple_eq_sum w₂]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h₁ _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h g h₁ k]

/-- Underlying algebra `𝒪(ℤ/mℤ) ⊗_R Sym_R(R)` carrying the twisted Hopf structure of the
canonical vector extension `E(ℤ/mℤ)`. -/
@[ext]
structure ZModVecExt (R : Type u) (m : ℕ) [CommRing R] [NeZero m] where
  /-- Underlying element of `𝒪(ℤ/mℤ) ⊗_R Sym_R(R)`. -/
  toTensor : ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) ⊗[R] SymmetricAlgebra R R

namespace ZModVecExt

section RingAlg

variable {R : Type u} {m : ℕ} [CommRing R] [NeZero m]

instance : Zero (ZModVecExt R m) := ⟨⟨0⟩⟩
instance : One (ZModVecExt R m) := ⟨⟨1⟩⟩
instance : Add (ZModVecExt R m) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩
instance : Neg (ZModVecExt R m) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩
instance : Sub (ZModVecExt R m) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩
instance : Mul (ZModVecExt R m) := ⟨fun x y ↦ ⟨x.toTensor * y.toTensor⟩⟩
instance : SMul ℕ (ZModVecExt R m) := ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩
instance : SMul ℤ (ZModVecExt R m) := ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩
instance : SMul R (ZModVecExt R m) := ⟨fun r x ↦ ⟨r • x.toTensor⟩⟩
instance : Pow (ZModVecExt R m) ℕ := ⟨fun x n ↦ ⟨x.toTensor ^ n⟩⟩
instance : NatCast (ZModVecExt R m) := ⟨fun n ↦ ⟨n⟩⟩
instance : IntCast (ZModVecExt R m) := ⟨fun n ↦ ⟨n⟩⟩

instance : CommRing (ZModVecExt R m) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  zsmul := (· • ·)
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.toTensor
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.toTensor
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  one_mul a := by ext; exact one_mul _
  mul_one a := by ext; exact mul_one _
  npow n x := ⟨x.toTensor ^ n⟩
  npow_zero x := by ext; exact pow_zero _
  npow_succ n x := by ext; exact pow_succ _ _
  left_distrib a b c := by ext; exact left_distrib _ _ _
  right_distrib a b c := by ext; exact right_distrib _ _ _
  zero_mul a := by ext; exact zero_mul _
  mul_zero a := by ext; exact mul_zero _
  natCast_zero := by ext; exact Nat.cast_zero
  natCast_succ n := by ext; exact Nat.cast_succ _
  intCast_ofNat n := by ext; exact Int.cast_natCast _
  intCast_negSucc n := by ext; exact Int.cast_negSucc _
  mul_comm a b := by ext; exact mul_comm _ _

instance : Algebra R (ZModVecExt R m) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R _ r⟩
      map_one' := by
        ext; exact map_one (algebraMap R (ZModCoord R m ⊗[R] SymmetricAlgebra R R))
      map_mul' := fun r s ↦ by
        ext; exact map_mul (algebraMap R (ZModCoord R m ⊗[R] SymmetricAlgebra R R)) r s
      map_zero' := by
        ext; exact map_zero (algebraMap R (ZModCoord R m ⊗[R] SymmetricAlgebra R R))
      map_add' := fun r s ↦ by
        ext; exact map_add (algebraMap R (ZModCoord R m ⊗[R] SymmetricAlgebra R R)) r s }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    ext
    change r • x.toTensor = algebraMap R (ZModCoord R m ⊗[R] SymmetricAlgebra R R) r * x.toTensor
    exact Algebra.smul_def r x.toTensor

end RingAlg

/-- Canonical `R`-algebra equivalence `ZModVecExt R m ≃ₐ[R] 𝒪(ℤ/mℤ) ⊗_R Sym_R(R)`. -/
@[expose]
def equivTensor (R : Type u) (m : ℕ) [CommRing R] [NeZero m] :
    ZModVecExt R m ≃ₐ[R]
      ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) ⊗[R] SymmetricAlgebra R R where
  toFun := ZModVecExt.toTensor
  invFun := ZModVecExt.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem equivTensor_apply {R : Type u} {m : ℕ} [CommRing R] [NeZero m] (x : ZModVecExt R m) :
    equivTensor R m x = x.toTensor := rfl

@[simp]
theorem equivTensor_symm_apply {R : Type u} {m : ℕ} [CommRing R] [NeZero m]
    (z : ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) ⊗[R] SymmetricAlgebra R R) :
    (equivTensor R m).symm z = ⟨z⟩ := rfl

section AlgHom

variable {R : Type u} {m : ℕ} [CommRing R] [NeZero m]

private lemma algHom_ext {B : Type*} [CommRing B] [Algebra R B]
    {F G : ZModVecExt R m →ₐ[R] B}
    (hA : ∀ a : ZModCoord R m, F ⟨a ⊗ₜ[R] 1⟩ = G ⟨a ⊗ₜ[R] 1⟩)
    (hX : F ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ = G ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩) :
    F = G := by
  have hcomp : F.comp (equivTensor R m).symm.toAlgHom =
      G.comp (equivTensor R m).symm.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a s
    have h1 : F ⟨a ⊗ₜ[R] 1⟩ = G ⟨a ⊗ₜ[R] 1⟩ := hA a
    have hs : (F.comp (equivTensor R m).symm.toAlgHom).comp Algebra.TensorProduct.includeRight =
        (G.comp (equivTensor R m).symm.toAlgHom).comp Algebra.TensorProduct.includeRight := by
      apply SymmetricAlgebra.algHom_ext
      ext1
      simpa using hX
    have h2 : F ⟨1 ⊗ₜ[R] s⟩ = G ⟨1 ⊗ₜ[R] s⟩ := AlgHom.congr_fun hs s
    calc F ⟨a ⊗ₜ[R] s⟩ = F (⟨a ⊗ₜ[R] 1⟩ * ⟨1 ⊗ₜ[R] s⟩) := by
          congr 1; ext
          change a ⊗ₜ[R] s = (a ⊗ₜ[R] (1 : SymmetricAlgebra R R)) * (1 ⊗ₜ[R] s)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = F ⟨a ⊗ₜ[R] 1⟩ * F ⟨1 ⊗ₜ[R] s⟩ := map_mul _ _ _
      _ = G ⟨a ⊗ₜ[R] 1⟩ * G ⟨1 ⊗ₜ[R] s⟩ := by rw [h1, h2]
      _ = G ⟨a ⊗ₜ[R] s⟩ := by
          rw [← map_mul]; congr 1; ext
          change (a ⊗ₜ[R] (1 : SymmetricAlgebra R R)) * (1 ⊗ₜ[R] s) = a ⊗ₜ[R] s
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  ext x
  exact AlgHom.congr_fun hcomp x.toTensor

private def mkAlgHom {B : Type*} [CommRing B] [Algebra R B]
    (fA : ZModCoord R m →ₐ[R] B) (x : B) : ZModVecExt R m →ₐ[R] B :=
  (Algebra.TensorProduct.lift fA
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton R B x))
    (fun _ _ ↦ Commute.all _ _)).comp (equivTensor R m).toAlgHom

@[simp]
private lemma mkAlgHom_left {B : Type*} [CommRing B] [Algebra R B]
    (fA : ZModCoord R m →ₐ[R] B) (x : B) (a : ZModCoord R m) :
    mkAlgHom fA x ⟨a ⊗ₜ[R] 1⟩ = fA a := by
  simp [mkAlgHom]

@[simp]
private lemma mkAlgHom_gen {B : Type*} [CommRing B] [Algebra R B]
    (fA : ZModCoord R m →ₐ[R] B) (x : B) :
    mkAlgHom fA x ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ = x := by
  simp [mkAlgHom]

end AlgHom

section Hopf

variable (R : Type u) (m : ℕ) [CommRing R] [NeZero m]

/-- Canonical inclusion of `𝒪(ℤ/mℤ)` into `ZModVecExt R m`. -/
def includeCoordAlgHom :
    ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) →ₐ[R] ZModVecExt R m :=
  (equivTensor R m).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft

@[simp]
private lemma includeCoordAlgHom_apply (a : ZModCoord R m) :
    includeCoordAlgHom R m a = ⟨a ⊗ₜ[R] 1⟩ := rfl

/-- Symmetric carry 2-cocycle element in `𝒪(ℤ/mℤ) ⊗_R 𝒪(ℤ/mℤ)`. -/
def cocycleTensor :
    ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) ⊗[R]
      ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) :=
  ∑ a : ZMod m, ∑ b : ZMod m, zmodCarryCocycle R m a b •
    (ConstantGroup.delta R (ZModGroup m) (Multiplicative.ofAdd a) ⊗ₜ[R]
      ConstantGroup.delta R (ZModGroup m) (Multiplicative.ofAdd b))

private lemma ofAdd_eq_iff {m : ℕ} (x y : ZMod m) :
    Multiplicative.ofAdd x = Multiplicative.ofAdd y ↔ x = y :=
  Multiplicative.ofAdd.injective.eq_iff

private lemma productMap_eval_cocycleTensor (a b : ZMod m) :
    Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) (Multiplicative.ofAdd a))
        (ConstantGroup.eval R (ZModGroup m) (Multiplicative.ofAdd b))
        (cocycleTensor R m) =
      zmodCarryCocycle R m a b := by
  simp only [cocycleTensor, map_sum, map_smul, Algebra.TensorProduct.productMap_apply_tmul,
    ConstantGroup.eval_apply, ConstantGroup.functionAlgEquiv_delta, Pi.single_apply, smul_eq_mul,
    ofAdd_eq_iff, mul_ite, mul_one, mul_zero]
  have hinner : ∀ u : ZMod m,
      ∑ v : ZMod m, (if b = v then if a = u then zmodCarryCocycle R m u v else 0 else 0) =
        if a = u then zmodCarryCocycle R m u b else 0 := by
    intro u
    rw [Finset.sum_eq_single b]
    · simp
    · intro v _ hvb; simp [hvb.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp only [hinner]
  rw [Finset.sum_eq_single a]
  · simp
  · intro u _ hua; simp [hua.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma dualDistribEquiv_tmul_single (z : ZModCoord R m ⊗[R] ZModCoord R m)
    (g h : ZModGroup m) :
    ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R (ZModGroup m)) z
        (MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single h 1) =
      Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [ConvolutionDual.dualDistribEquiv_tmul_apply,
      Algebra.TensorProduct.productMap_apply_tmul,
      ConstantGroup.eval_apply, ConstantGroup.eval_apply,
      ConstantGroup.functionAlgEquiv_apply, ConstantGroup.functionAlgEquiv_apply]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma productMap_eval_comul {g h : ZModGroup m} (a : ZModCoord R m) :
    Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h)
        (Bialgebra.comulAlgHom R (ZModCoord R m) a) =
      ConstantGroup.eval R (ZModGroup m) (g * h) a := by
  rw [← dualDistribEquiv_tmul_single]
  change ConvolutionDual.dualDistribEquiv R (MonoidAlgebra R (ZModGroup m))
      (Coalgebra.comul (R := R) a)
      (MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single h 1) = _
  rw [ConstantGroup.comul_apply, ConstantGroup.eval_apply]

/-- Counit algebra homomorphism on `ZModVecExt R m`. -/
def counitAlgHom : ZModVecExt R m →ₐ[R] R :=
  mkAlgHom (Bialgebra.counitAlgHom R (ZModCoord R m)) 0

@[simp]
private lemma counitAlgHom_left (a : ZModCoord R m) :
    counitAlgHom R m ⟨a ⊗ₜ[R] 1⟩ = Bialgebra.counitAlgHom R (ZModCoord R m) a :=
  mkAlgHom_left _ _ _

@[simp]
private lemma counitAlgHom_gen :
    counitAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ = 0 :=
  mkAlgHom_gen _ _

/-- Canonical `𝔾_a` coordinate generator `1 ⊗ X` in `ZModVecExt R m`. -/
def genElem : ZModVecExt R m := ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩

/-- Embedded carry 2-cocycle element inside `ZModVecExt R m ⊗_R ZModVecExt R m`. -/
def cocycleTensor₂ : ZModVecExt R m ⊗[R] ZModVecExt R m :=
  Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m)
    (cocycleTensor R m)

/-- Twisted comultiplication algebra homomorphism on `ZModVecExt R m`. -/
def comulAlgHom : ZModVecExt R m →ₐ[R] ZModVecExt R m ⊗[R] ZModVecExt R m :=
  mkAlgHom
    ((Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m)).comp
      (Bialgebra.comulAlgHom R (ZModCoord R m)))
    (genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m + cocycleTensor₂ R m)

@[simp]
private lemma comulAlgHom_left (a : ZModCoord R m) :
    comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩ =
      Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m)
        (Bialgebra.comulAlgHom R (ZModCoord R m) a) :=
  mkAlgHom_left _ _ _

@[simp]
private lemma comulAlgHom_gen :
    comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ =
      genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m + cocycleTensor₂ R m :=
  mkAlgHom_gen _ _

private lemma cocycleTensor_counit_left :
    Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
      (AlgHom.id R (ZModCoord R m)) (cocycleTensor R m) = 0 := by
  simp only [cocycleTensor, map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
    id_eq]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases ha : a = 0
  · subst ha; simp
  · have hcou : Bialgebra.counitAlgHom R (ZModCoord R m)
        (ConstantGroup.delta R (ZModGroup m) (Multiplicative.ofAdd a)) = 0 := by
      rw [Bialgebra.counitAlgHom_apply, ConstantGroup.counit_apply,
        ConstantGroup.functionAlgEquiv_delta, Pi.single_apply]
      have hne : (1 : ZModGroup m) ≠ Multiplicative.ofAdd a :=
        fun h ↦ ha (congrArg Multiplicative.toAdd h).symm
      simp [hne]
    simp [hcou]

private lemma cocycleTensor_counit_right :
    Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
      (Bialgebra.counitAlgHom R (ZModCoord R m)) (cocycleTensor R m) = 0 := by
  simp only [cocycleTensor, map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
    id_eq]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b = 0
  · subst hb; simp
  · have hcou : Bialgebra.counitAlgHom R (ZModCoord R m)
        (ConstantGroup.delta R (ZModGroup m) (Multiplicative.ofAdd b)) = 0 := by
      rw [Bialgebra.counitAlgHom_apply, ConstantGroup.counit_apply,
        ConstantGroup.functionAlgEquiv_delta, Pi.single_apply]
      have hne : (1 : ZModGroup m) ≠ Multiplicative.ofAdd b :=
        fun h ↦ hb (congrArg Multiplicative.toAdd h).symm
      simp [hne]
    simp [hcou]

private lemma cocycleTensor_comm :
    (Algebra.TensorProduct.comm R (ZModCoord R m) (ZModCoord R m)).toAlgHom (cocycleTensor R m) =
      cocycleTensor R m := by
  refine zmodCoord_tensor_ext fun g h ↦ ?_
  have hcomp : (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
      (ConstantGroup.eval R (ZModGroup m) h)).comp
      (Algebra.TensorProduct.comm R (ZModCoord R m) (ZModCoord R m)).toAlgHom =
      Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
        (ConstantGroup.eval R (ZModGroup m) g) := by
    apply Algebra.TensorProduct.ext'
    intro x y; simp [mul_comm]
  calc Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
        (ConstantGroup.eval R (ZModGroup m) h)
        ((Algebra.TensorProduct.comm R (ZModCoord R m) (ZModCoord R m)).toAlgHom
          (cocycleTensor R m))
      = Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
          (ConstantGroup.eval R (ZModGroup m) g) (cocycleTensor R m) :=
        AlgHom.congr_fun hcomp (cocycleTensor R m)
    _ = zmodCarryCocycle R m h.toAdd g.toAdd := productMap_eval_cocycleTensor R m h.toAdd g.toAdd
    _ = zmodCarryCocycle R m g.toAdd h.toAdd := zmodCarryCocycle_comm R m h.toAdd g.toAdd
    _ = _ := (productMap_eval_cocycleTensor R m g.toAdd h.toAdd).symm

private lemma cocycleTensor_coassoc :
    (Algebra.TensorProduct.assoc R R R (ZModCoord R m) (ZModCoord R m) (ZModCoord R m)).toAlgHom
        (cocycleTensor R m ⊗ₜ[R] (1 : ZModCoord R m)) +
      (Algebra.TensorProduct.assoc R R R (ZModCoord R m) (ZModCoord R m)
          (ZModCoord R m)).toAlgHom
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (ZModCoord R m))
          (AlgHom.id R (ZModCoord R m)) (cocycleTensor R m)) =
      (1 : ZModCoord R m) ⊗ₜ[R] cocycleTensor R m +
        Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
          (Bialgebra.comulAlgHom R (ZModCoord R m)) (cocycleTensor R m) := by
  refine zmodCoord_triple_ext fun g h k ↦ ?_
  have hassoc : ∀ (f₁ f₂ f₃ : ZModCoord R m →ₐ[R] R)
      (w : (ZModCoord R m ⊗[R] ZModCoord R m) ⊗[R] ZModCoord R m),
      Algebra.TensorProduct.productMap f₁ (Algebra.TensorProduct.productMap f₂ f₃)
        ((Algebra.TensorProduct.assoc R R R (ZModCoord R m) (ZModCoord R m)
          (ZModCoord R m)).toAlgHom w) =
      Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f₁ f₂) f₃ w := by
    intro f₁ f₂ f₃ w
    have hAlg : (Algebra.TensorProduct.productMap f₁
        (Algebra.TensorProduct.productMap f₂ f₃)).comp
        (Algebra.TensorProduct.assoc R R R (ZModCoord R m) (ZModCoord R m)
          (ZModCoord R m)).toAlgHom =
        Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f₁ f₂) f₃ := by
      apply Algebra.TensorProduct.ext'
      intro z c
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_assoc]
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    exact AlgHom.congr_fun hAlg w
  have hmapL : ∀ (f₁ : ZModCoord R m ⊗[R] ZModCoord R m →ₐ[R] R)
      (f₂ : ZModCoord R m →ₐ[R] R) (φ₁ : ZModCoord R m →ₐ[R] ZModCoord R m ⊗[R] ZModCoord R m)
      (φ₂ : ZModCoord R m →ₐ[R] ZModCoord R m) (z : ZModCoord R m ⊗[R] ZModCoord R m),
      Algebra.TensorProduct.productMap f₁ f₂ (Algebra.TensorProduct.map φ₁ φ₂ z) =
        Algebra.TensorProduct.productMap (f₁.comp φ₁) (f₂.comp φ₂) z := by
    intro f₁ f₂ φ₁ φ₂ z
    have hAlg : (Algebra.TensorProduct.productMap f₁ f₂).comp
        (Algebra.TensorProduct.map φ₁ φ₂) =
        Algebra.TensorProduct.productMap (f₁.comp φ₁) (f₂.comp φ₂) := by
      apply Algebra.TensorProduct.ext'; intro a b; simp
    exact AlgHom.congr_fun hAlg z
  have hmapR : ∀ (f₁ : ZModCoord R m →ₐ[R] R)
      (f₂ : ZModCoord R m ⊗[R] ZModCoord R m →ₐ[R] R) (φ₁ : ZModCoord R m →ₐ[R] ZModCoord R m)
      (φ₂ : ZModCoord R m →ₐ[R] ZModCoord R m ⊗[R] ZModCoord R m)
      (z : ZModCoord R m ⊗[R] ZModCoord R m),
      Algebra.TensorProduct.productMap f₁ f₂ (Algebra.TensorProduct.map φ₁ φ₂ z) =
        Algebra.TensorProduct.productMap (f₁.comp φ₁) (f₂.comp φ₂) z := by
    intro f₁ f₂ φ₁ φ₂ z
    have hAlg : (Algebra.TensorProduct.productMap f₁ f₂).comp
        (Algebra.TensorProduct.map φ₁ φ₂) =
        Algebra.TensorProduct.productMap (f₁.comp φ₁) (f₂.comp φ₂) := by
      apply Algebra.TensorProduct.ext'; intro a b; simp
    exact AlgHom.congr_fun hAlg z
  have hc1 : (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) g)
      (ConstantGroup.eval R (ZModGroup m) h)).comp
      (Bialgebra.comulAlgHom R (ZModCoord R m)) =
      ConstantGroup.eval R (ZModGroup m) (g * h) := by
    ext x; exact productMap_eval_comul R m x
  have hc2 : (Algebra.TensorProduct.productMap (ConstantGroup.eval R (ZModGroup m) h)
      (ConstantGroup.eval R (ZModGroup m) k)).comp
      (Bialgebra.comulAlgHom R (ZModCoord R m)) =
      ConstantGroup.eval R (ZModGroup m) (h * k) := by
    ext x; exact productMap_eval_comul R m x
  rw [map_add, map_add,
    hassoc (ConstantGroup.eval R (ZModGroup m) g) (ConstantGroup.eval R (ZModGroup m) h)
      (ConstantGroup.eval R (ZModGroup m) k) _,
    hassoc (ConstantGroup.eval R (ZModGroup m) g) (ConstantGroup.eval R (ZModGroup m) h)
      (ConstantGroup.eval R (ZModGroup m) k) _,
    hmapL _ _ _ _ (cocycleTensor R m), hmapR _ _ _ _ (cocycleTensor R m),
    AlgHom.comp_id, AlgHom.comp_id, hc1, hc2]
  simp only [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul]
  rw [show g = Multiplicative.ofAdd g.toAdd from rfl,
    show h = Multiplicative.ofAdd h.toAdd from rfl,
    show k = Multiplicative.ofAdd k.toAdd from rfl,
    show Multiplicative.ofAdd g.toAdd * Multiplicative.ofAdd h.toAdd =
      Multiplicative.ofAdd (g.toAdd + h.toAdd) from rfl,
    show Multiplicative.ofAdd h.toAdd * Multiplicative.ofAdd k.toAdd =
      Multiplicative.ofAdd (h.toAdd + k.toAdd) from rfl,
    productMap_eval_cocycleTensor, productMap_eval_cocycleTensor,
    productMap_eval_cocycleTensor, productMap_eval_cocycleTensor]
  exact zmodCarryCocycle_cocycle R g.toAdd h.toAdd k.toAdd

private lemma assoc_map_includeCoord
    (w : (ZModCoord R m ⊗[R] ZModCoord R m) ⊗[R] ZModCoord R m) :
    (Algebra.TensorProduct.assoc R R R (ZModVecExt R m) (ZModVecExt R m)
        (ZModVecExt R m)).toAlgHom
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m))
        (includeCoordAlgHom R m) w) =
    Algebra.TensorProduct.map (includeCoordAlgHom R m)
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m))
      ((Algebra.TensorProduct.assoc R R R (ZModCoord R m) (ZModCoord R m)
          (ZModCoord R m)).toAlgHom w) := by
  induction w using TensorProduct.inductionOn with
  | tmul xy z =>
    induction xy using TensorProduct.inductionOn with
    | tmul x y => simp
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
      rw [hu, hv]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

private lemma map_comul_id_includeCoord (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    Algebra.TensorProduct.map (comulAlgHom R m) (AlgHom.id R (ZModVecExt R m))
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
    Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m))
      (includeCoordAlgHom R m)
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (ZModCoord R m))
        (AlgHom.id R (ZModCoord R m)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    change comulAlgHom R m ⟨u ⊗ₜ[R] 1⟩ ⊗ₜ[R] includeCoordAlgHom R m v = _
    rw [comulAlgHom_left]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma map_id_comul_includeCoord (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (comulAlgHom R m)
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
    Algebra.TensorProduct.map (includeCoordAlgHom R m)
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m))
      (Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
        (Bialgebra.comulAlgHom R (ZModCoord R m)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    change includeCoordAlgHom R m u ⊗ₜ[R] comulAlgHom R m ⟨v ⊗ₜ[R] 1⟩ = _
    rw [comulAlgHom_left]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

instance instBialgebra : Bialgebra R (ZModVecExt R m) :=
  Bialgebra.ofAlgHom (comulAlgHom R m) (counitAlgHom R m)
    (by
      apply algHom_ext
      · intro a
        change (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom
            (Algebra.TensorProduct.map (comulAlgHom R m) (AlgHom.id R (ZModVecExt R m))
              (comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩)) =
          Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (comulAlgHom R m)
            (comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩)
        rw [comulAlgHom_left, map_comul_id_includeCoord, assoc_map_includeCoord,
          map_id_comul_includeCoord]
        congr 1
        exact congrArg (fun f : ZModCoord R m →ₗ[R] _ ↦ f a) (Coalgebra.coassoc (R := R))
      · change (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom
            (Algebra.TensorProduct.map (comulAlgHom R m) (AlgHom.id R (ZModVecExt R m))
              (comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩)) =
          Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (comulAlgHom R m)
            (comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩)
        rw [comulAlgHom_gen]
        let ι₁ := includeCoordAlgHom R m
        let ι₃ := Algebra.TensorProduct.map ι₁ (Algebra.TensorProduct.map ι₁ ι₁)
        have hLcc : Algebra.TensorProduct.assoc R R R (ZModVecExt R m) (ZModVecExt R m)
            (ZModVecExt R m) (cocycleTensor₂ R m ⊗ₜ[R] (1 : ZModVecExt R m)) =
            ι₃ ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom
              (cocycleTensor R m ⊗ₜ[R] (1 : ZModCoord R m))) := by
          rw [cocycleTensor₂, ← map_one ι₁, ← Algebra.TensorProduct.map_tmul]
          exact assoc_map_includeCoord R m (cocycleTensor R m ⊗ₜ[R] 1)
        have hLmap : Algebra.TensorProduct.assoc R R R (ZModVecExt R m) (ZModVecExt R m)
            (ZModVecExt R m) (Algebra.TensorProduct.map (comulAlgHom R m)
              (AlgHom.id R (ZModVecExt R m)) (cocycleTensor₂ R m)) =
            ι₃ ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom
              (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (ZModCoord R m))
                (AlgHom.id R (ZModCoord R m)) (cocycleTensor R m))) := by
          rw [cocycleTensor₂, map_comul_id_includeCoord]; exact assoc_map_includeCoord R m _
        have hRcc : (1 : ZModVecExt R m) ⊗ₜ[R] cocycleTensor₂ R m =
            ι₃ ((1 : ZModCoord R m) ⊗ₜ[R] cocycleTensor R m) := by
          rw [cocycleTensor₂, ← map_one ι₁, ← Algebra.TensorProduct.map_tmul]
        have hRmap : Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (comulAlgHom R m)
            (cocycleTensor₂ R m) = ι₃ (Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
              (Bialgebra.comulAlgHom R (ZModCoord R m)) (cocycleTensor R m)) := by
          rw [cocycleTensor₂, map_id_comul_includeCoord]
        have hgen_comul : comulAlgHom R m (genElem R m) =
            genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m + cocycleTensor₂ R m := comulAlgHom_gen R m
        have h11 : (1 : ZModVecExt R m ⊗[R] ZModVecExt R m) = 1 ⊗ₜ[R] 1 :=
          Algebra.TensorProduct.one_def
        simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one, h11,
          hgen_comul, TensorProduct.add_tmul, TensorProduct.tmul_add, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul]
        rw [hLcc, hLmap, hRcc, hRmap]
        have hcc_eq := congrArg ι₃ (cocycleTensor_coassoc R m)
        rw [map_add ι₃, map_add ι₃] at hcc_eq
        linear_combination hcc_eq)
    (by
      apply algHom_ext
      · intro a
        change Algebra.TensorProduct.map (counitAlgHom R m) (AlgHom.id R (ZModVecExt R m))
            (comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩) =
          (Algebra.TensorProduct.lid R (ZModVecExt R m)).symm ⟨a ⊗ₜ[R] 1⟩
        rw [comulAlgHom_left]
        have h1 : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
            Algebra.TensorProduct.map (counitAlgHom R m) (AlgHom.id R (ZModVecExt R m))
              (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
            (Algebra.TensorProduct.lid R (ZModVecExt R m)).symm (includeCoordAlgHom R m
              ((Algebra.TensorProduct.lid R (ZModCoord R m))
                (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
                  (AlgHom.id R (ZModCoord R m)) z))) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
              includeCoordAlgHom_apply, counitAlgHom_left, Algebra.TensorProduct.lid_tmul,
              map_smul, Algebra.TensorProduct.lid_symm_apply]
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [h1 (Bialgebra.comulAlgHom R (ZModCoord R m) a)]
        have hco : (Algebra.TensorProduct.lid R (ZModCoord R m)).toLinearMap.comp
            (LinearMap.rTensor (ZModCoord R m) (Coalgebra.counit (R := R)) ∘ₗ
              Coalgebra.comul) = LinearMap.id := by
          rw [Coalgebra.rTensor_counit_comp_comul]; ext x; simp
        have hco' : (Algebra.TensorProduct.lid R (ZModCoord R m))
            (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
              (AlgHom.id R (ZModCoord R m)) (Bialgebra.comulAlgHom R (ZModCoord R m) a)) = a :=
          congrArg (fun f : ZModCoord R m →ₗ[R] ZModCoord R m ↦ f a) hco
        rw [hco']; rfl
      · change Algebra.TensorProduct.map (counitAlgHom R m) (AlgHom.id R (ZModVecExt R m))
            (comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩) =
          (Algebra.TensorProduct.lid R (ZModVecExt R m)).symm
            ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩
        rw [comulAlgHom_gen]
        have hcc : Algebra.TensorProduct.map (counitAlgHom R m) (AlgHom.id R (ZModVecExt R m))
            (cocycleTensor₂ R m) = 0 := by
          have h : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
              Algebra.TensorProduct.map (counitAlgHom R m) (AlgHom.id R (ZModVecExt R m))
                (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
              Algebra.TensorProduct.map (AlgHom.id R R) (includeCoordAlgHom R m)
                (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
                  (AlgHom.id R (ZModCoord R m)) z) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul u v => simp
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [cocycleTensor₂, h (cocycleTensor R m), cocycleTensor_counit_left, map_zero]
        simp [genElem, hcc])
    (by
      apply algHom_ext
      · intro a
        change Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (counitAlgHom R m)
            (comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩) =
          (Algebra.TensorProduct.rid R R (ZModVecExt R m)).symm ⟨a ⊗ₜ[R] 1⟩
        rw [comulAlgHom_left]
        have h1 : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
            Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (counitAlgHom R m)
              (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
            (Algebra.TensorProduct.rid R R (ZModVecExt R m)).symm (includeCoordAlgHom R m
              ((Algebra.TensorProduct.rid R R (ZModCoord R m))
                (Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
                  (Bialgebra.counitAlgHom R (ZModCoord R m)) z))) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
              includeCoordAlgHom_apply, counitAlgHom_left, Algebra.TensorProduct.rid_tmul,
              map_smul, Algebra.TensorProduct.rid_symm_apply]
            rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [h1 (Bialgebra.comulAlgHom R (ZModCoord R m) a)]
        have hco : (Algebra.TensorProduct.rid R R (ZModCoord R m)).toLinearMap.comp
            (LinearMap.lTensor (ZModCoord R m) (Coalgebra.counit (R := R)) ∘ₗ
              Coalgebra.comul) = LinearMap.id := by
          rw [Coalgebra.lTensor_counit_comp_comul]; ext x; simp
        have hco' : (Algebra.TensorProduct.rid R R (ZModCoord R m))
            (Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
              (Bialgebra.counitAlgHom R (ZModCoord R m))
              (Bialgebra.comulAlgHom R (ZModCoord R m) a)) = a :=
          congrArg (fun f : ZModCoord R m →ₗ[R] ZModCoord R m ↦ f a) hco
        rw [hco']; rfl
      · change Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (counitAlgHom R m)
            (comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩) =
          (Algebra.TensorProduct.rid R R (ZModVecExt R m)).symm
            ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩
        rw [comulAlgHom_gen]
        have hcc : Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (counitAlgHom R m)
            (cocycleTensor₂ R m) = 0 := by
          have h : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
              Algebra.TensorProduct.map (AlgHom.id R (ZModVecExt R m)) (counitAlgHom R m)
                (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
              Algebra.TensorProduct.map (includeCoordAlgHom R m) (AlgHom.id R R)
                (Algebra.TensorProduct.map (AlgHom.id R (ZModCoord R m))
                  (Bialgebra.counitAlgHom R (ZModCoord R m)) z) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul u v => simp
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [cocycleTensor₂, h (cocycleTensor R m), cocycleTensor_counit_right, map_zero]
        simp [genElem, hcc])

@[simp]
private lemma bialgebra_counitAlgHom_eq :
    Bialgebra.counitAlgHom R (ZModVecExt R m) = counitAlgHom R m := rfl

@[simp]
private lemma bialgebra_comulAlgHom_eq :
    Bialgebra.comulAlgHom R (ZModVecExt R m) = comulAlgHom R m := rfl

private lemma comm_map_includeCoord (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    (Algebra.TensorProduct.comm R (ZModVecExt R m) (ZModVecExt R m)).toAlgHom
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
    Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m)
      ((Algebra.TensorProduct.comm R (ZModCoord R m) (ZModCoord R m)).toAlgHom z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

instance instIsCocomm : Coalgebra.IsCocomm R (ZModVecExt R m) where
  comm_comp_comul := by
    have hAlg : (Algebra.TensorProduct.comm R (ZModVecExt R m) (ZModVecExt R m)).toAlgHom.comp
        (Bialgebra.comulAlgHom R (ZModVecExt R m)) =
        Bialgebra.comulAlgHom R (ZModVecExt R m) := by
      apply algHom_ext
      · intro a
        simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, comulAlgHom_left]
        rw [comm_map_includeCoord]
        congr 1
        exact Coalgebra.comm_comul R (a := a)
      · simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, comulAlgHom_gen]
        have hcomm : (Algebra.TensorProduct.comm R (ZModVecExt R m) (ZModVecExt R m)).toAlgHom
            (cocycleTensor₂ R m) = cocycleTensor₂ R m := by
          rw [cocycleTensor₂, comm_map_includeCoord, cocycleTensor_comm]
        rw [map_add, map_add, hcomm]
        change Algebra.TensorProduct.comm R (ZModVecExt R m) (ZModVecExt R m)
            (genElem R m ⊗ₜ[R] 1) +
            Algebra.TensorProduct.comm R (ZModVecExt R m) (ZModVecExt R m)
              (1 ⊗ₜ[R] genElem R m) +
            cocycleTensor₂ R m =
          genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m + cocycleTensor₂ R m
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
          add_comm (1 ⊗ₜ[R] genElem R m)]
    exact congrArg AlgHom.toLinearMap hAlg

/-- Augmentation-weighted carry-cocycle sum `∑ c(a, -a) δ_a` for the antipode of `ZModVecExt`. -/
def negCocycleElem : ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) :=
  ∑ a : ZMod m, zmodCarryCocycle R m a (-a) •
    ConstantGroup.delta R (ZModGroup m) (Multiplicative.ofAdd a)

/-- Antipode algebra homomorphism on `ZModVecExt R m`. -/
def antipodeAlgHom : ZModVecExt R m →ₐ[R] ZModVecExt R m :=
  mkAlgHom ((includeCoordAlgHom R m).comp
      (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom)
    (-genElem R m - includeCoordAlgHom R m (negCocycleElem R m))

private lemma antipodeAlgHom_left (a : ZModCoord R m) :
    antipodeAlgHom R m (includeCoordAlgHom R m a) =
      includeCoordAlgHom R m
        ((TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom a) := by
  rw [includeCoordAlgHom_apply]; exact mkAlgHom_left _ _ _

private lemma eval_comp_coordAntipode (g : ZModGroup m) :
    (ConstantGroup.eval R (ZModGroup m) g).comp
        (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom =
      ConstantGroup.eval R (ZModGroup m) g⁻¹ := by
  ext a
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    TauCeti.HopfAlgebra.antipodeBialgHom_apply, ConstantGroup.eval_apply,
    ConstantGroup.antipode_apply]

private lemma eval_negCocycleElem (g : ZModGroup m) :
    ConstantGroup.eval R (ZModGroup m) g (negCocycleElem R m) =
      zmodCarryCocycle R m g.toAdd (-g.toAdd) := by
  simp only [negCocycleElem, map_sum, map_smul, ConstantGroup.eval_apply,
    ConstantGroup.functionAlgEquiv_delta, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single g.toAdd]
  · simp
  · intro x _ hxg
    have hne : g ≠ Multiplicative.ofAdd x := fun h ↦ hxg (congrArg Multiplicative.toAdd h).symm
    simp [hne]
  · intro hg; exact absurd (Finset.mem_univ _) hg

private lemma lift_coordAntipode_left :
    Algebra.TensorProduct.productMap
        (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom
        (AlgHom.id R (ZModCoord R m)) (cocycleTensor R m) =
      negCocycleElem R m := by
  apply (ConstantGroup.functionAlgEquiv R (ZModGroup m)).injective
  ext g
  rw [← ConstantGroup.eval_apply, ← ConstantGroup.eval_apply, eval_negCocycleElem]
  have hcomp : ∀ x : ZModCoord R m ⊗[R] ZModCoord R m,
      (ConstantGroup.eval R (ZModGroup m) g)
        (Algebra.TensorProduct.productMap
          (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom
          (AlgHom.id R (ZModCoord R m)) x) =
      Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) g⁻¹) (ConstantGroup.eval R (ZModGroup m) g) x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_id, id_eq, map_mul]
      rw [← AlgHom.comp_apply (ConstantGroup.eval R (ZModGroup m) g), eval_comp_coordAntipode]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  rw [hcomp (cocycleTensor R m),
    show g⁻¹ = Multiplicative.ofAdd (-g.toAdd) from rfl,
    show g = Multiplicative.ofAdd g.toAdd from rfl,
    productMap_eval_cocycleTensor, zmodCarryCocycle_comm]
  rfl

private lemma lift_coordAntipode_right :
    Algebra.TensorProduct.productMap
        (AlgHom.id R (ZModCoord R m))
        (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom
        (cocycleTensor R m) =
      negCocycleElem R m := by
  apply (ConstantGroup.functionAlgEquiv R (ZModGroup m)).injective
  ext g
  rw [← ConstantGroup.eval_apply, ← ConstantGroup.eval_apply, eval_negCocycleElem]
  have hcomp : ∀ x : ZModCoord R m ⊗[R] ZModCoord R m,
      (ConstantGroup.eval R (ZModGroup m) g)
        (Algebra.TensorProduct.productMap
          (AlgHom.id R (ZModCoord R m))
          (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom x) =
      Algebra.TensorProduct.productMap
        (ConstantGroup.eval R (ZModGroup m) g) (ConstantGroup.eval R (ZModGroup m) g⁻¹) x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_id, id_eq, map_mul]
      rw [← AlgHom.comp_apply (ConstantGroup.eval R (ZModGroup m) g), eval_comp_coordAntipode]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  rw [hcomp (cocycleTensor R m),
    show g⁻¹ = Multiplicative.ofAdd (-g.toAdd) from rfl,
    show g = Multiplicative.ofAdd g.toAdd from rfl,
    productMap_eval_cocycleTensor]
  rfl

private lemma map_map_includeCoord {B₁ B₂ : Type*} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂]
    (f₁ : ZModVecExt R m →ₐ[R] B₁) (f₂ : ZModVecExt R m →ₐ[R] B₂)
    (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    Algebra.TensorProduct.map f₁ f₂
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
    Algebra.TensorProduct.map (f₁.comp (includeCoordAlgHom R m))
      (f₂.comp (includeCoordAlgHom R m)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma lift_map_includeCoord {B : Type*} [CommRing B] [Algebra R B]
    (f₁ f₂ : ZModVecExt R m →ₐ[R] B) (hcomm : ∀ x y, Commute (f₁ x) (f₂ y))
    (z : ZModCoord R m ⊗[R] ZModCoord R m) :
    Algebra.TensorProduct.lift f₁ f₂ hcomm
      (Algebra.TensorProduct.map (includeCoordAlgHom R m) (includeCoordAlgHom R m) z) =
    Algebra.TensorProduct.lift (f₁.comp (includeCoordAlgHom R m))
      (f₂.comp (includeCoordAlgHom R m)) (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [Algebra.TensorProduct.map_tmul]
    exact (Algebra.TensorProduct.lift_tmul f₁ f₂ hcomm _ _).trans
      (Algebra.TensorProduct.lift_tmul (f₁.comp (includeCoordAlgHom R m))
        (f₂.comp (includeCoordAlgHom R m)) (fun _ _ ↦ Commute.all _ _) _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

instance instHopfAlgebra : HopfAlgebra R (ZModVecExt R m) :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom R m)
    (by
      apply algHom_ext
      · intro a
        simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, bialgebra_counitAlgHom_eq,
          comulAlgHom_left, counitAlgHom_left]
        refine (lift_map_includeCoord R m (antipodeAlgHom R m) (AlgHom.id R (ZModVecExt R m))
          _ _).trans ?_
        have hmul : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
            Algebra.TensorProduct.lift ((antipodeAlgHom R m).comp (includeCoordAlgHom R m))
              ((AlgHom.id R (ZModVecExt R m)).comp (includeCoordAlgHom R m))
              (fun _ _ ↦ Commute.all _ _) z =
            includeCoordAlgHom R m (LinearMap.mul' R (ZModCoord R m)
              ((HopfAlgebra.antipode R).rTensor (ZModCoord R m) z)) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.coe_id, id_eq,
              antipodeAlgHom_left, BialgHom.coe_toAlgHom,
              TauCeti.HopfAlgebra.antipodeBialgHom_apply, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply, map_mul]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hmul, Bialgebra.comulAlgHom_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply,
          AlgHom.commutes]
        rfl
      · simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, bialgebra_counitAlgHom_eq,
          comulAlgHom_gen, counitAlgHom_gen, map_zero]
        have hcc : Algebra.TensorProduct.lift (antipodeAlgHom R m) (AlgHom.id R (ZModVecExt R m))
            (fun _ _ ↦ Commute.all _ _) (cocycleTensor₂ R m) =
            includeCoordAlgHom R m (negCocycleElem R m) := by
          rw [cocycleTensor₂, lift_map_includeCoord]
          have hmul : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
              Algebra.TensorProduct.lift ((antipodeAlgHom R m).comp (includeCoordAlgHom R m))
                ((AlgHom.id R (ZModVecExt R m)).comp (includeCoordAlgHom R m))
                (fun _ _ ↦ Commute.all _ _) z =
              includeCoordAlgHom R m (Algebra.TensorProduct.productMap
                (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom
                (AlgHom.id R (ZModCoord R m)) z) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul u v =>
              simp only [Algebra.TensorProduct.lift_tmul,
                Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, AlgHom.coe_id,
                id_eq, antipodeAlgHom_left, map_mul]
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [hmul, lift_coordAntipode_left]
        have hSgen : antipodeAlgHom R m (genElem R m) =
            -genElem R m - includeCoordAlgHom R m (negCocycleElem R m) :=
          mkAlgHom_gen _ _
        change Algebra.TensorProduct.lift (antipodeAlgHom R m) (AlgHom.id R (ZModVecExt R m))
            (fun _ _ ↦ Commute.all _ _) (genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m +
              cocycleTensor₂ R m) = 0
        rw [map_add, map_add, hcc]
        change antipodeAlgHom R m (genElem R m) * 1 + antipodeAlgHom R m 1 * genElem R m +
          includeCoordAlgHom R m (negCocycleElem R m) = 0
        rw [map_one, mul_one, one_mul, hSgen]; abel)
    (by
      apply algHom_ext
      · intro a
        simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, bialgebra_counitAlgHom_eq,
          comulAlgHom_left, counitAlgHom_left]
        refine (lift_map_includeCoord R m (AlgHom.id R (ZModVecExt R m)) (antipodeAlgHom R m)
          _ _).trans ?_
        have hmul : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
            Algebra.TensorProduct.lift
              ((AlgHom.id R (ZModVecExt R m)).comp (includeCoordAlgHom R m))
              ((antipodeAlgHom R m).comp (includeCoordAlgHom R m))
              (fun _ _ ↦ Commute.all _ _) z =
            includeCoordAlgHom R m (LinearMap.mul' R (ZModCoord R m)
              ((HopfAlgebra.antipode R).lTensor (ZModCoord R m) z)) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.coe_id, id_eq,
              antipodeAlgHom_left, BialgHom.coe_toAlgHom,
              TauCeti.HopfAlgebra.antipodeBialgHom_apply, LinearMap.lTensor_tmul,
              LinearMap.mul'_apply, map_mul]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hmul, Bialgebra.comulAlgHom_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply,
          AlgHom.commutes]
        rfl
      · simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, bialgebra_counitAlgHom_eq,
          comulAlgHom_gen, counitAlgHom_gen, map_zero]
        have hcc : Algebra.TensorProduct.lift (AlgHom.id R (ZModVecExt R m)) (antipodeAlgHom R m)
            (fun _ _ ↦ Commute.all _ _) (cocycleTensor₂ R m) =
            includeCoordAlgHom R m (negCocycleElem R m) := by
          rw [cocycleTensor₂, lift_map_includeCoord]
          have hmul : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
              Algebra.TensorProduct.lift
                ((AlgHom.id R (ZModVecExt R m)).comp (includeCoordAlgHom R m))
                ((antipodeAlgHom R m).comp (includeCoordAlgHom R m))
                (fun _ _ ↦ Commute.all _ _) z =
              includeCoordAlgHom R m (Algebra.TensorProduct.productMap
                (AlgHom.id R (ZModCoord R m))
                (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := ZModCoord R m)).toAlgHom
                  z) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul u v =>
              simp only [Algebra.TensorProduct.lift_tmul,
                Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, AlgHom.coe_id,
                id_eq, antipodeAlgHom_left, map_mul]
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [hmul, lift_coordAntipode_right]
        have hSgen : antipodeAlgHom R m (genElem R m) =
            -genElem R m - includeCoordAlgHom R m (negCocycleElem R m) :=
          mkAlgHom_gen _ _
        change Algebra.TensorProduct.lift (AlgHom.id R (ZModVecExt R m)) (antipodeAlgHom R m)
            (fun _ _ ↦ Commute.all _ _) (genElem R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] genElem R m +
              cocycleTensor₂ R m) = 0
        rw [map_add, map_add, hcc]
        change (AlgHom.id R (ZModVecExt R m)) (genElem R m) * antipodeAlgHom R m 1 +
          (AlgHom.id R (ZModVecExt R m)) 1 * antipodeAlgHom R m (genElem R m) +
          includeCoordAlgHom R m (negCocycleElem R m) = 0
        simp only [AlgHom.coe_id, id_eq, map_one, mul_one, one_mul, hSgen]; abel)

private def inclBialgHom : ZModCoord R m →ₐc[R] ZModVecExt R m :=
  BialgHom.ofAlgHom (includeCoordAlgHom R m)
    (by ext a; exact counitAlgHom_left R m a)
    (by ext a; exact (comulAlgHom_left R m a).symm)

private def projAlgHom : ZModVecExt R m →ₐ[R] VectorGroupHopf R R :=
  mkAlgHom ((Algebra.ofId R (VectorGroupHopf R R)).comp (Bialgebra.counitAlgHom R (ZModCoord R m)))
    (SymmetricAlgebra.ι R R 1)

private def projBialgHom : ZModVecExt R m →ₐc[R] VectorGroupHopf R R :=
  BialgHom.ofAlgHom (projAlgHom R m)
    (by
      apply algHom_ext
      · intro a
        simp only [AlgHom.comp_apply, bialgebra_counitAlgHom_eq]
        simp [projAlgHom]
      · simp only [AlgHom.comp_apply, bialgebra_counitAlgHom_eq]
        simp [projAlgHom, SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι])
    (by
      apply algHom_ext
      · intro a
        simp only [AlgHom.comp_apply, bialgebra_comulAlgHom_eq, comulAlgHom_left]
        rw [map_map_includeCoord]
        have hcomp : (projAlgHom R m).comp (includeCoordAlgHom R m) =
            (Algebra.ofId R (VectorGroupHopf R R)).comp
              (Bialgebra.counitAlgHom R (ZModCoord R m)) := by ext u; simp [projAlgHom]
        have hco : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
            Algebra.TensorProduct.map ((Algebra.ofId R (VectorGroupHopf R R)).comp
                (Bialgebra.counitAlgHom R (ZModCoord R m)))
              ((Algebra.ofId R (VectorGroupHopf R R)).comp
                (Bialgebra.counitAlgHom R (ZModCoord R m))) z =
            Algebra.TensorProduct.map (Algebra.ofId R (VectorGroupHopf R R))
              (Algebra.ofId R (VectorGroupHopf R R))
              (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
                (AlgHom.id R R)
                (LinearMap.lTensor (ZModCoord R m) (Coalgebra.counit (R := R)) z)) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul u v => simp
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hcomp, hco, Bialgebra.comulAlgHom_apply]
        have hc := congrArg (fun f : ZModCoord R m →ₗ[R] (ZModCoord R m ⊗[R] R) ↦ f a)
          (Coalgebra.lTensor_counit_comp_comul (R := R) (A := ZModCoord R m))
        change Algebra.TensorProduct.map (Algebra.ofId R (VectorGroupHopf R R))
            (Algebra.ofId R (VectorGroupHopf R R))
            (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m)) (AlgHom.id R R)
              ((LinearMap.lTensor (ZModCoord R m) Coalgebra.counit ∘ₗ Coalgebra.comul) a)) = _
        rw [hc]
        change Algebra.TensorProduct.map (Algebra.ofId R (VectorGroupHopf R R))
            (Algebra.ofId R (VectorGroupHopf R R))
            (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m)) (AlgHom.id R R)
              (a ⊗ₜ[R] (1 : R))) = _
        simp only [Algebra.TensorProduct.map_tmul, map_one, Algebra.ofId_apply,
          Algebra.algebraMap_eq_smul_one]
        have hp : projAlgHom R m ⟨a ⊗ₜ[R] 1⟩ =
            (Bialgebra.counitAlgHom R (ZModCoord R m) a) • (1 : VectorGroupHopf R R) := by
          simp [projAlgHom, Algebra.algebraMap_eq_smul_one]
        rw [hp, Bialgebra.comulAlgHom_apply, map_smul]
        have h1 : Coalgebra.comul (R := R) (1 : VectorGroupHopf R R) = 1 ⊗ₜ[R] 1 :=
          map_one (Bialgebra.comulAlgHom R (VectorGroupHopf R R))
        rw [h1, TensorProduct.smul_tmul']
      · change Algebra.TensorProduct.map (projAlgHom R m) (projAlgHom R m)
            (comulAlgHom R m (genElem R m)) =
          Bialgebra.comulAlgHom R (VectorGroupHopf R R) (projAlgHom R m (genElem R m))
        have hcc : Algebra.TensorProduct.map (projAlgHom R m) (projAlgHom R m)
            (cocycleTensor₂ R m) = 0 := by
          rw [cocycleTensor₂, map_map_includeCoord]
          have hcomp : (projAlgHom R m).comp (includeCoordAlgHom R m) =
              (Algebra.ofId R (VectorGroupHopf R R)).comp
                (Bialgebra.counitAlgHom R (ZModCoord R m)) := by ext u; simp [projAlgHom]
          have hmap : ∀ z : ZModCoord R m ⊗[R] ZModCoord R m,
              Algebra.TensorProduct.map ((Algebra.ofId R (VectorGroupHopf R R)).comp
                  (Bialgebra.counitAlgHom R (ZModCoord R m)))
                ((Algebra.ofId R (VectorGroupHopf R R)).comp
                  (Bialgebra.counitAlgHom R (ZModCoord R m))) z =
              Algebra.TensorProduct.map (Algebra.ofId R (VectorGroupHopf R R))
                ((Algebra.ofId R (VectorGroupHopf R R)).comp
                  (Bialgebra.counitAlgHom R (ZModCoord R m)))
                (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R (ZModCoord R m))
                  (AlgHom.id R (ZModCoord R m)) z) := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul u v => simp
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [hcomp, hmap, cocycleTensor_counit_left, map_zero]
        have hpg : projAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ =
            SymmetricAlgebra.ι R R 1 := mkAlgHom_gen _ _
        rw [show genElem R m = ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ from rfl, comulAlgHom_gen,
          map_add, map_add, hcc, add_zero, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, map_one]
        dsimp only [genElem]
        rw [hpg, Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι])

end Hopf

end ZModVecExt

/-! ### 3. The Canonical Vector Extension `E(ℤ/mℤ)` and Splitting Criterion -/

private lemma zmodVecExt_incl_injective (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    Function.Injective (ZModVecExt.inclBialgHom R m) := by
  let r : ZModVecExt R m →ₐ[R] ZModCoord R m :=
    ZModVecExt.mkAlgHom (AlgHom.id R (ZModCoord R m)) 0
  intro a b hab
  have hr := congrArg r hab
  simpa [r, ZModVecExt.inclBialgHom] using hr

private lemma zmodVecExt_proj_surjective (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    Function.Surjective (ZModVecExt.projBialgHom R m) := by
  intro s
  refine ⟨⟨1 ⊗ₜ[R] s⟩, ?_⟩
  let σ : SymmetricAlgebra R R →ₐ[R] SymmetricAlgebra R R :=
    (ZModVecExt.projBialgHom R m).toAlgHom.comp
      ((ZModVecExt.equivTensor R m).symm.toAlgHom.comp Algebra.TensorProduct.includeRight)
  have hσ : σ = AlgHom.id R (SymmetricAlgebra R R) := by
    apply SymmetricAlgebra.algHom_ext; ext1
    simp [σ, ZModVecExt.projBialgHom, ZModVecExt.projAlgHom]
  exact AlgHom.congr_fun hσ s

private lemma zmodVecExt_proj_comp_incl (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    (ZModVecExt.projBialgHom R m).toAlgHom.comp (ZModVecExt.inclBialgHom R m).toAlgHom =
      (Algebra.ofId R (VectorGroupHopf R R)).comp (Bialgebra.counitAlgHom R (ZModCoord R m)) := by
  ext a
  simp [ZModVecExt.projBialgHom, ZModVecExt.projAlgHom, ZModVecExt.inclBialgHom]

private lemma zmodVecExt_ker_proj (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    RingHom.ker (ZModVecExt.projBialgHom R m).toAlgHom.toRingHom =
      Ideal.map (ZModVecExt.inclBialgHom R m).toAlgHom.toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom R (ZModCoord R m)).toRingHom) := by
  have hsub : ∀ y : ZModVecExt R m,
      y - ((ZModVecExt.equivTensor R m).symm.toAlgHom.comp Algebra.TensorProduct.includeRight)
        (ZModVecExt.projBialgHom R m y) ∈
      Ideal.map (ZModVecExt.inclBialgHom R m).toAlgHom.toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom R (ZModCoord R m)).toRingHom) := by
    let σ : SymmetricAlgebra R R →ₐ[R] ZModVecExt R m :=
      (ZModVecExt.equivTensor R m).symm.toAlgHom.comp Algebra.TensorProduct.includeRight
    intro y
    obtain ⟨z, rfl⟩ := (ZModVecExt.equivTensor R m).symm.surjective y
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      have hp : ZModVecExt.projBialgHom R m ⟨a ⊗ₜ[R] s⟩ =
          (Bialgebra.counitAlgHom R (ZModCoord R m) a) • s := by
        have heq : (⟨a ⊗ₜ[R] s⟩ : ZModVecExt R m) =
            ZModVecExt.includeCoordAlgHom R m a * σ s := by
          ext; change a ⊗ₜ[R] s = (a ⊗ₜ[R] (1 : SymmetricAlgebra R R)) * (1 ⊗ₜ[R] s)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [heq, map_mul]
        change ZModVecExt.projAlgHom R m (ZModVecExt.includeCoordAlgHom R m a) *
            ZModVecExt.projAlgHom R m (σ s) = _
        have h1 : ZModVecExt.projAlgHom R m (ZModVecExt.includeCoordAlgHom R m a) =
            algebraMap R _ (Bialgebra.counitAlgHom R (ZModCoord R m) a) := by
          simp [ZModVecExt.projAlgHom]
        have h2 : ZModVecExt.projAlgHom R m (σ s) = s := by
          let τ : SymmetricAlgebra R R →ₐ[R] SymmetricAlgebra R R :=
            (ZModVecExt.projAlgHom R m).comp σ
          have hτ : τ = AlgHom.id R (SymmetricAlgebra R R) := by
            apply SymmetricAlgebra.algHom_ext; ext1
            simp [τ, σ, ZModVecExt.projAlgHom]
          exact AlgHom.congr_fun hτ s
        rw [h1, h2, Algebra.smul_def]
      rw [ZModVecExt.equivTensor_symm_apply, hp]
      let d : ZModCoord R m :=
        a - algebraMap R (ZModCoord R m) (Bialgebra.counitAlgHom R (ZModCoord R m) a)
      have hd : d ∈ RingHom.ker (Bialgebra.counitAlgHom R (ZModCoord R m)).toRingHom := by
        rw [RingHom.mem_ker]
        change Bialgebra.counitAlgHom R (ZModCoord R m) d = 0
        simp [d]
      have hfact : (⟨a ⊗ₜ[R] s⟩ : ZModVecExt R m) -
          σ ((Bialgebra.counitAlgHom R _) a • s) =
          (ZModVecExt.inclBialgHom R m d) * σ s := by
        ext
        change a ⊗ₜ[R] s - (1 : ZModCoord R m) ⊗ₜ[R]
            (Bialgebra.counitAlgHom R (ZModCoord R m) a • s) =
          (d ⊗ₜ[R] (1 : SymmetricAlgebra R R)) * (1 ⊗ₜ[R] s)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
          ← TensorProduct.sub_tmul]
      rw [hfact]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hd)
    | add u v hu hv =>
      have hadd : (ZModVecExt.equivTensor R m).symm (u + v) =
          (ZModVecExt.equivTensor R m).symm u + (ZModVecExt.equivTensor R m).symm v :=
        map_add _ u v
      rw [hadd, map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hu hv
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : (ZModVecExt.projBialgHom R m x : SymmetricAlgebra R R) = 0 := hx
    simpa [hx0, map_zero, sub_zero] using hsub x
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (ZModVecExt.projBialgHom R m).toAlgHom ((ZModVecExt.inclBialgHom R m).toAlgHom a) = 0
    rw [show (ZModVecExt.projBialgHom R m).toAlgHom ((ZModVecExt.inclBialgHom R m).toAlgHom a) =
      algebraMap R _ (Bialgebra.counitAlgHom R (ZModCoord R m) a) from by
      simp [ZModVecExt.projBialgHom, ZModVecExt.projAlgHom, ZModVecExt.inclBialgHom]]
    have ha0 : Bialgebra.counitAlgHom R (ZModCoord R m) a = 0 := RingHom.mem_ker.mp ha
    rw [ha0, map_zero]

/-- The explicit cocycle-twisted Hopf vector extension `E(ℤ/mℤ)` of `ℤ/mℤ` by `𝔾_a` over
`Spec(R)`. -/
def zmodVecExt (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    HopfVectorExtension R (ConstantGroup.coordinateRing R (Multiplicative (ZMod m))) R where
  H := ZModVecExt R m
  incl := ZModVecExt.inclBialgHom R m
  proj := ZModVecExt.projBialgHom R m
  incl_injective := zmodVecExt_incl_injective R m
  proj_surjective := zmodVecExt_proj_surjective R m
  proj_comp_incl := zmodVecExt_proj_comp_incl R m
  ker_proj_eq_map_aug := zmodVecExt_ker_proj R m

@[simp]
theorem zmodVecExt_H (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    (zmodVecExt R m).H = ZModVecExt R m := by
  dsimp [zmodVecExt]

/-- Whenever `1 < m`, `R` is nontrivial, and `(m : R) = 0`, the canonical vector extension
`E(ℤ/mℤ)` (`zmodVecExt R m`) does **not** split. -/
theorem not_splits_zmodVecExt (R : Type u) [CommRing R] [Nontrivial R]
    (m : ℕ) [NeZero m] (hm : 1 < m) (hm0 : (m : R) = 0) :
    ¬ (zmodVecExt R m).Splits := by
  rintro ⟨s₀, hs₀⟩
  let s : ZModVecExt R m →ₐc[R] ConstantGroup.coordinateRing R (Multiplicative (ZMod m)) := s₀
  have hs : s.comp (ZModVecExt.inclBialgHom R m) =
      BialgHom.id R (ConstantGroup.coordinateRing R (Multiplicative (ZMod m))) := hs₀
  let x₀ := ZModVecExt.genElem R m
  let f : ZMod m → R := fun a ↦
    ConstantGroup.eval R (ZModGroup m) (Multiplicative.ofAdd a) (s x₀)
  have hadd : ∀ a b : ZMod m, f (a + b) = f a + f b + zmodCarryCocycle R m a b := by
    intro a b
    have hcom := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom s) x₀
    change Algebra.TensorProduct.map s.toAlgHom s.toAlgHom
        (ZModVecExt.comulAlgHom R m x₀) =
      Bialgebra.comulAlgHom R (ZModCoord R m) (s x₀) at hcom
    have hx₀ : ZModVecExt.comulAlgHom R m x₀ =
        x₀ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x₀ + ZModVecExt.cocycleTensor₂ R m :=
      ZModVecExt.comulAlgHom_gen R m
    rw [hx₀] at hcom
    have hs_incl : ∀ c : ZModCoord R m, s.toAlgHom (ZModVecExt.includeCoordAlgHom R m c) = c :=
      fun c ↦ BialgHom.congr_fun hs c
    have hcc : Algebra.TensorProduct.map s.toAlgHom s.toAlgHom (ZModVecExt.cocycleTensor₂ R m) =
        ZModVecExt.cocycleTensor R m := by
      rw [ZModVecExt.cocycleTensor₂, ZModVecExt.map_map_includeCoord]
      have hcomp : s.toAlgHom.comp (ZModVecExt.includeCoordAlgHom R m) =
          AlgHom.id R (ZModCoord R m) := AlgHom.ext hs_incl
      rw [hcomp, Algebra.TensorProduct.map_id]
      rfl
    rw [map_add, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_one, hcc] at hcom
    have hev := congrArg (Algebra.TensorProduct.productMap
      (ConstantGroup.eval R (ZModGroup m) (Multiplicative.ofAdd a))
      (ConstantGroup.eval R (ZModGroup m) (Multiplicative.ofAdd b))) hcom
    rw [ZModVecExt.productMap_eval_comul, show Multiplicative.ofAdd a * Multiplicative.ofAdd b =
      Multiplicative.ofAdd (a + b) from rfl] at hev
    simp only [map_add, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul,
      ZModVecExt.productMap_eval_cocycleTensor] at hev
    exact hev.symm
  have hsum : ∑ k ∈ Finset.range m, (f ((k + 1 : ℕ) : ZMod m) - f (k : ZMod m)) =
      f (m : ZMod m) - f ((0 : ℕ) : ZMod m) :=
    Finset.sum_range_sub (fun k ↦ f (k : ZMod m)) m
  have hlhs : f (m : ZMod m) - f ((0 : ℕ) : ZMod m) = 0 := by
    rw [ZMod.natCast_self, Nat.cast_zero, sub_self]
  have hrhs : ∑ k ∈ Finset.range m, (f ((k + 1 : ℕ) : ZMod m) - f (k : ZMod m)) = 1 := by
    have hterm : ∀ k ∈ Finset.range m,
        f ((k + 1 : ℕ) : ZMod m) - f (k : ZMod m) =
          f 1 + zmodCarryCocycle R m (k : ZMod m) 1 := by
      intro k _
      have ha := hadd (k : ZMod m) 1
      rw [show (k : ZMod m) + 1 = ((k + 1 : ℕ) : ZMod m) by push_cast; rfl] at ha
      rw [ha]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hm0, zero_mul, zero_add]
    have hsplit : ∑ k ∈ Finset.range m, zmodCarryCocycle R m (k : ZMod m) 1 =
        (∑ k ∈ Finset.range (m - 1), zmodCarryCocycle R m (k : ZMod m) 1) +
          zmodCarryCocycle R m ((m - 1 : ℕ) : ZMod m) 1 := by
      have hmpos : 0 < m := by omega
      rw [← Finset.sum_range_succ (fun k ↦ zmodCarryCocycle R m (k : ZMod m) 1) (m - 1),
        Nat.sub_add_cancel hmpos]
    have _ : Fact (1 < m) := ⟨hm⟩
    have h1_val : (1 : ZMod m).val = 1 := ZMod.val_one m
    have hzero : ∑ k ∈ Finset.range (m - 1), zmodCarryCocycle R m (k : ZMod m) 1 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m - 1 := Finset.mem_range.mp hk
      rw [zmodCarryCocycle_eq_zero_or_one]
      have hk_val : (k : ZMod m).val = k := ZMod.val_natCast_of_lt (by omega)
      rw [hk_val, h1_val]
      split_ifs <;> [rfl; omega]
    have hone : zmodCarryCocycle R m ((m - 1 : ℕ) : ZMod m) 1 = 1 := by
      rw [zmodCarryCocycle_eq_zero_or_one]
      have hkm_val : ((m - 1 : ℕ) : ZMod m).val = m - 1 := ZMod.val_natCast_of_lt (by omega)
      rw [hkm_val, h1_val]
      split_ifs <;> [omega; rfl]
    rw [hsplit, hzero, hone, zero_add]
  rw [hrhs, hlhs] at hsum
  exact one_ne_zero hsum

/-- Whenever `(m : R)` is a unit in `R`, the canonical vector extension `E(ℤ/mℤ)`
(`zmodVecExt R m`) splits. -/
theorem splits_zmodVecExt_of_isUnit (R : Type u) [CommRing R] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : R)) :
    (zmodVecExt R m).Splits := by
  dsimp only [zmodVecExt]
  obtain ⟨u, hu⟩ := hm
  let invm : R := (u⁻¹ : Rˣ)
  have hinvm : (m : R) * invm = 1 := by rw [← hu]; exact u.mul_inv
  let f : ZMod m → R := fun a ↦ -(a.val : R) * invm
  let s₀ : ZModCoord R m :=
    (ConstantGroup.functionAlgEquiv R (ZModGroup m)).symm (fun g ↦ f g.toAdd)
  let sAlg : ZModVecExt R m →ₐ[R] ZModCoord R m :=
    ZModVecExt.mkAlgHom (AlgHom.id R (ZModCoord R m)) s₀
  have hsAlg_left :
      sAlg.comp (ZModVecExt.includeCoordAlgHom R m) = AlgHom.id R (ZModCoord R m) := by
    ext u; simp [sAlg]
  have hεs₀ : Bialgebra.counitAlgHom R (ZModCoord R m) s₀ = 0 := by
    rw [Bialgebra.counitAlgHom_apply, ConstantGroup.counit_apply, AlgEquiv.apply_symm_apply]
    simp [f]
  have hcob : ∀ a b : ZMod m, f (a + b) = f a + f b + zmodCarryCocycle R m a b := by
    intro a b
    have hnat : (a + b).val + m * ((a.val + b.val) / m) = a.val + b.val := by
      rw [ZMod.val_add, Nat.mod_add_div]
    have hcast : ((a + b).val : R) + (m : R) * (((a.val + b.val) / m : ℕ) : R) =
        (a.val : R) + (b.val : R) := by
      simpa using congrArg (Nat.cast (R := R)) hnat
    have hmul := congrArg (· * invm) hcast
    simp only [add_mul] at hmul
    have hmul' : ((a + b).val : R) * invm + zmodCarryCocycle R m a b =
        (a.val : R) * invm + (b.val : R) * invm := by
      have hm_inv : (m : R) * (((a.val + b.val) / m : ℕ) : R) * invm =
          zmodCarryCocycle R m a b := by
        rw [mul_right_comm, hinvm, one_mul]; rfl
      simpa [hm_inv] using hmul
    dsimp only [f]
    linear_combination -hmul'
  let s : ZModVecExt R m →ₐc[R] ZModCoord R m :=
    BialgHom.ofAlgHom sAlg
      (by
        apply ZModVecExt.algHom_ext
        · intro a
          simp only [AlgHom.comp_apply, ZModVecExt.bialgebra_counitAlgHom_eq]
          simp [sAlg]
        · simp only [AlgHom.comp_apply, ZModVecExt.bialgebra_counitAlgHom_eq]
          simp [sAlg, hεs₀])
      (by
        apply ZModVecExt.algHom_ext
        · intro a
          change Algebra.TensorProduct.map sAlg sAlg (ZModVecExt.comulAlgHom R m ⟨a ⊗ₜ[R] 1⟩) =
            Bialgebra.comulAlgHom R (ZModCoord R m) (sAlg ⟨a ⊗ₜ[R] 1⟩)
          rw [ZModVecExt.comulAlgHom_left, ZModVecExt.map_map_includeCoord, hsAlg_left,
            Algebra.TensorProduct.map_id]
          simp [sAlg]
        · change Algebra.TensorProduct.map sAlg sAlg
              (ZModVecExt.comulAlgHom R m ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩) =
            Bialgebra.comulAlgHom R (ZModCoord R m)
              (sAlg ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩)
          rw [ZModVecExt.comulAlgHom_gen]
          have hcc : Algebra.TensorProduct.map sAlg sAlg (ZModVecExt.cocycleTensor₂ R m) =
              ZModVecExt.cocycleTensor R m := by
            rw [ZModVecExt.cocycleTensor₂, ZModVecExt.map_map_includeCoord, hsAlg_left,
              Algebra.TensorProduct.map_id]
            rfl
          have hgen : sAlg ⟨1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1⟩ = s₀ :=
            ZModVecExt.mkAlgHom_gen _ _
          have hgen' : sAlg (ZModVecExt.genElem R m) = s₀ := hgen
          simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, hcc, hgen', hgen]
          refine zmodCoord_tensor_ext fun g h ↦ ?_
          rw [ZModVecExt.productMap_eval_comul, map_add, map_add,
            Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one,
            Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul,
            show g = Multiplicative.ofAdd g.toAdd from rfl,
            show h = Multiplicative.ofAdd h.toAdd from rfl,
            ZModVecExt.productMap_eval_cocycleTensor,
            ConstantGroup.eval_apply, AlgEquiv.apply_symm_apply,
            ConstantGroup.eval_apply, AlgEquiv.apply_symm_apply,
            ConstantGroup.eval_apply, AlgEquiv.apply_symm_apply]
          exact (hcob g.toAdd h.toAdd).symm)
  refine ⟨s, ?_⟩
  apply BialgHom.ext; intro a
  change sAlg (ZModVecExt.includeCoordAlgHom R m a) = a
  simp [sAlg]

end MessingCrystal
