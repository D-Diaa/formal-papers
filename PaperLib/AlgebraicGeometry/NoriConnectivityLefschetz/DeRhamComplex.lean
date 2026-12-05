/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Universal Algebraic de Rham Complex

This module constructs the universal algebraic de Rham differential
`deRhamDiff R B a : ⋀[B]^a Ω[B⁄R] →ₗ[R] ⋀[B]^{a+1} Ω[B⁄R]` for any commutative
`R`-algebra `B`, via the graded-commutative doubled ring `DeRhamAux R B`, together with its
graded Leibniz rule, `d ∘ d = 0`, functoriality along `B →ₐ[R] C`, and `b^p`-linearity in
characteristic `p`.
-/

@[expose] public section

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u v

/-! ### 1. Universal Algebraic de Rham Differential -/

section UniversalDeRham

variable (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]

/-- The parity involution `x ↦ (-1)^{deg x} x` on `ExteriorAlgebra B Ω[B⁄R]`. -/
noncomputable def exteriorParity :
    ExteriorAlgebra B Ω[B⁄R] →ₐ[B] ExteriorAlgebra B Ω[B⁄R] :=
  ExteriorAlgebra.lift B
    ⟨-(ExteriorAlgebra.ι B : Ω[B⁄R] →ₗ[B] ExteriorAlgebra B Ω[B⁄R]), fun m ↦ by
      simp⟩

@[simp]
lemma exteriorParity_ι (ω : Ω[B⁄R]) :
    exteriorParity R B (ExteriorAlgebra.ι B ω) = -(ExteriorAlgebra.ι B ω) := by
  simp [exteriorParity]

lemma exteriorParity_algebraMap (b : B) :
    exteriorParity R B (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b) =
      algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b :=
  (exteriorParity R B).commutes b

@[simp]
lemma exteriorParity_invol (x : ExteriorAlgebra B Ω[B⁄R]) :
    exteriorParity R B (exteriorParity R B x) = x := by
  have h : (exteriorParity R B).comp (exteriorParity R B) = AlgHom.id B _ := by
    apply ExteriorAlgebra.hom_ext
    ext ω
    simp
  exact AlgHom.congr_fun h x

lemma exteriorParity_mul_ι (x : ExteriorAlgebra B Ω[B⁄R]) (ω : Ω[B⁄R]) :
    exteriorParity R B x * ExteriorAlgebra.ι B ω = ExteriorAlgebra.ι B ω * x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [exteriorParity_algebraMap, Algebra.commutes]
  | ι m =>
    rw [exteriorParity_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ω m) |>.symm
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

lemma exteriorParity_ιMulti (a : ℕ) (v : Fin a → Ω[B⁄R]) :
    exteriorParity R B (ExteriorAlgebra.ιMulti B a v) =
      ((-1 : ℤ) ^ a) • ExteriorAlgebra.ιMulti B a v := by
  induction a with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ a ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, exteriorParity_ι, ih, neg_mul,
      mul_smul_comm, pow_succ', neg_one_mul, neg_smul]

lemma exteriorParity_mem_exteriorPower {a : ℕ} (x : ⋀[B]^a Ω[B⁄R]) :
    exteriorParity R B (x : ExteriorAlgebra B Ω[B⁄R]) =
      ((-1 : ℤ) ^ a) • (x : ExteriorAlgebra B Ω[B⁄R]) := by
  have hx : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    simpa [exteriorPower.ιMulti_apply_coe] using exteriorParity_ιMulti R B a v
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [Submodule.coe_add, map_add, smul_add, hy, hz]
  | smul b y _ hy =>
    simp only [SetLike.val_smul, map_smul, hy]
    rw [smul_comm]

/-- Doubled ring `E × E` with twisted multiplication
`(x₁, y₁) * (x₂, y₂) = (x₁ * x₂, y₁ * x₂ + τ(x₁) * y₂)` giving the universal
algebraic de Rham differential on `E = ExteriorAlgebra B Ω[B⁄R]`. -/
structure DeRhamAux where
  /-- Underlying exterior algebra element. -/
  fst : ExteriorAlgebra B Ω[B⁄R]
  /-- Derivative exterior algebra element. -/
  snd : ExteriorAlgebra B Ω[B⁄R]

namespace DeRhamAux

variable {R B}

@[ext]
lemma ext {x y : DeRhamAux R B} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

noncomputable instance : Zero (DeRhamAux R B) := ⟨⟨0, 0⟩⟩

noncomputable instance : One (DeRhamAux R B) := ⟨⟨1, 0⟩⟩

noncomputable instance : Add (DeRhamAux R B) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

noncomputable instance : Neg (DeRhamAux R B) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

noncomputable instance : Sub (DeRhamAux R B) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

noncomputable instance : SMul ℕ (DeRhamAux R B) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

noncomputable instance : SMul ℤ (DeRhamAux R B) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

noncomputable instance : NatCast (DeRhamAux R B) := ⟨fun n ↦ ⟨n, 0⟩⟩

noncomputable instance : IntCast (DeRhamAux R B) := ⟨fun n ↦ ⟨n, 0⟩⟩

noncomputable instance : Mul (DeRhamAux R B) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst + exteriorParity R B x.fst * y.snd⟩⟩

@[simp] lemma zero_fst : (0 : DeRhamAux R B).fst = 0 := rfl

@[simp] lemma zero_snd : (0 : DeRhamAux R B).snd = 0 := rfl

@[simp] lemma one_fst : (1 : DeRhamAux R B).fst = 1 := rfl

@[simp] lemma one_snd : (1 : DeRhamAux R B).snd = 0 := rfl

@[simp] lemma add_fst (x y : DeRhamAux R B) : (x + y).fst = x.fst + y.fst := rfl

@[simp] lemma add_snd (x y : DeRhamAux R B) : (x + y).snd = x.snd + y.snd := rfl

@[simp] lemma neg_fst (x : DeRhamAux R B) : (-x).fst = -x.fst := rfl

@[simp] lemma neg_snd (x : DeRhamAux R B) : (-x).snd = -x.snd := rfl

@[simp] lemma sub_fst (x y : DeRhamAux R B) : (x - y).fst = x.fst - y.fst := rfl

@[simp] lemma sub_snd (x y : DeRhamAux R B) : (x - y).snd = x.snd - y.snd := rfl

@[simp] lemma mul_fst (x y : DeRhamAux R B) : (x * y).fst = x.fst * y.fst := rfl

@[simp] lemma mul_snd (x y : DeRhamAux R B) :
    (x * y).snd = x.snd * y.fst + exteriorParity R B x.fst * y.snd := rfl

@[simp] lemma nsmul_fst (n : ℕ) (x : DeRhamAux R B) : (n • x).fst = n • x.fst := rfl

@[simp] lemma nsmul_snd (n : ℕ) (x : DeRhamAux R B) : (n • x).snd = n • x.snd := rfl

@[simp] lemma zsmul_fst (n : ℤ) (x : DeRhamAux R B) : (n • x).fst = n • x.fst := rfl

@[simp] lemma zsmul_snd (n : ℤ) (x : DeRhamAux R B) : (n • x).snd = n • x.snd := rfl

@[simp] lemma natCast_fst (n : ℕ) : (n : DeRhamAux R B).fst = n := rfl

@[simp] lemma natCast_snd (n : ℕ) : (n : DeRhamAux R B).snd = 0 := rfl

@[simp] lemma intCast_fst (n : ℤ) : (n : DeRhamAux R B).fst = n := rfl

@[simp] lemma intCast_snd (n : ℤ) : (n : DeRhamAux R B).snd = 0 := rfl

noncomputable instance : Ring (DeRhamAux R B) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by
    ext
    · simp only [nsmul_fst, add_fst, succ_nsmul]
    · simp only [nsmul_snd, add_snd, succ_nsmul]
  add_comm x y := by ext <;> simp [add_comm]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [add_smul, add_comm]
  zsmul_neg' n x := by
    ext
    · simp only [zsmul_fst, neg_fst, negSucc_zsmul, Nat.succ_eq_add_one, natCast_zsmul]
    · simp only [zsmul_snd, neg_snd, negSucc_zsmul, Nat.succ_eq_add_one, natCast_zsmul]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp only [mul_snd, mul_fst, map_mul, add_mul, mul_add, mul_assoc, add_assoc]
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp only [mul_snd, add_fst, add_snd, mul_add]
      abel
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp only [mul_snd, add_fst, add_snd, add_mul, map_add]
      abel
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

variable (R B)

/-- The canonical central ring homomorphism `B →+* DeRhamAux R B`, `b ↦ (b, d b)`. -/
noncomputable def ofBase : B →+* DeRhamAux R B where
  toFun b := ⟨algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b,
    ExteriorAlgebra.ι B (KaehlerDifferential.D R B b)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    ext
    · simp [map_mul]
    · simp only [mul_snd, exteriorParity_algebraMap, Derivation.leibniz, map_add, map_smul,
        Algebra.smul_def, Algebra.commutes]
      abel

lemma ofBase_comm (b : B) (x : DeRhamAux R B) :
    ofBase R B b * x = x * ofBase R B b := by
  ext
  · change algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b * x.fst =
      x.fst * algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b
    exact Algebra.commutes b x.fst
  · change ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) * x.fst +
        exteriorParity R B (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b) * x.snd =
      x.snd * algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b +
        exteriorParity R B x.fst * ExteriorAlgebra.ι B (KaehlerDifferential.D R B b)
    rw [exteriorParity_algebraMap, Algebra.commutes, exteriorParity_mul_ι]
    abel

noncomputable instance instAlgebraB : Algebra B (DeRhamAux R B) :=
  (ofBase R B).toAlgebra' (ofBase_comm R B)

noncomputable instance instAlgebraR : Algebra R (DeRhamAux R B) :=
  ((ofBase R B).comp (algebraMap R B)).toAlgebra' fun r x ↦ ofBase_comm R B (algebraMap R B r) x

instance : IsScalarTower R B (DeRhamAux R B) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp]
lemma algebraMap_B_fst (b : B) :
    (algebraMap B (DeRhamAux R B) b).fst = algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b := rfl

@[simp]
lemma algebraMap_B_snd (b : B) :
    (algebraMap B (DeRhamAux R B) b).snd =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) := rfl

@[simp]
lemma smul_B_fst (b : B) (x : DeRhamAux R B) : (b • x).fst = b • x.fst := by
  rw [Algebra.smul_def, mul_fst, algebraMap_B_fst, Algebra.smul_def]

@[simp]
lemma smul_B_snd (b : B) (x : DeRhamAux R B) :
    (b • x).snd = ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) * x.fst + b • x.snd := by
  rw [Algebra.smul_def, mul_snd, algebraMap_B_snd, algebraMap_B_fst, exteriorParity_algebraMap,
    Algebra.smul_def]

@[simp]
lemma smul_R_fst (r : R) (x : DeRhamAux R B) : (r • x).fst = r • x.fst := by
  rw [← algebraMap_smul B r x, smul_B_fst, algebraMap_smul]

@[simp]
lemma smul_R_snd (r : R) (x : DeRhamAux R B) : (r • x).snd = r • x.snd := by
  rw [← algebraMap_smul B r x, smul_B_snd, Derivation.map_algebraMap, map_zero, zero_mul,
    zero_add, algebraMap_smul]

/-- The projection `fst : DeRhamAux R B →ₐ[B] ExteriorAlgebra B Ω[B⁄R]`. -/
noncomputable def fstAlgHom : DeRhamAux R B →ₐ[B] ExteriorAlgebra B Ω[B⁄R] where
  toFun := DeRhamAux.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The universal `R`-derivation `a ↦ (ι (D a), 0)` into `DeRhamAux R B`. -/
noncomputable def derivToAux : Derivation R B (DeRhamAux R B) where
  toFun a := ⟨ExteriorAlgebra.ι B (KaehlerDifferential.D R B a), 0⟩
  map_add' a b := by ext <;> simp
  map_smul' r a := by
    ext
    · change ExteriorAlgebra.ι B (KaehlerDifferential.D R B (r • a)) =
        (r • (⟨ExteriorAlgebra.ι B (KaehlerDifferential.D R B a), 0⟩ : DeRhamAux R B)).fst
      rw [smul_R_fst, Derivation.map_smul, ← algebraMap_smul B r, map_smul, algebraMap_smul]
    · change (0 : ExteriorAlgebra B Ω[B⁄R]) =
        (r • (⟨ExteriorAlgebra.ι B (KaehlerDifferential.D R B a), 0⟩ : DeRhamAux R B)).snd
      rw [smul_R_snd, smul_zero]
  map_one_eq_zero' := by ext <;> simp
  leibniz' a b := by
    ext
    · change ExteriorAlgebra.ι B (KaehlerDifferential.D R B (a * b)) =
        a • ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) +
          b • ExteriorAlgebra.ι B (KaehlerDifferential.D R B a)
      rw [Derivation.leibniz, map_add, map_smul, map_smul]
    · simp only [add_snd, smul_B_snd, LinearMap.coe_mk, AddHom.coe_mk, smul_zero, add_zero]
      exact (ExteriorAlgebra.ι_add_mul_swap (R := B) (KaehlerDifferential.D R B a)
        (KaehlerDifferential.D R B b)).symm

/-- Induced `B`-linear lift `Ω[B⁄R] →ₗ[B] DeRhamAux R B`. -/
noncomputable def liftOmega : Ω[B⁄R] →ₗ[B] DeRhamAux R B :=
  (derivToAux R B).liftKaehlerDifferential

lemma liftOmega_D (a : B) :
    liftOmega R B (KaehlerDifferential.D R B a) =
      ⟨ExteriorAlgebra.ι B (KaehlerDifferential.D R B a), 0⟩ :=
  Derivation.liftKaehlerDifferential_comp_D (derivToAux R B) a

lemma liftOmega_fst (ω : Ω[B⁄R]) :
    (liftOmega R B ω).fst = ExteriorAlgebra.ι B ω := by
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [liftOmega_D]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul b x _ hx => simp [hx]

lemma exteriorParity_liftOmega_snd (ω : Ω[B⁄R]) :
    exteriorParity R B (liftOmega R B ω).snd = (liftOmega R B ω).snd := by
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [liftOmega_D]; simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul b x _ hx =>
    simp only [map_smul, smul_B_snd, liftOmega_fst, map_add, map_mul, exteriorParity_ι,
      neg_mul_neg, hx]

lemma liftOmega_sq_zero (ω : Ω[B⁄R]) :
    liftOmega R B ω * liftOmega R B ω = 0 := by
  ext
  · simp [liftOmega_fst]
  · simp only [mul_snd, liftOmega_fst, exteriorParity_ι, neg_mul, zero_snd]
    have hcomm : (liftOmega R B ω).snd * ExteriorAlgebra.ι B ω =
        ExteriorAlgebra.ι B ω * (liftOmega R B ω).snd := by
      conv_lhs => rw [← exteriorParity_liftOmega_snd R B ω]
      exact exteriorParity_mul_ι R B (liftOmega R B ω).snd ω
    rw [hcomm, add_neg_cancel]

/-- Universal algebra lift `ExteriorAlgebra B Ω[B⁄R] →ₐ[B] DeRhamAux R B`. -/
noncomputable def liftAlg : ExteriorAlgebra B Ω[B⁄R] →ₐ[B] DeRhamAux R B :=
  ExteriorAlgebra.lift B ⟨liftOmega R B, liftOmega_sq_zero R B⟩

@[simp]
lemma liftAlg_fst (x : ExteriorAlgebra B Ω[B⁄R]) : (liftAlg R B x).fst = x := by
  have h : (fstAlgHom R B).comp (liftAlg R B) = AlgHom.id B _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro ω
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.id_apply, liftAlg, ExteriorAlgebra.lift_ι_apply]
    exact liftOmega_fst R B ω
  exact AlgHom.congr_fun h x

end DeRhamAux

/-- The algebraic de Rham differential on the full exterior algebra
`ExteriorAlgebra B Ω[B⁄R]`. -/
noncomputable def deRhamAlgDiff :
    ExteriorAlgebra B Ω[B⁄R] →ₗ[R] ExteriorAlgebra B Ω[B⁄R] where
  toFun x := (DeRhamAux.liftAlg R B x).snd
  map_add' x y := by simp
  map_smul' r x := by
    have h := map_smul (DeRhamAux.liftAlg R B) (algebraMap R B r) x
    have h2 := congrArg DeRhamAux.snd h
    simp only [algebraMap_smul] at h2
    simpa only [RingHom.id_apply, DeRhamAux.smul_R_snd] using h2

@[simp]
lemma deRhamAlgDiff_algebraMap (b : B) :
    deRhamAlgDiff R B (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b) =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) := by
  simp [deRhamAlgDiff]

@[simp]
lemma deRhamAlgDiff_ι_D (a : B) :
    deRhamAlgDiff R B (ExteriorAlgebra.ι B (KaehlerDifferential.D R B a)) = 0 := by
  simp [deRhamAlgDiff, DeRhamAux.liftAlg, DeRhamAux.liftOmega_D]

lemma deRhamAlgDiff_ι (ω : Ω[B⁄R]) :
    deRhamAlgDiff R B (ExteriorAlgebra.ι B ω) = (DeRhamAux.liftOmega R B ω).snd := by
  simp [deRhamAlgDiff, DeRhamAux.liftAlg]

lemma deRhamAlgDiff_mul (x y : ExteriorAlgebra B Ω[B⁄R]) :
    deRhamAlgDiff R B (x * y) =
      deRhamAlgDiff R B x * y + exteriorParity R B x * deRhamAlgDiff R B y := by
  simp [deRhamAlgDiff]

lemma deRhamAlgDiff_smul (b : B) (x : ExteriorAlgebra B Ω[B⁄R]) :
    deRhamAlgDiff R B (b • x) =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) * x + b • deRhamAlgDiff R B x := by
  rw [Algebra.smul_def, deRhamAlgDiff_mul, deRhamAlgDiff_algebraMap, exteriorParity_algebraMap,
    ← Algebra.smul_def]

lemma exteriorParity_deRhamAlgDiff (x : ExteriorAlgebra B Ω[B⁄R]) :
    exteriorParity R B (deRhamAlgDiff R B x) = -(deRhamAlgDiff R B (exteriorParity R B x)) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    simp
  | ι ω =>
    simp only [exteriorParity_ι, map_neg, neg_neg, deRhamAlgDiff_ι]
    exact DeRhamAux.exteriorParity_liftOmega_snd R B ω
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | mul x y hx hy =>
    simp only [deRhamAlgDiff_mul, map_add, map_mul, hx, hy, exteriorParity_invol, neg_mul,
      mul_neg, neg_add]

lemma deRhamAlgDiff_comp_deRhamAlgDiff (x : ExteriorAlgebra B Ω[B⁄R]) :
    deRhamAlgDiff R B (deRhamAlgDiff R B x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    simp
  | ι ω =>
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      simp
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw]
    | smul b z _ hz =>
      rw [map_smul, deRhamAlgDiff_smul, map_add, deRhamAlgDiff_mul, deRhamAlgDiff_ι_D,
        zero_mul, zero_add, exteriorParity_ι, neg_mul, deRhamAlgDiff_smul, hz, smul_zero,
        add_zero, neg_add_cancel]
  | add x y hx hy =>
    simp [hx, hy]
  | mul x y hx hy =>
    rw [deRhamAlgDiff_mul, map_add, deRhamAlgDiff_mul, deRhamAlgDiff_mul, hx, hy, zero_mul,
      mul_zero, zero_add, add_zero, exteriorParity_deRhamAlgDiff, neg_mul, neg_add_cancel]

lemma deRhamAlgDiff_ι_mem (ω : Ω[B⁄R]) :
    deRhamAlgDiff R B (ExteriorAlgebra.ι B ω) ∈ ⋀[B]^2 Ω[B⁄R] := by
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    simp
  | zero => simp
  | add z w _ _ hz hw =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hz hw
  | smul b z _ hz =>
    rw [map_smul, deRhamAlgDiff_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ b hz)
    have h1 : ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) ∈ ⋀[B]^1 Ω[B⁄R] := by
      simp [ExteriorAlgebra.exteriorPower]
    have h2 : ExteriorAlgebra.ι B z ∈ ⋀[B]^1 Ω[B⁄R] := by
      simp [ExteriorAlgebra.exteriorPower]
    have hmul : ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) * ExteriorAlgebra.ι B z ∈
        (⋀[B]^1 Ω[B⁄R]) * (⋀[B]^1 Ω[B⁄R]) := Submodule.mul_mem_mul h1 h2
    simpa [ExteriorAlgebra.exteriorPower, pow_two] using hmul

lemma mul_mem_exteriorPower {a b : ℕ} {x y : ExteriorAlgebra B Ω[B⁄R]}
    (hx : x ∈ ⋀[B]^a Ω[B⁄R]) (hy : y ∈ ⋀[B]^b Ω[B⁄R]) :
    x * y ∈ ⋀[B]^(a + b) Ω[B⁄R] := by
  change x * y ∈ (LinearMap.range (ExteriorAlgebra.ι B)) ^ (a + b)
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma deRhamAlgDiff_mem_exteriorPower {a : ℕ} {x : ExteriorAlgebra B Ω[B⁄R]}
    (hx : x ∈ ⋀[B]^a Ω[B⁄R]) :
    deRhamAlgDiff R B x ∈ ⋀[B]^(a + 1) Ω[B⁄R] := by
  have hgen : ∀ (n : ℕ) (v : Fin n → Ω[B⁄R]),
      deRhamAlgDiff R B (ExteriorAlgebra.ιMulti B n v) ∈ ⋀[B]^(n + 1) Ω[B⁄R] := by
    intro n
    induction n with
    | zero =>
      intro v
      rw [ExteriorAlgebra.ιMulti_zero_apply,
        ← map_one (algebraMap B (ExteriorAlgebra B Ω[B⁄R])),
        deRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro v
      rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamAlgDiff_mul, exteriorParity_ι, neg_mul]
      refine Submodule.add_mem _ ?_ (Submodule.neg_mem _ ?_)
      · have h1 := mul_mem_exteriorPower R B (deRhamAlgDiff_ι_mem R B (v 0))
          (exteriorPower.ιMulti B n (Matrix.vecTail v)).2
        have h2 : 2 + n = n + 1 + 1 := by omega
        simpa [exteriorPower.ιMulti_apply_coe, h2] using h1
      · have h1 : ExteriorAlgebra.ι B (v 0) ∈ ⋀[B]^1 Ω[B⁄R] := by
          simp [ExteriorAlgebra.exteriorPower]
        have h2 := mul_mem_exteriorPower R B h1 (ih (Matrix.vecTail v))
        have h3 : 1 + (n + 1) = n + 1 + 1 := by omega
        simpa [h3] using h2
  have hmem : ∀ y : ⋀[B]^a Ω[B⁄R], deRhamAlgDiff R B y.1 ∈ ⋀[B]^(a + 1) Ω[B⁄R] := by
    intro y
    have hy : y ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B a)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      simpa [exteriorPower.ιMulti_apply_coe] using hgen a v
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [Submodule.coe_add, map_add]
      exact Submodule.add_mem _ hy hz
    | smul b y _ hy =>
      simp only [SetLike.val_smul, deRhamAlgDiff_smul]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ b hy)
      have h1 : ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) ∈ ⋀[B]^1 Ω[B⁄R] := by
        simp [ExteriorAlgebra.exteriorPower]
      have h2 := mul_mem_exteriorPower R B h1 y.2
      have h3 : 1 + a = a + 1 := by omega
      simpa [h3] using h2
  exact hmem ⟨x, hx⟩

/-- The universal algebraic de Rham differential
`deRhamDiff R B a : ⋀[B]^a Ω[B⁄R] →ₗ[R] ⋀[B]^{a+1} Ω[B⁄R]`. -/
noncomputable def deRhamDiff (a : ℕ) : ⋀[B]^a Ω[B⁄R] →ₗ[R] ⋀[B]^(a + 1) Ω[B⁄R] where
  toFun x := ⟨deRhamAlgDiff R B x.1, deRhamAlgDiff_mem_exteriorPower R B x.2⟩
  map_add' x y := Subtype.ext (map_add (deRhamAlgDiff R B) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (deRhamAlgDiff R B) r x.1)

@[simp]
lemma coe_deRhamDiff (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    (deRhamDiff R B a x : ExteriorAlgebra B Ω[B⁄R]) = deRhamAlgDiff R B x.1 := rfl

@[simp]
lemma deRhamDiff_comp_deRhamDiff (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    deRhamDiff R B (a + 1) (deRhamDiff R B a x) = 0 :=
  Subtype.ext (deRhamAlgDiff_comp_deRhamAlgDiff R B x.1)

lemma deRhamDiff_smul (a : ℕ) (b : B) (x : ⋀[B]^a Ω[B⁄R]) :
    (deRhamDiff R B a (b • x) : ExteriorAlgebra B Ω[B⁄R]) =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) * x.1 +
        b • (deRhamDiff R B a x : ExteriorAlgebra B Ω[B⁄R]) :=
  deRhamAlgDiff_smul R B b x.1

lemma deRhamDiff_smul_of_D_eq_zero (a : ℕ) {b : B}
    (hb : KaehlerDifferential.D R B b = 0) (x : ⋀[B]^a Ω[B⁄R]) :
    deRhamDiff R B a (b • x) = b • deRhamDiff R B a x := by
  apply Subtype.ext
  rw [deRhamDiff_smul, hb, map_zero, zero_mul, zero_add]
  rfl

lemma deRhamDiff_smul_pow (a : ℕ) {p : ℕ} (hB : (p : B) = 0) (b : B) (x : ⋀[B]^a Ω[B⁄R]) :
    deRhamDiff R B a (b ^ p • x) = b ^ p • deRhamDiff R B a x := by
  apply deRhamDiff_smul_of_D_eq_zero
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hB, zero_smul]

lemma deRhamDiff_wedge {a b : ℕ} (x : ⋀[B]^a Ω[B⁄R]) (y : ⋀[B]^b Ω[B⁄R]) :
    (deRhamDiff R B (a + b) (exteriorPower.wedge B Ω[B⁄R] a b x y) :
        ExteriorAlgebra B Ω[B⁄R]) =
      (deRhamDiff R B a x : ExteriorAlgebra B Ω[B⁄R]) * y.1 +
        ((-1 : ℤ) ^ a) • (x.1 * (deRhamDiff R B b y : ExteriorAlgebra B Ω[B⁄R])) := by
  rw [coe_deRhamDiff, exteriorPower.coe_wedge, deRhamAlgDiff_mul,
    exteriorParity_mem_exteriorPower, smul_mul_assoc]
  rfl

lemma deRhamDiff_zero_apply (b : B) :
    (deRhamDiff R B 0 ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm b) :
        ExteriorAlgebra B Ω[B⁄R]) =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B b) := by
  have h0 : ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm b : ExteriorAlgebra B Ω[B⁄R]) =
      algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b := by
    have h1 : (exteriorPower.zeroEquiv B Ω[B⁄R]).symm b =
        b • exteriorPower.ιMulti B 0 Fin.elim0 := by
      apply (exteriorPower.zeroEquiv B Ω[B⁄R]).injective
      simp [exteriorPower.zeroEquiv_ιMulti]
    rw [h1, SetLike.val_smul, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
      Algebra.smul_def, mul_one]
  rw [coe_deRhamDiff, h0, deRhamAlgDiff_algebraMap]

/-- Functoriality of the exterior algebra of Kähler differentials along `B →ₐ[R] C`. -/
noncomputable def exteriorAlgMap {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] :
    ExteriorAlgebra B Ω[B⁄R] →ₐ[B] ExteriorAlgebra C Ω[C⁄R] :=
  ExteriorAlgebra.lift B
    ⟨((ExteriorAlgebra.ι C).restrictScalars B).comp (KaehlerDifferential.map R R B C),
      fun ω ↦ by simp⟩

lemma exteriorAlgMap_algebraMap {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (b : B) :
    exteriorAlgMap R B (C := C) (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b) =
      algebraMap C (ExteriorAlgebra C Ω[C⁄R]) (algebraMap B C b) := by
  exact (exteriorAlgMap R B (C := C)).commutes b

@[simp]
lemma exteriorAlgMap_ι {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (ω : Ω[B⁄R]) :
    exteriorAlgMap R B (C := C) (ExteriorAlgebra.ι B ω) =
      ExteriorAlgebra.ι C (KaehlerDifferential.map R R B C ω) := by
  simp [exteriorAlgMap]

lemma exteriorAlgMap_parity {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (x : ExteriorAlgebra B Ω[B⁄R]) :
    exteriorAlgMap R B (C := C) (exteriorParity R B x) =
      exteriorParity R C (exteriorAlgMap R B (C := C) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [exteriorParity_algebraMap, exteriorAlgMap_algebraMap, exteriorParity_algebraMap]
  | ι ω => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

lemma exteriorAlgMap_deRhamAlgDiff {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (x : ExteriorAlgebra B Ω[B⁄R]) :
    exteriorAlgMap R B (C := C) (deRhamAlgDiff R B x) =
      deRhamAlgDiff R C (exteriorAlgMap R B (C := C) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deRhamAlgDiff_algebraMap, exteriorAlgMap_ι, KaehlerDifferential.map_D,
      exteriorAlgMap_algebraMap, deRhamAlgDiff_algebraMap]
  | ι ω =>
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      simp [KaehlerDifferential.map_D]
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw]
    | smul b z _ hz =>
      rw [map_smul, deRhamAlgDiff_smul, map_add, map_mul, map_smul, exteriorAlgMap_ι,
        exteriorAlgMap_ι, KaehlerDifferential.map_D, hz, map_smul, exteriorAlgMap_ι]
      simp only [← algebraMap_smul C b]
      rw [deRhamAlgDiff_smul]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    simp only [deRhamAlgDiff_mul, map_add, map_mul, hx, hy, exteriorAlgMap_parity]

lemma exteriorAlgMap_mem {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] {a : ℕ} (x : ⋀[B]^a Ω[B⁄R]) :
    exteriorAlgMap R B (C := C) x.1 ∈ ⋀[C]^a Ω[C⁄R] := by
  have hx : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    have hval : exteriorAlgMap R B (C := C) (exteriorPower.ιMulti B a v : _) =
        (exteriorPower.ιMulti C a (fun i ↦ KaehlerDifferential.map R R B C (v i)) : _) := by
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, map_list_prod,
        List.map_ofFn, Function.comp_def, exteriorAlgMap_ι]
    rw [hval]
    exact (exteriorPower.ιMulti C a _).2
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [Submodule.coe_add, map_add]
    exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    simp only [SetLike.val_smul, map_smul]
    rw [← algebraMap_smul C b]
    exact Submodule.smul_mem _ _ hy

/-- Induced map on `a`-forms `⋀[B]^a Ω[B⁄R] →ₗ[B] ⋀[C]^a Ω[C⁄R]` for `B →ₐ[R] C`. -/
noncomputable def exteriorFormMap {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (a : ℕ) :
    ⋀[B]^a Ω[B⁄R] →ₗ[B] ⋀[C]^a Ω[C⁄R] where
  toFun x := ⟨exteriorAlgMap R B (C := C) x.1, exteriorAlgMap_mem R B x⟩
  map_add' x y := Subtype.ext (map_add (exteriorAlgMap R B (C := C)) x.1 y.1)
  map_smul' b x := Subtype.ext (by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
    rfl)

@[simp]
lemma coe_exteriorFormMap {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    (exteriorFormMap R B (C := C) a x : ExteriorAlgebra C Ω[C⁄R]) =
      exteriorAlgMap R B (C := C) x.1 := rfl

lemma exteriorFormMap_ιMulti {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (a : ℕ) (v : Fin a → Ω[B⁄R]) :
    exteriorFormMap R B (C := C) a (exteriorPower.ιMulti B a v) =
      exteriorPower.ιMulti C a (fun i ↦ KaehlerDifferential.map R R B C (v i)) := by
  apply Subtype.ext
  simp only [coe_exteriorFormMap, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    map_list_prod, List.map_ofFn, Function.comp_def, exteriorAlgMap_ι]

lemma exteriorFormMap_deRhamDiff {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    exteriorFormMap R B (C := C) (a + 1) (deRhamDiff R B a x) =
      deRhamDiff R C a (exteriorFormMap R B (C := C) a x) :=
  Subtype.ext (exteriorAlgMap_deRhamAlgDiff R B x.1)

lemma exteriorFormMap_wedge {C : Type*} [CommRing C] [Algebra R C]
    [Algebra B C] [IsScalarTower R B C] {a b : ℕ}
    (x : ⋀[B]^a Ω[B⁄R]) (y : ⋀[B]^b Ω[B⁄R]) :
    exteriorFormMap R B (C := C) (a + b) (exteriorPower.wedge B Ω[B⁄R] a b x y) =
      exteriorPower.wedge C Ω[C⁄R] a b (exteriorFormMap R B (C := C) a x)
        (exteriorFormMap R B (C := C) b y) := by
  apply Subtype.ext
  simp

end UniversalDeRham

end AlgebraicGeometry.NoriConnectivityLefschetz
