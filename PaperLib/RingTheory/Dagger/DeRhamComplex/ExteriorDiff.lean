module

public import PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior
public import PaperLib.RingTheory.Dagger.OmegaSequence.Functoriality
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import PaperLib.RingTheory.Dagger.OmegaSequence.ExactSequence
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Overconvergent Exterior Calculus and Coordinate Exterior Differential

For a `K`-dagger algebra `A` over a complete ultrametric normed field `K`, this module develops the
presentation-independent overconvergent exterior calculus on `ExteriorAlgebra A (Omega K A)`:

1. **Semilinear exterior functoriality**: every `K`-algebra homomorphism `f : A →ₐ[K] B` into a
   `K`-dagger algebra `B` induces a `K`-algebra homomorphism `Omega.exteriorMap f` on exterior
   algebras and degree-`p` `K`-linear maps `Omega.exteriorPowerMap f p` on `⋀[A]^p (Omega K A)`.
2. **Exterior differentials (`extDeriv`, `exteriorDiff`)**: using coordinate exterior
   differentiation on Monsky–Washnitzer algebras solely to verify vanishing on
   `LinearMap.ker (Omega.ofKaehler K A)`, `Omega.extDeriv K A` descends
   `KaehlerDifferential.extDeriv K A` along `Omega.ofKaehler K A`; `Omega.exteriorDiff K A` is the
   unique `K`-linear graded derivation of degree `+1` on `ExteriorAlgebra A (Omega K A)` extending
   `Omega.d K A` and `Omega.extDeriv K A` with `exteriorDiff ∘ exteriorDiff = 0` in all
   characteristics.
3. **Coordinate formula**: on `W = washnitzerAlgebra σ K`, `Omega.exteriorDiff_washnitzer_basis`
   and `Omega.exteriorDiff_washnitzer_smul_basis` compute `exteriorDiff` on exterior-basis
   monomials.

## Main declarations

* `TauCeti.Dagger.Omega.exteriorMap`, `TauCeti.Dagger.Omega.exteriorMap_id`,
  `TauCeti.Dagger.Omega.exteriorMap_comp`, `TauCeti.Dagger.Omega.exteriorMap_involute`,
  `TauCeti.Dagger.Omega.exteriorMap_mem_exteriorPower`, `TauCeti.Dagger.Omega.exteriorPowerMap`
* `TauCeti.Dagger.Omega.extDeriv`, `TauCeti.Dagger.Omega.extDeriv_smul`,
  `TauCeti.Dagger.Omega.extDeriv_mem_exteriorPower_two`,
  `TauCeti.Dagger.Omega.existsUnique_extDeriv`
* `TauCeti.Dagger.Omega.exteriorDiff`, `TauCeti.Dagger.Omega.exteriorDiff_mul`,
  `TauCeti.Dagger.Omega.exteriorDiff_mul_of_mem_exteriorPower`,
  `TauCeti.Dagger.Omega.exteriorDiff_smul`, `TauCeti.Dagger.Omega.exteriorDiff_mem_exteriorPower`,
  `TauCeti.Dagger.Omega.involute_exteriorDiff`, `TauCeti.Dagger.Omega.exteriorDiff_exteriorDiff`,
  `TauCeti.Dagger.Omega.exteriorDiff_comp_exteriorDiff`,
  `TauCeti.Dagger.Omega.existsUnique_exteriorDiff`
* `TauCeti.Dagger.Omega.exteriorDiff_washnitzer_basis`,
  `TauCeti.Dagger.Omega.exteriorDiff_washnitzer_smul_basis`
-/

public section

open TensorProduct

namespace TauCeti.Dagger.Omega

/-! ### 1. Universal graded derivation jet algebra and semilinear exterior functoriality -/

section InvoluteJet

private structure InvoluteJet (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  fst : ExteriorAlgebra R M
  snd : ExteriorAlgebra R M

namespace InvoluteJet

variable {K R M : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

@[ext]
private theorem ext {x y : InvoluteJet R M} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance : Zero (InvoluteJet R M) := ⟨⟨0, 0⟩⟩

private instance : One (InvoluteJet R M) := ⟨⟨1, 0⟩⟩

private instance : Add (InvoluteJet R M) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance : Neg (InvoluteJet R M) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance : Sub (InvoluteJet R M) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance : Mul (InvoluteJet R M) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst,
    x.snd * y.fst + CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) x.fst * y.snd⟩⟩

private instance : SMul ℕ (InvoluteJet R M) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

private instance : SMul ℤ (InvoluteJet R M) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

private instance : Ring (InvoluteJet R M) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (mul_assoc _ _ _) <| by
    change (a.snd * b.fst + _ * b.snd) * c.fst +
        CliffordAlgebra.involute (a.fst * b.fst) * c.snd =
      a.snd * (b.fst * c.fst) + _ * (b.snd * c.fst + _ * c.snd)
    rw [add_mul, mul_add, map_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul a := ext (one_mul _) <| by
    change 0 * a.fst + CliffordAlgebra.involute 1 * a.snd = a.snd
    rw [zero_mul, zero_add, map_one, one_mul]
  mul_one a := ext (mul_one _) <| by
    change a.snd * 1 + _ * 0 = a.snd
    rw [mul_one, mul_zero, add_zero]
  zero_mul a := ext (zero_mul _) <| by
    change 0 * a.fst + CliffordAlgebra.involute 0 * a.snd = 0
    rw [zero_mul, map_zero, zero_mul, add_zero]
  mul_zero a := ext (mul_zero _) <| by
    change a.snd * 0 + _ * 0 = 0
    rw [mul_zero, mul_zero, add_zero]
  left_distrib a b c := ext (mul_add _ _ _) <| by
    change a.snd * (b.fst + c.fst) + _ * (b.snd + c.snd) =
      (a.snd * b.fst + _ * b.snd) + (a.snd * c.fst + _ * c.snd)
    rw [mul_add, mul_add]; abel
  right_distrib a b c := ext (add_mul _ _ _) <| by
    change (a.snd + b.snd) * c.fst + CliffordAlgebra.involute (a.fst + b.fst) * c.snd =
      (a.snd * c.fst + _ * c.snd) + (b.snd * c.fst + _ * c.snd)
    rw [add_mul, map_add, add_mul]; abel

private noncomputable def liftGradedDerivation
    (d₀ : Derivation K R M) (d₁ : M →ₗ[K] ExteriorAlgebra R M)
    (hd₁_smul : ∀ (a : R) (m : M),
      d₁ (a • m) = ExteriorAlgebra.ι R (d₀ a) * ExteriorAlgebra.ι R m + a • d₁ m)
    (hd₁_mem : ∀ m : M, d₁ m ∈ ⋀[R]^2 M) :
    { D : ExteriorAlgebra R M →ₗ[K] ExteriorAlgebra R M //
      (∀ a : R, D (algebraMap R _ a) = ExteriorAlgebra.ι R (d₀ a)) ∧
      (∀ m : M, D (ExteriorAlgebra.ι R m) = d₁ m) ∧
      (∀ x y : ExteriorAlgebra R M, D (x * y) =
        D x * y + CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) x * D y) } := by
  have hinv_alg (a : R) :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))
        (algebraMap R (ExteriorAlgebra R M) a) = algebraMap R (ExteriorAlgebra R M) a :=
    AlgHom.commutes _ a
  let toJetR : R →+* InvoluteJet R M :=
    { toFun := fun a ↦ ⟨algebraMap R _ a, ExteriorAlgebra.ι R (d₀ a)⟩
      map_one' := ext (map_one _) (by change ExteriorAlgebra.ι R (d₀ 1) = 0; simp)
      map_mul' := fun a b ↦ ext (map_mul _ a b) <| by
        change ExteriorAlgebra.ι R (d₀ (a * b)) =
          ExteriorAlgebra.ι R (d₀ a) * algebraMap R _ b +
            CliffordAlgebra.involute (algebraMap R _ a) * ExteriorAlgebra.ι R (d₀ b)
        rw [d₀.leibniz, map_add, map_smul, map_smul, hinv_alg, ← Algebra.commutes b,
          ← Algebra.smul_def, ← Algebra.smul_def, add_comm]
      map_zero' := ext (map_zero _) (by change ExteriorAlgebra.ι R (d₀ 0) = 0; simp)
      map_add' := fun a b ↦ ext (map_add _ a b) <| by
        change ExteriorAlgebra.ι R (d₀ (a + b)) =
          ExteriorAlgebra.ι R (d₀ a) + ExteriorAlgebra.ι R (d₀ b)
        rw [map_add, map_add] }
  let _ : Algebra R (InvoluteJet R M) :=
    toJetR.toAlgebra' fun a x ↦ ext (Algebra.commutes a x.fst) <| by
      change ExteriorAlgebra.ι R (d₀ a) * x.fst +
          CliffordAlgebra.involute (algebraMap R _ a) * x.snd =
        x.snd * algebraMap R _ a + CliffordAlgebra.involute x.fst * ExteriorAlgebra.ι R (d₀ a)
      rw [ExteriorAlgebra.ι_mul_eq_involute_mul, hinv_alg, Algebra.commutes a x.snd, add_comm]
  have halgR (a : R) : algebraMap R (InvoluteJet R M) a = toJetR a := rfl
  let fM : M →ₗ[R] InvoluteJet R M :=
    { toFun := fun m ↦ ⟨ExteriorAlgebra.ι R m, d₁ m⟩
      map_add' := fun m₁ m₂ ↦ ext (map_add _ m₁ m₂) (map_add d₁ m₁ m₂)
      map_smul' := fun a m ↦ ext (map_smul _ a m) <| by
        change d₁ (a • m) =
          ExteriorAlgebra.ι R (d₀ a) * ExteriorAlgebra.ι R m +
            CliffordAlgebra.involute (algebraMap R _ a) * d₁ m
        rw [hd₁_smul, hinv_alg, ← Algebra.smul_def] }
  have hsq (m : M) : fM m * fM m = 0 := ext (ExteriorAlgebra.ι_sq_zero m) <| by
    change d₁ m * ExteriorAlgebra.ι R m +
      CliffordAlgebra.involute (ExteriorAlgebra.ι R m) * d₁ m = 0
    have hinv₂ : CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) (d₁ m) = d₁ m := by
      rw [TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower (hd₁_mem m)]; norm_num
    have hcomm : ExteriorAlgebra.ι R m * d₁ m = d₁ m * ExteriorAlgebra.ι R m := by
      rw [ExteriorAlgebra.ι_mul_eq_involute_mul, hinv₂]
    rw [CliffordAlgebra.involute_ι, neg_mul]
    change d₁ m * ExteriorAlgebra.ι R m + -(ExteriorAlgebra.ι R m * d₁ m) = 0
    rw [hcomm, add_neg_cancel]
  let Φ : ExteriorAlgebra R M →ₐ[R] InvoluteJet R M := ExteriorAlgebra.lift R ⟨fM, hsq⟩
  let fstAlg : InvoluteJet R M →ₐ[R] ExteriorAlgebra R M :=
    { toFun := InvoluteJet.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun a ↦ by rw [halgR]; rfl }
  have hfst (x : ExteriorAlgebra R M) : (Φ x).fst = x :=
    AlgHom.congr_fun
      (ExteriorAlgebra.hom_ext (f := fstAlg.comp Φ) (g := AlgHom.id R _)
        (by ext m; simp [fstAlg, Φ, fM])) x
  let D : ExteriorAlgebra R M →ₗ[K] ExteriorAlgebra R M :=
    { toFun := fun x ↦ (Φ x).snd
      map_add' := fun x y ↦ congrArg InvoluteJet.snd (map_add Φ x y)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul R c x, Algebra.smul_def, map_mul,
          Φ.commutes, halgR]
        change ExteriorAlgebra.ι R (d₀ (algebraMap K R c)) * (Φ x).fst +
          CliffordAlgebra.involute (algebraMap R _ (algebraMap K R c)) * (Φ x).snd = c • (Φ x).snd
        rw [d₀.map_algebraMap, map_zero, zero_mul, zero_add, hinv_alg, ← Algebra.smul_def,
          IsScalarTower.algebraMap_smul] }
  refine ⟨D, fun a ↦ ?_, fun m ↦ ?_, fun x y ↦ ?_⟩
  · change (Φ (algebraMap R _ a)).snd = ExteriorAlgebra.ι R (d₀ a); rw [Φ.commutes, halgR]; rfl
  · change (Φ (ExteriorAlgebra.ι R m)).snd = d₁ m; simp [Φ, fM]
  · change (Φ (x * y)).snd = _; rw [map_mul]
    change (Φ x).snd * (Φ y).fst + CliffordAlgebra.involute (Φ x).fst * (Φ y).snd = _
    rw [hfst x, hfst y]; rfl

end InvoluteJet

end InvoluteJet

section AlgHomExt

private theorem exteriorAlgebra_algHom_ext {K R M E : Type*} [CommRing K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [Semiring E] [Algebra K E] {φ ψ : ExteriorAlgebra R M →ₐ[K] E}
    (halg : ∀ r : R, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (hι : ∀ m : M, φ (ExteriorAlgebra.ι R m) = ψ (ExteriorAlgebra.ι R m)) : φ = ψ := by
  ext x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact halg r
  | ι m => exact hι m
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end AlgHomExt

section SemilinearExteriorMap

variable {K A B : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

private noncomputable def exteriorMapWithSpec [IsDaggerAlgebra K B] (f : A →ₐ[K] B) :
    { F : ExteriorAlgebra A (Omega K A) →ₐ[K] ExteriorAlgebra B (Omega K B) //
      (∀ a : A, F (algebraMap A _ a) = algebraMap B _ (f a)) ∧
      (∀ ω : Omega K A, F (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι B (mapSemilinear f ω)) } := by
  let hring : A →+* ExteriorAlgebra B (Omega K B) :=
    (algebraMap B (ExteriorAlgebra B (Omega K B))).comp f.toRingHom
  let _ : Algebra A (ExteriorAlgebra B (Omega K B)) :=
    hring.toAlgebra' fun a x ↦ Algebra.commutes (f a) x
  have halgA (a : A) : algebraMap A (ExteriorAlgebra B (Omega K B)) a =
      algebraMap B (ExteriorAlgebra B (Omega K B)) (f a) := rfl
  have : IsScalarTower K A (ExteriorAlgebra B (Omega K B)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [halgA, f.commutes, ← IsScalarTower.algebraMap_apply K B (ExteriorAlgebra B (Omega K B))]
  let g : Omega K A →ₗ[A] ExteriorAlgebra B (Omega K B) :=
    { toFun := fun ω ↦ ExteriorAlgebra.ι B (mapSemilinear f ω)
      map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
      map_smul' := fun a ω ↦ by
        rw [RingHom.id_apply, mapSemilinear_smul, LinearMap.map_smul, Algebra.smul_def,
          Algebra.smul_def, halgA] }
  let F := (ExteriorAlgebra.lift A ⟨g, fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩).restrictScalars K
  refine ⟨F, fun a ↦ ?_, fun ω ↦ ?_⟩
  · rw [AlgHom.restrictScalars_apply, AlgHom.commutes, halgA]
  · rw [AlgHom.restrictScalars_apply, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Canonical `K`-algebra homomorphism `ExteriorAlgebra A (Omega K A) →ₐ[K]
ExteriorAlgebra B (Omega K B)` induced by `f : A →ₐ[K] B` into a `K`-dagger algebra `B`. -/
noncomputable def exteriorMap [IsDaggerAlgebra K B] (f : A →ₐ[K] B) :
    ExteriorAlgebra A (Omega K A) →ₐ[K] ExteriorAlgebra B (Omega K B) :=
  (exteriorMapWithSpec f).1

/-- `exteriorMap f` sends `algebraMap A _ a` to `algebraMap B _ (f a)`. -/
@[simp, grind =]
theorem exteriorMap_algebraMap [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (a : A) :
    exteriorMap f (algebraMap A (ExteriorAlgebra A (Omega K A)) a) =
      algebraMap B (ExteriorAlgebra B (Omega K B)) (f a) :=
  (exteriorMapWithSpec f).2.1 a

/-- `exteriorMap f` sends `ExteriorAlgebra.ι A ω` to `ExteriorAlgebra.ι B (mapSemilinear f ω)`. -/
@[simp, grind =]
theorem exteriorMap_ι [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (ω : Omega K A) :
    exteriorMap f (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι B (mapSemilinear f ω) :=
  (exteriorMapWithSpec f).2.2 ω

/-- `exteriorMap f` is `f`-semilinear with respect to scalar multiplication by `A`. -/
@[simp, grind =]
theorem exteriorMap_smul [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (a : A)
    (x : ExteriorAlgebra A (Omega K A)) :
    exteriorMap f (a • x) = f a • exteriorMap f x := by
  rw [Algebra.smul_def, map_mul, exteriorMap_algebraMap, ← Algebra.smul_def]

/-- `exteriorMap` along `AlgHom.id K A` is the identity `K`-algebra endomorphism. -/
@[simp]
theorem exteriorMap_id [IsDaggerAlgebra K A] :
    exteriorMap (AlgHom.id K A) = AlgHom.id K (ExteriorAlgebra A (Omega K A)) :=
  exteriorAlgebra_algHom_ext
    (fun a ↦ by rw [exteriorMap_algebraMap, AlgHom.id_apply, AlgHom.id_apply])
    (fun ω ↦ by rw [exteriorMap_ι, mapSemilinear_id_apply, AlgHom.id_apply])

/-- Pointwise action of `exteriorMap (AlgHom.id K A)` is the identity. -/
@[grind =]
theorem exteriorMap_id_apply [IsDaggerAlgebra K A] (x : ExteriorAlgebra A (Omega K A)) :
    exteriorMap (AlgHom.id K A) x = x :=
  AlgHom.congr_fun exteriorMap_id x

/-- Covariant functoriality of `exteriorMap` under composition of `K`-algebra homomorphisms. -/
theorem exteriorMap_comp {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    exteriorMap (g.comp f) = (exteriorMap g).comp (exteriorMap f) :=
  exteriorAlgebra_algHom_ext
    (fun a ↦ by
      rw [exteriorMap_algebraMap, AlgHom.comp_apply, AlgHom.comp_apply, exteriorMap_algebraMap,
        exteriorMap_algebraMap])
    (fun ω ↦ by
      rw [exteriorMap_ι, mapSemilinear_comp_apply, AlgHom.comp_apply, exteriorMap_ι, exteriorMap_ι])

/-- Pointwise covariant functoriality of `exteriorMap` under composition. -/
@[simp, grind =]
theorem exteriorMap_comp_apply {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B)
    (x : ExteriorAlgebra A (Omega K A)) :
    exteriorMap (g.comp f) x = exteriorMap g (exteriorMap f x) :=
  AlgHom.congr_fun (exteriorMap_comp g f) x

/-- `exteriorMap f` commutes with the grade involution `CliffordAlgebra.involute`. -/
theorem exteriorMap_involute [IsDaggerAlgebra K B] (f : A →ₐ[K] B)
    (x : ExteriorAlgebra A (Omega K A)) :
    exteriorMap f (CliffordAlgebra.involute (Q := (0 : QuadraticForm A (Omega K A))) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm B (Omega K B))) (exteriorMap f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, exteriorMap_algebraMap, AlgHom.commutes]
  | ι ω =>
    change exteriorMap f (CliffordAlgebra.involute (ExteriorAlgebra.ι A ω)) =
      CliffordAlgebra.involute (exteriorMap f (ExteriorAlgebra.ι A ω))
    rw [CliffordAlgebra.involute_ι, map_neg, exteriorMap_ι, CliffordAlgebra.involute_ι]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, ← map_mul, ← map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

/-- `exteriorMap f` preserves every exterior power degree `p`. -/
theorem exteriorMap_mem_exteriorPower [IsDaggerAlgebra K B] (f : A →ₐ[K] B) {p : ℕ}
    {x : ExteriorAlgebra A (Omega K A)} (hx : x ∈ ⋀[A]^p (Omega K A)) :
    exteriorMap f x ∈ ⋀[B]^p (Omega K B) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [exteriorMap_algebraMap, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem (f a)
  | add x y i _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x _ ih =>
    obtain ⟨ω, rfl⟩ := hm
    rw [map_mul, exteriorMap_ι]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ ih

/-- Degree-`p` `K`-linear map `⋀[A]^p (Omega K A) →ₗ[K] ⋀[B]^p (Omega K B)` induced by `f`. -/
noncomputable def exteriorPowerMap [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (p : ℕ) :
    (⋀[A]^p (Omega K A)) →ₗ[K] ⋀[B]^p (Omega K B) where
  toFun ω := ⟨exteriorMap f ω.1, exteriorMap_mem_exteriorPower f ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add (exteriorMap f) ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext ((exteriorMap f).toLinearMap.map_smul c ω.1)

/-- Underlying exterior-algebra element of `exteriorPowerMap f p ω` is `exteriorMap f ω.1`. -/
@[simp, grind =]
theorem coe_exteriorPowerMap_apply [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (p : ℕ)
    (ω : ⋀[A]^p (Omega K A)) :
    (exteriorPowerMap f p ω : ExteriorAlgebra B (Omega K B)) = exteriorMap f ω.1 :=
  (rfl)

/-- `exteriorPowerMap` along `AlgHom.id K A` is the identity `K`-linear map. -/
@[simp]
theorem exteriorPowerMap_id [IsDaggerAlgebra K A] (p : ℕ) :
    exteriorPowerMap (AlgHom.id K A) p = LinearMap.id :=
  LinearMap.ext fun ω ↦ Subtype.ext (exteriorMap_id_apply ω.1)

/-- Covariant functoriality of `exteriorPowerMap` under composition of `K`-algebra homomorphisms. -/
@[simp]
theorem exteriorPowerMap_comp {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) :
    exteriorPowerMap (g.comp f) p = (exteriorPowerMap g p).comp (exteriorPowerMap f p) :=
  LinearMap.ext fun ω ↦ Subtype.ext (exteriorMap_comp_apply g f ω.1)

end SemilinearExteriorMap

/-! ### 2. Exterior differential `extDeriv` and `exteriorDiff` on `K`-dagger algebras -/

section WashnitzerExtDeriv

variable (σ K : Type*) [Fintype σ] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W" => washnitzerAlgebra σ K

private noncomputable def washnitzerExtDerivCoord (i : σ) :
    W →ₗ[K] ExteriorAlgebra W (Omega K W) :=
  ((LinearMap.mulRight W (ExteriorAlgebra.ι W (d K W (washnitzerAlgebra.X σ K i)))).restrictScalars
    K) ∘ₗ ((ExteriorAlgebra.ι W).restrictScalars K) ∘ₗ (d K W).toLinearMap

private noncomputable def washnitzerExtDeriv : Omega K W →ₗ[K] ExteriorAlgebra W (Omega K W) :=
  (Finsupp.lsum K (washnitzerExtDerivCoord σ K)) ∘ₗ
    ((washnitzerBasis σ K).repr.toLinearMap.restrictScalars K)

private theorem washnitzerExtDeriv_smul_X (f : W) (i : σ) :
    washnitzerExtDeriv σ K (f • d K W (washnitzerAlgebra.X σ K i)) =
      ExteriorAlgebra.ι W (d K W f) * ExteriorAlgebra.ι W (d K W (washnitzerAlgebra.X σ K i)) := by
  have hrepr : (washnitzerBasis σ K).repr (f • d K W (washnitzerAlgebra.X σ K i)) =
      Finsupp.single i f := by
    rw [← washnitzerBasis_apply, LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  change Finsupp.lsum K (washnitzerExtDerivCoord σ K)
    ((washnitzerBasis σ K).repr (f • d K W (washnitzerAlgebra.X σ K i))) = _
  rw [hrepr, Finsupp.lsum_single]; rfl

private theorem washnitzerExtDeriv_smul (a : W) (ω : Omega K W) :
    washnitzerExtDeriv σ K (a • ω) =
      ExteriorAlgebra.ι W (d K W a) * ExteriorAlgebra.ι W ω + a • washnitzerExtDeriv σ K ω := by
  conv_lhs => rw [← (washnitzerBasis σ K).sum_repr ω]
  conv_rhs => rw [← (washnitzerBasis σ K).sum_repr ω]
  simp only [Finset.smul_sum, map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set f := (washnitzerBasis σ K).repr ω i
  rw [washnitzerBasis_apply, smul_smul, washnitzerExtDeriv_smul_X, washnitzerExtDeriv_smul_X,
    (d K W).leibniz, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  abel

private theorem washnitzerExtDeriv_d (g : W) : washnitzerExtDeriv σ K (d K W g) = 0 := by
  rw [d_eq_sum, map_sum]
  have hterm (j : σ) : washnitzerExtDeriv σ K
      (washnitzerAlgebra.pderiv σ K j g • d K W (washnitzerAlgebra.X σ K j)) =
      ∑ i : σ, (washnitzerAlgebra.pderiv σ K i (washnitzerAlgebra.pderiv σ K j g)) •
        (ExteriorAlgebra.ι W (d K W (washnitzerAlgebra.X σ K i)) *
          ExteriorAlgebra.ι W (d K W (washnitzerAlgebra.X σ K j))) := by
    rw [washnitzerExtDeriv_smul_X, d_eq_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun ⟨i, j⟩ _ ↦ ?_)
    (fun ⟨i, j⟩ _ h hp ↦ h ?_) (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ p.swap_swap)
  · dsimp only [Prod.swap]
    rw [washnitzerAlgebra.pderiv_comm i j g, ← smul_add, ExteriorAlgebra.ι_add_mul_swap, smul_zero]
  · have hij : j = i := congrArg Prod.fst hp
    subst hij; rw [ExteriorAlgebra.ι_sq_zero, smul_zero]

private theorem washnitzerExtDeriv_smul_d (a b : W) :
    washnitzerExtDeriv σ K (a • d K W b) =
      ExteriorAlgebra.ι W (d K W a) * ExteriorAlgebra.ι W (d K W b) := by
  rw [washnitzerExtDeriv_smul, washnitzerExtDeriv_d, smul_zero, add_zero]

end WashnitzerExtDeriv

section ExtDerivAndExteriorDiff

variable (K A : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

private theorem exists_washnitzer_kaehler_lift {n : ℕ}
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A) (hπ : Function.Surjective π) (z : Ω[A⁄K]) :
    ∃ z₀ : Ω[washnitzerAlgebra (Fin n) K⁄K],
      ofKaehler K A z = mapSemilinear π (ofKaehler K (washnitzerAlgebra (Fin n) K) z₀) ∧
      ((ExteriorAlgebra.map (ofKaehler K A)).toLinearMap.restrictScalars K)
        (KaehlerDifferential.extDeriv K A z) =
        exteriorMap π
          (washnitzerExtDeriv (Fin n) K (ofKaehler K (washnitzerAlgebra (Fin n) K) z₀)) := by
  let _ : Algebra (washnitzerAlgebra (Fin n) K) A := π.toRingHom.toAlgebra
  have : IsScalarTower K (washnitzerAlgebra (Fin n) K) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have halgW (w : washnitzerAlgebra (Fin n) K) : algebraMap _ A w = π w := rfl
  have hπ_alg : Function.Surjective (algebraMap (washnitzerAlgebra (Fin n) K) A) := hπ
  obtain ⟨z₀, rfl⟩ :=
    KaehlerDifferential.map_surjective_of_surjective K K (washnitzerAlgebra (Fin n) K) A hπ_alg z
  refine ⟨z₀, ?_, ?_⟩
  · have hy : z₀ ∈ Submodule.span (washnitzerAlgebra (Fin n) K)
        (Set.range (KaehlerDifferential.D K (washnitzerAlgebra (Fin n) K))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨w, rfl⟩
      rw [KaehlerDifferential.map_D, halgW, ofKaehler_D, ofKaehler_D, mapSemilinear_d]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
    | smul w _ _ ih =>
      rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul A w, halgW, LinearMap.map_smul, ih,
        LinearMap.map_smul, mapSemilinear_smul]
  · obtain ⟨f, rfl⟩ :=
      KaehlerDifferential.linearCombination_surjective K (washnitzerAlgebra (Fin n) K) z₀
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | single b a =>
      rw [Finsupp.linearCombination_single, LinearMap.map_smul, KaehlerDifferential.map_D,
        ← IsScalarTower.algebraMap_smul A a, halgW, halgW, KaehlerDifferential.extDeriv_smul_D,
        LinearMap.map_smul, ofKaehler_D, washnitzerExtDeriv_smul_d]
      simp only [LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_mul,
        ExteriorAlgebra.map_apply_ι, ofKaehler_D, exteriorMap_ι, mapSemilinear_d]

private theorem washnitzerBasis_repr_mem_of_tmul_eq_zero {n : ℕ}
    (I : Ideal (washnitzerAlgebra (Fin n) K))
    {η : Omega K (washnitzerAlgebra (Fin n) K)}
    (h0 : ((1 : washnitzerAlgebra (Fin n) K ⧸ I) ⊗ₜ[washnitzerAlgebra (Fin n) K] η) = 0)
    (i : Fin n) : (washnitzerBasis (Fin n) K).repr η i ∈ I := by
  let ri : Omega K (washnitzerAlgebra (Fin n) K) →ₗ[washnitzerAlgebra (Fin n) K]
      (washnitzerAlgebra (Fin n) K ⧸ I) :=
    (Ideal.Quotient.mkₐ (washnitzerAlgebra (Fin n) K) I).toLinearMap ∘ₗ
      (washnitzerBasis (Fin n) K).coord i
  let φi : (washnitzerAlgebra (Fin n) K ⧸ I) ⊗[washnitzerAlgebra (Fin n) K]
      Omega K (washnitzerAlgebra (Fin n) K) →ₗ[washnitzerAlgebra (Fin n) K ⧸ I]
      (washnitzerAlgebra (Fin n) K ⧸ I) :=
    ri.liftBaseChange (washnitzerAlgebra (Fin n) K ⧸ I)
  have hφ := congrArg φi h0
  rw [map_zero, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Module.Basis.coord_apply] at hφ
  exact Ideal.Quotient.eq_zero_iff_mem.mp hφ

private theorem quotientMap_one_tmul_eq_mapSemilinear {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [IsNoetherianRing B] [Module.Finite B (Omega R B)] (I : Ideal B)
    (m : Omega R B →ₛₗ[(Ideal.Quotient.mkₐ R I).toRingHom] Omega R (B ⧸ I))
    (hm : ∀ b : B, m (d R B b) = d R (B ⧸ I) (Ideal.Quotient.mkₐ R I b)) (y : Omega R B) :
    quotientMap R B I ((1 : B ⧸ I) ⊗ₜ[B] y) = m y := by
  have hy : y ∈ Submodule.span B (Set.range (d R B)) := by rw [span_range_d]; trivial
  induction hy using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨b, rfl⟩
    rw [quotientMap_tmul_d, one_smul, hm, Ideal.Quotient.mkₐ_eq_mk]
  | zero => rw [tmul_zero, map_zero, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [tmul_add, map_add, ih₁, ih₂, map_add]
  | smul b η _ ih =>
    have ht : ((1 : B ⧸ I) ⊗ₜ[B] (b • η)) =
        (Ideal.Quotient.mkₐ R I).toRingHom b • ((1 : B ⧸ I) ⊗ₜ[B] η) := by
      rw [← smul_tmul, smul_tmul', Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Ideal.Quotient.mkₐ_eq_mk, smul_eq_mul,
        mul_one]
    rw [ht, LinearMap.map_smul, ih, m.map_smulₛₗ]

private theorem exists_ker_decomp_of_mapSemilinear_eq_zero {n : ℕ}
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A) (hπ : Function.Surjective π)
    {ω₀ : Omega K (washnitzerAlgebra (Fin n) K)} (hπ_ω₀ : mapSemilinear π ω₀ = 0) :
    ∃ x₀ : washnitzerAlgebra (Fin n) K,
      ∀ i : Fin n,
        π ((washnitzerBasis (Fin n) K).repr
            (ω₀ - d K (washnitzerAlgebra (Fin n) K) x₀) i) = 0 := by
  let I : Ideal (washnitzerAlgebra (Fin n) K) := RingHom.ker π.toRingHom
  let e : (washnitzerAlgebra (Fin n) K ⧸ I) ≃ₐ[K] A :=
    Ideal.quotientKerAlgEquivOfSurjective hπ
  have hπ_comp : π = e.toAlgHom.comp (Ideal.Quotient.mkₐ K I) :=
    AlgHom.ext fun w ↦ (Ideal.quotientKerAlgEquivOfSurjective_apply hπ w).symm
  have hkerQ : ((1 : washnitzerAlgebra (Fin n) K ⧸ I) ⊗ₜ[washnitzerAlgebra (Fin n) K] ω₀) ∈
      LinearMap.ker (quotientMap K (washnitzerAlgebra (Fin n) K) I) := by
    rw [LinearMap.mem_ker,
      quotientMap_one_tmul_eq_mapSemilinear I (mapSemilinear (Ideal.Quotient.mkₐ K I))
        (mapSemilinear_d (Ideal.Quotient.mkₐ K I)) ω₀]
    apply (congr e).injective
    rw [map_zero, congr_apply, ← mapSemilinear_comp_apply, ← hπ_comp, hπ_ω₀]
  rw [ker_quotientMap, ← range_kerCotangentToTensor] at hkerQ
  obtain ⟨c, hc⟩ := hkerQ
  obtain ⟨xI, rfl⟩ := Ideal.toCotangent_surjective I c
  rw [kerCotangentToTensor_toCotangent] at hc
  have htmul_zero : ((1 : washnitzerAlgebra (Fin n) K ⧸ I) ⊗ₜ[washnitzerAlgebra (Fin n) K]
      (ω₀ - d K (washnitzerAlgebra (Fin n) K) xI.1)) = 0 := by
    rw [tmul_sub, ← hc, sub_self]
  exact ⟨xI.1, fun i ↦ washnitzerBasis_repr_mem_of_tmul_eq_zero K I htmul_zero i⟩

private theorem ker_ofKaehler_le_ker_map_kaehlerExtDeriv :
    LinearMap.ker ((ofKaehler K A).restrictScalars K) ≤
      LinearMap.ker (((ExteriorAlgebra.map (ofKaehler K A)).toLinearMap.restrictScalars K).comp
        (KaehlerDifferential.extDeriv K A)) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  obtain ⟨n, π, hπ⟩ := IsDaggerAlgebra.exists_surjective (K := K) (A := A)
  obtain ⟨z₀, hz₀, hcomm_ext⟩ := exists_washnitzer_kaehler_lift K A π hπ z
  rw [LinearMap.comp_apply, hcomm_ext]
  set ω₀ : Omega K (washnitzerAlgebra (Fin n) K) :=
    ofKaehler K (washnitzerAlgebra (Fin n) K) z₀
  obtain ⟨x₀, hx₀⟩ := exists_ker_decomp_of_mapSemilinear_eq_zero K A π hπ (hz₀.symm.trans hz)
  set η₀ : Omega K (washnitzerAlgebra (Fin n) K) :=
    ω₀ - d K (washnitzerAlgebra (Fin n) K) x₀
  have hsum : ∑ i : Fin n,
      (washnitzerBasis (Fin n) K).repr η₀ i •
        d K (washnitzerAlgebra (Fin n) K) (washnitzerAlgebra.X (Fin n) K i) = η₀ := by
    simpa only [washnitzerBasis_apply] using (washnitzerBasis (Fin n) K).sum_repr η₀
  have hexp : ω₀ = d K (washnitzerAlgebra (Fin n) K) x₀ + ∑ i : Fin n,
      (washnitzerBasis (Fin n) K).repr η₀ i •
        d K (washnitzerAlgebra (Fin n) K) (washnitzerAlgebra.X (Fin n) K i) := by
    rw [hsum, add_comm]; exact (sub_add_cancel ω₀ _).symm
  rw [hexp, map_add, washnitzerExtDeriv_d, zero_add, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [washnitzerExtDeriv_smul_X, map_mul, exteriorMap_ι, exteriorMap_ι, mapSemilinear_d, hx₀ i,
    map_zero, map_zero, zero_mul]

/-- Universal `K`-linear degree-one exterior derivative
`Omega K A →ₗ[K] ExteriorAlgebra A (Omega K A)` descending `KaehlerDifferential.extDeriv K A`
along `Omega.ofKaehler K A` without any choice of presentation. -/
noncomputable def extDeriv : Omega K A →ₗ[K] ExteriorAlgebra A (Omega K A) :=
  ((ofKaehler K A).restrictScalars K).liftOfSurjective (ofKaehler_surjective K A)
    ⟨((ExteriorAlgebra.map (ofKaehler K A)).toLinearMap.restrictScalars K).comp
      (KaehlerDifferential.extDeriv K A), ker_ofKaehler_le_ker_map_kaehlerExtDeriv K A⟩

/-- `extDeriv K A` descends `KaehlerDifferential.extDeriv K A` along `ofKaehler K A`. -/
@[simp, grind =]
theorem extDeriv_ofKaehler (z : Ω[A⁄K]) :
    extDeriv K A (ofKaehler K A z) =
      ExteriorAlgebra.map (ofKaehler K A) (KaehlerDifferential.extDeriv K A z) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Linear-map characterization of `extDeriv K A` descending `KaehlerDifferential.extDeriv K A`
along `ofKaehler K A`. -/
theorem extDeriv_def :
    (extDeriv K A).comp ((ofKaehler K A).restrictScalars K) =
      ((ExteriorAlgebra.map (ofKaehler K A)).toLinearMap.restrictScalars K).comp
        (KaehlerDifferential.extDeriv K A) :=
  LinearMap.ext (extDeriv_ofKaehler K A)

variable {K A}

/-- Action of `extDeriv K A` on generators `a • d K A b` is `ι (d K A a) * ι (d K A b)`. -/
@[simp, grind =]
theorem extDeriv_smul_d (a b : A) :
    extDeriv K A (a • d K A b) =
      ExteriorAlgebra.ι A (d K A a) * ExteriorAlgebra.ι A (d K A b) := by
  have ha : a • d K A b = ofKaehler K A (a • KaehlerDifferential.D K A b) := by
    rw [LinearMap.map_smul, ofKaehler_D]
  rw [ha, extDeriv_ofKaehler, KaehlerDifferential.extDeriv_smul_D, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ofKaehler_D, ofKaehler_D]

/-- `extDeriv K A` vanishes on exact `1`-forms `d K A b`. -/
@[simp, grind =]
theorem extDeriv_d (b : A) : extDeriv K A (d K A b) = 0 := by
  rw [← ofKaehler_D, extDeriv_ofKaehler, KaehlerDifferential.extDeriv_D, map_zero]

/-- `A`-scalar Leibniz rule for `Omega.extDeriv K A`. -/
theorem extDeriv_smul (a : A) (ω : Omega K A) :
    extDeriv K A (a • ω) =
      ExteriorAlgebra.ι A (d K A a) * ExteriorAlgebra.ι A ω + a • extDeriv K A ω := by
  obtain ⟨z, rfl⟩ := ofKaehler_surjective K A ω
  rw [← LinearMap.map_smul, extDeriv_ofKaehler, KaehlerDifferential.extDeriv_smul, map_add,
    map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ofKaehler_D,
    AlgHom.map_smul_of_tower, extDeriv_ofKaehler]

/-- Every value `extDeriv K A ω` lies in the second exterior power `⋀[A]^2 (Omega K A)`. -/
theorem extDeriv_mem_exteriorPower_two (ω : Omega K A) :
    extDeriv K A ω ∈ ⋀[A]^2 (Omega K A) := by
  have hmem : ω ∈ Submodule.span A (Set.range (d K A)) := by rw [span_range_d]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨b, rfl⟩; rw [extDeriv_d]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | smul a η _ ih =>
    rw [extDeriv_smul]
    exact add_mem
      (SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Submodule.smul_mem _ a ih)

variable (K A) in
/-- Existence and uniqueness of `extDeriv K A` characterized on generators `a • d K A b`. -/
theorem existsUnique_extDeriv :
    ∃! L : Omega K A →ₗ[K] ExteriorAlgebra A (Omega K A),
      ∀ a b : A, L (a • d K A b) =
        ExteriorAlgebra.ι A (d K A a) * ExteriorAlgebra.ι A (d K A b) := by
  refine ⟨extDeriv K A, fun a b ↦ extDeriv_smul_d a b, fun L hL ↦ LinearMap.ext fun ω ↦ ?_⟩
  suffices ∀ a : A, L (a • ω) = extDeriv K A (a • ω) by simpa using this 1
  have hmem : ω ∈ Submodule.span A (Set.range (d K A)) := by rw [span_range_d]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨b, rfl⟩; exact fun a ↦ (hL a b).trans (extDeriv_smul_d a b).symm
  | zero => intro a; simp
  | add _ _ _ _ ih₁ ih₂ => intro a; rw [smul_add, map_add, map_add, ih₁ a, ih₂ a]
  | smul c _ _ ih => intro a; rw [← mul_smul, ih (a * c)]

variable (K A) in
/-- **Overconvergent exterior differential** `d^∧_{A/K}` on `ExteriorAlgebra A (Omega K A)`: the
canonical presentation-independent `K`-linear graded derivation of degree `+1` extending `d K A`
and `extDeriv K A`. -/
noncomputable def exteriorDiff :
    ExteriorAlgebra A (Omega K A) →ₗ[K] ExteriorAlgebra A (Omega K A) :=
  (InvoluteJet.liftGradedDerivation (d K A) (extDeriv K A) extDeriv_smul
    extDeriv_mem_exteriorPower_two).1

/-- On `0`-forms `algebraMap A _ a`, `exteriorDiff K A` equals `ExteriorAlgebra.ι A (d K A a)`. -/
@[simp, grind =]
theorem exteriorDiff_algebraMap (a : A) :
    exteriorDiff K A (algebraMap A (ExteriorAlgebra A (Omega K A)) a) =
      ExteriorAlgebra.ι A (d K A a) :=
  (InvoluteJet.liftGradedDerivation (d K A) (extDeriv K A) extDeriv_smul
    extDeriv_mem_exteriorPower_two).2.1 a

/-- On `1`-forms `ExteriorAlgebra.ι A ω`, `exteriorDiff K A` equals `extDeriv K A ω`. -/
@[simp, grind =]
theorem exteriorDiff_ι (ω : Omega K A) :
    exteriorDiff K A (ExteriorAlgebra.ι A ω) = extDeriv K A ω :=
  (InvoluteJet.liftGradedDerivation (d K A) (extDeriv K A) extDeriv_smul
    extDeriv_mem_exteriorPower_two).2.2.1 ω

/-- `exteriorDiff K A` vanishes on exact `1`-forms `ExteriorAlgebra.ι A (d K A a)`. -/
@[grind =]
theorem exteriorDiff_ι_d (a : A) :
    exteriorDiff K A (ExteriorAlgebra.ι A (d K A a)) = 0 := by
  rw [exteriorDiff_ι, extDeriv_d]

/-- `exteriorDiff K A` annihilates the unit `1`. -/
@[simp]
theorem exteriorDiff_one : exteriorDiff K A 1 = 0 := by
  simpa using exteriorDiff_algebraMap (K := K) (A := A) 1

/-- Graded Koszul Leibniz rule for `Omega.exteriorDiff K A` with respect to `involute`. -/
theorem exteriorDiff_mul (x y : ExteriorAlgebra A (Omega K A)) :
    exteriorDiff K A (x * y) =
      exteriorDiff K A x * y +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm A (Omega K A))) x *
          exteriorDiff K A y :=
  (InvoluteJet.liftGradedDerivation (d K A) (extDeriv K A) extDeriv_smul
    extDeriv_mem_exteriorPower_two).2.2.2 x y

/-- Graded Koszul Leibniz rule `d(x ∧ y) = d x ∧ y + (-1)^p x ∧ d y` on `⋀[A]^p (Omega K A)`. -/
theorem exteriorDiff_mul_of_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra A (Omega K A)}
    (hx : x ∈ ⋀[A]^p (Omega K A)) (y : ExteriorAlgebra A (Omega K A)) :
    exteriorDiff K A (x * y) =
      exteriorDiff K A x * y + (-1 : A) ^ p • (x * exteriorDiff K A y) := by
  rw [exteriorDiff_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx, smul_mul_assoc]

/-- `A`-scalar Leibniz rule `d(a • x) = ι(d a) * x + a • d x` on `ExteriorAlgebra A (Omega K A)`. -/
theorem exteriorDiff_smul (a : A) (x : ExteriorAlgebra A (Omega K A)) :
    exteriorDiff K A (a • x) =
      ExteriorAlgebra.ι A (d K A a) * x + a • exteriorDiff K A x := by
  rw [Algebra.smul_def, exteriorDiff_mul, exteriorDiff_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def]

/-- `exteriorDiff K A` raises exterior degree by `+1`: it maps `⋀[A]^p (Omega K A)` into
`⋀[A]^(p + 1) (Omega K A)`. -/
theorem exteriorDiff_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra A (Omega K A)}
    (hx : x ∈ ⋀[A]^p (Omega K A)) :
    exteriorDiff K A x ∈ ⋀[A]^(p + 1) (Omega K A) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [exteriorDiff_algebraMap]
    exact TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
  | add x y i _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨ω, rfl⟩ := hm
    rw [exteriorDiff_mul_of_mem_exteriorPower
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (R := A) ω),
      exteriorDiff_ι, pow_one, neg_one_smul]
    have h₁ : extDeriv K A ω * x ∈ ⋀[A]^(2 + i) (Omega K A) :=
      SetLike.mul_mem_graded (extDeriv_mem_exteriorPower_two ω) hx
    have h2i : 2 + i = i.succ + 1 := by omega
    rw [h2i] at h₁
    exact add_mem h₁ (neg_mem (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower ω ih))

/-- `exteriorDiff K A` anticommutes with `CliffordAlgebra.involute`. -/
theorem involute_exteriorDiff (x : ExteriorAlgebra A (Omega K A)) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm A (Omega K A))) (exteriorDiff K A x) =
      -exteriorDiff K A (CliffordAlgebra.involute (Q := (0 : QuadraticForm A (Omega K A))) x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, exteriorDiff_algebraMap]
    exact CliffordAlgebra.involute_ι _
  | ι ω =>
    change CliffordAlgebra.involute (exteriorDiff K A (ExteriorAlgebra.ι A ω)) =
      -exteriorDiff K A (CliffordAlgebra.involute (ExteriorAlgebra.ι A ω))
    rw [CliffordAlgebra.involute_ι, map_neg, neg_neg, exteriorDiff_ι,
      TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower (extDeriv_mem_exteriorPower_two ω)]
    norm_num
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | mul x y hx hy =>
    rw [exteriorDiff_mul, map_add, map_mul, map_mul, hx, hy, map_mul, exteriorDiff_mul,
      CliffordAlgebra.involute_involute, neg_mul, mul_neg, neg_add]

/-- Pointwise square-zero law `exteriorDiff K A (exteriorDiff K A x) = 0`. -/
@[simp, grind =]
theorem exteriorDiff_exteriorDiff (x : ExteriorAlgebra A (Omega K A)) :
    exteriorDiff K A (exteriorDiff K A x) = 0 := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a => rw [exteriorDiff_algebraMap, exteriorDiff_ι_d]
  | ι ω =>
    change exteriorDiff K A (exteriorDiff K A (ExteriorAlgebra.ι A ω)) = 0
    rw [exteriorDiff_ι]
    have hmem : ω ∈ Submodule.span A (Set.range (d K A)) := by rw [span_range_d]; trivial
    induction hmem using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨b, rfl⟩; rw [extDeriv_d, map_zero]
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
    | smul a η _ ih =>
      rw [extDeriv_smul, map_add, exteriorDiff_mul, exteriorDiff_ι_d, zero_mul, zero_add,
        CliffordAlgebra.involute_ι, exteriorDiff_ι, exteriorDiff_smul, ih, smul_zero, add_zero,
        neg_mul, neg_add_cancel]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy =>
    rw [exteriorDiff_mul, map_add, exteriorDiff_mul, exteriorDiff_mul, hx, hy, zero_mul, mul_zero,
      zero_add, add_zero, involute_exteriorDiff, neg_mul, neg_add_cancel]

variable (K A) in
/-- Square-zero identity `exteriorDiff K A ∘ₗ exteriorDiff K A = 0`. -/
@[simp]
theorem exteriorDiff_comp_exteriorDiff :
    (exteriorDiff K A).comp (exteriorDiff K A) = 0 :=
  LinearMap.ext exteriorDiff_exteriorDiff

variable (K A) in
/-- **Existence and uniqueness of `exteriorDiff K A`**: `exteriorDiff K A` is the unique `K`-linear
graded derivation on `ExteriorAlgebra A (Omega K A)` extending `d K A` and `extDeriv K A`. -/
theorem existsUnique_exteriorDiff :
    ∃! D : ExteriorAlgebra A (Omega K A) →ₗ[K] ExteriorAlgebra A (Omega K A),
      (∀ a : A, D (algebraMap A (ExteriorAlgebra A (Omega K A)) a) =
        ExteriorAlgebra.ι A (d K A a)) ∧
      (∀ ω : Omega K A, D (ExteriorAlgebra.ι A ω) = extDeriv K A ω) ∧
      (∀ (p : ℕ) (x : ExteriorAlgebra A (Omega K A)), x ∈ ⋀[A]^p (Omega K A) →
        ∀ y : ExteriorAlgebra A (Omega K A),
          D (x * y) = D x * y + (-1 : A) ^ p • (x * D y)) := by
  refine ⟨exteriorDiff K A, ⟨exteriorDiff_algebraMap, exteriorDiff_ι,
    fun p x hx y ↦ exteriorDiff_mul_of_mem_exteriorPower hx y⟩, ?_⟩
  rintro D ⟨halg, hι, hmul⟩
  ext x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a => exact (halg a).trans (exteriorDiff_algebraMap a).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x ω ih =>
    change D (ExteriorAlgebra.ι A ω * x) = exteriorDiff K A (ExteriorAlgebra.ι A ω * x)
    have hω := TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (R := A) ω
    rw [hmul 1 _ hω x, exteriorDiff_mul_of_mem_exteriorPower hω x, hι ω, exteriorDiff_ι, ih]

end ExtDerivAndExteriorDiff

section CoordinateFormula

variable {σ K : Type*} [LinearOrder σ]
  [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W" => washnitzerAlgebra σ K

/-- `exteriorDiff K W` vanishes on every exterior-basis monomial of `washnitzerAlgebra σ K`. -/
@[simp]
theorem exteriorDiff_washnitzer_basis [Finite σ] (S : Finset σ) :
    exteriorDiff K W ((washnitzerBasis σ K).ExteriorAlgebra S) = 0 := by
  rw [(washnitzerBasis σ K).exteriorAlgebra_eq_prod_map_sort]
  have hlist : ∀ L : List σ,
      exteriorDiff K W (((L.map (washnitzerBasis σ K)).map (ExteriorAlgebra.ι W)).prod) = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, washnitzerBasis_apply]
      rw [exteriorDiff_mul, exteriorDiff_ι_d, zero_mul, zero_add, ih, mul_zero]
  exact hlist S.sort

/-- Coordinate formula for `Omega.exteriorDiff K W` on exterior-basis monomials of
`W = washnitzerAlgebra σ K`:
`exteriorDiff (f • dX_S) = ∑ i, ι(d Xᵢ) * (∂f/∂Xᵢ • dX_S)`. -/
@[simp, grind =]
theorem exteriorDiff_washnitzer_smul_basis [Fintype σ] (f : W) (S : Finset σ) :
    exteriorDiff K W (f • (washnitzerBasis σ K).ExteriorAlgebra S) =
      ∑ i : σ, ExteriorAlgebra.ι W (d K W (washnitzerAlgebra.X σ K i)) *
        (washnitzerAlgebra.pderiv σ K i f • (washnitzerBasis σ K).ExteriorAlgebra S) := by
  rw [exteriorDiff_smul, exteriorDiff_washnitzer_basis, smul_zero, add_zero, d_eq_sum, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, smul_mul_assoc, mul_smul_comm]

end CoordinateFormula

end TauCeti.Dagger.Omega
