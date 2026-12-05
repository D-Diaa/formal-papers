module
public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Thorne Adequate Subgroups of $\mathrm{GL}_n(k)$, Mazur Rigidity, and Coprime-Order Adequacy

This module develops Jack Thorne's theory of *adequate subgroups* of $\mathrm{GL}_n(k)$ over a
field $k$ (J. Thorne, *J. Inst. Math. Jussieu* **11** (2012), Definition 2.3 and Lemma 2.4),
establishing its structural representation-theoretic consequences, its bridge to Mazur's scalar
centralizer condition and Schlessinger's Condition $(H_4)$ on Galois deformation functors, the
coprime-order Maschke–separability adequacy criterion, unconditional rank-$1$ and non-abelian
rank-$2$ dihedral examples, and Borel/unipotent sharpness counterexamples.

## Main declarations

* `TrivialHMod`, `AdZeroHMod`, `semisimpleSubgroupCarrier`, `IsThorneAdequate`,
  `firstCohomologyTrivialLinearEquiv`: subgroup modules, semisimple carrier, and Thorne adequacy.
* `IsThorneAdequate.span_subgroup_eq_top`, `IsThorneAdequate.irreducible_stdRep`,
  `IsThorneAdequate.commutant_eq_scalar`, `hasScalarCentralizer_of_isThorneAdequate_range`,
  `h4_deformationFunctor_of_isThorneAdequate_range`, `fixedPoints_adZero_eq_bot`:
  irreducibility, centralizer rigidity, Mazur $(H_4)$ bridge, and adjoint $H^0$/$H^1$ vanishing.
* `subsingleton_firstCohomology_of_card_ne_zero`, `isSemisimple_of_pow_eq_one_of_ne_zero`,
  `isThorneAdequate_of_card_ne_zero_of_span_eq_top`: Maschke averaging and Thorne's Lemma 2.4.
* `isThorneAdequate_bot_fin_one`, `isThorneAdequate_top_fin_one_zmod_three`,
  `dihedralEightSubgroup`, `isThorneAdequate_dihedralEight`, `borelTwoSubgroup`,
  `not_isThorneAdequate_borelTwoSubgroup`, `unipotentTwoSubgroup`,
  `not_isThorneAdequate_unipotentTwoSubgroup`: positive examples and sharpness counterexamples.
-/

@[expose] public section
open Polynomial
namespace NumberTheory.ModularityLifting.ThorneAdequacy

/-! ### 1. Subgroup conjugation modules and semisimple matrix carrier -/
/-- The trivial $k[H]$-module associated to a subgroup $H \le \mathrm{GL}_n(k)$, wrapping $k$ with
the trivial action $h \cdot x = x$. -/
@[ext] structure TrivialHMod (k : Type*) [Semiring k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) where
  /-- Construct an element of `TrivialHMod k H` from a scalar in `k`. -/
  ofVal ::
  /-- Underlying scalar in `k`. -/
  val : k

namespace TrivialHMod
/-- Additive commutative group structure on `TrivialHMod k H` inherited from `k`. -/
instance instAddCommGroup (k : Type*) [Ring k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    AddCommGroup (TrivialHMod k H) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := TrivialHMod.ext (add_assoc _ _ _)
  zero_add _ := TrivialHMod.ext (zero_add _)
  add_zero _ := TrivialHMod.ext (add_zero _)
  nsmul_zero _ := TrivialHMod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := TrivialHMod.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TrivialHMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TrivialHMod.ext (zero_zsmul _)
  zsmul_succ' _ _ := TrivialHMod.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TrivialHMod.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TrivialHMod.ext (neg_add_cancel _)
  add_comm _ _ := TrivialHMod.ext (add_comm _ _)

/-- Left `k`-module structure on `TrivialHMod k H` via multiplication in `k`. -/
instance instModule (k : Type*) [Ring k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Module k (TrivialHMod k H) where
  smul c x := ⟨c * x.val⟩
  one_smul _ := TrivialHMod.ext (one_mul _)
  mul_smul _ _ _ := TrivialHMod.ext (mul_assoc _ _ _)
  smul_zero _ := TrivialHMod.ext (mul_zero _)
  smul_add _ _ _ := TrivialHMod.ext (mul_add _ _ _)
  add_smul _ _ _ := TrivialHMod.ext (add_mul _ _ _)
  zero_smul _ := TrivialHMod.ext (zero_mul _)

/-- Trivial distributive action $h \cdot x = x$ of $H$ on `TrivialHMod k H`. -/
instance instDistribMulAction (k : Type*) [Ring k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    DistribMulAction H (TrivialHMod k H) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Commutativity of the trivial $H$-action and $k$-scalar multiplication on `TrivialHMod k H`. -/
instance instSMulCommClass (k : Type*) [Ring k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    SMulCommClass H k (TrivialHMod k H) := ⟨fun _ _ _ ↦ rfl⟩
section Ring
variable {k : Type*} [Ring k] {n : ℕ} {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
@[simp] theorem val_ofVal (c : k) : (ofVal (H := H) c).val = c := rfl

@[simp] theorem ofVal_val (x : TrivialHMod k H) : ofVal x.val = x := rfl

@[simp] theorem val_zero : (0 : TrivialHMod k H).val = 0 := rfl

@[simp] theorem val_add (x y : TrivialHMod k H) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : TrivialHMod k H) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : TrivialHMod k H) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (c : k) (x : TrivialHMod k H) : (c • x).val = c * x.val := rfl

/-- Every element of $H$ acts trivially on `TrivialHMod k H`. -/
@[simp] theorem smul_def (h : H) (x : TrivialHMod k H) : h • x = x := rfl
end Ring

end TrivialHMod

/-- The trace-zero adjoint $k[H]$-module $\mathrm{ad}^0_n(k)$ of a subgroup
$H \le \mathrm{GL}_n(k)$, consisting of matrices $X \in M_n(k)$ of trace zero equipped with matrix
conjugation $h \cdot X = h X h^{-1}$. -/
@[ext] structure AdZeroHMod (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) where
  /-- Construct an element of `AdZeroHMod k n H` from a trace-zero matrix. -/
  mk ::
  /-- Underlying $n \times n$ matrix over $k$. -/
  val : Matrix (Fin n) (Fin n) k
  /-- Proof that the underlying matrix has trace zero. -/
  trace_eq_zero : val.trace = 0

namespace AdZeroHMod

/-- Equivalence identifying `AdZeroHMod k n H` with `{X : Matrix (Fin n) (Fin n) k // X.trace = 0}`.
-/
def equivTracelessSubtype (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    AdZeroHMod k n H ≃ {X : Matrix (Fin n) (Fin n) k // X.trace = 0} where
  toFun x := ⟨x.val, x.trace_eq_zero⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise additive commutative group structure on `AdZeroHMod k n H`. -/
instance instAddCommGroup (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    AddCommGroup (AdZeroHMod k n H) where
  zero := ⟨0, Matrix.trace_zero (Fin n) k⟩
  add x y := ⟨x.val + y.val, by rw [Matrix.trace_add, x.trace_eq_zero, y.trace_eq_zero, add_zero]⟩
  neg x := ⟨-x.val, by rw [Matrix.trace_neg, x.trace_eq_zero, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by rw [Matrix.trace_sub, x.trace_eq_zero, y.trace_eq_zero, sub_zero]⟩
  nsmul m x := ⟨m • x.val, by rw [Matrix.trace_smul, x.trace_eq_zero, smul_zero]⟩
  zsmul m x := ⟨m • x.val, by rw [Matrix.trace_smul, x.trace_eq_zero, smul_zero]⟩
  add_assoc _ _ _ := AdZeroHMod.ext (add_assoc _ _ _)
  zero_add _ := AdZeroHMod.ext (zero_add _)
  add_zero _ := AdZeroHMod.ext (add_zero _)
  nsmul_zero _ := AdZeroHMod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := AdZeroHMod.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := AdZeroHMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AdZeroHMod.ext (zero_zsmul _)
  zsmul_succ' _ _ := AdZeroHMod.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AdZeroHMod.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := AdZeroHMod.ext (neg_add_cancel _)
  add_comm _ _ := AdZeroHMod.ext (add_comm _ _)

/-- Entrywise `k`-module structure on `AdZeroHMod k n H`. -/
instance instModule (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Module k (AdZeroHMod k n H) where
  smul c x := ⟨c • x.val, by rw [Matrix.trace_smul, x.trace_eq_zero, smul_zero]⟩
  one_smul _ := AdZeroHMod.ext (one_smul k _)
  mul_smul _ _ _ := AdZeroHMod.ext (mul_smul _ _ _)
  smul_zero _ := AdZeroHMod.ext (smul_zero _)
  smul_add _ _ _ := AdZeroHMod.ext (smul_add _ _ _)
  add_smul _ _ _ := AdZeroHMod.ext (add_smul _ _ _)
  zero_smul _ := AdZeroHMod.ext (zero_smul k _)

/-- Distributive left conjugation action $h \cdot X = h X h^{-1}$ of $H$ on `AdZeroHMod k n H`. -/
instance instDistribMulAction (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    DistribMulAction H (AdZeroHMod k n H) where
  smul h x := ⟨h.1.val * x.val * h.1⁻¹.val, by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul h.1, Matrix.one_mul,
      x.trace_eq_zero]⟩
  one_smul x := AdZeroHMod.ext <| by
    change (1 : Matrix.GeneralLinearGroup (Fin n) k).val * x.val *
      (1 : Matrix.GeneralLinearGroup (Fin n) k)⁻¹.val = x.val
    simp
  mul_smul g h x := AdZeroHMod.ext <| by
    change (g.1 * h.1).val * x.val * (g.1 * h.1)⁻¹.val =
      g.1.val * (h.1.val * x.val * h.1⁻¹.val) * g.1⁻¹.val
    rw [mul_inv_rev]
    simp [Matrix.mul_assoc]
  smul_zero h := AdZeroHMod.ext <| by
    change h.1.val * 0 * h.1⁻¹.val = 0
    simp
  smul_add h x y := AdZeroHMod.ext <| by
    change h.1.val * (x.val + y.val) * h.1⁻¹.val =
      h.1.val * x.val * h.1⁻¹.val + h.1.val * y.val * h.1⁻¹.val
    rw [Matrix.mul_add, Matrix.add_mul]

/-- Conjugation by $H$ on `AdZeroHMod k n H` commutes with $k$-scalar multiplication. -/
instance instSMulCommClass (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    SMulCommClass H k (AdZeroHMod k n H) :=
  ⟨fun h c x ↦ AdZeroHMod.ext <| by
    change h.1.val * (c • x.val) * h.1⁻¹.val = c • (h.1.val * x.val * h.1⁻¹.val)
    rw [Matrix.mul_smul, Matrix.smul_mul]⟩
section CommRing
variable {k : Type*} [CommRing k] {n : ℕ} {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
/-- The underlying matrix of any element of `AdZeroHMod k n H` has trace zero. -/
@[simp] theorem trace_val (x : AdZeroHMod k n H) : x.val.trace = 0 := x.trace_eq_zero

@[simp] theorem equivTracelessSubtype_apply_coe (x : AdZeroHMod k n H) :
    (equivTracelessSubtype k n H x : Matrix (Fin n) (Fin n) k) = x.val := rfl

@[simp] theorem val_zero : (0 : AdZeroHMod k n H).val = 0 := rfl

@[simp] theorem val_add (x y : AdZeroHMod k n H) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : AdZeroHMod k n H) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : AdZeroHMod k n H) : (x - y).val = x.val - y.val := rfl

/-- Underlying matrix of $k$-scalar multiplication on `AdZeroHMod k n H`. -/
@[simp] theorem val_smul (c : k) (x : AdZeroHMod k n H) : (c • x).val = c • x.val := rfl

/-- Underlying matrix of the conjugation $H$-action on `AdZeroHMod k n H`. -/
@[simp] theorem val_conj_smul (h : H) (x : AdZeroHMod k n H) :
    (h • x).val = h.1.val * x.val * h.1⁻¹.val := rfl
end CommRing

end AdZeroHMod

/-- Set of matrices in $M_n(k)$ arising from elements $h \in H$ whose associated linear
endomorphism `Matrix.toLin' h.val` of $k^n$ is semisimple (`Module.End.IsSemisimple`). -/
def semisimpleSubgroupCarrier (k : Type*) [Field k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  {A | ∃ h ∈ H, A = h.val ∧ Module.End.IsSemisimple (Matrix.toLin' A)}

@[simp] theorem mem_semisimpleSubgroupCarrier_iff {k : Type*} [Field k] {n : ℕ}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} {A : Matrix (Fin n) (Fin n) k} :
    A ∈ semisimpleSubgroupCarrier k n H ↔
      ∃ h ∈ H, A = h.val ∧ Module.End.IsSemisimple (Matrix.toLin' A) := Iff.rfl

/-- The identity matrix always belongs to `semisimpleSubgroupCarrier k n H`. -/
theorem one_mem_semisimpleSubgroupCarrier (k : Type*) [Field k] (n : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ semisimpleSubgroupCarrier k n H :=
  ⟨1, H.one_mem, rfl, (Matrix.toLin'_one (R := k) (n := Fin n)).symm ▸ Module.End.isSemisimple_id⟩

/-! ### 2. Thorne's adequacy definition and character-group characterizations -/
/-- **Thorne adequacy** of a subgroup $H \le \mathrm{GL}_n(k)$ over a field $k$
(J. Thorne, *J. Inst. Math. Jussieu* **11** (2012), Definition 2.3). -/
structure IsThorneAdequate (k : Type*) [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Prop where
  /-- Vanishing of degree-one cohomology $H^1(H, k) = 0$ with trivial $k$-coefficients. -/
  h1_trivial : Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H))
  /-- Vanishing of degree-one trace-zero adjoint cohomology $H^1(H, \mathrm{ad}^0_n(k)) = 0$. -/
  h1_adZero : Subsingleton (NumberTheory.FirstCohomology H (AdZeroHMod k n H))
  /-- The semisimple elements of $H$ span the full matrix algebra $M_n(k)$ over $k$. -/
  span_semisimple_eq_top : Submodule.span k (semisimpleSubgroupCarrier k n H) = ⊤

/-- Unfolding equivalence for `IsThorneAdequate`. -/
theorem isThorneAdequate_iff {k : Type*} [Field k] {n : ℕ}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} :
    IsThorneAdequate k H ↔
      Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H)) ∧
        Subsingleton (NumberTheory.FirstCohomology H (AdZeroHMod k n H)) ∧
        Submodule.span k (semisimpleSubgroupCarrier k n H) = ⊤ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

section TrivialCohomology
variable {k : Type*} [Field k] {n : ℕ} (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
/-- Canonical $k$-linear isomorphism $H^1(H, k) \simeq_k \mathrm{Hom}(\mathrm{Additive}(H), k)$. -/
noncomputable def firstCohomologyTrivialLinearEquiv :
    NumberTheory.FirstCohomology H (TrivialHMod k H) ≃ₗ[k] (Additive H →+ k) :=
  (LinearEquiv.ofBijective (NumberTheory.firstCohomologyLinearMk k H (TrivialHMod k H))
    ⟨by
      rw [← LinearMap.ker_eq_bot, NumberTheory.ker_firstCohomologyLinearMk,
        NumberTheory.oneCoboundarySubmodule_eq_bot_of_smul_eq_self (fun _ _ ↦ rfl)]
      ext z
      exact ⟨fun hz ↦ Subtype.ext hz, fun hz : z = 0 ↦ hz.symm ▸ zero_mem _⟩,
      NumberTheory.firstCohomologyLinearMk_surjective⟩).symm.trans
    { toFun := fun z ↦ ⟨⟨fun x ↦ (z.1 (Additive.toMul x)).val, by
        change (z.1 (1 : H)).val = 0
        rw [z.2.map_one, TrivialHMod.val_zero]⟩, fun x y ↦ by
        change (z.1 (Additive.toMul x * Additive.toMul y)).val = _
        rw [z.2 (Additive.toMul x) (Additive.toMul y), TrivialHMod.val_add, TrivialHMod.smul_def]⟩
      invFun := fun f ↦ ⟨fun h ↦ ⟨f (Additive.ofMul h)⟩, fun g h ↦ TrivialHMod.ext <| by
        change f (Additive.ofMul (g * h)) = f (Additive.ofMul g) + f (Additive.ofMul h)
        rw [ofMul_mul, map_add]⟩
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
      right_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
variable {H}
/-- Vanishing of $H^1(H, k)$ is equivalent to `∀ f : Additive H →+ k, f = 0`. -/
theorem subsingleton_firstCohomology_trivialHMod_iff_additiveHom_eq_zero :
    Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H)) ↔
      ∀ f : Additive H →+ k, f = 0 := by
  rw [Equiv.subsingleton_congr (firstCohomologyTrivialLinearEquiv H).toEquiv]
  exact ⟨fun _ f ↦ Subsingleton.elim f 0, fun h ↦ ⟨fun f g ↦ (h f).trans (h g).symm⟩⟩

/-- Vanishing of $H^1(H, k)$ is equivalent to `∀ φ : H →* Multiplicative k, φ = 1`. -/
theorem subsingleton_firstCohomology_trivialHMod_iff_monoidHom_eq_one :
    Subsingleton (NumberTheory.FirstCohomology H (TrivialHMod k H)) ↔
      ∀ φ : H →* Multiplicative k, φ = 1 := by
  rw [subsingleton_firstCohomology_trivialHMod_iff_additiveHom_eq_zero]
  refine ⟨fun h φ ↦ ?_, fun h f ↦ ?_⟩
  · let f : Additive H →+ k := ⟨⟨fun x ↦ Multiplicative.toAdd (φ (Additive.toMul x)), by
      change Multiplicative.toAdd (φ 1) = 0
      simp⟩, fun x y ↦ by
      change Multiplicative.toAdd (φ (Additive.toMul x * Additive.toMul y)) = _
      rw [map_mul, toAdd_mul]⟩
    ext x
    exact Multiplicative.toAdd.injective (DFunLike.congr_fun (h f) (Additive.ofMul x))
  · let φ : H →* Multiplicative k := ⟨⟨fun x ↦ Multiplicative.ofAdd (f (Additive.ofMul x)), by
      change Multiplicative.ofAdd (f 0) = 1
      simp⟩, fun x y ↦ by
      change Multiplicative.ofAdd (f (Additive.ofMul (x * y))) = _
      rw [ofMul_mul, map_add, ofAdd_add]⟩
    ext x
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun (h φ) (Additive.toMul x))

/-- If `IsThorneAdequate k H`, every additive character `Additive H →+ k` vanishes. -/
theorem IsThorneAdequate.additiveHom_eq_zero (hH : IsThorneAdequate k H) (f : Additive H →+ k) :
    f = 0 := subsingleton_firstCohomology_trivialHMod_iff_additiveHom_eq_zero.mp hH.h1_trivial f

/-- If `IsThorneAdequate k H`, every homomorphism `H →* Multiplicative k` is trivial. -/
theorem IsThorneAdequate.monoidHom_eq_one (hH : IsThorneAdequate k H)
    (φ : H →* Multiplicative k) : φ = 1 :=
  subsingleton_firstCohomology_trivialHMod_iff_monoidHom_eq_one.mp hH.h1_trivial φ
end TrivialCohomology

/-! ### 3. Structural consequences and Mazur–Schlessinger deformation bridge -/
/-- The $R$-submodule of matrices in $M_m(R)$ commuting with a fixed matrix $C \in M_m(R)$. -/
def matrixCentralizerSubmodule (R : Type*) [CommRing R] (m : ℕ)
    (C : Matrix (Fin m) (Fin m) R) : Submodule R (Matrix (Fin m) (Fin m) R) where
  carrier := {A | A * C = C * A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq, Matrix.add_mul, Matrix.mul_add, hA, hB]
  smul_mem' r {A} hA := by rw [Set.mem_ofPred_eq, Matrix.smul_mul, Matrix.mul_smul, hA]

@[simp] theorem mem_matrixCentralizerSubmodule_iff {R : Type*} [CommRing R] {m : ℕ}
    {C A : Matrix (Fin m) (Fin m) R} : A ∈ matrixCentralizerSubmodule R m C ↔ A * C = C * A :=
  Iff.rfl

/-- Every matrix $C \in M_m(R)$ commuting with all matrices in $M_m(R)$ is scalar. -/
theorem eq_scalar_of_commute_all {R : Type*} [CommRing R] {m : ℕ} (C : Matrix (Fin m) (Fin m) R)
    (hC : ∀ A : Matrix (Fin m) (Fin m) R, A * C = C * A) :
    ∃ c : R, C = Matrix.scalar (Fin m) c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Matrix.ext fun i ↦ Fin.elim0 i⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨C i₀ i₀, Matrix.ext fun j b ↦ ?_⟩
    have hE := congrFun (congrFun (hC (Matrix.single i₀ j (1 : R))) i₀) b
    have hLHS : (Matrix.single i₀ j (1 : R) * C) i₀ b = C j b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · exact fun l _ hlj ↦ by simp [Ne.symm hlj]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    have hRHS : (C * Matrix.single i₀ j (1 : R)) i₀ b = if j = b then C i₀ i₀ else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · by_cases hjb : j = b
        · subst hjb
          simp
        · simp [hjb]
      · exact fun l _ hli ↦ by simp [Ne.symm hli]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i₀))
    rw [hLHS, hRHS] at hE
    rw [hE, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- If a subset $S \subseteq M_m(R)$ spans $M_m(R)$ over $R$, any matrix commuting with all of $S$
is scalar. -/
theorem eq_scalar_of_commute_of_span_eq_top {R : Type*} [CommRing R] {m : ℕ}
    {S : Set (Matrix (Fin m) (Fin m) R)} (hS : Submodule.span R S = ⊤)
    (C : Matrix (Fin m) (Fin m) R) (hC : ∀ A ∈ S, A * C = C * A) :
    ∃ c : R, C = Matrix.scalar (Fin m) c := by
  have htop : (⊤ : Submodule R (Matrix (Fin m) (Fin m) R)) ≤ matrixCentralizerSubmodule R m C :=
    hS ▸ Submodule.span_le.mpr fun A hA ↦ hC A hA
  exact eq_scalar_of_commute_all C fun A ↦ htop Submodule.mem_top

section StructuralConsequences
variable {k : Type*} [Field k] {n : ℕ}
/-- Every matrix in `semisimpleSubgroupCarrier k n H` belongs to `{A | ∃ h ∈ H, A = h.val}`. -/
theorem semisimpleSubgroupCarrier_subset_subgroupCarrier
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    semisimpleSubgroupCarrier k n H ⊆ {A | ∃ h ∈ H, A = h.val} := fun _ ⟨h, hh, hA, _⟩ ↦ ⟨h, hh, hA⟩

/-- If `IsThorneAdequate k H`, the $k$-linear span of all matrices in $H$ equals $M_n(k)$. -/
theorem IsThorneAdequate.span_subgroup_eq_top
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} (hH : IsThorneAdequate k H) :
    Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, A = h.val} = ⊤ :=
  eq_top_iff.mpr <| hH.span_semisimple_eq_top ▸
    Submodule.span_mono (semisimpleSubgroupCarrier_subset_subgroupCarrier H)

/-- **Irreducibility of the standard representation.** If `IsThorneAdequate k H`, every
$H$-invariant $k$-subspace $W \le (Fin n → k)$ equals `⊥` or `⊤`. -/
theorem IsThorneAdequate.irreducible_stdRep {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsThorneAdequate k H) (W : Submodule k (Fin n → k))
    (hW : ∀ h ∈ H, ∀ v ∈ W, h.val.mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hne ↦ eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  let ev : Matrix (Fin n) (Fin n) k →ₗ[k] (Fin n → k) :=
    ⟨⟨fun A ↦ A.mulVec v, fun A B ↦ Matrix.add_mulVec A B v⟩, fun c A ↦ Matrix.smul_mulVec c A v⟩
  have hle : {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, A = h.val} ⊆ W.comap ev := by
    rintro A ⟨h, hh, rfl⟩
    exact hW h hh v hvW
  have htop : (⊤ : Submodule k (Matrix (Fin n) (Fin n) k)) ≤ W.comap ev :=
    hH.span_subgroup_eq_top ▸ Submodule.span_le.mpr hle
  let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ if j = j₀ then w i * (v j₀)⁻¹ else 0
  have hMw : M.mulVec v = w := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
  exact hMw ▸ htop Submodule.mem_top

/-- **Scalar centralizer rigidity for adequate subgroups.** If `IsThorneAdequate k H`, every matrix
$C \in M_n(k)$ commuting with all $h \in H$ is a scalar matrix `Matrix.scalar (Fin n) c`. -/
theorem IsThorneAdequate.commutant_eq_scalar
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} (hH : IsThorneAdequate k H)
    (C : Matrix (Fin n) (Fin n) k)
    (hC : ∀ h ∈ H, h.val * C = C * h.val) :
    ∃ c : k, C = Matrix.scalar (Fin n) c :=
  eq_scalar_of_commute_of_span_eq_top hH.span_subgroup_eq_top C <| by
    rintro A ⟨h, hh, rfl⟩
    exact hC h hh

/-- For any monoid homomorphism $\rho_0 : G \to \mathrm{GL}_n(k)$ whose set-theoretic image contains
an adequate subgroup $H \le \mathrm{GL}_n(k)$, $\rho_0$ satisfies
`GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_of_subset_range {G : Type*} [Monoid G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsThorneAdequate k H)
    (hsub : (H : Set (Matrix.GeneralLinearGroup (Fin n) k)) ⊆ Set.range ρ₀) :
    GaloisDeformation.HasScalarCentralizer ρ₀ :=
  GaloisDeformation.hasScalarCentralizer_iff.mpr fun X hX ↦
    hH.commutant_eq_scalar X fun h hh ↦ by
      obtain ⟨g, rfl⟩ := hsub hh
      exact hX g

/-- For any group homomorphism $\rho_0 : G \to \mathrm{GL}_n(k)$ whose image subgroup `ρ₀.range`
contains an adequate subgroup $H$, $\rho_0$ satisfies `GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_of_exists_isThorneAdequate_le_range {G : Type*} [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsThorneAdequate k H) (hle : H ≤ ρ₀.range) :
    GaloisDeformation.HasScalarCentralizer ρ₀ :=
  hasScalarCentralizer_of_subset_range hH fun _ hh ↦ hle hh

/-- For any group homomorphism $\rho_0 : G \to \mathrm{GL}_n(k)$ with adequate image `ρ₀.range`,
$\rho_0$ satisfies `GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_of_isThorneAdequate_range {G : Type*} [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    (hρ₀ : IsThorneAdequate k ρ₀.range) :
    GaloisDeformation.HasScalarCentralizer ρ₀ :=
  hasScalarCentralizer_of_exists_isThorneAdequate_le_range hρ₀ le_rfl

/-- **Strong surjective pullback preservation from Thorne adequacy.** If `IsThorneAdequate k
ρ₀.range`, the unframed Galois deformation functor `GaloisDeformation.deformationFunctor ρ₀`
preserves all surjective Artinian local pullbacks. -/
theorem preservesSurjectivePullbacks_of_isThorneAdequate_range
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] {G : Type*} [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    (hρ₀ : IsThorneAdequate k ρ₀.range) :
    TauCeti.Deformation.PreservesSurjectivePullbacks
      (GaloisDeformation.deformationFunctor (Λ := Λ) ρ₀) :=
  GaloisDeformation.preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_of_isThorneAdequate_range hρ₀)

/-- **Mazur–Schlessinger $(H_4)$ bridge for representations containing an adequate subgroup.** If
`ρ₀.range` contains an adequate subgroup $H \le \mathrm{GL}_n(k)$, then
`GaloisDeformation.deformationFunctor ρ₀` satisfies Schlessinger's Condition $(H_4)$. -/
theorem h4_deformationFunctor_of_exists_isThorneAdequate_le_range
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] {G : Type*} [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsThorneAdequate k H) (hle : H ≤ ρ₀.range) :
    TauCeti.Deformation.SatisfiesH4 (GaloisDeformation.deformationFunctor (Λ := Λ) ρ₀) :=
  GaloisDeformation.satisfiesH4_deformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_of_exists_isThorneAdequate_le_range hH hle)

/-- **Mazur–Schlessinger $(H_4)$ bridge for representations with adequate image.** If
`IsThorneAdequate k ρ₀.range`, then `GaloisDeformation.deformationFunctor ρ₀` satisfies
Schlessinger's Condition $(H_4)$. -/
theorem h4_deformationFunctor_of_isThorneAdequate_range
    {Λ : Type*} [CommRing Λ] [Algebra Λ k] {G : Type*} [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    (hρ₀ : IsThorneAdequate k ρ₀.range) :
    TauCeti.Deformation.SatisfiesH4 (GaloisDeformation.deformationFunctor (Λ := Λ) ρ₀) :=
  h4_deformationFunctor_of_exists_isThorneAdequate_le_range hρ₀ le_rfl

/-- **Vanishing of $H^0(H, \mathrm{ad}^0_n(k))$.** When `IsThorneAdequate k H` and `(n : k) ≠ 0`,
the submodule of $H$-invariants `NumberTheory.fixedPointsSubmodule k H (AdZeroHMod k n H)` is
trivial (`⊥`). -/
theorem fixedPoints_adZero_eq_bot
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : IsThorneAdequate k H) (hn : (n : k) ≠ 0) :
    NumberTheory.fixedPointsSubmodule k H (AdZeroHMod k n H) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [NumberTheory.mem_fixedPointsSubmodule_iff] at hx
  have hcomm : ∀ h ∈ H, h.val * x.val = x.val * h.val := fun h hh ↦ by
    have hfix : h * x.val * h⁻¹.val = x.val := congrArg AdZeroHMod.val (hx ⟨h, hh⟩)
    calc
      h.val * x.val = (h.val * x.val * h⁻¹.val) * h.val := by
        rw [Matrix.mul_assoc, Units.inv_mul h, Matrix.mul_one]
      _ = x.val * h.val := by rw [hfix]
  obtain ⟨c, hc⟩ := hH.commutant_eq_scalar x.val hcomm
  have htr : (n : k) * c = 0 := by
    have h0 := x.trace_eq_zero
    rw [hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h0
    exact h0
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left hn
  exact AdZeroHMod.ext (by rw [hc, hc0, map_zero, AdZeroHMod.val_zero])

/-- Sharpness of `(n : k) ≠ 0` in `fixedPoints_adZero_eq_bot`: whenever `1 ≤ n` and `(n : k) = 0`,
the identity matrix defines a nonzero $H$-fixed element of `AdZeroHMod k n H` for every subgroup
$H \le \mathrm{GL}_n(k)$. -/
theorem fixedPoints_adZero_ne_bot_of_natCast_eq_zero
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (hn_pos : 1 ≤ n) (hn0 : (n : k) = 0) :
    NumberTheory.fixedPointsSubmodule k H (AdZeroHMod k n H) ≠ ⊥ := by
  intro hbot
  have htr1 : (1 : Matrix (Fin n) (Fin n) k).trace = 0 := by
    rw [Matrix.trace_one, Fintype.card_fin, hn0]
  let e : AdZeroHMod k n H := ⟨1, htr1⟩
  have he_mem : e ∈ NumberTheory.fixedPointsSubmodule k H (AdZeroHMod k n H) := by
    rw [NumberTheory.mem_fixedPointsSubmodule_iff]
    intro h
    apply AdZeroHMod.ext
    change h.1.val * 1 * h.1⁻¹.val = 1
    rw [Matrix.mul_one, Units.mul_inv h.1]
  rw [hbot, Submodule.mem_bot] at he_mem
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have h10 : (1 : k) = 0 := by
    simpa [e] using congrFun (congrFun (congrArg AdZeroHMod.val he_mem) i₀) i₀
  exact one_ne_zero h10

/-- **Unconditional vanishing of full adjoint $H^1$.** Even without assuming `(n : k) ≠ 0`,
`IsThorneAdequate k H` forces `FirstCohomology H (GaloisDeformation.AdjointModule H.subtype)` to be
a subsingleton. -/
theorem IsThorneAdequate.subsingleton_firstCohomology_adjointModule
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)} (hH : IsThorneAdequate k H) :
    Subsingleton (NumberTheory.FirstCohomology H (GaloisDeformation.AdjointModule H.subtype)) := by
  refine ⟨fun ξ₁ ξ₂ ↦ ?_⟩
  suffices hzero : ∀ ξ : NumberTheory.FirstCohomology H
      (GaloisDeformation.AdjointModule H.subtype), ξ = 0 by
    exact (hzero ξ₁).trans (hzero ξ₂).symm
  intro ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := k) (G := H) (M := GaloisDeformation.AdjointModule H.subtype) ξ
  have htr_hom : GaloisDeformation.adjointH1TraceLinearMap H.subtype
      (NumberTheory.firstCohomologyLinearMk k H (GaloisDeformation.AdjointModule H.subtype) z) =
      0 :=
    hH.additiveHom_eq_zero _
  have htr0 : ∀ h : H, (z.1 h).toMatrix.trace = 0 :=
    (GaloisDeformation.mem_ker_adjointH1TraceLinearMap_mk_iff H.subtype).mp htr_hom
  let c₀ : NumberTheory.oneCocycleAddSubgroup H (AdZeroHMod k n H) :=
    ⟨fun h ↦ ⟨(z.1 h).toMatrix, htr0 h⟩, fun g h ↦ AdZeroHMod.ext <|
      congrArg GaloisDeformation.AdjointModule.toMatrix (z.2 g h)⟩
  have hc₀_zero : NumberTheory.firstCohomologyMk H (AdZeroHMod k n H) c₀ = 0 :=
    @Subsingleton.elim _ hH.h1_adZero _ 0
  obtain ⟨X₀, hX₀⟩ := NumberTheory.firstCohomologyMk_eq_zero_iff_exists.mp hc₀_zero
  rw [NumberTheory.firstCohomologyLinearMk_apply,
    NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨⟨X₀.val⟩, fun h ↦ GaloisDeformation.AdjointModule.ext ?_⟩
  exact congrArg AdZeroHMod.val (hX₀ h)

end StructuralConsequences

/-! ### 4. Thorne's coprime-order adequacy criterion (Thorne 2012, Lemma 2.4) -/

section CoprimeCriterion

/-- **Maschke / Schur–Zassenhaus explicit cocycle averaging.** For any finite group $G$ and
$k[G]$-module $M$ over a field $k$ in which $|G| \ne 0$, every inhomogeneous $1$-cocycle
$c : G \to M$ equals the principal $1$-coboundary of $m_0 = -|G|^{-1} \sum_{x \in G} c(x)$. -/
theorem isOneCocycle_eq_principalOneCoboundary_of_card_ne_zero
    {k G M : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (hcard : ((Fintype.card G : ℕ) : k) ≠ 0)
    {c : G → M} (hc : NumberTheory.IsOneCocycle G M c) :
    c = NumberTheory.principalOneCoboundary G
      (-(((Fintype.card G : ℕ) : k)⁻¹ • ∑ x : G, c x)) := by
  ext g
  set s : M := ∑ x : G, c x
  have hgs : g • s = s - ((Fintype.card G : ℕ) : k) • c g := by
    have h1 : g • s = ∑ x : G, (c (g * x) - c g) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ eq_sub_of_add_eq' (hc g x).symm
    have h2 : (∑ x : G, c (g * x)) = s :=
      Fintype.sum_equiv (Equiv.mulLeft g) (fun x ↦ c (g * x)) c (fun _ ↦ rfl)
    rw [h1, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k (Fintype.card G) (c g)]
  rw [NumberTheory.principalOneCoboundary_apply, smul_neg, smul_comm g _ s, neg_sub_neg,
    ← smul_sub, hgs, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- **Maschke vanishing of $H^1(G, M)$ in coprime characteristic.** For any finite group $G$ and
$k[G]$-module $M$ over a field $k$ with `((Fintype.card G : ℕ) : k) ≠ 0`, the first cohomology group
`NumberTheory.FirstCohomology G M` is a subsingleton. -/
theorem subsingleton_firstCohomology_of_card_ne_zero
    {k G M : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (hcard : ((Fintype.card G : ℕ) : k) ≠ 0) :
    Subsingleton (NumberTheory.FirstCohomology G M) := by
  refine ⟨fun ξ₁ ξ₂ ↦ ?_⟩
  suffices hzero : ∀ ξ : NumberTheory.FirstCohomology G M, ξ = 0 by
    exact (hzero ξ₁).trans (hzero ξ₂).symm
  intro ξ
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective ξ
  rw [NumberTheory.firstCohomologyMk_eq_zero_iff, NumberTheory.mem_oneCoboundaryAddSubgroup_iff]
  exact ⟨-(((Fintype.card G : ℕ) : k)⁻¹ • ∑ x : G, c.1 x),
    (isOneCocycle_eq_principalOneCoboundary_of_card_ne_zero hcard c.2).symm⟩

/-- Over any field $k$ in which $(m : k) \ne 0$, the polynomial $X^m - 1 \in k[X]$ is separable. -/
theorem separable_X_pow_sub_one_of_natCast_ne_zero {k : Type*} [Field k] {m : ℕ}
    (hm : (m : k) ≠ 0) :
    (X ^ m - 1 : k[X]).Separable := by
  simpa using Polynomial.separable_X_pow_sub_C (1 : k) hm one_ne_zero

/-- Over any field $k$ in which $(m : k) \ne 0$, the polynomial $X^m - 1 \in k[X]$ is squarefree.
-/
theorem squarefree_X_pow_sub_one_of_natCast_ne_zero {k : Type*} [Field k] {m : ℕ}
    (hm : (m : k) ≠ 0) :
    Squarefree (X ^ m - 1 : k[X]) :=
  (separable_X_pow_sub_one_of_natCast_ne_zero hm).squarefree

/-- **Coprime finite-order semisimplicity.** If $A \in M_n(k)$ satisfies $A^m = 1$ with
`(m : k) ≠ 0`, then `Matrix.toLin' A` is a semisimple endomorphism of $k^n$. -/
theorem isSemisimple_of_pow_eq_one_of_ne_zero {k : Type*} [Field k] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (hA : A ^ m = 1) (hm : (m : k) ≠ 0) :
    Module.End.IsSemisimple (Matrix.toLin' A) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (squarefree_X_pow_sub_one_of_natCast_ne_zero hm) ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow, hA,
    Matrix.toLin'_one, Module.End.one_eq_id, sub_self]

/-- When `((Fintype.card H : ℕ) : k) ≠ 0`, every element of $H$ acts semisimply on $k^n$, so
`semisimpleSubgroupCarrier k n H` coincides with `{A | ∃ h ∈ H, A = h.val}`. -/
theorem semisimpleSubgroupCarrier_eq_of_card_ne_zero {k : Type*} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) [Fintype H]
    (hcard : ((Fintype.card H : ℕ) : k) ≠ 0) :
    semisimpleSubgroupCarrier k n H = {A | ∃ h ∈ H, A = h.val} := by
  refine Set.Subset.antisymm (semisimpleSubgroupCarrier_subset_subgroupCarrier H) ?_
  rintro A ⟨h, hh, rfl⟩
  refine ⟨h, hh, rfl, ?_⟩
  have hpowH : (⟨h, hh⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
  have hpowGL : h ^ Fintype.card H = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpowH
  have hpowMat : h.val ^ Fintype.card H = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpowGL
  exact isSemisimple_of_pow_eq_one_of_ne_zero hpowMat hcard

/-- **Thorne's coprime-order adequacy criterion** (J. Thorne, *J. Inst. Math. Jussieu* **11**
(2012), Lemma 2.4): if $H \le \mathrm{GL}_n(k)$ is finite with $|H| \ne 0$ in $k$ and
$\mathrm{span}_k(H) = M_n(k)$, then `IsThorneAdequate k H` holds. -/
theorem isThorneAdequate_of_card_ne_zero_of_span_eq_top {k : Type*} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) [Fintype H]
    (hcard : ((Fintype.card H : ℕ) : k) ≠ 0)
    (hspan : Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, A = h.val} = ⊤) :
    IsThorneAdequate k H where
  h1_trivial := subsingleton_firstCohomology_of_card_ne_zero hcard
  h1_adZero := subsingleton_firstCohomology_of_card_ne_zero hcard
  span_semisimple_eq_top := by
    rw [semisimpleSubgroupCarrier_eq_of_card_ne_zero H hcard]
    exact hspan

end CoprimeCriterion

/-! ### 5. Concrete unconditional examples and sharpness counterexamples -/
/-- Primality witness `Fact (Nat.Prime 5)` registered locally for `Field (ZMod 5)`. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] fact_prime_five
section RankOneExamples
/-- Over any subsingleton group $G$, `NumberTheory.FirstCohomology G M` is a subsingleton because
every $1$-cocycle vanishes at $1$ and hence everywhere. -/
theorem subsingleton_firstCohomology_of_subsingleton {G M : Type*} [Group G] [Subsingleton G]
    [AddCommGroup M] [DistribMulAction G M] :
    Subsingleton (NumberTheory.FirstCohomology G M) := by
  refine ⟨fun ξ₁ ξ₂ ↦ ?_⟩
  suffices hzero : ∀ ξ : NumberTheory.FirstCohomology G M, ξ = 0 by
    exact (hzero ξ₁).trans (hzero ξ₂).symm
  intro ξ
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective ξ
  rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun g ↦ ?_⟩
  rw [Subsingleton.elim g 1, c.2.map_one, smul_zero, sub_self]

/-- In dimension $n = 1$, for every subgroup $H \le \mathrm{GL}_1(k)$ over any field $k$, the
semisimple carrier of $H$ spans $M_1(k)$ because $1 \in H$ is semisimple and spans $M_1(k)$. -/
theorem span_semisimpleSubgroupCarrier_fin_one_eq_top (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 1) k)) :
    Submodule.span k (semisimpleSubgroupCarrier k 1 H) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) k) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  rw [hA]
  exact Submodule.smul_mem _ (A 0 0)
    (Submodule.subset_span (one_mem_semisimpleSubgroupCarrier k 1 H))

/-- Over any field $k$, the trivial subgroup `⊥ ≤ GL (Fin 1) k` satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_bot_fin_one (k : Type*) [Field k] :
    IsThorneAdequate k (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) k)) where
  h1_trivial := subsingleton_firstCohomology_of_subsingleton
  h1_adZero := subsingleton_firstCohomology_of_subsingleton
  span_semisimple_eq_top := span_semisimpleSubgroupCarrier_fin_one_eq_top k ⊥

private lemma span_subgroupCarrier_fin_one_eq_top (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 1) k)) :
    Submodule.span k {A : Matrix (Fin 1) (Fin 1) k | ∃ h ∈ H, A = h.val} = ⊤ :=
  eq_top_iff.mpr <| span_semisimpleSubgroupCarrier_fin_one_eq_top k H ▸
    Submodule.span_mono (semisimpleSubgroupCarrier_subset_subgroupCarrier H)

private def topGLFinOneEquivUnits (R : Type*) [CommRing R] :
    Rˣ ≃ (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) R)) where
  toFun u := ⟨⟨Matrix.of fun _ _ ↦ u.val, Matrix.of fun _ _ ↦ u⁻¹.val,
    Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply],
    Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply]⟩, Subgroup.mem_top _⟩
  invFun g := ⟨g.1.val 0 0, g.1⁻¹.val 0 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun (Units.mul_inv g.1) 0) 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun (Units.inv_mul g.1) 0) 0⟩
  left_inv _ := Units.ext rfl
  right_inv g := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl

private theorem isThorneAdequate_top_fin_one_of_card_ne_zero {k : Type*} [Field k] [Fintype kˣ]
    (hcard : ((Fintype.card kˣ : ℕ) : k) ≠ 0) :
    IsThorneAdequate k (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) k)) := by
  let ft := Fintype.ofEquiv kˣ (topGLFinOneEquivUnits k)
  have hne : ((@Fintype.card _ ft : ℕ) : k) ≠ 0 := by
    rwa [@Fintype.card_congr _ kˣ ft inferInstance (topGLFinOneEquivUnits k).symm]
  exact @isThorneAdequate_of_card_ne_zero_of_span_eq_top k _ 1 ⊤ ft hne
    (span_subgroupCarrier_fin_one_eq_top k ⊤)

/-- Over $\mathbb{F}_3$, the full group `⊤ : Subgroup (GL (Fin 1) (ZMod 3))` (of order $2$)
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_top_fin_one_zmod_three :
    IsThorneAdequate (ZMod 3) (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) (ZMod 3))) := by
  refine isThorneAdequate_top_fin_one_of_card_ne_zero ?_
  have hc : Fintype.card (ZMod 3)ˣ = 2 := by decide
  rw [hc]
  exact fun h ↦ nomatch congrArg ZMod.val h

/-- Over $\mathbb{F}_5$, the full group `⊤ : Subgroup (GL (Fin 1) (ZMod 5))` (of order $4$)
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_top_fin_one_zmod_five :
    IsThorneAdequate (ZMod 5) (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5))) := by
  refine isThorneAdequate_top_fin_one_of_card_ne_zero ?_
  rw [(by decide : Fintype.card (ZMod 5)ˣ = 4)]
  exact fun h ↦ nomatch congrArg ZMod.val h
end RankOneExamples

section DihedralEightAndSharpness
private theorem matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with | 0, 0 => exact h00 | 0, 1 => exact h01 | 1, 0 => exact h10 | 1, 1 => exact h11

/-- Sign map `Bool → k` sending `false ↦ 1` and `true ↦ -1`. -/
def signOfBool (k : Type*) [Ring k] (b : Bool) : k := if b then -1 else 1

@[simp] theorem signOfBool_false (k : Type*) [Ring k] : signOfBool k false = 1 := rfl

@[simp] theorem signOfBool_true (k : Type*) [Ring k] : signOfBool k true = -1 := rfl

private lemma signOfBool_mul (k : Type*) [Ring k] :
    ∀ b₁ b₂ : Bool, signOfBool k b₁ * signOfBool k b₂ = signOfBool k (bne b₁ b₂)
  | false, false => by simp
  | false, true => by simp
  | true, false => by simp
  | true, true => by simp

/-- Underlying $2 \times 2$ signed permutation matrix of $D_8 \le \mathrm{GL}_2(k)$ indexed by
`(b, u, v) : Bool × Bool × Bool`. -/
def dihedralEightMat (k : Type*) [Ring k] (b u v : Bool) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j : Fin 2 ↦
    if b then if i = 0 ∧ j = 1 then signOfBool k u else if i = 1 ∧ j = 0 then signOfBool k v else 0
    else if i = 0 ∧ j = 0 then signOfBool k u else if i = 1 ∧ j = 1 then signOfBool k v else 0

@[simp] theorem dihedralEightMat_false_false_false (k : Type*) [Ring k] :
    dihedralEightMat k false false false = 1 :=
  matrix_fin_two_ext (by simp [dihedralEightMat]) (by simp [dihedralEightMat])
    (by simp [dihedralEightMat]) (by simp [dihedralEightMat])

private theorem dihedralEightMat_mul (k : Type*) [Ring k] :
    ∀ b₁ u₁ v₁ b₂ u₂ v₂ : Bool,
      dihedralEightMat k b₁ u₁ v₁ * dihedralEightMat k b₂ u₂ v₂ =
        dihedralEightMat k (bne b₁ b₂) (bne u₁ (if b₁ then v₂ else u₂))
          (bne v₁ (if b₁ then u₂ else v₂))
  | false, _, _, false, _, _ => matrix_fin_two_ext
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply]) (by simp [dihedralEightMat, Matrix.mul_apply])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
  | false, _, _, true, _, _ => matrix_fin_two_ext (by simp [dihedralEightMat, Matrix.mul_apply])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply])
  | true, _, _, false, _, _ => matrix_fin_two_ext (by simp [dihedralEightMat, Matrix.mul_apply])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply])
  | true, _, _, true, _, _ => matrix_fin_two_ext
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])
      (by simp [dihedralEightMat, Matrix.mul_apply]) (by simp [dihedralEightMat, Matrix.mul_apply])
      (by simp [dihedralEightMat, Matrix.mul_apply, signOfBool_mul])

/-- Invertible signed permutation matrix in $\mathrm{GL}_2(k)$ corresponding to `(b, u, v)`. -/
def dihedralEightGL (k : Type*) [Field k] (b u v : Bool) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := dihedralEightMat k b u v
  inv := dihedralEightMat k b (if b then v else u) (if b then u else v)
  val_inv := by
    cases b with | false => simp [dihedralEightMat_mul] | true => simp [dihedralEightMat_mul]
  inv_val := by
    cases b with | false => simp [dihedralEightMat_mul] | true => simp [dihedralEightMat_mul]

@[simp] theorem dihedralEightGL_val (k : Type*) [Field k] (b u v : Bool) :
    (dihedralEightGL k b u v).val = dihedralEightMat k b u v := rfl

@[simp] theorem dihedralEightGL_false_false_false (k : Type*) [Field k] :
    dihedralEightGL k false false false = 1 := Units.ext (dihedralEightMat_false_false_false k)

private lemma dihedralEightGL_mul (k : Type*) [Field k] (b₁ u₁ v₁ b₂ u₂ v₂ : Bool) :
    dihedralEightGL k b₁ u₁ v₁ * dihedralEightGL k b₂ u₂ v₂ =
      dihedralEightGL k (bne b₁ b₂) (bne u₁ (if b₁ then v₂ else u₂))
        (bne v₁ (if b₁ then u₂ else v₂)) :=
  Units.ext (dihedralEightMat_mul k b₁ u₁ v₁ b₂ u₂ v₂)

private lemma dihedralEightGL_inv (k : Type*) [Field k] (b u v : Bool) :
    (dihedralEightGL k b u v)⁻¹ = dihedralEightGL k b (if b then v else u) (if b then u else v) :=
  Units.ext rfl

/-- Swap matrix $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(k)$. -/
def swapGL (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  dihedralEightGL k true false false

/-- Reflection matrix $T = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in \mathrm{GL}_2(k)$. -/
def reflGL (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  dihedralEightGL k false false true

/-- The $8$-element dihedral subgroup $D_8 = \langle S, T \rangle \le \mathrm{GL}_2(k)$ of signed
$2 \times 2$ permutation matrices. -/
def dihedralEightSubgroup (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := Set.range fun p : Bool × Bool × Bool ↦ dihedralEightGL k p.1 p.2.1 p.2.2
  one_mem' := ⟨(false, false, false), dihedralEightGL_false_false_false k⟩
  mul_mem' := by
    rintro _ _ ⟨⟨b₁, u₁, v₁⟩, rfl⟩ ⟨⟨b₂, u₂, v₂⟩, rfl⟩
    exact ⟨(bne b₁ b₂, bne u₁ (if b₁ then v₂ else u₂), bne v₁ (if b₁ then u₂ else v₂)),
      (dihedralEightGL_mul k b₁ u₁ v₁ b₂ u₂ v₂).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨b, u, v⟩, rfl⟩
    exact ⟨(b, if b then v else u, if b then u else v), (dihedralEightGL_inv k b u v).symm⟩

/-- `swapGL k` belongs to `dihedralEightSubgroup k`. -/
theorem swapGL_mem_dihedralEightSubgroup (k : Type*) [Field k] :
    swapGL k ∈ dihedralEightSubgroup k := ⟨(true, false, false), rfl⟩

/-- `reflGL k` belongs to `dihedralEightSubgroup k`. -/
theorem reflGL_mem_dihedralEightSubgroup (k : Type*) [Field k] :
    reflGL k ∈ dihedralEightSubgroup k := ⟨(false, false, true), rfl⟩

/-- `dihedralEightSubgroup k` coincides with the subgroup generated by `swapGL k` and `reflGL k`. -/
theorem dihedralEightSubgroup_eq_closure (k : Type*) [Field k] :
    dihedralEightSubgroup k = Subgroup.closure {swapGL k, reflGL k} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨⟨b, u, v⟩, rfl⟩
    dsimp only
    have hS : swapGL k ∈ Subgroup.closure {swapGL k, reflGL k} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hT : reflGL k ∈ Subgroup.closure {swapGL k, reflGL k} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hSTS : swapGL k * reflGL k * swapGL k ∈ Subgroup.closure {swapGL k, reflGL k} :=
      mul_mem (mul_mem hS hT) hS
    have hSTS_eq : swapGL k * reflGL k * swapGL k = dihedralEightGL k false true false := by
      simp [swapGL, reflGL, dihedralEightGL_mul]
    match b, u, v with
    | false, false, false => exact (dihedralEightGL_false_false_false k).symm ▸ one_mem _
    | false, false, true => exact hT
    | false, true, false => rwa [← hSTS_eq]
    | false, true, true =>
      exact (show reflGL k * (swapGL k * reflGL k * swapGL k) = dihedralEightGL k false true true by
        rw [hSTS_eq]
        simp [reflGL, dihedralEightGL_mul]) ▸ mul_mem hT hSTS
    | true, false, false => exact hS
    | true, false, true =>
      exact (show reflGL k * swapGL k = dihedralEightGL k true false true by
        simp [swapGL, reflGL, dihedralEightGL_mul]) ▸ mul_mem hT hS
    | true, true, false =>
      exact (show swapGL k * reflGL k = dihedralEightGL k true true false by
        simp [swapGL, reflGL, dihedralEightGL_mul]) ▸ mul_mem hS hT
    | true, true, true =>
      exact (show swapGL k * reflGL k * (swapGL k * reflGL k * swapGL k) =
          dihedralEightGL k true true true by
        rw [hSTS_eq]
        simp [swapGL, reflGL, dihedralEightGL_mul]) ▸ mul_mem (mul_mem hS hT) hSTS
  · rintro g (rfl | rfl)
    · exact swapGL_mem_dihedralEightSubgroup k
    · exact reflGL_mem_dihedralEightSubgroup k

/-- When `(2 : k) ≠ 0`, `swapGL k` and `reflGL k` do not commute, witnessing that
`dihedralEightSubgroup k` is non-abelian. -/
theorem swapGL_mul_reflGL_ne_reflGL_mul_swapGL {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    swapGL k * reflGL k ≠ reflGL k * swapGL k := by
  intro heq
  have h01 : (-1 : k) = 1 := by
    simpa [swapGL, reflGL, dihedralEightGL_mul, dihedralEightMat] using
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) k ↦ g.val 0 1) heq
  exact h2 (by linear_combination -h01)

private lemma signOfBool_ne_zero {k : Type*} [Field k] : ∀ u : Bool, signOfBool k u ≠ 0
  | false => one_ne_zero
  | true => neg_ne_zero.mpr one_ne_zero

private lemma signOfBool_injective {k : Type*} [CommRing k] (h2 : (2 : k) ≠ 0) :
    Function.Injective (signOfBool k)
  | false, false, _ => rfl
  | false, true, h => False.elim <| h2 <| by
      have h' : (1 : k) = -1 := h
      linear_combination h'
  | true, false, h => False.elim <| h2 <| by
      have h' : (-1 : k) = 1 := h
      linear_combination -h'
  | true, true, _ => rfl

/-- Explicit bijection `(Bool × Bool × Bool) ≃ dihedralEightSubgroup k` whenever `(2 : k) ≠ 0`. -/
noncomputable def dihedralEightEquiv {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (Bool × Bool × Bool) ≃ dihedralEightSubgroup k :=
  Equiv.ofBijective (fun p ↦ ⟨dihedralEightGL k p.1 p.2.1 p.2.2, ⟨p, rfl⟩⟩) ⟨by
    rintro ⟨b₁, u₁, v₁⟩ ⟨b₂, u₂, v₂⟩ hp
    have hmat : dihedralEightMat k b₁ u₁ v₁ = dihedralEightMat k b₂ u₂ v₂ :=
      congrArg Units.val (congrArg Subtype.val hp)
    have hb : b₁ = b₂ := by
      match b₁, b₂ with
      | false, false => rfl
      | true, true => rfl
      | false, true =>
        have h00 := congrFun (congrFun hmat 0) 0
        simp only [dihedralEightMat, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
          zero_ne_one, and_false] at h00
        exact False.elim (signOfBool_ne_zero u₁ h00)
      | true, false =>
        have h00 := congrFun (congrFun hmat 0) 0
        simp only [dihedralEightMat, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
          zero_ne_one, and_false] at h00
        exact False.elim (signOfBool_ne_zero u₂ h00.symm)
    subst hb
    cases b₁
    · have h00 := congrFun (congrFun hmat 0) 0
      have h11 := congrFun (congrFun hmat 1) 1
      simp only [dihedralEightMat, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
        one_ne_zero, and_false] at h00 h11
      rw [signOfBool_injective h2 h00, signOfBool_injective h2 h11]
    · have h01 := congrFun (congrFun hmat 0) 1
      have h10 := congrFun (congrFun hmat 1) 0
      simp only [dihedralEightMat, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
        one_ne_zero, false_and] at h01 h10
      rw [signOfBool_injective h2 h01, signOfBool_injective h2 h10],
    fun ⟨_, ⟨p, hp⟩⟩ ↦ ⟨p, Subtype.ext hp⟩⟩

/-- Over any field $k$ with `(2 : k) ≠ 0`, `dihedralEightSubgroup k` has cardinality $8$. -/
theorem natCard_dihedralEightSubgroup {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Nat.card (dihedralEightSubgroup k) = 8 := by
  rw [Nat.card_congr (dihedralEightEquiv h2).symm, Nat.card_eq_fintype_card]
  decide

/-- Over any field $k$ with `(2 : k) ≠ 0`, the matrices $I_2, T, S, S T \in D_8$ span $M_2(k)$. -/
theorem span_dihedralEightSubgroup_eq_top {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Submodule.span k
      {A : Matrix (Fin 2) (Fin 2) k | ∃ h ∈ dihedralEightSubgroup k, A = h.val} = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let S₀ : Set (Matrix (Fin 2) (Fin 2) k) := {M | ∃ h ∈ dihedralEightSubgroup k, M = h.val}
  have hI : (1 : Matrix (Fin 2) (Fin 2) k) ∈ Submodule.span k S₀ :=
    Submodule.subset_span ⟨1, (dihedralEightSubgroup k).one_mem, rfl⟩
  have hT : (reflGL k).val ∈ Submodule.span k S₀ :=
    Submodule.subset_span ⟨reflGL k, reflGL_mem_dihedralEightSubgroup k, rfl⟩
  have hS : (swapGL k).val ∈ Submodule.span k S₀ :=
    Submodule.subset_span ⟨swapGL k, swapGL_mem_dihedralEightSubgroup k, rfl⟩
  have hST : (swapGL k * reflGL k).val ∈ Submodule.span k S₀ :=
    Submodule.subset_span ⟨swapGL k * reflGL k,
      mul_mem (swapGL_mem_dihedralEightSubgroup k) (reflGL_mem_dihedralEightSubgroup k), rfl⟩
  let cI : k := (2 : k)⁻¹ * (A 0 0 + A 1 1)
  let cT : k := (2 : k)⁻¹ * (A 0 0 - A 1 1)
  let cS : k := (2 : k)⁻¹ * (A 1 0 + A 0 1)
  let cST : k := (2 : k)⁻¹ * (A 1 0 - A 0 1)
  have hdecomp : A = cI • (1 : Matrix (Fin 2) (Fin 2) k) + cT • (reflGL k).val +
      cS • (swapGL k).val + cST • (swapGL k * reflGL k).val := by
    have hinv2 : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    have hST_val : (swapGL k * reflGL k).val = dihedralEightMat k true true false := by
      change (dihedralEightGL k true false false * dihedralEightGL k false false true).val = _
      rw [dihedralEightGL_mul]
      rfl
    rw [hST_val]
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_
    · simp [cI, cT, cS, cST, swapGL, reflGL, dihedralEightMat]
      linear_combination -A 0 0 * hinv2
    · simp [cI, cT, cS, cST, swapGL, reflGL, dihedralEightMat]
      linear_combination -A 0 1 * hinv2
    · simp [cI, cT, cS, cST, swapGL, reflGL, dihedralEightMat]
      linear_combination -A 1 0 * hinv2
    · simp [cI, cT, cS, cST, swapGL, reflGL, dihedralEightMat]
      linear_combination -A 1 1 * hinv2
  rw [hdecomp]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ cI hI) (Submodule.smul_mem _ cT hT))
    (Submodule.smul_mem _ cS hS)) (Submodule.smul_mem _ cST hST)

/-- **Adequacy of the non-abelian dihedral group $D_8 \le \mathrm{GL}_2(k)$.** Over any field $k$
with `(2 : k) ≠ 0`, `dihedralEightSubgroup k` satisfies `IsThorneAdequate k`. -/
theorem isThorneAdequate_dihedralEight {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    IsThorneAdequate k (dihedralEightSubgroup k) := by
  let ft := Fintype.ofEquiv (Bool × Bool × Bool) (dihedralEightEquiv h2)
  have hcard_eq : @Fintype.card (dihedralEightSubgroup k) ft = 8 := by
    rw [@Fintype.card_congr (dihedralEightSubgroup k) (Bool × Bool × Bool) ft inferInstance
      (dihedralEightEquiv h2).symm]
    decide
  have h8 : ((@Fintype.card (dihedralEightSubgroup k) ft : ℕ) : k) ≠ 0 := by
    rw [hcard_eq]
    exact (show ((8 : ℕ) : k) = (2 : k) ^ 3 by norm_num) ▸ pow_ne_zero 3 h2
  exact @isThorneAdequate_of_card_ne_zero_of_span_eq_top k _ 2 (dihedralEightSubgroup k) ft h8
    (span_dihedralEightSubgroup_eq_top h2)

/-- Over $\mathbb{F}_3$, the non-abelian dihedral subgroup $D_8 \le \mathrm{GL}_2(\mathbb{F}_3)$
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_dihedralEight_zmod_three :
    IsThorneAdequate (ZMod 3) (dihedralEightSubgroup (ZMod 3)) :=
  isThorneAdequate_dihedralEight (fun h ↦ nomatch congrArg ZMod.val h)

/-- Over $\mathbb{F}_5$, the non-abelian dihedral subgroup $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_dihedralEight_zmod_five :
    IsThorneAdequate (ZMod 5) (dihedralEightSubgroup (ZMod 5)) :=
  isThorneAdequate_dihedralEight (fun h ↦ nomatch congrArg ZMod.val h)

/-- Over $\mathbb{Q}$, the non-abelian dihedral subgroup $D_8 \le \mathrm{GL}_2(\mathbb{Q})$
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_dihedralEight_rat :
    IsThorneAdequate ℚ (dihedralEightSubgroup ℚ) := isThorneAdequate_dihedralEight two_ne_zero

/-- Concrete rank-$2$ non-abelian Mazur $(H_4)$ consequence for `dihedralEightSubgroup (ZMod 3)`. -/
theorem h4_deformationFunctor_dihedralEight_zmod_three
    {Λ : Type*} [CommRing Λ] [Algebra Λ (ZMod 3)] :
    TauCeti.Deformation.SatisfiesH4
      (GaloisDeformation.deformationFunctor (Λ := Λ) (dihedralEightSubgroup (ZMod 3)).subtype) :=
  h4_deformationFunctor_of_exists_isThorneAdequate_le_range
    isThorneAdequate_dihedralEight_zmod_three (by rw [Subgroup.range_subtype])

/-- The upper-triangular Borel subgroup $B_2(k) = \{g \in \mathrm{GL}_2(k) \mid g_{1,0} = 0\}$. -/
def borelTwoSubgroup (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g.val * h.val) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul, mul_zero, add_zero]
  inv_mem' {g} hg := by
    change g⁻¹.val 1 0 = 0
    have h11 : (g.val * g⁻¹.val) 1 1 = 1 := by rw [Units.mul_inv g, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add] at h11
    have hg11_ne : g.val 1 1 ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h11)
    have h10 : (g.val * g⁻¹.val) 1 0 = 0 := by
      rw [Units.mul_inv g]
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add] at h10
    exact (mul_eq_zero.mp h10).resolve_left hg11_ne

@[simp] theorem mem_borelTwoSubgroup_iff {k : Type*} [Field k]
    {g : Matrix.GeneralLinearGroup (Fin 2) k} : g ∈ borelTwoSubgroup k ↔ g.val 1 0 = 0 := Iff.rfl

/-- For any field $k$, the $k$-linear span of the semisimple elements of `borelTwoSubgroup k` is
strictly smaller than $M_2(k)$ because `Matrix.single 1 0 1` lies outside it. -/
theorem span_semisimple_borelTwoSubgroup_ne_top (k : Type*) [Field k] :
    Submodule.span k (semisimpleSubgroupCarrier k 2 (borelTwoSubgroup k)) ≠ ⊤ := by
  intro htop
  let entry10 : Matrix (Fin 2) (Fin 2) k →ₗ[k] k :=
    ⟨⟨fun A ↦ A 1 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hle : Submodule.span k (semisimpleSubgroupCarrier k 2 (borelTwoSubgroup k)) ≤
      LinearMap.ker entry10 := Submodule.span_le.mpr fun _ ⟨_, hh, hA, _⟩ ↦ hA ▸ hh
  rw [htop, top_le_iff] at hle
  have hmem : Matrix.single (1 : Fin 2) 0 (1 : k) ∈ LinearMap.ker entry10 :=
    hle ▸ Submodule.mem_top
  change Matrix.single (1 : Fin 2) 0 (1 : k) 1 0 = 0 at hmem
  simp at hmem

/-- **Borel sharpness counterexample.** Over every field $k$, `borelTwoSubgroup k` is not Thorne
adequate. -/
theorem not_isThorneAdequate_borelTwoSubgroup (k : Type*) [Field k] :
    ¬ IsThorneAdequate k (borelTwoSubgroup k) :=
  fun h ↦ span_semisimple_borelTwoSubgroup_ne_top k h.span_semisimple_eq_top

/-- Elementary upper-triangular unipotent matrix
$\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(k)$. -/
def unipotentUpperGL (k : Type*) [Field k] (a : k) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then a else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -a else 0
  val_inv := by
    exact matrix_fin_two_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
      (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
  inv_val := by
    exact matrix_fin_two_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
      (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])

/-- The upper-triangular unipotent subgroup $U_2(k) \le \mathrm{GL}_2(k)$. -/
def unipotentTwoSubgroup (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {g | g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} := by
    rintro ⟨hg00, hg11, hg10⟩ ⟨hh00, hh11, hh10⟩
    refine ⟨?_, ?_, ?_⟩
    · change (g.val * h.val) 0 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg00, hh00, hh10, one_mul, mul_zero, add_zero]
    · change (g.val * h.val) 1 1 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg10, hg11, hh11, zero_mul, one_mul, zero_add]
    · change (g.val * h.val) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg10, hh10, zero_mul, mul_zero, add_zero]
  inv_mem' {g} := by
    rintro ⟨hg00, hg11, hg10⟩
    have hinv10 : g⁻¹.val 1 0 = 0 := (borelTwoSubgroup k).inv_mem hg10
    refine ⟨?_, ?_, hinv10⟩
    · have h00 : (g.val * g⁻¹.val) 0 0 = 1 := by rw [Units.mul_inv g, Matrix.one_apply_eq]
      rwa [Matrix.mul_apply, Fin.sum_univ_two, hg00, hinv10, one_mul, mul_zero, add_zero] at h00
    · have h11 : (g.val * g⁻¹.val) 1 1 = 1 := by rw [Units.mul_inv g, Matrix.one_apply_eq]
      rwa [Matrix.mul_apply, Fin.sum_univ_two, hg10, hg11, zero_mul, one_mul, zero_add] at h11

@[simp] theorem mem_unipotentTwoSubgroup_iff {k : Type*} [Field k]
    {g : Matrix.GeneralLinearGroup (Fin 2) k} :
    g ∈ unipotentTwoSubgroup k ↔ g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 1 0 = 0 := Iff.rfl

/-- `unipotentTwoSubgroup k` is contained in `borelTwoSubgroup k`. -/
theorem unipotentTwoSubgroup_le_borelTwoSubgroup (k : Type*) [Field k] :
    unipotentTwoSubgroup k ≤ borelTwoSubgroup k := fun _ hg ↦ hg.2.2

/-- Upper-right coordinate homomorphism `Additive (unipotentTwoSubgroup k) →+ k` sending
$\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix} \mapsto a$. -/
def unipotentUpperCoordHom (k : Type*) [Field k] : Additive (unipotentTwoSubgroup k) →+ k where
  toFun x := (Additive.toMul x).1.val 0 1
  map_zero' := by
    change (1 : Matrix.GeneralLinearGroup (Fin 2) k).val 0 1 = 0
    simp
  map_add' x y := by
    let g := Additive.toMul x
    let h := Additive.toMul y
    change (g.1.val * h.1.val) 0 1 = g.1.val 0 1 + h.1.val 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, g.2.1, h.2.2.1, one_mul, mul_one, add_comm]

/-- Over every field $k$, `unipotentTwoSubgroup k` fails `h1_trivial`. -/
theorem not_subsingleton_firstCohomology_unipotentTwoSubgroup (k : Type*) [Field k] :
    ¬ Subsingleton (NumberTheory.FirstCohomology (unipotentTwoSubgroup k)
      (TrivialHMod k (unipotentTwoSubgroup k))) := by
  rw [subsingleton_firstCohomology_trivialHMod_iff_additiveHom_eq_zero]
  intro hall
  have hmem : unipotentUpperGL k 1 ∈ unipotentTwoSubgroup k := by simp [unipotentUpperGL]
  have hval : unipotentUpperCoordHom k (Additive.ofMul ⟨unipotentUpperGL k 1, hmem⟩) = 1 := by
    simp [unipotentUpperCoordHom, unipotentUpperGL]
  have h0 := DFunLike.congr_fun (hall (unipotentUpperCoordHom k))
    (Additive.ofMul ⟨unipotentUpperGL k 1, hmem⟩)
  exact one_ne_zero (hval.symm.trans h0)

/-- The only semisimple matrix in `unipotentTwoSubgroup k` is the identity matrix `1`. -/
theorem semisimpleSubgroupCarrier_unipotentTwoSubgroup_eq_singleton_one (k : Type*) [Field k] :
    semisimpleSubgroupCarrier k 2 (unipotentTwoSubgroup k) = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (one_mem_semisimpleSubgroupCarrier k 2 (unipotentTwoSubgroup k)))
  rintro A ⟨h, ⟨hh00, hh11, hh10⟩, rfl, hss⟩
  let N : Matrix (Fin 2) (Fin 2) k := h.val - 1
  have hN_sq : N * N = 0 := matrix_fin_two_ext
    (by simp [N, Matrix.mul_apply, hh00, hh10]) (by simp [N, Matrix.mul_apply, hh00, hh11])
    (by simp [N, Matrix.mul_apply, hh10, hh11]) (by simp [N, Matrix.mul_apply, hh10, hh11])
  have hN_lin : (Matrix.toLin' N : Module.End k (Fin 2 → k)) =
      Matrix.toLin' h.val - algebraMap k (Module.End k (Fin 2 → k)) 1 := by
    rw [map_sub, Matrix.toLin'_one, Algebra.algebraMap_eq_smul_one, one_smul, Module.End.one_eq_id]
  have hN_ss : Module.End.IsSemisimple (Matrix.toLin' N) := by
    rwa [hN_lin, Module.End.isSemisimple_sub_algebraMap_iff]
  have hN_nil : IsNilpotent (Matrix.toLin' N) :=
    ⟨2, by rw [← Matrix.toLin'_pow, sq, hN_sq, map_zero]⟩
  have hN0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hN_nil hN_ss
  have hNmat0 : N = 0 := Matrix.toLin'.injective (hN0.trans (map_zero _).symm)
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hNmat0)

/-- Over every field $k$, the semisimple elements of `unipotentTwoSubgroup k` fail to span
$M_2(k)$. -/
theorem span_semisimple_unipotentTwoSubgroup_ne_top (k : Type*) [Field k] :
    Submodule.span k (semisimpleSubgroupCarrier k 2 (unipotentTwoSubgroup k)) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span k (semisimpleSubgroupCarrier k 2 (unipotentTwoSubgroup k)) ≤
      Submodule.span k (semisimpleSubgroupCarrier k 2 (borelTwoSubgroup k)) :=
    Submodule.span_mono fun _ ⟨h, hh, hA, hss⟩ ↦
      ⟨h, unipotentTwoSubgroup_le_borelTwoSubgroup k hh, hA, hss⟩
  rw [htop, top_le_iff] at hle
  exact span_semisimple_borelTwoSubgroup_ne_top k hle

/-- Over every field $k$, `unipotentTwoSubgroup k` is not Thorne adequate. -/
theorem not_isThorneAdequate_unipotentTwoSubgroup (k : Type*) [Field k] :
    ¬ IsThorneAdequate k (unipotentTwoSubgroup k) :=
  fun h ↦ not_subsingleton_firstCohomology_unipotentTwoSubgroup k h.h1_trivial

/-- **Unipotent characteristic-$p$ double failure** for `unipotentTwoSubgroup (ZMod p)`. -/
theorem not_h1_trivial_and_span_ne_top_unipotentTwoSubgroup_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Subsingleton (NumberTheory.FirstCohomology (unipotentTwoSubgroup (ZMod p))
        (TrivialHMod (ZMod p) (unipotentTwoSubgroup (ZMod p)))) ∧
      Submodule.span (ZMod p)
        (semisimpleSubgroupCarrier (ZMod p) 2 (unipotentTwoSubgroup (ZMod p))) ≠ ⊤ :=
  ⟨not_subsingleton_firstCohomology_unipotentTwoSubgroup (ZMod p),
    span_semisimple_unipotentTwoSubgroup_ne_top (ZMod p)⟩

/-- Concrete specialization at $p = 3$: `unipotentTwoSubgroup (ZMod 3)` fails both `h1_trivial` and
`span_semisimple_eq_top`, hence is not Thorne adequate. -/
theorem not_isThorneAdequate_unipotentTwoSubgroup_zmod_three :
    ¬ Subsingleton (NumberTheory.FirstCohomology (unipotentTwoSubgroup (ZMod 3))
        (TrivialHMod (ZMod 3) (unipotentTwoSubgroup (ZMod 3)))) ∧
      Submodule.span (ZMod 3)
        (semisimpleSubgroupCarrier (ZMod 3) 2 (unipotentTwoSubgroup (ZMod 3))) ≠ ⊤ ∧
      ¬ IsThorneAdequate (ZMod 3) (unipotentTwoSubgroup (ZMod 3)) :=
  ⟨not_subsingleton_firstCohomology_unipotentTwoSubgroup (ZMod 3),
    span_semisimple_unipotentTwoSubgroup_ne_top (ZMod 3),
    not_isThorneAdequate_unipotentTwoSubgroup (ZMod 3)⟩

end DihedralEightAndSharpness

end NumberTheory.ModularityLifting.ThorneAdequacy
