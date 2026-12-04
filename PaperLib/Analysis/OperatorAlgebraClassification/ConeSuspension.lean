module

public import PaperLib.Analysis.OperatorAlgebraClassification.IndexExact
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Cone, Suspension, Loop $C^*$-Algebras, and the Suspension Isomorphism

Formalizes the nonunital $C^*$-algebras $CA$ (`Cone A`), $SA$ (`Suspension A`), and
$LA = \{f \in C([0, 1], A) \mid f(0) = f(1)\}$ (`LoopCStar A`), together with contractibility of
the cone, exactness of the cone and split loop short exact sequences, exactness of the suspension
functor $A \mapsto SA$, and the natural suspension isomorphism
`coneIndexEquiv : NK1 A ≃+ NK0 (Suspension A)`.

## Main declarations

- `CStarAlgebra.coneSubalg`, `CStarAlgebra.suspSubalg`, `CStarAlgebra.loopSubalgebra`,
  `CStarAlgebra.Cone`, `CStarAlgebra.Suspension`, `CStarAlgebra.LoopCStar`: closed
  $*$-subalgebras of $C([0, 1], A)$ and their canonical nonunital $C^*$-algebra carrier types.
- `CStarAlgebra.Cone.evalOne`, `CStarAlgebra.Cone.evalOne_surjective`,
  `CStarAlgebra.Cone.nontrivial`, `CStarAlgebra.Cone.contractHomotopy`,
  `CStarAlgebra.Cone.subsingleton_nk0`, `CStarAlgebra.Cone.subsingleton_nk1`: evaluation at $1$,
  non-vacuity, contraction homotopy, and $K$-theoretic contractibility of $CA$.
- `CStarAlgebra.Suspension.toCone`, `CStarAlgebra.Suspension.cone_exact`,
  `CStarAlgebra.Suspension.map`, `CStarAlgebra.Suspension.map_injective`,
  `CStarAlgebra.Suspension.map_surjective`, `CStarAlgebra.Suspension.map_exact`: cone exact
  sequence $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$ and exactness of $S$.
- `CStarAlgebra.coneIndexEquiv`, `CStarAlgebra.coneIndexEquiv_natural`: natural suspension
  isomorphism $NK_1(A) \simeq_+ NK_0(SA)$.
- `CStarAlgebra.LoopCStar.ofSuspension`, `CStarAlgebra.LoopCStar.evalZero`,
  `CStarAlgebra.LoopCStar.const`, `CStarAlgebra.LoopCStar.nontrivial`,
  `CStarAlgebra.LoopCStar.loop_exact`, `CStarAlgebra.LoopCStar.nk0_split_exact`,
  `CStarAlgebra.LoopCStar.nk1_split_exact`, `CStarAlgebra.LoopCStar.nk0Equiv`,
  `CStarAlgebra.LoopCStar.nk1Equiv`: split loop sequence
  $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$ and induced $K$-theory direct sums.
-/

@[expose] public section

open scoped CStarAlgebra Topology

namespace CStarAlgebra

section Subalgebras

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Closed nonunital $*$-subalgebra of continuous paths $f : [0, 1] \to A$ vanishing at $0$. -/
def coneSubalg : NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = 0}
  mul_mem' {a b} ha hb := by
    change a 0 * b 0 = 0
    rw [ha, hb, mul_zero]
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {a} ha := by
    change c • a 0 = 0
    rw [ha, smul_zero]
  star_mem' {a} ha := by
    change star (a 0) = 0
    rw [ha, star_zero]

/-- Closed nonunital $*$-subalgebra of continuous paths $f : [0, 1] \to A$ vanishing at $0, 1$. -/
def suspSubalg : NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = 0 ∧ f 1 = 0}
  mul_mem' {a b} ha hb :=
    ⟨by change a 0 * b 0 = 0; rw [ha.1, hb.1, mul_zero],
      by change a 1 * b 1 = 0; rw [ha.2, hb.2, mul_zero]⟩
  add_mem' {a b} ha hb :=
    ⟨by change a 0 + b 0 = 0; rw [ha.1, hb.1, add_zero],
      by change a 1 + b 1 = 0; rw [ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {a} ha :=
    ⟨by change c • a 0 = 0; rw [ha.1, smul_zero],
      by change c • a 1 = 0; rw [ha.2, smul_zero]⟩
  star_mem' {a} ha :=
    ⟨by change star (a 0) = 0; rw [ha.1, star_zero],
      by change star (a 1) = 0; rw [ha.2, star_zero]⟩

/-- Closed nonunital $*$-subalgebra of continuous loops $f : [0, 1] \to A$ with $f(0) = f(1)$. -/
def loopSubalgebra : NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | f 0 = f 1}
  mul_mem' {a b} ha hb := by
    change a 0 * b 0 = a 1 * b 1
    rw [ha, hb]
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = a 1 + b 1
    rw [ha, hb]
  zero_mem' := rfl
  smul_mem' c {a} ha := by
    change c • a 0 = c • a 1
    rw [ha]
  star_mem' {a} ha := by
    change star (a 0) = star (a 1)
    rw [ha]

/-- Closedness of the cone $*$-subalgebra `coneSubalg A` in $C([0, 1], A)$. -/
instance isClosed_coneSubalg : IsClosed (coneSubalg A : Set C(unitInterval, A)) :=
  isClosed_eq (continuous_eval_const 0) continuous_const

/-- Closedness of the suspension $*$-subalgebra `suspSubalg A` in $C([0, 1], A)$. -/
instance isClosed_suspSubalg : IsClosed (suspSubalg A : Set C(unitInterval, A)) :=
  (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    (isClosed_eq (continuous_eval_const 1) continuous_const)

/-- Closedness of the loop $*$-subalgebra `loopSubalgebra A` in $C([0, 1], A)$. -/
instance isClosed_loopSubalgebra : IsClosed (loopSubalgebra A : Set C(unitInterval, A)) :=
  isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1)

end Subalgebras

/-! ### Wrapper Types: `Cone`, `Suspension`, and `LoopCStar` -/

/-- The **cone** $CA = \{f \in C([0, 1], A) \mid f(0) = 0\}$ over a nonunital $C^*$-algebra $A$. -/
def Cone (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := coneSubalg A

/-- The **suspension** $SA = \{f \in C([0, 1], A) \mid f(0) = f(1) = 0\}$. -/
def Suspension (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := suspSubalg A

/-- The **loop algebra** $LA = \{f \in C([0, 1], A) \mid f(0) = f(1)\}$. -/
def LoopCStar (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := loopSubalgebra A

section WrapperInstances

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- Canonical nonunital $C^*$-algebra structure on `Cone A` inherited from `coneSubalg A`. -/
noncomputable instance Cone.instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (Cone A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (coneSubalg A))

/-- Spectral partial order on `Cone A`. -/
noncomputable instance Cone.instPartialOrder : PartialOrder (Cone A) :=
  CStarAlgebra.spectralOrder (Cone A)

/-- Spectral $*$-ordered ring structure on `Cone A`. -/
noncomputable instance Cone.instStarOrderedRing : StarOrderedRing (Cone A) :=
  CStarAlgebra.spectralOrderedRing (Cone A)

/-- Canonical nonunital $C^*$-algebra structure on `Suspension A` inherited from `suspSubalg A`. -/
noncomputable instance Suspension.instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (Suspension A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (suspSubalg A))

/-- Spectral partial order on `Suspension A`. -/
noncomputable instance Suspension.instPartialOrder : PartialOrder (Suspension A) :=
  CStarAlgebra.spectralOrder (Suspension A)

/-- Spectral $*$-ordered ring structure on `Suspension A`. -/
noncomputable instance Suspension.instStarOrderedRing : StarOrderedRing (Suspension A) :=
  CStarAlgebra.spectralOrderedRing (Suspension A)

/-- Canonical nonunital $C^*$-algebra structure on `LoopCStar A` inherited from
`loopSubalgebra A`. -/
noncomputable instance LoopCStar.instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (LoopCStar A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (loopSubalgebra A))

/-- Spectral partial order on `LoopCStar A`. -/
noncomputable instance LoopCStar.instPartialOrder : PartialOrder (LoopCStar A) :=
  CStarAlgebra.spectralOrder (LoopCStar A)

/-- Spectral $*$-ordered ring structure on `LoopCStar A`. -/
noncomputable instance LoopCStar.instStarOrderedRing : StarOrderedRing (LoopCStar A) :=
  CStarAlgebra.spectralOrderedRing (LoopCStar A)

end WrapperInstances

/-! ### Accessors, Coercions, and Extensionality -/

namespace Cone

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `Cone A`. -/
def toContinuousMap (f : Cone A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `Cone A`. -/
def mk (f : C(unitInterval, A)) (h0 : f 0 = 0) : Cone A := ⟨f, h0⟩

/-- Underlying continuous map of `Cone.mk f h0`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h0 : f 0 = 0) :
    (mk f h0).toContinuousMap = f := rfl

/-- Elements of `Cone A` vanish at $0$. -/
@[simp] theorem apply_zero (f : Cone A) : f.toContinuousMap 0 = 0 := f.2

/-- Pointwise extensionality for `Cone A`. -/
@[ext] theorem ext {f g : Cone A} (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) :
    f = g := Subtype.ext (ContinuousMap.ext h)

/-- `toContinuousMap` preserves `0`. -/
@[simp] theorem toContinuousMap_zero : (0 : Cone A).toContinuousMap = 0 := rfl

/-- `toContinuousMap` preserves addition. -/
@[simp] theorem toContinuousMap_add (f g : Cone A) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

/-- `toContinuousMap` preserves subtraction. -/
@[simp] theorem toContinuousMap_sub (f g : Cone A) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

/-- `toContinuousMap` preserves negation. -/
@[simp] theorem toContinuousMap_neg (f : Cone A) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

/-- `toContinuousMap` preserves multiplication. -/
@[simp] theorem toContinuousMap_mul (f g : Cone A) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- `toContinuousMap` preserves complex scalar multiplication. -/
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : Cone A) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

/-- `toContinuousMap` preserves the $*$-involution. -/
@[simp] theorem toContinuousMap_star (f : Cone A) :
    (star f).toContinuousMap = star f.toContinuousMap := rfl

/-- The norm on `Cone A` agrees with the supremum norm on $C([0, 1], A)$. -/
theorem norm_eq (f : Cone A) : ‖f‖ = ‖f.toContinuousMap‖ := rfl

/-- The distance on `Cone A` is the supremum norm of the pointwise difference. -/
theorem dist_eq (f g : Cone A) : dist f g = ‖f.toContinuousMap - g.toContinuousMap‖ :=
  dist_eq_norm f g

end

/-- Evaluation at $t = 1$: $\mathrm{ev}_1 : CA \to^{\star} A$. -/
def evalOne (A : Type*) [NonUnitalCStarAlgebra A] : Cone A →⋆ₙₐ[ℂ] A where
  toFun f := f.toContinuousMap 1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Application formula for `evalOne A`. -/
@[simp] theorem evalOne_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : Cone A) :
    evalOne A f = f.toContinuousMap 1 := rfl

/-- Surjectivity of evaluation at $1$, $\mathrm{ev}_1 : CA \to^{\star} A$. -/
theorem evalOne_surjective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Surjective (evalOne A) := fun a ↦ by
  let f : C(unitInterval, A) :=
    ⟨fun t ↦ ((t : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  refine ⟨mk f (by change ((0 : ℝ) : ℂ) • a = 0; simp), ?_⟩
  change ((1 : ℝ) : ℂ) • a = a; simp

/-- Non-vacuity: if $A$ is nontrivial, then the cone $CA$ is nontrivial. -/
theorem nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (Cone A) :=
  (evalOne_surjective A).nontrivial

/-- Functorial action of $\varphi : A \to^{\star} B$ on cones. -/
def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    Cone A →⋆ₙₐ[ℂ] Cone B where
  toFun f := mk ⟨fun t ↦ φ (f.toContinuousMap t),
      (map_continuous φ).comp f.toContinuousMap.2⟩
    (by change φ (f.toContinuousMap 0) = 0; rw [f.apply_zero, map_zero])
  map_smul' c f := ext fun t ↦ map_smul φ c (f.toContinuousMap t)
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun t ↦ map_add φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_mul' f g := ext fun t ↦ map_mul φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_star' f := ext fun t ↦ map_star φ (f.toContinuousMap t)

/-- Pointwise evaluation of `Cone.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : Cone A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Contraction homotopy $H_t(f)(s) = f(t \cdot s)$ on `Cone A`. -/
def contractHomotopy (A : Type*) [NonUnitalCStarAlgebra A] (t : unitInterval) :
    Cone A →⋆ₙₐ[ℂ] Cone A where
  toFun f := mk ⟨fun s ↦ f.toContinuousMap (t * s),
    f.toContinuousMap.2.comp (continuous_const.mul continuous_id)⟩
    (by
      change f.toContinuousMap (t * 0) = 0
      rw [mul_zero, f.apply_zero])
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of `contractHomotopy A t f`. -/
@[simp] theorem contractHomotopy_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (t : unitInterval) (f : Cone A) (s : unitInterval) :
    (contractHomotopy A t f).toContinuousMap s = f.toContinuousMap (t * s) := rfl

/-- At $t = 0$, the contraction homotopy on `Cone A` is the zero homomorphism. -/
theorem contractHomotopy_zero (A : Type*) [NonUnitalCStarAlgebra A] :
    contractHomotopy A 0 = 0 :=
  NonUnitalStarAlgHom.ext fun f ↦ ext fun s ↦ by
    change f.toContinuousMap (0 * s) = 0
    rw [zero_mul, f.apply_zero]

/-- At $t = 1$, the contraction homotopy on `Cone A` is the identity homomorphism. -/
theorem contractHomotopy_one (A : Type*) [NonUnitalCStarAlgebra A] :
    contractHomotopy A 1 = NonUnitalStarAlgHom.id ℂ (Cone A) :=
  NonUnitalStarAlgHom.ext fun f ↦ ext fun s ↦ by
    change f.toContinuousMap (1 * s) = f.toContinuousMap s
    rw [one_mul]

/-- Strong continuity of the contraction homotopy $t \mapsto H_t(f)$ on `Cone A`. -/
theorem continuous_contractHomotopy {A : Type*} [NonUnitalCStarAlgebra A] (f : Cone A) :
    Continuous (fun t : unitInterval ↦ contractHomotopy A t f) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have huc : UniformContinuous f.toContinuousMap :=
    CompactSpace.uniformContinuous_of_continuous f.toContinuousMap.continuous
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [dist_eq]
  have hle : ‖(contractHomotopy A t f).toContinuousMap -
      (contractHomotopy A t₀ f).toContinuousMap‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro s
    change ‖f.toContinuousMap (t * s) - f.toContinuousMap (t₀ * s)‖ ≤ ε / 2
    rw [← dist_eq_norm]
    have hd : dist (t * s) (t₀ * s) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq] at ht ⊢
      have hsub : ((t * s : unitInterval) : ℝ) - ((t₀ * s : unitInterval) : ℝ) =
          ((t : ℝ) - (t₀ : ℝ)) * (s : ℝ) := by
        change (t : ℝ) * (s : ℝ) - (t₀ : ℝ) * (s : ℝ) = _
        ring
      rw [hsub, abs_mul, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) s.2.2) ht
    exact (hδ_prop hd).le
  linarith

/-- The cone $CA$ has trivial $NK_0$. -/
theorem subsingleton_nk0 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (NK0 (Cone A)) := by
  have heq : NK0.map (contractHomotopy A 0) = NK0.map (contractHomotopy A 1) :=
    NK0.map_eq_of_homotopy (continuous_contractHomotopy (A := A))
  rw [contractHomotopy_zero, contractHomotopy_one, NK0.map_zero_hom, NK0.map_id] at heq
  refine ⟨fun x y ↦ ?_⟩
  have hx : (0 : NK0 (Cone A)) = x := DFunLike.congr_fun heq x
  have hy : (0 : NK0 (Cone A)) = y := DFunLike.congr_fun heq y
  exact hx.symm.trans hy

/-- The cone $CA$ has trivial $NK_1$. -/
theorem subsingleton_nk1 (A : Type*) [NonUnitalCStarAlgebra A] :
    Subsingleton (NK1 (Cone A)) := by
  have heq : NK1.map (contractHomotopy A 0) = NK1.map (contractHomotopy A 1) :=
    NK1.map_eq_of_homotopy (continuous_contractHomotopy (A := A))
  rw [contractHomotopy_zero, contractHomotopy_one, NK1.map_zero_hom, NK1.map_id] at heq
  refine ⟨fun x y ↦ ?_⟩
  have hx : (0 : NK1 (Cone A)) = x := DFunLike.congr_fun heq x
  have hy : (0 : NK1 (Cone A)) = y := DFunLike.congr_fun heq y
  exact hx.symm.trans hy

end Cone

namespace Suspension

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `Suspension A`. -/
def toContinuousMap (f : Suspension A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `Suspension A`. -/
def mk (f : C(unitInterval, A)) (h0 : f 0 = 0) (h1 : f 1 = 0) : Suspension A := ⟨f, h0, h1⟩

/-- Underlying continuous map of `Suspension.mk f h0 h1`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (mk f h0 h1).toContinuousMap = f := rfl

/-- Elements of `Suspension A` vanish at $0$. -/
@[simp] theorem apply_zero (f : Suspension A) : f.toContinuousMap 0 = 0 := f.2.1

/-- Elements of `Suspension A` vanish at $1$. -/
@[simp] theorem apply_one (f : Suspension A) : f.toContinuousMap 1 = 0 := f.2.2

/-- Pointwise extensionality for `Suspension A`. -/
@[ext] theorem ext {f g : Suspension A}
    (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- `toContinuousMap` preserves `0`. -/
@[simp] theorem toContinuousMap_zero : (0 : Suspension A).toContinuousMap = 0 := rfl

/-- `toContinuousMap` preserves addition. -/
@[simp] theorem toContinuousMap_add (f g : Suspension A) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

/-- `toContinuousMap` preserves subtraction. -/
@[simp] theorem toContinuousMap_sub (f g : Suspension A) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

/-- `toContinuousMap` preserves negation. -/
@[simp] theorem toContinuousMap_neg (f : Suspension A) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

/-- `toContinuousMap` preserves multiplication. -/
@[simp] theorem toContinuousMap_mul (f g : Suspension A) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

/-- `toContinuousMap` preserves complex scalar multiplication. -/
@[simp] theorem toContinuousMap_smul (c : ℂ) (f : Suspension A) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

/-- `toContinuousMap` preserves the $*$-involution. -/
@[simp] theorem toContinuousMap_star (f : Suspension A) :
    (star f).toContinuousMap = star f.toContinuousMap := rfl

/-- The norm on `Suspension A` agrees with the supremum norm on $C([0, 1], A)$. -/
theorem norm_eq (f : Suspension A) : ‖f‖ = ‖f.toContinuousMap‖ := rfl

/-- The distance on `Suspension A` is the supremum norm of the pointwise difference. -/
theorem dist_eq (f g : Suspension A) :
    dist f g = ‖f.toContinuousMap - g.toContinuousMap‖ :=
  dist_eq_norm f g

end

/-- Canonical inclusion $SA \hookrightarrow CA$. -/
def toCone (A : Type*) [NonUnitalCStarAlgebra A] : Suspension A →⋆ₙₐ[ℂ] Cone A where
  toFun f := Cone.mk f.toContinuousMap f.apply_zero
  map_smul' _ _ := Cone.ext fun _ ↦ rfl
  map_zero' := Cone.ext fun _ ↦ rfl
  map_add' _ _ := Cone.ext fun _ ↦ rfl
  map_mul' _ _ := Cone.ext fun _ ↦ rfl
  map_star' _ := Cone.ext fun _ ↦ rfl

/-- Pointwise evaluation of `toCone A f`. -/
@[simp] theorem toCone_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (f : Suspension A) (t : unitInterval) :
    (toCone A f).toContinuousMap t = f.toContinuousMap t := rfl

/-- Injectivity of the canonical inclusion $SA \hookrightarrow CA$. -/
theorem toCone_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (toCone A) := fun _ _ h ↦
  ext fun t ↦ congrArg (fun g : Cone A ↦ g.toContinuousMap t) h

/-- Exactness of $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$. -/
theorem cone_exact (A : Type*) [NonUnitalCStarAlgebra A] (f : Cone A) :
    Cone.evalOne A f = 0 ↔ ∃ g : Suspension A, toCone A g = f := by
  refine ⟨fun h1 ↦ ⟨mk f.toContinuousMap f.apply_zero h1, Cone.ext fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact g.apply_one

/-- Functorial action of $\varphi : A \to^{\star} B$ on suspensions. -/
def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    Suspension A →⋆ₙₐ[ℂ] Suspension B where
  toFun f := mk ⟨fun t ↦ φ (f.toContinuousMap t),
      (map_continuous φ).comp f.toContinuousMap.2⟩
    (by change φ (f.toContinuousMap 0) = 0; rw [f.apply_zero, map_zero])
    (by change φ (f.toContinuousMap 1) = 0; rw [f.apply_one, map_zero])
  map_smul' c f := ext fun t ↦ map_smul φ c (f.toContinuousMap t)
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun t ↦ map_add φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_mul' f g := ext fun t ↦ map_mul φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_star' f := ext fun t ↦ map_star φ (f.toContinuousMap t)

/-- Pointwise evaluation of `Suspension.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : Suspension A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Functoriality on identities: `Suspension.map id = id`. -/
@[simp] theorem map_id (A : Type*) [NonUnitalCStarAlgebra A] :
    map (NonUnitalStarAlgHom.id ℂ A) = NonUnitalStarAlgHom.id ℂ (Suspension A) :=
  NonUnitalStarAlgHom.ext fun _ ↦ ext fun _ ↦ rfl

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Functoriality on compositions: `Suspension.map (ψ ∘ φ) = Suspension.map ψ ∘ Suspension.map φ`.
-/
@[simp] theorem map_comp {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  NonUnitalStarAlgHom.ext fun _ ↦ ext fun _ ↦ rfl

/-- Suspension preserves injectivity of nonunital $*$-homomorphisms. -/
theorem map_injective {B : Type*} [NonUnitalCStarAlgebra B] {φ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) : Function.Injective (map φ) := fun _ _ h ↦
  ext fun t ↦ hφ (congrArg (fun g : Suspension B ↦ g.toContinuousMap t) h)

private def tent (M : ℕ) (k : Fin (M + 1)) (t : unitInterval) : ℝ :=
  max 0 (1 - |(M : ℝ) * (t : ℝ) - (k : ℝ)|)

private lemma continuous_tent (M : ℕ) (k : Fin (M + 1)) : Continuous (tent M k) :=
  continuous_const.max (continuous_const.sub
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)

private lemma tent_nonneg (M : ℕ) (k : Fin (M + 1)) (t : unitInterval) : 0 ≤ tent M k t :=
  le_max_left _ _

private lemma tent_zero_of_ne_zero {M : ℕ} {k : Fin (M + 1)} (hk : k.1 ≠ 0) :
    tent M k 0 = 0 := by
  dsimp only [tent]
  have h1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have habs : |(M : ℝ) * ((0 : unitInterval) : ℝ) - (k.1 : ℝ)| = (k.1 : ℝ) := by
    change |(M : ℝ) * 0 - (k.1 : ℝ)| = (k.1 : ℝ)
    rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs, max_eq_left (by linarith)]

private lemma tent_one_of_ne_last {M : ℕ} {k : Fin (M + 1)} (hk : k.1 ≠ M) :
    tent M k 1 = 0 := by
  dsimp only [tent]
  have hlt : k.1 < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hk
  have h1 : (1 : ℝ) ≤ (M : ℝ) - (k.1 : ℝ) := by
    have : k.1 + 1 ≤ M := hlt
    have hcast : (k.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have habs : |(M : ℝ) * ((1 : unitInterval) : ℝ) - (k.1 : ℝ)| = (M : ℝ) - (k.1 : ℝ) := by
    change |(M : ℝ) * 1 - (k.1 : ℝ)| = (M : ℝ) - (k.1 : ℝ)
    rw [mul_one, abs_of_nonneg (by linarith)]
  rw [habs, max_eq_left (by linarith)]

/-- Piecewise-linear tent-function approximation shows that suspension preserves surjectivity. -/
theorem map_surjective {B : Type*} [NonUnitalCStarAlgebra B] {π : A →⋆ₙₐ[ℂ] B}
    (hπ : Function.Surjective π) : Function.Surjective (map π) := by
  refine NonUnitalStarAlgHom.surjective_of_denseRange ?_
  rw [Metric.denseRange_iff]
  intro g ε hε
  have huc : UniformContinuous g.toContinuousMap :=
    CompactSpace.uniformContinuous_of_continuous g.toContinuousMap.continuous
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := max N 2
  have hM_ge2 : 2 ≤ M := le_max_right N 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_inv : 1 / (M : ℝ) < δ := by
    have hMN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 2
    have h1 : 1 / δ < (M : ℝ) := lt_of_lt_of_le hN hMN
    exact (div_lt_iff₀ hM_pos).mpr (by
      have := (div_lt_iff₀ hδ).mp h1
      linarith)
  let grid : Fin (M + 1) → unitInterval := fun k ↦
    ⟨(k.1 : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_le_one hM_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.2)⟩
  let liftA : Fin (M + 1) → A := fun k ↦
    if k.1 = 0 ∨ k.1 = M then 0 else Classical.choose (hπ (g.toContinuousMap (grid k)))
  have hlift : ∀ k : Fin (M + 1), π (liftA k) = g.toContinuousMap (grid k) := fun k ↦ by
    dsimp only [liftA]
    split_ifs with hk
    · rw [map_zero]
      rcases hk with h0 | hM
      · have hg0 : grid k = 0 := Subtype.ext (by
          change (k.1 : ℝ) / (M : ℝ) = 0; rw [h0, Nat.cast_zero, zero_div])
        rw [hg0, g.apply_zero]
      · have hg1 : grid k = 1 := Subtype.ext (by
          change (k.1 : ℝ) / (M : ℝ) = 1; rw [hM, div_self hM_pos.ne'])
        rw [hg1, g.apply_one]
    · exact Classical.choose_spec (hπ (g.toContinuousMap (grid k)))
  let fC : C(unitInterval, A) :=
    ⟨fun t ↦ ∑ k : Fin (M + 1), ((tent M k t : ℝ) : ℂ) • liftA k, by
      refine Finset.induction_on (Finset.univ : Finset (Fin (M + 1)))
        (by simpa using (continuous_const : Continuous fun _ : unitInterval ↦ (0 : A)))
        fun a s ha ih ↦ ?_
      have heq : (fun t : unitInterval ↦
          ∑ k ∈ insert a s, ((tent M k t : ℝ) : ℂ) • liftA k) =
          fun t ↦ ((tent M a t : ℝ) : ℂ) • liftA a +
            ∑ k ∈ s, ((tent M k t : ℝ) : ℂ) • liftA k :=
        funext fun t ↦ Finset.sum_insert ha
      rw [heq]
      exact ((Complex.continuous_ofReal.comp (continuous_tent M a)).smul
        continuous_const).add ih⟩
  have hf0 : fC 0 = 0 := by
    change ∑ k : Fin (M + 1), ((tent M k 0 : ℝ) : ℂ) • liftA k = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · have hl : liftA k = 0 := by dsimp only [liftA]; simp only [hk, true_or, ↓reduceIte]
      rw [hl, smul_zero]
    · rw [tent_zero_of_ne_zero hk, Complex.ofReal_zero, zero_smul]
  have hf1 : fC 1 = 0 := by
    change ∑ k : Fin (M + 1), ((tent M k 1 : ℝ) : ℂ) • liftA k = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 = M
    · have hl : liftA k = 0 := by dsimp only [liftA]; simp only [hk, or_true, ↓reduceIte]
      rw [hl, smul_zero]
    · rw [tent_one_of_ne_last hk, Complex.ofReal_zero, zero_smul]
  refine ⟨mk fC hf0 hf1, ?_⟩
  rw [dist_comm, dist_eq]
  have hle : ‖(map π (mk fC hf0 hf1)).toContinuousMap - g.toContinuousMap‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro t
    simp only [ContinuousMap.sub_apply, map_apply, toContinuousMap_mk, ContinuousMap.coe_mk, fC]
    rw [map_sum]
    have hsum_map :
        (∑ k : Fin (M + 1), π (((tent M k t : ℝ) : ℂ) • liftA k)) =
          ∑ k : Fin (M + 1), ((tent M k t : ℝ) : ℂ) • g.toContinuousMap (grid k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hlift k]
    rw [hsum_map]
    -- Choose interval index j ∈ {0, ..., M - 1} with j ≤ M * t ≤ j + 1.
    let jNat : ℕ := if (t : ℝ) = 1 then M - 1 else Nat.floor ((M : ℝ) * (t : ℝ))
    have hj_lt : jNat < M := by
      dsimp only [jNat]
      split_ifs with ht1
      · omega
      · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        exact (Nat.floor_lt (mul_nonneg hM_pos.le t.2.1)).mpr (by nlinarith)
    have hj_le : (jNat : ℝ) ≤ (M : ℝ) * (t : ℝ) := by
      dsimp only [jNat]
      split_ifs with ht1
      · rw [ht1, mul_one]
        have : M - 1 ≤ M := Nat.sub_le M 1
        exact_mod_cast this
      · exact Nat.floor_le (mul_nonneg hM_pos.le t.2.1)
    have hj_ge : (M : ℝ) * (t : ℝ) ≤ (jNat : ℝ) + 1 := by
      dsimp only [jNat]
      split_ifs with ht1
      · rw [ht1, mul_one]
        have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
        linarith
      · exact (Nat.lt_floor_add_one _).le
    let k₀ : Fin (M + 1) := ⟨jNat, by omega⟩
    let k₁ : Fin (M + 1) := ⟨jNat + 1, by omega⟩
    have hk_ne : k₀ ≠ k₁ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
    have htent_other : ∀ k : Fin (M + 1), k ≠ k₀ → k ≠ k₁ → tent M k t = 0 :=
      fun k h0 h1 ↦ by
        have hk0 : k.1 ≠ jNat := fun h ↦ h0 (Fin.ext h)
        have hk1 : k.1 ≠ jNat + 1 := fun h ↦ h1 (Fin.ext h)
        dsimp only [tent]
        have habs : 1 ≤ |(M : ℝ) * (t : ℝ) - (k.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hk0 with hlt | hgt
          · have hle' : k.1 + 1 ≤ jNat := hlt
            have hcast : (k.1 : ℝ) + 1 ≤ (jNat : ℝ) := by exact_mod_cast hle'
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hge' : jNat + 2 ≤ k.1 := by omega
            have hcast : (jNat : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast hge'
            rw [abs_of_nonpos (by linarith)]; linarith
        exact max_eq_left (by linarith)
    have htent0 : tent M k₀ t = 1 - ((M : ℝ) * (t : ℝ) - (jNat : ℝ)) := by
      dsimp only [tent, k₀]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have htent1 : tent M k₁ t = (M : ℝ) * (t : ℝ) - (jNat : ℝ) := by
      dsimp only [tent, k₁]
      rw [Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)]
      have hring : 1 - -((M : ℝ) * (t : ℝ) - ((jNat : ℝ) + 1)) =
          (M : ℝ) * (t : ℝ) - (jNat : ℝ) := by ring
      rw [hring, max_eq_right (by linarith)]
    let c₀ : ℂ := ((tent M k₀ t : ℝ) : ℂ)
    let c₁ : ℂ := ((tent M k₁ t : ℝ) : ℂ)
    have hsum_two :
        (∑ k : Fin (M + 1), ((tent M k t : ℝ) : ℂ) • g.toContinuousMap (grid k)) =
          c₀ • g.toContinuousMap (grid k₀) + c₁ • g.toContinuousMap (grid k₁) := by
      rw [Finset.sum_eq_add k₀ k₁ hk_ne
        (fun k _ ⟨h0, h1⟩ ↦ by rw [htent_other k h0 h1, Complex.ofReal_zero, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)
        (fun h ↦ absurd (Finset.mem_univ k₁) h)]
    have hsum_one : c₀ + c₁ = 1 := by
      dsimp only [c₀, c₁]
      rw [← Complex.ofReal_add, htent0, htent1]
      norm_cast; ring
    have hdiff :
        (∑ k : Fin (M + 1), ((tent M k t : ℝ) : ℂ) • g.toContinuousMap (grid k)) -
            g.toContinuousMap t =
          c₀ • (g.toContinuousMap (grid k₀) - g.toContinuousMap t) +
            c₁ • (g.toContinuousMap (grid k₁) - g.toContinuousMap t) := by
      rw [hsum_two, smul_sub, smul_sub]
      calc _ = c₀ • g.toContinuousMap (grid k₀) + c₁ • g.toContinuousMap (grid k₁) -
              (c₀ + c₁) • g.toContinuousMap t := by rw [hsum_one, one_smul]
        _ = _ := by rw [add_smul]; abel
    rw [hdiff]
    have hd0 : dist (grid k₀) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(jNat : ℝ) / (M : ℝ) - (t : ℝ)| < δ
      have hsub : (jNat : ℝ) / (M : ℝ) - (t : ℝ) =
          -((M : ℝ) * (t : ℝ) - (jNat : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']; ring
      rw [hsub, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos hM_pos]
      exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hM_pos).mpr (by linarith)) hM_inv
    have hd1 : dist (grid k₁) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |((jNat + 1 : ℕ) : ℝ) / (M : ℝ) - (t : ℝ)| < δ
      rw [Nat.cast_add, Nat.cast_one]
      have hsub : ((jNat : ℝ) + 1) / (M : ℝ) - (t : ℝ) =
          (((jNat : ℝ) + 1) - (M : ℝ) * (t : ℝ)) / (M : ℝ) := by
        field_simp [hM_pos.ne']
      rw [hsub, abs_div, abs_of_nonneg (by linarith), abs_of_pos hM_pos]
      exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hM_pos).mpr (by linarith)) hM_inv
    have hg0 : ‖g.toContinuousMap (grid k₀) - g.toContinuousMap t‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]; exact (hδ_prop hd0).le
    have hg1 : ‖g.toContinuousMap (grid k₁) - g.toContinuousMap t‖ ≤ ε / 2 := by
      rw [← dist_eq_norm]; exact (hδ_prop hd1).le
    have hnorm0 : ‖c₀‖ = tent M k₀ t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg M k₀ t)]
    have hnorm1 : ‖c₁‖ = tent M k₁ t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg M k₁ t)]
    calc ‖c₀ • (g.toContinuousMap (grid k₀) - g.toContinuousMap t) +
            c₁ • (g.toContinuousMap (grid k₁) - g.toContinuousMap t)‖
        ≤ ‖c₀ • (g.toContinuousMap (grid k₀) - g.toContinuousMap t)‖ +
          ‖c₁ • (g.toContinuousMap (grid k₁) - g.toContinuousMap t)‖ :=
          norm_add_le _ _
      _ = tent M k₀ t * ‖g.toContinuousMap (grid k₀) - g.toContinuousMap t‖ +
          tent M k₁ t * ‖g.toContinuousMap (grid k₁) - g.toContinuousMap t‖ := by
          rw [norm_smul, norm_smul, hnorm0, hnorm1]
      _ ≤ tent M k₀ t * (ε / 2) + tent M k₁ t * (ε / 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hg0 (tent_nonneg M k₀ t))
            (mul_le_mul_of_nonneg_left hg1 (tent_nonneg M k₁ t))
      _ = (tent M k₀ t + tent M k₁ t) * (ε / 2) := by ring
      _ = ε / 2 := by rw [htent0, htent1]; ring
  linarith

/-- Suspension preserves exactness in the middle of a short exact sequence. -/
theorem map_exact {I B : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra B]
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    (f : Suspension A) :
    map π f = 0 ↔ ∃ g : Suspension I, map j g = f := by
  constructor
  · intro hf
    have hpt : ∀ t, ∃ x : I, j x = f.toContinuousMap t := fun t ↦
      (hexact _).mp (congrArg (fun h : Suspension B ↦ h.toContinuousMap t) hf)
    let gFun : unitInterval → I := fun t ↦ Classical.choose (hpt t)
    have hgFun : ∀ t, j (gFun t) = f.toContinuousMap t := fun t ↦
      Classical.choose_spec (hpt t)
    have hj_isom : Isometry j := NonUnitalStarAlgHom.isometry j hj
    have hg_cont : Continuous gFun := hj_isom.isUniformInducing.isInducing.continuous_iff.mpr (by
      have hEq : (⇑j ∘ gFun) = fun t ↦ f.toContinuousMap t := funext hgFun
      rw [hEq]; exact f.toContinuousMap.continuous)
    have hg0 : gFun 0 = 0 := hj (by rw [hgFun 0, f.apply_zero, map_zero])
    have hg1 : gFun 1 = 0 := hj (by rw [hgFun 1, f.apply_one, map_zero])
    exact ⟨mk ⟨gFun, hg_cont⟩ hg0 hg1, ext fun t ↦ hgFun t⟩
  · rintro ⟨g, rfl⟩
    refine ext fun t ↦ ?_
    change π (j (g.toContinuousMap t)) = 0
    exact (hexact (j (g.toContinuousMap t))).mpr ⟨g.toContinuousMap t, rfl⟩

end

end Suspension

/-! ### The Natural Suspension Isomorphism `NK1 A ≃+ NK0 (Suspension A)` -/

section SuspensionIsomorphism

/-- The **cone connecting isomorphism** $NK_1(A) \xrightarrow{\sim} NK_0(SA)$ from the exact
sequence $0 \to SA \to CA \xrightarrow{\mathrm{ev}_1} A \to 0$. -/
noncomputable def coneIndexEquiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK1 A ≃+ NK0 (Suspension A) := by
  refine AddEquiv.ofBijective
    (indexHom (Suspension.toCone_injective A) (Cone.evalOne_surjective A)
      (Suspension.cone_exact A)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (indexHom_exact_at_nk1 (Suspension.toCone_injective A)
      (Cone.evalOne_surjective A) (Suspension.cone_exact A) x).mp hx
    have _ := Cone.subsingleton_nk1 A
    rw [Subsingleton.elim y 0, map_zero]
  · intro z
    have _ := Cone.subsingleton_nk0 A
    have hz : NK0.map (Suspension.toCone A) z = 0 := Subsingleton.elim _ 0
    exact (indexHom_exact_at_nk0 (Suspension.toCone_injective A)
      (Cone.evalOne_surjective A) (Suspension.cone_exact A) z).mp hz

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Naturality of `coneIndexEquiv`**:
$NK_0(S\varphi) \circ \delta_A = \delta_B \circ NK_1(\varphi)$. -/
theorem coneIndexEquiv_natural (φ : A →⋆ₙₐ[ℂ] B) :
    (NK0.map (Suspension.map φ)).comp (coneIndexEquiv A).toAddMonoidHom =
      (coneIndexEquiv B).toAddMonoidHom.comp (NK1.map φ) := by
  exact indexHom_natural
    (Suspension.toCone_injective A) (Cone.evalOne_surjective A) (Suspension.cone_exact A)
    (Suspension.toCone_injective B) (Cone.evalOne_surjective B) (Suspension.cone_exact B)
    (fI := Suspension.map φ) (fA := Cone.map φ) (fB := φ)
    (NonUnitalStarAlgHom.ext fun _ ↦ Cone.ext fun _ ↦ rfl)
    (NonUnitalStarAlgHom.ext fun _ ↦ rfl)

end SuspensionIsomorphism

/-! ### The Split Loop Sequence $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$ -/

namespace LoopCStar

section

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Underlying continuous map $f : [0, 1] \to A$ of an element of `LoopCStar A`. -/
def toContinuousMap (f : LoopCStar A) : C(unitInterval, A) := Subtype.val f

/-- Constructor for `LoopCStar A`. -/
def mk (f : C(unitInterval, A)) (h : f 0 = f 1) : LoopCStar A := ⟨f, h⟩

/-- Underlying continuous map of `LoopCStar.mk f h`. -/
@[simp] theorem toContinuousMap_mk (f : C(unitInterval, A)) (h : f 0 = f 1) :
    (mk f h).toContinuousMap = f := rfl

/-- Boundary periodicity of an element of `LoopCStar A`: $f(0) = f(1)$. -/
theorem apply_zero_eq_one (f : LoopCStar A) : f.toContinuousMap 0 = f.toContinuousMap 1 := f.2

/-- Pointwise extensionality for `LoopCStar A`. -/
@[ext] theorem ext {f g : LoopCStar A}
    (h : ∀ t, f.toContinuousMap t = g.toContinuousMap t) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

end

/-- Canonical inclusion $SA \hookrightarrow LA$. -/
def ofSuspension (A : Type*) [NonUnitalCStarAlgebra A] :
    Suspension A →⋆ₙₐ[ℂ] LoopCStar A where
  toFun f := mk f.toContinuousMap (f.apply_zero.trans f.apply_one.symm)
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of `ofSuspension A f`. -/
@[simp] theorem ofSuspension_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (f : Suspension A) (t : unitInterval) :
    (ofSuspension A f).toContinuousMap t = f.toContinuousMap t := rfl

/-- Injectivity of the canonical inclusion $SA \hookrightarrow LA$. -/
theorem ofSuspension_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (ofSuspension A) := fun _ _ h ↦
  Suspension.ext fun t ↦ congrArg (fun g : LoopCStar A ↦ g.toContinuousMap t) h

/-- Evaluation at $t = 0$: $\mathrm{ev}_0 : LA \to^{\star} A$. -/
def evalZero (A : Type*) [NonUnitalCStarAlgebra A] : LoopCStar A →⋆ₙₐ[ℂ] A where
  toFun f := f.toContinuousMap 0
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Application formula for `evalZero A`. -/
@[simp] theorem evalZero_apply {A : Type*} [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    evalZero A f = f.toContinuousMap 0 := rfl

/-- Constant loop splitting $A \hookrightarrow LA$. -/
def const (A : Type*) [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] LoopCStar A where
  toFun a := mk (ContinuousMap.const unitInterval a) rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_star' _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of the constant loop `const A a`. -/
@[simp] theorem const_apply {A : Type*} [NonUnitalCStarAlgebra A] (a : A) (t : unitInterval) :
    (const A a).toContinuousMap t = a := rfl

/-- Section identity $\mathrm{ev}_0 \circ \mathrm{const} = \mathrm{id}_A$. -/
theorem evalZero_comp_const (A : Type*) [NonUnitalCStarAlgebra A] :
    (evalZero A).comp (const A) = NonUnitalStarAlgHom.id ℂ A :=
  NonUnitalStarAlgHom.ext fun _ ↦ rfl

/-- Non-vacuity: if $A$ is nontrivial, then the loop algebra $LA$ is nontrivial. -/
theorem nontrivial (A : Type*) [NonUnitalCStarAlgebra A] [Nontrivial A] :
    Nontrivial (LoopCStar A) :=
  Function.Injective.nontrivial (f := const A) fun _ _ h ↦ by
    simpa only [evalZero_apply, const_apply] using congrArg (evalZero A) h

/-- Exactness of $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
theorem loop_exact (A : Type*) [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    evalZero A f = 0 ↔ ∃ g : Suspension A, ofSuspension A g = f := by
  refine ⟨fun h0 ↦ ⟨Suspension.mk f.toContinuousMap h0 (f.apply_zero_eq_one.symm.trans h0),
    ext fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact g.apply_zero

/-- Functorial action of $\varphi : A \to^{\star} B$ on loop algebras. -/
def map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    LoopCStar A →⋆ₙₐ[ℂ] LoopCStar B where
  toFun f := mk ⟨fun t ↦ φ (f.toContinuousMap t),
      (map_continuous φ).comp f.toContinuousMap.2⟩
    (by change φ (f.toContinuousMap 0) = φ (f.toContinuousMap 1); rw [f.apply_zero_eq_one])
  map_smul' c f := ext fun t ↦ map_smul φ c (f.toContinuousMap t)
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun t ↦ map_add φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_mul' f g := ext fun t ↦ map_mul φ (f.toContinuousMap t) (g.toContinuousMap t)
  map_star' f := ext fun t ↦ map_star φ (f.toContinuousMap t)

/-- Pointwise evaluation of `LoopCStar.map φ f`. -/
@[simp] theorem map_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (f : LoopCStar A) (t : unitInterval) :
    (map φ f).toContinuousMap t = φ (f.toContinuousMap t) := rfl

/-- Split exactness of $NK_0$ for $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
@[nolint unusedArguments]
theorem nk0_split_exact (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Injective (NK0.map (ofSuspension A)) ∧
      Function.Surjective (NK0.map (evalZero A)) ∧
      (∀ g : NK0 (LoopCStar A), NK0.map (evalZero A) g = 0 ↔
        ∃ x : NK0 (Suspension A), NK0.map (ofSuspension A) x = g) :=
  CStarAlgebra.nk0_split_exact (ofSuspension_injective A) (loop_exact A) (evalZero_comp_const A)

/-- Split exactness of $NK_1$ for $0 \to SA \to LA \xrightarrow{\mathrm{ev}_0} A \to 0$. -/
theorem nk1_split_exact (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Injective (NK1.map (ofSuspension A)) ∧
      Function.Surjective (NK1.map (evalZero A)) ∧
      (∀ g : NK1 (LoopCStar A), NK1.map (evalZero A) g = 0 ↔
        ∃ x : NK1 (Suspension A), NK1.map (ofSuspension A) x = g) :=
  CStarAlgebra.nk1_split_exact (ofSuspension_injective A) (loop_exact A) (evalZero_comp_const A)

/-- Direct-sum decomposition $NK_0(LA) \simeq_+ NK_0(SA) \times NK_0(A)$. -/
noncomputable def nk0Equiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK0 (Suspension A) × NK0 A ≃+ NK0 (LoopCStar A) := by
  have ⟨hinj, _, hex⟩ := nk0_split_exact A
  let φ : NK0 (Suspension A) × NK0 A →+ NK0 (LoopCStar A) :=
    { toFun := fun p ↦ NK0.map (ofSuspension A) p.1 + NK0.map (const A) p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hcomp_id : ∀ y : NK0 A, NK0.map (evalZero A) (NK0.map (const A) y) = y := fun y ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, evalZero_comp_const, NK0.map_id,
      AddMonoidHom.id_apply]
  have hcomp_zero : ∀ x : NK0 (Suspension A),
      NK0.map (evalZero A) (NK0.map (ofSuspension A) x) = 0 := fun x ↦
    (hex _).mpr ⟨x, rfl⟩
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hy : y = 0 := by
      have h0 := congrArg (NK0.map (evalZero A)) hxy
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zero,
        hcomp_zero, zero_add, hcomp_id] at h0
      exact h0
    subst hy
    have hx : x = 0 := hinj (by simpa [φ] using hxy)
    exact Prod.ext hx rfl
  · intro g
    let y := NK0.map (evalZero A) g
    have hdiff : NK0.map (evalZero A) (g - NK0.map (const A) y) = 0 := by
      rw [map_sub, hcomp_id, sub_self]
    obtain ⟨x, hx⟩ := (hex _).mp hdiff
    refine ⟨(x, y), ?_⟩
    change NK0.map (ofSuspension A) x + NK0.map (const A) y = g
    rw [hx, sub_add_cancel]

/-- Direct-sum decomposition $NK_1(LA) \simeq_+ NK_1(SA) \times NK_1(A)$. -/
noncomputable def nk1Equiv (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    NK1 (Suspension A) × NK1 A ≃+ NK1 (LoopCStar A) := by
  have ⟨hinj, _, hex⟩ := nk1_split_exact A
  let φ : NK1 (Suspension A) × NK1 A →+ NK1 (LoopCStar A) :=
    { toFun := fun p ↦ NK1.map (ofSuspension A) p.1 + NK1.map (const A) p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hcomp_id : ∀ y : NK1 A, NK1.map (evalZero A) (NK1.map (const A) y) = y := fun y ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, evalZero_comp_const, NK1.map_id,
      AddMonoidHom.id_apply]
  have hcomp_zero : ∀ x : NK1 (Suspension A),
      NK1.map (evalZero A) (NK1.map (ofSuspension A) x) = 0 := fun x ↦
    (hex _).mpr ⟨x, rfl⟩
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hy : y = 0 := by
      have h0 := congrArg (NK1.map (evalZero A)) hxy
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zero,
        hcomp_zero, zero_add, hcomp_id] at h0
      exact h0
    subst hy
    have hx : x = 0 := hinj (by simpa [φ] using hxy)
    exact Prod.ext hx rfl
  · intro g
    let y := NK1.map (evalZero A) g
    have hdiff : NK1.map (evalZero A) (g - NK1.map (const A) y) = 0 := by
      rw [map_sub, hcomp_id, sub_self]
    obtain ⟨x, hx⟩ := (hex _).mp hdiff
    refine ⟨(x, y), ?_⟩
    change NK1.map (ofSuspension A) x + NK1.map (const A) y = g
    rw [hx, sub_add_cancel]

end LoopCStar

end CStarAlgebra
