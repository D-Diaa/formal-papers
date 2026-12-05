/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemDual
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Topology.Algebra.Group.Compact
import TauCeti.Analysis.Fourier.Pontryagin.Torus
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Elementary LCA Phase Spaces and Symplectic Duality

This module develops the canonical phase space $G = M \times \widehat{M}$ of an elementary
locally compact abelian configuration group $M = \mathbb{R}^p \times \mathbb{Z}^q \times F_c$,
where $F_c = \prod_{i=0}^{k-1} \mathbb{Z}/c_i\mathbb{Z}$ with $c_i \neq 0$, together with its
canonical duality pairing, Heisenberg two-cocycle, symplectic bicharacter, Pontryagin self-duality
isomorphism, and canonical product Haar measure.

## Main declarations

- `ElementaryLCA.FiniteCyclicProd`, `ElementaryLCA.finiteCyclicProd_card`: finite product of
  cyclic groups $\prod_i \mathbb{Z}/c_i\mathbb{Z}$.
- `ElementaryLCA.finiteCyclicChar`, `ElementaryLCA.finiteCyclicDualEquiv`: canonical modular
  pairing and self-duality isomorphism $F_c \simeq+ \widehat{F_c}$.
- `ElementaryLCA.ConfigGroup`, `ElementaryLCA.DualConfigGroup`, `ElementaryLCA.PhaseSpace`:
  configuration, dual configuration, and phase space models built on `SchwartzBruhat.ElemLieModel`.
- `ElementaryLCA.configPairing`, `ElementaryLCA.configPontryaginDualEquiv`: bi-additive
  continuous pairing and topological isomorphism $\widehat{M} \simeqₜ* \widehat{M}_{\mathrm{mod}}$.
- `ElementaryLCA.phaseCocycle`, `ElementaryLCA.phaseGroupTwoCocycle`,
  `ElementaryLCA.symplecticBicharacter`: Heisenberg two-cocycle $\beta$ and nondegenerate
  symplectic bicharacter $\rho$.
- `ElementaryLCA.kappaChar`, `ElementaryLCA.kappaEquiv`: canonical self-duality isomorphism
  $z \mapsto \kappa_z$ between $G$ and $\widehat{G}$.
- `ElementaryLCA.configHaarMeasure`, `ElementaryLCA.dualConfigHaarMeasure`,
  `ElementaryLCA.phaseHaarMeasure`: canonical self-dual product Haar measures.
-/

public section

noncomputable section

open Complex MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Real

namespace ElementaryLCA

/-! ### Finite cyclic products and modular Pontryagin self-duality -/

section FiniteCyclic

/-- Finite discrete abelian group $\prod_{i=0}^{k-1} \mathbb{Z}/c_i\mathbb{Z}$. -/
structure FiniteCyclicProd {k : ℕ} (c : Fin k → ℕ) : Type where
  /-- Underlying coordinate tuple in `∀ i : Fin k, ZMod (c i)`. -/
  toFun : ∀ i : Fin k, ZMod (c i)

namespace FiniteCyclicProd

instance instCoeFun {k : ℕ} (c : Fin k → ℕ) :
    CoeFun (FiniteCyclicProd c) (fun _ ↦ ∀ i : Fin k, ZMod (c i)) where
  coe := FiniteCyclicProd.toFun

@[ext]
theorem ext {k : ℕ} {c : Fin k → ℕ} {a b : FiniteCyclicProd c}
    (h : ∀ i : Fin k, a i = b i) : a = b := by
  rcases a with ⟨fa⟩
  rcases b with ⟨fb⟩
  congr 1
  exact funext h

@[simp]
theorem coe_mk {k : ℕ} {c : Fin k → ℕ} (f : ∀ i : Fin k, ZMod (c i)) (i : Fin k) :
    (⟨f⟩ : FiniteCyclicProd c) i = f i := by rfl

instance instZero {k : ℕ} (c : Fin k → ℕ) : Zero (FiniteCyclicProd c) := ⟨⟨0⟩⟩

instance instAdd {k : ℕ} (c : Fin k → ℕ) : Add (FiniteCyclicProd c) :=
  ⟨fun a b ↦ ⟨a.toFun + b.toFun⟩⟩

instance instNeg {k : ℕ} (c : Fin k → ℕ) : Neg (FiniteCyclicProd c) :=
  ⟨fun a ↦ ⟨-a.toFun⟩⟩

instance instSub {k : ℕ} (c : Fin k → ℕ) : Sub (FiniteCyclicProd c) :=
  ⟨fun a b ↦ ⟨a.toFun - b.toFun⟩⟩

@[simp]
theorem zero_apply {k : ℕ} {c : Fin k → ℕ} (i : Fin k) :
    (0 : FiniteCyclicProd c) i = 0 := by rfl

@[simp]
theorem add_apply {k : ℕ} {c : Fin k → ℕ} (a b : FiniteCyclicProd c) (i : Fin k) :
    (a + b) i = a i + b i := by rfl

@[simp]
theorem neg_apply {k : ℕ} {c : Fin k → ℕ} (a : FiniteCyclicProd c) (i : Fin k) :
    (-a) i = -a i := by rfl

@[simp]
theorem sub_apply {k : ℕ} {c : Fin k → ℕ} (a b : FiniteCyclicProd c) (i : Fin k) :
    (a - b) i = a i - b i := by rfl

instance instAddCommGroup {k : ℕ} (c : Fin k → ℕ) : AddCommGroup (FiniteCyclicProd c) where
  add_assoc a b d := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instDecidableEq {k : ℕ} (c : Fin k → ℕ) : DecidableEq (FiniteCyclicProd c) :=
  fun a b ↦ decidable_of_iff (a.toFun = b.toFun)
    ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ congrArg FiniteCyclicProd.toFun h⟩

/-- Additive equivalence `FiniteCyclicProd c ≃+ ∀ i : Fin k, ZMod (c i)`. -/
def equivPi {k : ℕ} (c : Fin k → ℕ) : FiniteCyclicProd c ≃+ ∀ i : Fin k, ZMod (c i) where
  toFun := FiniteCyclicProd.toFun
  invFun := FiniteCyclicProd.mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem equivPi_apply {k : ℕ} (c : Fin k → ℕ) (a : FiniteCyclicProd c) (i : Fin k) :
    equivPi c a i = a i := by rfl

@[simp]
theorem equivPi_symm_apply {k : ℕ} (c : Fin k → ℕ) (f : ∀ i : Fin k, ZMod (c i)) :
    (equivPi c).symm f = ⟨f⟩ := by rfl

instance instFintype {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Fintype (FiniteCyclicProd c) :=
  Fintype.ofEquiv (∀ i : Fin k, ZMod (c i)) (equivPi c).toEquiv.symm

private theorem countable_zmod (n : ℕ) : Countable (ZMod n) := by
  cases n with
  | zero => change Countable ℤ; infer_instance
  | succ _ => infer_instance

instance instCountable {k : ℕ} (c : Fin k → ℕ) : Countable (FiniteCyclicProd c) := by
  have : ∀ i : Fin k, Countable (ZMod (c i)) := fun i ↦ countable_zmod (c i)
  exact (equivPi c).injective.countable

instance instTopologicalSpace {k : ℕ} (c : Fin k → ℕ) : TopologicalSpace (FiniteCyclicProd c) :=
  ⊥

instance instDiscreteTopology {k : ℕ} (c : Fin k → ℕ) : DiscreteTopology (FiniteCyclicProd c) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup {k : ℕ} (c : Fin k → ℕ) :
    IsTopologicalAddGroup (FiniteCyclicProd c) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance instMeasurableSpace {k : ℕ} (c : Fin k → ℕ) : MeasurableSpace (FiniteCyclicProd c) :=
  ⊤

instance instMeasurableSingletonClass {k : ℕ} (c : Fin k → ℕ) :
    MeasurableSingletonClass (FiniteCyclicProd c) :=
  ⟨fun _ ↦ trivial⟩

instance instBorelSpace {k : ℕ} (c : Fin k → ℕ) : BorelSpace (FiniteCyclicProd c) :=
  ⟨(borel_eq_top_of_discrete).symm⟩

end FiniteCyclicProd

/-- Cardinality of a finite cyclic product `FiniteCyclicProd c`. -/
theorem finiteCyclicProd_card {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Fintype.card (FiniteCyclicProd c) = ∏ i : Fin k, c i := by
  rw [Fintype.card_congr (FiniteCyclicProd.equivPi c).toEquiv, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ZMod.card (c i)

/-- Canonical bicharacter on `FiniteCyclicProd c`:
`(b, a) ↦ ∏ i, exp (2πi b_i a_i / c_i)`. -/
def finiteCyclicChar {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) : Circle :=
  ∏ i : Fin k, AddChar.zmod (c i) (b i) (a i)

/-- Definitional unfolding of `ElementaryLCA.finiteCyclicChar`. -/
theorem finiteCyclicChar_def {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    finiteCyclicChar c b a = ∏ i : Fin k, AddChar.zmod (c i) (b i) (a i) := by rfl

@[simp]
theorem finiteCyclicChar_zero_left {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (a : FiniteCyclicProd c) :
    finiteCyclicChar c 0 a = 1 := by
  simp [finiteCyclicChar]

@[simp]
theorem finiteCyclicChar_zero_right {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b : FiniteCyclicProd c) :
    finiteCyclicChar c b 0 = 1 := by
  simp [finiteCyclicChar]

theorem finiteCyclicChar_add_left {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b₁ b₂ a : FiniteCyclicProd c) :
    finiteCyclicChar c (b₁ + b₂) a =
      finiteCyclicChar c b₁ a * finiteCyclicChar c b₂ a := by
  simp [finiteCyclicChar, AddChar.zmod_add, Finset.prod_mul_distrib]

theorem finiteCyclicChar_add_right {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a₁ a₂ : FiniteCyclicProd c) :
    finiteCyclicChar c b (a₁ + a₂) =
      finiteCyclicChar c b a₁ * finiteCyclicChar c b a₂ := by
  simp [finiteCyclicChar, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

@[simp]
theorem finiteCyclicChar_neg_left {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    finiteCyclicChar c (-b) a = (finiteCyclicChar c b a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← finiteCyclicChar_add_left, neg_add_cancel, finiteCyclicChar_zero_left]

@[simp]
theorem finiteCyclicChar_neg_right {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    finiteCyclicChar c b (-a) = (finiteCyclicChar c b a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← finiteCyclicChar_add_right, neg_add_cancel, finiteCyclicChar_zero_right]

theorem finiteCyclicChar_apply_coord {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    finiteCyclicChar c b a =
      Circle.exp (2 * Real.pi * ∑ i : Fin k,
        ((b i).val : ℝ) * ((a i).val : ℝ) / (c i : ℝ)) := by
  rw [finiteCyclicChar_def]
  have hterm (i : Fin k) :
      AddChar.zmod (c i) (b i) (a i) =
        Circle.exp (2 * Real.pi * (((b i).val : ℝ) * ((a i).val : ℝ) / (c i : ℝ))) := by
    have h := AddChar.zmod_intCast (c i) ((b i).val : ℤ) ((a i).val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h
  simp_rw [hterm]
  rw [Finset.mul_sum]
  clear hterm
  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => simp [Circle.exp_zero]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Circle.exp_add, ih]

theorem finiteCyclicChar_comm {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    finiteCyclicChar c b a = finiteCyclicChar c a b := by
  simp only [finiteCyclicChar_apply_coord]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem finiteCyclicChar_nondegenerate {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    {b : FiniteCyclicProd c} (h : ∀ a, finiteCyclicChar c b a = 1) :
    b = 0 := by
  classical
  ext i
  have h1 : ∀ y : ZMod (c i), AddChar.zmod (c i) (b i) y = 1 := fun y ↦ by
    have hi := h ⟨Pi.single i y⟩
    rw [finiteCyclicChar_def, Finset.prod_eq_single i] at hi
    · simpa using hi
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have hinj : AddChar.zmod (c i) (b i) = AddChar.zmod (c i) 0 := by
    ext y
    simp [h1 y]
  exact AddChar.zmod_injective hinj

private def finiteCyclicCharHom {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b : FiniteCyclicProd c) : PontryaginDual (Multiplicative (FiniteCyclicProd c)) where
  toFun a := finiteCyclicChar c b a.toAdd
  map_one' := finiteCyclicChar_zero_right c b
  map_mul' a₁ a₂ := finiteCyclicChar_add_right c b a₁.toAdd a₂.toAdd
  continuous_toFun := continuous_of_discreteTopology

private theorem injective_finiteCyclicCharHom {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Function.Injective (fun b : FiniteCyclicProd c ↦
      Additive.ofMul (finiteCyclicCharHom c b)) := by
  intro b₁ b₂ h
  apply sub_eq_zero.mp
  apply finiteCyclicChar_nondegenerate c
  intro a
  have h' : finiteCyclicCharHom c b₁ (Multiplicative.ofAdd a) =
      finiteCyclicCharHom c b₂ (Multiplicative.ofAdd a) := by
    exact congrArg (fun x ↦ x.toMul (Multiplicative.ofAdd a)) h
  change finiteCyclicChar c b₁ a = finiteCyclicChar c b₂ a at h'
  rw [sub_eq_add_neg, finiteCyclicChar_add_left, finiteCyclicChar_neg_left, h',
    mul_inv_cancel]

private noncomputable def dualFiniteEquivAddChar (F : Type*) [AddCommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] :
    SchwartzBruhat.ElemDualFinite F ≃+ AddChar F ℂ :=
  let eCircle : SchwartzBruhat.ElemDualFinite F ≃+ AddChar F Circle :=
    { toFun := fun χ ↦
        { toFun := fun a ↦ χ.toMul (Multiplicative.ofAdd a)
          map_zero_eq_one' := _root_.map_one χ.toMul
          map_add_eq_mul' := fun a₁ a₂ ↦ _root_.map_mul χ.toMul (Multiplicative.ofAdd a₁) _ }
      invFun := fun ψ ↦ Additive.ofMul
        { toFun := fun a ↦ ψ a.toAdd
          map_one' := ψ.map_zero_eq_one
          map_mul' := fun a₁ a₂ ↦ ψ.map_add_eq_mul a₁.toAdd a₂.toAdd
          continuous_toFun := continuous_of_discreteTopology }
      left_inv := fun χ ↦ by
        apply Additive.toMul.injective
        ext a
        rfl
      right_inv := fun ψ ↦ by
        ext a; rfl
      map_add' := fun χ₁ χ₂ ↦ by
        ext a; rfl }
  eCircle.trans AddChar.circleEquivComplex

/-- Canonical Pontryagin self-duality isomorphism
`FiniteCyclicProd c ≃+ SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c)`. -/
def finiteCyclicDualEquiv {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    FiniteCyclicProd c ≃+ SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c) := by
  let φ : FiniteCyclicProd c →+ SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c) :=
    { toFun := fun b ↦ Additive.ofMul (finiteCyclicCharHom c b)
      map_zero' := by
        apply Additive.toMul.injective
        refine ContinuousMonoidHom.ext fun a ↦ ?_
        change finiteCyclicChar c 0 a.toAdd = 1
        simp
      map_add' := fun b₁ b₂ ↦ by
        apply Additive.toMul.injective
        refine ContinuousMonoidHom.ext fun a ↦ ?_
        change finiteCyclicChar c (b₁ + b₂) a.toAdd =
          finiteCyclicChar c b₁ a.toAdd * finiteCyclicChar c b₂ a.toAdd
        simp [finiteCyclicChar_add_left] }
  have hbij : Function.Bijective φ := by
    let e := dualFiniteEquivAddChar (FiniteCyclicProd c)
    let inst : Fintype (SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c)) :=
      Fintype.ofEquiv (AddChar (FiniteCyclicProd c) ℂ) e.toEquiv.symm
    refine (Fintype.bijective_iff_injective_and_card φ).2 ⟨injective_finiteCyclicCharHom c, ?_⟩
    rw [Fintype.card_congr e.toEquiv, AddChar.card_eq]
  exact AddEquiv.ofBijective φ hbij

/-- Definitional unfolding of `ElementaryLCA.finiteCyclicDualEquiv`. -/
theorem finiteCyclicDualEquiv_def {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b : FiniteCyclicProd c) :
    (finiteCyclicDualEquiv c b).toMul (Multiplicative.ofAdd (0 : FiniteCyclicProd c)) =
      finiteCyclicChar c b 0 := by
  change finiteCyclicCharHom c b (Multiplicative.ofAdd 0) = finiteCyclicChar c b 0
  rfl

@[simp]
theorem finiteCyclicDualEquiv_apply_toMul {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (b a : FiniteCyclicProd c) :
    (finiteCyclicDualEquiv c b).toMul (Multiplicative.ofAdd a) = finiteCyclicChar c b a := by
  rfl

end FiniteCyclic

/-! ### Configuration group, dual configuration model, and phase space -/

section ConfigAndPhaseSpace

/-- Configuration group $M = \mathbb{R}^p \times \mathbb{Z}^q \times F_c$ modeled directly inside
`SchwartzBruhat.ElemLieModel p 0 q (FiniteCyclicProd c)`. -/
abbrev ConfigGroup (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Type :=
  SchwartzBruhat.ElemLieModel p 0 q (FiniteCyclicProd c)

/-- Dual configuration model $\widehat{M}_{\mathrm{mod}} = \mathbb{R}^p \times \mathbb{T}^q
\times F_c$ modeled directly inside `SchwartzBruhat.ElemLieModel p q 0 (FiniteCyclicProd c)`. -/
abbrev DualConfigGroup (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Type :=
  SchwartzBruhat.ElemLieModel p q 0 (FiniteCyclicProd c)

/-- Full phase space $G = M \times \widehat{M}_{\mathrm{mod}}$. -/
abbrev PhaseSpace (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Type :=
  ConfigGroup p q c × DualConfigGroup p q c

/-- Constructor for `ConfigGroup p q c` hiding the trivial torus factor `UnitAddTorus (Fin 0)`. -/
def mkConfig {p q k : ℕ} {c : Fin k → ℕ} (x : EuclideanSpace ℝ (Fin p))
    (n : Fin q → ℤ) (a : FiniteCyclicProd c) : ConfigGroup p q c :=
  (x, 0, n, a)

/-- Definitional unfolding of `ElementaryLCA.mkConfig`. -/
theorem mkConfig_def {p q k : ℕ} {c : Fin k → ℕ} (x : EuclideanSpace ℝ (Fin p))
    (n : Fin q → ℤ) (a : FiniteCyclicProd c) :
    mkConfig x n a = (x, (0 : UnitAddTorus (Fin 0)), n, a) := by rfl

@[simp]
theorem mkConfig_fst {p q k : ℕ} {c : Fin k → ℕ} (x : EuclideanSpace ℝ (Fin p))
    (n : Fin q → ℤ) (a : FiniteCyclicProd c) :
    (mkConfig x n a).1 = x := by rfl

@[simp]
theorem mkConfig_snd_snd_fst {p q k : ℕ} {c : Fin k → ℕ} (x : EuclideanSpace ℝ (Fin p))
    (n : Fin q → ℤ) (a : FiniteCyclicProd c) :
    (mkConfig x n a).2.2.1 = n := by rfl

@[simp]
theorem mkConfig_snd_snd_snd {p q k : ℕ} {c : Fin k → ℕ} (x : EuclideanSpace ℝ (Fin p))
    (n : Fin q → ℤ) (a : FiniteCyclicProd c) :
    (mkConfig x n a).2.2.2 = a := by rfl

@[simp]
theorem mkConfig_zero {p q k : ℕ} {c : Fin k → ℕ} :
    mkConfig (0 : EuclideanSpace ℝ (Fin p)) (0 : Fin q → ℤ)
      (0 : FiniteCyclicProd c) = 0 := by rfl

@[simp]
theorem mkConfig_add {p q k : ℕ} {c : Fin k → ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin p)) (n₁ n₂ : Fin q → ℤ) (a₁ a₂ : FiniteCyclicProd c) :
    mkConfig x₁ n₁ a₁ + mkConfig x₂ n₂ a₂ = mkConfig (x₁ + x₂) (n₁ + n₂) (a₁ + a₂) := by
  ext <;> simp [mkConfig]

@[simp]
theorem mkConfig_neg {p q k : ℕ} {c : Fin k → ℕ}
    (x : EuclideanSpace ℝ (Fin p)) (n : Fin q → ℤ) (a : FiniteCyclicProd c) :
    -mkConfig x n a = mkConfig (-x) (-n) (-a) := by
  ext <;> simp [mkConfig]

@[ext]
theorem config_ext {p q k : ℕ} {c : Fin k → ℕ} {m₁ m₂ : ConfigGroup p q c}
    (hx : m₁.1 = m₂.1) (hn : m₁.2.2.1 = m₂.2.2.1) (ha : m₁.2.2.2 = m₂.2.2.2) :
    m₁ = m₂ := by
  rcases m₁ with ⟨x₁, t₁, n₁, a₁⟩
  rcases m₂ with ⟨x₂, t₂, n₂, a₂⟩
  have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
  subst hx; subst ht; subst hn; subst ha; rfl

/-- Constructor for `DualConfigGroup p q c` hiding the trivial discrete factor `Fin 0 → ℤ`. -/
def mkDualConfig {p q k : ℕ} {c : Fin k → ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) : DualConfigGroup p q c :=
  (ξ, θ, 0, b)

/-- Definitional unfolding of `ElementaryLCA.mkDualConfig`. -/
theorem mkDualConfig_def {p q k : ℕ} {c : Fin k → ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) :
    mkDualConfig ξ θ b = (ξ, θ, (0 : Fin 0 → ℤ), b) := by rfl

@[simp]
theorem mkDualConfig_fst {p q k : ℕ} {c : Fin k → ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) :
    (mkDualConfig ξ θ b).1 = ξ := by rfl

@[simp]
theorem mkDualConfig_snd_fst {p q k : ℕ} {c : Fin k → ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) :
    (mkDualConfig ξ θ b).2.1 = θ := by rfl

@[simp]
theorem mkDualConfig_snd_snd_snd {p q k : ℕ} {c : Fin k → ℕ} (ξ : EuclideanSpace ℝ (Fin p))
    (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) :
    (mkDualConfig ξ θ b).2.2.2 = b := by rfl

@[simp]
theorem mkDualConfig_zero {p q k : ℕ} {c : Fin k → ℕ} :
    mkDualConfig (0 : EuclideanSpace ℝ (Fin p)) (0 : UnitAddTorus (Fin q))
      (0 : FiniteCyclicProd c) = 0 := by rfl

@[simp]
theorem mkDualConfig_add {p q k : ℕ} {c : Fin k → ℕ}
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin p)) (θ₁ θ₂ : UnitAddTorus (Fin q))
    (b₁ b₂ : FiniteCyclicProd c) :
    mkDualConfig ξ₁ θ₁ b₁ + mkDualConfig ξ₂ θ₂ b₂ =
      mkDualConfig (ξ₁ + ξ₂) (θ₁ + θ₂) (b₁ + b₂) := by
  ext <;> simp [mkDualConfig]

@[simp]
theorem mkDualConfig_neg {p q k : ℕ} {c : Fin k → ℕ}
    (ξ : EuclideanSpace ℝ (Fin p)) (θ : UnitAddTorus (Fin q)) (b : FiniteCyclicProd c) :
    -mkDualConfig ξ θ b = mkDualConfig (-ξ) (-θ) (-b) := by
  ext <;> simp [mkDualConfig]

@[ext]
theorem dualConfig_ext {p q k : ℕ} {c : Fin k → ℕ} {s₁ s₂ : DualConfigGroup p q c}
    (hξ : s₁.1 = s₂.1) (hθ : s₁.2.1 = s₂.2.1) (hb : s₁.2.2.2 = s₂.2.2.2) :
    s₁ = s₂ := by
  rcases s₁ with ⟨ξ₁, θ₁, z₁, b₁⟩
  rcases s₂ with ⟨ξ₂, θ₂, z₂, b₂⟩
  have hz : z₁ = z₂ := Subsingleton.elim z₁ z₂
  subst hξ; subst hθ; subst hz; subst hb; rfl

/-- Topological additive isomorphism identifying `DualConfigGroup p q c` with
`SchwartzBruhat.ElemLieModel p q 0 (SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c))`. -/
def configDualLift {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    DualConfigGroup p q c ≃ₜ+
      SchwartzBruhat.ElemLieModel p q 0 (SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c)) where
  toFun s := (s.1, s.2.1, s.2.2.1, finiteCyclicDualEquiv c s.2.2.2)
  invFun w := (w.1, w.2.1, w.2.2.1, (finiteCyclicDualEquiv c).symm w.2.2.2)
  left_inv s := by simp
  right_inv w := by simp
  map_add' s₁ s₂ := by simp
  continuous_toFun :=
    continuous_fst.prodMk <|
      (continuous_fst.comp continuous_snd).prodMk <|
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_of_discreteTopology.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun :=
    continuous_fst.prodMk <|
      (continuous_fst.comp continuous_snd).prodMk <|
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_of_discreteTopology.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))

@[simp]
theorem configDualLift_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) :
    configDualLift s = (s.1, s.2.1, s.2.2.1, finiteCyclicDualEquiv c s.2.2.2) := by rfl

@[simp]
theorem configDualLift_symm_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (w : SchwartzBruhat.ElemLieModel p q 0 (SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c))) :
    configDualLift.symm w =
      (w.1, w.2.1, w.2.2.1, (finiteCyclicDualEquiv c).symm w.2.2.2) := by rfl

/-- Topological multiplicative isomorphism
`PontryaginDual (Multiplicative (ConfigGroup p q c)) ≃ₜ* Multiplicative (DualConfigGroup p q c)`. -/
def configPontryaginDualEquiv (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    PontryaginDual (Multiplicative (ConfigGroup p q c)) ≃ₜ*
      Multiplicative (DualConfigGroup p q c) :=
  (SchwartzBruhat.elemPontryaginDualEquiv (n := p) (m := 0) (r := q)
      (F := FiniteCyclicProd c)).trans
    { toFun := fun w ↦ Multiplicative.ofAdd (configDualLift.symm w.toAdd)
      invFun := fun s ↦ Multiplicative.ofAdd (configDualLift s.toAdd)
      left_inv := fun w ↦ by apply Multiplicative.toAdd.injective; simp
      right_inv := fun s ↦ by apply Multiplicative.toAdd.injective; simp
      map_mul' := fun w₁ w₂ ↦ by apply Multiplicative.toAdd.injective; simp
      continuous_toFun :=
        continuous_ofAdd.comp (configDualLift.symm.continuous.comp continuous_toAdd)
      continuous_invFun :=
        continuous_ofAdd.comp (configDualLift.continuous.comp continuous_toAdd) }

/-- Explicit duality pairing $\langle m, s \rangle \in \mathbb{T}$ between `ConfigGroup p q c`
and `DualConfigGroup p q c`. -/
def configPairing {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) : Circle :=
  Circle.exp (2 * Real.pi * ⟪m.1, s.1⟫_ℝ) *
    (∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ m.2.2.1 j) *
    finiteCyclicChar c s.2.2.2 m.2.2.2

/-- Definitional unfolding of `ElementaryLCA.configPairing`. -/
theorem configPairing_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing m s =
      Circle.exp (2 * Real.pi * ⟪m.1, s.1⟫_ℝ) *
        (∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ m.2.2.1 j) *
        finiteCyclicChar c s.2.2.2 m.2.2.2 := by rfl

theorem configPairing_eq_elemDualChar {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing m s =
      SchwartzBruhat.elemDualChar (configDualLift s) (Multiplicative.ofAdd m) := by
  change Circle.exp (2 * Real.pi * ⟪m.1, s.1⟫_ℝ) *
      (∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ m.2.2.1 j) *
      finiteCyclicChar c s.2.2.2 m.2.2.2 =
    Circle.exp (2 * Real.pi * ⟪m.1, s.1⟫_ℝ) *
      (∏ j : Fin 0, AddCircle.toCircle (m.2.1 j) ^ (0 : Fin 0 → ℤ) j) *
      (∏ l : Fin q, AddCircle.toCircle (s.2.1 l) ^ m.2.2.1 l) *
      (finiteCyclicDualEquiv c s.2.2.2).toMul (Multiplicative.ofAdd m.2.2.2)
  simp [finiteCyclicDualEquiv_apply_toMul]

@[simp]
theorem configPairing_zero_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (s : DualConfigGroup p q c) :
    configPairing (0 : ConfigGroup p q c) s = 1 := by
  simp [configPairing]

@[simp]
theorem configPairing_zero_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) :
    configPairing m (0 : DualConfigGroup p q c) = 1 := by
  simp [configPairing]

theorem configPairing_add_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m₁ m₂ : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing (m₁ + m₂) s = configPairing m₁ s * configPairing m₂ s := by
  rw [configPairing_eq_elemDualChar, configPairing_eq_elemDualChar,
    configPairing_eq_elemDualChar, ofAdd_add, map_mul]

theorem configPairing_add_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s₁ s₂ : DualConfigGroup p q c) :
    configPairing m (s₁ + s₂) = configPairing m s₁ * configPairing m s₂ := by
  simp only [configPairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right, mul_add,
    Circle.exp_add, AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib,
    finiteCyclicChar_add_left]
  ac_rfl

@[simp]
theorem configPairing_neg_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing (-m) s = (configPairing m s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← configPairing_add_left, neg_add_cancel, configPairing_zero_left]

@[simp]
theorem configPairing_neg_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing m (-s) = (configPairing m s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← configPairing_add_right, neg_add_cancel, configPairing_zero_right]

@[fun_prop]
theorem continuous_configPairing {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ configPairing x.1 x.2) := by
  have hcontC : Continuous (AddCircle.toCircle (T := (1 : ℝ))) := by
    have heq : (AddCircle.toCircle (T := (1 : ℝ))) = AddCircle.homeomorphCircle one_ne_zero :=
      funext fun u ↦ (AddCircle.homeomorphCircle_apply one_ne_zero u).symm
    rw [heq]
    exact (AddCircle.homeomorphCircle one_ne_zero).continuous
  have h1 : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦
      Circle.exp (2 * Real.pi * ⟪x.1.1, x.2.1⟫_ℝ)) := by
    have hf1 : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.1.1) :=
      continuous_fst.comp continuous_fst
    have hf2 : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.2.1) :=
      continuous_fst.comp continuous_snd
    exact Circle.exp.continuous.comp (continuous_const.mul (hf1.inner hf2))
  have h2 : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦
      ∏ j : Fin q, AddCircle.toCircle (x.2.2.1 j) ^ x.1.2.2.1 j) := by
    have hz : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.1.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hθ : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    refine continuous_finsetProd _ fun j _ ↦ ?_
    have hterm : Continuous (fun zt : (Fin q → ℤ) × UnitAddTorus (Fin q) ↦
        AddCircle.toCircle (zt.2 j) ^ zt.1 j) :=
      continuous_prod_of_discrete_left.2 fun _ ↦ (hcontC.comp (continuous_apply j)).zpow _
    exact hterm.comp (hz.prodMk hθ)
  have h3 : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦
      finiteCyclicChar c x.2.2.2.2 x.1.2.2.2) := by
    have ha : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.1.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hb : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦ x.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hfin_cont : Continuous (fun uv : FiniteCyclicProd c × FiniteCyclicProd c ↦
        finiteCyclicChar c uv.1 uv.2) := continuous_of_discreteTopology
    simpa only [Function.comp_def] using hfin_cont.comp (hb.prodMk ha)
  simp_rw [configPairing_def]
  exact (h1.mul h2).mul h3

theorem configPairing_nondegenerate_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {s : DualConfigGroup p q c} (h : ∀ m : ConfigGroup p q c, configPairing m s = 1) :
    s = 0 := by
  have hchar : SchwartzBruhat.elemDualChar (configDualLift s) = 1 := by
    refine ContinuousMonoidHom.ext fun g ↦ ?_
    have hg := h g.toAdd
    rw [configPairing_eq_elemDualChar, ofAdd_toAdd] at hg
    exact hg
  have hinv : configPontryaginDualEquiv p q c 1 =
      (configPontryaginDualEquiv p q c)
        (SchwartzBruhat.elemDualChar (configDualLift s)) := by
    rw [hchar]
  have hleft : configPontryaginDualEquiv p q c
      (SchwartzBruhat.elemDualChar (configDualLift s)) = Multiplicative.ofAdd s := by
    change Multiplicative.ofAdd (configDualLift.symm
      ((SchwartzBruhat.elemPontryaginDualEquiv
        (SchwartzBruhat.elemDualChar (configDualLift s))).toAdd)) = Multiplicative.ofAdd s
    have hw : SchwartzBruhat.elemDualChar (configDualLift s) =
        (SchwartzBruhat.elemPontryaginDualEquiv.symm
          (Multiplicative.ofAdd (configDualLift s))) := by
      rfl
    rw [hw, ContinuousMulEquiv.apply_symm_apply]
    simp
  rw [map_one] at hinv
  rw [← hinv, ← ofAdd_zero] at hleft
  exact Multiplicative.ofAdd.injective hleft.symm

theorem configPairing_nondegenerate_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {m : ConfigGroup p q c} (h : ∀ s : DualConfigGroup p q c, configPairing m s = 1) :
    m = 0 := by
  apply config_ext
  · have hx : ∀ ξ : EuclideanSpace ℝ (Fin p),
        Circle.exp (2 * Real.pi * ⟪m.1, ξ⟫_ℝ) = 1 := fun ξ ↦ by
      simpa [configPairing] using h (mkDualConfig ξ 0 0)
    have h0 : ⟪m.1, m.1⟫_ℝ = 0 := by
      have hhalf := hx ((1 / (4 * (1 + ‖m.1‖ ^ 2))) • m.1)
      have hc : (Circle.exp (2 * Real.pi * ⟪m.1,
          (1 / (4 * (1 + ‖m.1‖ ^ 2))) • m.1⟫_ℝ) : ℂ) = 1 :=
        congrArg Subtype.val hhalf
      rw [Circle.coe_exp, Complex.exp_eq_one_iff] at hc
      obtain ⟨n, hn⟩ := hc
      have him := congrArg Complex.im hn
      have him' : 2 * Real.pi * ⟪m.1, (1 / (4 * (1 + ‖m.1‖ ^ 2))) • m.1⟫_ℝ =
          (n : ℝ) * (2 * Real.pi) := by
        simpa [Complex.ofReal_mul, mul_assoc] using him
      have him'' : (2 * Real.pi) * (⟪m.1, m.1⟫_ℝ / (4 * (1 + ‖m.1‖ ^ 2))) =
          (2 * Real.pi) * (n : ℝ) := by
        calc (2 * Real.pi) * (⟪m.1, m.1⟫_ℝ / (4 * (1 + ‖m.1‖ ^ 2)))
            = 2 * Real.pi * ((1 / (4 * (1 + ‖m.1‖ ^ 2))) * ⟪m.1, m.1⟫_ℝ) := by ring
          _ = 2 * Real.pi * ⟪m.1, (1 / (4 * (1 + ‖m.1‖ ^ 2))) • m.1⟫_ℝ := by
              rw [real_inner_smul_right]
          _ = (n : ℝ) * (2 * Real.pi) := him'
          _ = (2 * Real.pi) * (n : ℝ) := by ring
      have hreal : ⟪m.1, m.1⟫_ℝ / (4 * (1 + ‖m.1‖ ^ 2)) = (n : ℝ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) him''
      have hnorm : ⟪m.1, m.1⟫_ℝ = ‖m.1‖ ^ 2 := real_inner_self_eq_norm_sq m.1
      have hbound0 : (0 : ℝ) ≤ (n : ℝ) := by
        rw [← hreal, hnorm]
        positivity
      have hbound1 : (n : ℝ) < 1 := by
        rw [← hreal, hnorm, div_lt_one (by positivity)]
        nlinarith [sq_nonneg ‖m.1‖]
      have hn0 : n = 0 := by
        have hn0' : (0 : ℤ) ≤ n := by exact_mod_cast hbound0
        have hn1' : n < 1 := by exact_mod_cast hbound1
        omega
      rw [hn0, Int.cast_zero, div_eq_zero_iff] at hreal
      exact hreal.resolve_right (by positivity)
    exact inner_self_eq_zero.mp h0
  · funext j
    have hj : ∀ t : UnitAddCircle, AddCircle.toCircle t ^ m.2.2.1 j = 1 := fun t ↦ by
      have h' := h (mkDualConfig 0 (Pi.single j t) 0)
      simp only [configPairing, mkDualConfig_fst, inner_zero_right, mul_zero, Circle.exp_zero,
        mkDualConfig_snd_fst, mkDualConfig_snd_snd_snd, finiteCyclicChar_zero_left, mul_one,
        one_mul] at h'
      rw [Finset.prod_eq_single j] at h'
      · simpa using h'
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hj'
        exact (hj' (Finset.mem_univ j)).elim
    by_contra hne
    have hpi : (m.2.2.1 j : ℝ) ≠ 0 := by exact_mod_cast hne
    let t : UnitAddCircle := ((1 / (2 * (m.2.2.1 j : ℝ))) : ℝ)
    have h1 := hj t
    have hz : m.2.2.1 j • t =
        (((m.2.2.1 j : ℝ) * (1 / (2 * (m.2.2.1 j : ℝ))) : ℝ) : UnitAddCircle) := by
      dsimp [t]
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hmul : (m.2.2.1 j : ℝ) * (1 / (2 * (m.2.2.1 j : ℝ))) = 1 / 2 := by
      field_simp [hpi]
    rw [← AddCircle.toCircle_zsmul, hz, hmul, AddCircle.toCircle_apply_mk, div_one] at h1
    have hC : ((Circle.exp (2 * Real.pi * (1 / 2)) : Circle) : ℂ) = 1 :=
      congrArg Subtype.val h1
    rw [Circle.coe_exp] at hC
    have hpi1 : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
    rw [show (↑(2 * Real.pi * (1 / 2)) : ℂ) * I = Real.pi * I by
      exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ) * I) hpi1] at hC
    rw [Complex.exp_pi_mul_I] at hC
    norm_num at hC
  · apply finiteCyclicChar_nondegenerate c
    intro b
    have h' := h (mkDualConfig 0 0 b)
    simpa [configPairing, finiteCyclicChar_comm] using h'

end ConfigAndPhaseSpace

/-! ### Heisenberg two-cocycle, symplectic bicharacter, and phase-space self-duality -/

section SymplecticPhaseSpace

/-- Heisenberg two-cocycle $\beta((m, s), (l, t)) = \langle m, t \rangle$ on `PhaseSpace p q c`. -/
def phaseCocycle {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) : Circle :=
  configPairing u.1 v.2

/-- Definitional unfolding of `ElementaryLCA.phaseCocycle`. -/
theorem phaseCocycle_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    phaseCocycle u v = configPairing u.1 v.2 := by rfl

@[simp]
theorem phaseCocycle_zero_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (v : PhaseSpace p q c) :
    phaseCocycle (0 : PhaseSpace p q c) v = 1 :=
  configPairing_zero_left v.2

@[simp]
theorem phaseCocycle_zero_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u : PhaseSpace p q c) :
    phaseCocycle u (0 : PhaseSpace p q c) = 1 :=
  configPairing_zero_right u.1

theorem phaseCocycle_add_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u₁ u₂ v : PhaseSpace p q c) :
    phaseCocycle (u₁ + u₂) v = phaseCocycle u₁ v * phaseCocycle u₂ v :=
  configPairing_add_left u₁.1 u₂.1 v.2

theorem phaseCocycle_add_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v₁ v₂ : PhaseSpace p q c) :
    phaseCocycle u (v₁ + v₂) = phaseCocycle u v₁ * phaseCocycle u v₂ :=
  configPairing_add_right u.1 v₁.2 v₂.2

@[simp]
theorem phaseCocycle_neg_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    phaseCocycle (-u) v = (phaseCocycle u v)⁻¹ :=
  configPairing_neg_left u.1 v.2

@[simp]
theorem phaseCocycle_neg_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    phaseCocycle u (-v) = (phaseCocycle u v)⁻¹ :=
  configPairing_neg_right u.1 v.2

@[fun_prop]
theorem continuous_phaseCocycle {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦ phaseCocycle uv.1 uv.2) := by
  have hu : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦ uv.1.1) :=
    continuous_fst.comp continuous_fst
  have hv : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦ uv.2.2) :=
    continuous_snd.comp continuous_snd
  have hpair : Continuous (fun x : ConfigGroup p q c × DualConfigGroup p q c ↦
      configPairing x.1 x.2) := continuous_configPairing
  simp_rw [phaseCocycle_def]
  simpa only [Function.comp_def] using hpair.comp (hu.prodMk hv)

/-- Bundled `groupCohomology.cocycles₂` on `Multiplicative (PhaseSpace p q c)` induced by
`phaseCocycle`. -/
def phaseGroupTwoCocycle (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    groupCohomology.cocycles₂
      (Rep.trivial ℤ (Multiplicative (PhaseSpace p q c)) (Additive Circle)) :=
  let A := Rep.trivial ℤ (Multiplicative (PhaseSpace p q c)) (Additive Circle)
  let f : Multiplicative (PhaseSpace p q c) × Multiplicative (PhaseSpace p q c) → A :=
    fun uv ↦ Additive.ofMul (phaseCocycle uv.1.toAdd uv.2.toAdd)
  ⟨f, (groupCohomology.mem_cocycles₂_iff f).mpr fun g h j ↦ by
    change Additive.ofMul (phaseCocycle (g * h).toAdd j.toAdd) +
        Additive.ofMul (phaseCocycle g.toAdd h.toAdd) =
      Representation.trivial ℤ (Multiplicative (PhaseSpace p q c)) (Additive Circle) g
          (Additive.ofMul (phaseCocycle h.toAdd j.toAdd)) +
        Additive.ofMul (phaseCocycle g.toAdd (h * j).toAdd)
    simp only [Representation.trivial_apply, toAdd_mul, phaseCocycle_add_left,
      phaseCocycle_add_right, ← ofMul_mul]
    exact congrArg Additive.ofMul (by ac_rfl)⟩

@[simp]
theorem phaseGroupTwoCocycle_apply {p q k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (u v : Multiplicative (PhaseSpace p q c)) :
    phaseGroupTwoCocycle p q c (u, v) = Additive.ofMul (phaseCocycle u.toAdd v.toAdd) := by
  rfl

/-- Symplectic bicharacter $\rho(u, v) = \beta(u, v)\,\beta(v, u)^{-1}$ on `PhaseSpace p q c`. -/
def symplecticBicharacter {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) : Circle :=
  phaseCocycle u v * (phaseCocycle v u)⁻¹

/-- Definitional unfolding of `ElementaryLCA.symplecticBicharacter`. -/
theorem symplecticBicharacter_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    symplecticBicharacter u v = phaseCocycle u v * (phaseCocycle v u)⁻¹ := by rfl

@[simp]
theorem symplecticBicharacter_zero_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (v : PhaseSpace p q c) :
    symplecticBicharacter (0 : PhaseSpace p q c) v = 1 := by
  simp [symplecticBicharacter]

@[simp]
theorem symplecticBicharacter_zero_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u : PhaseSpace p q c) :
    symplecticBicharacter u (0 : PhaseSpace p q c) = 1 := by
  simp [symplecticBicharacter]

theorem symplecticBicharacter_add_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u₁ u₂ v : PhaseSpace p q c) :
    symplecticBicharacter (u₁ + u₂) v =
      symplecticBicharacter u₁ v * symplecticBicharacter u₂ v := by
  simp only [symplecticBicharacter, phaseCocycle_add_left, phaseCocycle_add_right, mul_inv]
  ac_rfl

theorem symplecticBicharacter_add_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v₁ v₂ : PhaseSpace p q c) :
    symplecticBicharacter u (v₁ + v₂) =
      symplecticBicharacter u v₁ * symplecticBicharacter u v₂ := by
  simp only [symplecticBicharacter, phaseCocycle_add_left, phaseCocycle_add_right, mul_inv]
  ac_rfl

@[simp]
theorem symplecticBicharacter_neg_left {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    symplecticBicharacter (-u) v = (symplecticBicharacter u v)⁻¹ := by
  simp [symplecticBicharacter, mul_comm]

@[simp]
theorem symplecticBicharacter_neg_right {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    symplecticBicharacter u (-v) = (symplecticBicharacter u v)⁻¹ := by
  simp [symplecticBicharacter, mul_comm]

@[simp]
theorem symplecticBicharacter_self {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u : PhaseSpace p q c) :
    symplecticBicharacter u u = 1 := by
  simp [symplecticBicharacter]

theorem symplecticBicharacter_swap {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (u v : PhaseSpace p q c) :
    symplecticBicharacter v u = (symplecticBicharacter u v)⁻¹ := by
  rw [symplecticBicharacter_def, symplecticBicharacter_def, mul_inv, inv_inv, mul_comm]

@[fun_prop]
theorem continuous_symplecticBicharacter {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦
      symplecticBicharacter uv.1 uv.2) := by
  have hcoc : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦
      phaseCocycle uv.1 uv.2) := continuous_phaseCocycle
  have hcoc_swap : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦
      phaseCocycle uv.2 uv.1) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hcoc.comp (continuous_swap : Continuous (@Prod.swap (PhaseSpace p q c) (PhaseSpace p q c)))
  simp_rw [symplecticBicharacter_def]
  exact hcoc.mul hcoc_swap.inv

theorem symplecticBicharacter_nondegenerate {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    {u : PhaseSpace p q c} (h : ∀ v : PhaseSpace p q c, symplecticBicharacter u v = 1) :
    u = 0 := by
  rcases u with ⟨m, s⟩
  have hm : m = 0 := configPairing_nondegenerate_left fun t ↦ by
    simpa [symplecticBicharacter, phaseCocycle] using h (0, t)
  have hs : s = 0 := configPairing_nondegenerate_right fun l ↦ by
    have hl := h (l, 0)
    simpa [symplecticBicharacter, phaseCocycle] using hl
  ext <;> simp [hm, hs]

private theorem continuous_kappaChar_toFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : PhaseSpace p q c) :
    Continuous (fun w : Multiplicative (PhaseSpace p q c) ↦
      symplecticBicharacter z w.toAdd) := by
  have hpair : Continuous (fun w : Multiplicative (PhaseSpace p q c) ↦ (z, w.toAdd)) :=
    continuous_const.prodMk continuous_toAdd
  have hsym : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦
      symplecticBicharacter uv.1 uv.2) := continuous_symplecticBicharacter
  simpa only [Function.comp_def] using hsym.comp hpair

/-- Character $\kappa_z \in \widehat{G}$ defined by $\kappa_z(w) = \rho(z, w) =
\overline{\rho(w, z)}$. -/
def kappaChar {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] (z : PhaseSpace p q c) :
    PontryaginDual (Multiplicative (PhaseSpace p q c)) where
  toFun w := symplecticBicharacter z w.toAdd
  map_one' := symplecticBicharacter_zero_right z
  map_mul' w₁ w₂ := symplecticBicharacter_add_right z w₁.toAdd w₂.toAdd
  continuous_toFun := continuous_kappaChar_toFun z

/-- Definitional unfolding of `ElementaryLCA.kappaChar`. -/
theorem kappaChar_def {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] (z : PhaseSpace p q c) :
    (kappaChar z : Multiplicative (PhaseSpace p q c) → Circle) =
      fun w ↦ symplecticBicharacter z w.toAdd := by rfl

@[simp]
theorem kappaChar_apply {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z w : PhaseSpace p q c) :
    kappaChar z (Multiplicative.ofAdd w) = symplecticBicharacter z w := by rfl

private def dualFiniteLift {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    ConfigGroup p q c ≃ₜ+
      SchwartzBruhat.ElemLieModel p 0 q (SchwartzBruhat.ElemDualFinite (FiniteCyclicProd c)) where
  toFun m := (m.1, m.2.1, m.2.2.1, finiteCyclicDualEquiv c m.2.2.2)
  invFun w := (w.1, w.2.1, w.2.2.1, (finiteCyclicDualEquiv c).symm w.2.2.2)
  left_inv m := by simp
  right_inv w := by simp
  map_add' m₁ m₂ := by simp
  continuous_toFun :=
    continuous_fst.prodMk <|
      (continuous_fst.comp continuous_snd).prodMk <|
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_of_discreteTopology.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun :=
    continuous_fst.prodMk <|
      (continuous_fst.comp continuous_snd).prodMk <|
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_of_discreteTopology.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma configPairing_symm_eq_elemDualChar {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)] (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    configPairing m s =
      SchwartzBruhat.elemDualChar (dualFiniteLift m) (Multiplicative.ofAdd s) := by
  change Circle.exp (2 * Real.pi * ⟪m.1, s.1⟫_ℝ) *
      (∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ m.2.2.1 j) *
      finiteCyclicChar c s.2.2.2 m.2.2.2 =
    Circle.exp (2 * Real.pi * ⟪s.1, m.1⟫_ℝ) *
      (∏ j : Fin q, AddCircle.toCircle (s.2.1 j) ^ m.2.2.1 j) *
      (∏ l : Fin 0, AddCircle.toCircle (dualFiniteLift m |>.2.1 l) ^ s.2.2.1 l) *
      (finiteCyclicDualEquiv c m.2.2.2).toMul (Multiplicative.ofAdd s.2.2.2)
  rw [real_inner_comm, finiteCyclicChar_comm]
  simp [dualFiniteLift, finiteCyclicDualEquiv_apply_toMul]

/-- Topological multiplicative isomorphism
`PontryaginDual (Multiplicative (DualConfigGroup p q c)) ≃ₜ* Multiplicative (ConfigGroup p q c)`. -/
def dualConfigPontryaginDualEquiv (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    PontryaginDual (Multiplicative (DualConfigGroup p q c)) ≃ₜ*
      Multiplicative (ConfigGroup p q c) :=
  (SchwartzBruhat.elemPontryaginDualEquiv (n := p) (m := q) (r := 0)
      (F := FiniteCyclicProd c)).trans
    { toFun := fun w ↦ Multiplicative.ofAdd (dualFiniteLift.symm w.toAdd)
      invFun := fun m ↦ Multiplicative.ofAdd (dualFiniteLift m.toAdd)
      left_inv := fun w ↦ by apply Multiplicative.toAdd.injective; simp
      right_inv := fun m ↦ by apply Multiplicative.toAdd.injective; simp
      map_mul' := fun w₁ w₂ ↦ by apply Multiplicative.toAdd.injective; simp
      continuous_toFun :=
        continuous_ofAdd.comp (dualFiniteLift.symm.continuous.comp continuous_toAdd)
      continuous_invFun :=
        continuous_ofAdd.comp (dualFiniteLift.continuous.comp continuous_toAdd) }

@[simp]
theorem configPontryaginDualEquiv_symm_apply_apply {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)] (s : DualConfigGroup p q c) (m : ConfigGroup p q c) :
    ((configPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd s)) (Multiplicative.ofAdd m) =
      configPairing m s := by
  rw [configPairing_eq_elemDualChar]
  rfl

@[simp]
theorem dualConfigPontryaginDualEquiv_symm_apply_apply {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)] (m : ConfigGroup p q c) (s : DualConfigGroup p q c) :
    ((dualConfigPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd m))
        (Multiplicative.ofAdd s) =
      configPairing m s := by
  rw [configPairing_symm_eq_elemDualChar]
  rfl

@[simp]
theorem configPairing_configPontryaginDualEquiv {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)]
    (χ : PontryaginDual (Multiplicative (ConfigGroup p q c)))
    (m : ConfigGroup p q c) :
    configPairing m (configPontryaginDualEquiv p q c χ).toAdd =
      χ (Multiplicative.ofAdd m) := by
  have h1 := configPontryaginDualEquiv_symm_apply_apply
    (configPontryaginDualEquiv p q c χ).toAdd m
  rw [ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply] at h1
  exact h1.symm

@[simp]
theorem configPairing_dualConfigPontryaginDualEquiv {p q k : ℕ} {c : Fin k → ℕ}
    [∀ i, NeZero (c i)]
    (χ : PontryaginDual (Multiplicative (DualConfigGroup p q c)))
    (s : DualConfigGroup p q c) :
    configPairing (dualConfigPontryaginDualEquiv p q c χ).toAdd s =
      χ (Multiplicative.ofAdd s) := by
  have h1 := dualConfigPontryaginDualEquiv_symm_apply_apply
    (dualConfigPontryaginDualEquiv p q c χ).toAdd s
  rw [ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply] at h1
  exact h1.symm

private def inlPhaseHom (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Multiplicative (ConfigGroup p q c) →ₜ* Multiplicative (PhaseSpace p q c) where
  toFun m := Multiplicative.ofAdd (m.toAdd, 0)
  map_one' := by rfl
  map_mul' m₁ m₂ := by apply Multiplicative.toAdd.injective; ext <;> simp
  continuous_toFun := continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const)

private def inrPhaseHom (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Multiplicative (DualConfigGroup p q c) →ₜ* Multiplicative (PhaseSpace p q c) where
  toFun s := Multiplicative.ofAdd (0, s.toAdd)
  map_one' := by rfl
  map_mul' s₁ s₂ := by apply Multiplicative.toAdd.injective; ext <;> simp
  continuous_toFun := continuous_ofAdd.comp (continuous_const.prodMk continuous_toAdd)

private def kappaInvFun (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (χ : PontryaginDual (Multiplicative (PhaseSpace p q c))) :
    Multiplicative (PhaseSpace p q c) :=
  let m : ConfigGroup p q c :=
    (dualConfigPontryaginDualEquiv p q c (χ.comp (inrPhaseHom p q c))).toAdd
  let s : DualConfigGroup p q c :=
    (configPontryaginDualEquiv p q c (χ.comp (inlPhaseHom p q c))).toAdd
  Multiplicative.ofAdd (m, -s)

private theorem kappaEquiv_left_inv {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (z : Multiplicative (PhaseSpace p q c)) :
    kappaInvFun p q c (kappaChar z.toAdd) = z := by
  apply Multiplicative.toAdd.injective
  rcases z.toAdd with ⟨m, s⟩
  change ((dualConfigPontryaginDualEquiv p q c
      ((kappaChar (m, s)).comp (inrPhaseHom p q c))).toAdd,
    -(configPontryaginDualEquiv p q c
      ((kappaChar (m, s)).comp (inlPhaseHom p q c))).toAdd) = (m, s)
  have hR : (kappaChar (m, s)).comp (inrPhaseHom p q c) =
      (dualConfigPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd m) := by
    refine PontryaginDual.ext fun t ↦ ?_
    change kappaChar (m, s) (inrPhaseHom p q c t) =
      ((dualConfigPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd m)) t
    rw [← ofAdd_toAdd t, dualConfigPontryaginDualEquiv_symm_apply_apply]
    change symplecticBicharacter (m, s) (0, t.toAdd) = configPairing m t.toAdd
    simp [symplecticBicharacter, phaseCocycle]
  have hL : (kappaChar (m, s)).comp (inlPhaseHom p q c) =
      (configPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd (-s)) := by
    refine PontryaginDual.ext fun l ↦ ?_
    change kappaChar (m, s) (inlPhaseHom p q c l) =
      ((configPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd (-s))) l
    rw [← ofAdd_toAdd l, configPontryaginDualEquiv_symm_apply_apply]
    change symplecticBicharacter (m, s) (l.toAdd, 0) = configPairing l.toAdd (-s)
    simp [symplecticBicharacter, phaseCocycle]
  rw [hR, hL, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  simp

private theorem kappaEquiv_right_inv {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)]
    (χ : PontryaginDual (Multiplicative (PhaseSpace p q c))) :
    kappaChar (kappaInvFun p q c χ).toAdd = χ := by
  refine ContinuousMonoidHom.ext fun z ↦ ?_
  rw [← ofAdd_toAdd z]
  let l : ConfigGroup p q c := z.toAdd.1
  let t : DualConfigGroup p q c := z.toAdd.2
  let ψR : PontryaginDual (Multiplicative (DualConfigGroup p q c)) :=
    χ.comp (inrPhaseHom p q c)
  let ψL : PontryaginDual (Multiplicative (ConfigGroup p q c)) :=
    χ.comp (inlPhaseHom p q c)
  let m : ConfigGroup p q c := (dualConfigPontryaginDualEquiv p q c ψR).toAdd
  let s : DualConfigGroup p q c := (configPontryaginDualEquiv p q c ψL).toAdd
  have hm : configPairing m t = χ (Multiplicative.ofAdd (0, t)) := by
    have h1 := dualConfigPontryaginDualEquiv_symm_apply_apply m t
    have hm' : (dualConfigPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd m) = ψR := by
      dsimp only [m]
      rw [ofAdd_toAdd]
      exact (dualConfigPontryaginDualEquiv p q c).symm_apply_apply ψR
    rw [hm'] at h1
    exact h1.symm
  have hs : configPairing l s = χ (Multiplicative.ofAdd (l, 0)) := by
    have h1 := configPontryaginDualEquiv_symm_apply_apply s l
    have hs' : (configPontryaginDualEquiv p q c).symm (Multiplicative.ofAdd s) = ψL := by
      dsimp only [s]
      rw [ofAdd_toAdd]
      exact (configPontryaginDualEquiv p q c).symm_apply_apply ψL
    rw [hs'] at h1
    exact h1.symm
  have hsplit : Multiplicative.ofAdd (l, t) =
      Multiplicative.ofAdd (l, 0) * Multiplicative.ofAdd (0, t) := by
    apply Multiplicative.toAdd.injective; simp
  have hinv : (kappaInvFun p q c χ).toAdd = (m, -s) := rfl
  change kappaChar (kappaInvFun p q c χ).toAdd (Multiplicative.ofAdd (l, t)) =
    χ (Multiplicative.ofAdd (l, t))
  rw [hinv, kappaChar_apply, symplecticBicharacter_def, phaseCocycle_def, phaseCocycle_def,
    configPairing_neg_right, inv_inv, mul_comm, hsplit, map_mul, ← hm, ← hs]

private theorem kappaEquiv_continuous_toFun {p q k : ℕ} {c : Fin k → ℕ} [∀ i, NeZero (c i)] :
    Continuous (fun z : Multiplicative (PhaseSpace p q c) ↦ kappaChar z.toAdd) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry
    (fun z : Multiplicative (PhaseSpace p q c) ↦ kappaChar z.toAdd) ?_
  have hsym : Continuous (fun uv : PhaseSpace p q c × PhaseSpace p q c ↦
      symplecticBicharacter uv.1 uv.2) := continuous_symplecticBicharacter
  have hmap : Continuous (fun zw : Multiplicative (PhaseSpace p q c) ×
      Multiplicative (PhaseSpace p q c) ↦ (zw.1.toAdd, zw.2.toAdd)) :=
    continuous_toAdd.prodMap continuous_toAdd
  change Continuous (fun zw : Multiplicative (PhaseSpace p q c) ×
      Multiplicative (PhaseSpace p q c) ↦ symplecticBicharacter zw.1.toAdd zw.2.toAdd)
  exact hsym.comp hmap

private theorem kappaEquiv_continuous_invFun {p q k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Continuous (kappaInvFun p q c) := by
  refine continuous_ofAdd.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_toAdd.comp ((dualConfigPontryaginDualEquiv p q c).continuous.comp
      (ContinuousMonoidHom.continuous_comp_left (inrPhaseHom p q c)))
  · exact continuous_neg.comp (continuous_toAdd.comp
      ((configPontryaginDualEquiv p q c).continuous.comp
        (ContinuousMonoidHom.continuous_comp_left (inlPhaseHom p q c))))

/-- Canonical Pontryagin self-duality isomorphism
`Multiplicative (PhaseSpace p q c) ≃ₜ* PontryaginDual (Multiplicative (PhaseSpace p q c))`
sending $z$ to $\kappa_z$. -/
def kappaEquiv (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)] :
    Multiplicative (PhaseSpace p q c) ≃ₜ*
      PontryaginDual (Multiplicative (PhaseSpace p q c)) where
  toFun z := kappaChar z.toAdd
  invFun := kappaInvFun p q c
  left_inv := kappaEquiv_left_inv
  right_inv := kappaEquiv_right_inv
  map_mul' z₁ z₂ := by
    refine PontryaginDual.ext fun w ↦ ?_
    rw [PontryaginDual.mul_apply]
    change symplecticBicharacter (z₁.toAdd + z₂.toAdd) w.toAdd =
      symplecticBicharacter z₁.toAdd w.toAdd * symplecticBicharacter z₂.toAdd w.toAdd
    exact symplecticBicharacter_add_left z₁.toAdd z₂.toAdd w.toAdd
  continuous_toFun := kappaEquiv_continuous_toFun
  continuous_invFun := kappaEquiv_continuous_invFun c

@[simp]
theorem kappaEquiv_apply {p q k : ℕ} (c : Fin k → ℕ) [∀ i, NeZero (c i)]
    (z : Multiplicative (PhaseSpace p q c)) :
    kappaEquiv p q c z = kappaChar z.toAdd := by rfl

@[simp]
theorem symplecticBicharacter_kappaEquiv_symm {p q k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)]
    (χ : PontryaginDual (Multiplicative (PhaseSpace p q c)))
    (w : PhaseSpace p q c) :
    symplecticBicharacter ((kappaEquiv p q c).symm χ).toAdd w =
      χ (Multiplicative.ofAdd w) := by
  have h : kappaEquiv p q c ((kappaEquiv p q c).symm χ) = χ :=
    ContinuousMulEquiv.apply_symm_apply _ _
  have hw := congrArg (fun ψ : PontryaginDual (Multiplicative (PhaseSpace p q c)) ↦
    ψ (Multiplicative.ofAdd w)) h
  rw [kappaEquiv_apply, kappaChar_apply] at hw
  exact hw

end SymplecticPhaseSpace

/-! ### Canonical product Haar measures on configuration and phase space -/

section HaarMeasures

/-- Canonical Haar measure on `ConfigGroup p q c`: Lebesgue on $\mathbb{R}^p$ and counting on
$\mathbb{Z}^q \times F_c$. -/
def configHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Measure (ConfigGroup p q c) :=
  SchwartzBruhat.elemHaarMeasure p 0 q (FiniteCyclicProd c)

/-- Definitional unfolding of `ElementaryLCA.configHaarMeasure`. -/
theorem configHaarMeasure_def (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    configHaarMeasure p q c = SchwartzBruhat.elemHaarMeasure p 0 q (FiniteCyclicProd c) := by rfl

/-- Canonical self-Plancherel dual Haar measure on `DualConfigGroup p q c`: Lebesgue on
$\mathbb{R}^p$, Haar probability on $\mathbb{T}^q$, and $|F_c|^{-1}$ times counting measure on
$F_c$. -/
def dualConfigHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Measure (DualConfigGroup p q c) :=
  (((∏ i : Fin k, c i : ℕ) : ℝ≥0∞)⁻¹) •
    SchwartzBruhat.elemHaarMeasure p q 0 (FiniteCyclicProd c)

/-- Definitional unfolding of `ElementaryLCA.dualConfigHaarMeasure`. -/
theorem dualConfigHaarMeasure_def (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    dualConfigHaarMeasure p q c =
      (((∏ i : Fin k, c i : ℕ) : ℝ≥0∞)⁻¹) •
        SchwartzBruhat.elemHaarMeasure p q 0 (FiniteCyclicProd c) := by rfl

/-- In terms of the cardinality of `FiniteCyclicProd c`, `dualConfigHaarMeasure` scales
`elemHaarMeasure` by `(Fintype.card (FiniteCyclicProd c) : ℝ≥0∞)⁻¹`. -/
theorem dualConfigHaarMeasure_eq_smul_card (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] :
    dualConfigHaarMeasure p q c =
      ((Fintype.card (FiniteCyclicProd c) : ℝ≥0∞)⁻¹) •
        SchwartzBruhat.elemHaarMeasure p q 0 (FiniteCyclicProd c) := by
  rw [dualConfigHaarMeasure_def, finiteCyclicProd_card]

/-- Canonical self-dual product Haar measure on `PhaseSpace p q c`. -/
def phaseHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) : Measure (PhaseSpace p q c) :=
  (configHaarMeasure p q c).prod (dualConfigHaarMeasure p q c)

/-- Definitional unfolding of `ElementaryLCA.phaseHaarMeasure`. -/
theorem phaseHaarMeasure_def (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    phaseHaarMeasure p q c = (configHaarMeasure p q c).prod (dualConfigHaarMeasure p q c) := by rfl

private lemma measurableAdd_elemModel (p q r : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    MeasurableAdd (SchwartzBruhat.ElemLieModel p q r (FiniteCyclicProd c)) := by
  have : MeasurableAdd (EuclideanSpace ℝ (Fin p)) := ContinuousAdd.measurableAdd
  have : MeasurableAdd (UnitAddTorus (Fin q)) := inferInstance
  have : MeasurableAdd (Fin r → ℤ) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd (FiniteCyclicProd c) :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  have : MeasurableAdd ((Fin r → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  have : MeasurableAdd (UnitAddTorus (Fin q) × (Fin r → ℤ) × FiniteCyclicProd c) :=
    ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩
  exact ⟨fun z ↦ (measurable_const_add z.1 |>.comp measurable_fst).prodMk
      (measurable_const_add z.2 |>.comp measurable_snd),
     fun z ↦ (measurable_add_const z.1 |>.comp measurable_fst).prodMk
      (measurable_add_const z.2 |>.comp measurable_snd)⟩

private lemma isAddHaarMeasure_smul {G : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (haTop : a ≠ ⊤) :
    Measure.IsAddHaarMeasure (a • μ) where
  map_add_left_eq_self g := by
    rw [Measure.map_smul _ (measurable_const_add g).aemeasurable, map_add_left_eq_self]
  open_pos _ hU hne :=
    (ENNReal.mul_pos ha0 (hU.measure_pos μ hne).ne').ne'
  lt_top_of_isCompact _ hK :=
    ENNReal.mul_lt_top haTop.lt_top hK.measure_lt_top

private lemma isAddHaarMeasure_prod {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H]
    [MeasurableAdd G] [MeasurableAdd H] (μ : Measure G) (ν : Measure H)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] [SigmaFinite ν] :
    Measure.IsAddHaarMeasure (μ.prod ν) where
  map_add_left_eq_self := by
    rintro ⟨g, h⟩
    have h1 : Measure.map (fun p : G × H ↦ (g + p.1, h + p.2)) (μ.prod ν) =
        (Measure.map (g + ·) μ).prod (Measure.map (h + ·) ν) :=
      (Measure.map_prod_map μ ν (measurable_const_add g) (measurable_const_add h)).symm
    change Measure.map (fun p : G × H ↦ (g + p.1, h + p.2)) (μ.prod ν) = μ.prod ν
    rw [h1, map_add_left_eq_self, map_add_left_eq_self]
  open_pos _ hU hne := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hU x y hxy
    have hpos : 0 < (μ.prod ν) (u ×ˢ v) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hu.measure_pos μ ⟨x, hxu⟩).ne' (hv.measure_pos ν ⟨y, hyv⟩).ne'
    exact (lt_of_lt_of_le hpos (measure_mono huv)).ne'
  lt_top_of_isCompact K hK := by
    have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
      fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    calc (μ.prod ν) K ≤ (μ.prod ν) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
      _ = μ (Prod.fst '' K) * ν (Prod.snd '' K) := Measure.prod_prod _ _
      _ < ⊤ := ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
          (hK.image continuous_snd).measure_lt_top

instance instSigmaFiniteConfigHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    SigmaFinite (configHaarMeasure p q c) := by
  dsimp [configHaarMeasure]; infer_instance

instance instSigmaFiniteDualConfigHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] : SigmaFinite (dualConfigHaarMeasure p q c) := by
  rw [dualConfigHaarMeasure_eq_smul_card]
  have hne : ((Fintype.card (FiniteCyclicProd c) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨S⟩ := (inferInstance :
    SigmaFinite (SchwartzBruhat.elemHaarMeasure p q 0 (FiniteCyclicProd c))).out'
  exact ⟨⟨⟨S.set, S.set_mem, fun n ↦ by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hne.lt_top (S.finite n), S.spanning⟩⟩⟩

instance instSigmaFinitePhaseHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] : SigmaFinite (phaseHaarMeasure p q c) := by
  dsimp [phaseHaarMeasure]; infer_instance

instance instIsAddHaarMeasureConfigHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] : Measure.IsAddHaarMeasure (configHaarMeasure p q c) := by
  dsimp [configHaarMeasure]; infer_instance

instance instIsAddHaarMeasureDualConfigHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] : Measure.IsAddHaarMeasure (dualConfigHaarMeasure p q c) := by
  rw [dualConfigHaarMeasure_eq_smul_card]
  have hne0 : ((Fintype.card (FiniteCyclicProd c) : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hne : ((Fintype.card (FiniteCyclicProd c) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have : MeasurableAdd (DualConfigGroup p q c) := measurableAdd_elemModel p q 0 c
  exact isAddHaarMeasure_smul _ hne0 hne

instance instIsAddHaarMeasurePhaseHaarMeasure (p q : ℕ) {k : ℕ} (c : Fin k → ℕ)
    [∀ i, NeZero (c i)] : Measure.IsAddHaarMeasure (phaseHaarMeasure p q c) := by
  dsimp [phaseHaarMeasure]
  have : MeasurableAdd (ConfigGroup p q c) := measurableAdd_elemModel p 0 q c
  have : MeasurableAdd (DualConfigGroup p q c) := measurableAdd_elemModel p q 0 c
  exact isAddHaarMeasure_prod _ _

end HaarMeasures

end ElementaryLCA
