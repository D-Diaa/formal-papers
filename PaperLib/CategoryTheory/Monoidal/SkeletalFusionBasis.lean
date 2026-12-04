module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Skeletal Fusion and Module Hom-Space Dual Bases and Derived F-Symbols

This module develops a categorical dual-basis and F-symbol formalism directly on top of a
`ℂ`-linear spherical fusion category `C` and finite semisimple left, right, and bimodule
categories over `ℂ`. Every associator F-symbol (`fSymbol`, `leftModSplitFSymbol`,
`leftModFuseFSymbol`, `rightModSplitFSymbol`, `rightModFuseFSymbol`, `bimodMiddleFSymbol`) is
defined from the genuine categorical associators (`α_`, `αₗ`, `αᵣ`, `MonoidalBimodule.middleAssoc`)
via Schur's lemma (`TauCeti.endAlgEquivOfSimple`) and dual splitting/fusion bases, rather than
axiomatized as unconstrained scalar arrays.

We work in the **normalized basis convention**, folding the loop-factor square roots
`(Y_c^{ab})^{-1/2}` (where `Y_c^{ab} = √(d_a d_b / d_c) = loopFactor d a b c`) into the splitting
and fusion basis morphisms so that the loop pairing (`loop_move`) evaluates to the Kronecker delta
`δ_{c,c'} δ_{α,β} 𝟙 c.repr` and completeness (`parallel_move`) sums `fuse ≫ split` with unit
weight.

## Main declarations

- `CategoryTheory.loopFactor`, `CategoryTheory.cLoopFactor`: positive quantum-dimension loop
  normalization factors `Y_c^{ab} = √(d_a d_b / d_c)` in `ℝ` and `ℂ`.
- `CategoryTheory.simpleEndScalar`: canonical scalar extraction `(X ⟶ X) → k` on simple objects
  over an algebraically closed field `k`, delegating directly to `TauCeti.endAlgEquivOfSimple`.
- `CategoryTheory.FusionHomBasis`: dual splitting/fusion Hom-space bases on a `ℂ`-linear spherical
  fusion category `C`, together with proved multiplicity and quantum-dimension identities
  (`mult_eq_fusionCoeff`, `qdim_dual`, `sum_mult_mul_qdim`, `sum_mult_mul_qdim_left`,
  `sum_mult_mul_qdim_right`), derived associator F-symbols `FusionHomBasis.fSymbol` and
  `FusionHomBasis.fSymbolInv`, expansion identities, and mutual invertibility.
- `CategoryTheory.LeftModuleHomBasis`: dual Hom-space bases on a finite semisimple left
  `C`-module category `M` over a bulk `FusionHomBasis C`, with bilinear action, Frobenius–Perron
  quantum-dimension compatibility (`qdim_action`, `qdim_dual_sum`), and derived left-module
  associator F-symbols `leftModSplitFSymbol` and `leftModFuseFSymbol`.
- `CategoryTheory.RightModuleHomBasis`: dual Hom-space bases on a finite semisimple right
  `D`-module category `M` over a bulk `FusionHomBasis D`, with bilinear action, Frobenius–Perron
  quantum-dimension compatibility, and derived right-module associator F-symbols
  `rightModSplitFSymbol` and `rightModFuseFSymbol`.
- `CategoryTheory.BimoduleHomBasis`: compatible left and right module Hom-space bases on a
  `(C, D)`-bimodule category `M`, with derived middle-associator F-symbols `bimodMiddleFSymbol`
  and `bimodMiddleFSymbolInv`, and canonical self-module constructions
  `FusionHomBasis.toLeftModuleHomBasis`, `FusionHomBasis.toRightModuleHomBasis`, and
  `FusionHomBasis.toBimoduleHomBasis` with projection and specialization lemmas.
-/

public section

universe w u u₁ u₂ u₃ v v₁ v₂ v₃

namespace CategoryTheory

open PaperLib.CategoryTheory
open MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction

/-! ### 1. Positive quantum dimensions and loop normalization factors -/

section LoopFactor

variable {ι : Type*}

/-- The real loop normalization factor `Y_c^{ab} = √(d a * d b / d c)` associated with a quantum
dimension function `d : ι → ℝ`. -/
noncomputable def loopFactor (d : ι → ℝ) (a b c : ι) : ℝ :=
  Real.sqrt (d a * d b / d c)

/-- Defining equation for `loopFactor`. -/
theorem loopFactor_def (d : ι → ℝ) (a b c : ι) :
    loopFactor d a b c = Real.sqrt (d a * d b / d c) := by
  rfl

/-- When the quantum dimensions `d a`, `d b`, `d c` are positive, `loopFactor d a b c > 0`. -/
theorem loopFactor_pos {d : ι → ℝ} {a b c : ι}
    (ha : 0 < d a) (hb : 0 < d b) (hc : 0 < d c) :
    0 < loopFactor d a b c := by
  rw [loopFactor_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos ha hb) hc)

/-- When the quantum dimensions `d a`, `d b`, `d c` are positive, `loopFactor d a b c ≠ 0`. -/
theorem loopFactor_ne_zero {d : ι → ℝ} {a b c : ι}
    (ha : 0 < d a) (hb : 0 < d b) (hc : 0 < d c) :
    loopFactor d a b c ≠ 0 :=
  (loopFactor_pos ha hb hc).ne'

/-- On the intended domain `0 ≤ d a`, `0 ≤ d b`, `0 < d c`,
`(loopFactor d a b c) ^ 2 = d a * d b / d c`. -/
theorem loopFactor_sq {d : ι → ℝ} {a b c : ι}
    (ha : 0 ≤ d a) (hb : 0 ≤ d b) (hc : 0 < d c) :
    (loopFactor d a b c) ^ 2 = d a * d b / d c := by
  rw [loopFactor_def]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg ha hb) hc.le)

/-- The complex-valued loop normalization factor `((loopFactor d a b c : ℝ) : ℂ)`. -/
noncomputable def cLoopFactor (d : ι → ℝ) (a b c : ι) : ℂ :=
  ((loopFactor d a b c : ℝ) : ℂ)

/-- Defining equation for `cLoopFactor`. -/
theorem cLoopFactor_def (d : ι → ℝ) (a b c : ι) :
    cLoopFactor d a b c = ((loopFactor d a b c : ℝ) : ℂ) := by
  rfl

/-- When `d a`, `d b`, `d c` are positive, `cLoopFactor d a b c ≠ 0`. -/
theorem cLoopFactor_ne_zero {d : ι → ℝ} {a b c : ι}
    (ha : 0 < d a) (hb : 0 < d b) (hc : 0 < d c) :
    cLoopFactor d a b c ≠ 0 := by
  rw [cLoopFactor_def]
  exact Complex.ofReal_ne_zero.mpr (loopFactor_ne_zero ha hb hc)

/-- On the intended domain `0 ≤ d a`, `0 ≤ d b`, `0 < d c`,
`(cLoopFactor d a b c) ^ 2 = d a * d b / d c` in `ℂ`. -/
theorem cLoopFactor_sq {d : ι → ℝ} {a b c : ι}
    (ha : 0 ≤ d a) (hb : 0 ≤ d b) (hc : 0 < d c) :
    (cLoopFactor d a b c) ^ 2 = ((d a : ℂ) * (d b : ℂ) / (d c : ℂ)) := by
  rw [cLoopFactor_def, ← Complex.ofReal_pow, loopFactor_sq ha hb hc]
  push_cast
  rfl

end LoopFactor

/-! ### 2. Schur scalar extraction on simple objects -/

section SimpleEndScalar

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [Linear k C]

/-- Canonical scalar extraction `(X ⟶ X) → k` on a simple object `X` with finite-dimensional
endomorphism space over an algebraically closed field `k`, via `TauCeti.endAlgEquivOfSimple`. -/
noncomputable def simpleEndScalar {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (f : X ⟶ X) : k :=
  TauCeti.endAlgEquivOfSimple k X (End.of f)

/-- Defining equation expressing `simpleEndScalar` in terms of `TauCeti.endAlgEquivOfSimple`. -/
theorem simpleEndScalar_def {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)] (f : X ⟶ X) :
    simpleEndScalar k f = TauCeti.endAlgEquivOfSimple k X (End.of f) := by
  rfl

/-- Every endomorphism of a simple object equals `simpleEndScalar k f • 𝟙 X`. -/
theorem simpleEndScalar_smul_id {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (f : X ⟶ X) : simpleEndScalar k f • 𝟙 X = f := by
  rw [simpleEndScalar_def]
  exact TauCeti.endAlgEquivOfSimple_smul_id (End.of f)

/-- Characterization of `simpleEndScalar k f`: it is the unique scalar `z` with `z • 𝟙 X = f`. -/
theorem simpleEndScalar_eq_iff {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (f : X ⟶ X) (z : k) : simpleEndScalar k f = z ↔ z • 𝟙 X = f := by
  simpa [simpleEndScalar_def, eq_comm] using
    TauCeti.endAlgEquivOfSimple_apply_eq_iff (End.of f) z

/-- If `f = z • 𝟙 X`, then `simpleEndScalar k f = z`. -/
theorem simpleEndScalar_eq_of_smul_id {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    {f : X ⟶ X} {z : k} (h : f = z • 𝟙 X) : simpleEndScalar k f = z :=
  (simpleEndScalar_eq_iff k f z).mpr h.symm

/-- `simpleEndScalar` sends `𝟙 X` to `1`. -/
@[simp]
theorem simpleEndScalar_id (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    simpleEndScalar k (𝟙 X) = 1 :=
  simpleEndScalar_eq_of_smul_id k (one_smul k (𝟙 X)).symm

/-- `simpleEndScalar` sends `0` to `0`. -/
@[simp]
theorem simpleEndScalar_zero (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    simpleEndScalar k (0 : X ⟶ X) = 0 :=
  simpleEndScalar_eq_of_smul_id k (zero_smul k (𝟙 X)).symm

/-- `simpleEndScalar` is `k`-homogeneous. -/
@[simp]
theorem simpleEndScalar_smul {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (z : k) (f : X ⟶ X) :
    simpleEndScalar k (z • f) = z * simpleEndScalar k f := by
  refine simpleEndScalar_eq_of_smul_id k ?_
  rw [mul_smul, simpleEndScalar_smul_id]

/-- `simpleEndScalar` is additive. -/
@[simp]
theorem simpleEndScalar_add {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (f g : X ⟶ X) :
    simpleEndScalar k (f + g) = simpleEndScalar k f + simpleEndScalar k g := by
  refine simpleEndScalar_eq_of_smul_id k ?_
  rw [add_smul, simpleEndScalar_smul_id, simpleEndScalar_smul_id]

/-- `simpleEndScalar` commutes with finite sums. -/
@[simp]
theorem simpleEndScalar_sum {ι : Type*} {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (s : Finset ι) (f : ι → (X ⟶ X)) :
    simpleEndScalar k (∑ i ∈ s, f i) = ∑ i ∈ s, simpleEndScalar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `simpleEndScalar` is multiplicative on composition of endomorphisms. -/
@[simp]
theorem simpleEndScalar_comp {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (f g : X ⟶ X) :
    simpleEndScalar k (f ≫ g) = simpleEndScalar k f * simpleEndScalar k g := by
  refine simpleEndScalar_eq_of_smul_id k ?_
  conv_lhs => rw [← simpleEndScalar_smul_id k f, ← simpleEndScalar_smul_id k g]
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]

end SimpleEndScalar

/-! ### Private dual-basis expansion and orthogonality helpers -/

private theorem dualBasis_expansion
    {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasKernels B] [Linear ℂ B]
    [Fintype (TauCeti.SimpleClasses B)]
    (F : A ⥤ B) [F.Additive]
    {ι : Type*} [Fintype ι] {W : A} {G : ι → A}
    {m₁ : ι → ℕ}
    (s₁ : ∀ t : ι, Fin (m₁ t) → (G t ⟶ W))
    (p₁ : ∀ t : ι, Fin (m₁ t) → (W ⟶ G t))
    (hpar₁ : ∑ t : ι, ∑ β : Fin (m₁ t), p₁ t β ≫ s₁ t β = 𝟙 W)
    {m₂ : ι → TauCeti.SimpleClasses B → ℕ}
    (s₂ : ∀ t : ι, ∀ y' : TauCeti.SimpleClasses B, Fin (m₂ t y') → (y'.repr ⟶ F.obj (G t)))
    (p₂ : ∀ t : ι, ∀ y' : TauCeti.SimpleClasses B, Fin (m₂ t y') → (F.obj (G t) ⟶ y'.repr))
    (hpar₂ : ∀ t : ι, ∑ y' : TauCeti.SimpleClasses B, ∑ α : Fin (m₂ t y'),
      p₂ t y' α ≫ s₂ t y' α = 𝟙 (F.obj (G t)))
    {y : TauCeti.SimpleClasses B} [FiniteDimensional ℂ (y.repr ⟶ y.repr)]
    (f : y.repr ⟶ F.obj W) :
    f = ∑ t : ι, ∑ α : Fin (m₂ t y), ∑ β : Fin (m₁ t),
      simpleEndScalar ℂ (f ≫ F.map (p₁ t β) ≫ p₂ t y α) • (s₂ t y α ≫ F.map (s₁ t β)) := by
  classical
  have h1 : f = f ≫ F.map (∑ t : ι, ∑ β : Fin (m₁ t), p₁ t β ≫ s₁ t β) := by
    rw [hpar₁, F.map_id, Category.comp_id]
  conv_lhs => rw [h1, F.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [F.map_sum, Preadditive.comp_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h2 : f ≫ F.map (p₁ t β ≫ s₁ t β) =
      (f ≫ F.map (p₁ t β)) ≫
        (∑ y', ∑ α, p₂ t y' α ≫ s₂ t y' α) ≫ F.map (s₁ t β) := by
    rw [hpar₂ t, Category.id_comp, F.map_comp, Category.assoc]
  rw [h2, Preadditive.sum_comp, Preadditive.comp_sum,
    Finset.sum_eq_single y (fun y' _ hy' => ?_) (fun h => False.elim (h (Finset.mem_univ y)))]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsc : f ≫ F.map (p₁ t β) ≫ p₂ t y α =
        simpleEndScalar ℂ (f ≫ F.map (p₁ t β) ≫ p₂ t y α) • 𝟙 y.repr :=
      (simpleEndScalar_smul_id ℂ _).symm
    simp only [Category.assoc]
    conv_lhs =>
      rw [← Category.assoc (F.map (p₁ t β)), ← Category.assoc f, hsc,
        Linear.smul_comp, Category.id_comp]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    have : Subsingleton (y.repr ⟶ y'.repr) := TauCeti.SimpleClasses.homOrthogonal_repr hy'.symm
    have hz : f ≫ F.map (p₁ t β) ≫ p₂ t y' α = 0 := Subsingleton.elim _ 0
    simp only [Category.assoc]
    rw [← Category.assoc (F.map (p₁ t β)), ← Category.assoc f, hz, Limits.zero_comp]

private theorem sum_mul_simpleEndScalar_eq
    {B : Type u} [Category.{v} B] [Preadditive B] [HasKernels B] [Linear ℂ B]
    {ι : Type*} [Fintype ι] {m₁ m₂ : ι → ℕ}
    {y : TauCeti.SimpleClasses B} [FiniteDimensional ℂ (y.repr ⟶ y.repr)]
    {X : B} {f : y.repr ⟶ X} {c : ∀ t : ι, Fin (m₂ t) → Fin (m₁ t) → ℂ}
    {b : ∀ t : ι, Fin (m₂ t) → Fin (m₁ t) → (y.repr ⟶ X)}
    (hexp : f = ∑ t : ι, ∑ α : Fin (m₂ t), ∑ β : Fin (m₁ t), c t α β • b t α β)
    (g : X ⟶ y.repr) :
    ∑ t : ι, ∑ α : Fin (m₂ t), ∑ β : Fin (m₁ t),
      c t α β * simpleEndScalar ℂ (b t α β ≫ g) =
    simpleEndScalar ℂ (f ≫ g) := by
  conv_rhs => rw [hexp]
  simp [Preadditive.sum_comp, Linear.smul_comp]

/-! ### 3. Fusion Hom-space dual bases and derived associator F-symbols -/

section FusionHomBasis

/-- A dual splitting/fusion Hom-space basis on a `ℂ`-linear spherical fusion category `C` in the
normalized basis convention (folding `(Y_c^{ab})^{-1/2}` into the basis morphisms), with positive
real quantum dimensions agreeing with `TauCeti.quantumDim`, normalized loop pairing (`loop_move`),
and completeness (`parallel_move`). -/
structure FusionHomBasis (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
    [IsSphericalFusionCategory ℂ C]
    [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)] where
  /-- Positive real quantum dimension of each simple isomorphism class. -/
  qdim : TauCeti.SimpleClasses C → ℝ
  /-- Positivity of every simple quantum dimension. -/
  qdim_pos (a : TauCeti.SimpleClasses C) : 0 < qdim a
  /-- Agreement of `qdim` with the categorical spherical quantum dimension `TauCeti.quantumDim`. -/
  qdim_eq_quantumDim (a : TauCeti.SimpleClasses C) :
    (qdim a : ℂ) • (𝟙 (𝟙_ C)) = TauCeti.quantumDim a.repr
  /-- Fusion multiplicity `N_{ab}^c`. -/
  mult (a b c : TauCeti.SimpleClasses C) : ℕ
  /-- Normalized splitting basis morphisms `c.repr ⟶ a.repr ⊗ b.repr`. -/
  split (a b c : TauCeti.SimpleClasses C) :
    Fin (mult a b c) → (c.repr ⟶ a.repr ⊗ b.repr)
  /-- Normalized dual fusion basis morphisms `a.repr ⊗ b.repr ⟶ c.repr`. -/
  fuse (a b c : TauCeti.SimpleClasses C) :
    Fin (mult a b c) → (a.repr ⊗ b.repr ⟶ c.repr)
  /-- Normalized loop pairing: splitting followed by fusion is a Kronecker delta. -/
  loop_move (a b c c' : TauCeti.SimpleClasses C)
      (α : Fin (mult a b c)) (β : Fin (mult a b c')) :
      split a b c α ≫ fuse a b c' β =
        if h : c = c' then
          (if (h ▸ α) = β then 𝟙 c.repr else 0) ≫
            eqToHom (congrArg TauCeti.SimpleClasses.repr h)
        else 0
  /-- Normalized completeness (parallel move): summing `fuse ≫ split` over all channels yields
  `𝟙`. -/
  parallel_move (a b : TauCeti.SimpleClasses C) :
      ∑ c : TauCeti.SimpleClasses C, ∑ α : Fin (mult a b c),
        fuse a b c α ≫ split a b c α = 𝟙 (a.repr ⊗ b.repr)

namespace FusionHomBasis

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
  [IsSphericalFusionCategory ℂ C]
  [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]
  (B : FusionHomBasis C)

/-- Loop move for identical target simple classes. -/
@[simp]
theorem loop_move_same (a b c : TauCeti.SimpleClasses C)
    (α β : Fin (B.mult a b c)) :
    B.split a b c α ≫ B.fuse a b c β = if α = β then 𝟙 c.repr else 0 := by
  simpa using B.loop_move a b c c α β

/-- Loop move for distinct target simple classes vanishes. -/
theorem loop_move_ne {a b c c' : TauCeti.SimpleClasses C} (h : c ≠ c')
    (α : Fin (B.mult a b c)) (β : Fin (B.mult a b c')) :
    B.split a b c α ≫ B.fuse a b c' β = 0 := by
  simp [B.loop_move a b c c' α β, h]

/-- The basis multiplicity `B.mult a b c` equals the categorical fusion coefficient
`TauCeti.fusionCoeff ℂ a b c`. -/
theorem mult_eq_fusionCoeff (a b c : TauCeti.SimpleClasses C) :
    B.mult a b c = TauCeti.fusionCoeff ℂ a b c := by
  rw [TauCeti.fusionCoeff_eq_finrank_hom]
  let e : (c.repr ⟶ a.repr ⊗ b.repr) ≃ₗ[ℂ] (Fin (B.mult a b c) → ℂ) :=
    { toFun := fun f α => simpleEndScalar ℂ (f ≫ B.fuse a b c α)
      map_add' := fun f g => by
        ext α
        simp [Preadditive.add_comp]
      map_smul' := fun r f => by
        ext α
        simp [Linear.smul_comp]
      invFun := fun v => ∑ α : Fin (B.mult a b c), v α • B.split a b c α
      left_inv := fun f => by
        have h1 : f = f ≫ (∑ c' : TauCeti.SimpleClasses C, ∑ α : Fin (B.mult a b c'),
            B.fuse a b c' α ≫ B.split a b c' α) := by
          rw [B.parallel_move a b, Category.comp_id]
        conv_rhs => rw [h1, Preadditive.comp_sum]
        rw [Finset.sum_eq_single c (fun c' _ hc' => ?_)
          (fun h => False.elim (h (Finset.mem_univ c)))]
        · rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Category.assoc, ← simpleEndScalar_smul_id ℂ (f ≫ B.fuse a b c α),
            Linear.smul_comp, Category.id_comp]
        · rw [Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun α _ => ?_
          have : Subsingleton (c.repr ⟶ c'.repr) :=
            TauCeti.SimpleClasses.homOrthogonal_repr hc'.symm
          have hz : f ≫ B.fuse a b c' α = 0 := Subsingleton.elim _ 0
          rw [← Category.assoc, hz, Limits.zero_comp]
      right_inv := fun v => by
        ext β
        simp only [Preadditive.sum_comp, Linear.smul_comp, simpleEndScalar_sum,
          simpleEndScalar_smul, B.loop_move_same]
        rw [Finset.sum_eq_single β (fun α _ hα => by simp [hα])
          (fun h => False.elim (h (Finset.mem_univ β)))]
        simp }
  simpa [Module.finrank_fin_fun] using e.finrank_eq.symm

/-- In a spherical fusion category, dual simple classes have equal quantum dimensions. -/
theorem qdim_dual (a : TauCeti.SimpleClasses C) : B.qdim a.dual = B.qdim a := by
  have _ : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have h : (B.qdim a.dual : ℂ) • 𝟙 (𝟙_ C) = (B.qdim a : ℂ) • 𝟙 (𝟙_ C) := by
    rw [B.qdim_eq_quantumDim a.dual, B.qdim_eq_quantumDim a,
      TauCeti.quantumDim_congr a.dualReprIso, TauCeti.quantumDim_rightDual]
  have hsc := congrArg (simpleEndScalar ℂ) h
  simp only [simpleEndScalar_smul, simpleEndScalar_id, mul_one] at hsc
  exact Complex.ofReal_injective hsc

/-- Frobenius–Perron tensor multiplicativity of `B.qdim`:
`∑ c, B.mult a b c * B.qdim c = B.qdim a * B.qdim b`. -/
theorem sum_mult_mul_qdim (a b : TauCeti.SimpleClasses C) :
    ∑ c : TauCeti.SimpleClasses C, (B.mult a b c : ℝ) * B.qdim c =
      B.qdim a * B.qdim b := by
  have _ : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have htr : TauCeti.trace (∑ c : TauCeti.SimpleClasses C, ∑ α : Fin (B.mult a b c),
      B.fuse a b c α ≫ B.split a b c α) = TauCeti.trace (𝟙 (a.repr ⊗ b.repr)) :=
    congrArg TauCeti.trace (B.parallel_move a b)
  rw [TauCeti.trace_id, TauCeti.quantumDim_tensor, ← B.qdim_eq_quantumDim a,
    ← B.qdim_eq_quantumDim b, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul] at htr
  rw [TauCeti.trace_sum] at htr
  have hlhs :
      ∑ c : TauCeti.SimpleClasses C,
        TauCeti.trace (∑ α : Fin (B.mult a b c), B.fuse a b c α ≫ B.split a b c α) =
      ((∑ c : TauCeti.SimpleClasses C, (B.mult a b c : ℝ) * B.qdim c : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [TauCeti.trace_sum]
    have hinner :
        ∑ α : Fin (B.mult a b c), TauCeti.trace (B.fuse a b c α ≫ B.split a b c α) =
          ∑ _α : Fin (B.mult a b c), (B.qdim c : ℂ) • 𝟙 (𝟙_ C) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [TauCeti.trace_comm, B.loop_move_same]
      simp only [ite_true, TauCeti.trace_id, ← B.qdim_eq_quantumDim c]
    rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hlhs] at htr
  have hsc := congrArg (simpleEndScalar ℂ) htr
  simp only [simpleEndScalar_smul, simpleEndScalar_id, mul_one] at hsc
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hsc)

/-- Dual-sum identity in the left tensor slot:
`∑ a, B.mult a z y * B.qdim a = B.qdim z * B.qdim y`. -/
theorem sum_mult_mul_qdim_left (z y : TauCeti.SimpleClasses C) :
    ∑ a : TauCeti.SimpleClasses C, (B.mult a z y : ℝ) * B.qdim a =
      B.qdim z * B.qdim y := by
  have hmul : ∀ a : TauCeti.SimpleClasses C, B.mult a z y = B.mult y z.dual a := fun a => by
    rw [B.mult_eq_fusionCoeff, B.mult_eq_fusionCoeff, TauCeti.fusionCoeff_dual_right]
  simp_rw [hmul]
  rw [B.sum_mult_mul_qdim y z.dual, B.qdim_dual, mul_comm]

/-- Dual-sum identity in the right tensor slot:
`∑ b, B.mult z b y * B.qdim b = B.qdim z * B.qdim y`. -/
theorem sum_mult_mul_qdim_right (z y : TauCeti.SimpleClasses C) :
    ∑ b : TauCeti.SimpleClasses C, (B.mult z b y : ℝ) * B.qdim b =
      B.qdim z * B.qdim y := by
  have hmul : ∀ b : TauCeti.SimpleClasses C, B.mult z b y = B.mult z.dual y b := fun b => by
    rw [B.mult_eq_fusionCoeff, B.mult_eq_fusionCoeff, TauCeti.fusionCoeff_dual_left]
  simp_rw [hmul]
  rw [B.sum_mult_mul_qdim z.dual y, B.qdim_dual]

/-- Derived associator F-symbol `[F^{ijk}_l]_{n μ ν}^{m α β}`, extracted as the Schur scalar of
the associator change-of-basis endomorphism on `l.repr`. -/
noncomputable def fSymbol (i j k l n m : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n))
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m)) : ℂ :=
  simpleEndScalar ℂ
    (B.split i n l μ ≫ (i.repr ◁ B.split j k n ν) ≫ (α_ i.repr j.repr k.repr).inv ≫
      (B.fuse i j m β ▷ k.repr) ≫ B.fuse m k l α)

/-- Defining equation for `fSymbol`. -/
theorem fSymbol_def (i j k l n m : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n))
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m)) :
    B.fSymbol i j k l n m μ ν α β =
      simpleEndScalar ℂ
        (B.split i n l μ ≫ (i.repr ◁ B.split j k n ν) ≫ (α_ i.repr j.repr k.repr).inv ≫
          (B.fuse i j m β ▷ k.repr) ≫ B.fuse m k l α) := by
  rfl

/-- Derived inverse associator F-symbol `[(F^{ijk}_l)^{-1}]^{n μ ν}_{m α β}`. -/
noncomputable def fSymbolInv (i j k l n m : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n))
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m)) : ℂ :=
  simpleEndScalar ℂ
    (B.split m k l α ≫ (B.split i j m β ▷ k.repr) ≫ (α_ i.repr j.repr k.repr).hom ≫
      (i.repr ◁ B.fuse j k n ν) ≫ B.fuse i n l μ)

/-- Defining equation for `fSymbolInv`. -/
theorem fSymbolInv_def (i j k l n m : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n))
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m)) :
    B.fSymbolInv i j k l n m μ ν α β =
      simpleEndScalar ℂ
        (B.split m k l α ≫ (B.split i j m β ▷ k.repr) ≫ (α_ i.repr j.repr k.repr).hom ≫
          (i.repr ◁ B.fuse j k n ν) ≫ B.fuse i n l μ) := by
  rfl

/-- The categorical F-move expansion expressing a reassociated right-nested splitting tree in the
left-nested splitting basis with coefficients `B.fSymbol`. -/
theorem fSymbol_expansion (i j k l n : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n)) :
    B.split i n l μ ≫ (i.repr ◁ B.split j k n ν) ≫ (α_ i.repr j.repr k.repr).inv =
      ∑ m : TauCeti.SimpleClasses C, ∑ α : Fin (B.mult m k l), ∑ β : Fin (B.mult i j m),
        B.fSymbol i j k l n m μ ν α β • (B.split m k l α ≫ (B.split i j m β ▷ k.repr)) := by
  have h := dualBasis_expansion (tensorRight k.repr)
    (B.split i j) (B.fuse i j) (B.parallel_move i j)
    (fun m => B.split m k) (fun m => B.fuse m k) (fun m => B.parallel_move m k)
    (B.split i n l μ ≫ (i.repr ◁ B.split j k n ν) ≫ (α_ i.repr j.repr k.repr).inv)
  simpa only [B.fSymbol_def, curriedTensor_map_app, Functor.flip_obj_map, Category.assoc] using h

/-- The inverse categorical F-move expansion expressing a reassociated left-nested splitting tree
in the right-nested splitting basis with coefficients `B.fSymbolInv`. -/
theorem fSymbolInv_expansion (i j k l m : TauCeti.SimpleClasses C)
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m)) :
    B.split m k l α ≫ (B.split i j m β ▷ k.repr) ≫ (α_ i.repr j.repr k.repr).hom =
      ∑ n : TauCeti.SimpleClasses C, ∑ μ : Fin (B.mult i n l), ∑ ν : Fin (B.mult j k n),
        B.fSymbolInv i j k l n m μ ν α β • (B.split i n l μ ≫ (i.repr ◁ B.split j k n ν)) := by
  have h := dualBasis_expansion (tensorLeft i.repr)
    (B.split j k) (B.fuse j k) (B.parallel_move j k)
    (fun n => B.split i n) (fun n => B.fuse i n) (fun n => B.parallel_move i n)
    (B.split m k l α ≫ (B.split i j m β ▷ k.repr) ≫ (α_ i.repr j.repr k.repr).hom)
  simpa only [B.fSymbolInv_def, curriedTensor_obj_map, Category.assoc] using h

/-- Matrix orthogonality `F · F⁻¹ = I` for derived associator F-symbols. -/
theorem fSymbol_mul_fSymbolInv (i j k l n n' : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult i n l)) (ν : Fin (B.mult j k n))
    (μ' : Fin (B.mult i n' l)) (ν' : Fin (B.mult j k n')) :
    ∑ m : TauCeti.SimpleClasses C, ∑ α : Fin (B.mult m k l), ∑ β : Fin (B.mult i j m),
      B.fSymbol i j k l n m μ ν α β * B.fSymbolInv i j k l n' m μ' ν' α β =
      if h : n = n' then (if (h ▸ μ) = μ' ∧ (h ▸ ν) = ν' then 1 else 0) else 0 := by
  have hsum := sum_mul_simpleEndScalar_eq (B.fSymbol_expansion i j k l n μ ν)
    ((α_ i.repr j.repr k.repr).hom ≫ (i.repr ◁ B.fuse j k n' ν') ≫ B.fuse i n' l μ')
  simp only [Category.assoc, ← B.fSymbolInv_def] at hsum
  rw [hsum]
  simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
  by_cases h : n = n'
  · subst h
    simp only [B.loop_move_same]
    by_cases hν : ν = ν'
    · subst hν
      simp only [ite_true, whiskerLeft_id, Category.id_comp, B.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hν]
  · simp [h, B.loop_move_ne h]

/-- Matrix orthogonality `F⁻¹ · F = I` for derived associator F-symbols. -/
theorem fSymbolInv_mul_fSymbol (i j k l m m' : TauCeti.SimpleClasses C)
    (α : Fin (B.mult m k l)) (β : Fin (B.mult i j m))
    (α' : Fin (B.mult m' k l)) (β' : Fin (B.mult i j m')) :
    ∑ n : TauCeti.SimpleClasses C, ∑ μ : Fin (B.mult i n l), ∑ ν : Fin (B.mult j k n),
      B.fSymbolInv i j k l n m μ ν α β * B.fSymbol i j k l n m' μ ν α' β' =
      if h : m = m' then (if (h ▸ α) = α' ∧ (h ▸ β) = β' then 1 else 0) else 0 := by
  have hsum := sum_mul_simpleEndScalar_eq (B.fSymbolInv_expansion i j k l m α β)
    ((α_ i.repr j.repr k.repr).inv ≫ (B.fuse i j m' β' ▷ k.repr) ≫ B.fuse m' k l α')
  simp only [Category.assoc, ← B.fSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
  by_cases h : m = m'
  · subst h
    simp only [B.loop_move_same]
    by_cases hβ : β = β'
    · subst hβ
      simp only [ite_true, id_whiskerRight, Category.id_comp, B.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hβ]
  · simp [h, B.loop_move_ne h]

end FusionHomBasis

end FusionHomBasis

/-! ### 4. Left-module Hom-space dual bases and derived module F-symbols -/

section LeftModuleHomBasis

/-- A dual splitting/fusion Hom-space basis on a finite semisimple `ℂ`-linear left `C`-module
category `M` relative to a bulk fusion basis `B : FusionHomBasis C`, with `ℂ`-bilinear action,
normalized loop pairing (`loop_move`), completeness (`parallel_move`), and normalized
Frobenius–Perron quantum-dimension compatibility (`qdim_action` and `qdim_dual_sum`). -/
structure LeftModuleHomBasis {C : Type u₁}
    [Category.{v₁} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
    [IsSphericalFusionCategory ℂ C]
    [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]
    (B : FusionHomBasis C) (M : Type u₂)
    [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [TauCeti.IsFiniteSemisimpleCategory M]
    [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
    [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)] where
  /-- The left `C`-action on `M` is `ℂ`-bilinear in each variable. -/
  bilinear : IsBilinearLeftAction ℂ C M
  /-- Positive real quantum dimension of each simple isomorphism class in `M`. -/
  qdim : TauCeti.SimpleClasses M → ℝ
  /-- Positivity of every simple quantum dimension in `M`. -/
  qdim_pos (m : TauCeti.SimpleClasses M) : 0 < qdim m
  /-- Module fusion multiplicity `dim_ℂ Hom_M(y, a ⊙ₗ z)`. -/
  mult (a : TauCeti.SimpleClasses C) (z y : TauCeti.SimpleClasses M) : ℕ
  /-- Normalized splitting basis morphisms `y.repr ⟶ a.repr ⊙ₗ z.repr`. -/
  split (a : TauCeti.SimpleClasses C) (z y : TauCeti.SimpleClasses M) :
    Fin (mult a z y) → (y.repr ⟶ a.repr ⊙ₗ z.repr)
  /-- Normalized dual fusion basis morphisms `a.repr ⊙ₗ z.repr ⟶ y.repr`. -/
  fuse (a : TauCeti.SimpleClasses C) (z y : TauCeti.SimpleClasses M) :
    Fin (mult a z y) → (a.repr ⊙ₗ z.repr ⟶ y.repr)
  /-- Normalized loop pairing on `a.repr ⊙ₗ z.repr`. -/
  loop_move (a : TauCeti.SimpleClasses C) (z y y' : TauCeti.SimpleClasses M)
      (α : Fin (mult a z y)) (β : Fin (mult a z y')) :
      split a z y α ≫ fuse a z y' β =
        if h : y = y' then
          (if (h ▸ α) = β then 𝟙 y.repr else 0) ≫
            eqToHom (congrArg TauCeti.SimpleClasses.repr h)
        else 0
  /-- Normalized completeness (parallel move) on `a.repr ⊙ₗ z.repr`. -/
  parallel_move (a : TauCeti.SimpleClasses C) (z : TauCeti.SimpleClasses M) :
      ∑ y : TauCeti.SimpleClasses M, ∑ α : Fin (mult a z y),
        fuse a z y α ≫ split a z y α = 𝟙 (a.repr ⊙ₗ z.repr)
  /-- Frobenius–Perron action eigenvalue identity: `∑ y, N_{a z}^y d_y = d_a d_z`. -/
  qdim_action (a : TauCeti.SimpleClasses C) (z : TauCeti.SimpleClasses M) :
      ∑ y : TauCeti.SimpleClasses M, (mult a z y : ℝ) * qdim y = B.qdim a * qdim z
  /-- Normalized dual-sum identity for indecomposable module quantum dimensions:
  `∑ a, N_{a z}^y d_a = d_z d_y`. -/
  qdim_dual_sum (z y : TauCeti.SimpleClasses M) :
      ∑ a : TauCeti.SimpleClasses C, (mult a z y : ℝ) * B.qdim a = qdim z * qdim y

namespace LeftModuleHomBasis

variable {C : Type u₁} {M : Type u₂}
  [Category.{v₁} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
  [IsSphericalFusionCategory ℂ C]
  [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]
  [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  [TauCeti.IsFiniteSemisimpleCategory M]
  [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)]
  {B : FusionHomBasis C} (BM : LeftModuleHomBasis B M)

/-- Loop move for identical target simple classes in `M`. -/
@[simp]
theorem loop_move_same (a : TauCeti.SimpleClasses C) (z y : TauCeti.SimpleClasses M)
    (α β : Fin (BM.mult a z y)) :
    BM.split a z y α ≫ BM.fuse a z y β = if α = β then 𝟙 y.repr else 0 := by
  simpa using BM.loop_move a z y y α β

/-- Loop move for distinct target simple classes in `M` vanishes. -/
theorem loop_move_ne {a : TauCeti.SimpleClasses C} {z y y' : TauCeti.SimpleClasses M}
    (h : y ≠ y') (α : Fin (BM.mult a z y)) (β : Fin (BM.mult a z y')) :
    BM.split a z y α ≫ BM.fuse a z y' β = 0 := by
  simp [BM.loop_move a z y y' α β, h]

/-- Derived left-module splitting F-symbol `[{_M}F_y^{a a' z'}]_{z ν ν'}^{t θ β}`, extracted from
the left action associator `(αₗ a.repr a'.repr z'.repr).inv`. -/
noncomputable def leftModSplitFSymbol
    (a a' t : TauCeti.SimpleClasses C) (z' y z : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z))
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t)) : ℂ :=
  simpleEndScalar ℂ
    (BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν') ≫
      (αₗ a.repr a'.repr z'.repr).inv ≫ (B.fuse a a' t β ⊵ₗ z'.repr) ≫ BM.fuse t z' y θ)

/-- Defining equation for `leftModSplitFSymbol`. -/
theorem leftModSplitFSymbol_def
    (a a' t : TauCeti.SimpleClasses C) (z' y z : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z))
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t)) :
    BM.leftModSplitFSymbol a a' t z' y z ν ν' θ β =
      simpleEndScalar ℂ
        (BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν') ≫
          (αₗ a.repr a'.repr z'.repr).inv ≫ (B.fuse a a' t β ⊵ₗ z'.repr) ≫ BM.fuse t z' y θ) := by
  rfl

/-- Derived left-module fusion F-symbol `[{_M}F_{a a' z'}^y]_{z ν ν'}^{t θ β}`, extracted from the
left action associator `(αₗ a.repr a'.repr z'.repr).hom`. -/
noncomputable def leftModFuseFSymbol
    (a a' t : TauCeti.SimpleClasses C) (z' y z : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z))
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t)) : ℂ :=
  simpleEndScalar ℂ
    (BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr) ≫
      (αₗ a.repr a'.repr z'.repr).hom ≫ (a.repr ⊴ₗ BM.fuse a' z' z ν') ≫ BM.fuse a z y ν)

/-- Defining equation for `leftModFuseFSymbol`. -/
theorem leftModFuseFSymbol_def
    (a a' t : TauCeti.SimpleClasses C) (z' y z : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z))
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t)) :
    BM.leftModFuseFSymbol a a' t z' y z ν ν' θ β =
      simpleEndScalar ℂ
        (BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr) ≫
          (αₗ a.repr a'.repr z'.repr).hom ≫ (a.repr ⊴ₗ BM.fuse a' z' z ν') ≫ BM.fuse a z y ν) := by
  rfl

/-- Expansion of a reassociated left-module splitting morphism in terms of `leftModSplitFSymbol`.
-/
theorem leftModSplitFSymbol_expansion
    (a a' : TauCeti.SimpleClasses C) (z' y z : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z)) :
    BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν') ≫ (αₗ a.repr a'.repr z'.repr).inv =
      ∑ t : TauCeti.SimpleClasses C, ∑ θ : Fin (BM.mult t z' y), ∑ β : Fin (B.mult a a' t),
        BM.leftModSplitFSymbol a a' t z' y z ν ν' θ β •
          (BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr)) := by
  have _ : (MonoidalLeftAction.actionRight C z'.repr).Additive := (BM.bilinear.2 z'.repr).1
  have h :
      BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν') ≫ (αₗ a.repr a'.repr z'.repr).inv =
        ∑ t : TauCeti.SimpleClasses C, ∑ θ : Fin (BM.mult t z' y), ∑ β : Fin (B.mult a a' t),
          simpleEndScalar ℂ
            ((BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν') ≫
              (αₗ a.repr a'.repr z'.repr).inv) ≫
              (B.fuse a a' t β ⊵ₗ z'.repr) ≫ BM.fuse t z' y θ) •
            (BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr)) :=
    dualBasis_expansion (MonoidalLeftAction.actionRight C z'.repr)
      (B.split a a') (B.fuse a a') (B.parallel_move a a')
      (fun t => BM.split t z') (fun t => BM.fuse t z') (fun t => BM.parallel_move t z') _
  simpa only [BM.leftModSplitFSymbol_def, Category.assoc] using h

/-- Expansion of the inverse reassociated left-module splitting morphism in terms of
`leftModFuseFSymbol`. -/
theorem leftModFuseFSymbol_expansion
    (a a' t : TauCeti.SimpleClasses C) (z' y : TauCeti.SimpleClasses M)
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t)) :
    BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr) ≫ (αₗ a.repr a'.repr z'.repr).hom =
      ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult a z y), ∑ ν' : Fin (BM.mult a' z' z),
        BM.leftModFuseFSymbol a a' t z' y z ν ν' θ β •
          (BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν')) := by
  have _ : (MonoidalLeftAction.actionLeft M a.repr).Additive := (BM.bilinear.1 a.repr).1
  have h :
      BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr) ≫ (αₗ a.repr a'.repr z'.repr).hom =
        ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult a z y), ∑ ν' : Fin (BM.mult a' z' z),
          simpleEndScalar ℂ
            ((BM.split t z' y θ ≫ (B.split a a' t β ⊵ₗ z'.repr) ≫
              (αₗ a.repr a'.repr z'.repr).hom) ≫
              (a.repr ⊴ₗ BM.fuse a' z' z ν') ≫ BM.fuse a z y ν) •
            (BM.split a z y ν ≫ (a.repr ⊴ₗ BM.split a' z' z ν')) :=
    dualBasis_expansion (MonoidalLeftAction.actionLeft M a.repr)
      (BM.split a' z') (BM.fuse a' z') (BM.parallel_move a' z')
      (fun z => BM.split a z) (fun z => BM.fuse a z) (fun z => BM.parallel_move a z) _
  simpa only [BM.leftModFuseFSymbol_def, Category.assoc] using h

/-- Orthogonality of `leftModSplitFSymbol` and `leftModFuseFSymbol` summed over the tensor channel
`t`. -/
theorem leftModSplitFSymbol_mul_leftModFuseFSymbol
    (a a' : TauCeti.SimpleClasses C) (z' y z z₂ : TauCeti.SimpleClasses M)
    (ν : Fin (BM.mult a z y)) (ν' : Fin (BM.mult a' z' z))
    (ν₂ : Fin (BM.mult a z₂ y)) (ν₂' : Fin (BM.mult a' z' z₂)) :
    ∑ t : TauCeti.SimpleClasses C, ∑ θ : Fin (BM.mult t z' y), ∑ β : Fin (B.mult a a' t),
      BM.leftModSplitFSymbol a a' t z' y z ν ν' θ β *
        BM.leftModFuseFSymbol a a' t z' y z₂ ν₂ ν₂' θ β =
      if h : z = z₂ then (if (h ▸ ν) = ν₂ ∧ (h ▸ ν') = ν₂' then 1 else 0) else 0 := by
  have _ : (MonoidalLeftAction.actionLeft M a.repr).Additive := (BM.bilinear.1 a.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.leftModSplitFSymbol_expansion a a' z' y z ν ν')
    ((αₗ a.repr a'.repr z'.repr).hom ≫ (a.repr ⊴ₗ BM.fuse a' z' z₂ ν₂') ≫ BM.fuse a z₂ y ν₂)
  simp only [Category.assoc, ← BM.leftModFuseFSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc]
  have hzero : ∀ {X Y : M}, (a.repr ⊴ₗ (0 : X ⟶ Y)) = 0 := fun {X Y} =>
    (MonoidalLeftAction.actionLeft M a.repr).map_zero X Y
  by_cases h : z = z₂
  · subst h
    simp only [BM.loop_move_same]
    by_cases hν' : ν' = ν₂'
    · subst hν'
      simp only [ite_true, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        BM.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hν', hzero]
  · simp [h, BM.loop_move_ne h, hzero]

/-- Orthogonality of `leftModFuseFSymbol` and `leftModSplitFSymbol` summed over the intermediate
module channel `z`. -/
theorem leftModFuseFSymbol_mul_leftModSplitFSymbol
    (a a' t t₂ : TauCeti.SimpleClasses C) (z' y : TauCeti.SimpleClasses M)
    (θ : Fin (BM.mult t z' y)) (β : Fin (B.mult a a' t))
    (θ₂ : Fin (BM.mult t₂ z' y)) (β₂ : Fin (B.mult a a' t₂)) :
    ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult a z y), ∑ ν' : Fin (BM.mult a' z' z),
      BM.leftModFuseFSymbol a a' t z' y z ν ν' θ β *
        BM.leftModSplitFSymbol a a' t₂ z' y z ν ν' θ₂ β₂ =
      if h : t = t₂ then (if (h ▸ θ) = θ₂ ∧ (h ▸ β) = β₂ then 1 else 0) else 0 := by
  have _ : (MonoidalLeftAction.actionRight C z'.repr).Additive := (BM.bilinear.2 z'.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.leftModFuseFSymbol_expansion a a' t z' y θ β)
    ((αₗ a.repr a'.repr z'.repr).inv ≫ (B.fuse a a' t₂ β₂ ⊵ₗ z'.repr) ≫ BM.fuse t₂ z' y θ₂)
  simp only [Category.assoc, ← BM.leftModSplitFSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  have hzero : ∀ {X Y : C}, ((0 : X ⟶ Y) ⊵ₗ z'.repr) = 0 := fun {X Y} =>
    (MonoidalLeftAction.actionRight C z'.repr).map_zero X Y
  by_cases h : t = t₂
  · subst h
    simp only [B.loop_move_same]
    by_cases hβ : β = β₂
    · subst hβ
      simp only [ite_true, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        BM.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hβ, hzero]
  · simp [h, B.loop_move_ne h, hzero]

end LeftModuleHomBasis

end LeftModuleHomBasis

/-! ### 5. Right-module Hom-space dual bases and derived module F-symbols -/

section RightModuleHomBasis

/-- A dual splitting/fusion Hom-space basis on a finite semisimple `ℂ`-linear right `D`-module
category `M` relative to a bulk fusion basis `BD : FusionHomBasis D`, with `ℂ`-bilinear action,
normalized loop pairing (`loop_move`), completeness (`parallel_move`), and normalized
Frobenius–Perron quantum-dimension compatibility (`qdim_action` and `qdim_dual_sum`). -/
structure RightModuleHomBasis {D : Type u₁}
    [Category.{v₁} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [TauCeti.IsFiniteSemisimpleCategory D] [TauCeti.PivotalCategory D]
    [IsSphericalFusionCategory ℂ D]
    [Fintype (TauCeti.SimpleClasses D)] [DecidableEq (TauCeti.SimpleClasses D)]
    (BD : FusionHomBasis D) (M : Type u₂)
    [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalRightAction D M]
    [TauCeti.IsFiniteSemisimpleCategory M]
    [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
    [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)] where
  /-- The right `D`-action on `M` is `ℂ`-bilinear in each variable. -/
  bilinear : IsBilinearRightAction ℂ D M
  /-- Positive real quantum dimension of each simple isomorphism class in `M`. -/
  qdim : TauCeti.SimpleClasses M → ℝ
  /-- Positivity of every simple quantum dimension in `M`. -/
  qdim_pos (m : TauCeti.SimpleClasses M) : 0 < qdim m
  /-- Right-module fusion multiplicity `dim_ℂ Hom_M(y, z ⊙ᵣ b)`. -/
  mult (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
      (y : TauCeti.SimpleClasses M) : ℕ
  /-- Normalized splitting basis morphisms `y.repr ⟶ z.repr ⊙ᵣ b.repr`. -/
  split (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
      (y : TauCeti.SimpleClasses M) :
    Fin (mult z b y) → (y.repr ⟶ z.repr ⊙ᵣ b.repr)
  /-- Normalized dual fusion basis morphisms `z.repr ⊙ᵣ b.repr ⟶ y.repr`. -/
  fuse (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
      (y : TauCeti.SimpleClasses M) :
    Fin (mult z b y) → (z.repr ⊙ᵣ b.repr ⟶ y.repr)
  /-- Normalized loop pairing on `z.repr ⊙ᵣ b.repr`. -/
  loop_move (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
      (y y' : TauCeti.SimpleClasses M)
      (α : Fin (mult z b y)) (β : Fin (mult z b y')) :
      split z b y α ≫ fuse z b y' β =
        if h : y = y' then
          (if (h ▸ α) = β then 𝟙 y.repr else 0) ≫
            eqToHom (congrArg TauCeti.SimpleClasses.repr h)
        else 0
  /-- Normalized completeness (parallel move) on `z.repr ⊙ᵣ b.repr`. -/
  parallel_move (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D) :
      ∑ y : TauCeti.SimpleClasses M, ∑ α : Fin (mult z b y),
        fuse z b y α ≫ split z b y α = 𝟙 (z.repr ⊙ᵣ b.repr)
  /-- Frobenius–Perron action eigenvalue identity: `∑ y, N_{z b}^y d_y = d_z d_b`. -/
  qdim_action (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D) :
      ∑ y : TauCeti.SimpleClasses M, (mult z b y : ℝ) * qdim y = qdim z * BD.qdim b
  /-- Normalized dual-sum identity for indecomposable module quantum dimensions:
  `∑ b, N_{z b}^y d_b = d_z d_y`. -/
  qdim_dual_sum (z y : TauCeti.SimpleClasses M) :
      ∑ b : TauCeti.SimpleClasses D, (mult z b y : ℝ) * BD.qdim b = qdim z * qdim y

namespace RightModuleHomBasis

variable {D : Type u₁} {M : Type u₂}
  [Category.{v₁} D] [Abelian D] [Linear ℂ D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [TauCeti.PivotalCategory D]
  [IsSphericalFusionCategory ℂ D]
  [Fintype (TauCeti.SimpleClasses D)] [DecidableEq (TauCeti.SimpleClasses D)]
  [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalRightAction D M]
  [TauCeti.IsFiniteSemisimpleCategory M]
  [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)]
  {BD : FusionHomBasis D} (BM : RightModuleHomBasis BD M)

/-- Loop move for identical target simple classes in `M`. -/
@[simp]
theorem loop_move_same (z : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y : TauCeti.SimpleClasses M) (α β : Fin (BM.mult z b y)) :
    BM.split z b y α ≫ BM.fuse z b y β = if α = β then 𝟙 y.repr else 0 := by
  simpa using BM.loop_move z b y y α β

/-- Loop move for distinct target simple classes in `M` vanishes. -/
theorem loop_move_ne {z : TauCeti.SimpleClasses M} {b : TauCeti.SimpleClasses D}
    {y y' : TauCeti.SimpleClasses M} (h : y ≠ y')
    (α : Fin (BM.mult z b y)) (β : Fin (BM.mult z b y')) :
    BM.split z b y α ≫ BM.fuse z b y' β = 0 := by
  simp [BM.loop_move z b y y' α β, h]

/-- Derived right-module splitting F-symbol extracted from the right action associator
`(αᵣ z'.repr b.repr b'.repr).inv`. -/
noncomputable def rightModSplitFSymbol
    (z' y z : TauCeti.SimpleClasses M) (b b' t : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z))
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t)) : ℂ :=
  simpleEndScalar ℂ
    (BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr) ≫
      (αᵣ z'.repr b.repr b'.repr).inv ≫ (z'.repr ⊴ᵣ BD.fuse b b' t β) ≫ BM.fuse z' t y θ)

/-- Defining equation for `rightModSplitFSymbol`. -/
theorem rightModSplitFSymbol_def
    (z' y z : TauCeti.SimpleClasses M) (b b' t : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z))
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t)) :
    BM.rightModSplitFSymbol z' y z b b' t ν ν' θ β =
      simpleEndScalar ℂ
        (BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr) ≫
          (αᵣ z'.repr b.repr b'.repr).inv ≫ (z'.repr ⊴ᵣ BD.fuse b b' t β) ≫ BM.fuse z' t y θ) := by
  rfl

/-- Derived right-module fusion F-symbol extracted from the right action associator
`(αᵣ z'.repr b.repr b'.repr).hom`. -/
noncomputable def rightModFuseFSymbol
    (z' y z : TauCeti.SimpleClasses M) (b b' t : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z))
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t)) : ℂ :=
  simpleEndScalar ℂ
    (BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β) ≫
      (αᵣ z'.repr b.repr b'.repr).hom ≫ (BM.fuse z' b z ν' ⊵ᵣ b'.repr) ≫ BM.fuse z b' y ν)

/-- Defining equation for `rightModFuseFSymbol`. -/
theorem rightModFuseFSymbol_def
    (z' y z : TauCeti.SimpleClasses M) (b b' t : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z))
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t)) :
    BM.rightModFuseFSymbol z' y z b b' t ν ν' θ β =
      simpleEndScalar ℂ
        (BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β) ≫
          (αᵣ z'.repr b.repr b'.repr).hom ≫ (BM.fuse z' b z ν' ⊵ᵣ b'.repr) ≫ BM.fuse z b' y ν) := by
  rfl

/-- Expansion of a reassociated right-module splitting morphism in terms of `rightModSplitFSymbol`.
-/
theorem rightModSplitFSymbol_expansion
    (z' y z : TauCeti.SimpleClasses M) (b b' : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z)) :
    BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr) ≫ (αᵣ z'.repr b.repr b'.repr).inv =
      ∑ t : TauCeti.SimpleClasses D, ∑ θ : Fin (BM.mult z' t y), ∑ β : Fin (BD.mult b b' t),
        BM.rightModSplitFSymbol z' y z b b' t ν ν' θ β •
          (BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β)) := by
  have _ : (MonoidalRightAction.actionLeft D z'.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.bilinear).2 z'.repr).1
  have h :
      BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr) ≫ (αᵣ z'.repr b.repr b'.repr).inv =
        ∑ t : TauCeti.SimpleClasses D, ∑ θ : Fin (BM.mult z' t y), ∑ β : Fin (BD.mult b b' t),
          simpleEndScalar ℂ
            ((BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr) ≫
              (αᵣ z'.repr b.repr b'.repr).inv) ≫
              (z'.repr ⊴ᵣ BD.fuse b b' t β) ≫ BM.fuse z' t y θ) •
            (BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β)) :=
    dualBasis_expansion (MonoidalRightAction.actionLeft D z'.repr)
      (BD.split b b') (BD.fuse b b') (BD.parallel_move b b')
      (fun t => BM.split z' t) (fun t => BM.fuse z' t) (fun t => BM.parallel_move z' t) _
  simpa only [BM.rightModSplitFSymbol_def, Category.assoc] using h

/-- Expansion of the inverse reassociated right-module splitting morphism in terms of
`rightModFuseFSymbol`. -/
theorem rightModFuseFSymbol_expansion
    (z' y : TauCeti.SimpleClasses M) (b b' t : TauCeti.SimpleClasses D)
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t)) :
    BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β) ≫ (αᵣ z'.repr b.repr b'.repr).hom =
      ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult z b' y), ∑ ν' : Fin (BM.mult z' b z),
        BM.rightModFuseFSymbol z' y z b b' t ν ν' θ β •
          (BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr)) := by
  have _ : (MonoidalRightAction.actionRight M b'.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.bilinear).1 b'.repr).1
  have h :
      BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β) ≫ (αᵣ z'.repr b.repr b'.repr).hom =
        ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult z b' y), ∑ ν' : Fin (BM.mult z' b z),
          simpleEndScalar ℂ
            ((BM.split z' t y θ ≫ (z'.repr ⊴ᵣ BD.split b b' t β) ≫
              (αᵣ z'.repr b.repr b'.repr).hom) ≫
              (BM.fuse z' b z ν' ⊵ᵣ b'.repr) ≫ BM.fuse z b' y ν) •
            (BM.split z b' y ν ≫ (BM.split z' b z ν' ⊵ᵣ b'.repr)) :=
    dualBasis_expansion (MonoidalRightAction.actionRight M b'.repr)
      (BM.split z' b) (BM.fuse z' b) (BM.parallel_move z' b)
      (fun z => BM.split z b') (fun z => BM.fuse z b') (fun z => BM.parallel_move z b') _
  simpa only [BM.rightModFuseFSymbol_def, Category.assoc] using h

/-- Orthogonality of `rightModSplitFSymbol` and `rightModFuseFSymbol` summed over the tensor
channel `t`. -/
theorem rightModSplitFSymbol_mul_rightModFuseFSymbol
    (z' y z z₂ : TauCeti.SimpleClasses M) (b b' : TauCeti.SimpleClasses D)
    (ν : Fin (BM.mult z b' y)) (ν' : Fin (BM.mult z' b z))
    (ν₂ : Fin (BM.mult z₂ b' y)) (ν₂' : Fin (BM.mult z' b z₂)) :
    ∑ t : TauCeti.SimpleClasses D, ∑ θ : Fin (BM.mult z' t y), ∑ β : Fin (BD.mult b b' t),
      BM.rightModSplitFSymbol z' y z b b' t ν ν' θ β *
        BM.rightModFuseFSymbol z' y z₂ b b' t ν₂ ν₂' θ β =
      if h : z = z₂ then (if (h ▸ ν) = ν₂ ∧ (h ▸ ν') = ν₂' then 1 else 0) else 0 := by
  have _ : (MonoidalRightAction.actionRight M b'.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.bilinear).1 b'.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.rightModSplitFSymbol_expansion z' y z b b' ν ν')
    ((αᵣ z'.repr b.repr b'.repr).hom ≫ (BM.fuse z' b z₂ ν₂' ⊵ᵣ b'.repr) ≫ BM.fuse z₂ b' y ν₂)
  simp only [Category.assoc, ← BM.rightModFuseFSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc]
  have hzero : ∀ {X Y : M}, ((0 : X ⟶ Y) ⊵ᵣ b'.repr) = 0 := fun {X Y} =>
    (MonoidalRightAction.actionRight M b'.repr).map_zero X Y
  by_cases h : z = z₂
  · subst h
    simp only [BM.loop_move_same]
    by_cases hν' : ν' = ν₂'
    · subst hν'
      simp only [ite_true, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        BM.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hν', hzero]
  · simp [h, BM.loop_move_ne h, hzero]

/-- Orthogonality of `rightModFuseFSymbol` and `rightModSplitFSymbol` summed over the intermediate
module channel `z`. -/
theorem rightModFuseFSymbol_mul_rightModSplitFSymbol
    (z' y : TauCeti.SimpleClasses M) (b b' t t₂ : TauCeti.SimpleClasses D)
    (θ : Fin (BM.mult z' t y)) (β : Fin (BD.mult b b' t))
    (θ₂ : Fin (BM.mult z' t₂ y)) (β₂ : Fin (BD.mult b b' t₂)) :
    ∑ z : TauCeti.SimpleClasses M, ∑ ν : Fin (BM.mult z b' y), ∑ ν' : Fin (BM.mult z' b z),
      BM.rightModFuseFSymbol z' y z b b' t ν ν' θ β *
        BM.rightModSplitFSymbol z' y z b b' t₂ ν ν' θ₂ β₂ =
      if h : t = t₂ then (if (h ▸ θ) = θ₂ ∧ (h ▸ β) = β₂ then 1 else 0) else 0 := by
  have _ : (MonoidalRightAction.actionLeft D z'.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.bilinear).2 z'.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.rightModFuseFSymbol_expansion z' y b b' t θ β)
    ((αᵣ z'.repr b.repr b'.repr).inv ≫ (z'.repr ⊴ᵣ BD.fuse b b' t₂ β₂) ≫ BM.fuse z' t₂ y θ₂)
  simp only [Category.assoc, ← BM.rightModSplitFSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc]
  have hzero : ∀ {X Y : D}, (z'.repr ⊴ᵣ (0 : X ⟶ Y)) = 0 := fun {X Y} =>
    (MonoidalRightAction.actionLeft D z'.repr).map_zero X Y
  by_cases h : t = t₂
  · subst h
    simp only [BD.loop_move_same]
    by_cases hβ : β = β₂
    · subst hβ
      simp only [ite_true, MonoidalRightAction.actionHomRight_id, Category.id_comp,
        BM.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hβ, hzero]
  · simp [h, BD.loop_move_ne h, hzero]

end RightModuleHomBasis

end RightModuleHomBasis

/-! ### 6. Bimodule Hom-space dual bases, middle-associator F-symbols, and self-modules -/

section BimoduleHomBasis

/-- Compatible left `C`-module and right `D`-module Hom-space dual bases on a `(C, D)`-bimodule
category `M`, relative to bulk fusion bases `BC : FusionHomBasis C` and `BD : FusionHomBasis D`.
-/
structure BimoduleHomBasis {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
    [IsSphericalFusionCategory ℂ C]
    [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]
    [Category.{v₂} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [TauCeti.IsFiniteSemisimpleCategory D] [TauCeti.PivotalCategory D]
    [IsSphericalFusionCategory ℂ D]
    [Fintype (TauCeti.SimpleClasses D)] [DecidableEq (TauCeti.SimpleClasses D)]
    (BC : FusionHomBasis C) (BD : FusionHomBasis D) (M : Type u₃)
    [Category.{v₃} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalBimodule C D M]
    [TauCeti.IsFiniteSemisimpleCategory M]
    [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
    [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)] where
  /-- The underlying left `C`-module Hom-space basis on `M`. -/
  left : LeftModuleHomBasis BC M
  /-- The underlying right `D`-module Hom-space basis on `M`. -/
  right : RightModuleHomBasis BD M
  /-- Compatibility of quantum dimensions across the left and right bases. -/
  qdim_eq : left.qdim = right.qdim

namespace BimoduleHomBasis

variable {C : Type u₁} {D : Type u₂} {M : Type u₃}
  [Category.{v₁} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
  [IsSphericalFusionCategory ℂ C]
  [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]
  [Category.{v₂} D] [Abelian D] [Linear ℂ D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [TauCeti.PivotalCategory D]
  [IsSphericalFusionCategory ℂ D]
  [Fintype (TauCeti.SimpleClasses D)] [DecidableEq (TauCeti.SimpleClasses D)]
  [Category.{v₃} M] [Abelian M] [Linear ℂ M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalBimodule C D M]
  [TauCeti.IsFiniteSemisimpleCategory M]
  [∀ X Y : M, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (TauCeti.SimpleClasses M)] [DecidableEq (TauCeti.SimpleClasses M)]
  {BC : FusionHomBasis C} {BD : FusionHomBasis D} (BM : BimoduleHomBasis BC BD M)

/-- Derived middle-associator F-symbol `F^{L|R}` for a `(C, D)`-bimodule category `M`, extracted
from `(MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv`. -/
noncomputable def bimodMiddleFSymbol (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u w : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u))
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w)) : ℂ :=
  simpleEndScalar ℂ
    (BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν) ≫
      (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv ≫
      (BM.left.fuse a z' w β ⊵ᵣ b.repr) ≫ BM.right.fuse w b y α)

/-- Defining equation for `bimodMiddleFSymbol`. -/
theorem bimodMiddleFSymbol_def (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u w : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u))
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w)) :
    BM.bimodMiddleFSymbol a z' b y u w μ ν α β =
      simpleEndScalar ℂ
        (BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν) ≫
          (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv ≫
          (BM.left.fuse a z' w β ⊵ᵣ b.repr) ≫ BM.right.fuse w b y α) := by
  rfl

/-- Derived inverse middle-associator F-symbol for a `(C, D)`-bimodule category `M`, extracted
from `(MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom`. -/
noncomputable def bimodMiddleFSymbolInv (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u w : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u))
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w)) : ℂ :=
  simpleEndScalar ℂ
    (BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr) ≫
      (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom ≫
      (a.repr ⊴ₗ BM.right.fuse z' b u ν) ≫ BM.left.fuse a u y μ)

/-- Defining equation for `bimodMiddleFSymbolInv`. -/
theorem bimodMiddleFSymbolInv_def (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u w : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u))
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w)) :
    BM.bimodMiddleFSymbolInv a z' b y u w μ ν α β =
      simpleEndScalar ℂ
        (BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr) ≫
          (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom ≫
          (a.repr ⊴ₗ BM.right.fuse z' b u ν) ≫ BM.left.fuse a u y μ) := by
  rfl

/-- Expansion of the inverse middle-associator action on splitting bases in terms of
`bimodMiddleFSymbol`. -/
theorem bimodMiddleFSymbol_expansion (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u)) :
    BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν) ≫
        (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv =
      ∑ w : TauCeti.SimpleClasses M, ∑ α : Fin (BM.right.mult w b y),
        ∑ β : Fin (BM.left.mult a z' w),
        BM.bimodMiddleFSymbol a z' b y u w μ ν α β •
          (BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr)) := by
  have _ : (MonoidalRightAction.actionRight M b.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.right.bilinear).1 b.repr).1
  have h :
      BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν) ≫
          (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv =
        ∑ w : TauCeti.SimpleClasses M, ∑ α : Fin (BM.right.mult w b y),
          ∑ β : Fin (BM.left.mult a z' w),
          simpleEndScalar ℂ
            ((BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν) ≫
              (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv) ≫
              (BM.left.fuse a z' w β ⊵ᵣ b.repr) ≫ BM.right.fuse w b y α) •
            (BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr)) :=
    dualBasis_expansion (MonoidalRightAction.actionRight M b.repr)
      (BM.left.split a z') (BM.left.fuse a z') (BM.left.parallel_move a z')
      (fun w => BM.right.split w b) (fun w => BM.right.fuse w b)
      (fun w => BM.right.parallel_move w b) _
  simpa only [BM.bimodMiddleFSymbol_def, Category.assoc] using h

/-- Expansion of the forward middle-associator action on splitting bases in terms of
`bimodMiddleFSymbolInv`. -/
theorem bimodMiddleFSymbolInv_expansion (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y w : TauCeti.SimpleClasses M)
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w)) :
    BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr) ≫
        (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom =
      ∑ u : TauCeti.SimpleClasses M, ∑ μ : Fin (BM.left.mult a u y),
        ∑ ν : Fin (BM.right.mult z' b u),
        BM.bimodMiddleFSymbolInv a z' b y u w μ ν α β •
          (BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν)) := by
  have _ : (MonoidalLeftAction.actionLeft M a.repr).Additive := (BM.left.bilinear.1 a.repr).1
  have h :
      BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr) ≫
          (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom =
        ∑ u : TauCeti.SimpleClasses M, ∑ μ : Fin (BM.left.mult a u y),
          ∑ ν : Fin (BM.right.mult z' b u),
          simpleEndScalar ℂ
            ((BM.right.split w b y α ≫ (BM.left.split a z' w β ⊵ᵣ b.repr) ≫
              (MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom) ≫
              (a.repr ⊴ₗ BM.right.fuse z' b u ν) ≫ BM.left.fuse a u y μ) •
            (BM.left.split a u y μ ≫ (a.repr ⊴ₗ BM.right.split z' b u ν)) :=
    dualBasis_expansion (MonoidalLeftAction.actionLeft M a.repr)
      (BM.right.split z' b) (BM.right.fuse z' b) (BM.right.parallel_move z' b)
      (fun u => BM.left.split a u) (fun u => BM.left.fuse a u)
      (fun u => BM.left.parallel_move a u) _
  simpa only [BM.bimodMiddleFSymbolInv_def, Category.assoc] using h

/-- Matrix orthogonality `F^{L|R} · (F^{L|R})⁻¹ = I` for derived middle-associator F-symbols. -/
theorem bimodMiddleFSymbol_mul_bimodMiddleFSymbolInv (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y u u₂ : TauCeti.SimpleClasses M)
    (μ : Fin (BM.left.mult a u y)) (ν : Fin (BM.right.mult z' b u))
    (μ₂ : Fin (BM.left.mult a u₂ y)) (ν₂ : Fin (BM.right.mult z' b u₂)) :
    ∑ w : TauCeti.SimpleClasses M, ∑ α : Fin (BM.right.mult w b y),
      ∑ β : Fin (BM.left.mult a z' w),
      BM.bimodMiddleFSymbol a z' b y u w μ ν α β *
        BM.bimodMiddleFSymbolInv a z' b y u₂ w μ₂ ν₂ α β =
      if h : u = u₂ then (if (h ▸ μ) = μ₂ ∧ (h ▸ ν) = ν₂ then 1 else 0) else 0 := by
  have _ : (MonoidalLeftAction.actionLeft M a.repr).Additive := (BM.left.bilinear.1 a.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.bimodMiddleFSymbol_expansion a z' b y u μ ν)
    ((MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).hom ≫
      (a.repr ⊴ₗ BM.right.fuse z' b u₂ ν₂) ≫ BM.left.fuse a u₂ y μ₂)
  simp only [Category.assoc, ← BM.bimodMiddleFSymbolInv_def] at hsum
  rw [hsum]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc]
  have hzero : ∀ {X Y : M}, (a.repr ⊴ₗ (0 : X ⟶ Y)) = 0 := fun {X Y} =>
    (MonoidalLeftAction.actionLeft M a.repr).map_zero X Y
  by_cases h : u = u₂
  · subst h
    simp only [BM.right.loop_move_same]
    by_cases hν : ν = ν₂
    · subst hν
      simp only [ite_true, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        BM.left.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hν, hzero]
  · simp [h, BM.right.loop_move_ne h, hzero]

/-- Matrix orthogonality `(F^{L|R})⁻¹ · F^{L|R} = I` for derived middle-associator F-symbols. -/
theorem bimodMiddleFSymbolInv_mul_bimodMiddleFSymbol (a : TauCeti.SimpleClasses C)
    (z' : TauCeti.SimpleClasses M) (b : TauCeti.SimpleClasses D)
    (y w w₂ : TauCeti.SimpleClasses M)
    (α : Fin (BM.right.mult w b y)) (β : Fin (BM.left.mult a z' w))
    (α₂ : Fin (BM.right.mult w₂ b y)) (β₂ : Fin (BM.left.mult a z' w₂)) :
    ∑ u : TauCeti.SimpleClasses M, ∑ μ : Fin (BM.left.mult a u y),
      ∑ ν : Fin (BM.right.mult z' b u),
      BM.bimodMiddleFSymbolInv a z' b y u w μ ν α β *
        BM.bimodMiddleFSymbol a z' b y u w₂ μ ν α₂ β₂ =
      if h : w = w₂ then (if (h ▸ α) = α₂ ∧ (h ▸ β) = β₂ then 1 else 0) else 0 := by
  have _ : (MonoidalRightAction.actionRight M b.repr).Additive :=
    (((isBilinearRightAction_iff ℂ D M).mp BM.right.bilinear).1 b.repr).1
  have hsum := sum_mul_simpleEndScalar_eq (BM.bimodMiddleFSymbolInv_expansion a z' b y w α β)
    ((MonoidalBimodule.middleAssoc a.repr z'.repr b.repr).inv ≫
      (BM.left.fuse a z' w₂ β₂ ⊵ᵣ b.repr) ≫ BM.right.fuse w₂ b y α₂)
  simp only [Category.assoc, ← BM.bimodMiddleFSymbol_def] at hsum
  rw [hsum]
  simp only [Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc]
  have hzero : ∀ {X Y : M}, ((0 : X ⟶ Y) ⊵ᵣ b.repr) = 0 := fun {X Y} =>
    (MonoidalRightAction.actionRight M b.repr).map_zero X Y
  by_cases h : w = w₂
  · subst h
    simp only [BM.left.loop_move_same]
    by_cases hβ : β = β₂
    · subst hβ
      simp only [ite_true, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        BM.right.loop_move_same, and_true]
      split_ifs <;> simp
    · simp [hβ, hzero]
  · simp [h, BM.left.loop_move_ne h, hzero]

end BimoduleHomBasis

section SelfModule

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.PivotalCategory C]
  [IsSphericalFusionCategory ℂ C]
  [Fintype (TauCeti.SimpleClasses C)] [DecidableEq (TauCeti.SimpleClasses C)]

/-- Every `FusionHomBasis C` induces a canonical `LeftModuleHomBasis B C` for the regular left
self-action of `C` on itself. -/
@[expose]
def FusionHomBasis.toLeftModuleHomBasis (B : FusionHomBasis C) : LeftModuleHomBasis B C where
  bilinear := isBilinearLeftAction_self ℂ C
  qdim := B.qdim
  qdim_pos := B.qdim_pos
  mult := B.mult
  split := B.split
  fuse := B.fuse
  loop_move := B.loop_move
  parallel_move := B.parallel_move
  qdim_action := B.sum_mult_mul_qdim
  qdim_dual_sum := B.sum_mult_mul_qdim_left

/-- Quantum dimensions of `B.toLeftModuleHomBasis` equal `B.qdim`. -/
@[simp]
theorem FusionHomBasis.toLeftModuleHomBasis_qdim (B : FusionHomBasis C) :
    B.toLeftModuleHomBasis.qdim = B.qdim := rfl

/-- Multiplicities of `B.toLeftModuleHomBasis` equal `B.mult`. -/
@[simp]
theorem FusionHomBasis.toLeftModuleHomBasis_mult (B : FusionHomBasis C) :
    B.toLeftModuleHomBasis.mult = B.mult := rfl

/-- Splitting basis morphisms of `B.toLeftModuleHomBasis` equal `B.split`. -/
@[simp]
theorem FusionHomBasis.toLeftModuleHomBasis_split (B : FusionHomBasis C) :
    B.toLeftModuleHomBasis.split = B.split := rfl

/-- Fusion basis morphisms of `B.toLeftModuleHomBasis` equal `B.fuse`. -/
@[simp]
theorem FusionHomBasis.toLeftModuleHomBasis_fuse (B : FusionHomBasis C) :
    B.toLeftModuleHomBasis.fuse = B.fuse := rfl

/-- Every `FusionHomBasis C` induces a canonical `RightModuleHomBasis B C` for the regular right
self-action of `C` on itself. -/
@[expose]
def FusionHomBasis.toRightModuleHomBasis (B : FusionHomBasis C) : RightModuleHomBasis B C where
  bilinear := isBilinearRightAction_self ℂ C
  qdim := B.qdim
  qdim_pos := B.qdim_pos
  mult := B.mult
  split := B.split
  fuse := B.fuse
  loop_move := B.loop_move
  parallel_move := B.parallel_move
  qdim_action := B.sum_mult_mul_qdim
  qdim_dual_sum := B.sum_mult_mul_qdim_right

/-- Quantum dimensions of `B.toRightModuleHomBasis` equal `B.qdim`. -/
@[simp]
theorem FusionHomBasis.toRightModuleHomBasis_qdim (B : FusionHomBasis C) :
    B.toRightModuleHomBasis.qdim = B.qdim := rfl

/-- Multiplicities of `B.toRightModuleHomBasis` equal `B.mult`. -/
@[simp]
theorem FusionHomBasis.toRightModuleHomBasis_mult (B : FusionHomBasis C) :
    B.toRightModuleHomBasis.mult = B.mult := rfl

/-- Splitting basis morphisms of `B.toRightModuleHomBasis` equal `B.split`. -/
@[simp]
theorem FusionHomBasis.toRightModuleHomBasis_split (B : FusionHomBasis C) :
    B.toRightModuleHomBasis.split = B.split := rfl

/-- Fusion basis morphisms of `B.toRightModuleHomBasis` equal `B.fuse`. -/
@[simp]
theorem FusionHomBasis.toRightModuleHomBasis_fuse (B : FusionHomBasis C) :
    B.toRightModuleHomBasis.fuse = B.fuse := rfl

/-- Every `FusionHomBasis C` induces a canonical `BimoduleHomBasis B B C` for the regular
`(C, C)`-self-bimodule `MonoidalBimodule.instSelf C`. -/
@[expose]
def FusionHomBasis.toBimoduleHomBasis (B : FusionHomBasis C) : BimoduleHomBasis B B C where
  left := B.toLeftModuleHomBasis
  right := B.toRightModuleHomBasis
  qdim_eq := rfl

/-- The left basis of `B.toBimoduleHomBasis` is `B.toLeftModuleHomBasis`. -/
@[simp]
theorem FusionHomBasis.toBimoduleHomBasis_left (B : FusionHomBasis C) :
    B.toBimoduleHomBasis.left = B.toLeftModuleHomBasis := rfl

/-- The right basis of `B.toBimoduleHomBasis` is `B.toRightModuleHomBasis`. -/
@[simp]
theorem FusionHomBasis.toBimoduleHomBasis_right (B : FusionHomBasis C) :
    B.toBimoduleHomBasis.right = B.toRightModuleHomBasis := rfl

/-- For the regular left self-module `B.toLeftModuleHomBasis`, the derived left-module splitting
F-symbols coincide with the fusion associator F-symbols `B.fSymbol`. -/
theorem FusionHomBasis.toLeftModuleHomBasis_splitFSymbol (B : FusionHomBasis C)
    (a a' t z' y z : TauCeti.SimpleClasses C)
    (ν : Fin (B.mult a z y)) (ν' : Fin (B.mult a' z' z))
    (θ : Fin (B.mult t z' y)) (β : Fin (B.mult a a' t)) :
    B.toLeftModuleHomBasis.leftModSplitFSymbol a a' t z' y z ν ν' θ β =
      B.fSymbol a a' z' y z t ν ν' θ β := by
  rfl

/-- For the regular left self-module `B.toLeftModuleHomBasis`, the derived left-module fusion
F-symbols coincide with the inverse fusion associator F-symbols `B.fSymbolInv`. -/
theorem FusionHomBasis.toLeftModuleHomBasis_fuseFSymbol (B : FusionHomBasis C)
    (a a' t z' y z : TauCeti.SimpleClasses C)
    (ν : Fin (B.mult a z y)) (ν' : Fin (B.mult a' z' z))
    (θ : Fin (B.mult t z' y)) (β : Fin (B.mult a a' t)) :
    B.toLeftModuleHomBasis.leftModFuseFSymbol a a' t z' y z ν ν' θ β =
      B.fSymbolInv a a' z' y z t ν ν' θ β := by
  rfl

/-- For the regular right self-module `B.toRightModuleHomBasis`, the derived right-module
splitting F-symbols coincide with `B.fSymbolInv` (since `αᵣ = α_.symm` on the regular right
action). -/
theorem FusionHomBasis.toRightModuleHomBasis_splitFSymbol (B : FusionHomBasis C)
    (z' y z b b' t : TauCeti.SimpleClasses C)
    (ν : Fin (B.mult z b' y)) (ν' : Fin (B.mult z' b z))
    (θ : Fin (B.mult z' t y)) (β : Fin (B.mult b b' t)) :
    B.toRightModuleHomBasis.rightModSplitFSymbol z' y z b b' t ν ν' θ β =
      B.fSymbolInv z' b b' y t z θ β ν ν' := by
  rfl

/-- For the regular right self-module `B.toRightModuleHomBasis`, the derived right-module fusion
F-symbols coincide with `B.fSymbol`. -/
theorem FusionHomBasis.toRightModuleHomBasis_fuseFSymbol (B : FusionHomBasis C)
    (z' y z b b' t : TauCeti.SimpleClasses C)
    (ν : Fin (B.mult z b' y)) (ν' : Fin (B.mult z' b z))
    (θ : Fin (B.mult z' t y)) (β : Fin (B.mult b b' t)) :
    B.toRightModuleHomBasis.rightModFuseFSymbol z' y z b b' t ν ν' θ β =
      B.fSymbol z' b b' y t z θ β ν ν' := by
  rfl

/-- For the regular self-bimodule `B.toBimoduleHomBasis`, the derived middle-associator F-symbols
coincide with the fusion associator F-symbols `B.fSymbol`. -/
theorem FusionHomBasis.toBimoduleHomBasis_middleFSymbol (B : FusionHomBasis C)
    (a z' b y u w : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult a u y)) (ν : Fin (B.mult z' b u))
    (α : Fin (B.mult w b y)) (β : Fin (B.mult a z' w)) :
    B.toBimoduleHomBasis.bimodMiddleFSymbol a z' b y u w μ ν α β =
      B.fSymbol a z' b y u w μ ν α β := by
  rfl

/-- For the regular self-bimodule `B.toBimoduleHomBasis`, the derived inverse middle-associator
F-symbols coincide with `B.fSymbolInv`. -/
theorem FusionHomBasis.toBimoduleHomBasis_middleFSymbolInv (B : FusionHomBasis C)
    (a z' b y u w : TauCeti.SimpleClasses C)
    (μ : Fin (B.mult a u y)) (ν : Fin (B.mult z' b u))
    (α : Fin (B.mult w b y)) (β : Fin (B.mult a z' w)) :
    B.toBimoduleHomBasis.bimodMiddleFSymbolInv a z' b y u w μ ν α β =
      B.fSymbolInv a z' b y u w μ ν α β := by
  rfl

end SelfModule

end BimoduleHomBasis

end CategoryTheory
