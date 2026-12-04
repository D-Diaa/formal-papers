module

public import PaperLib.RingTheory.Noetherian.ArtinTate
public import PaperLib.RingTheory.OreLocalization.EnvelopingTensor
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Multiparameter Quantum Affine Spaces $\mathcal{O}_{\mathbf{q}}(k^n)$

This module defines multiparameter skew-symmetry matrices (`QuantumGroup.IsSkewParamMatrix`)
and multiparameter quantum affine spaces $\mathcal{O}_{\mathbf{q}}(k^n)$
(`QuantumGroup.QuantumAffineSpace`) over any commutative ring `k` as concrete iterated
surjective Ore extensions, proving all properties under standard Lean axioms.

## Main declarations

* `QuantumGroup.IsSkewParamMatrix`: skew-symmetry condition `q i i = 1` and `q j i = (q i j)⁻¹`
  for `q : Matrix (Fin n) (Fin n) kˣ`, with submatrix stability and positive/negative witnesses.
* `QuantumGroup.QuantumAffineSpace`: multiparameter quantum affine space
  $\mathcal{O}_{\mathbf{q}}(k^n)$ constructed via an `n`-step diagonal Ore tower, equipped with
  `Ring`, `Algebra k`, `IsDomain`, `IsNoetherianRing`, and
  `PaperLib.OreExtension.IsIteratedSurjOreExtension k k n`.
* `QuantumGroup.QuantumAffineSpace.gen`, `QuantumGroup.QuantumAffineSpace.gen_mul_gen`,
  `QuantumGroup.QuantumAffineSpace.liftAlgHom`, `QuantumGroup.QuantumAffineSpace.algHom_ext`:
  algebra generators, skew commutation relations $x_i x_j = q_{ij} x_j x_i$, and the universal
  property of $\mathcal{O}_{\mathbf{q}}(k^n)$.
* `QuantumGroup.QuantumAffineSpace.isNoetherianRing_enveloping_goldieQuotient`: left Noetherianity
  of $Q(\mathcal{O}_{\mathbf{q}}(k^n)) \otimes_k Q(\mathcal{O}_{\mathbf{q}}(k^n))^{\mathrm{op}}$
  over any field `k`.
* `QuantumGroup.QuantumAffineSpace.moduleFinite_center_of_pow_eq_one`,
  `QuantumGroup.QuantumAffineSpace.moduleFinite_center_goldieQuotient_of_pow_eq_one`: when all
  entries of `q` are roots of unity of bounded order $r > 0$, $\mathcal{O}_{\mathbf{q}}(k^n)$ and
  its Goldie quotient ring $Q(\mathcal{O}_{\mathbf{q}}(k^n))$ are finite modules over their
  centers.
-/

public section

noncomputable section

open scoped nonZeroDivisors TensorProduct

universe u

namespace QuantumGroup

section SkewParamMatrix

variable {k : Type*} [CommRing k]

/-- A matrix `q : Matrix (Fin n) (Fin n) kˣ` is a **multiparameter skew-symmetry matrix**
(`QuantumGroup.IsSkewParamMatrix`) if `q i i = 1` for all `i` and `q j i = (q i j)⁻¹` for all
`i, j`. -/
@[expose] def IsSkewParamMatrix {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ) : Prop :=
  (∀ i, q i i = 1) ∧ (∀ i j, q j i = (q i j)⁻¹)

/-- Definitional unfolding of `QuantumGroup.IsSkewParamMatrix`. -/
lemma isSkewParamMatrix_def {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ) :
    IsSkewParamMatrix q = ((∀ i, q i i = 1) ∧ (∀ i j, q j i = (q i j)⁻¹)) := rfl

/-- Characterization of `QuantumGroup.IsSkewParamMatrix`. -/
@[grind =]
theorem isSkewParamMatrix_iff {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ} :
    IsSkewParamMatrix q ↔ (∀ i, q i i = 1) ∧ (∀ i j, q j i = (q i j)⁻¹) := Iff.rfl

namespace IsSkewParamMatrix

variable {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}

lemma diag (hq : IsSkewParamMatrix q) (i : Fin n) : q i i = 1 := hq.1 i

lemma symm (hq : IsSkewParamMatrix q) (i j : Fin n) : q j i = (q i j)⁻¹ := hq.2 i j

lemma mul_symm (hq : IsSkewParamMatrix q) (i j : Fin n) : q i j * q j i = 1 := by
  rw [hq.symm i j, mul_inv_cancel]

lemma submatrix (hq : IsSkewParamMatrix q) {m : ℕ} (f : Fin m → Fin n) :
    IsSkewParamMatrix (q.submatrix f f) :=
  ⟨fun i ↦ hq.diag (f i), fun i j ↦ hq.symm (f i) (f j)⟩

lemma init {m : ℕ} {q : Matrix (Fin (m + 1)) (Fin (m + 1)) kˣ} (hq : IsSkewParamMatrix q) :
    IsSkewParamMatrix (q.submatrix Fin.castSucc Fin.castSucc) :=
  hq.submatrix Fin.castSucc

end IsSkewParamMatrix

end SkewParamMatrix

/-- Positive witness: the all-ones matrix satisfies `IsSkewParamMatrix`. -/
theorem isSkewParamMatrix_one (k : Type*) [CommRing k] (n : ℕ) :
    IsSkewParamMatrix (fun _ _ : Fin n ↦ (1 : kˣ)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ inv_one.symm⟩

/-- Negative witness: the constant `(-1)` matrix on `Fin 2` over `ℚ` fails `IsSkewParamMatrix`. -/
theorem not_isSkewParamMatrix_const_neg_one :
    ¬ IsSkewParamMatrix (fun _ _ : Fin 2 ↦ (-1 : ℚˣ)) := by
  intro h
  have h0 := h.diag 0
  have hval : ((-1 : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) := congrArg Units.val h0
  norm_num at hval

section Tower

/-- Leading `n × n` principal submatrix of an `(n + 1) × (n + 1)` parameter matrix. -/
@[expose] def qInit {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) : Matrix (Fin n) (Fin n) kˣ :=
  q.submatrix Fin.castSucc Fin.castSucc

/-- Last-row skew-scaling parameters `(q (Fin.last n) i.castSucc)` for the `(n + 1)`-th
step of the multiparameter quantum affine Ore tower. -/
@[expose] def qLast {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) : Fin n → kˣ :=
  fun i ↦ q (Fin.last n) i.castSucc

/-- Inductive tower data for the `n`-step iterated Ore realization of
$\mathcal{O}_{\mathbf{q}}(k^n)$. -/
structure OreTower (k : Type u) [CommRing k] (n : ℕ)
    (q : Matrix (Fin n) (Fin n) kˣ) : Type (u + 1) where
  /-- Underlying ring carrier. -/
  carrier : Type u
  /-- Ring structure on the carrier. -/
  [ring : Ring carrier]
  /-- `k`-algebra structure on the carrier. -/
  [algebra : Algebra k carrier]
  /-- Nontriviality inherited from `k`. -/
  nontriv : Nontrivial k → Nontrivial carrier
  /-- Domain property inherited from `k`. -/
  domain : IsDomain k → IsDomain carrier
  /-- Left Noetherianity inherited from `k`. -/
  noeth : IsNoetherianRing k → IsNoetherianRing carrier
  /-- Canonical generators `x_0, ..., x_{n-1}`. -/
  gen : Fin n → carrier
  /-- Lower-triangular skew commutation relations `x_i x_j = q_{ij} x_j x_i` (`j < i`). -/
  gen_rel : ∀ i j : Fin n, j < i → gen i * gen j = (q i j : k) • (gen j * gen i)
  /-- Diagonal scaling automorphisms. -/
  scale : (Fin n → kˣ) → (carrier ≃ₐ[k] carrier)
  /-- Action of diagonal scaling on generators. -/
  scale_gen : ∀ (c : Fin n → kˣ) (i : Fin n), scale c (gen i) = (c i : k) • gen i
  /-- Composition law for diagonal scalings. -/
  scale_mul : ∀ (c₁ c₂ : Fin n → kˣ) (a : carrier),
    scale c₁ (scale c₂ a) = scale (fun i ↦ c₁ i * c₂ i) a
  /-- Identity diagonal scaling acts trivially. -/
  scale_one : ∀ a : carrier, scale (fun _ ↦ 1) a = a
  /-- The generators span the carrier as a `k`-algebra. -/
  adjoin_eq_top : Algebra.adjoin k (Set.range gen) = ⊤
  /-- Iterated surjective Ore extension witness over `k`. -/
  isIter : PaperLib.OreExtension.IsIteratedSurjOreExtension k k n carrier

private lemma towerScale_comm {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (B : OreTower k n q) (c₁ c₂ : Fin n → kˣ) (a : B.carrier) :
    B.scale c₁ (B.scale c₂ a) = B.scale c₂ (B.scale c₁ a) := by
  rw [B.scale_mul, B.scale_mul]
  congr 2
  funext i
  exact mul_comm _ _

private lemma towerStepHom_rel {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q))
    (c : Fin (n + 1) → kˣ) :
    let _ := prev.ring
    let _ := prev.algebra
    ∀ a : prev.carrier,
      ((c (Fin.last n) : k) •
          (TauCeti.OreExtension.X :
            TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0)) *
          (TauCeti.OreExtension.CAlgHom.comp (prev.scale fun i ↦ c i.castSucc).toAlgHom) a =
        (TauCeti.OreExtension.CAlgHom.comp (prev.scale fun i ↦ c i.castSucc).toAlgHom)
            ((prev.scale (qLast q)).toAlgHom a) *
          ((c (Fin.last n) : k) • TauCeti.OreExtension.X) +
          (TauCeti.OreExtension.CAlgHom.comp (prev.scale fun i ↦ c i.castSucc).toAlgHom)
            ((0 : TauCeti.SigmaDerivation (prev.scale (qLast q)).toAlgHom) a) := by
  intro instR instA a
  have h0 : (0 : TauCeti.SigmaDerivation (prev.scale (qLast q)).toAlgHom) a = 0 := rfl
  simp only [AlgHom.coe_comp, Function.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C]
  rw [h0, map_zero, map_zero, add_zero]
  change ((c (Fin.last n) : k) •
      (TauCeti.OreExtension.X : TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0)) *
      TauCeti.OreExtension.C ((prev.scale fun i ↦ c i.castSucc) a) =
    TauCeti.OreExtension.C ((prev.scale fun i ↦ c i.castSucc) ((prev.scale (qLast q)) a)) *
      ((c (Fin.last n) : k) • TauCeti.OreExtension.X)
  have hX := TauCeti.OreExtension.X_mul_C
    (σ := (prev.scale (qLast q)).toAlgHom) (δ := 0) ((prev.scale fun i ↦ c i.castSucc) a)
  have hX0 : (0 : TauCeti.SigmaDerivation (prev.scale (qLast q)).toAlgHom)
      ((prev.scale fun i ↦ c i.castSucc) a) = 0 := rfl
  rw [hX0, map_zero, add_zero] at hX
  rw [smul_mul_assoc, hX, mul_smul_comm,
    towerScale_comm prev (fun i ↦ c i.castSucc) (qLast q) a]
  rfl

/-- Algebra endomorphism on the `(n + 1)`-th Ore layer scaling `C a` by `prev.scale cInit` and
`X` by `c (Fin.last n)`. -/
def towerStepHom {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q))
    (c : Fin (n + 1) → kˣ) :
    let _ := prev.ring
    let _ := prev.algebra
    TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0 →ₐ[k]
      TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0 :=
  let _ := prev.ring
  let _ := prev.algebra
  TauCeti.OreExtension.liftAlgHom
    (TauCeti.OreExtension.CAlgHom.comp (prev.scale (fun i ↦ c i.castSucc)).toAlgHom)
    ((c (Fin.last n) : k) • TauCeti.OreExtension.X) (towerStepHom_rel prev c)

private lemma towerStepHom_C {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q))
    (c : Fin (n + 1) → kˣ) (a : prev.carrier) :
    let _ := prev.ring
    let _ := prev.algebra
    towerStepHom prev c (TauCeti.OreExtension.C a) =
      TauCeti.OreExtension.C (prev.scale (fun i ↦ c i.castSucc) a) := by
  let _ := prev.ring
  let _ := prev.algebra
  rw [towerStepHom, TauCeti.OreExtension.liftAlgHom_C]
  simp only [AlgHom.coe_comp, Function.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C]
  rfl

private lemma towerStepHom_X {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q))
    (c : Fin (n + 1) → kˣ) :
    let _ := prev.ring
    let _ := prev.algebra
    towerStepHom prev c (TauCeti.OreExtension.X :
        TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0) =
      (c (Fin.last n) : k) • TauCeti.OreExtension.X := by
  let _ := prev.ring
  let _ := prev.algebra
  rw [towerStepHom, TauCeti.OreExtension.liftAlgHom_X]

private lemma towerStepHom_mul {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q))
    (c₁ c₂ : Fin (n + 1) → kˣ) :
    let _ := prev.ring
    let _ := prev.algebra
    ∀ x : TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0,
      towerStepHom prev c₁ (towerStepHom prev c₂ x) =
        towerStepHom prev (fun i ↦ c₁ i * c₂ i) x := by
  intro instR instA x
  have hcomp : (towerStepHom prev c₁).comp (towerStepHom prev c₂) =
      towerStepHom prev (fun i ↦ c₁ i * c₂ i) := by
    refine TauCeti.OreExtension.algHom_ext (fun a ↦ ?_) ?_
    · simp only [AlgHom.coe_comp, Function.comp_apply, towerStepHom_C, prev.scale_mul]
    · simp only [AlgHom.coe_comp, Function.comp_apply, towerStepHom_X, map_smul,
        smul_smul, Units.val_mul, mul_comm (c₁ (Fin.last n)) (c₂ (Fin.last n))]
  exact AlgHom.congr_fun hcomp x

private lemma towerStepHom_one {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ} (prev : OreTower k n (qInit q)) :
    let _ := prev.ring
    let _ := prev.algebra
    ∀ x : TauCeti.OreExtension (prev.scale (qLast q)).toAlgHom 0,
      towerStepHom prev (fun _ ↦ 1) x = x := by
  intro instR instA x
  have hid : towerStepHom prev (fun _ ↦ 1) = AlgHom.id k _ := by
    refine TauCeti.OreExtension.algHom_ext (fun a ↦ ?_) ?_
    · simp only [towerStepHom_C, prev.scale_one, AlgHom.id_apply]
    · simp only [towerStepHom_X, Units.val_one, one_smul, AlgHom.id_apply]
  exact AlgHom.congr_fun hid x

/-- Base `0`-step Ore tower for the empty matrix over `k`. -/
@[expose] def oreTowerZero (k : Type u) [CommRing k]
    (q : Matrix (Fin 0) (Fin 0) kˣ) : OreTower k 0 q where
  carrier := k
  ring := inferInstance
  algebra := inferInstance
  nontriv := fun h ↦ let _ := h; inferInstance
  domain := fun h ↦ let _ := h; inferInstance
  noeth := fun h ↦ let _ := h; inferInstance
  gen := Fin.elim0
  gen_rel := fun i ↦ i.elim0
  scale := fun _ ↦ AlgEquiv.refl
  scale_gen := fun _ i ↦ i.elim0
  scale_mul := fun _ _ _ ↦ rfl
  scale_one := fun _ ↦ rfl
  adjoin_eq_top := eq_top_iff.mpr fun x _ ↦ by
    rw [show x = algebraMap k k x from rfl]
    exact Subalgebra.algebraMap_mem _ x
  isIter := PaperLib.OreExtension.IsIteratedSurjOreExtension.refl

/-- Inductive `(n + 1)`-step Ore tower extending `prev` by `TauCeti.OreExtension`. -/
@[expose] def oreTowerStep {k : Type u} [CommRing k] {n : ℕ}
    (q : Matrix (Fin (n + 1)) (Fin (n + 1)) kˣ) (prev : OreTower k n (qInit q)) :
    OreTower k (n + 1) q :=
  let _ := prev.ring
  let _ := prev.algebra
  let σ₀ := prev.scale (qLast q)
  let O := TauCeti.OreExtension σ₀.toAlgHom 0
  let gen' : Fin (n + 1) → O :=
    Fin.lastCases TauCeti.OreExtension.X (fun i ↦ TauCeti.OreExtension.C (prev.gen i))
  { carrier := O
    ring := inferInstance
    algebra := inferInstance
    nontriv := fun h ↦
      let _ := prev.nontriv h
      inferInstance
    domain := fun h ↦
      let _ := prev.domain h
      TauCeti.OreExtension.isDomain σ₀.injective
    noeth := fun h ↦
      let _ := prev.noeth h
      PaperLib.OreExtension.isNoetherianRing σ₀.surjective
    gen := gen'
    gen_rel := fun i j hji ↦ by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (lt_irrefl _ hji).elim
        | cast j =>
          simp only [gen', Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [TauCeti.OreExtension.X_mul_C]
          change TauCeti.OreExtension.C (σ₀ (prev.gen j)) * TauCeti.OreExtension.X +
              TauCeti.OreExtension.C 0 = _
          rw [map_zero, add_zero]
          change TauCeti.OreExtension.C (prev.scale (qLast q) (prev.gen j)) *
              TauCeti.OreExtension.X = _
          rw [prev.scale_gen (qLast q) j, map_smul, smul_mul_assoc]
          rfl
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact (Fin.not_lt.mpr (Fin.le_last i.castSucc) hji).elim
        | cast j =>
          simp only [gen', Fin.lastCases_castSucc]
          rw [← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul,
            prev.gen_rel i j (Fin.castSucc_lt_castSucc_iff.mp hji), map_smul]
          rfl
    scale := fun c ↦ AlgEquiv.ofAlgHom (towerStepHom prev c) (towerStepHom prev c⁻¹)
      (TauCeti.OreExtension.algHom_ext (fun a ↦ by
        rw [AlgHom.coe_comp, Function.comp_apply, towerStepHom_C, towerStepHom_C, prev.scale_mul]
        have h1 : (fun i : Fin n ↦ c i.castSucc * c⁻¹ i.castSucc) = fun _ ↦ 1 :=
          funext fun i ↦ mul_inv_cancel (c i.castSucc)
        rw [h1, prev.scale_one]; rfl)
        (by
          rw [AlgHom.coe_comp, Function.comp_apply, towerStepHom_X, map_smul, towerStepHom_X,
            smul_smul, ← Units.val_mul, Pi.inv_apply, inv_mul_cancel, Units.val_one, one_smul]
          rfl))
      (TauCeti.OreExtension.algHom_ext (fun a ↦ by
        rw [AlgHom.coe_comp, Function.comp_apply, towerStepHom_C, towerStepHom_C, prev.scale_mul]
        have h1 : (fun i : Fin n ↦ c⁻¹ i.castSucc * c i.castSucc) = fun _ ↦ 1 :=
          funext fun i ↦ inv_mul_cancel (c i.castSucc)
        rw [h1, prev.scale_one]; rfl)
        (by
          rw [AlgHom.coe_comp, Function.comp_apply, towerStepHom_X, map_smul, towerStepHom_X,
            smul_smul, ← Units.val_mul, Pi.inv_apply, mul_inv_cancel, Units.val_one, one_smul]
          rfl))
    scale_gen := fun c i ↦ by
      induction i using Fin.lastCases with
      | last =>
        simp only [gen', Fin.lastCases_last, AlgEquiv.ofAlgHom_apply]
        exact towerStepHom_X prev c
      | cast i =>
        simp only [gen', Fin.lastCases_castSucc, AlgEquiv.ofAlgHom_apply]
        rw [towerStepHom_C, prev.scale_gen, map_smul]
    scale_mul := fun c₁ c₂ a ↦ by exact towerStepHom_mul prev c₁ c₂ a
    scale_one := fun a ↦ by exact towerStepHom_one prev a
    adjoin_eq_top := by
      rw [eq_top_iff]
      intro x hx
      clear hx
      let S : Subalgebra k O := Algebra.adjoin k (Set.range gen')
      have hC : ∀ a : prev.carrier, TauCeti.OreExtension.C a ∈ S := by
        intro a
        have ha : a ∈ Algebra.adjoin k (Set.range prev.gen) := by
          rw [prev.adjoin_eq_top]; trivial
        refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
            rw [← TauCeti.OreExtension.CAlgHom_eq_C, map_add]
            simp only [TauCeti.OreExtension.CAlgHom_eq_C]
            exact S.add_mem hy₁ hy₂)
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
            rw [← TauCeti.OreExtension.CAlgHom_eq_C, map_mul]
            simp only [TauCeti.OreExtension.CAlgHom_eq_C]
            exact S.mul_mem hy₁ hy₂) ha
        · obtain ⟨i, rfl⟩ := hy
          exact Algebra.subset_adjoin ⟨i.castSucc, by simp [gen']⟩
        · rw [← TauCeti.OreExtension.CAlgHom_eq_C, AlgHom.commutes]
          exact S.algebraMap_mem r
      have hX : (TauCeti.OreExtension.X : O) ∈ S :=
        Algebra.subset_adjoin ⟨Fin.last n, by simp [gen']⟩
      change x ∈ S
      induction x using TauCeti.OreExtension.induction_on_mul with
      | C a => exact hC a
      | X => exact hX
      | add x₁ x₂ h₁ h₂ => exact S.add_mem h₁ h₂
      | mul x₁ x₂ h₁ h₂ => exact S.mul_mem h₁ h₂
    isIter := prev.isIter.trans
      (PaperLib.OreExtension.IsIteratedSurjOreExtension.single σ₀.toAlgHom 0 σ₀.surjective) }

/-- Recursive construction of the `n`-step Ore tower for `q : Matrix (Fin n) (Fin n) kˣ`. -/
@[expose] def oreTower (k : Type u) [CommRing k] :
    ∀ (n : ℕ) (q : Matrix (Fin n) (Fin n) kˣ), OreTower k n q
  | 0, q => oreTowerZero k q
  | n + 1, q => oreTowerStep q (oreTower k n (qInit q))

private def towerLiftAux {k : Type u} [CommRing k] :
    ∀ {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ} {A : Type*} [Ring A] [Algebra k A]
      (f : Fin n → A),
      (∀ i j : Fin n, j < i → f i * f j = (q i j : k) • (f j * f i)) →
      let _ := (oreTower k n q).ring
      let _ := (oreTower k n q).algebra
      { φ : (oreTower k n q).carrier →ₐ[k] A //
        ∀ i : Fin n, φ ((oreTower k n q).gen i) = f i }
  | 0, _, _, _, _, _, _ => ⟨Algebra.ofId k _, fun i ↦ i.elim0⟩
  | n + 1, q, A, _, _, f, hf =>
    let prev := oreTower k n (qInit q)
    let _ := prev.ring
    let _ := prev.algebra
    let σ₀ := prev.scale (qLast q)
    let fInit : Fin n → A := fun i ↦ f i.castSucc
    let gRes := towerLiftAux fInit fun i j hji ↦
      hf i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hji)
    let gPrev : prev.carrier →ₐ[k] A := gRes.1
    let φ :=
      TauCeti.OreExtension.liftAlgHom gPrev (f (Fin.last n)) fun a ↦ by
        rw [show (0 : TauCeti.SigmaDerivation σ₀.toAlgHom) a = 0 from rfl, map_zero, add_zero]
        change f (Fin.last n) * gPrev a = gPrev (σ₀ a) * f (Fin.last n)
        have ha : a ∈ Algebra.adjoin k (Set.range prev.gen) := by
          rw [prev.adjoin_eq_top]; trivial
        refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by simp only [map_add, mul_add, add_mul, hy₁, hy₂])
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
            simp only [map_mul, ← mul_assoc, hy₁]
            simp only [mul_assoc, hy₂]) ha
        · obtain ⟨i, rfl⟩ := hy
          have hrel := hf (Fin.last n) i.castSucc (Fin.castSucc_lt_last i)
          have hg : gPrev (prev.gen i) = f i.castSucc := gRes.2 i
          change f (Fin.last n) * gPrev (prev.gen i) = gPrev (σ₀ (prev.gen i)) * f (Fin.last n)
          rw [show σ₀ (prev.gen i) = (qLast q i : k) • prev.gen i from prev.scale_gen (qLast q) i,
            map_smul, smul_mul_assoc, hg]
          exact hrel
        · rw [AlgEquiv.commutes, AlgHom.commutes]
          exact (Algebra.commutes r (f (Fin.last n))).symm
    ⟨φ, fun i ↦ by
      have hgen_last : (oreTower k (n + 1) q).gen (Fin.last n) =
          (TauCeti.OreExtension.X : TauCeti.OreExtension σ₀.toAlgHom 0) := by
        simp [oreTower, oreTowerStep]
      have hgen_cast : ∀ j : Fin n, (oreTower k (n + 1) q).gen j.castSucc =
          (TauCeti.OreExtension.C (prev.gen j) : TauCeti.OreExtension σ₀.toAlgHom 0) :=
        fun j ↦ by simp [oreTower, oreTowerStep]; rfl
      have hX : φ TauCeti.OreExtension.X = f (Fin.last n) :=
        TauCeti.OreExtension.liftAlgHom_X _ _ _
      have hC : ∀ a : prev.carrier, φ (TauCeti.OreExtension.C a) = gPrev a :=
        TauCeti.OreExtension.liftAlgHom_C _ _ _
      induction i using Fin.lastCases with
      | last =>
        rw [show ((oreTower k (n + 1) q).gen (Fin.last n) :
            TauCeti.OreExtension σ₀.toAlgHom 0) = TauCeti.OreExtension.X from hgen_last]
        exact hX
      | cast j =>
        rw [show ((oreTower k (n + 1) q).gen j.castSucc :
            TauCeti.OreExtension σ₀.toAlgHom 0) =
            TauCeti.OreExtension.C (prev.gen j) from hgen_cast j]
        exact (hC (prev.gen j)).trans (gRes.2 j)⟩

private def towerLift {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    {A : Type*} [Ring A] [Algebra k A] (f : Fin n → A)
    (hf : ∀ i j : Fin n, j < i → f i * f j = (q i j : k) • (f j * f i)) :
    let _ := (oreTower k n q).ring
    let _ := (oreTower k n q).algebra
    (oreTower k n q).carrier →ₐ[k] A :=
  (towerLiftAux f hf).1

private lemma towerLift_gen {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    {A : Type*} [Ring A] [Algebra k A] (f : Fin n → A)
    (hf : ∀ i j : Fin n, j < i → f i * f j = (q i j : k) • (f j * f i)) (i : Fin n) :
    let _ := (oreTower k n q).ring
    let _ := (oreTower k n q).algebra
    towerLift f hf ((oreTower k n q).gen i) = f i :=
  (towerLiftAux f hf).2 i

end Tower

/-- The **multiparameter quantum affine space** $\mathcal{O}_{\mathbf{q}}(k^n)$ over a
commutative ring `k` associated to an $n \times n$ matrix `q : Matrix (Fin n) (Fin n) kˣ`,
presented as an iterated surjective Ore extension over `k`. -/
structure QuantumAffineSpace (k : Type u) [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) : Type u where
  /-- Underlying element of the iterated Ore tower. -/
  raw : (oreTower k n q).carrier

namespace QuantumAffineSpace

section Instances

/-- Extensionality for `QuantumAffineSpace`. -/
@[ext]
theorem ext {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    {x y : QuantumAffineSpace k q} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; congr

/-- Underlying `Equiv` between `QuantumAffineSpace k q` and the iterated Ore tower. -/
@[expose] def equivTower (k : Type u) [CommRing k] {n : ℕ} (q : Matrix (Fin n) (Fin n) kˣ) :
    QuantumAffineSpace k q ≃ (oreTower k n q).carrier where
  toFun := QuantumAffineSpace.raw
  invFun := QuantumAffineSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instRing {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ} :
    Ring (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  (equivTower k q).ring

instance instAlgebra {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ} :
    Algebra k (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  { algebraMap :=
      { toFun := fun c ↦ ⟨algebraMap k (oreTower k n q).carrier c⟩
        map_one' := ext (map_one _)
        map_mul' := fun x y ↦ ext (map_mul _ x y)
        map_zero' := ext (map_zero _)
        map_add' := fun x y ↦ ext (map_add _ x y) }
    smul := fun c x ↦ ⟨c • x.raw⟩
    commutes' := fun c x ↦ ext (Algebra.commutes c x.raw)
    smul_def' := fun c x ↦ ext (Algebra.smul_def c x.raw) }

/-- Canonical `k`-algebra isomorphism between `QuantumAffineSpace k q` and the Ore tower. -/
@[expose] def towerAlgEquiv (k : Type u) [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) :
    @AlgEquiv k (QuantumAffineSpace k q) (oreTower k n q).carrier
      inferInstance inferInstance (oreTower k n q).ring.toSemiring
      inferInstance (oreTower k n q).algebra :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  { toEquiv := equivTower k q
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

instance instNontrivial {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    [Nontrivial k] : Nontrivial (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).nontriv inferInstance
  (equivTower k q).nontrivial

instance instIsDomain {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    [IsDomain k] : IsDomain (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  let _ := (oreTower k n q).domain inferInstance
  let e := (towerAlgEquiv k q).toRingEquiv
  have : NoZeroDivisors (QuantumAffineSpace k q) :=
    ⟨fun {a b} hab ↦ by
      have h0 : e a * e b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact Or.inl (e.injective (ha.trans (map_zero e).symm))
      · exact Or.inr (e.injective (hb.trans (map_zero e).symm))⟩
  NoZeroDivisors.to_isDomain _

instance instIsNoetherianRing {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    [IsNoetherianRing k] : IsNoetherianRing (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  let _ := (oreTower k n q).noeth inferInstance
  isNoetherianRing_of_ringEquiv _ (towerAlgEquiv k q).symm.toRingEquiv

/-- The multiparameter quantum affine space $\mathcal{O}_{\mathbf{q}}(k^n)$ is an `n`-step
surjective iterated Ore extension of `k`. -/
theorem isIteratedSurjOreExtension (k : Type u) [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) :
    PaperLib.OreExtension.IsIteratedSurjOreExtension k k n (QuantumAffineSpace k q) :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  (oreTower k n q).isIter.trans_algEquiv (towerAlgEquiv k q).symm

instance instOreSetNonZeroDivisors {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    [IsDomain k] [IsNoetherianRing k] :
    OreLocalization.OreSet (QuantumAffineSpace k q)⁰ :=
  oreSetOfIsNoetherianDomain

end Instances

section GeneratorsAndUniversal

variable {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}

/-- The `i`-th canonical generator $x_i$ of $\mathcal{O}_{\mathbf{q}}(k^n)$. -/
@[expose] def gen (i : Fin n) : QuantumAffineSpace k q := ⟨(oreTower k n q).gen i⟩

/-- Definitional characterization of `QuantumAffineSpace.gen`. -/
lemma gen_def (i : Fin n) : (gen i : QuantumAffineSpace k q) = ⟨(oreTower k n q).gen i⟩ := rfl

/-- Ordered skew commutation relation $x_i x_j = q_{ij} x_j x_i$ for $j < i$. -/
theorem gen_mul_gen_lt {i j : Fin n} (hji : j < i) :
    (gen i : QuantumAffineSpace k q) * gen j = (q i j : k) • (gen j * gen i) := by
  apply ext
  exact (oreTower k n q).gen_rel i j hji

/-- Full skew commutation relation $x_i x_j = q_{ij} x_j x_i$ for all `i, j` when `q` is a
multiparameter skew-symmetry matrix (`IsSkewParamMatrix q`). -/
theorem gen_mul_gen (hq : IsSkewParamMatrix q) (i j : Fin n) :
    (gen i : QuantumAffineSpace k q) * gen j = (q i j : k) • (gen j * gen i) := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact gen_mul_gen_lt hji
  · rw [hq.diag, Units.val_one, one_smul]
  · have h := congrArg (fun z : QuantumAffineSpace k q ↦ (q i j : k) • z) (gen_mul_gen_lt hij)
    rw [smul_smul, ← Units.val_mul, hq.mul_symm i j, Units.val_one, one_smul] at h
    exact h.symm

/-- The generators $x_0, \dots, x_{n-1}$ generate $\mathcal{O}_{\mathbf{q}}(k^n)$ as a
`k`-algebra. -/
theorem adjoin_gen_eq_top :
    Algebra.adjoin k (Set.range (gen (k := k) (q := q))) = ⊤ := by
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  let e := towerAlgEquiv k q
  rw [eq_top_iff]
  intro x _
  have hx : e x ∈ Algebra.adjoin k (Set.range (oreTower k n q).gen) := by
    rw [(oreTower k n q).adjoin_eq_top]; trivial
  have hx' : e.symm (e x) ∈ Algebra.adjoin k (Set.range (gen (k := k) (q := q))) := by
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ h₁ h₂) hx
    · obtain ⟨i, rfl⟩ := hy
      exact Algebra.subset_adjoin ⟨i, (e.symm_apply_eq.mpr rfl).symm⟩
    · rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ r
  simpa using hx'

/-- Any two `k`-algebra homomorphisms out of $\mathcal{O}_{\mathbf{q}}(k^n)$ agreeing on the
generators `gen i` are equal. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {f g : QuantumAffineSpace k q →ₐ[k] A} (h : ∀ i : Fin n, f (gen i) = g (gen i)) : f = g := by
  ext x
  have hx : x ∈ Algebra.adjoin k (Set.range (gen (k := k) (q := q))) := by
    rw [adjoin_gen_eq_top]; trivial
  refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_mul, map_mul, h₁, h₂]) hx
  · obtain ⟨i, rfl⟩ := hy
    exact h i
  · rw [AlgHom.commutes, AlgHom.commutes]

/-- Universal property of $\mathcal{O}_{\mathbf{q}}(k^n)$: any family `f : Fin n → A`
satisfying $f_i f_j = q_{ij} f_j f_i$ for $j < i$ extends uniquely to a `k`-algebra
homomorphism $\mathcal{O}_{\mathbf{q}}(k^n) \to_k A$. -/
def liftAlgHom {A : Type*} [Ring A] [Algebra k A] (f : Fin n → A)
    (hf : ∀ i j : Fin n, j < i → f i * f j = (q i j : k) • (f j * f i)) :
    QuantumAffineSpace k q →ₐ[k] A :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  (towerLift f hf).comp (towerAlgEquiv k q).toAlgHom

@[simp]
theorem liftAlgHom_gen {A : Type*} [Ring A] [Algebra k A] (f : Fin n → A)
    (hf : ∀ i j : Fin n, j < i → f i * f j = (q i j : k) • (f j * f i)) (i : Fin n) :
    liftAlgHom (q := q) f hf (gen i) = f i := by
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  rw [liftAlgHom, AlgHom.comp_apply]
  change towerLift f hf (towerAlgEquiv k q (gen i)) = f i
  have h0 : towerAlgEquiv k q (gen i : QuantumAffineSpace k q) = (oreTower k n q).gen i := rfl
  rw [h0]
  exact towerLift_gen f hf i

/-- Diagonal scaling `k`-algebra automorphism of $\mathcal{O}_{\mathbf{q}}(k^n)$ scaling
`gen i` by `c i`. -/
def scaleAlgEquiv (c : Fin n → kˣ) :
    QuantumAffineSpace k q ≃ₐ[k] QuantumAffineSpace k q :=
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  (towerAlgEquiv k q).trans (((oreTower k n q).scale c).trans (towerAlgEquiv k q).symm)

@[simp]
theorem scaleAlgEquiv_gen (c : Fin n → kˣ) (i : Fin n) :
    scaleAlgEquiv c (gen i) = (c i : k) • (gen i : QuantumAffineSpace k q) := by
  let _ := (oreTower k n q).ring
  let _ := (oreTower k n q).algebra
  apply ext
  rw [scaleAlgEquiv]
  change ((towerAlgEquiv k q).symm ((oreTower k n q).scale c
    (towerAlgEquiv k q (gen i)))).raw = ((c i : k) • (gen i : QuantumAffineSpace k q)).raw
  have h0 : towerAlgEquiv k q (gen i : QuantumAffineSpace k q) = (oreTower k n q).gen i := rfl
  rw [h0, (oreTower k n q).scale_gen]
  rfl

end GeneratorsAndUniversal

section EnvelopingAndRootsOfUnity

/-- Over any field `k`, the enveloping algebra $Q(\mathcal{O}_{\mathbf{q}}(k^n)) \otimes_k
Q(\mathcal{O}_{\mathbf{q}}(k^n))^{\mathrm{op}}$ is left Noetherian. -/
theorem isNoetherianRing_enveloping_goldieQuotient {k : Type u} [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) kˣ) :
    IsNoetherianRing (GoldieQuotient (QuantumAffineSpace k q) ⊗[k]
      (GoldieQuotient (QuantumAffineSpace k q))ᵐᵒᵖ) :=
  (isIteratedSurjOreExtension k q).isNoetherianRing_enveloping_goldieQuotient

theorem gen_pow_mul_gen {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    (hq : IsSkewParamMatrix q) (i j : Fin n) (m : ℕ) :
    (gen i : QuantumAffineSpace k q) ^ m * gen j =
      ((q i j ^ m : kˣ) : k) • (gen j * gen i ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, gen_mul_gen hq i j,
      smul_mul_assoc, smul_smul, ← Units.val_mul, ← pow_succ, mul_assoc]

theorem gen_pow_mem_center {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    (hq : IsSkewParamMatrix q) (i : Fin n) (r : ℕ) (hr : ∀ j : Fin n, q i j ^ r = 1) :
    (gen i : QuantumAffineSpace k q) ^ r ∈ Subalgebra.center k (QuantumAffineSpace k q) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  have hy : y ∈ Algebra.adjoin k (Set.range (gen (k := k) (q := q))) := by
    rw [adjoin_gen_eq_top]; trivial
  refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun c ↦ ?_)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by
      rw [mul_assoc z₁ z₂ _, h₂, ← mul_assoc z₁ _ z₂, h₁, mul_assoc]) hy
  · obtain ⟨j, rfl⟩ := hz
    have hcomm := gen_pow_mul_gen hq i j r
    rw [hr j, Units.val_one, one_smul] at hcomm
    exact hcomm.symm
  · exact Algebra.commutes (A := QuantumAffineSpace k q) c (gen i ^ r)

private lemma list_foldr_congr {α β : Type*} {f g : α → β → β} {L : List α} {b : β}
    (h : ∀ x ∈ L, ∀ acc, f x acc = g x acc) : L.foldr f b = L.foldr g b := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx acc ↦ h x (List.mem_cons_of_mem a hx) acc, h a List.mem_cons_self _]

private def orderedMonom {k : Type u} [CommRing k] {n : ℕ} {q : Matrix (Fin n) (Fin n) kˣ}
    (e : Fin n → ℕ) : QuantumAffineSpace k q :=
  (List.finRange n).foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ e i * acc) 1

private lemma mul_orderedMonom {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (hq : IsSkewParamMatrix q) (L : List (Fin n))
    (hL : L.Nodup) {j : Fin n} (hjL : j ∈ L) (e : Fin n → ℕ) :
    ∃ (u : kˣ),
      (gen j : QuantumAffineSpace k q) *
          L.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ e i * acc) 1 =
        (u : k) •
          (L.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^
            (if i = j then e j + 1 else e i) * acc) 1) := by
  induction L with
  | nil => exact (List.not_mem_nil hjL).elim
  | cons a t ih =>
    simp only [List.Nodup, List.pairwise_cons] at hL
    simp only [List.foldr_cons]
    by_cases haj : a = j
    · subst haj
      have heq : t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^
          (if i = a then e a + 1 else e i) * acc) 1 =
          t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ e i * acc) 1 :=
        list_foldr_congr fun i hi _ ↦ by
          rw [ite_eq_right_iff.mpr fun hia ↦ absurd hia.symm (hL.1 i hi)]
      refine ⟨1, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), heq, ← mul_assoc, ← pow_succ',
        Units.val_one, one_smul]
    · have hj_t : j ∈ t := (List.mem_cons.mp hjL).resolve_left (fun h ↦ haj h.symm)
      obtain ⟨u, hu⟩ := ih hL.2 hj_t
      have hswap : (gen j : QuantumAffineSpace k q) * gen a ^ e a =
          ((q j a ^ e a : kˣ) : k) • (gen a ^ e a * gen j) := by
        have h := gen_pow_mul_gen hq a j (e a)
        have h' := congrArg (fun x : QuantumAffineSpace k q ↦ ((q j a ^ e a : kˣ) : k) • x) h
        rw [smul_smul, ← Units.val_mul, ← mul_pow, hq.mul_symm j a, one_pow,
          Units.val_one, one_smul] at h'
        exact h'.symm
      refine ⟨q j a ^ e a * u, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haj), ← mul_assoc, hswap, smul_mul_assoc,
        mul_assoc, hu, mul_smul_comm, smul_smul, Units.val_mul]

/-- If `q` is a skew-symmetry matrix whose entries all have finite multiplicative order dividing
`r > 0`, then $\mathcal{O}_{\mathbf{q}}(k^n)$ is a finitely generated module over its center. -/
theorem moduleFinite_center_of_pow_eq_one {k : Type u} [CommRing k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (hq : IsSkewParamMatrix q)
    (hr : ∃ r : ℕ, 0 < r ∧ ∀ i j : Fin n, q i j ^ r = 1) :
    Module.Finite (Subalgebra.center k (QuantumAffineSpace k q)) (QuantumAffineSpace k q) := by
  classical
  obtain ⟨r, hr_pos, hr_pow⟩ := hr
  let Z₀ := Subalgebra.center k (QuantumAffineSpace k q)
  have hgen_pow_mem : ∀ i : Fin n, (gen i : QuantumAffineSpace k q) ^ r ∈ Z₀ :=
    fun i ↦ gen_pow_mem_center hq i r fun j ↦ hr_pow i j
  let S : Finset (QuantumAffineSpace k q) :=
    Finset.univ.image fun f : Fin n → Fin r ↦ orderedMonom (fun i ↦ (f i).1)
  let M : Submodule Z₀ (QuantumAffineSpace k q) := Submodule.span Z₀ (S : Set _)
  have h1_mem : (1 : QuantumAffineSpace k q) ∈ M := by
    let f0 : Fin n → Fin r := fun _ ↦ ⟨0, hr_pos⟩
    have h1_eq : orderedMonom (k := k) (q := q) (fun i ↦ (f0 i).1) = 1 := by
      simp only [orderedMonom, f0]
      induction List.finRange n with
      | nil => rfl
      | cons a t _ => simp
    rw [← h1_eq]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨f0, Finset.mem_univ _, rfl⟩)
  have hmul_gen : ∀ (j : Fin n) (m : QuantumAffineSpace k q), m ∈ M →
      (gen j : QuantumAffineSpace k q) * m ∈ M := by
    intro j m hm
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by
        rw [show (gen j : QuantumAffineSpace k q) * (c • x) = c • (gen j * x) by
          change gen j * (c.1 * x) = c.1 * (gen j * x)
          rw [← mul_assoc, Subalgebra.mem_center_iff.mp c.2 (gen j), mul_assoc]]
        exact M.smul_mem c hx) hm
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu⟩ := mul_orderedMonom hq (List.finRange n) (List.nodup_finRange n)
      (List.mem_finRange j) (fun i ↦ (f i).1)
    change (gen j : QuantumAffineSpace k q) * orderedMonom (fun i ↦ (f i).1) = _ at hu
    rw [hu]
    have hsmul : ∀ (a : k) (y : QuantumAffineSpace k q), y ∈ M → a • y ∈ M := fun a y hy ↦ by
      rw [Algebra.smul_def, show algebraMap k (QuantumAffineSpace k q) a * y =
        (algebraMap k Z₀ a) • y from rfl]
      exact M.smul_mem _ hy
    refine hsmul (u : k) _ ?_
    by_cases hj : (f j).1 + 1 < r
    · let f' : Fin n → Fin r := fun i ↦ if hij : i = j then ⟨(f j).1 + 1, hj⟩ else f i
      have hfold_eq : (List.finRange n).foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^
            (if i = j then (f j).1 + 1 else (f i).1) * acc) 1 =
          orderedMonom (fun i ↦ (f' i).1) :=
        list_foldr_congr fun i _ _ ↦ by
          by_cases hij : i = j <;> simp [f', hij]
      rw [hfold_eq]
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨f', Finset.mem_univ _, rfl⟩)
    · have hj_eq : (f j).1 + 1 = r := by have := (f j).2; omega
      let f' : Fin n → Fin r := fun i ↦ if i = j then ⟨0, hr_pos⟩ else f i
      have hfold : ∀ (L : List (Fin n)), L.Nodup →
          L.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^
            (if i = j then (f j).1 + 1 else (f i).1) * acc) 1 =
          (if j ∈ L then (gen j : QuantumAffineSpace k q) ^ r else 1) *
            L.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ (f' i).1 * acc) 1 := by
        intro L hLn
        induction L with
        | nil => simp
        | cons a t iht =>
          simp only [List.Nodup, List.pairwise_cons] at hLn
          simp only [List.foldr_cons, List.mem_cons]
          by_cases haj : a = j
          · subst haj
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
            have hf'a : (f' a).1 = 0 := by simp [f']
            have hf't : t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ (f' i).1 * acc) 1 =
                t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ (f i).1 * acc) 1 :=
              list_foldr_congr fun i hi _ ↦ by
                have hia : i ≠ a := fun h ↦ hLn.1 i hi (h ▸ rfl)
                simp [f', hia]
            have heqt : t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^
                (if i = a then (f a).1 + 1 else (f i).1) * acc) 1 =
                t.foldr (fun i acc ↦ (gen i : QuantumAffineSpace k q) ^ (f i).1 * acc) 1 :=
              list_foldr_congr fun i hi _ ↦ by
                have hia : i ≠ a := fun h ↦ hLn.1 i hi (h ▸ rfl)
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hia)]
            rw [heqt, hf't, hf'a, pow_zero, one_mul, hj_eq]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haj), iht hLn.2]
            have hf'a : (f' a).1 = (f a).1 := by simp [f', haj]
            rw [hf'a]
            by_cases hjt : j ∈ t
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjt h),
                ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hjt) h),
                ← mul_assoc, ← mul_assoc,
                Subalgebra.mem_center_iff.mp (hgen_pow_mem j) (gen a ^ (f a).1)]
            · have hja : ¬(j = a ∨ j ∈ t) := fun h ↦ h.elim (fun ha ↦ haj ha.symm) hjt
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjt),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hja), one_mul, one_mul]
      rw [hfold (List.finRange n) (List.nodup_finRange n),
        ite_eq_left_iff.mpr (fun h ↦ absurd (List.mem_finRange j) h)]
      let z : Z₀ := ⟨gen j ^ r, hgen_pow_mem j⟩
      change z • orderedMonom (fun i ↦ (f' i).1) ∈ M
      exact M.smul_mem z (Submodule.subset_span (Finset.mem_image.mpr ⟨f', Finset.mem_univ _, rfl⟩))
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let T : Subalgebra k (QuantumAffineSpace k q) :=
      { carrier := { a | ∀ m ∈ M, a * m ∈ M }
        mul_mem' := fun {a b} ha hb m hm ↦ by rw [mul_assoc]; exact ha _ (hb m hm)
        one_mem' := fun m hm ↦ by simpa using hm
        add_mem' := fun {a b} ha hb m hm ↦ by rw [add_mul]; exact M.add_mem (ha m hm) (hb m hm)
        zero_mem' := fun m _ ↦ by simp
        algebraMap_mem' := fun c m hm ↦ by
          rw [show algebraMap k (QuantumAffineSpace k q) c * m = (algebraMap k Z₀ c) • m from rfl]
          exact M.smul_mem _ hm }
    have hT : Algebra.adjoin k (Set.range (gen (k := k) (q := q))) ≤ T :=
      Algebra.adjoin_le fun y ⟨j, hj⟩ m hm ↦ hj ▸ hmul_gen j m hm
    have hxT : x ∈ T := hT (by rw [adjoin_gen_eq_top]; trivial)
    simpa using hxT 1 h1_mem
  exact ⟨⟨S, hM_top⟩⟩

private lemma moduleFinite_center_goldieQuotient_of_moduleFinite_center
    {k R : Type*} [Field k] [Ring R] [IsDomain R] [Algebra k R] [OreLocalization.OreSet R⁰]
    (hfin : Module.Finite (Subalgebra.center k R) R) :
    Module.Finite (Subalgebra.center k (GoldieQuotient R)) (GoldieQuotient R) := by
  classical
  let Z₀ := Subalgebra.center k R
  let Z := Subalgebra.center k (GoldieQuotient R)
  let ι : R →ₐ[k] GoldieQuotient R := GoldieQuotient.numeratorAlgHom
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨⟨S.image ι, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
  refine OreLocalization.ind (fun a d ↦ ?_) q
  have hd_ne : (d : R) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hint : IsIntegral Z₀ (d : R) := IsIntegral.of_finite Z₀ (d : R)
  obtain ⟨P, hP_monic, hP_eval⟩ := hint
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  let m := P.natTrailingDegree
  have hm_le : m ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  have hcm_ne : P.coeff m ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hP_ne
  let u : R := -(∑ i ∈ Finset.Ico (m + 1) (P.natDegree + 1),
    (P.coeff i : R) * (d : R) ^ (i - m - 1))
  have hsum : (d : R) ^ m * ((P.coeff m : R) + (-u) * (d : R)) = 0 := by
    have hsplit : Polynomial.eval₂ (algebraMap Z₀ R) (d : R) P =
        ∑ i ∈ Finset.Ico m (P.natDegree + 1), (P.coeff i : R) * (d : R) ^ i := by
      rw [Polynomial.eval₂_eq_sum_range]
      change ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : R) * (d : R) ^ i = _
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ (P.coeff i : R) * (d : R) ^ i)
        (Nat.le_succ_of_le hm_le)]
      have h0 : ∑ i ∈ Finset.range m, (P.coeff i : R) * (d : R) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 : P.coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hi)
          simp [hi0]
      rw [h0, zero_add]
    rw [← hP_eval, hsplit, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_succ hm_le)]
    have hrest : ∑ i ∈ Finset.Ico (m + 1) (P.natDegree + 1), (P.coeff i : R) * (d : R) ^ i =
        (d : R) ^ m * ((-u) * (d : R)) := by
      simp only [u, neg_neg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_gt : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hc_comm : (d : R) ^ m * ((P.coeff i : R) * (d : R) ^ (i - m - 1) * (d : R)) =
          (P.coeff i : R) * ((d : R) ^ m * (d : R) ^ (i - m - 1) * (d : R)) := by
        rw [← mul_assoc ((d : R) ^ m), ← mul_assoc ((d : R) ^ m),
          Subalgebra.mem_center_iff.mp (P.coeff i).2 ((d : R) ^ m),
          mul_assoc ((P.coeff i : R)), mul_assoc ((P.coeff i : R))]
      rw [hc_comm, ← pow_add, ← pow_succ, show m + (i - m - 1) + 1 = i by omega]
    rw [hrest, ← Subalgebra.mem_center_iff.mp (P.coeff m).2 ((d : R) ^ m), ← mul_add]
  have hdm_ne : (d : R) ^ m ≠ 0 := pow_ne_zero m hd_ne
  have hud : u * (d : R) = (P.coeff m : R) := by
    have h0 := (mul_eq_zero.mp hsum).resolve_left hdm_ne
    rw [neg_mul] at h0
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)).symm
  let z₀ : Z₀ := P.coeff m
  have hz₀_ne : (z₀ : R) ≠ 0 := fun h0 ↦ hcm_ne (Subtype.ext h0)
  have hιz_ne : ι (z₀ : R) ≠ 0 :=
    (GoldieQuotient.numeratorRingHom_eq_zero_iff (R := R)).not.mpr hz₀_ne
  have hq_eq : (a /ₒ d : GoldieQuotient R) = (ι (z₀ : R))⁻¹ * ι (u * a) := by
    have hzd : ι (z₀ : R) * (a /ₒ d : GoldieQuotient R) = ι (u * a) := by
      change OreLocalization.numeratorRingHom (z₀ : R) * (a /ₒ d) =
        OreLocalization.numeratorRingHom (u * a)
      rw [← hud, map_mul, mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv, ← map_mul]
    rw [← hzd, inv_mul_cancel_left₀ hιz_ne]
  have hua_mem : u * a ∈ Submodule.span Z₀ (S : Set R) := by
    rw [hS]; trivial
  have hιz_center : (ι (z₀ : R))⁻¹ ∈ Z := Subalgebra.mem_center_iff.mpr <|
    Subring.mem_center_iff.mp <| GoldieQuotient.inv_mem_center <|
    GoldieQuotient.numeratorRingHom_mem_center <|
    Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp z₀.2)
  rw [hq_eq]
  have hmul_span : ∀ x : R, x ∈ Submodule.span Z₀ (S : Set R) →
      (ι (z₀ : R))⁻¹ * ι x ∈ Submodule.span Z ((S.image ι : Finset _) : Set _) := by
    intro x hx
    refine Submodule.span_induction (fun s hs ↦ ?_) (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c y _ hy ↦ ?_) hx
    · let γ : Z := ⟨(ι (z₀ : R))⁻¹, hιz_center⟩
      change γ • ι s ∈ _
      exact Submodule.smul_mem _ γ
        (Submodule.subset_span (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    · have hιc_center : ι (c : R) ∈ Z := Subalgebra.mem_center_iff.mpr <|
        Subring.mem_center_iff.mp <| GoldieQuotient.numeratorRingHom_mem_center <|
        Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp c.2)
      let γc : Z := ⟨ι (c : R), hιc_center⟩
      rw [show (ι (z₀ : R))⁻¹ * ι (c • y) = γc • ((ι (z₀ : R))⁻¹ * ι y) by
        change (ι (z₀ : R))⁻¹ * ι ((c : R) * y) = ι (c : R) * ((ι (z₀ : R))⁻¹ * ι y)
        rw [map_mul, ← mul_assoc, Subalgebra.mem_center_iff.mp hιc_center ((ι (z₀ : R))⁻¹),
          mul_assoc]]
      exact Submodule.smul_mem _ γc hy
  exact hmul_span (u * a) hua_mem

/-- If `q` is a skew-symmetry matrix over a field `k` whose entries all have finite order
dividing some `r > 0`, then $Q(\mathcal{O}_{\mathbf{q}}(k^n))$ is finite-dimensional over its
center. -/
theorem moduleFinite_center_goldieQuotient_of_pow_eq_one {k : Type u} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) kˣ} (hq : IsSkewParamMatrix q)
    (hr : ∃ r : ℕ, 0 < r ∧ ∀ i j : Fin n, q i j ^ r = 1) :
    Module.Finite (Subalgebra.center k (GoldieQuotient (QuantumAffineSpace k q)))
      (GoldieQuotient (QuantumAffineSpace k q)) :=
  moduleFinite_center_goldieQuotient_of_moduleFinite_center
    (moduleFinite_center_of_pow_eq_one hq hr)

end EnvelopingAndRootsOfUnity

section Witnesses

/-- Noncommutative witness: for `n = 2` over `ℚ` with parameter `q₀₁ = 2`, the quantum affine
space generators satisfy `gen 1 * gen 0 ≠ gen 0 * gen 1`. -/
theorem exists_noncomm_quantumAffineSpace :
    ∃ (q : Matrix (Fin 2) (Fin 2) ℚˣ),
      IsSkewParamMatrix q ∧
        (QuantumAffineSpace.gen (k := ℚ) (q := q) 1) * QuantumAffineSpace.gen 0 ≠
          QuantumAffineSpace.gen 0 * QuantumAffineSpace.gen 1 := by
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let q : Matrix (Fin 2) (Fin 2) ℚˣ := ![![1, u2], ![u2⁻¹, 1]]
  have hq : IsSkewParamMatrix q := ⟨fun i ↦ by fin_cases i <;> rfl, fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [q]⟩
  refine ⟨q, hq, fun heq ↦ ?_⟩
  have hrel := QuantumAffineSpace.gen_mul_gen hq 1 0
  rw [heq] at hrel
  have hdiff : ((q 1 0 : ℚ) - 1) •
      (QuantumAffineSpace.gen (k := ℚ) (q := q) 0 * QuantumAffineSpace.gen 1) = 0 := by
    rw [sub_smul, one_smul, ← hrel, sub_self]
  have hq10 : (q 1 0 : ℚ) - 1 ≠ 0 := by
    have : (q 1 0 : ℚ) = 2⁻¹ := by simp [q, u2]
    rw [this]; norm_num
  have h0 : (QuantumAffineSpace.gen (k := ℚ) (q := q) 0 * QuantumAffineSpace.gen 1) = 0 :=
    (smul_eq_zero.mp hdiff).resolve_left hq10
  let φ₀ : QuantumAffineSpace ℚ q →ₐ[ℚ] ℚ :=
    QuantumAffineSpace.liftAlgHom ![1, 0] fun i j hji ↦ by
      fin_cases i <;> fin_cases j <;> simp at hji ⊢
  let φ₁ : QuantumAffineSpace ℚ q →ₐ[ℚ] ℚ :=
    QuantumAffineSpace.liftAlgHom ![0, 1] fun i j hji ↦ by
      fin_cases i <;> fin_cases j <;> simp at hji ⊢
  have hne0 : (QuantumAffineSpace.gen (k := ℚ) (q := q) 0) ≠ 0 := fun h ↦ by
    have := congrArg φ₀ h
    simp [φ₀] at this
  have hne1 : (QuantumAffineSpace.gen (k := ℚ) (q := q) 1) ≠ 0 := fun h ↦ by
    have := congrArg φ₁ h
    simp [φ₁] at this
  exact mul_ne_zero hne0 hne1 h0

end Witnesses

end QuantumAffineSpace

end QuantumGroup
