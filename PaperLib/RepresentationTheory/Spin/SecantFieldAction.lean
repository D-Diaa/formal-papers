module

public import PaperLib.RepresentationTheory.Spin.PureSpinor
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Reversed Spin Representations, Stabilizers, and Quadratic Field Actions

This module develops two algebraic constructions extending the Cartan–Chevalley pure-spinor
framework:

1. **Reversed spin representation** (`TauCeti.SpinPolarizationData.spinRepDagger`): conjugating
   `spinRep Q P` by exterior reversal `CliffordAlgebra.reverse` yields the dual/reversed spin
   representation preserving both half-spin summands when `P.line = ⊥`.
2. **Spinor-subspace stabilizers** (`TauCeti.SpinPolarizationData.spinSubspaceStabilizer`): the
   subgroup of `spinGroup Q` fixing a spinor subspace `S` pointwise preserves the null spaces of
   all spinors in `S` and leaves every reversed tensor square `s₁ ⊗ₜ reverse s₂` (`s₁, s₂ ∈ S`)
   invariant under `spinRep ⊗ spinRepDagger`.
3. **Quadratic-conjugate isotropic decompositions and similarity field actions**
   (`QuadraticMap.baseChangeConj`, `QuadraticMap.secantActionK`, `QuadraticMap.secantFieldAction`):
   given a field extension `F → K` with an order-`2` `F`-automorphism `σ` whose fixed field is `F`,
   and complementary `σ`-conjugate totally isotropic subspaces `W₁, W₂ ≤ K ⊗[F] V`, the `K`-linear
   operator acting by `k` on `W₁` and `σ k` on `W₂` descends to an `F`-algebra homomorphism
   `K →ₐ[F] Module.End F V` acting by similarities with multiplier `involutionNorm` and commuting
   with every endomorphism whose base change preserves `W₁` and `W₂`.

## Main declarations

- `TauCeti.SpinPolarizationData.spinRepDagger`,
  `TauCeti.SpinPolarizationData.spinRepDagger_reverse`,
  `TauCeti.SpinPolarizationData.spinRepDagger_mem_spinPlus`,
  `TauCeti.SpinPolarizationData.spinRepDagger_mem_spinMinus`
- `TauCeti.SpinPolarizationData.spinSubspaceStabilizer`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_map_eq_of_mem_spinSubspaceStabilizer`,
  `TauCeti.SpinPolarizationData.tensorMap_spinRep_spinRepDagger_of_mem_spinSubspaceStabilizer`
- `QuadraticMap.baseChangeConj`, `QuadraticMap.involutionNorm`, `QuadraticMap.secantActionK`,
  `QuadraticMap.secantFieldAction`, `QuadraticMap.secantFieldAction_baseChange_eq`,
  `QuadraticMap.secantFieldAction_injective`, `QuadraticMap.polarBilin_secantFieldAction`,
  `QuadraticMap.secantFieldAction_quadraticForm`,
  `QuadraticMap.commute_secantFieldAction_of_map_le`
-/

public section

open CliffordAlgebra Module TensorProduct

/-! ### 1. Reversed Spin Representation and Subspace Stabilizers -/

namespace TauCeti.SpinPolarizationData

section SpinRepDagger

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- The **reversed (dual) spin representation** `m†_g = reverse ∘ spinRep Q P g ∘ reverse` on
`ExteriorAlgebra K P.W`, obtained by conjugating `spinRep Q P` by Clifford reversal. -/
noncomputable def spinRepDagger :
    Representation K (spinGroup Q) (ExteriorAlgebra K P.W) where
  toFun g :=
    (reverse (Q := (0 : QuadraticForm K P.W))).comp
      ((spinRep Q P g).comp (reverse (Q := (0 : QuadraticForm K P.W))))
  map_one' := by
    ext s
    simp [reverse_reverse]
  map_mul' g h := by
    ext s
    simp [reverse_reverse]

/-- Defining composition formula for `TauCeti.SpinPolarizationData.spinRepDagger`. -/
theorem spinRepDagger_def (g : spinGroup Q) :
    P.spinRepDagger g =
      (reverse (Q := (0 : QuadraticForm K P.W))).comp
        ((spinRep Q P g).comp (reverse (Q := (0 : QuadraticForm K P.W)))) := by
  rfl

/-- Evaluation formula `P.spinRepDagger g s = reverse (spinRep Q P g (reverse s))`. -/
@[simp, grind =]
theorem spinRepDagger_apply (g : spinGroup Q) (s : ExteriorAlgebra K P.W) :
    P.spinRepDagger g s =
      reverse (Q := (0 : QuadraticForm K P.W))
        (spinRep Q P g (reverse (Q := (0 : QuadraticForm K P.W)) s)) := by
  rfl

/-- Intertwining of `spinRepDagger` and `spinRep` via `CliffordAlgebra.reverse`. -/
@[grind =]
theorem spinRepDagger_reverse (g : spinGroup Q) (s : ExteriorAlgebra K P.W) :
    P.spinRepDagger g (reverse (Q := (0 : QuadraticForm K P.W)) s) =
      reverse (Q := (0 : QuadraticForm K P.W)) (spinRep Q P g s) := by
  rw [spinRepDagger_apply, reverse_reverse]

/-- When `P.line = ⊥`, `spinRepDagger` preserves the even half-spin summand `spinPlus Q P`. -/
theorem spinRepDagger_mem_spinPlus (hline : P.line = ⊥) (g : spinGroup Q)
    {s : ExteriorAlgebra K P.W} (hs : s ∈ spinPlus Q P) :
    P.spinRepDagger g s ∈ spinPlus Q P := by
  rw [spinRepDagger_apply, TauCeti.mem_spinPlus, reverse_mem_evenOdd_iff]
  rw [TauCeti.mem_spinPlus] at hs
  have hrev : reverse (Q := (0 : QuadraticForm K P.W)) s ∈ spinPlus Q P := by
    rwa [TauCeti.mem_spinPlus, reverse_mem_evenOdd_iff]
  have hinv := TauCeti.spinPlus_invariant (Q := Q) P hline g ⟨_, hrev, rfl⟩
  rwa [TauCeti.mem_spinPlus] at hinv

/-- When `P.line = ⊥`, `spinRepDagger` preserves the odd half-spin summand `spinMinus Q P`. -/
theorem spinRepDagger_mem_spinMinus (hline : P.line = ⊥) (g : spinGroup Q)
    {s : ExteriorAlgebra K P.W} (hs : s ∈ spinMinus Q P) :
    P.spinRepDagger g s ∈ spinMinus Q P := by
  rw [spinRepDagger_apply, TauCeti.mem_spinMinus, reverse_mem_evenOdd_iff]
  rw [TauCeti.mem_spinMinus] at hs
  have hrev : reverse (Q := (0 : QuadraticForm K P.W)) s ∈ spinMinus Q P := by
    rwa [TauCeti.mem_spinMinus, reverse_mem_evenOdd_iff]
  have hinv := TauCeti.spinMinus_invariant (Q := Q) P hline g ⟨_, hrev, rfl⟩
  rwa [TauCeti.mem_spinMinus] at hinv

/-- The **pointwise stabilizer** `Spin(Q)_S ≤ spinGroup Q` of a spinor subspace
`S : Submodule K (ExteriorAlgebra K P.W)` under `spinRep Q P`. -/
noncomputable def spinSubspaceStabilizer (S : Submodule K (ExteriorAlgebra K P.W)) :
    Subgroup (spinGroup Q) where
  carrier := {g | ∀ s ∈ S, spinRep Q P g s = s}
  one_mem' s _ := by simp
  mul_mem' {g h} hg hh s hs := by
    rw [map_mul, mul_apply_eq_comp, hh s hs, hg s hs]
  inv_mem' {g} hg s hs := by
    calc
      spinRep Q P g⁻¹ s = spinRep Q P g⁻¹ (spinRep Q P g s) := by rw [hg s hs]
      _ = spinRep Q P (g⁻¹ * g) s := by rw [map_mul, mul_apply_eq_comp]
      _ = s := by simp

/-- Carrier formula for `TauCeti.SpinPolarizationData.spinSubspaceStabilizer`. -/
theorem spinSubspaceStabilizer_def (S : Submodule K (ExteriorAlgebra K P.W)) :
    (P.spinSubspaceStabilizer S : Set (spinGroup Q)) =
      {g | ∀ s ∈ S, spinRep Q P g s = s} := by
  rfl

/-- Membership criterion for `TauCeti.SpinPolarizationData.spinSubspaceStabilizer`. -/
@[simp, grind =]
theorem mem_spinSubspaceStabilizer_iff {S : Submodule K (ExteriorAlgebra K P.W)}
    {g : spinGroup Q} :
    g ∈ P.spinSubspaceStabilizer S ↔ ∀ s ∈ S, spinRep Q P g s = s :=
  Iff.rfl

/-- Antitone monotonicity of `spinSubspaceStabilizer` in the spinor subspace. -/
theorem spinSubspaceStabilizer_anti {S₁ S₂ : Submodule K (ExteriorAlgebra K P.W)}
    (h : S₁ ≤ S₂) : P.spinSubspaceStabilizer S₂ ≤ P.spinSubspaceStabilizer S₁ :=
  fun _ hg s hs ↦ hg s (h hs)

/-- The stabilizer of the zero subspace is the entire spin group. -/
@[simp]
theorem spinSubspaceStabilizer_bot : P.spinSubspaceStabilizer ⊥ = ⊤ := by
  ext g
  simp

/-- **Null-space invariance under `spinSubspaceStabilizer`**: every element `g` fixing `S`
pointwise preserves the spinor null space `P.spinorNullSpace s` for every `s ∈ S`. -/
theorem spinorNullSpace_map_eq_of_mem_spinSubspaceStabilizer [Invertible (2 : K)]
    {S : Submodule K (ExteriorAlgebra K P.W)} {g : spinGroup Q}
    (hg : g ∈ P.spinSubspaceStabilizer S) {s : ExteriorAlgebra K P.W} (hs : s ∈ S) :
    (P.spinorNullSpace s).map (spinVectorAction Q g).toLinearMap = P.spinorNullSpace s := by
  rw [← P.spinorNullSpace_spinRep_apply_spinVectorAction g s, hg s hs]

/-- **Tensor-square invariance**: every `g ∈ P.spinSubspaceStabilizer S` fixes
`s₁ ⊗ₜ reverse s₂` under `spinRep Q P g ⊗ P.spinRepDagger g` for all `s₁, s₂ ∈ S`. -/
theorem tensorMap_spinRep_spinRepDagger_of_mem_spinSubspaceStabilizer
    {S : Submodule K (ExteriorAlgebra K P.W)} {g : spinGroup Q}
    (hg : g ∈ P.spinSubspaceStabilizer S) {s₁ s₂ : ExteriorAlgebra K P.W}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) :
    TensorProduct.map (spinRep Q P g) (P.spinRepDagger g)
        (s₁ ⊗ₜ[K] reverse (Q := (0 : QuadraticForm K P.W)) s₂) =
      s₁ ⊗ₜ[K] reverse (Q := (0 : QuadraticForm K P.W)) s₂ := by
  rw [TensorProduct.map_tmul, hg s₁ hs₁, P.spinRepDagger_reverse, hg s₂ hs₂]

end SpinRepDagger

end TauCeti.SpinPolarizationData

/-! ### 2. Quadratic-Conjugate Isotropic Decompositions and Similarity Field Actions -/

namespace QuadraticMap

section BaseChangeConj

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

/-- The `σ`-semilinear conjugation `σ ⊗ id` on the base-changed module `K ⊗[F] V`. -/
noncomputable def baseChangeConj (σ : K ≃ₐ[F] K) (V : Type*) [AddCommGroup V] [Module F V] :
    (K ⊗[F] V) →ₛₗ[(σ.toRingEquiv : K →+* K)] (K ⊗[F] V) where
  toFun := TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl F V)
  map_add' x y := map_add _ x y
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul k v =>
      change TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl F V) ((c * k) ⊗ₜ[F] v) =
        σ c • TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl F V) (k ⊗ₜ[F] v)
      simp [TensorProduct.smul_tmul', map_mul]
    | add x y hx hy => simp [map_add, smul_add, hx, hy]

/-- Underlying function formula for `QuadraticMap.baseChangeConj`. -/
theorem baseChangeConj_def (σ : K ≃ₐ[F] K) (V : Type*) [AddCommGroup V] [Module F V]
    (x : K ⊗[F] V) :
    baseChangeConj σ V x = TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl F V) x := by
  rfl

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Evaluation of `QuadraticMap.baseChangeConj` on pure tensors. -/
@[simp, grind =]
theorem baseChangeConj_tmul (σ : K ≃ₐ[F] K) (k : K) (v : V) :
    baseChangeConj σ V (k ⊗ₜ[F] v) = σ k ⊗ₜ[F] v := by
  rfl

/-- Applying `baseChangeConj σ V` twice equals the identity whenever `σ.trans σ = AlgEquiv.refl`. -/
theorem baseChangeConj_involutive {σ : K ≃ₐ[F] K} (hσ : σ.trans σ = AlgEquiv.refl)
    (x : K ⊗[F] V) :
    baseChangeConj σ V (baseChangeConj σ V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul k v =>
    rw [baseChangeConj_tmul, baseChangeConj_tmul]
    have hkk : σ (σ k) = k := by simpa using DFunLike.congr_fun hσ k
    rw [hkk]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]

/-- `baseChangeConj σ V` intertwines `LinearMap.baseChange K g` for every `g : Module.End F V`. -/
theorem baseChangeConj_baseChange (σ : K ≃ₐ[F] K) (g : Module.End F V) (x : K ⊗[F] V) :
    baseChangeConj σ V (g.baseChange K x) = g.baseChange K (baseChangeConj σ V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k v => rw [LinearMap.baseChange_tmul, baseChangeConj_tmul, baseChangeConj_tmul,
      LinearMap.baseChange_tmul]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, hx, hy]

/-- `baseChangeConj σ V` transforms the base-changed polar bilinear form semilinearly by `σ`. -/
theorem polarBilin_baseChange_conj [Invertible (2 : F)] [Invertible (2 : K)]
    (σ : K ≃ₐ[F] K) (Q : QuadraticForm F V) (x y : K ⊗[F] V) :
    (Q.baseChange K).polarBilin (baseChangeConj σ V x) (baseChangeConj σ V y) =
      σ ((Q.baseChange K).polarBilin x y) := by
  rw [QuadraticForm.polarBilin_baseChange]
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b v =>
      rw [baseChangeConj_tmul, baseChangeConj_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, map_smul, map_mul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [LinearMap.map_add, map_add, map_add, hy₁, hy₂, ← map_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [LinearMap.map_add, map_add, LinearMap.add_apply, hx₁, hx₂, ← map_add,
      ← LinearMap.add_apply, ← map_add]

/-- `baseChangeConj σ V` transforms the base-changed quadratic form semilinearly by `σ`. -/
theorem baseChange_conj [Invertible (2 : F)] [Invertible (2 : K)]
    (σ : K ≃ₐ[F] K) (Q : QuadraticForm F V) (x : K ⊗[F] V) :
    Q.baseChange K (baseChangeConj σ V x) = σ (Q.baseChange K x) := by
  have hpol := polarBilin_baseChange_conj σ Q x x
  rw [polarBilin_apply_apply, polar_self, polarBilin_apply_apply, polar_self] at hpol
  have h2 : σ (2 : K) = 2 := map_ofNat σ 2
  have hmul : (2 : K) * Q.baseChange K (baseChangeConj σ V x) =
      (2 : K) * σ (Q.baseChange K x) := by
    simpa [two_smul, two_mul, map_add, map_mul, h2] using hpol
  calc
    Q.baseChange K (baseChangeConj σ V x)
        = ⅟(2 : K) * ((2 : K) * Q.baseChange K (baseChangeConj σ V x)) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(2 : K) * ((2 : K) * σ (Q.baseChange K x)) := by rw [hmul]
    _ = σ (Q.baseChange K x) := by rw [← mul_assoc, invOf_mul_self, one_mul]

/-- The `σ`-conjugate of a totally isotropic subspace of `(K ⊗[F] V, Q.baseChange K)` is again
totally isotropic. -/
theorem isTotallyIsotropic_map_baseChangeConj [Invertible (2 : F)] [Invertible (2 : K)]
    (σ : K ≃ₐ[F] K) {Q : QuadraticForm F V} {W : Submodule K (K ⊗[F] V)}
    (hW : (Q.baseChange K).IsTotallyIsotropic W) :
    (Q.baseChange K).IsTotallyIsotropic (W.map (baseChangeConj σ V)) := by
  rw [QuadraticMap.isTotallyIsotropic_iff] at hW ⊢
  rintro _ ⟨w, hw, rfl⟩
  rw [baseChange_conj σ Q w, hW w hw, map_zero]

end BaseChangeConj

section SecantFieldAction

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V]

/-- The norm `k ↦ k * σ k` descending to the base field `F` for an order-`2` `F`-automorphism
`σ : K ≃ₐ[F] K` whose fixed field is `F`. -/
noncomputable def involutionNorm (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c) (k : K) : F :=
  (hfix (k * σ k) (by
    have hkk : σ (σ k) = k := by simpa using DFunLike.congr_fun hσ k
    rw [map_mul, hkk, mul_comm])).choose

/-- Defining specification of `QuadraticMap.involutionNorm`: its image under `algebraMap F K` is
`k * σ k`. -/
@[simp, grind =]
theorem algebraMap_involutionNorm (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c) (k : K) :
    algebraMap F K (involutionNorm σ hσ hfix k) = k * σ k :=
  (hfix (k * σ k) (by
    have hkk : σ (σ k) = k := by simpa using DFunLike.congr_fun hσ k
    rw [map_mul, hkk, mul_comm])).choose_spec.symm

/-- `involutionNorm` sends `1` to `1`. -/
@[simp]
theorem involutionNorm_one (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c) :
    involutionNorm σ hσ hfix 1 = 1 := by
  apply (algebraMap F K).injective
  simp

/-- `involutionNorm` is multiplicative. -/
theorem involutionNorm_mul (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c) (k₁ k₂ : K) :
    involutionNorm σ hσ hfix (k₁ * k₂) =
      involutionNorm σ hσ hfix k₁ * involutionNorm σ hσ hfix k₂ := by
  apply (algebraMap F K).injective
  rw [map_mul, algebraMap_involutionNorm, algebraMap_involutionNorm, algebraMap_involutionNorm,
    map_mul]
  ring

/-- Given complementary subspaces `W₁, W₂ ≤ K ⊗[F] V`, the `K`-linear endomorphism acting by
scalar `k` on `W₁` and `σ k` on `W₂`. -/
noncomputable def secantActionK (σ : K ≃ₐ[F] K)
    (W₁ W₂ : Submodule K (K ⊗[F] V)) (hcompl : IsCompl W₁ W₂) (k : K) :
    Module.End K (K ⊗[F] V) :=
  k • (W₁.subtype.comp (Submodule.projectionOnto W₁ W₂ hcompl)) +
    σ k • (W₂.subtype.comp (Submodule.projectionOnto W₂ W₁ hcompl.symm))

/-- Defining formula for `QuadraticMap.secantActionK`. -/
theorem secantActionK_def (σ : K ≃ₐ[F] K)
    (W₁ W₂ : Submodule K (K ⊗[F] V)) (hcompl : IsCompl W₁ W₂) (k : K) :
    secantActionK σ W₁ W₂ hcompl k =
      k • (W₁.subtype.comp (Submodule.projectionOnto W₁ W₂ hcompl)) +
        σ k • (W₂.subtype.comp (Submodule.projectionOnto W₂ W₁ hcompl.symm)) := by
  rfl

/-- `secantActionK` acts as multiplication by `k` on `W₁`. -/
theorem secantActionK_apply_of_mem_left (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) (k : K)
    {x : K ⊗[F] V} (hx : x ∈ W₁) :
    secantActionK σ W₁ W₂ hcompl k x = k • x := by
  rw [secantActionK_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩,
    Submodule.projectionOnto_apply_right hcompl.symm ⟨x, hx⟩]
  simp

/-- `secantActionK` acts as multiplication by `σ k` on `W₂`. -/
theorem secantActionK_apply_of_mem_right (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) (k : K)
    {x : K ⊗[F] V} (hx : x ∈ W₂) :
    secantActionK σ W₁ W₂ hcompl k x = σ k • x := by
  rw [secantActionK_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_right hcompl ⟨x, hx⟩,
    Submodule.projectionOnto_apply_left hcompl.symm ⟨x, hx⟩]
  simp

private lemma eq_of_isCompl_apply {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂)
    {f g : Module.End K (K ⊗[F] V)} (h₁ : ∀ x ∈ W₁, f x = g x) (h₂ : ∀ x ∈ W₂, f x = g x) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ W₁ ⊔ W₂ := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, h₁ x₁ hx₁, h₂ x₂ hx₂]

/-- `secantActionK` at `1` is the identity endomorphism. -/
@[simp]
theorem secantActionK_one (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) :
    secantActionK σ W₁ W₂ hcompl 1 = 1 := by
  refine eq_of_isCompl_apply hcompl (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [secantActionK_apply_of_mem_left σ hcompl 1 hx]; simp
  · rw [secantActionK_apply_of_mem_right σ hcompl 1 hx]; simp

/-- `secantActionK` is multiplicative in `k`. -/
theorem secantActionK_mul (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) (k₁ k₂ : K) :
    secantActionK σ W₁ W₂ hcompl (k₁ * k₂) =
      secantActionK σ W₁ W₂ hcompl k₁ * secantActionK σ W₁ W₂ hcompl k₂ := by
  refine eq_of_isCompl_apply hcompl (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [mul_apply_eq_comp, secantActionK_apply_of_mem_left σ hcompl _ hx,
      secantActionK_apply_of_mem_left σ hcompl _ hx,
      secantActionK_apply_of_mem_left σ hcompl _ (W₁.smul_mem k₂ hx), mul_smul]
  · rw [mul_apply_eq_comp, secantActionK_apply_of_mem_right σ hcompl _ hx,
      secantActionK_apply_of_mem_right σ hcompl _ hx,
      secantActionK_apply_of_mem_right σ hcompl _ (W₂.smul_mem (σ k₂) hx), map_mul, mul_smul]

/-- `secantActionK` is additive in `k`. -/
theorem secantActionK_add (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) (k₁ k₂ : K) :
    secantActionK σ W₁ W₂ hcompl (k₁ + k₂) =
      secantActionK σ W₁ W₂ hcompl k₁ + secantActionK σ W₁ W₂ hcompl k₂ := by
  refine eq_of_isCompl_apply hcompl (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [LinearMap.add_apply, secantActionK_apply_of_mem_left σ hcompl _ hx,
      secantActionK_apply_of_mem_left σ hcompl _ hx,
      secantActionK_apply_of_mem_left σ hcompl _ hx, add_smul]
  · rw [LinearMap.add_apply, secantActionK_apply_of_mem_right σ hcompl _ hx,
      secantActionK_apply_of_mem_right σ hcompl _ hx,
      secantActionK_apply_of_mem_right σ hcompl _ hx, map_add, add_smul]

/-- `secantActionK` sends `algebraMap F K c` to scalar multiplication by `algebraMap F K c`. -/
theorem secantActionK_algebraMap (σ : K ≃ₐ[F] K)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂) (c : F) :
    secantActionK σ W₁ W₂ hcompl (algebraMap F K c) =
      algebraMap F K c • (1 : Module.End K (K ⊗[F] V)) := by
  refine eq_of_isCompl_apply hcompl (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [secantActionK_apply_of_mem_left σ hcompl _ hx]; simp
  · rw [secantActionK_apply_of_mem_right σ hcompl _ hx, σ.commutes]; simp

/-- When `W₂ = W₁.map (baseChangeConj σ V)` and `σ` has order `2`, `secantActionK` commutes with
`baseChangeConj σ V`. -/
theorem baseChangeConj_secantActionK (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (k : K) (x : K ⊗[F] V) :
    baseChangeConj σ V (secantActionK σ W₁ W₂ hcompl k x) =
      secantActionK σ W₁ W₂ hcompl k (baseChangeConj σ V x) := by
  have hx : x ∈ W₁ ⊔ W₂ := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.map_add, LinearMap.map_add, map_add, map_add]
  congr 1
  · have hmem₂ : baseChangeConj σ V x₁ ∈ W₂ := hconj ▸ ⟨x₁, hx₁, rfl⟩
    rw [secantActionK_apply_of_mem_left σ hcompl k hx₁, map_smulₛₗ,
      secantActionK_apply_of_mem_right σ hcompl k hmem₂]
    rfl
  · rw [hconj] at hx₂
    obtain ⟨w₁, hw₁, rfl⟩ := hx₂
    have hinv : baseChangeConj σ V (baseChangeConj σ V w₁) = w₁ :=
      baseChangeConj_involutive hσ w₁
    have hmem₂ : baseChangeConj σ V w₁ ∈ W₂ := hconj ▸ ⟨w₁, hw₁, rfl⟩
    rw [secantActionK_apply_of_mem_right σ hcompl k hmem₂, map_smulₛₗ, hinv,
      secantActionK_apply_of_mem_left σ hcompl k hw₁]
    have hkk : σ (σ k) = k := by simpa using DFunLike.congr_fun hσ k
    change σ (σ k) • w₁ = k • w₁
    rw [hkk]

private lemma tmul_one_injective :
    Function.Injective (fun v : V ↦ (1 : K) ⊗ₜ[F] v) := by
  let b := Module.Basis.ofVectorSpace F V
  intro v₁ v₂ hv
  apply b.repr.injective
  ext i
  apply (algebraMap F K).injective
  have h := congrArg (fun x ↦ (b.baseChange K).repr x i) hv
  simpa [Module.Basis.baseChange_repr_tmul] using h

private lemma exists_tmul_one_of_conj_fixed {σ : K ≃ₐ[F] K}
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    {x : K ⊗[F] V} (hx : baseChangeConj σ V x = x) :
    ∃ v : V, (1 : K) ⊗ₜ[F] v = x := by
  classical
  let b := Module.Basis.ofVectorSpace F V
  let bK := b.baseChange K
  have hrepr_eq : x = ∑ j ∈ (bK.repr x).support, bK.repr x j • bK j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bK.linearCombination_repr x).symm
  have hrepr : ∀ i, σ (bK.repr x i) = bK.repr x i := by
    intro i
    have hsum : baseChangeConj σ V x =
        ∑ j ∈ (bK.repr x).support, σ (bK.repr x j) • bK j := by
      conv_lhs => rw [hrepr_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smulₛₗ, Module.Basis.baseChange_apply, baseChangeConj_tmul, map_one,
        ← Module.Basis.baseChange_apply]
      rfl
    have h1 : bK.repr x i =
        ∑ j ∈ (bK.repr x).support, bK.repr (σ (bK.repr x j) • bK j) i := by
      have h0 := congrArg (fun z ↦ Finsupp.applyAddHom i (bK.repr z)) (hx.symm.trans hsum)
      rw [map_sum, map_sum] at h0
      exact h0
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h1
    by_cases hi : i ∈ (bK.repr x).support
    · simpa [hi] using h1.symm
    · have hz : bK.repr x i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hz, map_zero]
  have hcoeff : ∀ i, ∃ c : F, bK.repr x i = algebraMap F K c :=
    fun i ↦ hfix _ (hrepr i)
  refine ⟨∑ i ∈ (bK.repr x).support, (hcoeff i).choose • b i, ?_⟩
  rw [TensorProduct.tmul_sum]
  conv_rhs => rw [hrepr_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul (R' := F), Algebra.smul_def, mul_one,
    ← (hcoeff i).choose_spec, Module.Basis.baseChange_apply,
    TensorProduct.smul_tmul' (R' := K), smul_eq_mul, mul_one]

private lemma linearMap_baseChange_injective :
    Function.Injective (LinearMap.baseChange K : Module.End F V → Module.End K (K ⊗[F] V)) := by
  intro f g hfg
  ext v
  apply tmul_one_injective (F := F) (K := K)
  have h := LinearMap.congr_fun hfg ((1 : K) ⊗ₜ[F] v)
  simpa [LinearMap.baseChange_tmul] using h

private noncomputable def descendFun (σ : K ≃ₐ[F] K)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (T : Module.End K (K ⊗[F] V))
    (hT : ∀ x, baseChangeConj σ V (T x) = T (baseChangeConj σ V x)) (v : V) : V :=
  (exists_tmul_one_of_conj_fixed hfix (x := T ((1 : K) ⊗ₜ[F] v)) (by
    rw [hT, baseChangeConj_tmul, map_one])).choose

private lemma tmul_one_descendFun (σ : K ≃ₐ[F] K)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (T : Module.End K (K ⊗[F] V))
    (hT : ∀ x, baseChangeConj σ V (T x) = T (baseChangeConj σ V x)) (v : V) :
    (1 : K) ⊗ₜ[F] descendFun σ hfix T hT v = T ((1 : K) ⊗ₜ[F] v) :=
  (exists_tmul_one_of_conj_fixed hfix (x := T ((1 : K) ⊗ₜ[F] v)) (by
    rw [hT, baseChangeConj_tmul, map_one])).choose_spec

private lemma tmul_smul_eq (c : F) (v : V) :
    (1 : K) ⊗ₜ[F] (c • v) = algebraMap F K c • ((1 : K) ⊗ₜ[F] v) := by
  rw [← TensorProduct.smul_tmul (R' := F), Algebra.smul_def, mul_one,
    TensorProduct.smul_tmul' (R' := K), smul_eq_mul, mul_one]

private noncomputable def descendEnd (σ : K ≃ₐ[F] K)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (T : Module.End K (K ⊗[F] V))
    (hT : ∀ x, baseChangeConj σ V (T x) = T (baseChangeConj σ V x)) :
    Module.End F V where
  toFun := descendFun σ hfix T hT
  map_add' v₁ v₂ := by
    apply tmul_one_injective (F := F) (K := K)
    dsimp only
    rw [TensorProduct.tmul_add, tmul_one_descendFun, tmul_one_descendFun,
      tmul_one_descendFun, TensorProduct.tmul_add, map_add]
  map_smul' c v := by
    apply tmul_one_injective (F := F) (K := K)
    dsimp only
    rw [RingHom.id_apply, tmul_one_descendFun, tmul_smul_eq, tmul_smul_eq,
      map_smul, tmul_one_descendFun]

private lemma descendEnd_baseChange (σ : K ≃ₐ[F] K)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (T : Module.End K (K ⊗[F] V))
    (hT : ∀ x, baseChangeConj σ V (T x) = T (baseChangeConj σ V x)) :
    (descendEnd σ hfix T hT).baseChange K = T := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul k v =>
    rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul' (R' := K), map_smul, map_smul,
      LinearMap.baseChange_tmul]
    exact congrArg (k • ·) (tmul_one_descendFun σ hfix T hT v)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Galois-descended quadratic field action** `K →ₐ[F] Module.End F V` associated to
complementary `σ`-conjugate subspaces `W₁, W₂ ≤ K ⊗[F] V`. Its base change to `K ⊗[F] V` acts as
scalar multiplication by `k` on `W₁` and by `σ k` on `W₂`. -/
noncomputable def secantFieldAction (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (W₁ W₂ : Submodule K (K ⊗[F] V)) (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) :
    K →ₐ[F] Module.End F V where
  toFun k := descendEnd σ hfix (secantActionK σ W₁ W₂ hcompl k)
    (baseChangeConj_secantActionK σ hσ hcompl hconj k)
  map_one' := linearMap_baseChange_injective (F := F) (K := K) (by
    rw [descendEnd_baseChange, secantActionK_one, LinearMap.baseChange_one])
  map_mul' k₁ k₂ := linearMap_baseChange_injective (F := F) (K := K) (by
    rw [descendEnd_baseChange, LinearMap.baseChange_mul, descendEnd_baseChange,
      descendEnd_baseChange, secantActionK_mul])
  map_zero' := linearMap_baseChange_injective (F := F) (K := K) (by
    rw [descendEnd_baseChange, LinearMap.baseChange_zero]
    exact eq_of_isCompl_apply hcompl
      (fun x hx ↦ by rw [secantActionK_apply_of_mem_left σ hcompl 0 hx]; simp)
      (fun x hx ↦ by rw [secantActionK_apply_of_mem_right σ hcompl 0 hx]; simp))
  map_add' k₁ k₂ := linearMap_baseChange_injective (F := F) (K := K) (by
    rw [descendEnd_baseChange, LinearMap.baseChange_add, descendEnd_baseChange,
      descendEnd_baseChange, secantActionK_add])
  commutes' c := linearMap_baseChange_injective (F := F) (K := K) (by
    rw [descendEnd_baseChange, secantActionK_algebraMap]
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul k v =>
      change algebraMap F K c • (k ⊗ₜ[F] v) =
        LinearMap.baseChange K (algebraMap F (Module.End F V) c) (k ⊗ₜ[F] v)
      rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply,
        TensorProduct.smul_tmul' (R' := K), ← TensorProduct.smul_tmul (R' := F),
        smul_eq_mul, Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy])

/-- Base-change characterization of `QuadraticMap.secantFieldAction`: extending scalars from `F`
to `K` recovers `QuadraticMap.secantActionK`. -/
@[simp, grind =]
theorem secantFieldAction_baseChange_eq (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (W₁ W₂ : Submodule K (K ⊗[F] V)) (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (k : K) :
    (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k).baseChange K =
      secantActionK σ W₁ W₂ hcompl k :=
  descendEnd_baseChange σ hfix (secantActionK σ W₁ W₂ hcompl k)
    (baseChangeConj_secantActionK σ hσ hcompl hconj k)

/-- Pure-tensor formula for `QuadraticMap.secantFieldAction`:
`1 ⊗ₜ secantFieldAction ... k v = secantActionK ... k (1 ⊗ₜ v)`. -/
theorem secantFieldAction_tmul (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (W₁ W₂ : Submodule K (K ⊗[F] V)) (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (k : K) (v : V) :
    (1 : K) ⊗ₜ[F] (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v) =
      secantActionK σ W₁ W₂ hcompl k ((1 : K) ⊗ₜ[F] v) := by
  have h := LinearMap.congr_fun
    (secantFieldAction_baseChange_eq σ hσ hfix W₁ W₂ hcompl hconj k) ((1 : K) ⊗ₜ[F] v)
  rw [LinearMap.baseChange_tmul] at h
  exact h

/-- **Injectivity of `secantFieldAction`**: whenever `W₁ ≠ ⊥`, the `F`-algebra homomorphism
`secantFieldAction` embeds `K` injectively into `Module.End F V`. -/
theorem secantFieldAction_injective (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (hW₁ : W₁ ≠ ⊥) :
    Function.Injective (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj) := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁
  intro k₁ k₂ hk
  have hK := congrArg (LinearMap.baseChange K) hk
  rw [secantFieldAction_baseChange_eq, secantFieldAction_baseChange_eq] at hK
  have hact := LinearMap.congr_fun hK w
  rw [secantActionK_apply_of_mem_left σ hcompl k₁ hw,
    secantActionK_apply_of_mem_left σ hcompl k₂ hw] at hact
  have hsub : (k₁ - k₂) • w = 0 := by rw [sub_smul, hact, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0)

/-- **Similarity identity on `K ⊗[F] V`**: when `W₁` and `W₂` are complementary totally isotropic
subspaces, `secantActionK` scales the polar bilinear form by `k * σ k`. -/
theorem polarBilin_baseChange_secantActionK [Invertible (2 : F)]
    (σ : K ≃ₐ[F] K) {Q : QuadraticForm F V} {W₁ W₂ : Submodule K (K ⊗[F] V)}
    (hcompl : IsCompl W₁ W₂) (hiso₁ : (Q.baseChange K).IsTotallyIsotropic W₁)
    (hiso₂ : (Q.baseChange K).IsTotallyIsotropic W₂) (k : K) (x y : K ⊗[F] V) :
    (Q.baseChange K).polarBilin (secantActionK σ W₁ W₂ hcompl k x)
        (secantActionK σ W₁ W₂ hcompl k y) =
      (k * σ k) • (Q.baseChange K).polarBilin x y := by
  have hx : x ∈ W₁ ⊔ W₂ := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  have hy : y ∈ W₁ ⊔ W₂ := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  have h11 : (Q.baseChange K).polarBilin x₁ y₁ = 0 := hiso₁.polar_eq_zero hx₁ hy₁
  have h22 : (Q.baseChange K).polarBilin x₂ y₂ = 0 := hiso₂.polar_eq_zero hx₂ hy₂
  have hx1 : secantActionK σ W₁ W₂ hcompl k x₁ = k • x₁ :=
    secantActionK_apply_of_mem_left σ hcompl k hx₁
  have hx2 : secantActionK σ W₁ W₂ hcompl k x₂ = σ k • x₂ :=
    secantActionK_apply_of_mem_right σ hcompl k hx₂
  have hy1 : secantActionK σ W₁ W₂ hcompl k y₁ = k • y₁ :=
    secantActionK_apply_of_mem_left σ hcompl k hy₁
  have hy2 : secantActionK σ W₁ W₂ hcompl k y₂ = σ k • y₂ :=
    secantActionK_apply_of_mem_right σ hcompl k hy₂
  simp only [map_add, LinearMap.add_apply, hx1, hx2, hy1, hy2, map_smul, LinearMap.smul_apply,
    smul_eq_mul, h11, h22, mul_zero, zero_add, add_zero]
  ring

/-- **Similarity identity for `secantFieldAction`** on `Q.polarBilin`: every `k : K` acts as a
similarity with multiplier `involutionNorm σ hσ hfix k`. -/
theorem polarBilin_secantFieldAction [Invertible (2 : F)] (σ : K ≃ₐ[F] K)
    (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (Q : QuadraticForm F V) {W₁ W₂ : Submodule K (K ⊗[F] V)}
    (hcompl : IsCompl W₁ W₂) (hiso₁ : (Q.baseChange K).IsTotallyIsotropic W₁)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (k : K) (v w : V) :
    Q.polarBilin (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v)
        (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k w) =
      involutionNorm σ hσ hfix k • Q.polarBilin v w := by
  have : Invertible (2 : K) :=
    (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
  have hiso₂ : (Q.baseChange K).IsTotallyIsotropic W₂ :=
    hconj ▸ isTotallyIsotropic_map_baseChangeConj σ hiso₁
  apply (algebraMap F K).injective
  have h := polarBilin_baseChange_secantActionK σ hcompl hiso₁ hiso₂ k
    ((1 : K) ⊗ₜ[F] v) ((1 : K) ⊗ₜ[F] w)
  rw [← secantFieldAction_tmul σ hσ hfix W₁ W₂ hcompl hconj k v,
    ← secantFieldAction_tmul σ hσ hfix W₁ W₂ hcompl hconj k w,
    QuadraticForm.polarBilin_baseChange] at h
  simp only [LinearMap.BilinForm.baseChange_tmul, one_mul, smul_eq_mul,
    ← Algebra.algebraMap_eq_smul_one] at h
  rw [smul_eq_mul, map_mul, algebraMap_involutionNorm]
  exact h

/-- **Quadratic-form similarity identity for `secantFieldAction`**:
`Q (secantFieldAction ... k v) = involutionNorm σ hσ hfix k • Q v`. -/
theorem secantFieldAction_quadraticForm [Invertible (2 : F)] (σ : K ≃ₐ[F] K)
    (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    (Q : QuadraticForm F V) {W₁ W₂ : Submodule K (K ⊗[F] V)}
    (hcompl : IsCompl W₁ W₂) (hiso₁ : (Q.baseChange K).IsTotallyIsotropic W₁)
    (hconj : W₂ = W₁.map (baseChangeConj σ V)) (k : K) (v : V) :
    Q (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v) =
      involutionNorm σ hσ hfix k • Q v := by
  have hpol := polarBilin_secantFieldAction σ hσ hfix Q hcompl hiso₁ hconj k v v
  rw [polarBilin_apply_apply, polar_self, polarBilin_apply_apply, polar_self,
    smul_eq_mul] at hpol
  have hmul : (2 : F) * Q (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v) =
      (2 : F) * (involutionNorm σ hσ hfix k • Q v) := by
    rw [two_mul, two_mul, smul_eq_mul]
    linear_combination hpol
  calc
    Q (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v)
        = ⅟(2 : F) * ((2 : F) * Q (secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k v)) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(2 : F) * ((2 : F) * (involutionNorm σ hσ hfix k • Q v)) := by rw [hmul]
    _ = involutionNorm σ hσ hfix k • Q v := by rw [← mul_assoc, invOf_mul_self, one_mul]

/-- **Centralizer inclusion**: every `g : Module.End F V` whose base change preserves `W₁` and
`W₂` commutes with `secantFieldAction ... k` for every `k : K`. -/
theorem commute_secantFieldAction_of_map_le (σ : K ≃ₐ[F] K) (hσ : σ.trans σ = AlgEquiv.refl)
    (hfix : ∀ x : K, σ x = x → ∃ c : F, x = algebraMap F K c)
    {W₁ W₂ : Submodule K (K ⊗[F] V)} (hcompl : IsCompl W₁ W₂)
    (hconj : W₂ = W₁.map (baseChangeConj σ V))
    {g : Module.End F V} (hW₁ : W₁.map (g.baseChange K) ≤ W₁)
    (hW₂ : W₂.map (g.baseChange K) ≤ W₂) (k : K) :
    g * secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k =
      secantFieldAction σ hσ hfix W₁ W₂ hcompl hconj k * g := by
  apply linearMap_baseChange_injective (F := F) (K := K)
  rw [LinearMap.baseChange_mul, LinearMap.baseChange_mul, secantFieldAction_baseChange_eq]
  refine eq_of_isCompl_apply hcompl (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hgx : g.baseChange K x ∈ W₁ := hW₁ ⟨x, hx, rfl⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      secantActionK_apply_of_mem_left σ hcompl k hx, map_smul,
      secantActionK_apply_of_mem_left σ hcompl k hgx]
  · have hgx : g.baseChange K x ∈ W₂ := hW₂ ⟨x, hx, rfl⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      secantActionK_apply_of_mem_right σ hcompl k hx, map_smul,
      secantActionK_apply_of_mem_right σ hcompl k hgx]

end SecantFieldAction

end QuadraticMap
